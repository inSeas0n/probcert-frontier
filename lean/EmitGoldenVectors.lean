/-
  ProbCert v1.0.0 — Deterministic Golden Vector Emitter (`EmitGoldenVectors.lean`)
  Run via:
    lake -d lean env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean

  Evaluates 20 positive and adversarial certificates directly through the verified
  Pure-Init `ProbCert` kernel checker (`checkProbCert`, `evalSeriesReduced`,
  `evalMomentsReduced`) and writes deterministic LF JSON + FIPS 180-4 SHA-256:
    - `artifacts/golden_vectors.json`
    - `artifacts/golden_vectors.sha256`
-/

import ProbCert

open ProbCert

namespace GoldenEmitter

/-! ### Pure Lean FIPS 180-4 SHA-256 over UTF-8 ByteArray -/

def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

def hexDigit (n : UInt32) : Char :=
  match n.toNat with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b' | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

def u32ToHex (x : UInt32) : String :=
  String.ofList [
    hexDigit ((x >>> 28) &&& 0xf),
    hexDigit ((x >>> 24) &&& 0xf),
    hexDigit ((x >>> 20) &&& 0xf),
    hexDigit ((x >>> 16) &&& 0xf),
    hexDigit ((x >>> 12) &&& 0xf),
    hexDigit ((x >>> 8) &&& 0xf),
    hexDigit ((x >>> 4) &&& 0xf),
    hexDigit (x &&& 0xf)
  ]

def sha256Hex (msg : ByteArray) : String := Id.run do
  let bitLen : UInt64 := (msg.size.toUInt64) * 8
  let mut padded : ByteArray := msg.push 0x80
  while padded.size % 64 != 56 do
    padded := padded.push 0x00
  for i in [0:8] do
    let shift : UInt64 := ((7 - i) * 8).toUInt64
    padded := padded.push (((bitLen >>> shift) &&& 0xff).toUInt8)
  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19
  let numBlocks := padded.size / 64
  for b in [0:numBlocks] do
    let base := b * 64
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [0:16] do
      let idx := base + i * 4
      let b0 := (padded[idx]!).toUInt32
      let b1 := (padded[idx + 1]!).toUInt32
      let b2 := (padded[idx + 2]!).toUInt32
      let b3 := (padded[idx + 3]!).toUInt32
      w := w.set! i ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
    for i in [16:64] do
      let wi15 := w[i - 15]!
      let wi2 := w[i - 2]!
      let s0 := (rotr32 wi15 7) ^^^ (rotr32 wi15 18) ^^^ (wi15 >>> 3)
      let s1 := (rotr32 wi2 17) ^^^ (rotr32 wi2 19) ^^^ (wi2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h0
    let mut bv := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut hh := h7
    for i in [0:64] do
      let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := hh + s1 + ch + sha256K[i]! + w[i]!
      let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
      let maj := (a &&& bv) ^^^ (a &&& c) ^^^ (bv &&& c)
      let temp2 := s0 + maj
      hh := g
      g := f
      f := e
      e := d + temp1
      d := c
      c := bv
      bv := a
      a := temp1 + temp2
    h0 := h0 + a
    h1 := h1 + bv
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + hh
  return u32ToHex h0 ++ u32ToHex h1 ++ u32ToHex h2 ++ u32ToHex h3 ++
         u32ToHex h4 ++ u32ToHex h5 ++ u32ToHex h6 ++ u32ToHex h7

/-! ### Canonical JSON Serialization Helpers -/

def qToJson (x : Q) : String :=
  let r := qReduce x
  s!"[{r.num}, {r.den}]"

def listToJson (f : α → String) (xs : List α) : String :=
  "[" ++ String.intercalate ", " (xs.map f) ++ "]"

def polyToJson (p : RatPoly) : String :=
  listToJson qToJson p

def bivToJson (b : BivPoly) : String :=
  listToJson polyToJson b

def matQToJson (m : List (List Q)) : String :=
  listToJson (listToJson qToJson) m

def optSeriesToJson (opt : Option (List Q)) : String :=
  match opt with
  | none => "null"
  | some cs => listToJson qToJson cs

def optMomentsToJson (opt : Option (Q × Q)) : String :=
  match opt with
  | none => "null"
  | some (m1, v) => s!"\{\"mean\": {qToJson m1}, \"variance\": {qToJson v}}"

def boolToJson (b : Bool) : String :=
  if b then "true" else "false"

def zfToJson : ZeroFreeCert → String
  | .juryDeg1 a0 a1 =>
    s!"\{\"kind\": \"jury_deg1\", \"coeffs\": [{qToJson a0}, {qToJson a1}]}"
  | .juryDeg2 a0 a1 a2 =>
    s!"\{\"kind\": \"jury_deg2\", \"coeffs\": [{qToJson a0}, {qToJson a1}, {qToJson a2}]}"
  | .dilatedBezoutian d r scale U D =>
    s!"\{\"kind\": \"dilated_bezoutian\", \"degree\": {d}, \"r\": {qToJson r}, \"scale\": {qToJson scale}, \"U\": {matQToJson U}, \"D\": {listToJson qToJson D}}"
  | .mul p1 p2 c1 c2 =>
    s!"\{\"kind\": \"mul\", \"p1\": {polyToJson p1}, \"p2\": {polyToJson p2}, \"c1\": {zfToJson c1}, \"c2\": {zfToJson c2}}"

def mat2ToJson (M : Mat2) : String :=
  s!"[[{qToJson M.m00}, {qToJson M.m01}], [{qToJson M.m10}, {qToJson M.m11}]]"

def mat3ToJson (M : Mat3) : String :=
  s!"[[{qToJson M.a00}, {qToJson M.a01}, {qToJson M.a02}], [{qToJson M.a10}, {qToJson M.a11}, {qToJson M.a12}], [{qToJson M.a20}, {qToJson M.a21}, {qToJson M.a22}]]"

structure GoldenCase where
  id : String
  category : String
  expected : Bool
  cert : ProbCert
  evalP : Option RatPoly
  evalQ : Option RatPoly
  seriesLen : Nat

def certPayloadJson : ProbCert → String
  | .fixedPoint A B P Qp zf requireNorm =>
    s!"\{\"cert_type\": \"fixed_point\", \"A\": {polyToJson A}, \"B\": {polyToJson B}, \"P\": {polyToJson P}, \"Q\": {polyToJson Qp}, \"zf\": {zfToJson zf}, \"require_norm\": {boolToJson requireNorm}}"
  | .kernelEquiv K1 K2 =>
    s!"\{\"cert_type\": \"kernel_equiv\", \"K1\": \{\"num\": {bivToJson K1.num}, \"den\": {bivToJson K1.den}}, \"K2\": \{\"num\": {bivToJson K2.num}, \"den\": {bivToJson K2.den}}}"
  | .bayesPosterior P_obs Q_obs P_post Q_post zfObs zfPost =>
    s!"\{\"cert_type\": \"bayes_posterior\", \"P_obs\": {polyToJson P_obs}, \"Q_obs\": {polyToJson Q_obs}, \"P_post\": {polyToJson P_post}, \"Q_post\": {polyToJson Q_post}, \"zf_obs\": {zfToJson zfObs}, \"zf_post\": {zfToJson zfPost}}"
  | .quantumOFPS2 M P_out requireNorm =>
    s!"\{\"cert_type\": \"quantum_ofps2\", \"M\": {mat2ToJson M}, \"P_out\": {polyToJson P_out}, \"require_norm\": {boolToJson requireNorm}}"
  | .quantumOFPS3 M r scale U D =>
    s!"\{\"cert_type\": \"quantum_ofps3\", \"M\": {mat3ToJson M}, \"r\": {qToJson r}, \"scale\": {qToJson scale}, \"U\": {matQToJson U}, \"D\": {listToJson qToJson D}}"
  | .expTail P Qp d r scale U D N bound =>
    s!"\{\"cert_type\": \"exp_tail\", \"P\": {polyToJson P}, \"Q\": {polyToJson Qp}, \"degree\": {d}, \"r\": {qToJson r}, \"scale\": {qToJson scale}, \"U\": {matQToJson U}, \"D\": {listToJson qToJson D}, \"N\": {N}, \"bound\": {qToJson bound}}"

def renderGoldenCase (gc : GoldenCase) : String :=
  let verdict := checkProbCert gc.cert
  let seriesOpt :=
    match gc.evalP, gc.evalQ with
    | some P, some Qp => evalSeriesReduced P Qp gc.seriesLen
    | _, _ => none
  let momentsOpt :=
    match gc.evalP, gc.evalQ with
    | some P, some Qp => evalMomentsReduced P Qp
    | _, _ => none
  s!"    \{\n" ++
  s!"      \"id\": \"{gc.id}\",\n" ++
  s!"      \"category\": \"{gc.category}\",\n" ++
  s!"      \"expected\": {boolToJson gc.expected},\n" ++
  s!"      \"lean_verdict\": {boolToJson verdict},\n" ++
  s!"      \"payload\": {certPayloadJson gc.cert},\n" ++
  s!"      \"series\": {optSeriesToJson seriesOpt},\n" ++
  s!"      \"moments\": {optMomentsToJson momentsOpt}\n" ++
  s!"    }"

/-! ### 20 Canonical Positive & Adversarial Golden Vectors -/

def goldenCases : List GoldenCase :=
  let geoThreeQuarters : ProbCert :=
    .fixedPoint
      [qOne, ⟨-3, 4, by decide⟩]
      [⟨1, 4, by decide⟩]
      [qOne]
      [qOfInt 4, qOfInt (-3)]
      (.juryDeg1 (qOfInt 4) (qOfInt (-3)))
      true
  let negBinR2Half : ProbCert :=
    .fixedPoint
      [qOne, qOfInt (-1), ⟨1, 4, by decide⟩]
      [⟨1, 4, by decide⟩]
      [qOne]
      [qOfInt 4, qOfInt (-4), qOne]
      (.mul [qOfInt 2, qOfInt (-1)] [qOfInt 2, qOfInt (-1)]
            (.juryDeg1 (qOfInt 2) (qOfInt (-1)))
            (.juryDeg1 (qOfInt 2) (qOfInt (-1))))
      true
  let badDeg3D : List Q := [qOfInt 2358, ⟨1474375, 481, by decide⟩, qOfInt 3367]
  let unstableMat2 : Mat2 :=
    { m00 := ⟨3, 2, by decide⟩, m01 := qZero, m10 := qZero, m11 := ⟨1, 2, by decide⟩ }
  [ { id := "geo_half"
    , category := "fixed_point_jury1"
    , expected := true
    , cert := certGeoHalf
    , evalP := some [qOne]
    , evalQ := some [qOfInt 2, qOfInt (-1)]
    , seriesLen := 12 }
  , { id := "geo_three_quarters"
    , category := "fixed_point_jury1"
    , expected := true
    , cert := geoThreeQuarters
    , evalP := some [qOne]
    , evalQ := some [qOfInt 4, qOfInt (-3)]
    , seriesLen := 10 }
  , { id := "negbin_r2_half"
    , category := "fixed_point_factorized_mul"
    , expected := true
    , cert := negBinR2Half
    , evalP := some [qOne]
    , evalQ := some [qOfInt 4, qOfInt (-4), qOne]
    , seriesLen := 10 }
  , { id := "osc_signed_deg2"
    , category := "signed_l1_oscillating_deg2"
    , expected := true
    , cert := certOscSignedDeg2
    , evalP := some [qOfInt 3]
    , evalQ := some [qOfInt 4, qOfInt (-2), qOne]
    , seriesLen := 12 }
  , { id := "osc_signed_deg3_bezoutian"
    , category := "signed_l1_dilated_bezoutian_deg3"
    , expected := true
    , cert := certOscSignedDeg3Bezoutian
    , evalP := some [qOfInt 5]
    , evalQ := some [qOfInt 8, qOfInt (-4), qOfInt 2, qOfInt (-1)]
    , seriesLen := 12 }
  , { id := "kernel_equiv_valid"
    , category := "loop_kernel_equiv"
    , expected := true
    , cert := certKernelEquivValid
    , evalP := none
    , evalQ := none
    , seriesLen := 0 }
  , { id := "kernel_equiv_bug3_reject"
    , category := "loop_kernel_bug3_reject"
    , expected := false
    , cert := .kernelEquiv bug3K1 bug3K2
    , evalP := none
    , evalQ := none
    , seriesLen := 0 }
  , { id := "bayes_cond_ge2"
    , category := "bayes_posterior"
    , expected := true
    , cert := certBayesCondGe2
    , evalP := some [qZero, qZero, qOne]
    , evalQ := some [qOfInt 2, qOfInt (-1)]
    , seriesLen := 10 }
  , { id := "bayes_zero_evidence_reject"
    , category := "bayes_bug4_reject"
    , expected := false
    , cert := .bayesPosterior [qZero] [qOfInt 2, qOfInt (-1)] [qZero] [qOfInt 2, qOfInt (-1)]
                (.juryDeg1 (qOfInt 2) (qOfInt (-1)))
                (.juryDeg1 (qOfInt 2) (qOfInt (-1)))
    , evalP := none
    , evalQ := none
    , seriesLen := 0 }
  , { id := "quantum_ofps2_valid"
    , category := "quantum_ofps_2x2"
    , expected := true
    , cert := certQuantumOFPS2Witness
    , evalP := some [⟨28, 75, by decide⟩]
    , evalQ := some (charPolyIminusZ2 quantumWitnessMat2)
    , seriesLen := 10 }
  , { id := "quantum_ofps3_bezoutian_valid"
    , category := "quantum_ofps_3x3_bezoutian"
    , expected := true
    , cert := certQuantumOFPS3Witness
    , evalP := some [⟨5, 8, by decide⟩]
    , evalQ := some (charPolyIminusZ3 quantumWitnessMat3)
    , seriesLen := 10 }
  , { id := "exp_tail_geo_half_valid"
    , category := "exp_tail_bezoutian"
    , expected := true
    , cert := certExpTailGeoHalf
    , evalP := some [qOne]
    , evalQ := some [qOfInt 2, qOfInt (-1)]
    , seriesLen := 8 }
  , { id := "reject_bug1a_spurious_pole"
    , category := "adversarial_reject"
    , expected := false
    , cert := .fixedPoint bug1aA bug1aB bug1aPFake bug1aQFake
                (.juryDeg1 qOne (qOfInt (-2))) false
    , evalP := none
    , evalQ := none
    , seriesLen := 0 }
  , { id := "reject_bug1b_unit_circle_pole"
    , category := "adversarial_reject"
    , expected := false
    , cert := .fixedPoint [qOne, qOfInt (-1)] [qOne] [qOne] [qOne, qOfInt (-1)]
                (.juryDeg1 qOne (qOfInt (-1))) false
    , evalP := none
    , evalQ := none
    , seriesLen := 0 }
  , { id := "reject_osc_pole_inside"
    , category := "adversarial_reject"
    , expected := false
    , cert := .fixedPoint [qOne, qOfInt (-1), qOfInt 2] [qOfInt 2] [qOfInt 2] [qOne, qOfInt (-1), qOfInt 2]
                (.juryDeg2 qOne (qOfInt (-1)) (qOfInt 2)) true
    , evalP := none
    , evalQ := none
    , seriesLen := 0 }
  , { id := "reject_bad_bezoutian_udut"
    , category := "adversarial_reject"
    , expected := false
    , cert := .fixedPoint
                [qOne, ⟨-1, 2, by decide⟩, ⟨1, 4, by decide⟩, ⟨-1, 8, by decide⟩]
                [⟨5, 8, by decide⟩]
                [qOfInt 5]
                [qOfInt 8, qOfInt (-4), qOfInt 2, qOfInt (-1)]
                (.dilatedBezoutian 3 ⟨3, 2, by decide⟩ (qOfInt 8) deg3BezU badDeg3D)
                true
    , evalP := none
    , evalQ := none
    , seriesLen := 0 }
  , { id := "reject_bad_dilation_radius"
    , category := "adversarial_reject"
    , expected := false
    , cert := .fixedPoint
                [qOne, ⟨-1, 2, by decide⟩, ⟨1, 4, by decide⟩, ⟨-1, 8, by decide⟩]
                [⟨5, 8, by decide⟩]
                [qOfInt 5]
                [qOfInt 8, qOfInt (-4), qOfInt 2, qOfInt (-1)]
                (.dilatedBezoutian 3 qOne (qOfInt 8) deg3BezU deg3BezD)
                true
    , evalP := none
    , evalQ := none
    , seriesLen := 0 }
  , { id := "reject_nonzero_bellman_residual"
    , category := "adversarial_reject"
    , expected := false
    , cert := .fixedPoint
                [qOne, ⟨-1, 2, by decide⟩]
                [⟨1, 3, by decide⟩]
                [qOne]
                [qOfInt 2, qOfInt (-1)]
                (.juryDeg1 (qOfInt 2) (qOfInt (-1)))
                true
    , evalP := none
    , evalQ := none
    , seriesLen := 0 }
  , { id := "reject_unstable_quantum_ofps2"
    , category := "adversarial_reject"
    , expected := false
    , cert := .quantumOFPS2 unstableMat2 [qOne] false
    , evalP := none
    , evalQ := none
    , seriesLen := 0 }
  , { id := "reject_tight_exp_tail_bound"
    , category := "adversarial_reject"
    , expected := false
    , cert := .expTail [qOne] [qOfInt 2, qOfInt (-1)] 1 ⟨3, 2, by decide⟩ (qOfInt 2)
                [[qOne]] [qOfInt 7] 6 ⟨1, 1000, by decide⟩
    , evalP := none
    , evalQ := none
    , seriesLen := 0 }
  ]

end GoldenEmitter

def main : IO Unit := do
  -- Verify every golden case matches its expected Lean kernel verdict before writing
  for gc in GoldenEmitter.goldenCases do
    let v := checkProbCert gc.cert
    if v != gc.expected then
      throw <| IO.userError s!"Golden vector mismatch for {gc.id}: expected {gc.expected}, got {v}"
  let entries := String.intercalate ",\n" (GoldenEmitter.goldenCases.map GoldenEmitter.renderGoldenCase)
  let json :=
    "{\n" ++
    "  \"schema_version\": \"probcert-golden-v1\",\n" ++
    "  \"lean_version\": \"4.37.0\",\n" ++
    s!"  \"count\": {GoldenEmitter.goldenCases.length},\n" ++
    "  \"vectors\": [\n" ++
    entries ++ "\n" ++
    "  ]\n" ++
    "}\n"
  let outDir : System.FilePath ← do
    if (← System.FilePath.pathExists "lean/lakefile.toml") then
      pure "artifacts"
    else if (← System.FilePath.pathExists "lakefile.toml") then
      pure "../artifacts"
    else
      throw <| IO.userError "EmitGoldenVectors.lean must be run from the probcert-frontier repo root or lean/ directory"
  IO.FS.createDirAll outDir
  let jsonPath := outDir / "golden_vectors.json"
  let shaPath := outDir / "golden_vectors.sha256"
  let bytes := json.toUTF8
  let digest := GoldenEmitter.sha256Hex bytes
  IO.FS.writeBinFile jsonPath bytes
  let shaLine := s!"{digest}  golden_vectors.json\n"
  IO.FS.writeBinFile shaPath shaLine.toUTF8
  IO.println s!"Emitted {GoldenEmitter.goldenCases.length} golden vectors -> {jsonPath} (sha256={digest})"
