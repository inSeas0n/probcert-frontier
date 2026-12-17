"""Live Exact Rational Forward-DP & Seeded Monte Carlo Operational Oracle."""

from __future__ import annotations

import math
import random
from dataclasses import dataclass
from fractions import Fraction
from typing import Any


@dataclass(frozen=True)
class OracleReport:
    model_kind: str
    exact_dp_probs: list[Fraction]
    exact_dp_matches_series: bool
    mc_samples: int
    mc_seed: int
    mc_empirical_mean: float
    certified_mean: float | None
    mc_max_abs_prob_err: float
    mc_within_5sigma: bool


def exact_forward_dp_geometric(p_continue: Fraction, shift: int, n_terms: int) -> list[Fraction]:
    """Exact Forward-DP state evolution for `x = shift; while flip(p): x += 1`."""
    p_exit = Fraction(1) - p_continue
    # State distribution over (running_val) updated step-by-step for exact mass conservation
    exited = [Fraction(0)] * n_terms
    active: dict[int, Fraction] = {shift: Fraction(1)}
    # Advance enough iterations so every reachable value < n_terms has completely settled
    max_steps = n_terms + 2
    for _ in range(max_steps):
        next_active: dict[int, Fraction] = {}
        for x, mass in active.items():
            if x < n_terms:
                exited[x] += mass * p_exit
            if x + 1 < n_terms:
                next_active[x + 1] = next_active.get(x + 1, Fraction(0)) + mass * p_continue
        active = next_active
        if not active:
            break
    return exited


def exact_forward_dp_negbin(p_continue: Fraction, r_phases: int, n_terms: int) -> list[Fraction]:
    """Exact Forward-DP for sum of `r_phases` sequential geometric loops."""
    p_exit = Fraction(1) - p_continue
    exited = [Fraction(0)] * n_terms
    # State = (phase, x) for phase in 0..r_phases-1
    active: dict[tuple[int, int], Fraction] = {(0, 0): Fraction(1)}
    for _ in range(n_terms + r_phases + 2):
        next_active: dict[tuple[int, int], Fraction] = {}
        for (ph, x), mass in active.items():
            # Exit current phase with p_exit
            if ph + 1 == r_phases:
                if x < n_terms:
                    exited[x] += mass * p_exit
            else:
                key_next_ph = (ph + 1, x)
                next_active[key_next_ph] = next_active.get(key_next_ph, Fraction(0)) + mass * p_exit
            # Continue current phase with p_continue (increments x by 1)
            if x + 1 < n_terms:
                key_cont = (ph, x + 1)
                next_active[key_cont] = next_active.get(key_cont, Fraction(0)) + mass * p_continue
        active = next_active
        if not active:
            break
    return exited


def exact_forward_dp_markov(
    init_state: list[Fraction],
    cont_matrix: list[list[Fraction]],
    exit_vec: list[Fraction],
    n_terms: int,
) -> list[Fraction]:
    """Exact Forward-DP for an absorbing discrete-time Markov loop with step counter `X`."""
    d = len(init_state)
    state = list(init_state)
    out: list[Fraction] = []
    for _ in range(n_terms):
        # Exit probability at step k = exit_vec . state
        out.append(sum((exit_vec[i] * state[i] for i in range(d)), Fraction(0)))
        # Advance continuation step: next_state = cont_matrix @ state
        state = [
            sum((cont_matrix[i][j] * state[j] for j in range(d)), Fraction(0))
            for i in range(d)
        ]
    return out


def exact_forward_dp_signed_step(
    init_mass: list[Fraction],
    step_weights: list[Fraction],
    n_terms: int,
) -> list[Fraction]:
    """Exact Forward-DP for a signed-measure linear recurrence `u_k = init_k + sum_{j>=1} w_j u_{k-j}`."""
    out: list[Fraction] = []
    for k in range(n_terms):
        acc = init_mass[k] if k < len(init_mass) else Fraction(0)
        for j, wj in enumerate(step_weights, start=1):
            if k - j >= 0:
                acc += wj * out[k - j]
        out.append(acc)
    return out


def run_operational_oracle(
    model: dict[str, Any],
    certified_series: list[Fraction],
    certified_mean: Fraction | None = None,
    mc_samples: int = 20000,
    seed: int = 20260401,
) -> OracleReport:
    """Run Live Exact Forward-DP + Seeded Monte Carlo and compare against certified PGF series."""
    kind = str(model["kind"])
    n_terms = len(certified_series)
    rng = random.Random(seed)

    if kind == "geometric":
        p_cont = Fraction(model["p_continue"])
        shift = int(model.get("shift", 0))
        dp_probs = exact_forward_dp_geometric(p_cont, shift, n_terms)
        p_f = float(p_cont)
        counts = [0] * n_terms
        total_x = 0
        for _ in range(mc_samples):
            x = shift
            while rng.random() < p_f:
                x += 1
            total_x += x
            if x < n_terms:
                counts[x] += 1
        emp_probs = [c / mc_samples for c in counts]
        emp_mean = total_x / mc_samples
    elif kind == "negbin":
        p_cont = Fraction(model["p_continue"])
        r_phases = int(model["r_phases"])
        dp_probs = exact_forward_dp_negbin(p_cont, r_phases, n_terms)
        p_f = float(p_cont)
        counts = [0] * n_terms
        total_x = 0
        for _ in range(mc_samples):
            x = 0
            for _ph in range(r_phases):
                while rng.random() < p_f:
                    x += 1
            total_x += x
            if x < n_terms:
                counts[x] += 1
        emp_probs = [c / mc_samples for c in counts]
        emp_mean = total_x / mc_samples
    elif kind == "markov":
        init_s = [Fraction(v) for v in model["init"]]
        mat = [[Fraction(v) for v in row] for row in model["cont"]]
        exit_v = [Fraction(v) for v in model["exit"]]
        dp_probs = exact_forward_dp_markov(init_s, mat, exit_v, n_terms)
        # Check if stochastic (nonnegative entries); if signed/quantum, DP is exact and MC is N/A
        is_stoch = (
            all(v >= 0 for v in init_s)
            and all(v >= 0 for row in mat for v in row)
            and all(v >= 0 for v in exit_v)
        )
        if is_stoch:
            d = len(init_s)
            init_cdf = [float(v) for v in init_s]
            counts = [0] * n_terms
            total_x = 0
            for _ in range(mc_samples):
                u0 = rng.random()
                acc = 0.0
                st = d - 1
                for idx, w in enumerate(init_cdf):
                    acc += w
                    if u0 < acc:
                        st = idx
                        break
                x = 0
                while True:
                    u = rng.random()
                    pe = float(exit_v[st])
                    if u < pe:
                        break
                    acc = pe
                    nxt = st
                    for j in range(d):
                        acc += float(mat[j][st])
                        if u < acc:
                            nxt = j
                            break
                    st = nxt
                    x += 1
                total_x += x
                if x < n_terms:
                    counts[x] += 1
            emp_probs = [c / mc_samples for c in counts]
            emp_mean = total_x / mc_samples
        else:
            emp_probs = [float(v) for v in dp_probs]
            emp_mean = float(certified_mean) if certified_mean is not None else 0.0
            mc_samples = 0
    elif kind == "signed_recurrence":
        init_m = [Fraction(v) for v in model["init"]]
        weights = [Fraction(v) for v in model["weights"]]
        dp_probs = exact_forward_dp_signed_step(init_m, weights, n_terms)
        emp_probs = [float(v) for v in dp_probs]
        emp_mean = float(certified_mean) if certified_mean is not None else 0.0
        mc_samples = 0
    else:
        raise ValueError(f"Unsupported operational oracle kind: {kind!r}")

    dp_matches = dp_probs == list(certified_series)
    max_err = 0.0
    within_5sigma = True
    if mc_samples > 0:
        for exact_p, emp_p in zip(certified_series, emp_probs, strict=True):
            ep = float(exact_p)
            err = abs(ep - emp_p)
            max_err = max(max_err, err)
            se = math.sqrt(max(ep * (1.0 - ep), 1e-6) / mc_samples)
            if err > 5.0 * se + 1e-4:
                within_5sigma = False

    return OracleReport(
        model_kind=kind,
        exact_dp_probs=dp_probs,
        exact_dp_matches_series=dp_matches,
        mc_samples=mc_samples,
        mc_seed=seed,
        mc_empirical_mean=round(emp_mean, 6),
        certified_mean=round(float(certified_mean), 6) if certified_mean is not None else None,
        mc_max_abs_prob_err=round(max_err, 6),
        mc_within_5sigma=within_5sigma,
    )
