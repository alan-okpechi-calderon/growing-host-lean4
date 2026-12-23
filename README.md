# growing-host-lean4

Lean 4 formalization spine for **"Tumour invasion fronts in a growing host"** (Alan Okpechi Calderón, Independent Researcher, `Okpechicalderon@gmail.com`), synced to revision 3 of the manuscript.

- **Toolchain:** Lean `v4.33.1`, Mathlib `v4.33.1`.
- **License:** MIT (Copyright © 2026 Alan Okpechi; see `LICENSE`).
- **Simulation code and data for the paper:** Zenodo, all-versions DOI [10.5281/zenodo.25549521](https://doi.org/10.5281/zenodo.25549521) (the paper's tables and figures were generated with version 2.1). That DOI archives the numerical code, not this Lean project.

## Paper

The final paper, "Tumour invasion fronts in a growing host: spreading, front coherence, pushed–pulled transitions, and radial geometry" (Alan Okpechi Calderón, Independent Researcher; preprint, not peer reviewed), is in [`paper/`](paper/), as a PDF with its LaTeX source. Paper DOI: [10.5281/zenodo.25552097](https://doi.org/10.5281/zenodo.25552097) (all versions: [10.5281/zenodo.25552096](https://doi.org/10.5281/zenodo.25552096)).

## What this is, and what it is not

This project is a **spine**, not a complete machine-checked formalization. It declares **zero** custom `axiom`s. The deep PDE analysis steps are stated as Lean theorems whose proofs are the placeholder `sorry`, all isolated in `GrowingHost/Deep.lean`. A `sorry` means the step is **not machine-checked**. Where the manuscript gives a pen-and-paper proof, that proof has not been verified by Lean, and the manuscript itself is an unrefereed preprint. Results that the manuscript lists as conditional, formal (non-rigorous) or conjectural are **not** stated as theorems here.

`#print axioms` (`Audit.lean`) reports only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) for clean declarations, plus `sorryAx` exactly when a declaration depends on one of the `sorry`s in `Deep.lean`.

### Counts (verified with `lake build`, 8714 jobs, 0 errors, and `lake env lean Audit.lean`)

- **106** audited theorems and lemmas
- **79** clean (no `sorryAx`)
- **27** `sorryAx`-dependent: the **15** `sorry` lemmas in `GrowingHost/Deep.lean`, plus **12** derived theorems in `GrowingHost/Main.lean`

## Build

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get   # optional: download Mathlib cache
lake build
lake env lean Audit.lean
```

## Modules

| Module | Own `sorry`s | Contents |
|---|---|---|
| `GrowingHost/Clocks.lean` | 0 | `GrowthLaw`, strain rate `γ(t)`, clocks `G_d`, `G`, `s`; closed forms for exponential, linear, logistic and Gompertz growth; logistic clock-shift constant `C_g = 80/3` for the benchmark law; **proved** lemma `int_sat_tail`: integrable saturation `∫(g∞ − g) < ∞` implies `(g∞ − g(t))·t → 0`. |
| `GrowingHost/Thresholds.lean` | 0 | Washout threshold `1/d`; Hermite spectrum `{1 − (n+1)γ}` and unstable-mode count; `m̄#(κ)`, `c#(κ)`; Case M2 entry equivalence and closed-form crossing times; neonatal 1D vs 3D split; Gaussian bottleneck arithmetic; strong-Allee threshold. |
| `GrowingHost/Stretching.lean` | 0 | Stretching factor `R(u)`: `R > 1`, strict monotonicity, limits; linearised-speed factorisation; exceedance ceiling `m̄#_eff`; level-set gauge identity. |
| `GrowingHost/Framework.lean` | 0 | Solution structures, initial-data hypotheses, fronts and widths, `λ_eff`, coherence levels `(C2)`, `(C2*)`, `(C3)`, `(C4)`. |
| `GrowingHost/Deep.lean` | 15 | The isolated deep PDE inputs (all `sorry`). |
| `GrowingHost/Main.lean` | 0 | Derives main theorems from `Deep.lean` plus the clean algebra/calculus. |
| `GrowingHost/Conjectures.lean` | 0 | Conjectural statements as unproved `def … : Prop`. Nothing here is proved or assumed. |
| `Audit.lean` | 0 | `#print axioms` for all 106 audited declarations. |

## Proved in Lean (clean) vs `sorry`-dependent

**Clean (79):** all of `Clocks`, `Thresholds`, `Stretching`, `Framework`, and `goal5_thm_pulled_dominance` in `Main.lean`. These are algebraic, spectral and calculus facts, for example `R(u) > 1`, the Hermite mode count, the Case M2 crossing-time formulae, the level-set gauge identity, and `int_sat_tail`. They formalize pieces of the paper's arguments, not the PDE theorems themselves.

**`sorry`-dependent (27):** every PDE-level statement. Treat these as *statements transcribed from the manuscript*, not as machine-checked proofs.

| # | Lean name | rev3 source | Status in Lean |
|---|---|---|---|
| 1 | `fkpp_heat_upper_1d` | Theorem (unbdd-spread)(a), 1D erfc bound | `sorry` |
| 2 | `fkpp_dirichlet_lower_1d` | Theorem (unbdd-spread)(c), d = 1 | `sorry` |
| 3 | `fkpp_saturating_speed_1d` | Theorem (sat-speed), Lagrangian part, 1D | `sorry` |
| 4 | `ode_washout_ceiling` | Theorem (washout-dichotomy)(a), Fisher–KPP case | `sorry` |
| 5 | `colson_weighted_L2_ceiling` | Theorem (colson-L2-d) | `sorry` |
| 6 | `fkpp_bernoulli_supersol` | Theorem (bern-sup) | `sorry` |
| 7 | `fkpp_log_gradient_bound` | Corollary (width)(b) via Theorem (loggrad) | `sorry` |
| 8 | `colson_log_energy_break` | Theorem (colson-break)(b), limsup breakthrough | `sorry` |
| 9 | `no_stationary_comoving` | Theorem (no-exact) | `sorry` |
| 10 | `fkpp_sat_bramson_1d` | Theorem (sat-radial)(a), O(1) form only | `sorry` |
| 11 | `colson_m2_dilution_bound` | Theorem (case-m2)(a) | `sorry` |
| 12 | `fkpp_bernoulli_subsol_d` | Lemma (bernoulli-sub) | `sorry` |
| 13 | `fkpp_spreading_d` | Theorem (unbdd-spread)(c) | `sorry` |
| 14 | `fkpp_sat_radial_d` | Theorem (sat-radial)(b), O(1) form only | `sorry` |
| 15 | `allee_extinct_comparison` | Proposition (allee)(a) | `sorry` |

Derived in `Main.lean` and depending on the above: `goal1_cor_exp`, `goal1_thm_sat_phys`, `goal1_cor_lin`, `goal3_thm_no_exact_1d`, `goal3_thm_C2_fails_exp`, `goal3_thm_sat_logistic_benchmark`, `goal3_thm_case_m2_entry`, `goal4_thm_washout_supercritical`, `goal4_thm_washout_critical`, `goal4_prop_allee_washout`, `goal5_thm_nonexist`, `goal5_thm_target2_exp`.

## Paper results and their Lean counterparts

| rev3 result | Lean |
|---|---|
| Lemma (bernoulli-sub) | `fkpp_bernoulli_subsol_d` (sorry) |
| Theorem (washout-dichotomy) (a) | `ode_washout_ceiling` (sorry; Fisher–KPP only, the Colson case is not formalized); supercritical decay `goal4_thm_washout_supercritical` (sorry-dependent) |
| Theorem (washout-dichotomy) (b) | `goal4_thm_washout_critical` (sorry-dependent) |
| Theorem (washout-dichotomy) (c) | not formalized |
| Proposition (curvature-slowdown) | not formalized |
| Theorem (hairtrigger) | partially: dip condition, `t_min` formula and stationarity arithmetic in `Thresholds.lean` (clean); persistence (a) not formalized |
| Proposition (allee) (a) | `allee_extinct_comparison` (sorry), `goal4_prop_allee_washout` (sorry-dependent) |
| Proposition (allee) (b) | not formalized (threshold and lower root defined in `Thresholds.lean`) |
| Theorem (unbdd-spread) (a) | `fkpp_heat_upper_1d` (sorry; 1D only) |
| Theorem (unbdd-spread) (b) | not formalized |
| Theorem (unbdd-spread) (c) | `fkpp_spreading_d` (sorry); d = 1 `fkpp_dirichlet_lower_1d`; exponential/linear 1D cases `goal1_cor_exp`, `goal1_cor_lin` (sorry-dependent) |
| Theorem (sat-speed) | `fkpp_saturating_speed_1d` (sorry), `goal1_thm_sat_phys` (sorry-dependent) |
| Theorem (sat-radial) (a) | `fkpp_sat_bramson_1d`, `goal3_thm_sat_logistic_benchmark` (sorry-dependent); **O(1) delay only** |
| Theorem (sat-radial) (b) | `fkpp_sat_radial_d` (sorry); O(1) delay and (C2*); the width limit is not formalized |
| Theorem (bern-sup) | `fkpp_bernoulli_supersol` (sorry) |
| Corollary (crossover) | not formalized |
| Theorem (loggrad) | only through `fkpp_log_gradient_bound` (sorry) |
| Corollary (width) (b) | `fkpp_log_gradient_bound` (sorry) |
| Theorem (behind) | not formalized |
| Proposition (smooth-sat) | not formalized |
| Theorem (no-exact) | `no_stationary_comoving` (sorry), `goal3_thm_no_exact_1d`, `goal5_thm_nonexist` (sorry-dependent); half-line Neumann variant not formalized |
| Theorem (dichotomy) (a) | `goal3_thm_C2_fails_exp` (sorry-dependent; exponential growth only) |
| Theorem (dichotomy) (b), (c) | not formalized |
| Proposition (spectral) | partially: eigenvalue sign and mode count in `Thresholds.lean` (clean); self-adjointness and spectrum not formalized |
| Proposition (adiabatic) | not formalized |
| Theorem (colson-L2-d) | `colson_weighted_L2_ceiling` (sorry) |
| Proposition (frozen) | not formalized |
| Theorem (colson-break) (a) | not formalized |
| Theorem (colson-break) (b) | `colson_log_energy_break` (sorry) |
| Theorem (colson-break) (c) | `goal5_thm_target2_exp` (sorry-dependent; exponential growth only, linear growth not formalized) |
| Proposition (m1-pin) | not formalized |
| Theorem (R-law) | `R_gt_one`, `R_strictMonoOn`, `R_tendsto_zero_right`, `R_tendsto_atTop`, `expGrowth_linearised_speed_eq_R` (clean); expansion (b) and linear-growth (d) not formalized |
| Theorem (barrier) (a) | ceiling algebra in `Stretching.lean`, `goal5_thm_pulled_dominance` (clean; assumes `c* ≤ c#` from the companion paper through `StaticColsonSpeed`; covers only `m̄#(κ) < m̄`) |
| Theorem (barrier) (b) | only the barrier speed `cBar` is defined; the upper-solution inequality is not formalized |
| Proposition (adjoint) (formal) | only the gauge identity `level_set_gauge_identity` (clean) |
| Theorem (case-m2) (a) | `colson_m2_dilution_bound` (sorry) |
| Theorem (case-m2) (b) | not formalized |
| Theorem (case-m2) (c) | `goal3_thm_case_m2_entry` (sorry-dependent), crossing times in `Thresholds.lean` (clean) |
| Conjectures (sigmoid), (c3), (colson-pulled), (p2p) | `LogisticSigmoidProfileConjecture`, `SharpC3CoherenceConjecture`, `ColsonPulledSpreadingConjecture`, `PushedToPulledTransitionConjecture`, `ColsonM1SaturatingCoherenceConjecture` (unproved `Prop`s) |
| Sharp additive shift `c_{*,d} + 2C_g + o(1)` (conditional/conjectural in rev3) | `SharpAdditiveShiftConjecture` (unproved `Prop`) |

## Changes made to match revision 3

- `fkpp_sat_bramson_1d` and `goal3_thm_sat_logistic_benchmark` previously concluded the sharp shift `x_f(t;1/2) − (2t − (3/2) ln t) → c_* + 2C_g`. Revision 3 proves only `2t − (3/2) ln t + O(1)` and lists the sharp additive constant as conditional/conjectural, so both now state the O(1) form, and the sharp shift is recorded only as `SharpAdditiveShiftConjecture`.
- Revision 3 notes that integrable saturation already implies `(g∞ − g(t))·t → 0`. This implication is now proved (`int_sat_tail`), and the redundant hypothesis was removed from `fkpp_sat_bramson_1d`, `fkpp_sat_radial_d` and the logistic benchmark.
- Docstrings were updated to revision 3: `CoherenceC2` (width-based operational criterion, not the full Berestycki–Hamel definition), `colson_log_energy_break` (limsup breakthrough for compactly supported data), `colson_weighted_L2_ceiling` (finite-energy hypothesis), the pushed-to-pulled conjecture (densities with `c* > c₀`), and labels now refer to revision 3.
