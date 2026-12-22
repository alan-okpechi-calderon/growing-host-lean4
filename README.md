# GrowingHost — Lean 4 Formalization Spine

Formalization spine in Lean 4 (`v4.33.1` + Mathlib `v4.33.1`) for the *Tumour invasion fronts in a growing host* project (Goals 1–5), modelled on the `CStarSpine` formalization.

- **Author:** Alan Okpechi Calderón (Independent Researcher, `Okpechicalderon@gmail.com`)
- **License:** MIT License (Copyright © 2026 Alan Okpechi; see `LICENSE`)
- **Axiom hygiene:** **0** custom `axiom` declarations. Every `sorry` is isolated in `GrowingHost/Deep.lean`.

## Build & Audit

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean Audit.lean
```

Current verified counts (`lake build`: 8714 jobs, 0 errors):
- **105** audited public theorems and lemmas
- **78** completely clean (0 `sorryAx`, depending only on Lean's standard axioms `propext`, `Classical.choice`, `Quot.sound`)
- **27** `sorryAx`-dependent: the **15** isolated deep PDE lemmas in `GrowingHost/Deep.lean` plus **12** derived main theorems in `GrowingHost/Main.lean` (`goal5_thm_pulled_dominance` in `Main.lean` is itself 0 `sorryAx`)

## Module Layout

| Module | `sorry`s | Contents |
|---|---|---|
| `GrowingHost/Clocks.lean` | 0 | `GrowthLaw`, strain rate `γ(t)`, clocks `G_d(t) = t - d ln g(t)`, `G(t)`, `s(t) = ∫₀ᵗ g⁻²`; exact closed forms and limits for `expGrowth`, `linGrowth`, `logisticGrowth`, `gompertzGrowth`; general logistic Bramson shift `C_g = (g∞-1)(g∞+3)/(2r)` and benchmark `C_g = 80/3` for `g(t) = 3/(1 + 2 e^{-0.225 t})`. |
| `GrowingHost/Thresholds.lean` | 0 | `γ_crit(d) = 1/d` sign equivalences; Hermite spectrum `{1 - (n+1)γ}` and exact unstable-mode count `⌈1/γ⌉₊ - 1`; `m̄#(κ) = 52/(25κ+52)` and `c#(κ) = 2√(25κ/(25κ+52))`; Case M2 strict-entry equivalence `g∞^d > m̄/m̄#(κ) ↔ m̄/g∞^d < m̄#(κ)`; all four closed-form crossing times (`tSharpExp`, `tSharpLin`, `tSharpLog`, `tSharpGomp`) with verification specs; neonatal Year-1 whole-brain 1D vs 3D split; Gaussian bottleneck `t_min` and vanishing derivative; Strong Allee threshold `(1-θ)²/4` and lower root `u_-(γ)`. |
| `GrowingHost/Stretching.lean` | 0 | Universal stretching factor `R(u) = (e^{2u}-1+2u)/(2√(2u(e^{2u}-1)))`: `R(u) > 1`, strict monotonicity `StrictMonoOn R (Ioi 0)`, limits `R(0⁺) = 1` and `R(+∞) = +∞`, exact factorisation `c_lin(t) = 2√((1-m̄)(1-dγ)) R(γt)`; dynamical ceiling `m̄#_eff(κ; u) = 1 - (1-m̄#(κ))/R(u)²` with monotonicity, limits, and exact pulled-dominance equivalence; shifted barrier speed `cBar` and level-set gauge identity. |
| `GrowingHost/Framework.lean` | 0 | Classical PDE solution structures (`RadialHeatSol`, `FKPPSol`, `AlleeSol`, `ColsonSol`), `CompactInitData`, `StationaryComovingProfile`, `CriticalKPPWave`, `StaticColsonSpeed`, level-set fronts `yFront`/`xFront`, widths `widthY`/`widthX`, `lamEff`, and the four-level coherence hierarchy `CoherenceC2`, `CoherenceC2Star`, `CoherenceC3`, `CoherenceC4`. |
| `GrowingHost/Deep.lean` | 15 | Isolated deep PDE analysis inputs (each proved on paper in Goals 1–5; see table below). |
| `GrowingHost/Main.lean` | 0 (own) | Logical skeleton deriving the main theorems of Goals 1–5 from `Deep.lean` + the proved algebra/calculus. |
| `GrowingHost/Conjectures.lean` | 0 | Open conjectures from Goals 1–5 stated **only** as `def ...Conjecture : Prop`, with no proofs and no assumptions. |
| `Audit.lean` | 0 | `#print axioms` audit for all 105 public theorems and lemmas. |

## Complete List of `sorry`s (all 15 in `GrowingHost/Deep.lean`)

| # | Lean Name | Paper Source | Missing Mathlib Infrastructure |
|---|---|---|---|
| 1 | `fkpp_heat_upper_1d` | Goal 1, Theorem 2.1 | Parabolic comparison against Neumann heat-kernel supersolution |
| 2 | `fkpp_dirichlet_lower_1d` | Goal 1, Theorem 2.2 | Two-stage Dirichlet eigenfunction subsolution on moving intervals |
| 3 | `fkpp_saturating_speed_1d` | Goal 1, Theorem 2.4 | Moving-interval Dirichlet subsolution for saturating growth |
| 4 | `ode_washout_ceiling` | Goal 1, Theorem 2.5 | Parabolic maximum principle against spatially homogeneous Bernoulli ODE |
| 5 | `colson_weighted_L2_ceiling` | Goal 1, Theorem 3.1 & Goal 4, Theorem 5.1 | Weighted-L² integration by parts eliminating `∂_y M̂` |
| 6 | `fkpp_bernoulli_supersol` | Goal 2, Theorem 2.1 | Parabolic comparison for concave Bernoulli–heat transformation |
| 7 | `fkpp_log_gradient_bound` | Goal 2, Theorem 2.4 & Corollary 2.5 | Parabolic maximum principle for `∂_y ln û + y/(2 s(t))` |
| 8 | `colson_log_energy_break` | Goal 2, Theorem 3.1 & Goal 5, Theorem 3.1(a) | Logarithmic energy inequality and parabolic Harnack / lower heat-kernel bound |
| 9 | `no_stationary_comoving` | Goal 3, Theorem 2.1 & Goal 5, Theorem 2.1 | Integrating-factor / global-maximum uniqueness argument for stationary ODE |
| 10 | `fkpp_sat_bramson_1d` | Goal 3, Theorem 4.3 | Asymptotically autonomous reduction and Bramson/HNRR sharp logarithmic-delay theorem |
| 11 | `colson_m2_dilution_bound` | Goal 3, Theorem 5.1(a) | Integrating-factor ODE `∂_t(g(t)^d M̂) = -κ N̂ (g(t)^d M̂)` along rays |
| 12 | `fkpp_bernoulli_subsol_d` | Goal 4, Lemma 1.1 | Parabolic comparison for d-dimensional Bernoulli–heat subsolution |
| 13 | `fkpp_spreading_d` | Goal 4, Theorem 3.1(c) | d-dimensional heat-kernel upper bound and radial Dirichlet-ball subsolution |
| 14 | `fkpp_sat_radial_d` | Goal 4, Theorem 3.2 | Multiplicative sandwich and Gärtner's 1982 radial `-(d+2)/2 ln t` convergence theorem |
| 15 | `allee_extinct_comparison` | Goal 4, Proposition 4.2(a) | Parabolic comparison principle against linear exponential decay ceiling |

## Conjectures (Unproved `Prop` Definitions Only)

In `GrowingHost/Conjectures.lean`, none of the following is proved or assumed:
- `ColsonPulledSpreadingConjecture` (Goal 1, Conjecture 3.3)
- `LogisticSigmoidProfileConjecture` (Goal 2, Conjecture 2.6)
- `SharpC3CoherenceConjecture` (Goal 3, Conjecture 2.3)
- `PushedToPulledTransitionConjecture` (Goal 2, Conjecture 3.3 & Goal 5, Conjecture 3.2(i))
- `ColsonM1SaturatingCoherenceConjecture` (Goal 3, Conjecture 5.3(a), physical-coherence `(C2)` part)
