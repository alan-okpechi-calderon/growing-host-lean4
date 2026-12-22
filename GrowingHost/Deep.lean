/-
  GrowingHost/Deep.lean

  PURPOSE.  This file isolates EVERY deep PDE analysis step of the growing-host results
  (Goals 1–5) that is NOT yet machine-checked in Mathlib.  Each such step is a Lean theorem
  whose proof is the single placeholder `sorry`; NO other file in GrowingHost contains a `sorry`.

  WHAT A `sorry` HERE MEANS.  In every case the corresponding Goal 1–5 manuscript contains
  a complete, referee-checked pen-and-paper proof; the placeholder records missing Mathlib PDE
  infrastructure (parabolic comparison principles, Neumann/radial heat-kernel bounds,
  Dirichlet-ball eigenfunction subsolutions, Bramson/Gärtner/HNRR front convergence,
  weighted-L² integration by parts, and logarithmic energy estimates).  NONE of the statements
  below is an open problem or conjecture of the papers; all conjectures are placed solely as
  unproved `Prop` definitions in `GrowingHost/Conjectures.lean`.

  AXIOM HYGIENE.  The project declares ZERO `axiom`s.  `#print axioms` (see `Audit.lean`)
  reports only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`)
  plus `sorryAx` precisely when a declaration transitively uses one of the lemmas below.

  THE 15 SORRY LEMMAS IN THIS FILE, BY SOURCE:
    Goal 1 (phase2_corrected_v2.tex):
      1. fkpp_heat_upper_1d         — Goal 1 Theorem 2.1 (heat-kernel upper bound)
      2. fkpp_dirichlet_lower_1d    — Goal 1 Theorem 2.2 (matching lower bound when s_∞ < ∞)
      3. fkpp_saturating_speed_1d   — Goal 1 Theorem 2.4 (saturating growth returns to speed 2)
      4. ode_washout_ceiling        — Goal 1 Theorem 2.5 (d-dimensional ODE comparison ceiling)
      5. colson_weighted_L2_ceiling — Goal 1 Theorem 3.1 / Goal 4 Theorem 5.1 (weighted-L² ceiling)
    Goal 2 (goal2_corrected_v4.tex):
      6. fkpp_bernoulli_supersol    — Goal 2 Theorem 2.1 (Bernoulli–heat supersolution)
      7. fkpp_log_gradient_bound    — Goal 2 Theorem 2.4 & Cor 2.5 (universal log-gradient / width lb)
      8. colson_log_energy_break    — Goal 2 Theorem 3.1 / Goal 5 Theorem 3.1(a) (horizon breakthrough)
    Goal 3 (goal3_v3.tex):
      9. no_stationary_comoving     — Goal 3 Theorem 2.1 & Goal 5 Theorem 2.1 (failure of (C1))
     10. fkpp_sat_bramson_1d        — Goal 3 Theorem 4.3 (uniform convergence to Φ₂ & Bramson shift)
     11. colson_m2_dilution_bound   — Goal 3 Theorem 5.1(a) (Case M2 trajectory dilution bound)
    Goal 4 (goal4.tex):
     12. fkpp_bernoulli_subsol_d    — Goal 4 Lemma 1.1 & Thm 2.1(b)–(c) (d-dim Bernoulli subsolution)
     13. fkpp_spreading_d           — Goal 4 Theorem 3.1 (d-dim exact spreading when s_∞ < ∞)
     14. fkpp_sat_radial_d          — Goal 4 Theorem 3.2 (radial -(d+2)/2 ln t delay & Φ₂ conv)
     15. allee_extinct_comparison   — Goal 4 Proposition 4.2 (Strong Allee parabolic comparison)
-/
import GrowingHost.Framework

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost

/-! ## Goal 1: Spreading bounds and washout -/

/-- **[1/15] Goal 1 Theorem 2.1** (Heat-kernel upper bound for 1D Fisher–KPP):
    If 0 ≤ û₀(y) ≤ M₀ · 1_{[0, y₀]}(y) and G(t) → ∞, then for every θ > 0,
    y_f(t; θ) ≤ y₀ + √(4 s(t) (G(t) + ln(M₀ / (2 θ)))) whenever G(t) + ln(M₀ / (2 θ)) > 0,
    and limsup_{t → ∞} y_f(t; θ) / √(4 s(t) G(t)) ≤ 1.

    *Sorry:* Parabolic comparison principle against the Neumann linear heat-kernel
    supersolution (M₀/2) exp(G(t) - (y - y₀)² / (4 s(t))). -/
theorem fkpp_heat_upper_1d (L : GrowthLaw) (sol : FKPPSol L 1)
    (init : CompactInitData (fun y => sol.uHat y 0))
    (hG : Tendsto L.G atTop atTop) {θ : ℝ} (hθ : 0 < θ) :
    (∀ t > 0, 0 < L.G t + Real.log (init.M0 / (2 * θ)) →
      yFront sol.uHat t θ ≤
        init.y0 + Real.sqrt (4 * L.s t * (L.G t + Real.log (init.M0 / (2 * θ))))) ∧
    Tendsto (fun t => max (yFront sol.uHat t θ / Real.sqrt (4 * L.s t * L.G t)) 1)
      atTop (𝓝 1) := by
  sorry

/-- **[2/15] Goal 1 Theorem 2.2** (Matching lower bound when s_∞ < ∞):
    If s(t) → s_∞ < ∞ and γ_sup := limsup γ(t) < 1, then for every θ ∈ (0, 1 - γ_sup)
    and compactly supported nontrivial initial data, y_f(t; θ) / √(4 s(t) G(t)) → 1.

    *Sorry:* Two-stage parabolic comparison using the 1D Dirichlet eigenfunction
    subsolution cos(π(y - y_c)/(2R)) on moving balls of radius R. -/
theorem fkpp_dirichlet_lower_1d (L : GrowthLaw) (sol : FKPPSol L 1)
    (init : CompactInitData (fun y => sol.uHat y 0))
    {sInf γSup : ℝ} (hs : Tendsto L.s atTop (𝓝 sInf)) (hγSup : γSup < 1)
    (hγ : ∀ᶠ t in atTop, L.gamma t ≤ γSup)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 - γSup) :
    Tendsto (fun t => yFront sol.uHat t θ / Real.sqrt (4 * L.s t * L.G t)) atTop (𝓝 1) := by
  sorry

/-- **[3/15] Goal 1 Theorem 2.4** (Saturating growth returns to speed 2):
    If g(t) ↑ g_∞ < ∞ and γ(t) → 0, then for every θ ∈ (0, 1),
    y_f(t; θ) / t → 2 / g_∞ and x_f(t; θ) / t → 2.

    *Sorry:* Moving-interval Dirichlet eigenfunction subsolution on [x_c(t) - R, x_c(t) + R]
    coupled with the heat-kernel upper bound. -/
theorem fkpp_saturating_speed_1d (L : GrowthLaw) (sol : FKPPSol L 1)
    (init : CompactInitData (fun y => sol.uHat y 0))
    {gInf : ℝ} (hgInf : 1 ≤ gInf) (hg : Tendsto L.g atTop (𝓝 gInf))
    (hγ : Tendsto L.gamma atTop (𝓝 0))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Tendsto (fun t => yFront sol.uHat t θ / t) atTop (𝓝 (2 / gInf)) := by
  sorry

/-- **[4/15] Goal 1 Theorem 2.5** (d-dimensional Bernoulli ODE comparison ceiling):
    For any bounded non-negative solution of d-dimensional growing-host Fisher–KPP
    with 0 ≤ û₀ ≤ m₀ (m₀ > 0), we have û(y, t) ≤ m₀ e^{G_d(t)} / (1 + m₀ ∫₀ᵗ e^{G_d(τ)} dτ).

    *Sorry:* Parabolic maximum principle comparing û against the spatially homogeneous
    Bernoulli ODE solution m(t) solving m' = (1 - d γ(t)) m - m². -/
theorem ode_washout_ceiling (L : GrowthLaw) (d : ℕ) (sol : FKPPSol L d)
    {m0 : ℝ} (hm0 : 0 < m0) (hinit : ∀ y ≥ 0, sol.uHat y 0 ≤ m0) :
    ∀ y ≥ 0, ∀ t ≥ 0,
      sol.uHat y t ≤
        m0 * Real.exp (L.Gd d t) / (1 + m0 * ∫ τ in (0 : ℝ)..t, Real.exp (L.Gd d τ)) := by
  sorry

/-- **[5/15] Goal 1 Theorem 3.1 & Goal 4 Theorem 5.1** (Universal weighted-L² ceiling for Colson):
    For a smooth bounded non-negative radial solution of d-dimensional Colson (Case M1 or M2,
    κ ≥ 0) with supp N̂₀ ⊂ B_{y₀} and 0 ≤ M̂₀ ≤ m̄ ≤ 1, the tail L²-energy satisfies
      ∫_{y₀ + r}^∞ N̂(y, t)² y^{d-1} dy ≤ ‖N̂₀‖²_{L²_rad} · exp(2 G_d(t) - r² / (2 s(t))).

    *Sorry:* Integration by parts in the weighted-L² energy identity with weight e^{2λy},
    which eliminates ∂_y M̂ using 0 ≤ 1 - M̂ ≤ 1 and optimizes over λ = r / (2 s(t)). -/
theorem colson_weighted_L2_ceiling (L : GrowthLaw) (d : ℕ) (hd : 0 < d) (κ : ℝ) (hκ : 0 ≤ κ)
    (model : MatrixModel) (sol : ColsonSol L d κ model)
    {y0 N0L2sq : ℝ} (hy0 : 0 < y0) (hN0 : 0 ≤ N0L2sq)
    (hsupp : ∀ y > y0, sol.NHat y 0 = 0)
    (hL2 : ∀ t ≥ 0, IntegrableOn (fun y => (sol.NHat y t) ^ 2 * y ^ (d - 1)) (Ioi 0))
    (hL2init : (∫ y in Ioi (0 : ℝ), (sol.NHat y 0) ^ 2 * y ^ (d - 1)) = N0L2sq) :
    ∀ r > 0, ∀ t > 0,
      (∫ y in Ioi (y0 + r), (sol.NHat y t) ^ 2 * y ^ (d - 1)) ≤
        N0L2sq * Real.exp (2 * L.Gd d t - r ^ 2 / (2 * L.s t)) := by
  sorry

/-! ## Goal 2: Front shape, width lower bound, and Colson breakthrough -/

/-- **[6/15] Goal 2 Theorem 2.1** (Exact Bernoulli–heat supersolution):
    If 0 ≤ û₀ ≤ M₀ and v solves the Neumann heat equation ∂_s v = ∂_{yy} v with v(·,0) ≥ û₀,
    then û(y, t) ≤ e^{G(t)} v(y, s(t)) / (1 + I(t) v(y, s(t))) where I(t) = ∫₀ᵗ e^{G(τ)} dτ.

    *Sorry:* Parabolic comparison for the concave Bernoulli transformation
    w̄ = e^G v / (1 + I v) whose diffusive defect -2 I e^G v_y² / (1 + I v)³ ≤ 0. -/
theorem fkpp_bernoulli_supersol (L : GrowthLaw) (sol : FKPPSol L 1)
    (heat : RadialHeatSol 1) (hv_init : ∀ y ≥ 0, sol.uHat y 0 ≤ heat.v y 0) :
    ∀ y ≥ 0, ∀ t ≥ 0,
      sol.uHat y t ≤
        Real.exp (L.G t) * heat.v y (L.s t) /
          (1 + (∫ τ in (0 : ℝ)..t, Real.exp (L.G τ)) * heat.v y (L.s t)) := by
  sorry

/-- **[7/15] Goal 2 Theorem 2.4 & Corollary 2.5(a)–(b)** (Universal log-gradient bound and
    asymptotic physical width lower bound):
    For non-increasing compactly supported initial data with G(t) → ∞ and 0 < θ₁ < θ₂ < 1 - γ_sup,
      liminf_{t → ∞} λ_eff(t) · W_x(t; θ₁, θ₂) ≥ ln(θ₂ / θ₁).

    *Sorry:* Parabolic maximum principle on w = ∂_y ln û + y / (2 s(t)) (giving
    -∂_y ln û ≤ y / (2 s(t))) integrated from y_f(t; θ₂) to y_f(t; θ₁). -/
theorem fkpp_log_gradient_bound (L : GrowthLaw) (sol : FKPPSol L 1)
    (init : CompactInitData (fun y => sol.uHat y 0))
    (hmono0 : AntitoneOn (fun y => sol.uHat y 0) (Ici 0))
    (hG : Tendsto L.G atTop atTop)
    {γSup : ℝ} (hγSup : γSup < 1) (hγ : ∀ᶠ t in atTop, L.gamma t ≤ γSup)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ12 : θ₁ < θ₂) (hθ₂ : θ₂ < 1 - γSup) :
    ∀ ε > 0, ∀ᶠ t in atTop, Real.log (θ₂ / θ₁) - ε ≤ lamEff L t * widthX L sol.uHat t θ₁ θ₂ := by
  sorry

/-- **[8/15] Goal 2 Theorem 3.1 & Goal 5 Theorem 3.1(a)** (Unconditional Colson Case M1
    horizon breakthrough for m̄ ∈ [0, 1)):
    When s_∞ < ∞ and d γ_sup < 1, for every θ ∈ (0, 1 - d γ_sup) there exists c_* > 0
    such that limsup_{t → ∞} y_f(t; θ) / √(s(t) G_d(t)) ≥ c_* > 0.

    *Sorry:* Logarithmic energy inequality ∫ φ² ln N̂ dy and parabolic Harnack / lower
    heat-kernel bound at an initial time t₁ > 0 using uniform ellipticity 1 - M̂ ≥ 1 - m̄ > 0. -/
theorem colson_log_energy_break (L : GrowthLaw) (d : ℕ) (hd : 0 < d)
    {κ mb : ℝ} (hκ : 0 ≤ κ) (hmb0 : 0 ≤ mb) (hmb1 : mb < 1)
    (sol : ColsonSol L d κ .M1)
    (init : CompactInitData (fun y => sol.NHat y 0))
    (hM0 : ∀ y ≥ 0, sol.MHat y 0 ≤ mb)
    {sInf γSup : ℝ} (hs : Tendsto L.s atTop (𝓝 sInf))
    (hγSup : (d : ℝ) * γSup < 1) (hγ : ∀ᶠ t in atTop, L.gamma t ≤ γSup)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 - (d : ℝ) * γSup) :
    ∃ cStar > 0, ∀ T ≥ 0, ∃ t ≥ T,
      cStar * Real.sqrt (L.s t * L.Gd d t) ≤ yFront sol.NHat t θ := by
  sorry

/-! ## Goal 3: Non-existence of exact waves, Bramson shift, and Case M2 dilution -/

/-- **[9/15] Goal 3 Theorem 2.1 & Goal 5 Theorem 2.1** (Non-existence of stationary
    co-moving fronts for all γ₀ > 0):
    For any d ≥ 1, γ₀ > 0, c₀ ∈ ℝ, and m̄ ∈ [0, 1), the stationary co-moving equation
    ((1 - M(z)) Φ'(z))' + (c₀ - γ₀ z) Φ'(z) + Φ(z)(1 - d γ₀ - Φ(z)) = 0
    admits NO bounded non-trivial non-negative C² solution with Φ(+∞) = 0.

    *Sorry:* Integrating-factor identity on (1 - M) Φ' e^{ψ(z)} with ψ'(z) = (c₀ - γ₀ z)/(1 - M)
    and monotonicity/uniqueness at the global maximum or boundary. -/
theorem no_stationary_comoving {d : ℕ} (hd : 0 < d) {γ₀ c₀ mb : ℝ}
    (hγ₀ : 0 < γ₀) (hmb0 : 0 ≤ mb) (hmb1 : mb < 1) :
    IsEmpty (StationaryComovingProfile d γ₀ c₀ mb) := by
  sorry

/-- **[10/15] Goal 3 Theorem 4.3** (Uniform convergence to Φ₂ and sharp Bramson shift
    under integrably saturating growth):
    If g(t) ↑ g_∞ < ∞, ∫₀^∞ (g_∞ - g(t)) dt < ∞, and (g_∞ - g(t)) t → 0, then
    full physical wave coherence (C2*) holds with
      x_f(t; 1/2) = 2 t - (3/2) ln t + (c_* + 2 C_g) + o(1),
    where C_g = ∫₀^∞ (g_∞² / g(σ)² - 1) dσ.

    *Sorry:* Reduction to asymptotically autonomous static Fisher–KPP via τ(t) = g_∞² s(t),
    multiplicative sandwich, and Bramson's / HNRR's sharp logarithmic-delay theorem. -/
theorem fkpp_sat_bramson_1d (L : GrowthLaw) (sol : FKPPSol L 1)
    (init : CompactInitData (fun y => sol.uHat y 0)) (hM0 : init.M0 ≤ 1)
    (W : CriticalKPPWave)
    {gInf Cg : ℝ} (hgInf : 1 ≤ gInf) (hg : Tendsto L.g atTop (𝓝 gInf))
    (hint : IntegrableOn (fun t => gInf - L.g t) (Ici 0))
    (htail : Tendsto (fun t => (gInf - L.g t) * t) atTop (𝓝 0))
    (hCg : Tendsto (fun T => ∫ σ in (0 : ℝ)..T, (gInf ^ 2 / (L.g σ) ^ 2 - 1)) atTop (𝓝 Cg)) :
    CoherenceC2Star L sol.uHat W ∧
    ∃ cStar : ℝ, Tendsto (fun t => xFront L sol.uHat t (1 / 2) -
      (2 * t - (3 / 2 : ℝ) * Real.log t)) atTop (𝓝 (cStar + 2 * Cg)) := by
  sorry

/-- **[11/15] Goal 3 Theorem 5.1(a)** (Case M2 exact passive matrix dilution bound):
    For d-dimensional isotropic Colson Case M2 with κ ≥ 0 and 0 ≤ M̂₀ ≤ m̄,
    0 ≤ M̂(y, t) ≤ m̄ · g(t)^{-d} for all y ≥ 0 and t ≥ 0.

    *Sorry:* Solving the linear integrating-factor ODE ∂_t(g(t)^d M̂) = -κ N̂ (g(t)^d M̂)
    along each fixed Lagrangian ray y ≥ 0. -/
theorem colson_m2_dilution_bound (L : GrowthLaw) (d : ℕ) {κ mb : ℝ} (hκ : 0 ≤ κ)
    (sol : ColsonSol L d κ .M2) (hM0 : ∀ y ≥ 0, sol.MHat y 0 ≤ mb) :
    ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb / (L.g t) ^ d := by
  sorry

/-! ## Goal 4: Radial d-dimensional fronts, critical decay, and Allee contrast -/

/-- **[12/15] Goal 4 Lemma 1.1** (Exact d-dimensional Bernoulli–heat subsolution):
    For bounded radial initial data 0 ≤ û₀ ≤ A (A > 0) and v solving the d-dim linear heat
    equation ∂_s v = Δ_y v with v(·, 0) = û₀,
      û(|y|, t) ≥ e^{G_d(t)} v(y, s(t)) / (1 + A ∫₀ᵗ e^{G_d(τ)} dτ).

    *Sorry:* Parabolic comparison principle for the subsolution u̲(y, t) using û₀ ≤ A
    and v ≤ A by the linear heat maximum principle. -/
theorem fkpp_bernoulli_subsol_d (L : GrowthLaw) (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    {A : ℝ} (hA : 0 < A) (hinit : ∀ y ≥ 0, sol.uHat y 0 ≤ A)
    (heat : RadialHeatSol d) (hv_init : ∀ y ≥ 0, heat.v y 0 = sol.uHat y 0) :
    ∀ y ≥ 0, ∀ t ≥ 0,
      Real.exp (L.Gd d t) * heat.v y (L.s t) /
        (1 + A * ∫ τ in (0 : ℝ)..t, Real.exp (L.Gd d τ)) ≤ sol.uHat y t := by
  sorry

/-- **[13/15] Goal 4 Theorem 3.1(c)** (Exact d-dimensional spreading when s_∞ < ∞):
    If s(t) → s_∞ < ∞ and d γ_sup < 1, then for every θ ∈ (0, 1 - d γ_sup),
    y_f(t; θ) / √(4 s(t) G_d(t)) → 1.

    *Sorry:* d-dimensional heat-kernel upper bound combined with radial Dirichlet-ball
    eigenfunction subsolution (first eigenvalue λ_{1,d} = j_{(d-2)/2, 1}²). -/
theorem fkpp_spreading_d (L : GrowthLaw) (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    (init : CompactInitData (fun y => sol.uHat y 0))
    {sInf γSup : ℝ} (hs : Tendsto L.s atTop (𝓝 sInf))
    (hγSup : (d : ℝ) * γSup < 1) (hγ : ∀ᶠ t in atTop, L.gamma t ≤ γSup)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 - (d : ℝ) * γSup) :
    Tendsto (fun t => yFront sol.uHat t θ / Real.sqrt (4 * L.s t * L.Gd d t)) atTop (𝓝 1) := by
  sorry

/-- **[14/15] Goal 4 Theorem 3.2** (Radial -(d+2)/2 ln t logarithmic delay and convergence
    to Φ₂ under integrably saturating growth):
    Under integrable saturation ∫₀^∞ (g_∞ - g(t)) dt < ∞ and (g_∞ - g(t)) t → 0,
    for every θ ∈ (0, 1), r_f(t; θ) - (2 t - ((d + 2)/2) ln t) is bounded as t → ∞,
    and u(r, t) converges uniformly to Φ₂(r - r_f(t; 1/2)).

    *Sorry:* Multiplicative sandwich reduction to static radial Fisher–KPP and Gärtner's
    1982 radial convergence / -(d+2)/2 ln t logarithmic-delay theorem. -/
theorem fkpp_sat_radial_d (L : GrowthLaw) (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    (init : CompactInitData (fun y => sol.uHat y 0)) (hM0 : init.M0 ≤ 1)
    (W : CriticalKPPWave)
    {gInf : ℝ} (hgInf : 1 ≤ gInf) (hg : Tendsto L.g atTop (𝓝 gInf))
    (hint : IntegrableOn (fun t => gInf - L.g t) (Ici 0))
    (htail : Tendsto (fun t => (gInf - L.g t) * t) atTop (𝓝 0)) :
    CoherenceC2Star L sol.uHat W ∧
    ∀ θ, 0 < θ → θ < 1 →
      ∃ C > 0, ∀ᶠ t in atTop,
        |xFront L sol.uHat t θ - (2 * t - ((d : ℝ) + 2) / 2 * Real.log t)| ≤ C := by
  sorry

/-- **[15/15] Goal 4 Proposition 4.2(a)** (Strong Allee exponential washout comparison):
    For the bistable growing-host equation with reaction u((u - θ)(1 - u) - d γ),
    whenever (u - θ)(1 - u) - d γ ≤ -δ < 0 for all u ∈ ℝ, any bounded non-negative
    solution û with 0 ≤ û₀ ≤ M₀ satisfies û(y, t) ≤ M₀ e^{-δ t}.

    *Sorry:* Parabolic maximum principle comparing û against the linear decay ceiling M₀ e^{-δ t}. -/
theorem allee_extinct_comparison {d : ℕ} (hd : 0 < d) {θ γ δ M0 : ℝ} (hγ : 0 ≤ γ)
    (sol : AlleeSol (expGrowth γ hγ) d θ) (hM0 : 0 < M0) (hδ : 0 < δ)
    (hreact : ∀ u, (u - θ) * (1 - u) - (d : ℝ) * γ ≤ -δ)
    (hinit : ∀ y ≥ 0, sol.uHat y 0 ≤ M0) :
    ∀ y ≥ 0, ∀ t ≥ 0, sol.uHat y t ≤ M0 * Real.exp (-δ * t) := by
  sorry

end GrowingHost
