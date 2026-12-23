/-
  GrowingHost/Framework.lean

  Clean mathematical definitions for growing-host PDE solutions (d-dimensional radial
  Fisher–KPP, linear radial heat equation, Strong Allee bistable equation, and Colson
  Case M1 / Case M2 cross-diffusion systems in Lagrangian coordinates), level-set front
  positions, physical and Lagrangian front widths, effective physical decay rate λ_eff,
  and the four-level coherence hierarchy (C1)–(C4) (rev3 Definition of the coherence hierarchy).

  Zero `sorry` and zero `axiom`.
-/
import GrowingHost.Stretching

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost

/-! ### 1. Front positions, widths, and effective decay rate -/

/-- Level-θ Lagrangian front position y_f(t; θ) := sup {y ≥ 0 | û(y, t) ≥ θ}. -/
def yFront (uHat : ℝ → ℝ → ℝ) (t θ : ℝ) : ℝ :=
  sSup {y : ℝ | 0 ≤ y ∧ θ ≤ uHat y t}

/-- Level-θ physical front position x_f(t; θ) := g(t) · y_f(t; θ). -/
def xFront (L : GrowthLaw) (uHat : ℝ → ℝ → ℝ) (t θ : ℝ) : ℝ :=
  L.g t * yFront uHat t θ

/-- Lagrangian interface width W_y(t; θ₁, θ₂) := y_f(t; θ₁) - y_f(t; θ₂) (for θ₁ < θ₂). -/
def widthY (uHat : ℝ → ℝ → ℝ) (t θ₁ θ₂ : ℝ) : ℝ :=
  yFront uHat t θ₁ - yFront uHat t θ₂

/-- Physical interface width W_x(t; θ₁, θ₂) := x_f(t; θ₁) - x_f(t; θ₂) = g(t) · W_y. -/
def widthX (L : GrowthLaw) (uHat : ℝ → ℝ → ℝ) (t θ₁ θ₂ : ℝ) : ℝ :=
  xFront L uHat t θ₁ - xFront L uHat t θ₂

lemma widthX_eq_g_mul_widthY (L : GrowthLaw) (uHat : ℝ → ℝ → ℝ) (t θ₁ θ₂ : ℝ) :
    widthX L uHat t θ₁ θ₂ = L.g t * widthY uHat t θ₁ θ₂ := by
  unfold widthX widthY xFront
  ring

/-- Effective physical tail decay rate λ_eff(t) := g(t)⁻¹ √(G(t) / s(t)) (rev3, definition of λ_eff). -/
def lamEff (L : GrowthLaw) (t : ℝ) : ℝ :=
  (L.g t)⁻¹ * Real.sqrt (L.G t / L.s t)

/-- Physical-space field u(x, t) := û(x / g(t), t). -/
def physField (L : GrowthLaw) (uHat : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  uHat (x / L.g t) t

/-! ### 2. Abstract PDE solution predicates (Lagrangian radial / 1D formulations) -/

/-- Classical bounded non-negative radial solution of the d-dimensional linear heat equation
      ∂_s v = ∂_{yy} v + ((d - 1) / y) ∂_y v
    on [0, ∞) × [0, ∞) with homogeneous Neumann condition ∂_y v(0, s) = 0. -/
structure RadialHeatSol (d : ℕ) where
  v : ℝ → ℝ → ℝ
  nonneg : ∀ y ≥ 0, ∀ s ≥ 0, 0 ≤ v y s
  bdd : ∃ M > 0, ∀ y ≥ 0, ∀ s ≥ 0, v y s ≤ M
  v_s : ℝ → ℝ → ℝ
  v_y : ℝ → ℝ → ℝ
  v_yy : ℝ → ℝ → ℝ
  hasDeriv_s : ∀ y > 0, ∀ s > 0, HasDerivAt (fun σ => v y σ) (v_s y s) s
  hasDeriv_y : ∀ y ≥ 0, ∀ s > 0, HasDerivWithinAt (fun r => v r s) (v_y y s) (Ici 0) y
  hasDeriv_yy : ∀ y > 0, ∀ s > 0, HasDerivAt (fun r => v_y r s) (v_yy y s) y
  pde : ∀ y > 0, ∀ s > 0,
    v_s y s = v_yy y s + ((d : ℝ) - 1) / y * v_y y s
  neumann : ∀ s > 0, v_y 0 s = 0

/-- Classical bounded non-negative radial solution of the d-dimensional growing-host
    Fisher–KPP equation
      ∂_t û = g(t)⁻² (∂_{yy} û + ((d - 1) / y) ∂_y û) + (1 - d γ(t)) û - û²
    on [0, ∞) × [0, ∞) with homogeneous Neumann condition ∂_y û(0, t) = 0. -/
structure FKPPSol (L : GrowthLaw) (d : ℕ) where
  uHat : ℝ → ℝ → ℝ
  nonneg : ∀ y ≥ 0, ∀ t ≥ 0, 0 ≤ uHat y t
  bdd : ∃ M > 0, ∀ y ≥ 0, ∀ t ≥ 0, uHat y t ≤ M
  uHat_t : ℝ → ℝ → ℝ
  uHat_y : ℝ → ℝ → ℝ
  uHat_yy : ℝ → ℝ → ℝ
  hasDeriv_t : ∀ y > 0, ∀ t > 0, HasDerivAt (fun τ => uHat y τ) (uHat_t y t) t
  hasDeriv_y : ∀ y ≥ 0, ∀ t > 0, HasDerivWithinAt (fun r => uHat r t) (uHat_y y t) (Ici 0) y
  hasDeriv_yy : ∀ y > 0, ∀ t > 0, HasDerivAt (fun r => uHat_y r t) (uHat_yy y t) y
  pde : ∀ y > 0, ∀ t > 0,
    uHat_t y t = (L.g t)⁻¹ ^ 2 * (uHat_yy y t + ((d : ℝ) - 1) / y * uHat_y y t) +
      (1 - (d : ℝ) * L.gamma t) * uHat y t - (uHat y t) ^ 2
  neumann : ∀ t > 0, uHat_y 0 t = 0

/-- Classical bounded non-negative radial solution of the d-dimensional growing-host
    bistable (Strong Allee) equation (rev3 Proposition on the strong Allee effect):
      ∂_t û = g(t)⁻² (∂_{yy} û + ((d - 1) / y) ∂_y û) + û ((û - θ)(1 - û) - d γ(t))
    on [0, ∞) × [0, ∞) with homogeneous Neumann condition ∂_y û(0, t) = 0. -/
structure AlleeSol (L : GrowthLaw) (d : ℕ) (θ : ℝ) where
  uHat : ℝ → ℝ → ℝ
  nonneg : ∀ y ≥ 0, ∀ t ≥ 0, 0 ≤ uHat y t
  bdd : ∃ M > 0, ∀ y ≥ 0, ∀ t ≥ 0, uHat y t ≤ M
  uHat_t : ℝ → ℝ → ℝ
  uHat_y : ℝ → ℝ → ℝ
  uHat_yy : ℝ → ℝ → ℝ
  hasDeriv_t : ∀ y > 0, ∀ t > 0, HasDerivAt (fun τ => uHat y τ) (uHat_t y t) t
  hasDeriv_y : ∀ y ≥ 0, ∀ t > 0, HasDerivWithinAt (fun r => uHat r t) (uHat_y y t) (Ici 0) y
  hasDeriv_yy : ∀ y > 0, ∀ t > 0, HasDerivAt (fun r => uHat_y r t) (uHat_yy y t) y
  pde : ∀ y > 0, ∀ t > 0,
    uHat_t y t = (L.g t)⁻¹ ^ 2 * (uHat_yy y t + ((d : ℝ) - 1) / y * uHat_y y t) +
      uHat y t * ((uHat y t - θ) * (1 - uHat y t) - (d : ℝ) * L.gamma t)
  neumann : ∀ t > 0, uHat_y 0 t = 0

/-- Compactly supported, non-trivial initial datum hypothesis for Fisher–KPP / Colson:
    0 ≤ û₀ ≤ M₀ · 1_{[0, y₀]} and û₀ ≥ η₀ on [0, y_*] (0 < y_* ≤ y₀). -/
structure CompactInitData (u0 : ℝ → ℝ) where
  M0 : ℝ
  η0 : ℝ
  yStar : ℝ
  y0 : ℝ
  hM0 : 0 < M0
  hη0 : 0 < η0
  hyStar : 0 < yStar
  hy_le : yStar ≤ y0
  upper : ∀ y ≥ 0, u0 y ≤ if y ≤ y0 then M0 else 0
  lower : ∀ y, 0 ≤ y → y ≤ yStar → η0 ≤ u0 y

/-- Matrix dynamics model for the Colson et al. system:
    - Case M1 (homeostatic matrix): ∂_t M̂ = -κ M̂ N̂
    - Case M2 (passively diluted matrix): ∂_t M̂ = -d γ(t) M̂ - κ M̂ N̂. -/
inductive MatrixModel
  | M1
  | M2
  deriving DecidableEq

/-- Classical bounded non-negative radial solution of the d-dimensional growing-host
    Colson et al. cross-diffusion system:
      ∂_t N̂ = g(t)⁻² ((1 - M̂)(∂_{yy} N̂ + ((d - 1)/y) ∂_y N̂) - ∂_y M̂ · ∂_y N̂)
              + (1 - d γ(t)) N̂ - N̂²
    coupled with either Case M1 or Case M2 for M̂, and Neumann condition ∂_y N̂(0, t) = 0. -/
structure ColsonSol (L : GrowthLaw) (d : ℕ) (κ : ℝ) (model : MatrixModel) where
  NHat : ℝ → ℝ → ℝ
  MHat : ℝ → ℝ → ℝ
  N_nonneg : ∀ y ≥ 0, ∀ t ≥ 0, 0 ≤ NHat y t
  M_nonneg : ∀ y ≥ 0, ∀ t ≥ 0, 0 ≤ MHat y t
  M_le_one : ∀ y ≥ 0, ∀ t ≥ 0, MHat y t ≤ 1
  N_bdd : ∃ M > 0, ∀ y ≥ 0, ∀ t ≥ 0, NHat y t ≤ M
  NHat_t : ℝ → ℝ → ℝ
  NHat_y : ℝ → ℝ → ℝ
  NHat_yy : ℝ → ℝ → ℝ
  MHat_t : ℝ → ℝ → ℝ
  MHat_y : ℝ → ℝ → ℝ
  hasDeriv_Nt : ∀ y > 0, ∀ t > 0, HasDerivAt (fun τ => NHat y τ) (NHat_t y t) t
  hasDeriv_Ny : ∀ y ≥ 0, ∀ t > 0, HasDerivWithinAt (fun r => NHat r t) (NHat_y y t) (Ici 0) y
  hasDeriv_Nyy : ∀ y > 0, ∀ t > 0, HasDerivAt (fun r => NHat_y r t) (NHat_yy y t) y
  hasDeriv_Mt : ∀ y ≥ 0, ∀ t > 0, HasDerivAt (fun τ => MHat y τ) (MHat_t y t) t
  hasDeriv_My : ∀ y > 0, ∀ t > 0, HasDerivAt (fun r => MHat r t) (MHat_y y t) y
  tumour_pde : ∀ y > 0, ∀ t > 0,
    NHat_t y t = (L.g t)⁻¹ ^ 2 *
      ((1 - MHat y t) * (NHat_yy y t + ((d : ℝ) - 1) / y * NHat_y y t) -
        MHat_y y t * NHat_y y t) +
      (1 - (d : ℝ) * L.gamma t) * NHat y t - (NHat y t) ^ 2
  neumann : ∀ t > 0, NHat_y 0 t = 0
  matrix_ode : ∀ y ≥ 0, ∀ t > 0,
    MHat_t y t = match model with
      | .M1 => -κ * MHat y t * NHat y t
      | .M2 => -(d : ℝ) * L.gamma t * MHat y t - κ * MHat y t * NHat y t

/-- A stationary co-moving profile Φ ∈ C²(ℝ) solving
    ((1 - M(z)) Φ'(z))' + (c₀ - γ₀ z) Φ'(z) + Φ(z) (1 - d γ₀ - Φ(z)) = 0
    (rev3 Theorem on non-existence of exact stationary travelling waves, d ≥ 1; the half-line
    Neumann variant stated in the paper is not encoded). -/
structure StationaryComovingProfile (d : ℕ) (γ₀ c₀ mb : ℝ) where
  M : ℝ → ℝ
  M' : ℝ → ℝ
  Phi : ℝ → ℝ
  Phi' : ℝ → ℝ
  Phi'' : ℝ → ℝ
  M_bounds : ∀ z, 0 ≤ M z ∧ M z ≤ mb
  M_deriv : ∀ z, HasDerivAt M (M' z) z
  Phi_deriv : ∀ z, HasDerivAt Phi (Phi' z) z
  Phi'_deriv : ∀ z, HasDerivAt Phi' (Phi'' z) z
  Phi_nonneg : ∀ z, 0 ≤ Phi z
  Phi_bdd : ∃ B > 0, ∀ z, Phi z ≤ B
  Phi_nontriv : ∃ z, 0 < Phi z
  Phi_decay : Tendsto Phi atTop (𝓝 0)
  ode : ∀ z, (1 - M z) * Phi'' z - M' z * Phi' z + (c₀ - γ₀ * z) * Phi' z +
      Phi z * (1 - (d : ℝ) * γ₀ - Phi z) = 0

/-- The critical 1D static Fisher–KPP travelling wave Φ₂ normalized by Φ₂(0) = 1/2:
    Φ₂'' + 2 Φ₂' + Φ₂ (1 - Φ₂) = 0, Φ₂(-∞) = 1, Φ₂(+∞) = 0, strictly decreasing. -/
structure CriticalKPPWave where
  Phi2 : ℝ → ℝ
  Phi2' : ℝ → ℝ
  Phi2'' : ℝ → ℝ
  hasDeriv1 : ∀ z, HasDerivAt Phi2 (Phi2' z) z
  hasDeriv2 : ∀ z, HasDerivAt Phi2' (Phi2'' z) z
  ode : ∀ z, Phi2'' z + 2 * Phi2' z + Phi2 z * (1 - Phi2 z) = 0
  strictAnti : StrictAnti Phi2
  norm_zero : Phi2 0 = 1 / 2
  lim_neg : Tendsto Phi2 atBot (𝓝 1)
  lim_pos : Tendsto Phi2 atTop (𝓝 0)

/-! ### 3. Four-level coherence hierarchy (rev3 Definition of the coherence hierarchy) -/

/-- **(C2)** Bounded-width physical front coherence (rev3 Definition of the four-level coherence
    hierarchy): for every 0 < θ₁ < θ₂ < u_*, the physical width W_x(t; θ₁, θ₂) stays uniformly
    bounded for all large t.  As rev3 emphasises, this is a width-based operational criterion for
    Cauchy solutions on [0,∞) × [0,∞), motivated by (but not identical to) the full
    Berestycki–Hamel definition of a time-global generalized transition wave on ℝ × ℝ. -/
def CoherenceC2 (L : GrowthLaw) (uHat : ℝ → ℝ → ℝ) (uStar : ℝ) : Prop :=
  ∀ θ₁ θ₂, 0 < θ₁ → θ₁ < θ₂ → θ₂ < uStar →
    ∃ T ≥ 0, ∃ W > 0, ∀ t ≥ T, widthX L uHat t θ₁ θ₂ ≤ W

/-- **(C2*)** Uniform physical convergence to the critical Fisher–KPP travelling wave Φ₂
    (rev3: the stronger form of (C2), uniform wave convergence). -/
def CoherenceC2Star (L : GrowthLaw) (uHat : ℝ → ℝ → ℝ) (W : CriticalKPPWave) : Prop :=
  ∃ m : ℝ → ℝ, Tendsto (fun t => sSup {r : ℝ | ∃ x ≥ 0,
    r = |physField L uHat x t - W.Phi2 (x - m t)|}) atTop (𝓝 0)

/-- **(C3)** Rescaled-frame coherence at the intrinsic thickness scale ℓ(t) = λ_eff(t)⁻¹. -/
def CoherenceC3 (L : GrowthLaw) (uHat : ℝ → ℝ → ℝ) (uStar : ℝ) : Prop :=
  ∀ θ₁ θ₂, 0 < θ₁ → θ₁ < θ₂ → θ₂ < uStar →
    (∃ c₁ c₂ T, 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 ≤ T ∧
      ∀ t ≥ T, c₁ ≤ lamEff L t * widthX L uHat t θ₁ θ₂ ∧
        lamEff L t * widthX L uHat t θ₁ θ₂ ≤ c₂) ∧
    Tendsto (fun t => widthX L uHat t θ₁ θ₂ / xFront L uHat t θ₁) atTop (𝓝 0)

/-- **(C4)** Structural coherence: strictly decreasing in x > 0 for every t > 0,
    and vanishing aspect ratio W_x / x_f → 0. -/
def CoherenceC4 (L : GrowthLaw) (uHat : ℝ → ℝ → ℝ) (uStar : ℝ) : Prop :=
  (∀ t > 0, StrictAntiOn (fun x => physField L uHat x t) (Ioi 0)) ∧
  (∀ θ₁ θ₂, 0 < θ₁ → θ₁ < θ₂ → θ₂ < uStar →
    Tendsto (fun t => widthX L uHat t θ₁ θ₂ / xFront L uHat t θ₁) atTop (𝓝 0))

/-- Static Colson minimal wave speed c*(κ, m̄) together with its proved ceiling
    c*(κ, m̄) ≤ c#(κ) for m̄ ∈ (m̄#(κ), 1) from [cstar, Theorem 4.4 / Corollary 4.5]. -/
structure StaticColsonSpeed (κ : ℝ) where
  cStar : ℝ → ℝ
  pulled_floor : ∀ mb, 0 < mb → mb < 1 → 2 * Real.sqrt (1 - mb) ≤ cStar mb
  ceiling_above_mSharp : ∀ mb, mSharp κ < mb → mb < 1 → cStar mb ≤ cSharp κ
  linear_det_below_mSharp : ∀ mb, 0 < mb → mb ≤ mSharp κ → cStar mb = 2 * Real.sqrt (1 - mb)

end GrowingHost
