/-
  GrowingHost/Framework.lean

  Clean mathematical definitions for growing-host PDE solutions (d-dimensional radial
  Fisher–KPP, linear radial heat equation, Strong Allee bistable equation, and Colson
  Case M1 / Case M2 cross-diffusion systems in Lagrangian coordinates), level-set front
  positions, physical and Lagrangian front widths, effective physical decay rate λ_eff,
  and the four-level coherence hierarchy (C1)–(C4) (rev3 Definition of the coherence hierarchy).

  Zero `sorry` and zero `axiom`.

  v1.1.0: every solution structure now ties its t = 0 value to the
  solution for t > 0 through an initial-trace field (`HasInitialTrace`: û(·, t) → û(·, 0) in
  L¹_loc([0, ∞)) as t ↓ 0, with û(·, 0) locally integrable), and carries classical C^{2,1}
  regularity on [0, ∞) × (0, ∞), up to the axis y = 0 (audit finding GH-L1).  The Colson matrix
  component M̂, which solves an ODE in t at each y, attains its initial value at every y.
  `FrontWellDefined` (GH-L6) and `CoherenceC2StarAt` (GH-L5) are new; the regression theorems
  `not_HasInitialTrace_of_tendsto_ne` and `not_FKPPSol_decoupled` check that a solution can no
  longer be decoupled from its initial value.

  WHY AN L¹_loc INITIAL TRACE AND NOT JOINT CONTINUITY AT t = 0.  The paper's solution concept is
  "bounded, non-negative classical solutions" (tex:160) of the Cauchy problem with bounded initial
  data that need not be continuous: Theorem (loggrad) says the datum is "not required to be
  strictly positive or smooth at t = 0" (tex:454); Theorems (unbdd-spread), (sat-speed),
  (sat-radial), (colson-break) and Proposition (allee) allow step data such as η₀ 1_{[0, y_*]} and
  M₀ 1_{[0, y₀]}; and all 1D simulations start from step data (tex:840).  For such data a solution
  cannot be jointly continuous at t = 0, so a joint-continuity field would exclude the paper's own
  examples.  The weakest standard notion under which a bounded classical solution on t > 0 is
  determined by its datum is convergence to the datum in L¹_loc as t ↓ 0: for bounded solutions it
  implies weak-* convergence, and parabolic comparison from t = ε followed by ε ↓ 0 (heat-kernel,
  resp. Gaussian-kernel, representation with Gaussian tails) then gives the paper's comparison and
  uniqueness arguments.  The classical solution of the Cauchy problem with a bounded measurable
  datum, as constructed by the heat-kernel/Duhamel representation (Fisher–KPP, Allee, heat) or by
  standard parabolic theory with Gaussian kernel bounds (the Colson tumour equation when
  M̂ ≤ m̄ < 1, so that its diffusion coefficient 1 - M̂ ≥ 1 - m̄ is continuous and positive),
  attains the datum in this sense (approximate identity in L¹_loc; the reaction and coupling terms
  are O(t)).  A pointwise-a.e. trace would also do for Fisher–KPP (Lebesgue points), but it is a
  stronger requirement on the variable-coefficient Colson equation, so the weaker L¹_loc notion is
  used for every structure.  The local-integrability clause excludes a non-measurable t = 0 value,
  for which the Bochner integral would be the junk value 0.  So the structures below are
  satisfied by the paper's solutions.  Every hypothesis on `uHat · 0` is stated pointwise; a datum
  that satisfies it almost everywhere has a representative that satisfies it pointwise, and
  changing `uHat · 0` on a null set keeps `HasInitialTrace`, so nothing is lost.
-/
import GrowingHost.Stretching

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost

/-! ### 1. Front positions, widths, and effective decay rate -/

/-- Level-θ Lagrangian front position y_f(t; θ) := sup {y ≥ 0 | û(y, t) ≥ θ}.
    CAUTION (audit finding GH-L6): this is Mathlib's `sSup`, which returns `0` when the set is empty
    or unbounded above; the paper (eq:fronts, tex:167-170) uses sup ∅ = -∞.  The value is the paper's
    y_f exactly when `FrontWellDefined uHat t θ` holds. -/
def yFront (uHat : ℝ → ℝ → ℝ) (t θ : ℝ) : ℝ :=
  sSup {y : ℝ | 0 ≤ y ∧ θ ≤ uHat y t}

/-- The level-θ superlevel set {y ≥ 0 | θ ≤ û(y, t)} is non-empty and bounded above.  When this
    holds, `yFront uHat t θ` is the genuine supremum of the paper (eq:fronts, tex:167-170).  When it
    fails, `yFront` takes Mathlib's junk value `sSup ∅ = 0` (empty set) or `0` (unbounded set),
    whereas the paper uses `sup ∅ = -∞` (and `+∞` for an unbounded set).  Every theorem conclusion
    in `Deep.lean` and `Main.lean`, and every conjecture conclusion in `Conjectures.lean`, that reads
    `yFront`/`xFront`/`widthX` therefore also asserts `FrontWellDefined` (eventually in t) for the
    levels it reads, or is phrased as a level-set statement that does not read `yFront` at all
    (audit finding GH-L6).  The definitions `CoherenceC2`, `CoherenceC3`, `CoherenceC4` below read
    `widthX` without this guard; see their docstrings. -/
def FrontWellDefined (uHat : ℝ → ℝ → ℝ) (t θ : ℝ) : Prop :=
  ({y : ℝ | 0 ≤ y ∧ θ ≤ uHat y t}).Nonempty ∧ BddAbove {y : ℝ | 0 ≤ y ∧ θ ≤ uHat y t}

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

/-- Initial trace (audit finding GH-L1): on every bounded interval [0, R] the t = 0 value is
    integrable and u(·, t) → u(·, 0) in L¹([0, R]) as t ↓ 0.  This is how a classical solution on
    t > 0 attains bounded, possibly discontinuous initial data (see the file header).  It ties the
    t = 0 value of a solution to its values for t > 0: a bounded function whose pointwise t ↓ 0
    limit differs from its t = 0 value on some [0, R], such as the v1.0.0 counterexamples, has no
    initial trace (`not_HasInitialTrace_of_tendsto_ne`).  (For t > 0 the solution structures make
    u(·, t) continuous on [0, R], so the integral is a genuine Lebesgue integral.) -/
def HasInitialTrace (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ R > 0, IntegrableOn (fun y => u y 0) (Icc 0 R) ∧
    Tendsto (fun t => ∫ y in Icc (0 : ℝ) R, |u y t - u y 0|) (𝓝[>] 0) (𝓝 0)

/-- Classical bounded non-negative radial solution of the d-dimensional linear heat equation
      ∂_s v = ∂_{yy} v + ((d - 1) / y) ∂_y v
    on [0, ∞) × [0, ∞) with homogeneous Neumann condition ∂_y v(0, s) = 0.

    Regularity (v1.1.0, audit finding GH-L1): `v`, `v_s`, `v_y`, `v_yy` are jointly continuous on
    [0, ∞) × (0, ∞) (up to the axis y = 0), i.e. `v` is a classical C^{2,1} solution whose even
    (d = 1) or radial (d ≥ 2) extension is C^{2,1} on ℝ^d × (0, ∞); and `trace` makes `v · 0` the
    initial trace (v(·, s) → v(·, 0) in L¹_loc as s ↓ 0; see the file header for why this
    and not continuity at s = 0).  In v1.0.0 these fields were absent and the value at s = 0 was
    unrelated to the solution for s > 0. -/
structure RadialHeatSol (d : ℕ) where
  v : ℝ → ℝ → ℝ
  nonneg : ∀ y ≥ 0, ∀ s ≥ 0, 0 ≤ v y s
  bdd : ∃ M > 0, ∀ y ≥ 0, ∀ s ≥ 0, v y s ≤ M
  v_s : ℝ → ℝ → ℝ
  v_y : ℝ → ℝ → ℝ
  v_yy : ℝ → ℝ → ℝ
  cont : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) (Ici 0 ×ˢ Ioi 0)
  trace : HasInitialTrace v
  cont_s : ContinuousOn (fun p : ℝ × ℝ => v_s p.1 p.2) (Ici 0 ×ˢ Ioi 0)
  cont_y : ContinuousOn (fun p : ℝ × ℝ => v_y p.1 p.2) (Ici 0 ×ˢ Ioi 0)
  cont_yy : ContinuousOn (fun p : ℝ × ℝ => v_yy p.1 p.2) (Ici 0 ×ˢ Ioi 0)
  hasDeriv_s : ∀ y ≥ 0, ∀ s > 0, HasDerivAt (fun σ => v y σ) (v_s y s) s
  hasDeriv_y : ∀ y ≥ 0, ∀ s > 0, HasDerivWithinAt (fun r => v r s) (v_y y s) (Ici 0) y
  hasDeriv_yy : ∀ y > 0, ∀ s > 0, HasDerivAt (fun r => v_y r s) (v_yy y s) y
  pde : ∀ y > 0, ∀ s > 0,
    v_s y s = v_yy y s + ((d : ℝ) - 1) / y * v_y y s
  neumann : ∀ s > 0, v_y 0 s = 0

/-- Classical bounded non-negative radial solution of the d-dimensional growing-host
    Fisher–KPP equation
      ∂_t û = g(t)⁻² (∂_{yy} û + ((d - 1) / y) ∂_y û) + (1 - d γ(t)) û - û²
    on [0, ∞) × [0, ∞) with homogeneous Neumann condition ∂_y û(0, t) = 0.

    Regularity (v1.1.0, audit finding GH-L1): `uHat`, `uHat_t`, `uHat_y`, `uHat_yy` are jointly
    continuous on [0, ∞) × (0, ∞) (up to the axis y = 0) and the t-derivative exists also on the
    axis y = 0, i.e. u ∈ C^{2,1}([0,∞) × (0,∞)), as in Theorem (loggrad) (tex:454); `trace` makes
    `uHat · 0` the initial trace: û(·, t) → û(·, 0) in L¹_loc([0, ∞)) as t ↓ 0.  This is
    rev3's standing assumption of "bounded, non-negative classical solutions" (Section (model
    formulation), tex:160) with bounded, possibly discontinuous data (see the file header).  A
    bounded solution in this class is determined by its initial trace.  In v1.0.0 the trace and
    continuity fields were absent and the value at t = 0 was unrelated to the solution for t > 0. -/
structure FKPPSol (L : GrowthLaw) (d : ℕ) where
  uHat : ℝ → ℝ → ℝ
  nonneg : ∀ y ≥ 0, ∀ t ≥ 0, 0 ≤ uHat y t
  bdd : ∃ M > 0, ∀ y ≥ 0, ∀ t ≥ 0, uHat y t ≤ M
  uHat_t : ℝ → ℝ → ℝ
  uHat_y : ℝ → ℝ → ℝ
  uHat_yy : ℝ → ℝ → ℝ
  cont : ContinuousOn (fun p : ℝ × ℝ => uHat p.1 p.2) (Ici 0 ×ˢ Ioi 0)
  trace : HasInitialTrace uHat
  cont_t : ContinuousOn (fun p : ℝ × ℝ => uHat_t p.1 p.2) (Ici 0 ×ˢ Ioi 0)
  cont_y : ContinuousOn (fun p : ℝ × ℝ => uHat_y p.1 p.2) (Ici 0 ×ˢ Ioi 0)
  cont_yy : ContinuousOn (fun p : ℝ × ℝ => uHat_yy p.1 p.2) (Ici 0 ×ˢ Ioi 0)
  hasDeriv_t : ∀ y ≥ 0, ∀ t > 0, HasDerivAt (fun τ => uHat y τ) (uHat_t y t) t
  hasDeriv_y : ∀ y ≥ 0, ∀ t > 0, HasDerivWithinAt (fun r => uHat r t) (uHat_y y t) (Ici 0) y
  hasDeriv_yy : ∀ y > 0, ∀ t > 0, HasDerivAt (fun r => uHat_y r t) (uHat_yy y t) y
  pde : ∀ y > 0, ∀ t > 0,
    uHat_t y t = (L.g t)⁻¹ ^ 2 * (uHat_yy y t + ((d : ℝ) - 1) / y * uHat_y y t) +
      (1 - (d : ℝ) * L.gamma t) * uHat y t - (uHat y t) ^ 2
  neumann : ∀ t > 0, uHat_y 0 t = 0

/-- Classical bounded non-negative radial solution of the d-dimensional growing-host
    bistable (Strong Allee) equation (rev3 Proposition on the strong Allee effect):
      ∂_t û = g(t)⁻² (∂_{yy} û + ((d - 1) / y) ∂_y û) + û ((û - θ)(1 - û) - d γ(t))
    on [0, ∞) × [0, ∞) with homogeneous Neumann condition ∂_y û(0, t) = 0.
    Regularity and initial trace as for `FKPPSol` (v1.1.0, audit finding GH-L1). -/
structure AlleeSol (L : GrowthLaw) (d : ℕ) (θ : ℝ) where
  uHat : ℝ → ℝ → ℝ
  nonneg : ∀ y ≥ 0, ∀ t ≥ 0, 0 ≤ uHat y t
  bdd : ∃ M > 0, ∀ y ≥ 0, ∀ t ≥ 0, uHat y t ≤ M
  uHat_t : ℝ → ℝ → ℝ
  uHat_y : ℝ → ℝ → ℝ
  uHat_yy : ℝ → ℝ → ℝ
  cont : ContinuousOn (fun p : ℝ × ℝ => uHat p.1 p.2) (Ici 0 ×ˢ Ioi 0)
  trace : HasInitialTrace uHat
  cont_t : ContinuousOn (fun p : ℝ × ℝ => uHat_t p.1 p.2) (Ici 0 ×ˢ Ioi 0)
  cont_y : ContinuousOn (fun p : ℝ × ℝ => uHat_y p.1 p.2) (Ici 0 ×ˢ Ioi 0)
  cont_yy : ContinuousOn (fun p : ℝ × ℝ => uHat_yy p.1 p.2) (Ici 0 ×ˢ Ioi 0)
  hasDeriv_t : ∀ y ≥ 0, ∀ t > 0, HasDerivAt (fun τ => uHat y τ) (uHat_t y t) t
  hasDeriv_y : ∀ y ≥ 0, ∀ t > 0, HasDerivWithinAt (fun r => uHat r t) (uHat_y y t) (Ici 0) y
  hasDeriv_yy : ∀ y > 0, ∀ t > 0, HasDerivAt (fun r => uHat_y r t) (uHat_yy y t) y
  pde : ∀ y > 0, ∀ t > 0,
    uHat_t y t = (L.g t)⁻¹ ^ 2 * (uHat_yy y t + ((d : ℝ) - 1) / y * uHat_y y t) +
      uHat y t * ((uHat y t - θ) * (1 - uHat y t) - (d : ℝ) * L.gamma t)
  neumann : ∀ t > 0, uHat_y 0 t = 0

/-- Compactly supported, non-trivial initial datum hypothesis for Fisher–KPP / Colson:
    0 ≤ û₀ ≤ M₀ · 1_{[0, y₀]} and û₀ ≥ η₀ on [0, y_*] (0 < y_* ≤ y₀).
    The datum may be discontinuous (for example M₀ · 1_{[0, y₀]}, the paper's step data): the
    solution structures only ask that it be the L¹_loc initial trace of the solution.
    The hypotheses hold at every point, hence almost everywhere, which is how the paper reads
    them. -/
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
    coupled with either Case M1 or Case M2 for M̂, and Neumann condition ∂_y N̂(0, t) = 0.

    Regularity (v1.1.0, audit finding GH-L1): both components and `NHat_t`, `NHat_y`, `NHat_yy`,
    `MHat_t`, `MHat_y` are jointly continuous on [0, ∞) × (0, ∞) (up to the axis y = 0); the
    matrix ODE and `hasDeriv_Mt` hold on [0, ∞) × (0, ∞) and the t-derivative of N̂ also on the
    axis y = 0.  Initial values: N̂ has an L¹_loc initial trace (`N_trace`, as for
    `FKPPSol`; the paper's tumour data such as η₀ 1_{[0,y_*]} ≤ N̂₀ ≤ M₀ 1_{[0,y₀]} may be
    discontinuous); M̂ attains its initial value at EVERY y ≥ 0 (`M_trace`), because at each y it
    solves the matrix ODE in t from M̂₀(y) (M̂(y,t) = M̂₀(y) e^{-∫₀ᵗ(...)}, rev3 eq:m2-exact).  The
    matrix ODE is not imposed at t = 0 itself; with `M_trace` this is all that the
    integrating-factor argument of rev3 Theorem (case-m2)(a) uses (see the proof of
    `colson_m2_dilution_bound`).  Since M̂(y, t) = M̂₀(y) · (a factor C¹ in y for t > 0), the
    fields `hasDeriv_My`, `cont_My` force M̂₀ to be C¹ on (0, ∞): this is implicit in the paper's
    "classical" (Theorem (colson-break)) resp. "smooth" (Theorem (colson-L2-d)) solutions, whose
    term ∂_y M̂ ∂_y N̂ must exist; constant matrix data M̂₀ ≡ m̄ are allowed, but the
    discontinuous matrix datum m̄ 1_{(y₀, Y_max]} of the paper's 1D Case M1 simulations (tex:840),
    which has no classical solution, is not covered.  In v1.0.0 the trace
    and continuity fields were absent and the value at t = 0 was unrelated to the solution for
    t > 0. -/
structure ColsonSol (L : GrowthLaw) (d : ℕ) (κ : ℝ) (model : MatrixModel) where
  NHat : ℝ → ℝ → ℝ
  MHat : ℝ → ℝ → ℝ
  N_cont : ContinuousOn (fun p : ℝ × ℝ => NHat p.1 p.2) (Ici 0 ×ˢ Ioi 0)
  M_cont : ContinuousOn (fun p : ℝ × ℝ => MHat p.1 p.2) (Ici 0 ×ˢ Ioi 0)
  N_trace : HasInitialTrace NHat
  M_trace : ∀ y ≥ 0, Tendsto (fun t => MHat y t) (𝓝[>] 0) (𝓝 (MHat y 0))
  N_nonneg : ∀ y ≥ 0, ∀ t ≥ 0, 0 ≤ NHat y t
  M_nonneg : ∀ y ≥ 0, ∀ t ≥ 0, 0 ≤ MHat y t
  M_le_one : ∀ y ≥ 0, ∀ t ≥ 0, MHat y t ≤ 1
  N_bdd : ∃ M > 0, ∀ y ≥ 0, ∀ t ≥ 0, NHat y t ≤ M
  NHat_t : ℝ → ℝ → ℝ
  NHat_y : ℝ → ℝ → ℝ
  NHat_yy : ℝ → ℝ → ℝ
  MHat_t : ℝ → ℝ → ℝ
  MHat_y : ℝ → ℝ → ℝ
  cont_Nt : ContinuousOn (fun p : ℝ × ℝ => NHat_t p.1 p.2) (Ici 0 ×ˢ Ioi 0)
  cont_Ny : ContinuousOn (fun p : ℝ × ℝ => NHat_y p.1 p.2) (Ici 0 ×ˢ Ioi 0)
  cont_Nyy : ContinuousOn (fun p : ℝ × ℝ => NHat_yy p.1 p.2) (Ici 0 ×ˢ Ioi 0)
  cont_Mt : ContinuousOn (fun p : ℝ × ℝ => MHat_t p.1 p.2) (Ici 0 ×ˢ Ioi 0)
  cont_My : ContinuousOn (fun p : ℝ × ℝ => MHat_y p.1 p.2) (Ici 0 ×ˢ Ioi 0)
  hasDeriv_Nt : ∀ y ≥ 0, ∀ t > 0, HasDerivAt (fun τ => NHat y τ) (NHat_t y t) t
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
  /-- M ∈ C¹ (the paper's hypothesis in Theorem (no-exact); audit REF2-S1). -/
  M'_cont : Continuous M'
  Phi_deriv : ∀ z, HasDerivAt Phi (Phi' z) z
  Phi'_deriv : ∀ z, HasDerivAt Phi' (Phi'' z) z
  /-- Φ ∈ C² (the paper's hypothesis in Theorem (no-exact); audit REF2-S1). -/
  Phi''_cont : Continuous Phi''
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

/-! ### 2b. Regression check for audit finding GH-L1 -/

/-- **Regression lemma for audit finding GH-L1.**  If on some interval [0, R] (R > 0) a function
    is measurable and bounded by B for t > 0, has a pointwise limit c(y) as t ↓ 0, and c(y) differs
    from its t = 0 value at every y ∈ [0, R], then it has no initial trace.  This covers every
    "decoupled" function used to refute v1.0.0 (a function equal to some datum at t = 0 and to a
    bounded solution with a different initial value for t > 0). -/
theorem not_HasInitialTrace_of_tendsto_ne {u : ℝ → ℝ → ℝ} {c : ℝ → ℝ} {R B : ℝ} (hR : 0 < R)
    (hmeas : ∀ t > 0, AEStronglyMeasurable (fun y => u y t) (volume.restrict (Icc 0 R)))
    (hbdd : ∀ t > 0, ∀ y ∈ Icc 0 R, |u y t| ≤ B)
    (hlim : ∀ y ∈ Icc 0 R, Tendsto (fun t => u y t) (𝓝[>] 0) (𝓝 (c y)))
    (hne : ∀ y ∈ Icc 0 R, c y ≠ u y 0) : ¬ HasInitialTrace u := by
  intro htr
  obtain ⟨hint0, hL1⟩ := htr R hR
  set μ := volume.restrict (Icc (0 : ℝ) R)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hDCT : Tendsto (fun t => ∫ y in Icc (0 : ℝ) R, |u y t - u y 0|) (𝓝[>] 0)
      (𝓝 (∫ y in Icc (0 : ℝ) R, |c y - u y 0|)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => B + |u y 0|) ?_ ?_ ?_ ?_
    · filter_upwards [hpos] with t ht
      exact ((hmeas t ht).sub hint0.aestronglyMeasurable).norm
    · filter_upwards [hpos] with t ht
      refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun y hy => ?_)
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (by linarith [hbdd t ht y hy])
    · exact (integrable_const B).add hint0.abs
    · refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun y hy => ?_)
      exact ((hlim y hy).sub tendsto_const_nhds).abs
  have hzero : (∫ y in Icc (0 : ℝ) R, |c y - u y 0|) = 0 := tendsto_nhds_unique hDCT hL1
  have hcmeas : AEStronglyMeasurable c μ := by
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop) (f := fun n : ℕ => fun y => u y (1 / ((n : ℝ) + 1))) ?_ ?_
    · intro n; exact hmeas _ (by positivity)
    · refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun y hy => ?_)
      have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
        exact Eventually.of_forall fun n => by simp only [Set.mem_Ioi]; positivity
      exact (hlim y hy).comp hseq
  have hcint : Integrable (fun y => |c y - u y 0|) μ := by
    refine Integrable.mono' ((integrable_const B).add hint0.abs) (hcmeas.sub hint0.aestronglyMeasurable).norm ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun y hy => ?_)
    have hcB : |c y| ≤ B := by
      have h := ((hlim y hy).abs)
      refine le_of_tendsto h ?_
      filter_upwards [hpos] with t ht using hbdd t ht y hy
    rw [Real.norm_eq_abs, abs_abs, Pi.add_apply]
    exact (abs_sub _ _).trans (by linarith)
  have hae := (integral_eq_zero_iff_of_nonneg (fun y => abs_nonneg _) hcint).mp hzero
  have hnot : ∀ᵐ y ∂(volume : Measure ℝ), y ∉ Icc (0 : ℝ) R := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with y hy hmem
    exact hne y hmem (sub_eq_zero.mp (abs_eq_zero.mp (hy hmem)))
  have hvol := measure_eq_zero_iff_ae_notMem.mpr hnot
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hvol
  linarith

/-- **Regression test for audit finding GH-L1.**  In v1.0.0 the function equal to `0` at t = 0 and to
    the steady state `1` for t > 0 was an admissible `FKPPSol` (it was used to refute
    `ode_washout_ceiling`).  With the initial-trace field it is not. -/
theorem not_FKPPSol_decoupled (L : GrowthLaw) (d : ℕ) :
    ¬ ∃ sol : FKPPSol L d, ∀ y t, sol.uHat y t = if t ≤ 0 then 0 else 1 := by
  rintro ⟨sol, hsol⟩
  have hpos : ∀ y t, 0 < t → sol.uHat y t = 1 := fun y t ht => by
    rw [hsol, if_neg (not_le.mpr ht)]
  refine not_HasInitialTrace_of_tendsto_ne (c := fun _ => 1) (R := 1) (B := 1) one_pos
    (fun t ht => ?_) (fun t ht y _ => ?_) (fun y _ => ?_) (fun y _ => ?_) sol.trace
  · have hfun : (fun y => sol.uHat y t) = fun _ => (1 : ℝ) := funext fun y => hpos y t ht
    rw [hfun]
    exact aestronglyMeasurable_const
  · rw [hpos y t ht, abs_one]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hpos y t ht).symm
  · rw [hsol, if_pos le_rfl]
    exact one_ne_zero

/-! ### 3. Four-level coherence hierarchy (rev3 Definition of the coherence hierarchy) -/

/-- **(C2)** Bounded-width physical front coherence (rev3 Definition of the four-level coherence
    hierarchy): for every 0 < θ₁ < θ₂ < u_*, the physical width W_x(t; θ₁, θ₂) stays uniformly
    bounded for all large t.  As rev3 emphasises, this is a width-based operational criterion for
    Cauchy solutions on [0,∞) × [0,∞), motivated by (but not identical to) the full
    Berestycki–Hamel definition of a time-global generalized transition wave on ℝ × ℝ.
    CAUTION (GH-L6): `widthX` reads `yFront`, so when a level set is empty Lean computes a finite
    width where the paper's convention gives +∞.  This definition is used only negatively
    (`goal3_thm_C2_fails_exp` proves `¬ CoherenceC2`, which is the stronger statement under this
    convention) and inside `ColsonM1SaturatingCoherenceConjecture`, whose conclusion also asserts
    `FrontWellDefined`. -/
def CoherenceC2 (L : GrowthLaw) (uHat : ℝ → ℝ → ℝ) (uStar : ℝ) : Prop :=
  ∀ θ₁ θ₂, 0 < θ₁ → θ₁ < θ₂ → θ₂ < uStar →
    ∃ T ≥ 0, ∃ W > 0, ∀ t ≥ T, widthX L uHat t θ₁ θ₂ ≤ W

/-- **(C2*)** Uniform physical convergence to the critical Fisher–KPP travelling wave Φ₂ along SOME
    shift m(t) (literal transcription of the stronger form of (C2) in rev3 Definition
    (coherence), tex:526).  CAUTION (audit finding GH-L5): with the shift unconstrained this is
    satisfied by every solution with sup_x û(·, t) → 0 (take m(t) → -∞).  It is therefore NOT used
    in any theorem; the theorems use `CoherenceC2StarAt` with the specific shift x_f(t; 1/2)
    asserted by rev3 Theorem (sat-radial). -/
def CoherenceC2Star (L : GrowthLaw) (uHat : ℝ → ℝ → ℝ) (W : CriticalKPPWave) : Prop :=
  ∃ m : ℝ → ℝ, Tendsto (fun t => sSup {r : ℝ | ∃ x ≥ 0,
    r = |physField L uHat x t - W.Phi2 (x - m t)|}) atTop (𝓝 0)

/-- **(C2*) with a prescribed shift** m(t): sup_{x ≥ 0} |u(x, t) - Φ₂(x - m(t))| → 0.  The set
    whose `sSup` is taken is non-empty and bounded above whenever `uHat` is bounded (Φ₂ takes
    values in (0, 1)), so no junk value arises for the solutions used here.  With m(t) = x_f(t; 1/2)
    this is exactly eq:conv-xphys (tex:395) and the first limit of eq:radial-phi2-conv (tex:403). -/
def CoherenceC2StarAt (L : GrowthLaw) (uHat : ℝ → ℝ → ℝ) (W : CriticalKPPWave)
    (m : ℝ → ℝ) : Prop :=
  Tendsto (fun t => sSup {r : ℝ | ∃ x ≥ 0,
    r = |physField L uHat x t - W.Phi2 (x - m t)|}) atTop (𝓝 0)

/-- **(C3)** Rescaled-frame coherence at the intrinsic thickness scale ℓ(t) = λ_eff(t)⁻¹.
    (Not used by any theorem or conjecture; reads `widthX` without the GH-L6 guard.) -/
def CoherenceC3 (L : GrowthLaw) (uHat : ℝ → ℝ → ℝ) (uStar : ℝ) : Prop :=
  ∀ θ₁ θ₂, 0 < θ₁ → θ₁ < θ₂ → θ₂ < uStar →
    (∃ c₁ c₂ T, 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 ≤ T ∧
      ∀ t ≥ T, c₁ ≤ lamEff L t * widthX L uHat t θ₁ θ₂ ∧
        lamEff L t * widthX L uHat t θ₁ θ₂ ≤ c₂) ∧
    Tendsto (fun t => widthX L uHat t θ₁ θ₂ / xFront L uHat t θ₁) atTop (𝓝 0)

/-- **(C4)** Structural coherence: strictly decreasing in x > 0 for every t > 0,
    and vanishing aspect ratio W_x / x_f → 0.
    (Not used by any theorem or conjecture; reads `widthX` without the GH-L6 guard.) -/
def CoherenceC4 (L : GrowthLaw) (uHat : ℝ → ℝ → ℝ) (uStar : ℝ) : Prop :=
  (∀ t > 0, StrictAntiOn (fun x => physField L uHat x t) (Ioi 0)) ∧
  (∀ θ₁ θ₂, 0 < θ₁ → θ₁ < θ₂ → θ₂ < uStar →
    Tendsto (fun t => widthX L uHat t θ₁ θ₂ / xFront L uHat t θ₁) atTop (𝓝 0))

/-- Static Colson minimal wave speed c*(κ, m̄) together with the properties that rev3 takes from the
    companion paper [cstar]: the pulled floor, linear determinacy for m̄ ≤ m̄#(κ), and the ceiling
    c*(κ, m̄) ≤ c#(κ), which rev3 cites as [cstar, Corollary 8.7(c)] for m̄ ∈ [m̄#(κ), 1) (tex:717;
    only the open range m̄#(κ) < m̄ < 1 is encoded here).  This is an ASSUMPTION carried as a
    structure; nothing in this project constructs it. -/
structure StaticColsonSpeed (κ : ℝ) where
  cStar : ℝ → ℝ
  pulled_floor : ∀ mb, 0 < mb → mb < 1 → 2 * Real.sqrt (1 - mb) ≤ cStar mb
  ceiling_above_mSharp : ∀ mb, mSharp κ < mb → mb < 1 → cStar mb ≤ cSharp κ
  linear_det_below_mSharp : ∀ mb, 0 < mb → mb ≤ mSharp κ → cStar mb = 2 * Real.sqrt (1 - mb)

end GrowingHost
