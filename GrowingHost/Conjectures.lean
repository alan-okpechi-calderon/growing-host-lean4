/-
  GrowingHost/Conjectures.lean

  Open and conjectural statements of the rev3 manuscript stated ONLY as `def ...Conjecture : Prop`,
  with NO proofs and NO assumptions anywhere in the project (none of these `Prop`s is used as a
  hypothesis by any theorem).

  Zero `sorry` and zero `axiom`.

  v1.1.0 (audit finding GH-L3): in v1.0.0 five of the six Props were disprovable, because
  the solution structures did not tie the t = 0 data to the solution (GH-L1).  With the repaired
  structures that refutation is gone.  In addition: every conclusion that reads `yFront` also
  asserts `FrontWellDefined` (GH-L6); the Colson conjectures require 0 ≤ M̂₀ ≤ m̄ everywhere (so
  that a degenerate region M̂₀ = 1 cannot pin the front); the (C3) conjecture is restricted to
  exponential and linear growth with non-increasing data, as in the paper; the pushed-to-pulled
  conjecture now encodes the hypothesis c*(κ, m̄) > c₀(m̄) through `StaticColsonSpeed`; the
  saturating Case M1 conjecture is labelled as its bounded-width part only; and the sharp-shift
  conjecture names its constant (the static-clock shift limit) instead of `∃ cStar`.
-/
import GrowingHost.Framework

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost

/-- **rev3 Conjecture (colson-pulled) (tex:647-649), unbounded-growth part only** (sharp
    pulled-regime spreading for nonlinear Colson Case M1, d = 1): for κ > 0 and
    0 < m̄ ≤ m̄#(κ) = 52/(25κ + 52), with matrix 0 ≤ M̂₀ ≤ m̄ equal to m̄ ahead of the compactly
    supported non-trivial tumour, s_∞ < ∞ and γ_sup < 1, every θ ∈ (0, 1 - γ_sup) has eventually
    well-defined fronts and y_f(t; θ) / √(4 (1 - m̄) s(t) G(t)) → 1.
    (The saturating-growth part x_f/t → 2√(1 - m̄) is not encoded.) -/
def ColsonPulledSpreadingConjecture : Prop :=
  ∀ (L : GrowthLaw) (κ mb : ℝ), 0 < κ → 0 < mb → mb ≤ mSharp κ →
    ∀ (sol : ColsonSol L 1 κ .M1) (init : CompactInitData (fun y => sol.NHat y 0))
      (sInf γSup : ℝ),
    Tendsto L.s atTop (𝓝 sInf) → γSup < 1 → (∀ᶠ t in atTop, L.gamma t ≤ γSup) →
    (∀ y ≥ 0, sol.MHat y 0 ≤ mb) → (∀ y > init.y0, sol.MHat y 0 = mb) →
    ∀ θ, 0 < θ → θ < 1 - γSup →
      (∀ᶠ t in atTop, FrontWellDefined sol.NHat t θ) ∧
      Tendsto (fun t => yFront sol.NHat t θ / Real.sqrt (4 * (1 - mb) * L.s t * L.G t))
        atTop (𝓝 1)

/-- **rev3 Conjecture (sigmoid) (tex:496-503)** (logistic-sigmoid profile in the accelerating regime
    s_∞ < ∞): under the hypotheses of Theorem (behind) (s_∞ < ∞, γ(t) → γ_∞ ∈ [0, 1), compactly
    supported data with û₀ ≥ η₀ on [0, y_*]), for θ ∈ (0, 1 - γ_∞) the θ-front is eventually
    well defined and, in the rescaled moving coordinate η = λ_eff(t) (x - x_f(t; θ)), the front
    converges uniformly on compact η-sets to
    U_log(η; θ) = (1 - γ_∞) / (1 + ((1 - γ_∞ - θ)/θ) e^η). -/
def LogisticSigmoidProfileConjecture : Prop :=
  ∀ (L : GrowthLaw) (sol : FKPPSol L 1), CompactInitData (fun y => sol.uHat y 0) →
    ∀ (sInf γInf : ℝ),
    Tendsto L.s atTop (𝓝 sInf) → 0 ≤ γInf → γInf < 1 → Tendsto L.gamma atTop (𝓝 γInf) →
    ∀ θ, 0 < θ → θ < 1 - γInf →
      (∀ᶠ t in atTop, FrontWellDefined sol.uHat t θ) ∧
      ∀ K : ℝ, 0 < K →
        Tendsto (fun t => sSup {r : ℝ | ∃ η ∈ Icc (-K) K,
          r = |physField L sol.uHat (xFront L sol.uHat t θ + η / lamEff L t) t -
            (1 - γInf) / (1 + ((1 - γInf - θ) / θ) * Real.exp η)|}) atTop (𝓝 0)

/-- **rev3 Conjecture (c3) (tex:558-565)** (sharp O(1) rescaled-frame coherence (C3)): under the
    hypotheses of Theorem (dichotomy) (non-increasing, compactly supported, non-trivial data) for
    EXPONENTIAL growth g = e^{γt} (0 < γ < 1) or LINEAR growth g = 1 + αt (α > 0), with
    γ(t) → γ_∞ ∈ [0, 1), for 0 < θ₁ < θ₂ < 1 - γ_∞ the fronts are eventually well defined and
    λ_eff(t) W_x(t; θ₁, θ₂) → ln(θ₂(1 - γ_∞ - θ₁) / (θ₁(1 - γ_∞ - θ₂))). -/
def SharpC3CoherenceConjecture : Prop :=
  ∀ (L : GrowthLaw),
    ((∃ (γ : ℝ) (hγ : 0 ≤ γ), 0 < γ ∧ γ < 1 ∧ L = expGrowth γ hγ) ∨
      (∃ (α : ℝ) (hα : 0 ≤ α), 0 < α ∧ L = linGrowth α hα)) →
    ∀ (sol : FKPPSol L 1), CompactInitData (fun y => sol.uHat y 0) →
    AntitoneOn (fun y => sol.uHat y 0) (Ici 0) →
    ∀ γInf : ℝ, 0 ≤ γInf → γInf < 1 → Tendsto L.gamma atTop (𝓝 γInf) →
    ∀ θ₁ θ₂, 0 < θ₁ → θ₁ < θ₂ → θ₂ < 1 - γInf →
      (∀ᶠ t in atTop, FrontWellDefined sol.uHat t θ₁ ∧ FrontWellDefined sol.uHat t θ₂) ∧
      Tendsto (fun t => lamEff L t * widthX L sol.uHat t θ₁ θ₂) atTop
        (𝓝 (Real.log (θ₂ * (1 - γInf - θ₁) / (θ₁ * (1 - γInf - θ₂)))))

/-- **rev3 Conjecture (p2p)(a) (tex:756-760), spreading part** (growth-driven pushed-to-pulled
    transition for Colson Case M1 under exponential growth): for κ > 0 and m̄ ∈ (0, 1) with a
    static pushed front, c*(κ, m̄) > c₀(m̄) = 2√(1 - m̄), and matrix 0 ≤ M̂₀ ≤ m̄ equal to m̄ ahead of
    the compactly supported tumour, the front is eventually well defined and eventually pulled:
    y_f(t; θ) / √(4(1 - m̄)s(t)G_d(t)) → 1.  The static speed c*(κ, ·) is taken from the companion
    paper through the assumption structure `StaticColsonSpeed` (as in `goal5_thm_pulled_dominance`).
    CAVEAT: the Prop quantifies over every `S : StaticColsonSpeed κ`, and that structure records
    only the companion paper's bounds on c*, so for each m̄ ∈ (m̄#(κ), 1) some admissible S has
    S.cStar m̄ > c₀(m̄); in effect the Prop claims eventual pulled spreading for every
    m̄ ∈ (m̄#(κ), 1), including densities whose true static front is pulled (for which pulled
    spreading is also what the paper expects, cf. Conjecture (colson-pulled)).  The crossover-time
    formula eq:tcross-exp and the width claims are not encoded. -/
def PushedToPulledTransitionConjecture : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (κ mb γ : ℝ), 0 < κ → 0 < mb → mb < 1 →
    ∀ (hγ0 : 0 < γ), (d : ℝ) * γ < 1 →
    ∀ (S : StaticColsonSpeed κ), 2 * Real.sqrt (1 - mb) < S.cStar mb →
    ∀ (sol : ColsonSol (expGrowth γ hγ0.le) d κ .M1)
      (init : CompactInitData (fun y => sol.NHat y 0)),
    (∀ y ≥ 0, sol.MHat y 0 ≤ mb) → (∀ y > init.y0, sol.MHat y 0 = mb) →
    ∀ θ, 0 < θ → θ < 1 - (d : ℝ) * γ →
      (∀ᶠ t in atTop, FrontWellDefined sol.NHat t θ) ∧
      Tendsto (fun t => yFront sol.NHat t θ /
        Real.sqrt (4 * (1 - mb) * (expGrowth γ hγ0.le).s t * (expGrowth γ hγ0.le).Gd d t))
        atTop (𝓝 1)

/-- **rev3 Conjecture (p2p)(c) (tex:767-768), BOUNDED-WIDTH (C2) PART ONLY** (Colson Case M1 under
    exponentially saturating growth g(t) ↑ g_∞, γ(t) = O(e^{-rt})): with 0 ≤ M̂₀ ≤ m̄ < 1 equal to m̄
    ahead of the compactly supported tumour, the fronts are eventually well defined for every
    θ ∈ (0, 1) and the physical widths stay bounded (`CoherenceC2` with plateau 1).  The paper
    conjectures more, uniform physical convergence to the static Colson travelling wave
    (Φ_{c*}, Ψ_{c*}); that (C2*)-type statement is NOT encoded because no static Colson wave
    structure is formalized.  Bounded width is a consequence of it (audit finding GH-L3). -/
def ColsonM1SaturatingCoherenceConjecture : Prop :=
  ∀ (L : GrowthLaw) (κ mb gInf r : ℝ), 0 < κ → 0 < mb → mb < 1 → 1 ≤ gInf → 0 < r →
    ∀ (sol : ColsonSol L 1 κ .M1) (init : CompactInitData (fun y => sol.NHat y 0)),
    (∀ y ≥ 0, sol.MHat y 0 ≤ mb) → (∀ y > init.y0, sol.MHat y 0 = mb) →
    Tendsto L.g atTop (𝓝 gInf) →
    (∃ C > 0, ∀ t ≥ 0, L.gamma t ≤ C * Real.exp (-r * t)) →
    (∀ θ, 0 < θ → θ < 1 → ∀ᶠ t in atTop, FrontWellDefined sol.NHat t θ) ∧
    CoherenceC2 L sol.NHat 1

/-- **rev3 Remark (sharp-cstar) (tex:412-414), listed as CONJECTURED in the status of results
    (tex:1100)**: under integrable saturation, in every dimension d ≥ 1, with data
    0 ≤ û₀ ≤ 1_{[0,y₀]}, û₀ ≢ 0 and C_g := ∫₀^∞ (g_∞²/g(σ)² - 1) dσ, there is a constant c_{*,d}
    such that the 1/2-front is eventually well defined and
      (i)  in the static clock τ = g_∞² s(t) and static coordinate x̃ = g_∞ y, the front shift
           x̃_f(τ; 1/2) - (2τ - ((d+2)/2) ln τ) converges to c_{*,d}, and
      (ii) r_f(t; 1/2) = 2t - ((d+2)/2) ln t + (c_{*,d} + 2 C_g) + o(1).
    The constant is thus NAMED, not merely asserted to exist (audit finding GH-L3): c_{*,d} is the
    limit of the static-clock shift.  The paper defines c_{*,d} := lim_{τ₀→∞} c̃_d(τ₀) through the
    single-shift constants c̃_d(τ₀) of the static comparison solutions U_max of eq:d-sandwich; by that
    sandwich (V and U_max differ by factors → 1 as τ₀ → ∞) the two definitions agree whenever the
    paper's limit exists.  Part (ii) with the factor 2 C_g is the paper's coordinate conversion
    τ(t) = t + C_g + o(1).  In rev3 the whole statement is CONDITIONAL on single-shift convergence
    for Gaussian-tailed static data; nothing here is proved or assumed.  Theorems
    `fkpp_sat_bramson_1d` and `fkpp_sat_radial_d` state only the O(1) form. -/
def SharpAdditiveShiftConjecture : Prop :=
  ∀ (L : GrowthLaw) (d : ℕ), 0 < d →
    ∀ (sol : FKPPSol L d) (init : CompactInitData (fun y => sol.uHat y 0)) (gInf Cg : ℝ),
    init.M0 ≤ 1 → 1 ≤ gInf → Tendsto L.g atTop (𝓝 gInf) →
    IntegrableOn (fun t => gInf - L.g t) (Ici 0) →
    Tendsto (fun T => ∫ σ in (0 : ℝ)..T, (gInf ^ 2 / (L.g σ) ^ 2 - 1)) atTop (𝓝 Cg) →
    (∀ᶠ t in atTop, FrontWellDefined sol.uHat t (1 / 2)) ∧
    ∃ cStar_d : ℝ,
      Tendsto (fun t => gInf * yFront sol.uHat t (1 / 2) -
        (2 * (gInf ^ 2 * L.s t) - ((d : ℝ) + 2) / 2 * Real.log (gInf ^ 2 * L.s t)))
        atTop (𝓝 cStar_d) ∧
      Tendsto (fun t => xFront L sol.uHat t (1 / 2) -
        (2 * t - ((d : ℝ) + 2) / 2 * Real.log t)) atTop (𝓝 (cStar_d + 2 * Cg))

end GrowingHost
