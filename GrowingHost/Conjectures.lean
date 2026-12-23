/-
  GrowingHost/Conjectures.lean

  Open and conjectural statements of the rev3 manuscript stated ONLY as `def ...Conjecture : Prop`,
  with NO proofs and NO assumptions anywhere in the project.

  Zero `sorry` and zero `axiom`.
-/
import GrowingHost.Framework

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GrowingHost

/-- **rev3 Conjecture (colson-pulled), unbounded-growth part only** (Sharp pulled-regime spreading for nonlinear Colson Case M1):
    For m̄ ≤ m̄#(κ) = 52/(25κ + 52), the full nonlinear Colson Case M1 solution satisfies
    y_f(t; θ) / √(4 (1 - m̄) s(t) G(t)) → 1. -/
def ColsonPulledSpreadingConjecture : Prop :=
  ∀ (L : GrowthLaw) (κ mb : ℝ) (hκ : 0 < κ) (hmb0 : 0 < mb) (hmb : mb ≤ mSharp κ)
    (sol : ColsonSol L 1 κ .M1) (init : CompactInitData (fun y => sol.NHat y 0))
    (sInf γSup : ℝ),
    Tendsto L.s atTop (𝓝 sInf) → γSup < 1 → (∀ᶠ t in atTop, L.gamma t ≤ γSup) →
    (∀ y > init.y0, sol.MHat y 0 = mb) →
    ∀ θ, 0 < θ → θ < 1 - γSup →
      Tendsto (fun t => yFront sol.NHat t θ / Real.sqrt (4 * (1 - mb) * L.s t * L.G t))
        atTop (𝓝 1)

/-- **rev3 Conjecture (sigmoid)** (Logistic-sigmoid profile in the accelerating regime s_∞ < ∞):
    In the rescaled moving coordinate η = λ_eff(t) (x - x_f(t; θ)), the Fisher–KPP front
    converges uniformly on compact η-sets to the exact logistic (Fermi–Dirac) sigmoid
    U_log(η; θ) = (1 - γ_∞) / (1 + ((1 - γ_∞ - θ)/θ) e^η). -/
def LogisticSigmoidProfileConjecture : Prop :=
  ∀ (L : GrowthLaw) (sol : FKPPSol L 1) (init : CompactInitData (fun y => sol.uHat y 0))
    (sInf γInf : ℝ),
    Tendsto L.s atTop (𝓝 sInf) → 0 ≤ γInf → γInf < 1 → Tendsto L.gamma atTop (𝓝 γInf) →
    ∀ θ, 0 < θ → θ < 1 - γInf →
    ∀ K : ℝ, 0 < K →
      Tendsto (fun t => sSup {r : ℝ | ∃ η ∈ Icc (-K) K,
        r = |physField L sol.uHat (xFront L sol.uHat t θ + η / lamEff L t) t -
          (1 - γInf) / (1 + ((1 - γInf - θ) / θ) * Real.exp η)|}) atTop (𝓝 0)

/-- **rev3 Conjecture (c3)** (Sharp O(1) rescaled-frame coherence (C3)):
    Under exponential or linear growth with γ(t) → γ_∞ ∈ [0, 1), the rescaled width
    converges to the logistic-sigmoid width ln(θ₂(1 - γ_∞ - θ₁) / (θ₁(1 - γ_∞ - θ₂))). -/
def SharpC3CoherenceConjecture : Prop :=
  ∀ (L : GrowthLaw) (sol : FKPPSol L 1) (init : CompactInitData (fun y => sol.uHat y 0))
    (sInf γInf : ℝ),
    Tendsto L.s atTop (𝓝 sInf) → 0 ≤ γInf → γInf < 1 → Tendsto L.gamma atTop (𝓝 γInf) →
    ∀ θ₁ θ₂, 0 < θ₁ → θ₁ < θ₂ → θ₂ < 1 - γInf →
      Tendsto (fun t => lamEff L t * widthX L sol.uHat t θ₁ θ₂) atTop
        (𝓝 (Real.log (θ₂ * (1 - γInf - θ₁) / (θ₁ * (1 - γInf - θ₂)))))

/-- **rev3 Conjecture (p2p)(a), spreading part** (Growth-driven pushed-to-pulled
    transition for Colson Case M1 under exponential growth):
    For densities with a static pushed front, c*(κ, m̄) > c₀(m̄), for t ≫ t_cross (given in rev3 by
    (u/2) coth(u/2) = (c*/c₀)², u = γ t_cross) the stretched linear tail overtakes the pushed bulk
    and y_f(t; θ) / √(4(1-m̄)s(t)G_d(t)) → 1.  NOTE: the hypothesis c* > c₀ is NOT encoded below
    (no static speed is available in this Prop), so the Prop quantifies over all m̄ ∈ (0,1); it is a
    formal statement of the spreading claim only, not of the crossover-time formulae. -/
def PushedToPulledTransitionConjecture : Prop :=
  ∀ (d : ℕ) (hd : 0 < d) (κ mb γ : ℝ) (hκ : 0 < κ) (hmb0 : 0 < mb) (hmb1 : mb < 1)
    (hγ0 : 0 < γ) (hsub : (d : ℝ) * γ < 1)
    (sol : ColsonSol (expGrowth γ hγ0.le) d κ .M1)
    (init : CompactInitData (fun y => sol.NHat y 0)),
    (∀ y > init.y0, sol.MHat y 0 = mb) →
    ∀ θ, 0 < θ → θ < 1 - (d : ℝ) * γ →
      Tendsto (fun t => yFront sol.NHat t θ /
        Real.sqrt (4 * (1 - mb) * (expGrowth γ hγ0.le).s t * (expGrowth γ hγ0.le).Gd d t))
        atTop (𝓝 1)

/-- **rev3 Conjecture (p2p)(c)** (Colson Case M1 uniform convergence under saturating growth):
    Under exponentially saturating growth g(t) ↑ g_∞, both pulled and pushed Case M1 fronts
    converge uniformly in physical space to their static Colson travelling wave. -/
def ColsonM1SaturatingCoherenceConjecture : Prop :=
  ∀ (L : GrowthLaw) (κ mb gInf r : ℝ) (hκ : 0 < κ) (hmb0 : 0 < mb) (hmb1 : mb < 1)
    (hgInf : 1 ≤ gInf) (hr : 0 < r)
    (sol : ColsonSol L 1 κ .M1) (init : CompactInitData (fun y => sol.NHat y 0)),
    Tendsto L.g atTop (𝓝 gInf) →
    (∃ C > 0, ∀ t ≥ 0, L.gamma t ≤ C * Real.exp (-r * t)) →
    CoherenceC2 L sol.NHat 1

/-- **rev3 Remark on the sharp additive constant (listed as CONJECTURED in the rev3 status of
    results)**: under integrable saturation, the 1D front has a sharp additive shift
    x_f(t; 1/2) = 2t - (3/2) ln t + (c_* + 2 C_g) + o(1).  In rev3 this is stated only
    conditionally (on single-shift convergence for radial Gaussian-tailed static data).
    It is NOT proved anywhere in this project; `fkpp_sat_bramson_1d` states only the O(1) form. -/
def SharpAdditiveShiftConjecture : Prop :=
  ∀ (L : GrowthLaw) (sol : FKPPSol L 1) (init : CompactInitData (fun y => sol.uHat y 0))
    (gInf Cg : ℝ),
    init.M0 ≤ 1 → 1 ≤ gInf → Tendsto L.g atTop (𝓝 gInf) →
    IntegrableOn (fun t => gInf - L.g t) (Ici 0) →
    Tendsto (fun T => ∫ σ in (0 : ℝ)..T, (gInf ^ 2 / (L.g σ) ^ 2 - 1)) atTop (𝓝 Cg) →
    ∃ cStar : ℝ, Tendsto (fun t => xFront L sol.uHat t (1 / 2) -
      (2 * t - (3 / 2 : ℝ) * Real.log t)) atTop (𝓝 (cStar + 2 * Cg))

end GrowingHost
