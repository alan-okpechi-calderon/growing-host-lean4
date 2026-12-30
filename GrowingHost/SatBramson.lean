/-
  GrowingHost/SatBramson.lean

  **Logarithmic Bramson bounds for the static radial Fisher–KPP solution** (assembly).

  For a classical bounded solution Z of the static radial equation
      Z_σ = Z_rr + ((d-1)/r) Z_r + Z - Z²     (Z : FKPPSol L1 d, d ≥ 1),
  jointly continuous on [0,∞)², whose datum satisfies 0 ≤ Z(·,0) ≤ 1 (non-negativity is a field of
  `FKPPSol`), Z(·,0) ≥ η > 0 on [0, ρ] (ρ > 0) and Z(r,0) ≤ C₀ e^{-r²/C₀}, we have
  * `StaticFrontBounds d Z`: |y_f(σ; θ) - r₀(σ)| = O(1) for every θ ∈ (0,1),
  * `StaticBehind d Z`: Z → 1 uniformly on [0, r₀(σ) - K] (K = K(ε)),
  * `StaticTail d Z`: k₋ y e^{-y} ≤ Z(r₀(σ) + y, σ) ≤ k₊ (1 + y) e^{-y} for y₁ ≤ y ≤ ρ(σ) → ∞,
  with r₀(σ) = 2σ - ((d+2)/2) ln σ (rev4 Step 4, tex:1191-1197; [HNRR 2013, Props 2.3 and 3.1]).

  Ingredients (all in SatBramson*.lean, zero `sorry`): moving-domain comparison (`SatBramsonMP`),
  upper Bramson barrier (`SatBramsonUpper`), invasion of large balls (`SatBramsonInv`),
  heat-kernel and Bramson-frame lower barriers (`SatBramsonLow1`, `SatBramsonLow2`), logistic bumps
  (`SatBramsonBump`), saturation behind (`SatBramsonBehind`), tail and front bounds
  (`SatBramsonTail`).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatBramsonTail

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatBramson

open GrowingHost.SatRadial GrowingHost.SatConv

/-- **Bramson bounds for the static solution**: front bounds, saturation behind, exponential tail. -/
theorem static_bramson {d : ℕ} (hd : 0 < d) (Z : FKPPSol L1 d)
    (hZc : ContinuousOn (fun p : ℝ × ℝ => Z.uHat p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (h1 : ∀ r ≥ 0, Z.uHat r 0 ≤ 1) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (hηρ : ∀ r ∈ Icc 0 ρ, η ≤ Z.uHat r 0)
    {C0 : ℝ} (hC0 : 0 < C0) (htail : ∀ r ≥ 0, Z.uHat r 0 ≤ C0 * Real.exp (-(r ^ 2) / C0)) :
    StaticFrontBounds d Z ∧ StaticBehind d Z ∧ StaticTail d Z :=
  ⟨static_front_bounds hd Z hZc h1 hη hρ hηρ hC0 htail,
    static_behind hd Z hZc h1 hη hρ hηρ,
    static_tail hd Z hZc h1 hη hρ hηρ hC0 htail⟩

end GrowingHost.SatBramson
