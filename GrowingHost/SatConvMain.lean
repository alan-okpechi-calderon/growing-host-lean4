/-
  GrowingHost/SatConvMain.lean

  `fkpp_sat_radial_d` (Deep.lean [14/15]) from the convergence step: the Deep statement verbatim,
  with the extra hypotheses
  * `hlio : KPPLiouville W` (the Liouville lemma [HNRR 2013, Lemma 4.1] / [BH 2007, Thm 3.5]), and
  * `hstat`: for arbitrarily large t₀ a static radial Fisher–KPP solution Z started from
    û(·/g_∞, t₀) (continuous up to σ = 0) with O(1) front bounds at every level, saturation behind,
    the two-sided exponential tail ahead, and the interior (Schauder) estimate.
  Everything between these inputs and the Deep conclusion is proved (SatConvReduce, SatConvLimit,
  SatConvAA, SatConvCompact, and the SatRadial* reduction files).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatConvCompact

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatConv

open GrowingHost.SatRadial

theorem fkpp_sat_radial_d_of_conv (L : GrowthLaw) (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    (init : CompactInitData (fun y => sol.uHat y 0)) (hM0 : init.M0 ≤ 1)
    (W : CriticalKPPWave)
    {gInf : ℝ} (hgInf : 1 ≤ gInf) (hg : Tendsto L.g atTop (𝓝 gInf))
    (hint : IntegrableOn (fun t => gInf - L.g t) (Ici 0))
    (hlio : KPPLiouville W)
    (hstat : ∀ T : ℝ, ∃ t0 ≥ T, ∃ Z : FKPPSol L1 d,
      ContinuousOn (fun p : ℝ × ℝ => Z.uHat p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
      (∀ r ≥ 0, Z.uHat r 0 = sol.uHat (r / gInf) t0) ∧
      StaticFrontBounds d Z ∧ StaticBehind d Z ∧ StaticTail d Z ∧ StaticInteriorEst d Z) :
    CoherenceC2StarAt L sol.uHat W (fun t => xFront L sol.uHat t (1 / 2)) ∧
    (∀ θ, 0 < θ → θ < 1 →
      (∀ᶠ t in atTop, FrontWellDefined sol.uHat t θ) ∧
      ∃ C > 0, ∀ᶠ t in atTop,
        |xFront L sol.uHat t θ - (2 * t - ((d : ℝ) + 2) / 2 * Real.log t)| ≤ C) ∧
    (∀ θ₁ θ₂ z₁ z₂, 0 < θ₁ → θ₁ < θ₂ → θ₂ < 1 → W.Phi2 z₁ = θ₁ → W.Phi2 z₂ = θ₂ →
      Tendsto (fun t => widthX L sol.uHat t θ₁ θ₂) atTop (𝓝 (z₁ - z₂))) := by
  have hgI0 : 0 < gInf := by linarith
  have hu1 : ∀ y ≥ 0, ∀ t ≥ 0, sol.uHat y t ≤ 1 := by
    refine u_le_one hd sol fun y hy => ?_
    have := init.upper y hy
    split_ifs at this <;> linarith [init.hM0]
  refine fkpp_sat_radial_d_of_static L d hd sol init hM0 W hgInf hg hint fun T => ?_
  obtain ⟨t0, ht0, Z, hZc, hZ0, hfr, hbe, hta, hest⟩ := hstat (max T 0)
  have ht00 : 0 ≤ t0 := le_trans (le_max_right _ _) ht0
  have hZ1 : ∀ r ≥ 0, ∀ σ ≥ 0, Z.uHat r σ ≤ 1 := by
    refine u_le_one hd Z fun r hr => ?_
    rw [hZ0 r hr]; exact hu1 _ (div_nonneg hr hgI0.le) _ ht00
  exact ⟨t0, le_trans (le_max_left _ _) ht0, Z, hZc, hZ0,
    staticCore_of_interiorEst W Z hZ1 hfr hbe hta hest hlio⟩

end GrowingHost.SatConv
