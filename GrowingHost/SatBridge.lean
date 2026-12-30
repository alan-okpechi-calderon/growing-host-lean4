/-
  GrowingHost/SatBridge.lean

  `sat_data_props`: the data properties needed by the static-solution barrier lemmas for the
  static datum Z₀(r) = û(r/g_∞, t₀) of `fkpp_sat_radial_d` (Deep.lean [14/15]), at EVERY time
  t₀ > 0:
    (a) 0 ≤ Z₀ ≤ 1                                   (`SatRadial.u_le_one`, data ≤ M₀ ≤ 1);
    (b) Z₀ ≥ η > 0 on [0, ρ], ρ > 0                  (`sol_lower_at`, centred-bump sub-solution);
    (c) Z₀(r) ≤ C₀ e^{-r²/C₀}  (r ≥ 0), C₀ > 0       (`sol_gauss_at`, Gaussian super-solution).
  `sat_data_props_Z` restates them for a static solution Z with Z(r, 0) = û(r/g_∞, t₀) (the form
  in which `hstat` of `SatConv.fkpp_sat_radial_d_of_conv` supplies Z).

  Only the hypotheses actually used are assumed: CompactInitData with M₀ ≤ 1 and g_∞ > 0 (the
  Deep hypothesis 1 ≤ g_∞ implies it); g → g_∞ and ∫(g_∞ - g) < ∞ are not needed here.

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatRadialStatic
import GrowingHost.SatBridgeUpper
import GrowingHost.SatBridgeLower

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatBridge

open GrowingHost.SatRadial

/-- **Data properties of Z₀(r) = û(r/g_∞, t₀)** for every t₀ > 0. -/
theorem sat_data_props (L : GrowthLaw) (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    (init : CompactInitData (fun y => sol.uHat y 0)) (hM0 : init.M0 ≤ 1)
    {gInf : ℝ} (hgI : 0 < gInf) {t0 : ℝ} (ht0 : 0 < t0) :
    (∀ r ≥ 0, 0 ≤ sol.uHat (r / gInf) t0 ∧ sol.uHat (r / gInf) t0 ≤ 1) ∧
    (∃ η > 0, ∃ ρ > 0, ∀ r, 0 ≤ r → r ≤ ρ → η ≤ sol.uHat (r / gInf) t0) ∧
    (∃ C0 > 0, ∀ r ≥ 0, sol.uHat (r / gInf) t0 ≤ C0 * Real.exp (-(r ^ 2) / C0)) := by
  have hu1 : ∀ y ≥ 0, ∀ t ≥ 0, sol.uHat y t ≤ 1 := by
    refine u_le_one hd sol fun y hy => ?_
    have := init.upper y hy
    split_ifs at this <;> linarith [init.hM0]
  refine ⟨fun r hr => ?_, sol_lower_at L d hd sol init hgI ht0, sol_gauss_at L d hd sol init hgI ht0⟩
  have hy : 0 ≤ r / gInf := div_nonneg hr hgI.le
  exact ⟨sol.nonneg _ hy _ ht0.le, hu1 _ hy _ ht0.le⟩

/-- The same properties for the t = 0 value of a static solution Z with Z(r, 0) = û(r/g_∞, t₀). -/
theorem sat_data_props_Z (L : GrowthLaw) (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    (init : CompactInitData (fun y => sol.uHat y 0)) (hM0 : init.M0 ≤ 1)
    {gInf : ℝ} (hgI : 0 < gInf) {t0 : ℝ} (ht0 : 0 < t0) (Z : FKPPSol L1 d)
    (hZ0 : ∀ r ≥ 0, Z.uHat r 0 = sol.uHat (r / gInf) t0) :
    (∀ r ≥ 0, 0 ≤ Z.uHat r 0 ∧ Z.uHat r 0 ≤ 1) ∧
    (∃ η > 0, ∃ ρ > 0, ∀ r, 0 ≤ r → r ≤ ρ → η ≤ Z.uHat r 0) ∧
    (∃ C0 > 0, ∀ r ≥ 0, Z.uHat r 0 ≤ C0 * Real.exp (-(r ^ 2) / C0)) := by
  obtain ⟨ha, ⟨η, hη, ρ, hρ, hb⟩, ⟨C0, hC0, hc⟩⟩ :=
    sat_data_props L d hd sol init hM0 hgI ht0
  refine ⟨fun r hr => by rw [hZ0 r hr]; exact ha r hr, ⟨η, hη, ρ, hρ, fun r hr hrρ => ?_⟩,
    ⟨C0, hC0, fun r hr => by rw [hZ0 r hr]; exact hc r hr⟩⟩
  rw [hZ0 r hr]; exact hb r hr hrρ

end GrowingHost.SatBridge
