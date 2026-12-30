/-
  GrowingHost/SatRadialFinal.lean

  **`fkpp_sat_radial_d_proof`**: rev3/rev4 Theorem (sat-radial)(b), with exactly the binders and
  type of `fkpp_sat_radial_d` in `Deep.lean` [14/15], so that Deep can close its sorry with
  `exact fkpp_sat_radial_d_proof L d hd sol init hM0 W hgInf hg hint`.

  Assembly (all ingredients proved, zero `sorry`, zero `axiom`):
  * `SatConv.fkpp_sat_radial_d_of_conv` (SatConvMain): the Deep statement from the Liouville
    lemma `KPPLiouville W` and the static input `hstat`;
  * `SatLiou.kppLiouville` (SatLiouMain): `KPPLiouville W` [HNRR 2013, Lemma 4.1];
  * `SatEst.static_exists_est_of_sol` (SatEstMain): for each t₀ > 0 a static radial solution Z
    with Z(r, 0) = û(r/g_∞, t₀), continuous up to σ = 0, with the interior estimate;
  * `SatBridge.sat_data_props_Z` (SatBridge): Z(·, 0) ≤ 1, Z(·, 0) ≥ η on [0, ρ], Gaussian tail;
  * `SatBramson.static_bramson` (SatBramson): front bounds, saturation behind, exponential tail.
-/
import GrowingHost.SatConvMain
import GrowingHost.SatLiouMain
import GrowingHost.SatEstMain
import GrowingHost.SatBramson
import GrowingHost.SatBridge

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost

theorem fkpp_sat_radial_d_proof (L : GrowthLaw) (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    (init : CompactInitData (fun y => sol.uHat y 0)) (hM0 : init.M0 ≤ 1)
    (W : CriticalKPPWave)
    {gInf : ℝ} (hgInf : 1 ≤ gInf) (hg : Tendsto L.g atTop (𝓝 gInf))
    (hint : IntegrableOn (fun t => gInf - L.g t) (Ici 0)) :
    CoherenceC2StarAt L sol.uHat W (fun t => xFront L sol.uHat t (1 / 2)) ∧
    (∀ θ, 0 < θ → θ < 1 →
      (∀ᶠ t in atTop, FrontWellDefined sol.uHat t θ) ∧
      ∃ C > 0, ∀ᶠ t in atTop,
        |xFront L sol.uHat t θ - (2 * t - ((d : ℝ) + 2) / 2 * Real.log t)| ≤ C) ∧
    (∀ θ₁ θ₂ z₁ z₂, 0 < θ₁ → θ₁ < θ₂ → θ₂ < 1 → W.Phi2 z₁ = θ₁ → W.Phi2 z₂ = θ₂ →
      Tendsto (fun t => widthX L sol.uHat t θ₁ θ₂) atTop (𝓝 (z₁ - z₂))) := by
  have hgI0 : (0 : ℝ) < gInf := by linarith
  have h0 : ∀ y ≥ 0, sol.uHat y 0 ≤ 1 := by
    intro y hy
    have h := init.upper y hy
    split_ifs at h
    · linarith
    · linarith
  refine SatConv.fkpp_sat_radial_d_of_conv L d hd sol init hM0 W hgInf hg hint
    (SatLiou.kppLiouville W) fun T => ?_
  set t0 := max T 1 with ht0def
  have ht0 : (0 : ℝ) < t0 := lt_of_lt_of_le one_pos (le_max_right T 1)
  obtain ⟨Z, hZc, hZ0, hest⟩ := SatEst.static_exists_est_of_sol hd sol h0 hgI0 ht0
  obtain ⟨hZ01, ⟨η, hη, ρ, hρ, hηρ⟩, ⟨C0, hC0, htail⟩⟩ :=
    SatBridge.sat_data_props_Z L d hd sol init hM0 hgI0 ht0 Z hZ0
  obtain ⟨hfr, hbe, hta⟩ := SatBramson.static_bramson hd Z hZc (fun r hr => (hZ01 r hr).2)
    hη hρ (fun r hr => hηρ r hr.1 hr.2) hC0 htail
  exact ⟨t0, le_max_left T 1, Z, hZc, hZ0, hfr, hbe, hta, hest⟩

end GrowingHost
