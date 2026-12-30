/-
  GrowingHost/SatLiouMain.lean

  **The Liouville lemma** [HNRR 2013, Lemma 4.1] (cf. [Berestycki–Hamel 2007, Thm 3.5]),
  specialised to f(u) = u(1-u), c* = 2: an entire classical solution 0 ≤ U ≤ 1 of
  U_s = U_zz + U - U² with bounded U_s, U_z, U → 1 behind and → 0 ahead of z = 2s uniformly in s,
  and k₋ y e^{-y} ≤ U(s,2s+y) ≤ k₊(1+y)e^{-y} (y ≥ y₁), is a translate Φ₂(z - 2s - ξ).

  Proof (this file assembles):
  * `SlopeHyp.uniform_slope` (SatLiouFrame): e^y U(s,2s+y)/y → α > 0 uniformly in s;
  * `tail_asymptotics` (SatConvPhi): e^z Φ₂(z) = A z + B + o(1), so ξ = log(α/A) gives the same
    slope for Φ₂(· - ξ);
  * `strip_pos` (positivity of U on strips) and `order_of_tail` (SatLiouMin) applied in both
    directions give Φ₂(z-2s-ξ) ≤ U and U ≤ Φ₂(z-2s-ξ).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatLiouFrame
import GrowingHost.SatConvWave

open Real Set Filter Topology

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatLiou

open GrowingHost.SatConv GrowingHost.SatRadial

/-- Uniform asymptotic slope α along z = 2s + y. -/
def HasSlope (U : ℝ → ℝ → ℝ) (α : ℝ) : Prop :=
  ∀ η > 0, ∃ Y0, ∀ s, ∀ y ≥ Y0,
    (α - η) * y ≤ Real.exp y * U s (2 * s + y) ∧ Real.exp y * U s (2 * s + y) ≤ (α + η) * y

lemma dom_of_slope {U1 U2 : ℝ → ℝ → ℝ} {α : ℝ} (hα : 0 < α) (h1 : HasSlope U1 α)
    (h2 : HasSlope U2 α) (hU1 : ∀ s z, 0 ≤ U1 s z) (hU2 : ∀ s z, 0 ≤ U2 s z) :
    ∀ θ < 1, ∃ Y, ∀ s z, Y ≤ z - 2 * s → θ * U2 s z ≤ U1 s z := by
  intro θ hθ
  by_cases hθ0 : θ ≤ 0
  · exact ⟨0, fun s z _ => le_trans (mul_nonpos_of_nonpos_of_nonneg hθ0 (hU2 s z)) (hU1 s z)⟩
  push Not at hθ0
  set η := α * (1 - θ) / 4 with hη
  have hη0 : 0 < η := by have : 0 < 1 - θ := by linarith
                         positivity
  obtain ⟨Y1, hY1⟩ := h1 η hη0
  obtain ⟨Y2, hY2⟩ := h2 η hη0
  refine ⟨max (max Y1 Y2) 1, fun s z hz => ?_⟩
  set y := z - 2 * s with hy
  have hzy : z = 2 * s + y := by simp only [hy]; ring
  have hy1 : Y1 ≤ y := (le_max_left _ _).trans ((le_max_left _ _).trans hz)
  have hy2 : Y2 ≤ y := (le_max_right _ _).trans ((le_max_left _ _).trans hz)
  have hy0 : 0 < y := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hz)
  obtain ⟨a1, -⟩ := hY1 s y hy1
  obtain ⟨-, b2⟩ := hY2 s y hy2
  rw [hzy]
  have hkey : θ * (α + η) ≤ α - η := by
    have : η * (1 + θ) ≤ α * (1 - θ) := by
      simp only [hη]; nlinarith
    nlinarith
  have hE := Real.exp_pos y
  have : Real.exp y * (θ * U2 s (2 * s + y)) ≤ Real.exp y * U1 s (2 * s + y) := by
    calc Real.exp y * (θ * U2 s (2 * s + y)) = θ * (Real.exp y * U2 s (2 * s + y)) := by ring
      _ ≤ θ * ((α + η) * y) := mul_le_mul_of_nonneg_left b2 hθ0.le
      _ = (θ * (α + η)) * y := by ring
      _ ≤ (α - η) * y := mul_le_mul_of_nonneg_right hkey hy0.le
      _ ≤ _ := a1
  exact le_of_mul_le_mul_left this hE

/-- The wave translate has slope A e^ξ. -/
lemma wave_hasSlope (W : CriticalKPPWave) {A B : ℝ} (hA : 0 < A)
    (hasy : Tendsto (fun z => Real.exp z * W.Phi2 z - A * z - B) atTop (𝓝 0)) (ξ : ℝ) :
    HasSlope (fun s z => W.Phi2 (z - 2 * s - ξ)) (A * Real.exp ξ) := by
  intro η hη
  obtain ⟨Z, hZ⟩ := eventually_atTop.1
    (hasy.eventually (Metric.closedBall_mem_nhds (0:ℝ) one_pos))
  set α := A * Real.exp ξ with hα
  set D0 := α * |ξ| + Real.exp ξ * (|B| + 1) with hD0
  have hD00 : 0 ≤ D0 := by positivity
  refine ⟨max (max (Z + ξ) 1) (D0 / η), fun s y hy => ?_⟩
  have hyZ : Z ≤ y - ξ := by linarith [(le_max_left _ _).trans ((le_max_left _ _).trans hy)]
  have hy1 : 1 ≤ y := (le_max_right _ _).trans ((le_max_left _ _).trans hy)
  have hyD : D0 / η ≤ y := (le_max_right _ _).trans hy
  have hb := hZ (y - ξ) hyZ
  rw [Real.dist_eq, sub_zero] at hb
  have e1 : 2 * s + y - 2 * s - ξ = y - ξ := by ring
  simp only [e1]
  have e2 : Real.exp y * W.Phi2 (y - ξ) = Real.exp ξ * (Real.exp (y - ξ) * W.Phi2 (y - ξ)) := by
    rw [← mul_assoc, ← Real.exp_add]; ring_nf
  rw [e2]
  have hEξ := Real.exp_pos ξ
  have hclose : |Real.exp ξ * (Real.exp (y - ξ) * W.Phi2 (y - ξ)) - α * y| ≤ D0 := by
    have e3 : Real.exp ξ * (Real.exp (y - ξ) * W.Phi2 (y - ξ)) - α * y =
        Real.exp ξ * (Real.exp (y - ξ) * W.Phi2 (y - ξ) - A * (y - ξ) - B) +
          (Real.exp ξ * B - α * ξ) := by simp only [hα]; ring
    rw [e3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hEξ]
    have h4 : |Real.exp ξ * B - α * ξ| ≤ Real.exp ξ * |B| + α * |ξ| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hEξ, abs_of_pos (by positivity : 0 < α)]
    simp only [hD0]
    nlinarith
  have hηy : D0 ≤ η * y := by rwa [div_le_iff₀ hη, mul_comm] at hyD
  rw [abs_le] at hclose
  constructor <;> nlinarith

/-- Positivity of U on strips, from saturation behind and the lower tail. -/
lemma pos_on_strips {U : ℝ → ℝ → ℝ} (S : KSol U) (h01 : ∀ s z, 0 ≤ U s z ∧ U s z ≤ 1)
    (hbeh : ∀ ε > 0, ∃ K, ∀ s z, z - 2 * s ≤ -K → 1 - ε ≤ U s z)
    {km y1 : ℝ} (hkm : 0 < km) (hlow : ∀ s, ∀ y ≥ y1, km * y * Real.exp (-y) ≤ U s (2 * s + y)) :
    ∀ a b : ℝ, ∃ δ > 0, ∀ s z, a ≤ z - 2 * s → z - 2 * s ≤ b → δ ≤ U s z := by
  intro a b
  obtain ⟨K, hK⟩ := hbeh (1 / 2) (by norm_num)
  set a' := min (min a (-K)) 0
  set b' := max b (max y1 1)
  have hb'1 : 1 ≤ b' := (le_max_right _ _).trans (le_max_right _ _)
  have hb'y : y1 ≤ b' := (le_max_left _ _).trans (le_max_right _ _)
  have ha'K : a' ≤ -K := (min_le_left _ _).trans (min_le_right _ _)
  have ha'a : a' ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hab : a' ≤ b' := by
    have : a' ≤ 0 := min_le_right _ _
    linarith
  set c := km * b' * Real.exp (-b') with hc
  have hc0 : 0 < c := by have : 0 < b' := by linarith
                         positivity
  set b0 := min (1 / 2) c
  have hb00 : 0 < b0 := lt_min (by norm_num) hc0
  have hpos := strip_pos S h01 hab hb00 (fun s => ?_) (fun s => ?_)
  · refine ⟨b0 * Real.exp (a' - b'), by positivity, fun s z h1 h2 => ?_⟩
    exact hpos s z (ha'a.trans h1) (h2.trans (le_max_left _ _))
  · have := hK s (2 * s + a') (by linarith)
    exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (hlow s b' hb'y)

/-- **Liouville lemma** (with bounded U_s, U_z). -/
theorem liouville (W : CriticalKPPWave) (U : ℝ → ℝ → ℝ) (hU : EntireKPPB U)
    (h01 : ∀ s z, 0 ≤ U s z ∧ U s z ≤ 1)
    (hbeh : ∀ ε > 0, ∃ K, ∀ s z, z - 2 * s ≤ -K → 1 - ε ≤ U s z)
    (_hahead : ∀ ε > 0, ∃ K, ∀ s z, K ≤ z - 2 * s → U s z ≤ ε)
    (htail : ∃ km > 0, ∃ kp y1 : ℝ, ∀ s, ∀ y ≥ y1,
      km * y * Real.exp (-y) ≤ U s (2 * s + y) ∧ U s (2 * s + y) ≤ kp * (1 + y) * Real.exp (-y)) :
    ∃ ξ : ℝ, ∀ s z, U s z = W.Phi2 (z - 2 * s - ξ) := by
  obtain ⟨Us, Uz, Uzz, M, hc, hcs, hcz, hczz, hs, hz, hzz, hpde, hM⟩ := hU
  obtain ⟨km, hkm, kp, y1, ht⟩ := htail
  let S : KSol U := ⟨Us, Uz, Uzz, hc, hs, hz, hzz, hpde⟩
  let H : SlopeHyp U := SlopeHyp.mk S M hM hcs hcz hczz h01 km kp y1 hkm ht
  obtain ⟨α, hα, hslope⟩ := H.uniform_slope
  obtain ⟨A, hA, B, hasy, -⟩ := tail_asymptotics W
  set ξ := Real.log (α / A) with hξ
  have hAξ : A * Real.exp ξ = α := by
    rw [hξ, Real.exp_log (div_pos hα hA)]; field_simp
  set U2 : ℝ → ℝ → ℝ := fun s z => W.Phi2 (z - 2 * s - ξ) with hU2
  have hsl2 : HasSlope U2 α := by
    have := wave_hasSlope W hA hasy ξ
    rwa [hAξ] at this
  have hsl1 : HasSlope U α := hslope
  obtain ⟨Us2, Uz2, Uzz2, c1, c2, c3, c4, d1, d2, d3, p2⟩ := wave_entireKPP W ξ
  let S2 : KSol U2 := ⟨Us2, Uz2, Uzz2, c1, d1, d2, d3, p2⟩
  have h02 : ∀ s z, 0 ≤ U2 s z ∧ U2 s z ≤ 1 :=
    fun s z => ⟨(Phi2_pos W _).le, (Phi2_lt_one W _).le⟩
  have hpos1 := pos_on_strips S h01 hbeh hkm (fun s y hy => (ht s y hy).1)
  have hpos2 : ∀ a b : ℝ, ∃ δ > 0, ∀ s z, a ≤ z - 2 * s → z - 2 * s ≤ b → δ ≤ U2 s z := by
    intro a b
    refine ⟨W.Phi2 (b - ξ), Phi2_pos W _, fun s z _ h2 => ?_⟩
    exact W.strictAnti.antitone (by linarith)
  have hbeh2 : ∀ ε > 0, ∃ K, ∀ s z, z - 2 * s ≤ -K → 1 - ε ≤ U2 s z := by
    intro e he
    obtain ⟨K2, hK2⟩ : ∃ K2, ∀ z ≤ K2, 1 - e ≤ W.Phi2 z :=
      eventually_atBot.1 (W.lim_neg.eventually (le_mem_nhds (by linarith)))
    exact ⟨|ξ| + |K2|, fun s z hz => hK2 _ (by linarith [neg_le_abs ξ, neg_abs_le K2])⟩
  have hle1 := order_of_tail S S2 h01 h02 hbeh
    (dom_of_slope hα hsl1 hsl2 (fun s z => (h01 s z).1) (fun s z => (h02 s z).1)) hpos1 hpos2
  have hle2 := order_of_tail S2 S h02 h01 hbeh2
    (dom_of_slope hα hsl2 hsl1 (fun s z => (h02 s z).1) (fun s z => (h01 s z).1)) hpos2 hpos1
  exact ⟨ξ, fun s z => le_antisymm (hle2 s z) (hle1 s z)⟩

/-- `KPPLiouville W` holds for every critical wave. -/
theorem kppLiouville (W : CriticalKPPWave) : KPPLiouville W :=
  fun U hU h01 hbeh hahead htail => liouville W U hU h01 hbeh hahead htail

/-- Non-vacuity of the regularity hypothesis: wave translates satisfy `EntireKPPB`. -/
theorem wave_entireKPPB (W : CriticalKPPWave) (ξ : ℝ) :
    EntireKPPB (fun s z => W.Phi2 (z - 2 * s - ξ)) := by
  have harg : Continuous (fun p : ℝ × ℝ => p.2 - 2 * p.1 - ξ) := by fun_prop
  refine ⟨fun s z => -2 * W.Phi2' (z - 2 * s - ξ), fun s z => W.Phi2' (z - 2 * s - ξ),
    fun s z => W.Phi2'' (z - 2 * s - ξ), 2 * Real.exp 2, (Phi2_continuous W).comp harg,
    continuous_const.mul ((Phi2'_continuous W).comp harg), (Phi2'_continuous W).comp harg,
    (Phi2''_continuous W).comp harg, ?_, ?_, ?_, ?_, fun s z => ?_⟩
  · intro s z
    have h1 : HasDerivAt (fun τ : ℝ => z - 2 * τ - ξ) (-(2 * 1)) s :=
      (((hasDerivAt_id s).const_mul 2).const_sub z).sub_const ξ
    exact ((W.hasDeriv1 _).comp s h1).congr_deriv (by ring)
  · intro s z
    have h1 : HasDerivAt (fun x : ℝ => x - 2 * s - ξ) 1 z :=
      ((hasDerivAt_id z).sub_const _).sub_const ξ
    exact ((W.hasDeriv1 _).comp z h1).congr_deriv (by ring)
  · intro s z
    have h1 : HasDerivAt (fun x : ℝ => x - 2 * s - ξ) 1 z :=
      ((hasDerivAt_id z).sub_const _).sub_const ξ
    exact ((W.hasDeriv2 _).comp z h1).congr_deriv (by ring)
  · intro s z
    simp only
    rw [Phi2''_eq]; ring
  · have h := abs_Phi2'_le W (z - 2 * s - ξ)
    have h2 : 0 ≤ Real.exp 2 := (Real.exp_pos _).le
    refine ⟨?_, by linarith⟩
    rw [abs_mul, abs_neg, abs_two]; linarith

end GrowingHost.SatLiou
