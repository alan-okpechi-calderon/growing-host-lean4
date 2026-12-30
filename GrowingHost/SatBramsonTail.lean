/-
  GrowingHost/SatBramsonTail.lean

  For the static radial Fisher–KPP solution Z (data in [0,1], ≥ η on [0, ρ], Gaussian tail):
  * `static_tail`: the two-sided exponential tail `StaticTail d Z`
      k₋ y e^{-y} ≤ Z(r₀(σ) + y, σ) ≤ k₊ (1 + y) e^{-y},   y₁ ≤ y ≤ L + √σ,
    from the lower Bramson bound (`low2_bound`) and the upper one (`static_upper_bound`);
  * `static_front_bounds`: the O(1) front bounds `StaticFrontBounds d Z` at every level θ ∈ (0,1),
    from saturation behind (`static_behind`) and the upper Bramson bound.

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatBramsonBehind
import GrowingHost.SatConvLimit

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatBramson

open GrowingHost.SatRadial GrowingHost.SatConv

/-- 0 ≤ log(σ + T) - log σ ≤ 1 for 0 ≤ T ≤ σ, σ > 0. -/
lemma log_shift_bounds {σ T : ℝ} (hσ : 0 < σ) (hT : 0 ≤ T) (hTσ : T ≤ σ) :
    0 ≤ Real.log (σ + T) - Real.log σ ∧ Real.log (σ + T) - Real.log σ ≤ 1 := by
  constructor
  · have := Real.log_le_log hσ (show σ ≤ σ + T by linarith)
    linarith
  · have h1 : Real.log (σ + T) ≤ Real.log (2 * σ) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hσ.ne'] at h1
    have := Real.log_two_lt_d9
    linarith

/-- The Bramson coordinate of `static_upper_bound` at r = r₀(σ) + y. -/
lemma zup_eq (d : ℕ) (σ T y : ℝ) :
    r0 d σ + y - 2 * (σ + T) + ((d : ℝ) + 2) / 2 * Real.log (σ + T) =
      y - 2 * T + ((d : ℝ) + 2) / 2 * (Real.log (σ + T) - Real.log σ) := by
  unfold r0; ring

/-- (x + 1) e^{-x} ≤ 2 e^{-x/2} for x ≥ 0. -/
lemma lin_exp_le {x : ℝ} (_hx : 0 ≤ x) : (x + 1) * Real.exp (-x) ≤ 2 * Real.exp (-(x / 2)) := by
  have h1 : x / 2 + 1 ≤ Real.exp (x / 2) := Real.add_one_le_exp _
  have h2 : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have hp : 0 < Real.exp (-(x / 2)) := Real.exp_pos _
  rw [h2]
  have : (x + 1) * Real.exp (-(x / 2)) ≤ 2 := by
    have : x + 1 ≤ 2 * Real.exp (x / 2) := by linarith
    calc (x + 1) * Real.exp (-(x / 2)) ≤ 2 * Real.exp (x / 2) * Real.exp (-(x / 2)) :=
          mul_le_mul_of_nonneg_right this hp.le
      _ = 2 := by rw [mul_assoc, h3, mul_one]
  calc (x + 1) * (Real.exp (-(x / 2)) * Real.exp (-(x / 2)))
      = ((x + 1) * Real.exp (-(x / 2))) * Real.exp (-(x / 2)) := by ring
    _ ≤ 2 * Real.exp (-(x / 2)) := mul_le_mul_of_nonneg_right this hp.le

/-- **Two-sided exponential tail.** -/
theorem static_tail {d : ℕ} (hd : 0 < d) (Z : FKPPSol L1 d)
    (hZc : ContinuousOn (fun p : ℝ × ℝ => Z.uHat p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (h1 : ∀ r ≥ 0, Z.uHat r 0 ≤ 1) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (hηρ : ∀ r ∈ Icc 0 ρ, η ≤ Z.uHat r 0)
    {C0 : ℝ} (hC0 : 0 < C0) (htail : ∀ r ≥ 0, Z.uHat r 0 ≤ C0 * Real.exp (-(r ^ 2) / C0)) :
    StaticTail d Z := by
  obtain ⟨σ1, hσ1, η1, hη1, hpos1⟩ := inv_ball_pos hd Z h1 hη hρ hηρ 10 (by norm_num)
  obtain ⟨m, hm, Lz, hLz, σ2, hσ2, hlow⟩ :=
    low2_bound hd Z hZc hσ1 hη1 (fun r hr => hpos1 r ⟨by linarith [hr.1], hr.2⟩)
  obtain ⟨T, hT, A, hA, hup⟩ := static_upper_bound hd Z hZc h1 hC0 htail
  set k := ((d : ℝ) + 2) / 2 with hk
  have hk0 : 0 ≤ k := by positivity
  refine ⟨3 * m / 8, by positivity, A * (1 + k) * Real.exp (2 * T), 2 * Lz + 2 * T + 1,
    fun σ => Lz + Real.sqrt σ, ?_, ?_⟩
  · exact tendsto_atTop_add_const_left _ _ Real.tendsto_sqrt_atTop
  filter_upwards [eventually_ge_atTop (max σ2 T)] with σ hσ y hy1 hy2
  have hσ2' : σ2 ≤ σ := le_trans (le_max_left _ _) hσ
  have hTσ : T ≤ σ := le_trans (le_max_right _ _) hσ
  have hσ0 : 0 < σ := by linarith
  constructor
  · -- lower
    have h := hlow σ hσ2' y (by linarith) hy2
    have hV : 3 * (y - Lz) / 4 ≤ Vf2 (y - Lz) := Vf2_ge
    have hmE : 0 ≤ m * Real.exp (-y) := by positivity
    calc 3 * m / 8 * y * Real.exp (-y) = m * Real.exp (-y) * (3 * y / 8) := by ring
      _ ≤ m * Real.exp (-y) * (3 * (y - Lz) / 4) :=
          mul_le_mul_of_nonneg_left (by linarith) hmE
      _ ≤ m * Real.exp (-y) * Vf2 (y - Lz) := mul_le_mul_of_nonneg_left hV hmE
      _ ≤ Z.uHat (r0 d σ + y) σ := h
  · -- upper
    obtain ⟨hL0, hL1⟩ := log_shift_bounds hσ0 (by linarith) hTσ
    set zz := r0 d σ + y - 2 * (σ + T) + k * Real.log (σ + T) with hzz
    have hzeq : zz = y - 2 * T + k * (Real.log (σ + T) - Real.log σ) := zup_eq d σ T y
    have hz0 : 0 ≤ zz := by rw [hzeq]; nlinarith
    have h := hup σ hσ0.le (r0 d σ + y) hz0
    have hlin : zz + 1 ≤ (1 + k) * (1 + y) := by rw [hzeq]; nlinarith
    have hexp : Real.exp (-zz) ≤ Real.exp (2 * T) * Real.exp (-y) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2; rw [hzeq]; nlinarith
    calc Z.uHat (r0 d σ + y) σ ≤ A * (zz + 1) * Real.exp (-zz) := h
      _ = A * ((zz + 1) * Real.exp (-zz)) := by ring
      _ ≤ A * (((1 + k) * (1 + y)) * (Real.exp (2 * T) * Real.exp (-y))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hlin hexp (Real.exp_pos _).le ?_) hA.le
          have : 0 ≤ y := by linarith
          positivity
      _ = A * (1 + k) * Real.exp (2 * T) * (1 + y) * Real.exp (-y) := by ring

/-- **O(1) front bounds** from saturation behind and the upper Bramson bound. -/
theorem static_front_bounds {d : ℕ} (hd : 0 < d) (Z : FKPPSol L1 d)
    (hZc : ContinuousOn (fun p : ℝ × ℝ => Z.uHat p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (h1 : ∀ r ≥ 0, Z.uHat r 0 ≤ 1) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (hηρ : ∀ r ∈ Icc 0 ρ, η ≤ Z.uHat r 0)
    {C0 : ℝ} (hC0 : 0 < C0) (htail : ∀ r ≥ 0, Z.uHat r 0 ≤ C0 * Real.exp (-(r ^ 2) / C0)) :
    StaticFrontBounds d Z := by
  intro θ hθ0 hθ1
  obtain ⟨Kb, hKb⟩ := static_behind hd Z hZc h1 hη hρ hηρ (1 - θ) (by linarith)
  obtain ⟨T, hT, A, hA, hup⟩ := static_upper_bound hd Z hZc h1 hC0 htail
  set k := ((d : ℝ) + 2) / 2 with hk
  have hk0 : 0 ≤ k := by positivity
  set x0 := max 0 (2 * Real.log (2 * A / θ)) + 1 with hx0
  set Ka := x0 + 2 * T with hKa
  -- ahead of r₀ + Ka, Z < θ
  have hahead : ∀ σ ≥ T, ∀ r, r0 d σ + Ka ≤ r → Z.uHat r σ < θ := by
    intro σ hσ r hr
    have hσ0 : 0 < σ := by linarith
    obtain ⟨hL0, -⟩ := log_shift_bounds hσ0 (by linarith) hσ
    set zz := r - 2 * (σ + T) + k * Real.log (σ + T) with hzz
    have hzeq : zz = (r - r0 d σ) - 2 * T + k * (Real.log (σ + T) - Real.log σ) := by
      rw [hzz]; unfold r0; ring
    have hzx : x0 ≤ zz := by rw [hzeq]; nlinarith
    have hz0 : 0 ≤ zz := le_trans (by positivity) hzx
    have h := hup σ hσ0.le r hz0
    have hle := lin_exp_le hz0
    have hlog : Real.log (2 * A / θ) < zz / 2 := by
      have : 2 * Real.log (2 * A / θ) ≤ max 0 (2 * Real.log (2 * A / θ)) := le_max_right _ _
      linarith
    have hE : Real.exp (-(zz / 2)) < θ / (2 * A) := by
      have := Real.exp_lt_exp.2 (neg_lt_neg hlog)
      rw [Real.exp_neg, Real.exp_neg, Real.exp_log (by positivity), inv_div] at this
      rw [Real.exp_neg]; exact this
    have : A * (zz + 1) * Real.exp (-zz) ≤ A * (2 * Real.exp (-(zz / 2))) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hle hA.le
    have h2 : A * (2 * Real.exp (-(zz / 2))) < θ := by
      have := mul_lt_mul_of_pos_left hE (show 0 < 2 * A by positivity)
      rw [show 2 * A * (θ / (2 * A)) = θ by field_simp] at this
      linarith
    linarith
  refine ⟨max |Ka| |Kb|, ?_⟩
  obtain ⟨Sr, hSr⟩ := eventually_atTop.1 (r0_ge d)
  filter_upwards [hKb, eventually_ge_atTop (max T (max Sr (|Kb| + 1)))] with σ hb hσ
  have hTσ : T ≤ σ := le_trans (le_max_left _ _) hσ
  have hSσ : Sr ≤ σ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hσ
  have hKσ : |Kb| + 1 ≤ σ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hσ
  have hr0 := hSr σ hSσ
  set S := {y : ℝ | 0 ≤ y ∧ θ ≤ Z.uHat y σ} with hS
  have hmem : r0 d σ - Kb ∈ S := by
    have h0 : 0 ≤ r0 d σ - Kb := by linarith [le_abs_self Kb]
    exact ⟨h0, by have := hb (r0 d σ - Kb) h0 le_rfl; linarith⟩
  have hbdd : ∀ y ∈ S, y ≤ r0 d σ + Ka := by
    intro y hy
    by_contra hc
    push Not at hc
    have := hahead σ hTσ y hc.le
    linarith [hy.2]
  have hne : S.Nonempty := ⟨_, hmem⟩
  have hBdd : BddAbove S := ⟨_, hbdd⟩
  refine ⟨⟨hne, hBdd⟩, ?_⟩
  have hlo : r0 d σ - Kb ≤ yFront Z.uHat σ θ := le_csSup hBdd hmem
  have hhi : yFront Z.uHat σ θ ≤ r0 d σ + Ka := csSup_le hne hbdd
  rw [abs_le]
  constructor
  · have := le_abs_self Kb
    have := le_max_right |Ka| |Kb|
    linarith
  · have := le_abs_self Ka
    have := le_max_left |Ka| |Kb|
    linarith

end GrowingHost.SatBramson
