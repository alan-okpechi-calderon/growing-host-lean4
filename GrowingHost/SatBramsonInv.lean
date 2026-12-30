/-
  GrowingHost/SatBramsonInv.lean

  Positivity on large balls for the static radial Fisher–KPP equation, started from data that
  are ≥ η > 0 on [0, ρ] only: for every R there are σ ≥ 1 and η' > 0 with Z(·, σ) ≥ η' on [0, R].

  Sub-solution: S = ε (G - h), with the d-dimensional heat kernel
      G(r, t) = (t + t₁)^{-d/2} e^{-r²/(4(t+t₁))}       (G_t = G_rr + (d-1)/r G_r)
  and the heat super-solution h = c e^{2dt}(1 + r²) (h_t - h_rr - (d-1)/r h_r = 2d c e^{2dt} r²).
  Where Z < S we have S > 0 and S - Z S = S(1 - Z) ≥ 0, so S is a sub-solution there
  (`compare_general`).  At t = 0, S ≤ ε t₁^{-d/2} = η on [0, ρ] and S ≤ 0 for r ≥ ρ, because
  c = t₁^{-d/2} e^{-ρ²/(4t₁)}.  Letting t₁ → 0 makes c as small as needed (`inv_ball_pos`).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatBramsonMP

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatBramson

open GrowingHost.MovingMP GrowingHost.SatRadial GrowingHost.Spread

section Inv

variable (d : ℕ) (t1 c ε : ℝ)

def Gk (r t : ℝ) : ℝ := (t + t1) ^ (-(d : ℝ) / 2) * Real.exp (-(r ^ 2) / (4 * (t + t1)))

def Si (r t : ℝ) : ℝ := ε * (Gk d t1 r t - c * Real.exp (2 * d * t) * (1 + r ^ 2))
def Sit (r t : ℝ) : ℝ :=
  ε * (Gk d t1 r t * (-(d : ℝ) / 2 / (t + t1) + r ^ 2 / (4 * (t + t1) ^ 2)) -
    2 * d * (c * Real.exp (2 * d * t) * (1 + r ^ 2)))
def Sir (r t : ℝ) : ℝ :=
  ε * (Gk d t1 r t * (-(r / (2 * (t + t1)))) - c * Real.exp (2 * d * t) * (2 * r))
def Sirr (r t : ℝ) : ℝ :=
  ε * (Gk d t1 r t * (r ^ 2 / (4 * (t + t1) ^ 2) - 1 / (2 * (t + t1))) -
    c * Real.exp (2 * d * t) * 2)

variable {d t1 c ε}

lemma Gk_hasDerivAt_t (r : ℝ) {t : ℝ} (ht : 0 < t + t1) :
    HasDerivAt (fun τ => Gk d t1 r τ)
      (Gk d t1 r t * (-(d : ℝ) / 2 / (t + t1) + r ^ 2 / (4 * (t + t1) ^ 2))) t := by
  have h1 : HasDerivAt (fun τ => τ + t1) 1 t := (hasDerivAt_id t).add_const t1
  have hp := h1.rpow_const (p := -(d : ℝ) / 2) (Or.inl ht.ne')
  have h4 : HasDerivAt (fun τ => 4 * (τ + t1)) 4 t := by
    simpa using h1.const_mul 4
  have he : HasDerivAt (fun τ => -(r ^ 2) / (4 * (τ + t1)))
      (-(r ^ 2) * (-(4:ℝ) / (4 * (t + t1)) ^ 2)) t := by
    have := (h4.inv (by positivity)).const_mul (-(r ^ 2))
    simpa [div_eq_mul_inv] using this
  have h := hp.mul he.exp
  unfold Gk
  refine h.congr_deriv ?_
  rw [Real.rpow_sub_one ht.ne']
  field_simp

lemma Gk_hasDerivAt_r (r t : ℝ) :
    HasDerivAt (fun x => Gk d t1 x t) (Gk d t1 r t * (-(r / (2 * (t + t1))))) r := by
  have he : HasDerivAt (fun x => -(x ^ 2) / (4 * (t + t1))) (-(2 * r) / (4 * (t + t1))) r := by
    have := ((hasDerivAt_pow 2 r).neg).div_const (4 * (t + t1))
    simpa using this
  have h := he.exp.const_mul ((t + t1) ^ (-(d : ℝ) / 2))
  unfold Gk
  refine h.congr_deriv ?_
  by_cases h0 : t + t1 = 0
  · simp [h0]
  · field_simp; ring

lemma Si_hasDerivAt_t (r : ℝ) {t : ℝ} (ht : 0 < t + t1) :
    HasDerivAt (fun τ => Si d t1 c ε r τ) (Sit d t1 c ε r t) t := by
  have he : HasDerivAt (fun τ => Real.exp (2 * d * τ)) (Real.exp (2 * d * t) * (2 * d)) t := by
    have := ((hasDerivAt_id t).const_mul (2 * (d : ℝ))).exp
    simpa using this
  have h := ((Gk_hasDerivAt_t (d := d) r ht).sub
    (((he.const_mul c).mul_const (1 + r ^ 2)))).const_mul ε
  unfold Si Sit
  refine h.congr_deriv ?_
  ring

lemma Si_hasDerivAt_r (r t : ℝ) :
    HasDerivAt (fun x => Si d t1 c ε x t) (Sir d t1 c ε r t) r := by
  have hq : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add 1
  have h := ((Gk_hasDerivAt_r (d := d) (t1 := t1) r t).sub
    (hq.const_mul (c * Real.exp (2 * d * t)))).const_mul ε
  unfold Si Sir
  refine h.congr_deriv ?_
  ring

lemma Sir_hasDerivAt_r (r t : ℝ) :
    HasDerivAt (fun x => Sir d t1 c ε x t) (Sirr d t1 c ε r t) r := by
  have hq : HasDerivAt (fun x : ℝ => -(x / (2 * (t + t1)))) (-(1 / (2 * (t + t1)))) r :=
    ((hasDerivAt_id r).div_const (2 * (t + t1))).neg
  have h2 : HasDerivAt (fun x : ℝ => c * Real.exp (2 * d * t) * (2 * x))
      (c * Real.exp (2 * d * t) * 2) r := by
    simpa using ((hasDerivAt_id r).const_mul 2).const_mul (c * Real.exp (2 * d * t))
  have h := (((Gk_hasDerivAt_r (d := d) (t1 := t1) r t).mul hq).sub h2).const_mul ε
  unfold Sir Sirr
  refine h.congr_deriv ?_
  simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
  ring

lemma Gk_le {r t : ℝ} (ht1 : 0 < t1) (ht : 0 ≤ t) : Gk d t1 r t ≤ t1 ^ (-(d : ℝ) / 2) := by
  unfold Gk
  have h1 : (t + t1) ^ (-(d : ℝ) / 2) ≤ t1 ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos ht1 (by linarith) (by
      have : (0:ℝ) ≤ d := Nat.cast_nonneg d
      linarith)
  have h2 : Real.exp (-(r ^ 2) / (4 * (t + t1))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ r ^ 2 / (4 * (t + t1)) := by
      have : 0 < t + t1 := by linarith
      positivity
    rw [neg_div]; linarith
  have h0 : 0 ≤ (t + t1) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  calc (t + t1) ^ (-(d : ℝ) / 2) * Real.exp (-(r ^ 2) / (4 * (t + t1)))
      ≤ (t + t1) ^ (-(d : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left h2 h0
    _ ≤ t1 ^ (-(d : ℝ) / 2) := by rw [mul_one]; exact h1

lemma Si_contOn (ht1 : 0 < t1) :
    ContinuousOn (fun p : ℝ × ℝ => Si d t1 c ε p.1 p.2) (Ici 0 ×ˢ Ici 0) := by
  intro p hp
  have hp2 : (0:ℝ) ≤ p.2 := hp.2
  have h1 : p.2 + t1 ≠ 0 := by positivity
  have h2 : 4 * (p.2 + t1) ≠ 0 := by positivity
  have h3 : p.2 + t1 ≠ 0 ∨ 0 ≤ -(d : ℝ) / 2 := Or.inl h1
  have hg : ContinuousAt (fun p : ℝ × ℝ => (p.2 + t1) ^ (-(d : ℝ) / 2)) p :=
    (Real.continuousAt_rpow_const _ _ h3).comp (f := fun p : ℝ × ℝ => p.2 + t1) (by fun_prop)
  refine ContinuousAt.continuousWithinAt ?_
  unfold Si Gk
  have he : ContinuousAt (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2) / (4 * (p.2 + t1)))) p := by
    fun_prop (disch := assumption)
  exact continuousAt_const.mul ((hg.mul he).sub (by fun_prop))

lemma Sit_contOn (ht1 : 0 < t1) :
    ContinuousOn (fun p : ℝ × ℝ => Sit d t1 c ε p.1 p.2) (Ici 0 ×ˢ Ioi 0) := by
  intro p hp
  have hp2 : (0:ℝ) < p.2 := hp.2
  have h1 : p.2 + t1 ≠ 0 := by positivity
  have h2 : 4 * (p.2 + t1) ≠ 0 := by positivity
  have h2' : 4 * (p.2 + t1) ^ 2 ≠ 0 := by positivity
  have h3 : p.2 + t1 ≠ 0 ∨ 0 ≤ -(d : ℝ) / 2 := Or.inl h1
  have hg : ContinuousAt (fun p : ℝ × ℝ => (p.2 + t1) ^ (-(d : ℝ) / 2)) p :=
    (Real.continuousAt_rpow_const _ _ h3).comp (f := fun p : ℝ × ℝ => p.2 + t1) (by fun_prop)
  refine ContinuousAt.continuousWithinAt ?_
  unfold Sit Gk
  have he : ContinuousAt (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2) / (4 * (p.2 + t1)))) p := by
    fun_prop (disch := assumption)
  have hr : ContinuousAt (fun p : ℝ × ℝ =>
      -(d : ℝ) / 2 / (p.2 + t1) + p.1 ^ 2 / (4 * (p.2 + t1) ^ 2)) p := by
    fun_prop (disch := assumption)
  exact continuousAt_const.mul (((hg.mul he).mul hr).sub (by fun_prop))

lemma Sir_contOn (ht1 : 0 < t1) :
    ContinuousOn (fun p : ℝ × ℝ => Sir d t1 c ε p.1 p.2) (Ici 0 ×ˢ Ioi 0) := by
  intro p hp
  have hp2 : (0:ℝ) < p.2 := hp.2
  have h1 : p.2 + t1 ≠ 0 := by positivity
  have h2 : 4 * (p.2 + t1) ≠ 0 := by positivity
  have h2' : 2 * (p.2 + t1) ≠ 0 := by positivity
  have h3 : p.2 + t1 ≠ 0 ∨ 0 ≤ -(d : ℝ) / 2 := Or.inl h1
  have hg : ContinuousAt (fun p : ℝ × ℝ => (p.2 + t1) ^ (-(d : ℝ) / 2)) p :=
    (Real.continuousAt_rpow_const _ _ h3).comp (f := fun p : ℝ × ℝ => p.2 + t1) (by fun_prop)
  refine ContinuousAt.continuousWithinAt ?_
  unfold Sir Gk
  have he : ContinuousAt (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2) / (4 * (p.2 + t1)))) p := by
    fun_prop (disch := assumption)
  have hr : ContinuousAt (fun p : ℝ × ℝ => -(p.1 / (2 * (p.2 + t1)))) p := by
    fun_prop (disch := assumption)
  exact continuousAt_const.mul (((hg.mul he).mul hr).sub (by fun_prop))

lemma Sirr_contOn (ht1 : 0 < t1) :
    ContinuousOn (fun p : ℝ × ℝ => Sirr d t1 c ε p.1 p.2) (Ici 0 ×ˢ Ioi 0) := by
  intro p hp
  have hp2 : (0:ℝ) < p.2 := hp.2
  have h1 : p.2 + t1 ≠ 0 := by positivity
  have h2 : 4 * (p.2 + t1) ≠ 0 := by positivity
  have h2' : 2 * (p.2 + t1) ≠ 0 := by positivity
  have h2'' : 4 * (p.2 + t1) ^ 2 ≠ 0 := by positivity
  have h3 : p.2 + t1 ≠ 0 ∨ 0 ≤ -(d : ℝ) / 2 := Or.inl h1
  have hg : ContinuousAt (fun p : ℝ × ℝ => (p.2 + t1) ^ (-(d : ℝ) / 2)) p :=
    (Real.continuousAt_rpow_const _ _ h3).comp (f := fun p : ℝ × ℝ => p.2 + t1) (by fun_prop)
  refine ContinuousAt.continuousWithinAt ?_
  unfold Sirr Gk
  have he : ContinuousAt (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2) / (4 * (p.2 + t1)))) p := by
    fun_prop (disch := assumption)
  have hr : ContinuousAt (fun p : ℝ × ℝ =>
      p.1 ^ 2 / (4 * (p.2 + t1) ^ 2) - 1 / (2 * (p.2 + t1))) p := by
    fun_prop (disch := assumption)
  exact continuousAt_const.mul (((hg.mul he).mul hr).sub (by fun_prop))

/-- The heat sub-solution lies below Z. -/
theorem Si_le {d : ℕ} (hd : 0 < d) (Z : FKPPSol L1 d)
    (h1 : ∀ r ≥ 0, Z.uHat r 0 ≤ 1) {t1 c ε : ℝ} (ht1 : 0 < t1) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hinit : ∀ r ≥ 0, Si d t1 c ε r 0 ≤ Z.uHat r 0) :
    ∀ r ≥ 0, ∀ t > 0, Si d t1 c ε r t ≤ Z.uHat r t := by
  have hZ1 := u_le_one hd Z h1
  have hcI : ∀ {f : ℝ → ℝ → ℝ}, ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Ici 0 ×ˢ Ici 0) →
      ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Ici 0 ×ˢ Ioi 0) :=
    fun h => h.mono (prod_mono le_rfl Ioi_subset_Ici_self)
  have hSc := Si_contOn (d := d) (c := c) (ε := ε) ht1
  exact compare_general L1 d hd le_rfl (Si d t1 c ε) (Sit d t1 c ε) (Sir d t1 c ε) (Sirr d t1 c ε)
    Z.uHat Z.uHat_t Z.uHat_y Z.uHat_yy
    (trace_shift_of_contOn (t0 := 0) hSc) (trace_shift_sol Z le_rfl)
    (hcI hSc) (Sit_contOn ht1) (Sir_contOn ht1) (Sirr_contOn ht1)
    Z.cont Z.cont_t Z.cont_y Z.cont_yy
    (fun y _ t ht => Si_hasDerivAt_t y (by linarith))
    (fun y _ t _ => (Si_hasDerivAt_r y t).hasDerivWithinAt)
    (fun y _ t _ => Sir_hasDerivAt_r y t)
    (fun t _ => by simp [Sir])
    (fun y hy t ht => Z.hasDeriv_t y hy t ht) (fun y hy t ht => Z.hasDeriv_y y hy t ht)
    (fun y hy t ht => Z.hasDeriv_yy y hy t ht) (fun t ht => Z.neumann t ht)
    (B := ε * t1 ^ (-(d : ℝ) / 2))
    (fun y _ t ht => by
      unfold Si
      have := Gk_le (d := d) (r := y) ht1 ht.le
      have : 0 ≤ c * Real.exp (2 * d * t) * (1 + y ^ 2) := by positivity
      nlinarith)
    (fun y hy t ht => Z.nonneg y hy t ht.le)
    (fun y hy t ht hlt => by
      rw [L1_g, L1_gamma]
      simp only [inv_one, one_pow, one_mul, mul_zero, sub_zero]
      have hZ0 := Z.nonneg y hy.le t ht.le
      have hZ1' := hZ1 y hy.le t ht.le
      have hS0 : 0 < Si d t1 c ε y t := lt_of_le_of_lt hZ0 hlt
      have hT : 0 < t + t1 := by linarith
      have e : Sirr d t1 c ε y t + ((d : ℝ) - 1) / y * Sir d t1 c ε y t - Sit d t1 c ε y t =
          ε * (2 * d * c * Real.exp (2 * d * t) * y ^ 2) := by
        unfold Sirr Sir Sit
        field_simp
        ring
      have h2 : 0 ≤ ε * (2 * d * c * Real.exp (2 * d * t) * y ^ 2) := by positivity
      have h3 : 0 ≤ Si d t1 c ε y t - Z.uHat y t * Si d t1 c ε y t := by nlinarith
      linarith)
    (fun y hy t ht _ => by
      rw [Z.pde y hy t ht, L1_g, L1_gamma])
    hinit

/-- **Invasion of large balls.** -/
theorem inv_ball_pos {d : ℕ} (hd : 0 < d) (Z : FKPPSol L1 d)
    (h1 : ∀ r ≥ 0, Z.uHat r 0 ≤ 1) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (hηρ : ∀ r ∈ Icc 0 ρ, η ≤ Z.uHat r 0) :
    ∀ R > 0, ∃ σ ≥ 1, ∃ η' > 0, ∀ r ∈ Icc 0 R, η' ≤ Z.uHat r σ := by
  intro R hR
  set p := -(d : ℝ) / 2 with hp
  have hp0 : p ≤ 0 := by
    have : (0:ℝ) ≤ d := Nat.cast_nonneg d
    rw [hp]; linarith
  set σ := R ^ 2 + 1 with hσ
  have hσ1 : 1 ≤ σ := by nlinarith
  set target := (σ + 1) ^ p * Real.exp (-(1 / 4)) / 2 /
    (Real.exp (2 * d * σ) * (1 + R ^ 2)) with htarget
  have htp : 0 < target := by
    have : 0 < (σ + 1) ^ p := Real.rpow_pos_of_pos (by linarith) _
    positivity
  -- choose x ≥ 1 with x^{d/2} e^{-(ρ²/4) x} ≤ target
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d : ℝ) / 2) (ρ ^ 2 / 4)
    (by positivity)
  obtain ⟨x, hx⟩ := eventually_atTop.1 ((hlim.eventually (ge_mem_nhds htp)).and
    (eventually_ge_atTop (1:ℝ)))
  obtain ⟨hxt, hx1⟩ := hx x le_rfl
  have hx0 : 0 < x := by linarith
  set t1 := x⁻¹ with ht1
  have ht10 : 0 < t1 := by positivity
  have ht11 : t1 ≤ 1 := by rw [ht1]; exact inv_le_one_of_one_le₀ hx1
  set c := t1 ^ p * Real.exp (-(ρ ^ 2) / (4 * t1)) with hc
  have hc0 : 0 ≤ c := by
    have : 0 < t1 ^ p := Real.rpow_pos_of_pos ht10 _
    positivity
  have hcx : c = x ^ ((d : ℝ) / 2) * Real.exp (-(ρ ^ 2 / 4) * x) := by
    rw [hc, ht1, Real.inv_rpow hx0.le, hp, neg_div, Real.rpow_neg hx0.le, inv_inv]
    congr 2
    field_simp
  have hct : c ≤ target := by rw [hcx]; exact hxt
  set ε := η * t1 ^ (-p) with hε
  have hε0 : 0 < ε := by
    have : 0 < t1 ^ (-p) := Real.rpow_pos_of_pos ht10 _
    positivity
  have hεt : ε * t1 ^ p = η := by
    rw [hε, mul_assoc, ← Real.rpow_add ht10]; simp
  -- initial comparison
  have hinit : ∀ r ≥ 0, Si d t1 c ε r 0 ≤ Z.uHat r 0 := by
    intro r hr
    have hZ0 := Z.nonneg r hr 0 le_rfl
    unfold Si Gk
    simp only [zero_add, mul_zero, Real.exp_zero, mul_one]
    rw [← hp]
    rcases le_or_gt r ρ with hrρ | hrρ
    · have hG : t1 ^ p * Real.exp (-(r ^ 2) / (4 * t1)) ≤ t1 ^ p := by
        have h2 : Real.exp (-(r ^ 2) / (4 * t1)) ≤ 1 := by
          rw [Real.exp_le_one_iff, neg_div]
          have : 0 ≤ r ^ 2 / (4 * t1) := by positivity
          linarith
        have := Real.rpow_pos_of_pos ht10 p
        nlinarith
      have hh : 0 ≤ c * (1 + r ^ 2) := by positivity
      have := hηρ r ⟨hr, hrρ⟩
      calc ε * (t1 ^ p * Real.exp (-(r ^ 2) / (4 * t1)) - c * (1 + r ^ 2))
          ≤ ε * t1 ^ p := mul_le_mul_of_nonneg_left (by linarith) hε0.le
        _ = η := hεt
        _ ≤ Z.uHat r 0 := this
    · have hG : t1 ^ p * Real.exp (-(r ^ 2) / (4 * t1)) ≤ c := by
        rw [hc]
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos ht10 _).le
        apply Real.exp_le_exp.2
        rw [neg_div, neg_div, neg_le_neg_iff]
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith
      have : c ≤ c * (1 + r ^ 2) := by nlinarith
      have : ε * (t1 ^ p * Real.exp (-(r ^ 2) / (4 * t1)) - c * (1 + r ^ 2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hε0.le (by linarith)
      linarith
  have hcmp := Si_le hd Z h1 ht10 hc0 hε0.le hinit
  -- lower bound for S at time σ on [0, R]
  refine ⟨σ, hσ1, ε * ((σ + 1) ^ p * Real.exp (-(1 / 4)) / 2), ?_, ?_⟩
  · have : 0 < (σ + 1) ^ p := Real.rpow_pos_of_pos (by linarith) _
    positivity
  intro r hr
  refine le_trans ?_ (hcmp r hr.1 σ (by linarith))
  unfold Si Gk
  rw [← hp]
  apply mul_le_mul_of_nonneg_left _ hε0.le
  have hG1 : (σ + 1) ^ p ≤ (σ + t1) ^ p :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hp0
  have hG2 : Real.exp (-(1 / 4)) ≤ Real.exp (-(r ^ 2) / (4 * (σ + t1))) := by
    apply Real.exp_le_exp.2
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
    have : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr.1 hr.2 2
    nlinarith
  have hGa : (σ + 1) ^ p * Real.exp (-(1 / 4)) ≤
      (σ + t1) ^ p * Real.exp (-(r ^ 2) / (4 * (σ + t1))) :=
    mul_le_mul hG1 hG2 (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) _)
  have hh : c * Real.exp (2 * d * σ) * (1 + r ^ 2) ≤ (σ + 1) ^ p * Real.exp (-(1 / 4)) / 2 := by
    have hr2 : 1 + r ^ 2 ≤ 1 + R ^ 2 := by nlinarith [pow_le_pow_left₀ hr.1 hr.2 2]
    have hpos : 0 < Real.exp (2 * d * σ) * (1 + R ^ 2) := by positivity
    calc c * Real.exp (2 * d * σ) * (1 + r ^ 2) ≤ target * (Real.exp (2 * d * σ) * (1 + R ^ 2)) := by
          rw [mul_assoc]
          exact mul_le_mul hct (mul_le_mul_of_nonneg_left hr2 (Real.exp_pos _).le)
            (by positivity) htp.le
      _ = (σ + 1) ^ p * Real.exp (-(1 / 4)) / 2 := by
          rw [htarget]; field_simp
  linarith

end Inv

end GrowingHost.SatBramson
