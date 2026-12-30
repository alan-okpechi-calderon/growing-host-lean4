/-
  GrowingHost/SatBramsonBump.lean

  Bump sub-solutions with logistic amplitude for the STATIC radial Fisher–KPP equation
      Z_σ = Z_rr + ((d-1)/r) Z_r + Z - Z²      (Z : FKPPSol L1 d).

  * `bump_ineq_gen`: b_R'' + β b_R' ≥ -(3/8)(5/R + β₀)² b_R whenever β z ≤ β₀ R (the identity of
    `Spread.bump_ineq` only uses this one-sided bound).  For the radial drift β = (d-1)/y and a bump
    centred at Y₀ ≥ 0, z = y - Y₀ gives β z = (d-1)(1 - Y₀/y) ≤ d - 1, so β₀ = (d-1)/R works for
    every centre, including the centred bump Y₀ = 0.
  * `static_bump_le`: S(y,t) = A(t) b_R(y - Y₀) (Y₀ = 0 or Y₀ ≥ R) lies below Z for t > t₀ if it does
    at t₀ and A' + A (μ_R + A - 1) ≤ 0, μ_R = (3/8)(5/R + (d-1)/R)².
  * `Alog`: the logistic solution A' = A (a - A), A(t₀) = A₀, with a - A(t) ≤ a²/(A₀ e^{a(t-t₀)}).
  * `static_bump_logistic`: the combination used for the saturation behind the front.

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatBramsonInv
import GrowingHost.SpreadBump

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatBramson

open GrowingHost.MovingMP GrowingHost.SatRadial GrowingHost.Spread MaxPrinciple

/-- **Generalised drift inequality**: only β z ≤ β₀ R is needed. -/
lemma bump_ineq_gen {R z β β0 : ℝ} (hR : 0 < R) (hβz : β * z ≤ β0 * R) :
    -((3 / 8) * (5 / R + β0) ^ 2) * bump R z ≤ bump2 R z + β * bump1 R z := by
  set q := 1 - z ^ 2 / R ^ 2 with hq
  rcases le_or_gt q 0 with h | h
  · simp [bump, bump1, bump2, psi, psi1, psi2, ← hq, max_eq_right h]
  · have hm : max q 0 = q := max_eq_left h.le
    have hid : bump2 R z + β * bump1 R z - (-((3 / 8) * (5 / R + β0) ^ 2) * bump R z) =
        6 * q * ((2 / R - (5 / R + β0) * q / 4) ^ 2 + q * (β0 * R - β * z) / R ^ 2) := by
      simp only [bump, bump1, bump2, psi, psi1, psi2, ← hq, hm]
      rw [hq]
      field_simp
      ring
    have hnn : 0 ≤ 6 * q * ((2 / R - (5 / R + β0) * q / 4) ^ 2 + q * (β0 * R - β * z) / R ^ 2) := by
      have : 0 ≤ β0 * R - β * z := by linarith
      positivity
    linarith

/-- The radial drift bound for a bump centred at Y₀ ≥ 0. -/
lemma drift_bound {D y Y0 R : ℝ} (hD : 0 ≤ D) (hy : 0 < y) (hY0 : 0 ≤ Y0) (hR : 0 < R) :
    D / y * (y - Y0) ≤ D / R * R := by
  have e1 : D / R * R = D := div_mul_cancel₀ D hR.ne'
  have e2 : D / y * (y - Y0) = D - D * Y0 / y := by field_simp
  rw [e1, e2]
  have : 0 ≤ D * Y0 / y := by positivity
  linarith

/-- μ_R = (3/8)(5/R + (d-1)/R)². -/
def muR (D R : ℝ) : ℝ := (3 / 8) * (5 / R + D / R) ^ 2

lemma muR_nonneg (D R : ℝ) : 0 ≤ muR D R := by unfold muR; positivity

lemma muR_anti {D R R' : ℝ} (hD : 0 ≤ D) (hR : 0 < R) (hRR : R ≤ R') : muR D R' ≤ muR D R := by
  unfold muR
  have h1 : 5 / R' + D / R' ≤ 5 / R + D / R := by
    have := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 5 + D by linarith) hR hRR
    rw [add_div, add_div] at this; exact this
  have h0 : 0 ≤ 5 / R' + D / R' := by
    have : 0 < R' := hR.trans_le hRR
    positivity
  nlinarith

lemma muR_le {D R ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) (hR : (3 / 8) * (5 + D) ^ 2 / ε ≤ R ^ 2)
    (hR0 : 0 < R) : muR D R ≤ ε := by
  unfold muR
  have e : (5 / R + D / R) ^ 2 = (5 + D) ^ 2 / R ^ 2 := by field_simp
  rw [e, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hε] at hR
  linarith

/-! ### The static bump comparison -/

/-- S(y, t) = A(t) b_R(y - Y₀). -/
def Sc (A : ℝ → ℝ) (R Y0 y t : ℝ) : ℝ := A t * bump R (y - Y0)

theorem static_bump_le {d : ℕ} (hd : 0 < d) (Z : FKPPSol L1 d) {t0 : ℝ} (ht0 : 0 ≤ t0)
    (A A' : ℝ → ℝ) {R Y0 AB : ℝ} (hR : 0 < R) (hY0 : Y0 = 0 ∨ R ≤ Y0)
    (hAc : ContinuousOn A (Ici t0)) (hA'c : ContinuousOn A' (Ioi t0))
    (hA : ∀ t > t0, HasDerivAt A (A' t) t)
    (hA0 : ∀ t ≥ t0, 0 ≤ A t) (hAB : ∀ t > t0, A t ≤ AB)
    (hgrow : ∀ t > t0, A' t + A t * (muR ((d : ℝ) - 1) R + A t - 1) ≤ 0)
    (hinit : ∀ y ≥ 0, Sc A R Y0 y t0 ≤ Z.uHat y t0) :
    ∀ y ≥ 0, ∀ t > t0, Sc A R Y0 y t ≤ Z.uHat y t := by
  have hY00 : 0 ≤ Y0 := by rcases hY0 with h | h <;> linarith
  set D := (d : ℝ) - 1 with hDdef
  have hD : 0 ≤ D := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hsub : Ici (0:ℝ) ×ˢ Ioi t0 ⊆ Ici 0 ×ˢ Ioi 0 :=
    fun p hp => ⟨hp.1, lt_of_le_of_lt ht0 hp.2⟩
  have hz2 : ∀ {T : Set ℝ}, ContinuousOn (fun p : ℝ × ℝ => p.1 - Y0) (Ici 0 ×ˢ T) :=
    fun {_} => continuousOn_fst.sub continuousOn_const
  have hA2 : ContinuousOn (fun p : ℝ × ℝ => A p.2) (Ici 0 ×ˢ Ici t0) := contOn_snd hAc
  have hA2' : ContinuousOn (fun p : ℝ × ℝ => A p.2) (Ici 0 ×ˢ Ioi t0) :=
    contOn_snd (hAc.mono Ioi_subset_Ici_self)
  have hS_c : ContinuousOn (fun p : ℝ × ℝ => Sc A R Y0 p.1 p.2) (Ici 0 ×ˢ Ici t0) :=
    hA2.mul ((continuous_bump R).comp_continuousOn hz2)
  refine compare_general L1 d hd ht0 (Sc A R Y0) (fun y t => A' t * bump R (y - Y0))
    (fun y t => A t * bump1 R (y - Y0)) (fun y t => A t * bump2 R (y - Y0))
    Z.uHat Z.uHat_t Z.uHat_y Z.uHat_yy
    (trace_shift_of_contOn hS_c) (trace_shift_sol Z ht0)
    (hS_c.mono (prod_mono le_rfl Ioi_subset_Ici_self))
    ((contOn_snd hA'c).mul ((continuous_bump R).comp_continuousOn hz2))
    (hA2'.mul ((continuous_bump1 R).comp_continuousOn hz2))
    (hA2'.mul ((continuous_bump2 R).comp_continuousOn hz2))
    (Z.cont.mono hsub) (Z.cont_t.mono hsub) (Z.cont_y.mono hsub) (Z.cont_yy.mono hsub)
    (fun y _ t ht => by
      unfold Sc
      exact (hA t ht).mul_const _)
    (fun y _ t _ => by
      unfold Sc
      have hb : HasDerivAt (fun r : ℝ => bump R (r - Y0)) (bump1 R (y - Y0) * 1) y :=
        (hasDerivAt_bump R _).comp y ((hasDerivAt_id y).sub_const Y0)
      simpa using (hb.const_mul (A t)).hasDerivWithinAt)
    (fun y _ t _ => by
      have hb : HasDerivAt (fun r : ℝ => bump1 R (r - Y0)) (bump2 R (y - Y0) * 1) y :=
        (hasDerivAt_bump1 R _).comp y ((hasDerivAt_id y).sub_const Y0)
      simpa using hb.const_mul (A t))
    ?_
    (fun y hy t ht => Z.hasDeriv_t y hy t (lt_of_le_of_lt ht0 ht))
    (fun y hy t ht => Z.hasDeriv_y y hy t (lt_of_le_of_lt ht0 ht))
    (fun y hy t ht => Z.hasDeriv_yy y hy t (lt_of_le_of_lt ht0 ht))
    (fun t ht => Z.neumann t (lt_of_le_of_lt ht0 ht))
    (B := max AB 0) ?_
    (fun y hy t ht => Z.nonneg y hy t (le_of_lt (lt_of_le_of_lt ht0 ht))) ?_ ?_ hinit
  · -- Neumann at y = 0
    intro t _
    show A t * bump1 R (0 - Y0) = 0
    rcases hY0 with h | h
    · simp [h, bump1]
    · have hz : R ≤ |0 - Y0| := by
        rw [zero_sub, abs_neg, abs_of_nonneg hY00]; exact h
      rw [bump1_eq_zero hR hz, mul_zero]
  · intro y _ t ht
    unfold Sc
    have hb0 := bump_nonneg R (y - Y0)
    have hb1 := bump_le_one R (y - Y0)
    have hAt := hA0 t ht.le
    calc A t * bump R (y - Y0) ≤ A t * 1 := mul_le_mul_of_nonneg_left hb1 hAt
      _ ≤ max AB 0 := by rw [mul_one]; exact (hAB t ht).trans (le_max_left _ _)
  · -- sub-solution inequality
    intro y hy t ht hlt
    rw [L1_g, L1_gamma]
    simp only [inv_one, one_pow, one_mul, mul_zero, sub_zero]
    have hu0 := Z.nonneg y hy.le t (le_of_lt (lt_of_le_of_lt ht0 ht))
    have hAt := hA0 t ht.le
    set b := bump R (y - Y0)
    have hb0 : 0 ≤ b := bump_nonneg R (y - Y0)
    have hb1 : b ≤ 1 := bump_le_one R (y - Y0)
    have hSlt : Z.uHat y t < A t * b := hlt
    have huA : Z.uHat y t ≤ A t := by nlinarith
    have hineq := bump_ineq_gen (z := y - Y0) hR (drift_bound hD hy hY00 hR)
    have hg := hgrow t ht
    have h1 : -(A t * muR D R * b) ≤ A t * (bump2 R (y - Y0) + D / y * bump1 R (y - Y0)) := by
      have := mul_le_mul_of_nonneg_left hineq hAt
      unfold muR; linarith
    have h3 : Z.uHat y t * A t * b ≤ A t * A t * b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right huA hAt) hb0
    have h4 : (A' t + A t * (muR D R + A t - 1)) * b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hg hb0
    show A' t * b ≤ A t * bump2 R (y - Y0) + D / y * (A t * bump1 R (y - Y0)) + A t * b -
      Z.uHat y t * (A t * b)
    nlinarith
  · intro y hy t ht _
    rw [Z.pde y hy t (lt_of_le_of_lt ht0 ht), L1_g, L1_gamma]

/-! ### The logistic amplitude -/

/-- A(t) = a A₀ E / ((a - A₀) + A₀ E), E = e^{a (t - t₀)}: A' = A (a - A), A(t₀) = A₀. -/
def Alog (a A0 t0 t : ℝ) : ℝ :=
  a * A0 * Real.exp (a * (t - t0)) / ((a - A0) + A0 * Real.exp (a * (t - t0)))

def Alog' (a A0 t0 t : ℝ) : ℝ := Alog a A0 t0 t * (a - Alog a A0 t0 t)

section Logistic

variable {a A0 t0 : ℝ}

lemma Alog_den_pos (ha : 0 < a) (hA0 : 0 < A0) (hAa : A0 ≤ a) (t : ℝ) :
    0 < (a - A0) + A0 * Real.exp (a * (t - t0)) := by
  have : 0 < A0 * Real.exp (a * (t - t0)) := by positivity
  linarith

lemma Alog_hasDerivAt (ha : 0 < a) (hA0 : 0 < A0) (hAa : A0 ≤ a) (t : ℝ) :
    HasDerivAt (Alog a A0 t0) (Alog' a A0 t0 t) t := by
  have hE : HasDerivAt (fun τ => Real.exp (a * (τ - t0))) (Real.exp (a * (t - t0)) * a) t := by
    have := (((hasDerivAt_id t).sub_const t0).const_mul a).exp
    simpa using this
  have hden := Alog_den_pos (t0 := t0) ha hA0 hAa t
  have h := (hE.const_mul (a * A0)).div ((hE.const_mul A0).const_add (a - A0)) hden.ne'
  unfold Alog'
  unfold Alog
  refine (h.congr_deriv ?_)
  field_simp

lemma Alog_continuous (ha : 0 < a) (hA0 : 0 < A0) (hAa : A0 ≤ a) : Continuous (Alog a A0 t0) :=
  continuous_iff_continuousAt.2 fun t => (Alog_hasDerivAt ha hA0 hAa t).continuousAt

lemma Alog_nonneg (ha : 0 < a) (hA0 : 0 < A0) (hAa : A0 ≤ a) (t : ℝ) : 0 ≤ Alog a A0 t0 t := by
  unfold Alog
  have := Alog_den_pos (t0 := t0) ha hA0 hAa t
  positivity

lemma Alog_le (ha : 0 < a) (hA0 : 0 < A0) (hAa : A0 ≤ a) (t : ℝ) : Alog a A0 t0 t ≤ a := by
  unfold Alog
  have hden := Alog_den_pos (t0 := t0) ha hA0 hAa t
  rw [div_le_iff₀ hden]
  nlinarith

lemma Alog_init (ha : 0 < a) : Alog a A0 t0 t0 = A0 := by
  unfold Alog
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  rw [show a - A0 + A0 = a by ring]
  field_simp

/-- a - A(t) ≤ a² / (A₀ e^{a(t-t₀)}). -/
lemma Alog_gap (ha : 0 < a) (hA0 : 0 < A0) (hAa : A0 ≤ a) (t : ℝ) :
    a - Alog a A0 t0 t ≤ a ^ 2 / (A0 * Real.exp (a * (t - t0))) := by
  have hden := Alog_den_pos (t0 := t0) ha hA0 hAa t
  have hE : 0 < A0 * Real.exp (a * (t - t0)) := by positivity
  have e : a - Alog a A0 t0 t = a * (a - A0) / ((a - A0) + A0 * Real.exp (a * (t - t0))) := by
    unfold Alog; field_simp; ring
  rw [e, div_le_div_iff₀ hden hE]
  have h1 : a * (a - A0) ≤ a ^ 2 := by nlinarith
  have h2 : A0 * Real.exp (a * (t - t0)) ≤ (a - A0) + A0 * Real.exp (a * (t - t0)) := by linarith
  calc a * (a - A0) * (A0 * Real.exp (a * (t - t0)))
      ≤ a ^ 2 * (A0 * Real.exp (a * (t - t0))) := mul_le_mul_of_nonneg_right h1 hE.le
    _ ≤ a ^ 2 * ((a - A0) + A0 * Real.exp (a * (t - t0))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- After a waiting time τ(ε) (uniform in the starting time), A ≥ a - ε. -/
lemma Alog_ge (ha : 0 < a) (hA0 : 0 < A0) (hAa : A0 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ ≥ 0, ∀ s0 t, s0 + τ ≤ t → a - ε ≤ Alog a A0 s0 t := by
  set τ := max 0 (Real.log (a ^ 2 / (A0 * ε)) / a) with hτ
  refine ⟨τ, le_max_left _ _, fun s0 t ht => ?_⟩
  have hg := Alog_gap (t0 := s0) ha hA0 hAa t
  have hx : Real.log (a ^ 2 / (A0 * ε)) ≤ a * (t - s0) := by
    have : Real.log (a ^ 2 / (A0 * ε)) / a ≤ t - s0 := (le_max_right _ _).trans (by linarith)
    rw [div_le_iff₀ ha] at this; linarith
  have hE : a ^ 2 / (A0 * ε) ≤ Real.exp (a * (t - s0)) := by
    calc a ^ 2 / (A0 * ε) = Real.exp (Real.log (a ^ 2 / (A0 * ε))) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (a * (t - s0)) := Real.exp_le_exp.2 hx
  have h2 : a ^ 2 / (A0 * Real.exp (a * (t - s0))) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hE
    nlinarith
  linarith

end Logistic

/-- **Logistic bump sub-solution.**  If Z(·, t₀) ≥ δ > 0 on {y ≥ 0 : |y - Y₀| < R}, Y₀ = 0 or
Y₀ ≥ R, and μ_R < 1, then with a = 1 - μ_R, A₀ = min δ a:
  Z(y, t) ≥ Alog a A₀ t₀ t · b_R(y - Y₀) for all y ≥ 0, t > t₀. -/
theorem static_bump_logistic {d : ℕ} (hd : 0 < d) (Z : FKPPSol L1 d) {t0 : ℝ} (ht0 : 0 ≤ t0)
    {R Y0 δ : ℝ} (hR : 0 < R) (hY0 : Y0 = 0 ∨ R ≤ Y0) (hδ : 0 < δ)
    (hμ : muR ((d : ℝ) - 1) R < 1)
    (hpos : ∀ y ≥ 0, |y - Y0| < R → δ ≤ Z.uHat y t0) :
    ∀ y ≥ 0, ∀ t > t0, Alog (1 - muR ((d : ℝ) - 1) R) (min δ (1 - muR ((d : ℝ) - 1) R)) t0 t *
      bump R (y - Y0) ≤ Z.uHat y t := by
  set a := 1 - muR ((d : ℝ) - 1) R with ha
  have ha0 : 0 < a := by linarith
  set A0 := min δ a with hA0
  have hA00 : 0 < A0 := lt_min hδ ha0
  have hAa : A0 ≤ a := min_le_right _ _
  have := static_bump_le hd Z ht0 (Alog a A0 t0) (Alog' a A0 t0) (AB := a) hR hY0
    (Alog_continuous ha0 hA00 hAa).continuousOn
    ((continuous_iff_continuousAt.2 fun t => ?_).continuousOn)
    (fun t _ => Alog_hasDerivAt ha0 hA00 hAa t)
    (fun t _ => Alog_nonneg ha0 hA00 hAa t) (fun t _ => Alog_le ha0 hA00 hAa t)
    (fun t _ => by
      unfold Alog'
      rw [ha]; ring_nf; exact le_rfl)
    (fun y hy => by
      unfold Sc
      rw [Alog_init ha0]
      by_cases hyR : |y - Y0| < R
      · have h1 := hpos y hy hyR
        have hb := bump_le_one R (y - Y0)
        have hb0 := bump_nonneg R (y - Y0)
        calc A0 * bump R (y - Y0) ≤ A0 * 1 := mul_le_mul_of_nonneg_left hb hA00.le
          _ ≤ δ := by rw [mul_one]; exact min_le_left _ _
          _ ≤ Z.uHat y t0 := h1
      · push Not at hyR
        rw [bump_eq_zero hR hyR, mul_zero]
        exact Z.nonneg y hy t0 ht0)
  · exact this
  · unfold Alog'
    exact ((Alog_continuous ha0 hA00 hAa).continuousAt).mul
      (continuousAt_const.sub (Alog_continuous ha0 hA00 hAa).continuousAt)

end GrowingHost.SatBramson
