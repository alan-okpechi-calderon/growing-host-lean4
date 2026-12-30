/-
  GrowingHost/SpreadUpper.lean

  Upper bound for rev3 Theorem (unbdd-spread)(c): comparison with the explicit radial Gaussian
  super-solution
      U(y, t) = K exp(G_d(t) - (d/2) ln σ(t) - y² / (4 σ(t))),   σ(t) = s(t) + σ₀,
  which solves ∂_t U = g⁻² (U_yy + ((d-1)/y) U_y) + (1 - dγ) U exactly.  Consequence: for every
  σ₀ > 0 there is C with  û(y, t) ≥ θ  ⟹  y² ≤ 4 (s_∞ + σ₀)(G_d(t) + C).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SpreadCompare

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.Spread

variable (L : GrowthLaw)

/-! ### Clock facts -/

lemma s_mono : MonotoneOn L.s (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (BernoulliComp.s_contOn L)
  · intro t ht
    rw [interior_Ici] at ht
    exact (L.hasDerivAt_s ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    rw [(L.hasDerivAt_s ht).deriv]
    positivity

lemma s_le_lim {sI : ℝ} (hs : Tendsto L.s atTop (𝓝 sI)) {t : ℝ} (ht : 0 ≤ t) : L.s t ≤ sI :=
  ge_of_tendsto hs (by
    filter_upwards [eventually_ge_atTop t] with τ hτ
    exact s_mono L ht (le_trans ht hτ) hτ)

lemma lim_pos {sI : ℝ} (hs : Tendsto L.s atTop (𝓝 sI)) : 0 < sI :=
  lt_of_lt_of_le (BernoulliComp.s_pos L one_pos) (s_le_lim L hs zero_le_one)

/-! ### The Gaussian super-solution -/

/-- Exponent of U. -/
def gexp (d : ℕ) (σ0 y t : ℝ) : ℝ :=
  L.Gd d t - (d : ℝ) / 2 * Real.log (L.s t + σ0) - y ^ 2 / (4 * (L.s t + σ0))

def Ug (d : ℕ) (K σ0 y t : ℝ) : ℝ := K * Real.exp (gexp L d σ0 y t)

def Ugt (d : ℕ) (K σ0 y t : ℝ) : ℝ :=
  Ug L d K σ0 y t * ((1 - (d : ℝ) * L.gamma t) - (d : ℝ) / 2 * ((L.g t)⁻¹ ^ 2 / (L.s t + σ0)) +
    y ^ 2 / 4 * ((L.g t)⁻¹ ^ 2 / (L.s t + σ0) ^ 2))

def Ugy (d : ℕ) (K σ0 y t : ℝ) : ℝ := Ug L d K σ0 y t * (-(y / (2 * (L.s t + σ0))))

def Ugyy (d : ℕ) (K σ0 y t : ℝ) : ℝ :=
  Ug L d K σ0 y t * ((y / (2 * (L.s t + σ0))) ^ 2 - 1 / (2 * (L.s t + σ0)))

lemma sig_pos {σ0 : ℝ} (hσ0 : 0 < σ0) {t : ℝ} (ht : 0 ≤ t) : 0 < L.s t + σ0 := by
  have := L.s_nonneg ht; linarith

lemma Ug_hasDerivAt_y (d : ℕ) (K σ0 y t : ℝ) :
    HasDerivAt (fun r => Ug L d K σ0 r t) (Ugy L d K σ0 y t) y := by
  unfold Ug Ugy gexp
  have h : HasDerivAt (fun r : ℝ => L.Gd d t - (d : ℝ) / 2 * Real.log (L.s t + σ0) -
      r ^ 2 / (4 * (L.s t + σ0))) (-(2 * y / (4 * (L.s t + σ0)))) y := by
    have := ((hasDerivAt_pow 2 y).div_const (4 * (L.s t + σ0))).const_sub
      (L.Gd d t - (d : ℝ) / 2 * Real.log (L.s t + σ0))
    refine this.congr_deriv ?_
    push_cast; ring
  have he : 2 * y / (4 * (L.s t + σ0)) = y / (2 * (L.s t + σ0)) := by
    by_cases hσ : L.s t + σ0 = 0
    · simp [hσ]
    · field_simp; ring
  refine (h.exp.const_mul K).congr_deriv ?_
  rw [he]
  unfold Ug gexp
  ring

lemma Ugy_hasDerivAt_y (d : ℕ) (K σ0 y t : ℝ) :
    HasDerivAt (fun r => Ugy L d K σ0 r t) (Ugyy L d K σ0 y t) y := by
  unfold Ugy Ugyy
  have h1 := Ug_hasDerivAt_y L d K σ0 y t
  have h2 : HasDerivAt (fun r : ℝ => -(r / (2 * (L.s t + σ0)))) (-(1 / (2 * (L.s t + σ0)))) y :=
    ((hasDerivAt_id y).div_const _).neg
  refine (h1.mul h2).congr_deriv ?_
  unfold Ugy
  ring

lemma Ug_hasDerivAt_t (d : ℕ) (K : ℝ) {σ0 : ℝ} (hσ0 : 0 < σ0) (y : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ => Ug L d K σ0 y τ) (Ugt L d K σ0 y t) t := by
  unfold Ug Ugt
  have hσ := sig_pos L hσ0 ht.le
  have hs : HasDerivAt (fun τ => L.s τ + σ0) ((L.g t)⁻¹ ^ 2) t := (L.hasDerivAt_s ht).add_const σ0
  have hG := L.hasDerivAt_Gd d ht.le
  have hlog := (hs.log hσ.ne').const_mul ((d : ℝ) / 2)
  have hinv := (hs.const_mul 4).inv (by positivity)
  have hq := hinv.const_mul (y ^ 2)
  have he : HasDerivAt (gexp L d σ0 y)
      ((1 - (d : ℝ) * L.gamma t) - (d : ℝ) / 2 * ((L.g t)⁻¹ ^ 2 / (L.s t + σ0)) +
        y ^ 2 / 4 * ((L.g t)⁻¹ ^ 2 / (L.s t + σ0) ^ 2)) t := by
    have := (hG.sub hlog).sub hq
    unfold gexp
    refine (this.congr_deriv ?_).congr_of_eventuallyEq ?_
    · field_simp; ring
    · exact Eventually.of_forall fun τ => by simp [div_eq_mul_inv]
  exact (he.exp.const_mul K).congr_deriv (by unfold Ug; ring)

lemma Ug_pos {d : ℕ} {K : ℝ} (hK : 0 < K) (σ0 y t : ℝ) : 0 < Ug L d K σ0 y t :=
  mul_pos hK (Real.exp_pos _)

/-- U solves the linear equation exactly. -/
lemma Ug_pde (d : ℕ) (K : ℝ) {σ0 : ℝ} (hσ0 : 0 < σ0) {y : ℝ} (hy : 0 < y) {t : ℝ} (ht : 0 ≤ t) :
    Ugt L d K σ0 y t = (L.g t)⁻¹ ^ 2 * (Ugyy L d K σ0 y t + ((d : ℝ) - 1) / y * Ugy L d K σ0 y t) +
      (1 - (d : ℝ) * L.gamma t) * Ug L d K σ0 y t := by
  have hσ := sig_pos L hσ0 ht
  unfold Ugt Ugyy Ugy
  field_simp
  ring

lemma gexp_contOn (d : ℕ) {σ0 : ℝ} (hσ0 : 0 < σ0) :
    ContinuousOn (fun p : ℝ × ℝ => gexp L d σ0 p.1 p.2) (Ici 0 ×ˢ Ici 0) := by
  unfold gexp
  have hs := contOn_snd (S := Ici 0) (BernoulliComp.s_contOn L)
  have hσ : ContinuousOn (fun p : ℝ × ℝ => L.s p.2 + σ0) (Ici 0 ×ˢ Ici 0) := hs.add continuousOn_const
  have hpos : ∀ p ∈ Ici (0:ℝ) ×ˢ Ici 0, L.s p.2 + σ0 ≠ 0 := fun p hp => (sig_pos L hσ0 hp.2).ne'
  refine ((contOn_snd (BernoulliComp.Gd_contOn L d)).sub
    (continuousOn_const.mul (hσ.log hpos))).sub ?_
  exact (continuousOn_fst.pow 2).div (continuousOn_const.mul hσ)
    (fun p hp => by have := hpos p hp; positivity)

/-! ### The upper bound -/

/-- **Level-set upper bound.**  For every σ₀ > 0 there is C such that û(y, t) ≥ θ (t > 0) forces
y² ≤ 4 (s_∞ + σ₀)(G_d(t) + C). -/
theorem upper_level (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    (init : CompactInitData (fun y => sol.uHat y 0))
    {sI : ℝ} (hs : Tendsto L.s atTop (𝓝 sI)) {θ : ℝ} (hθ : 0 < θ) {σ0 : ℝ} (hσ0 : 0 < σ0) :
    ∃ C : ℝ, ∀ t > 0, ∀ y ≥ 0, θ ≤ sol.uHat y t → y ^ 2 ≤ 4 * (sI + σ0) * (L.Gd d t + C) := by
  set K := init.M0 * Real.exp ((d : ℝ) / 2 * Real.log σ0 + init.y0 ^ 2 / (4 * σ0)) with hK
  have hKpos : 0 < K := mul_pos init.hM0 (Real.exp_pos _)
  obtain ⟨M, -, hM⟩ := sol.bdd
  -- comparison u ≤ U
  have hcmp : ∀ y ≥ 0, ∀ t > 0, sol.uHat y t ≤ Ug L d K σ0 y t := by
    have hsub : Ici (0:ℝ) ×ˢ Ioi (0:ℝ) ⊆ Ici (0:ℝ) ×ˢ Ici (0:ℝ) :=
      fun p hp => ⟨hp.1, mem_Ici.mpr (le_of_lt (mem_Ioi.mp hp.2))⟩
    have hgc := gexp_contOn L d hσ0
    have hUc : ContinuousOn (fun p : ℝ × ℝ => Ug L d K σ0 p.1 p.2) (Ici 0 ×ˢ Ici 0) :=
      continuousOn_const.mul (continuous_exp.comp_continuousOn hgc)
    have hσc : ContinuousOn (fun p : ℝ × ℝ => L.s p.2 + σ0) (Ici 0 ×ˢ Ioi 0) :=
      (contOn_snd (S := Ioi 0) ((BernoulliComp.s_contOn L).mono Ioi_subset_Ici_self)).add
        continuousOn_const
    have hσne : ∀ p ∈ Ici (0:ℝ) ×ˢ Ioi 0, L.s p.2 + σ0 ≠ 0 :=
      fun p hp => (sig_pos L hσ0 (le_of_lt hp.2)).ne'
    have hgI := contOn_snd (S := Ioi 0) (BernoulliComp.diff_contOn L |>.mono Ioi_subset_Ici_self)
    have hγI := contOn_snd (S := Ioi 0) (BernoulliComp.gamma_contOn L |>.mono Ioi_subset_Ici_self)
    have hUI := hUc.mono hsub
    refine compare_general L d hd le_rfl sol.uHat sol.uHat_t sol.uHat_y sol.uHat_yy
      (Ug L d K σ0) (Ugt L d K σ0) (Ugy L d K σ0) (Ugyy L d K σ0)
      (trace_shift_sol sol le_rfl) (trace_shift_of_contOn hUc)
      sol.cont sol.cont_t sol.cont_y sol.cont_yy hUI ?_ ?_ ?_
      (fun y hy t ht => sol.hasDeriv_t y hy t ht) (fun y hy t ht => sol.hasDeriv_y y hy t ht)
      (fun y hy t ht => sol.hasDeriv_yy y hy t ht) (fun t ht => sol.neumann t ht)
      (fun y _ t ht => Ug_hasDerivAt_t L d K hσ0 y ht)
      (fun y _ t _ => (Ug_hasDerivAt_y L d K σ0 y t).hasDerivWithinAt)
      (fun y _ t _ => Ugy_hasDerivAt_y L d K σ0 y t) ?_ (B := M)
      (fun y hy t ht => hM y hy t ht.le) (fun y _ t _ => (Ug_pos L (d := d) hKpos σ0 y t).le) ?_ ?_ ?_
    · unfold Ugt
      exact hUI.mul (((continuousOn_const.sub (continuousOn_const.mul hγI)).sub
        (continuousOn_const.mul (hgI.div hσc hσne))).add
        (((continuousOn_fst.pow 2).div_const 4).mul (hgI.div (hσc.pow 2)
          (fun p hp => pow_ne_zero 2 (hσne p hp)))))
    · unfold Ugy
      exact hUI.mul ((continuousOn_fst.div (continuousOn_const.mul hσc)
        (fun p hp => mul_ne_zero two_ne_zero (hσne p hp))).neg)
    · unfold Ugyy
      exact hUI.mul (((continuousOn_fst.div (continuousOn_const.mul hσc)
        (fun p hp => mul_ne_zero two_ne_zero (hσne p hp))).pow 2).sub
        (continuousOn_const.div (continuousOn_const.mul hσc)
          (fun p hp => mul_ne_zero two_ne_zero (hσne p hp))))
    · intro t _; simp [Ugy]
    · intro y hy t ht hlt
      have hu := sol.pde y hy t ht
      have hU0 := Ug_pos L (d := d) hKpos σ0 y t
      have : Ug L d K σ0 y t * sol.uHat y t ≤ sol.uHat y t * sol.uHat y t :=
        mul_le_mul_of_nonneg_right hlt.le (by linarith)
      rw [hu]; nlinarith
    · intro y hy t ht _
      rw [Ug_pde L d K hσ0 hy ht.le]
      have := sq_nonneg (Ug L d K σ0 y t)
      linarith
    · intro y hy
      have hup := init.upper y hy
      have hU0 : Ug L d K σ0 y 0 = init.M0 * Real.exp ((init.y0 ^ 2 - y ^ 2) / (4 * σ0)) := by
        unfold Ug gexp
        rw [L.Gd_zero, L.s_zero, zero_add, hK, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [hU0]
      split_ifs at hup with hy0
      · have : 1 ≤ Real.exp ((init.y0 ^ 2 - y ^ 2) / (4 * σ0)) := by
          apply Real.one_le_exp
          apply div_nonneg _ (by positivity)
          nlinarith [init.hyStar, init.hy_le]
        nlinarith [init.hM0]
      · exact hup.trans (mul_pos init.hM0 (Real.exp_pos _)).le
  refine ⟨Real.log K - Real.log θ - (d : ℝ) / 2 * Real.log σ0, ?_⟩
  intro t ht y hy hθu
  have hσ := sig_pos L hσ0 ht.le
  have hσle : L.s t + σ0 ≤ sI + σ0 := by linarith [s_le_lim L hs ht.le]
  have hU := le_trans hθu (hcmp y hy t ht)
  have hlog : Real.log θ ≤ Real.log K + gexp L d σ0 y t := by
    have := Real.log_le_log hθ hU
    unfold Ug at this
    rwa [Real.log_mul hKpos.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have hlogσ : Real.log σ0 ≤ Real.log (L.s t + σ0) :=
    Real.log_le_log hσ0 (by linarith [L.s_nonneg ht.le])
  have hdd : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hkey : y ^ 2 / (4 * (L.s t + σ0)) ≤
      L.Gd d t + (Real.log K - Real.log θ - (d : ℝ) / 2 * Real.log σ0) := by
    unfold gexp at hlog
    nlinarith [mul_le_mul_of_nonneg_left hlogσ hdd]
  rw [div_le_iff₀ (by positivity)] at hkey
  set X := L.Gd d t + (Real.log K - Real.log θ - (d : ℝ) / 2 * Real.log σ0)
  rcases le_or_gt 0 X with hX | hX
  · nlinarith
  · nlinarith [sq_nonneg y]

end GrowingHost.Spread
