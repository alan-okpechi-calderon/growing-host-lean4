/-
  GrowingHost/SatEstBound.lean

  Global-in-time bounds for the gradient and Hessian fields of the constructed mild solution
  (SatExist*), and a uniform spatial modulus of continuity of the Hessian field for t ≥ 1.

  The weighted Duhamel form
      U(t) = e^{-t} P_t U₀ + ∫₀ᵗ e^{-(t-s)} P_{t-s} g(U(s)) ds,   g(u) = 2u - u²,
  carries the factor e^{-(t-s)}, so that the singular time integrals are bounded uniformly in t
  by Γ(1/2) (`gamma_half_bound`) and by 4√2 (`beta_bound`).  No restart (semigroup property) is
  needed.

  Main results (S : MildSol d U₀, U₀ continuous with values in [0, 1], v any vector):
  * `abs_Vf_le'`: |∂_v U(x, t)| ≤ C₁(v) ((√t)⁻¹ + Γ(1/2)) for every t > 0;
  * `abs_Hf_le'`: |∂_vv U(x, t)| ≤ C₂(v) t⁻¹ + 2 C₁(v)² (4√2 + Γ(1/2)²) for every t > 0;
  * `Hf_mod`: ∀ ε > 0, ∃ δ > 0, ∀ x x' t, 1 ≤ t → ‖x' - x‖ < δ →
      |∂_vv U(x', t) - ∂_vv U(x, t)| < ε.

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatEstKernel
import GrowingHost.SatExistHess
import GrowingHost.SatExistTime

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatEst

open GrowingHost.SatExist

variable {d : ℕ}

/-- Γ(1/2) (= √π). -/
def Gh : ℝ := Real.Gamma (1 / 2)

lemma Gh_pos : 0 < Gh := Real.Gamma_pos_of_pos (by norm_num)

/-- L¹ norm of ψ₂. -/
def C2 (v : Sp d) : ℝ := ∫ w, |psi2 v w|

lemma C2_nonneg (v : Sp d) : 0 ≤ C2 v := integral_nonneg fun _ => abs_nonneg _

/-- Bound for |g'(U) ∂_v U| at time s. -/
def Fb (v : Sp d) (s : ℝ) : ℝ := 2 * (C1 v * ((Real.sqrt s)⁻¹ + Gh))

lemma Fb_nonneg (v : Sp d) (s : ℝ) : 0 ≤ Fb v s := by
  unfold Fb; have := C1_nonneg v; have := Gh_pos; positivity

lemma Fb_le (v : Sp d) {s : ℝ} (hs : 1 / 2 ≤ s) : Fb v s ≤ Fb v (1 / 2) := by
  unfold Fb
  have := C1_nonneg v
  gcongr

/-- The majorant of e^{-(t-s)} (t-s)^{-1/2} (s^{-1/2} + Γ(1/2)). -/
def Maj (t s : ℝ) : ℝ := (Real.sqrt (t / 2))⁻¹ * ((Real.sqrt s)⁻¹ + (Real.sqrt (t - s))⁻¹) +
  Gh * (Real.exp (-(t - s)) * (Real.sqrt (t - s))⁻¹)

lemma Maj_nonneg (t s : ℝ) : 0 ≤ Maj t s := by
  unfold Maj; have := Gh_pos; positivity

lemma le_Maj {t s : ℝ} (hs : 0 < s) (hst : s < t) :
    Real.exp (-(t - s)) * (Real.sqrt (t - s))⁻¹ * ((Real.sqrt s)⁻¹ + Gh) ≤ Maj t s := by
  unfold Maj
  have he : Real.exp (-(t - s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hp := isq_prod_le hs hst
  have h0 : 0 ≤ (Real.sqrt (t - s))⁻¹ * (Real.sqrt s)⁻¹ := by positivity
  calc Real.exp (-(t - s)) * (Real.sqrt (t - s))⁻¹ * ((Real.sqrt s)⁻¹ + Gh)
      = Real.exp (-(t - s)) * ((Real.sqrt (t - s))⁻¹ * (Real.sqrt s)⁻¹) +
          Gh * (Real.exp (-(t - s)) * (Real.sqrt (t - s))⁻¹) := by ring
    _ ≤ 1 * ((Real.sqrt (t / 2))⁻¹ * ((Real.sqrt s)⁻¹ + (Real.sqrt (t - s))⁻¹)) +
          Gh * (Real.exp (-(t - s)) * (Real.sqrt (t - s))⁻¹) := by
        gcongr
    _ = _ := by ring

lemma Maj_intervalIntegrable {t : ℝ} (ht : 0 ≤ t) : IntervalIntegrable (Maj t) volume 0 t :=
  (beta_intervalIntegrable ht).add ((gamma_half_intervalIntegrable ht).const_mul Gh)

lemma Maj_integral_le {t : ℝ} (ht : 0 < t) :
    ∫ s in (0:ℝ)..t, Maj t s ≤ 4 * Real.sqrt 2 + Gh ^ 2 := by
  unfold Maj
  rw [intervalIntegral.integral_add (beta_intervalIntegrable ht.le)
    ((gamma_half_intervalIntegrable ht.le).const_mul Gh), beta_bound ht,
    intervalIntegral.integral_const_mul]
  have := gamma_half_bound ht.le
  have hG := Gh_pos
  rw [sq]
  gcongr
  exact this

/-- Generic bound for a Duhamel integrand. -/
lemma abs_duh_le {E I K Ck : ℝ} (hE : 0 < E) (hI : 0 ≤ I) (hK : |K| ≤ Ck) :
    |E * (I * K)| ≤ Ck * (E * I) := by
  rw [abs_mul, abs_mul, abs_of_pos hE, abs_of_nonneg hI]
  calc E * (I * |K|) ≤ E * (I * Ck) := by gcongr
    _ = _ := by ring

/-- ∫ |k(u + b)| = ∫ |k|. -/
lemma integral_abs_sub_le_two {k : Sp d → ℝ} (hk : Integrable k) (b : Sp d) :
    ∫ u, |k (u + b) - k u| ≤ 2 * ∫ u, |k u| := by
  have h1 : ∫ u, |k (u + b)| = ∫ u, |k u| :=
    integral_add_right_eq_self (fun u => |k u|) b
  calc ∫ u, |k (u + b) - k u| ≤ ∫ u, (|k (u + b)| + |k u|) :=
        integral_mono (((hk.comp_add_right b).sub hk).abs)
          ((hk.comp_add_right b).abs.add hk.abs) fun u => abs_sub _ _
    _ = 2 * ∫ u, |k u| := by
        rw [integral_add (hk.comp_add_right b).abs hk.abs, h1]; ring

lemma rpow_quarter_le {u η : ℝ} (hu : 0 < u) (huη : u < η) :
    (Real.sqrt u)⁻¹ ≤ η ^ (1 / 4 : ℝ) * u ^ ((1 / 4 : ℝ) - 1) := by
  rw [isq_eq_rpow hu.le]
  have e : u ^ (-(1 / 2 : ℝ)) = u ^ (1 / 4 : ℝ) * u ^ ((1 / 4 : ℝ) - 1) := by
    rw [← Real.rpow_add hu]; norm_num
  rw [e]
  gcongr

section Bounds

variable {U0 : Sp d → ℝ} (hU0c : Continuous U0) (hU0 : ∀ y, 0 ≤ U0 y ∧ U0 y ≤ 1)
  (S : MildSol d U0)
include hU0c hU0

/-- **Gradient bound, uniform in time.** -/
theorem abs_Vf_le' (v x : Sp d) {t : ℝ} (ht : 0 < t) :
    |Vf U0 S.U v x t| ≤ C1 v * ((Real.sqrt t)⁻¹ + Gh) := by
  have hA := S.adm hU0c hU0
  unfold Vf
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have h1 : |Real.exp (-t) * ((Real.sqrt t)⁻¹ * KI (psi1 v) U0 x (Real.sqrt t))| ≤
      C1 v * (Real.sqrt t)⁻¹ := by
    have hk := abs_KI_le (integrable_psi1 v) hU0c (abs_U0 hU0c hU0) x (Real.sqrt t)
    rw [mul_one] at hk
    refine (abs_duh_le (Real.exp_pos _) (inv_pos.2 hst).le hk).trans ?_
    have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have := C1_nonneg v
    calc C1 v * (Real.exp (-t) * (Real.sqrt t)⁻¹) ≤ C1 v * (1 * (Real.sqrt t)⁻¹) := by gcongr
      _ = _ := by ring
  have h2 : |∫ s in (0:ℝ)..t, Real.exp (-(t - s)) *
      ((Real.sqrt (t - s))⁻¹ * KI (psi1 v) (fun y => gR (S.U y s)) x (Real.sqrt (t - s)))| ≤
      C1 v * Gh := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le ht.le
      (Eventually.of_forall fun s hs => ?_)
      ((gamma_half_intervalIntegrable ht.le).const_mul (C1 v))).trans ?_
    · rw [Real.norm_eq_abs]
      have hk := abs_KI_le (integrable_psi1 v) (continuous_slice (F := fun y s => gR (S.U y s))
        hA.contG (show s ∈ Ici 0 from hs.1.le)) (fun y => hA.boundG y s hs.1.le) x
        (Real.sqrt (t - s))
      rw [mul_one] at hk
      exact abs_duh_le (Real.exp_pos _) (inv_nonneg.2 (Real.sqrt_nonneg _)) hk
    · rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (gamma_half_bound ht.le) (C1_nonneg v)
  calc _ ≤ C1 v * (Real.sqrt t)⁻¹ + C1 v * Gh := (abs_add_le _ _).trans (add_le_add h1 h2)
    _ = _ := by ring

lemma abs_dG_le' (v y : Sp d) {s : ℝ} (hs : 0 < s) :
    |dgR (S.U y s) * Vf U0 S.U v y s| ≤ Fb v s := by
  rw [abs_mul]
  have h1 : |dgR (S.U y s)| ≤ 2 := by
    unfold dgR; rw [abs_le]
    constructor <;> linarith [S.nonneg y s hs.le, S.le_one y s hs.le]
  have h2 := abs_Vf_le' hU0c hU0 S v y hs
  unfold Fb
  exact mul_le_mul h1 h2 (abs_nonneg _) zero_le_two

/-- Pointwise bound of the Hessian Duhamel integrand by the majorant. -/
lemma abs_hessIntegrand_le (v x : Sp d) {t s : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    |Real.exp (-(t - s)) * ((Real.sqrt (t - s))⁻¹ *
      KI (psi1 v) (fun y => dgR (S.U y s) * Vf U0 S.U v y s) x (Real.sqrt (t - s)))| ≤
      2 * C1 v ^ 2 * Maj t s := by
  have hdGc : Continuous fun y => dgR (S.U y s) * Vf U0 S.U v y s :=
    continuous_slice (F := fun y s => dgR (S.U y s) * Vf U0 S.U v y s)
      (contOn_dG hU0c hU0 S v) (show s ∈ Ioi 0 from hs)
  rcases hst.lt_or_eq with hst | rfl
  · have hk := abs_KI_le (integrable_psi1 v) hdGc (fun y => abs_dG_le' hU0c hU0 S v y hs) x
      (Real.sqrt (t - s))
    refine (abs_duh_le (Real.exp_pos _) (inv_nonneg.2 (Real.sqrt_nonneg _)) hk).trans ?_
    have hM := le_Maj hs hst
    have hC := C1_nonneg v
    calc (∫ w, |psi1 v w|) * Fb v s * (Real.exp (-(t - s)) * (Real.sqrt (t - s))⁻¹)
        = 2 * C1 v ^ 2 * (Real.exp (-(t - s)) * (Real.sqrt (t - s))⁻¹ *
            ((Real.sqrt s)⁻¹ + Gh)) := by unfold Fb C1; ring
      _ ≤ 2 * C1 v ^ 2 * Maj t s := by gcongr
  · simp only [sub_self, Real.sqrt_zero, inv_zero, zero_mul, mul_zero, abs_zero]
    have := Maj_nonneg s s
    positivity

lemma hessIntegrand_intervalIntegrable (v x : Sp d) {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun s => Real.exp (-(t - s)) * ((Real.sqrt (t - s))⁻¹ *
      KI (psi1 v) (fun y => dgR (S.U y s) * Vf U0 S.U v y s) x (Real.sqrt (t - s)))) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le]
  have hb := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).1
    ((Maj_intervalIntegrable ht.le).const_mul (2 * C1 v ^ 2))
  refine hb.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.mul ?_ ?_)
    · exact ContinuousOn.inv₀ (by fun_prop) fun s hs =>
        (Real.sqrt_pos.2 (show (0:ℝ) < t - s by linarith [hs.2])).ne'
    · exact contOn_KI_dG hU0c hU0 S (integrable_psi1 v) v x
  · rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs => ?_
    rw [Real.norm_eq_abs]
    exact abs_hessIntegrand_le hU0c hU0 S v x hs.1 hs.2.le

lemma abs_hessTerm1_le (v x : Sp d) {t : ℝ} (ht : 0 < t) :
    |Real.exp (-t) * ((Real.sqrt t)⁻¹ * ((Real.sqrt t)⁻¹ * KI (psi2 v) U0 x (Real.sqrt t)))| ≤
      C2 v * t⁻¹ := by
  have hk := abs_KI_le (integrable_psi2 v) hU0c (abs_U0 hU0c hU0) x (Real.sqrt t)
  rw [mul_one] at hk
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  rw [show Real.exp (-t) * ((Real.sqrt t)⁻¹ * ((Real.sqrt t)⁻¹ * KI (psi2 v) U0 x (Real.sqrt t))) =
    Real.exp (-t) * (((Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹) * KI (psi2 v) U0 x (Real.sqrt t)) by ring,
    inv_sqrt_mul_self ht]
  refine (abs_duh_le (Real.exp_pos _) (inv_pos.2 ht).le hk).trans ?_
  have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have := C2_nonneg v
  calc (∫ w, |psi2 v w|) * (Real.exp (-t) * t⁻¹) ≤ C2 v * (1 * t⁻¹) := by
        unfold C2; gcongr
    _ = _ := by ring

/-- **Hessian bound, uniform in time.** -/
theorem abs_Hf_le' (v x : Sp d) {t : ℝ} (ht : 0 < t) :
    |Hf U0 S.U v x t| ≤ C2 v * t⁻¹ + 2 * C1 v ^ 2 * (4 * Real.sqrt 2 + Gh ^ 2) := by
  unfold Hf
  refine (abs_add_le _ _).trans (add_le_add (abs_hessTerm1_le hU0c hU0 v x ht) ?_)
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le ht.le
    (Eventually.of_forall fun s hs => ?_)
    ((Maj_intervalIntegrable ht.le).const_mul (2 * C1 v ^ 2))).trans ?_
  · rw [Real.norm_eq_abs]; exact abs_hessIntegrand_le hU0c hU0 S v x hs.1 hs.2
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (Maj_integral_le ht) (by positivity)

/-- **Uniform spatial modulus of the Hessian field for t ≥ 1.** -/
theorem Hf_mod (v : Sp d) :
    ∀ ε > 0, ∃ δ > 0, ∀ x x' : Sp d, ∀ t : ℝ, 1 ≤ t → ‖x' - x‖ < δ →
      |Hf U0 S.U v x' t - Hf U0 S.U v x t| < ε := by
  intro ε hε
  set C := C1 v with hCdef
  have hC : 0 ≤ C := C1_nonneg v
  set K1 := 2 * C * (4 * Real.sqrt 2 + Gh ^ 2) with hK1
  have hK1n : 0 ≤ K1 := by positivity
  set K2 := 2 * C * Fb v (1 / 2) * Real.Gamma (1 / 4) with hK2
  have hK2n : 0 ≤ K2 := by
    have := Fb_nonneg v (1 / 2); have := Real.Gamma_pos_of_pos (show (0:ℝ) < 1 / 4 by norm_num)
    positivity
  -- choice of ε₁ (far part), η (near part)
  set ε1 := ε / (8 * (K1 + 1)) with hε1
  have hε1p : 0 < ε1 := by positivity
  set c := ε / (8 * (K2 + 1)) with hc
  have hcp : 0 < c := by positivity
  set η := min (1 / 2) (c ^ 4) with hη
  have hηp : 0 < η := lt_min (by norm_num) (by positivity)
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  have hηc : η ^ (1 / 4 : ℝ) ≤ c := by
    calc η ^ (1 / 4 : ℝ) ≤ (c ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hηp.le (min_le_right _ _) (by norm_num)
      _ = c := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hcp.le]; norm_num
  obtain ⟨δ1, hδ1, hδ1m⟩ := transl_mod (continuous_psi1 v) (GDom_psi1 v) ε1 hε1p
  obtain ⟨δ2, hδ2, hδ2m⟩ := transl_mod (continuous_psi2 v) (GDom_psi2 v) (ε / 2) (by positivity)
  refine ⟨min δ2 (δ1 * Real.sqrt η), lt_min hδ2 (mul_pos hδ1 (Real.sqrt_pos.2 hηp)),
    fun x x' t ht hxx => ?_⟩
  have ht0 : 0 < t := by linarith
  have hxx2 : ‖x' - x‖ < δ2 := hxx.trans_le (min_le_left _ _)
  have hxx1 : ‖x' - x‖ < δ1 * Real.sqrt η := hxx.trans_le (min_le_right _ _)
  unfold Hf
  -- term 1
  have hT1 : |Real.exp (-t) * ((Real.sqrt t)⁻¹ * ((Real.sqrt t)⁻¹ * KI (psi2 v) U0 x' (Real.sqrt t)))
      - Real.exp (-t) * ((Real.sqrt t)⁻¹ * ((Real.sqrt t)⁻¹ * KI (psi2 v) U0 x (Real.sqrt t)))|
      < ε / 2 := by
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
    have hs1 : 1 ≤ Real.sqrt t := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt ht
    have hk := abs_KI_sub_le (integrable_psi2 v) hU0c (abs_U0 hU0c hU0) hst x x'
    rw [one_mul] at hk
    have hb : ‖(Real.sqrt t)⁻¹ • (x' - x)‖ < δ2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hst)]
      calc (Real.sqrt t)⁻¹ * ‖x' - x‖ ≤ 1 * ‖x' - x‖ := by
            gcongr; exact inv_le_one_of_one_le₀ hs1
        _ < δ2 := by rw [one_mul]; exact hxx2
    have hk2 := hk.trans_lt (hδ2m _ hb)
    rw [show Real.exp (-t) * ((Real.sqrt t)⁻¹ * ((Real.sqrt t)⁻¹ * KI (psi2 v) U0 x' (Real.sqrt t)))
      - Real.exp (-t) * ((Real.sqrt t)⁻¹ * ((Real.sqrt t)⁻¹ * KI (psi2 v) U0 x (Real.sqrt t))) =
      Real.exp (-t) * (((Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹) *
        (KI (psi2 v) U0 x' (Real.sqrt t) - KI (psi2 v) U0 x (Real.sqrt t))) by ring,
      inv_sqrt_mul_self ht0]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (inv_pos.2 ht0)]
    have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hti : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
    calc Real.exp (-t) * (t⁻¹ * |KI (psi2 v) U0 x' (Real.sqrt t) - KI (psi2 v) U0 x (Real.sqrt t)|)
        ≤ 1 * (1 * |KI (psi2 v) U0 x' (Real.sqrt t) - KI (psi2 v) U0 x (Real.sqrt t)|) := by
          gcongr
      _ < ε / 2 := by rw [one_mul, one_mul]; exact hk2
  -- term 2
  set f : Sp d → ℝ → ℝ := fun z s => Real.exp (-(t - s)) * ((Real.sqrt (t - s))⁻¹ *
      KI (psi1 v) (fun y => dgR (S.U y s) * Vf U0 S.U v y s) z (Real.sqrt (t - s))) with hf
  have hfi : ∀ z, IntervalIntegrable (f z) volume 0 t := fun z =>
    hessIntegrand_intervalIntegrable hU0c hU0 S v z ht0
  set g : ℝ → ℝ := fun s => ε1 * (2 * C * Maj t s) +
    2 * C * Fb v (1 / 2) * (η ^ (1 / 4 : ℝ) *
      (Real.exp (-(t - s)) * (t - s) ^ ((1 / 4 : ℝ) - 1))) with hg
  have hgi : IntervalIntegrable g volume 0 t :=
    ((Maj_intervalIntegrable ht0.le).const_mul (2 * C) |>.const_mul ε1).add
      (((gamma_intervalIntegrable (p := 1 / 4) (by norm_num) ht0.le).const_mul _).const_mul _)
  have hpt : ∀ s ∈ Ioc (0:ℝ) t, |f x' s - f x s| ≤ g s := by
    intro s hs
    rcases hs.2.lt_or_eq with hst | rfl
    swap
    · simp only [hf, hg, sub_self, Real.sqrt_zero, inv_zero, zero_mul, mul_zero, abs_zero]
      have := Maj_nonneg s s; have := Fb_nonneg v (1 / 2)
      have h0 : (0:ℝ) ^ ((1 / 4 : ℝ) - 1) = 0 := Real.zero_rpow (by norm_num)
      rw [h0, mul_zero, mul_zero, mul_zero, add_zero]; positivity
    have hs0 : 0 < s := hs.1
    have hts : 0 < t - s := by linarith
    have ha : 0 < Real.sqrt (t - s) := Real.sqrt_pos.2 hts
    have hdGc : Continuous fun y => dgR (S.U y s) * Vf U0 S.U v y s :=
      continuous_slice (F := fun y s => dgR (S.U y s) * Vf U0 S.U v y s)
        (contOn_dG hU0c hU0 S v) (show s ∈ Ioi 0 from hs0)
    have hk := abs_KI_sub_le (integrable_psi1 v) hdGc (fun y => abs_dG_le' hU0c hU0 S v y hs0)
      ha x x'
    set Ω := ∫ u, |psi1 v (u + (Real.sqrt (t - s))⁻¹ • (x' - x)) - psi1 v u| with hΩ
    have hΩ0 : 0 ≤ Ω := integral_nonneg fun _ => abs_nonneg _
    have hdiff : |f x' s - f x s| =
        Real.exp (-(t - s)) * (Real.sqrt (t - s))⁻¹ *
          |KI (psi1 v) (fun y => dgR (S.U y s) * Vf U0 S.U v y s) x' (Real.sqrt (t - s)) -
            KI (psi1 v) (fun y => dgR (S.U y s) * Vf U0 S.U v y s) x (Real.sqrt (t - s))| := by
      simp only [hf]
      rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (inv_pos.2 ha)]; ring
    rw [hdiff]
    have hEI : 0 ≤ Real.exp (-(t - s)) * (Real.sqrt (t - s))⁻¹ := by positivity
    have hstep : |f x' s - f x s| ≤ Real.exp (-(t - s)) * (Real.sqrt (t - s))⁻¹ * (Fb v s * Ω) :=
      hdiff ▸ mul_le_mul_of_nonneg_left hk hEI
    rw [← hdiff]
    have hFb := Fb_nonneg v s
    have hgnn1 : 0 ≤ ε1 * (2 * C * Maj t s) := by have := Maj_nonneg t s; positivity
    have hgnn2 : 0 ≤ 2 * C * Fb v (1 / 2) * (η ^ (1 / 4 : ℝ) *
        (Real.exp (-(t - s)) * (t - s) ^ ((1 / 4 : ℝ) - 1))) := by
      have := Fb_nonneg v (1 / 2)
      have : 0 ≤ (t - s) ^ ((1 / 4 : ℝ) - 1) := Real.rpow_nonneg hts.le _
      have : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hηp.le _
      positivity
    rcases le_or_gt η (t - s) with hfar | hnear
    · -- far part: the translation is small
      have hb : ‖(Real.sqrt (t - s))⁻¹ • (x' - x)‖ < δ1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha), inv_mul_lt_iff₀ ha]
        calc ‖x' - x‖ < δ1 * Real.sqrt η := hxx1
          _ ≤ δ1 * Real.sqrt (t - s) := by gcongr
          _ = Real.sqrt (t - s) * δ1 := mul_comm _ _
      have hΩs : Ω < ε1 := hδ1m _ hb
      have hM := le_Maj hs0 hst
      refine hstep.trans (le_trans ?_ (le_add_of_nonneg_right hgnn2))
      calc Real.exp (-(t - s)) * (Real.sqrt (t - s))⁻¹ * (Fb v s * Ω)
          ≤ Real.exp (-(t - s)) * (Real.sqrt (t - s))⁻¹ * (Fb v s * ε1) := by gcongr
        _ = ε1 * (2 * C * (Real.exp (-(t - s)) * (Real.sqrt (t - s))⁻¹ *
              ((Real.sqrt s)⁻¹ + Gh))) := by simp only [Fb, hCdef]; ring
        _ ≤ ε1 * (2 * C * Maj t s) := by gcongr
    · -- near part: s ≥ 1/2, and (t-s)^{-1/2} ≤ η^{1/4} (t-s)^{-3/4}
      have hs12 : 1 / 2 ≤ s := by linarith
      have hΩ2 : Ω ≤ 2 * C := integral_abs_sub_le_two (integrable_psi1 v) _
      have hq := rpow_quarter_le hts hnear
      refine hstep.trans (le_trans ?_ (le_add_of_nonneg_left hgnn1))
      have hFb12 := Fb_le v hs12
      have hFb0' := Fb_nonneg v (1 / 2)
      calc Real.exp (-(t - s)) * (Real.sqrt (t - s))⁻¹ * (Fb v s * Ω)
          ≤ Real.exp (-(t - s)) * (Real.sqrt (t - s))⁻¹ * (Fb v (1 / 2) * (2 * C)) := by
            gcongr
        _ = 2 * C * Fb v (1 / 2) * (Real.exp (-(t - s)) * (Real.sqrt (t - s))⁻¹) := by ring
        _ ≤ 2 * C * Fb v (1 / 2) * (Real.exp (-(t - s)) *
              (η ^ (1 / 4 : ℝ) * (t - s) ^ ((1 / 4 : ℝ) - 1))) := by
            have := Fb_nonneg v (1 / 2); gcongr
        _ = _ := by ring
  have hT2 : |(∫ s in (0:ℝ)..t, f x' s) - ∫ s in (0:ℝ)..t, f x s| ≤ ε / 4 := by
    rw [← intervalIntegral.integral_sub (hfi x') (hfi x), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le ht0.le
      (Eventually.of_forall fun s hs => ?_) hgi).trans ?_
    · rw [Real.norm_eq_abs]; exact hpt s hs
    · simp only [hg]
      rw [intervalIntegral.integral_add (((Maj_intervalIntegrable ht0.le).const_mul (2 * C)).const_mul
        ε1) (((gamma_intervalIntegrable (p := 1 / 4) (by norm_num) ht0.le).const_mul _).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hI1 := Maj_integral_le ht0
      have hI2 := gamma_bound (p := 1 / 4) (by norm_num) ht0.le
      have hη0 : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hηp.le _
      have hFb0 := Fb_nonneg v (1 / 2)
      have hJ0 : 0 ≤ ∫ s in (0:ℝ)..t, Real.exp (-(t - s)) * (t - s) ^ ((1 / 4 : ℝ) - 1) :=
        intervalIntegral.integral_nonneg ht0.le fun s hs =>
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith [hs.2]) _)
      have hA : ε1 * (2 * C * ∫ s in (0:ℝ)..t, Maj t s) ≤ ε / 8 := by
        calc ε1 * (2 * C * ∫ s in (0:ℝ)..t, Maj t s) ≤ ε1 * K1 := by
              rw [hK1]; gcongr
          _ ≤ ε / 8 := by
              rw [hε1, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
      have hB : 2 * C * Fb v (1 / 2) * (η ^ (1 / 4 : ℝ) * ∫ s in (0:ℝ)..t,
          Real.exp (-(t - s)) * (t - s) ^ ((1 / 4 : ℝ) - 1)) ≤ ε / 8 := by
        calc _ ≤ 2 * C * Fb v (1 / 2) * (c * Real.Gamma (1 / 4)) := by gcongr
          _ = K2 * c := by rw [hK2]; ring
          _ ≤ ε / 8 := by
              rw [hc, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
      linarith
  have e : Real.exp (-t) * ((Real.sqrt t)⁻¹ * ((Real.sqrt t)⁻¹ * KI (psi2 v) U0 x' (Real.sqrt t)))
      + (∫ s in (0:ℝ)..t, f x' s) - (Real.exp (-t) * ((Real.sqrt t)⁻¹ * ((Real.sqrt t)⁻¹ *
        KI (psi2 v) U0 x (Real.sqrt t))) + ∫ s in (0:ℝ)..t, f x s) =
      (Real.exp (-t) * ((Real.sqrt t)⁻¹ * ((Real.sqrt t)⁻¹ * KI (psi2 v) U0 x' (Real.sqrt t)))
      - Real.exp (-t) * ((Real.sqrt t)⁻¹ * ((Real.sqrt t)⁻¹ * KI (psi2 v) U0 x (Real.sqrt t)))) +
      ((∫ s in (0:ℝ)..t, f x' s) - ∫ s in (0:ℝ)..t, f x s) := by ring
  simp only [hf] at e hT2
  rw [e]
  calc _ ≤ _ := abs_add_le _ _
    _ < ε / 2 + ε / 4 := add_lt_add_of_lt_of_le hT1 hT2
    _ < ε := by linarith

end Bounds

end GrowingHost.SatEst
