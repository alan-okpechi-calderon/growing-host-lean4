/-
  GrowingHost/SatExistHess.lean

  Second spatial derivatives of the mild solution for t > 0, one derivative on the kernel and
  one on the datum:
      ∂_v ∂_v U(x, t) = e^{-t} t^{-1} KI ψ₂ U₀ x √t
          + ∫₀ᵗ e^{-(t-s)} (t-s)^{-1/2} KI ψ₁ [(2 - 2U(s)) ∂_v U(s)] x √(t-s) ds,
  the integrand being bounded by C (t-s)^{-1/2} s^{-1/2}; and joint continuity on ℝ^d × (0, ∞).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatExistGrad

open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatExist

variable {d : ℕ}

/-- From a derivative at 0 along every line to the derivative at every point of the line. -/
lemma hasDerivAt_line_of_zero {f : Sp d → ℝ} {f' : Sp d → ℝ} (v : Sp d)
    (h : ∀ y, HasDerivAt (fun ε : ℝ => f (y + ε • v)) (f' y) 0) (x : Sp d) (η : ℝ) :
    HasDerivAt (fun η : ℝ => f (x + η • v)) (f' (x + η • v)) η := by
  have h0 : HasDerivAt (fun ε : ℝ => f (x + η • v + ε • v)) (f' (x + η • v)) (η - η) := by
    rw [sub_self]; exact h (x + η • v)
  have h2 := h0.comp_sub_const η η
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun ε => ?_)
  simp only
  rw [add_assoc, ← add_smul]; congr 2; ring

lemma contOn_Ioo_of_forall {f : ℝ → ℝ} {t : ℝ} (h : ∀ c > 0, ContinuousOn f (Ioo c t)) :
    ContinuousOn f (Ioo 0 t) := by
  intro s hs
  have ho : IsOpen (Ioo (s / 2) t) := isOpen_Ioo
  exact ((h _ (by linarith [hs.1])).continuousAt (ho.mem_nhds ⟨by linarith [hs.1], hs.2⟩))
    |>.continuousWithinAt

/-- Derivative of the reaction. -/
def dgR (u : ℝ) : ℝ := 2 - 2 * u

lemma hasDerivAt_gR (u : ℝ) : HasDerivAt gR (dgR u) u := by
  unfold gR dgR
  have := ((hasDerivAt_id' u).const_mul 2).sub (hasDerivAt_pow 2 u)
  refine this.congr_deriv ?_
  push_cast; ring

/-- Candidate for ∂_v ∂_v U. -/
def Hf (U0 : Sp d → ℝ) (U : Sp d → ℝ → ℝ) (v x : Sp d) (t : ℝ) : ℝ :=
  Real.exp (-t) * ((Real.sqrt t)⁻¹ * ((Real.sqrt t)⁻¹ * KI (psi2 v) U0 x (Real.sqrt t))) +
    ∫ s in (0:ℝ)..t, Real.exp (-(t - s)) *
      ((Real.sqrt (t - s))⁻¹ * KI (psi1 v) (fun y => dgR (U y s) * Vf U0 U v y s) x
        (Real.sqrt (t - s)))

section Hess

variable {U0 : Sp d → ℝ} (hU0c : Continuous U0) (hU0 : ∀ y, 0 ≤ U0 y ∧ U0 y ≤ 1)
  (S : MildSol d U0)
include hU0c hU0

/-- The derivative of g(U(s)) along v. -/
lemma hasDerivAt_G (v y : Sp d) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun ε : ℝ => gR (S.U (y + ε • v) s)) (dgR (S.U y s) * Vf U0 S.U v y s) 0 := by
  have h := hasDerivAt_U hU0c hU0 S v y hs
  have hg : HasDerivAt gR (dgR (S.U y s)) (S.U (y + (0:ℝ) • v) s) := by
    simpa using hasDerivAt_gR (S.U y s)
  have h2 := hg.comp (0:ℝ) h
  refine h2.congr_deriv ?_
  rfl

lemma contOn_dG (v : Sp d) :
    ContinuousOn (fun q : Sp d × ℝ => dgR (S.U q.1 q.2) * Vf U0 S.U v q.1 q.2) (univ ×ˢ Ioi 0) := by
  refine ContinuousOn.mul ?_ (contOn_Vf hU0c hU0 S v)
  have := (S.cont.mono (prod_mono subset_rfl fun s hs => (show (0:ℝ) < s from hs).le))
  unfold dgR
  exact continuousOn_const.sub (continuousOn_const.mul this)

lemma abs_dG_le (v y : Sp d) {s T : ℝ} (hs : 0 < s) (hsT : s ≤ T) :
    |dgR (S.U y s) * Vf U0 S.U v y s| ≤ 2 * (C1 v * (1 + 2 * T)) * (Real.sqrt s)⁻¹ := by
  rw [abs_mul]
  have h1 : |dgR (S.U y s)| ≤ 2 := by
    unfold dgR; rw [abs_le]
    constructor <;> linarith [S.nonneg y s hs.le, S.le_one y s hs.le]
  have h2 := abs_Vf_le hU0c hU0 S v y hs hsT
  calc |dgR (S.U y s)| * |Vf U0 S.U v y s| ≤ 2 * (C1 v * (1 + 2 * T) * (Real.sqrt s)⁻¹) :=
        mul_le_mul h1 h2 (abs_nonneg _) zero_le_two
    _ = _ := by ring

/-- Continuity on (0, t) of s ↦ KI k (dG(s)) x √(t-s), for a fixed centre. -/
lemma contOn_KI_dG {k : Sp d → ℝ} (hk : Integrable k) (v x : Sp d) {t : ℝ} :
    ContinuousOn (fun s => KI k (fun y => dgR (S.U y s) * Vf U0 S.U v y s) x (Real.sqrt (t - s)))
      (Ioo 0 t) := by
  refine contOn_Ioo_of_forall fun c hc => ?_
  refine contOn_KI_comp (X := ℝ) hk (T := Ioo c t)
    (F := fun y s => dgR (S.U y s) * Vf U0 S.U v y s)
    ((contOn_dG hU0c hU0 S v).mono (prod_mono subset_rfl fun s (hs : s ∈ Ioo c t) =>
      (show (0:ℝ) < s from lt_trans hc hs.1)))
    (M := 2 * (C1 v * (1 + 2 * t)) * (Real.sqrt c)⁻¹) (fun y s hs => ?_)
    (xf := fun _ => x) (sf := id) (af := fun s => Real.sqrt (t - s)) continuousOn_const
    (by fun_prop) continuousOn_id fun s hs => hs
  refine (abs_dG_le hU0c hU0 S v y (lt_trans hc hs.1) hs.2.le).trans ?_
  have : 0 ≤ 2 * (C1 v * (1 + 2 * t)) := by
    have := C1_nonneg v
    have : 0 < t := lt_trans hc hs.1 |>.trans hs.2
    positivity
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.sqrt_pos.2 hc) (Real.sqrt_le_sqrt hs.1.le)) this

theorem hasDerivAt_V (v x : Sp d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun η : ℝ => Vf U0 S.U v (x + η • v) t) (Hf U0 S.U v x t) 0 := by
  have hA := S.adm hU0c hU0
  unfold Vf Hf
  -- term 1
  have h1 := ((hasDerivAt_KI_shift' v (continuous_psi1 v) (continuous_psi2 v)
    (hasDerivAt_psi1_line v) (GDom_psi1 v) (GDom_psi2 v) hU0c (abs_U0 hU0c hU0)
    (Real.sqrt_pos.2 ht) x 0).const_mul (Real.sqrt t)⁻¹).const_mul (Real.exp (-t))
  simp only [zero_smul, add_zero] at h1
  -- term 2
  set G : Sp d → ℝ → ℝ := fun y s => gR (S.U y s) with hG
  set dG : Sp d → ℝ → ℝ := fun y s => dgR (S.U y s) * Vf U0 S.U v y s with hdG
  set Bv := 2 * (C1 v * (1 + 2 * t)) with hBv
  have hBv0 : 0 ≤ Bv := by have := C1_nonneg v; positivity
  have hGc : ∀ s ∈ Ici (0:ℝ), Continuous fun y => G y s := fun s hs =>
    continuous_slice (F := G) hA.contG hs
  have hdGc : ∀ s ∈ Ioi (0:ℝ), Continuous fun y => dG y s := fun s hs =>
    continuous_slice (F := dG) (contOn_dG hU0c hU0 S v) hs
  have hrep : ∀ η : ℝ, (∫ s in (0:ℝ)..t, Real.exp (-(t - s)) *
      ((Real.sqrt (t - s))⁻¹ * KI (psi1 v) (fun y => G y s) (x + η • v) (Real.sqrt (t - s)))) =
      ∫ s in Ioo 0 t, Real.exp (-(t - s)) *
        ((Real.sqrt (t - s))⁻¹ * KI (psi1 v) (fun y => G y s) (x + η • v) (Real.sqrt (t - s))) :=
    fun η => by rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
  have hrep' : (∫ s in (0:ℝ)..t, Real.exp (-(t - s)) *
      ((Real.sqrt (t - s))⁻¹ * KI (psi1 v) (fun y => dG y s) x (Real.sqrt (t - s)))) =
      ∫ s in Ioo 0 t, Real.exp (-(t - s)) *
        ((Real.sqrt (t - s))⁻¹ * KI (psi1 v) (fun y => dG y s) (x + (0:ℝ) • v)
          (Real.sqrt (t - s))) := by
    rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]; simp
  -- integrable bound
  set bnd : ℝ → ℝ := fun s => C1 v * Bv * ((Real.sqrt (t / 2))⁻¹ *
    ((Real.sqrt s)⁻¹ + (Real.sqrt (t - s))⁻¹)) with hbnd
  have hbint : Integrable bnd (volume.restrict (Ioo 0 t)) := by
    have := ((intervalIntegrable_isq t ht.le).add (intervalIntegrable_isq_sub t ht.le)).const_mul
      (Real.sqrt (t / 2))⁻¹ |>.const_mul (C1 v * Bv)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).1 this
  have hFm : ∀ η : ℝ, ContinuousOn (fun s => Real.exp (-(t - s)) *
      ((Real.sqrt (t - s))⁻¹ * KI (psi1 v) (fun y => G y s) (x + η • v) (Real.sqrt (t - s))))
      (Ioo 0 t) := fun η => by
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.mul ?_ ?_)
    · exact ContinuousOn.inv₀ (by fun_prop) fun s hs =>
        (Real.sqrt_pos.2 (show (0:ℝ) < t - s by linarith [hs.2])).ne'
    · exact contOn_KI_comp (X := ℝ) (integrable_psi1 v) hA.contG hA.boundG
        (xf := fun _ => x + η • v) (sf := id) (af := fun s => Real.sqrt (t - s))
        (S := Ioo 0 t) continuousOn_const (by fun_prop) continuousOn_id fun s hs => hs.1.le
  have hF'm : ContinuousOn (fun s => Real.exp (-(t - s)) *
      ((Real.sqrt (t - s))⁻¹ * KI (psi1 v) (fun y => dG y s) (x + (0:ℝ) • v) (Real.sqrt (t - s))))
      (Ioo 0 t) := by
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.mul ?_ ?_)
    · exact ContinuousOn.inv₀ (by fun_prop) fun s hs =>
        (Real.sqrt_pos.2 (show (0:ℝ) < t - s by linarith [hs.2])).ne'
    · exact contOn_KI_dG hU0c hU0 S (integrable_psi1 v) v (x + (0:ℝ) • v)
  have hF0int : Integrable (fun s => Real.exp (-(t - s)) *
      ((Real.sqrt (t - s))⁻¹ * KI (psi1 v) (fun y => G y s) (x + (0:ℝ) • v) (Real.sqrt (t - s))))
      (volume.restrict (Ioo 0 t)) := by
    have hb := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).1
      ((intervalIntegrable_isq_sub t ht.le).const_mul (C1 v))
    refine hb.mono' ((hFm 0).aestronglyMeasurable measurableSet_Ioo) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs => ?_
    rw [Real.norm_eq_abs]
    exact abs_gradIntegrand_le hU0c hU0 S v _ hs.1.le hs.2.le
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioo 0 t))
    (F := fun η s => Real.exp (-(t - s)) *
      ((Real.sqrt (t - s))⁻¹ * KI (psi1 v) (fun y => G y s) (x + η • v) (Real.sqrt (t - s))))
    (F' := fun η s => Real.exp (-(t - s)) *
      ((Real.sqrt (t - s))⁻¹ * KI (psi1 v) (fun y => dG y s) (x + η • v) (Real.sqrt (t - s))))
    (x₀ := (0:ℝ)) (s := Set.univ) (bound := bnd)
    Filter.univ_mem
    (Eventually.of_forall fun η => (hFm η).aestronglyMeasurable measurableSet_Ioo)
    hF0int (hF'm.aestronglyMeasurable measurableSet_Ioo)
    (by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun s hs η _ => ?_
      have hs0 : 0 < s := hs.1
      have hts : 0 < t - s := by linarith [hs.2]
      have hk := abs_KI_le (integrable_psi1 v) (hdGc s hs0)
        (fun y => abs_dG_le hU0c hU0 S v y hs0 hs.2.le) (x + η • v) (Real.sqrt (t - s))
      have hk' : |KI (psi1 v) (fun y => dG y s) (x + η • v) (Real.sqrt (t - s))| ≤
          C1 v * (Bv * (Real.sqrt s)⁻¹) := by
        refine hk.trans (le_of_eq ?_); simp only [C1, hBv]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
      have he : Real.exp (-(t - s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have hprod := isq_prod_le hs0 hs.2
      have hC0 := C1_nonneg v
      calc Real.exp (-(t - s)) * ((Real.sqrt (t - s))⁻¹ *
            |KI (psi1 v) (fun y => dG y s) (x + η • v) (Real.sqrt (t - s))|)
          ≤ 1 * ((Real.sqrt (t - s))⁻¹ * (C1 v * (Bv * (Real.sqrt s)⁻¹))) :=
            mul_le_mul he (mul_le_mul_of_nonneg_left hk' (inv_nonneg.2 (Real.sqrt_nonneg _)))
              (by positivity) zero_le_one
        _ = C1 v * Bv * ((Real.sqrt (t - s))⁻¹ * (Real.sqrt s)⁻¹) := by ring
        _ ≤ bnd s := by
            simp only [hbnd]
            exact mul_le_mul_of_nonneg_left hprod (mul_nonneg hC0 hBv0))
    hbint
    (by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun s hs η _ => ?_
      have hs0 : 0 < s := hs.1
      have hd := hasDerivAt_line_of_zero v
        (f := fun z => KI (psi1 v) (fun y => G y s) z (Real.sqrt (t - s)))
        (f' := fun z => KI (psi1 v) (fun y => dG y s) z (Real.sqrt (t - s)))
        (fun z => hasDerivAt_KI_data v (continuous_psi1 v) (integrable_psi1 v)
          (hGc s hs0.le) (hdGc s hs0) (fun y => hA.boundG y s hs0.le)
          (fun y => abs_dG_le hU0c hU0 S v y hs0 hs.2.le)
          (fun y => hasDerivAt_G hU0c hU0 S v y hs0) _ z) x η
      exact (hd.const_mul _).const_mul _)
  have h2 := key.2
  rw [← funext hrep, ← hrep'] at h2
  exact h1.add h2

theorem contOn_Hf (v : Sp d) :
    ContinuousOn (fun p : Sp d × ℝ => Hf U0 S.U v p.1 p.2) (univ ×ˢ Ioi 0) := by
  unfold Hf
  refine ContinuousOn.add ?_ ?_
  · have hinv : ContinuousOn (fun p : Sp d × ℝ => (Real.sqrt p.2)⁻¹) (univ ×ˢ Ioi 0) :=
      ContinuousOn.inv₀ (by fun_prop) fun p hp => (Real.sqrt_pos.2 hp.2).ne'
    refine ContinuousOn.mul (by fun_prop) (hinv.mul (hinv.mul ?_))
    have hF : ContinuousOn (fun q : Sp d × ℝ => (fun y (_ : ℝ) => U0 y) q.1 q.2)
        (univ ×ˢ Ici 0) := (hU0c.comp continuous_fst).continuousOn
    exact contOn_KI_comp (X := Sp d × ℝ) (integrable_psi2 v) hF (M := 1)
      (fun y s _ => abs_U0 hU0c hU0 y) (xf := Prod.fst) (sf := Prod.snd)
      (af := (fun p => Real.sqrt p.2)) (S := univ ×ˢ Ioi 0) continuousOn_fst
      (by fun_prop) continuousOn_snd (fun p hp => (show (0:ℝ) < p.2 from hp.2).le)
  · refine contOn_Ioi_of_Ioo fun a b ha => ?_
    have hC := C1_nonneg v
    by_cases hb : 0 ≤ b
    · refine contOn_duhamel_sing (integrable_psi1 v)
        (F := fun y s => dgR (S.U y s) * Vf U0 S.U v y s) (contOn_dG hU0c hU0 S v)
        (Cb := 2 * (C1 v * (1 + 2 * b))) (by positivity) ha (fun y s hs => ?_)
      exact abs_dG_le hU0c hU0 S v y hs.1 hs.2.le
    · have : (univ ×ˢ Ioo a b : Set (Sp d × ℝ)) = ∅ := by
        ext p; simp only [mem_prod, mem_univ, mem_Ioo, true_and, mem_empty_iff_false, iff_false]
        intro h; linarith [h.1, h.2]
      rw [this]; exact continuousOn_empty _

end Hess

end GrowingHost.SatExist
