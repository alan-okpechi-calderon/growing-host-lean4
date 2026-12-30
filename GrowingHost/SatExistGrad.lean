/-
  GrowingHost/SatExistGrad.lean

  First spatial derivatives of the mild solution for t > 0:
      ∂_v U(x, t) = e^{-t} t^{-1/2} KI ψ₁ U₀ x √t
                    + ∫₀ᵗ e^{-(t-s)} (t-s)^{-1/2} KI ψ₁ g(U(s)) x √(t-s) ds,
  obtained by differentiating under the s-integral (the derivative of the integrand is bounded by
  C (t-s)^{-1/2}, which is integrable), and joint continuity of ∂_v U on ℝ^d × (0, ∞)
  (substitution s = tθ, dominated convergence with the bound C a^{-1/2} (1-θ)^{-1/2}).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatExistPicard

open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatExist

variable {d : ℕ}

/-! ### Singular integrals -/

lemma isq_eq_rpow {s : ℝ} (hs : 0 ≤ s) : (Real.sqrt s)⁻¹ = s ^ (-(1 / 2 : ℝ)) := by
  rcases hs.lt_or_eq with hs | rfl
  · rw [Real.sqrt_eq_rpow, Real.rpow_neg hs.le]
  · simp

lemma intervalIntegrable_isq (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => (Real.sqrt s)⁻¹) volume 0 t := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (r := -(1 / 2 : ℝ)) (by norm_num)
  refine h.congr fun s hs => ?_
  rw [uIoc_of_le ht] at hs
  exact (isq_eq_rpow hs.1.le).symm

lemma intervalIntegrable_isq_sub (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => (Real.sqrt (t - s))⁻¹) volume 0 t := by
  have h := (intervalIntegrable_isq t ht).comp_sub_left t
  simpa using h.symm

lemma integral_isq {t : ℝ} (ht : 0 ≤ t) : ∫ s in (0:ℝ)..t, (Real.sqrt s)⁻¹ = 2 * Real.sqrt t := by
  rw [intervalIntegral.integral_congr (g := fun s => s ^ (-(1 / 2 : ℝ))) (fun s hs => ?_)]
  · rw [integral_rpow (Or.inl (by norm_num))]
    norm_num
    rw [Real.sqrt_eq_rpow]; ring
  · rw [uIcc_of_le ht] at hs; exact isq_eq_rpow hs.1

lemma integral_isq_sub {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0:ℝ)..t, (Real.sqrt (t - s))⁻¹ = 2 * Real.sqrt t := by
  rw [intervalIntegral.integral_comp_sub_left (fun s => (Real.sqrt s)⁻¹) t]
  simpa using integral_isq ht

/-- The product singularity (t-s)^{-1/2} s^{-1/2}. -/
lemma isq_prod_le {t s : ℝ} (hs : 0 < s) (hst : s < t) :
    (Real.sqrt (t - s))⁻¹ * (Real.sqrt s)⁻¹ ≤
      (Real.sqrt (t / 2))⁻¹ * ((Real.sqrt s)⁻¹ + (Real.sqrt (t - s))⁻¹) := by
  have h1 : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have h2 : 0 < Real.sqrt (t - s) := Real.sqrt_pos.2 (by linarith)
  rcases le_total s (t / 2) with h | h
  · have : (Real.sqrt (t - s))⁻¹ ≤ (Real.sqrt (t / 2))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_le_sqrt (by linarith))
    calc (Real.sqrt (t - s))⁻¹ * (Real.sqrt s)⁻¹ ≤ (Real.sqrt (t / 2))⁻¹ * (Real.sqrt s)⁻¹ := by
          gcongr
      _ ≤ _ := by gcongr; linarith [inv_pos.2 h2]
  · have : (Real.sqrt s)⁻¹ ≤ (Real.sqrt (t / 2))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_le_sqrt h)
    calc (Real.sqrt (t - s))⁻¹ * (Real.sqrt s)⁻¹ ≤ (Real.sqrt (t - s))⁻¹ * (Real.sqrt (t / 2))⁻¹ := by
          gcongr
      _ = (Real.sqrt (t / 2))⁻¹ * (Real.sqrt (t - s))⁻¹ := mul_comm _ _
      _ ≤ _ := by gcongr; linarith [inv_pos.2 h1]

/-- Continuity on ℝ^d × (0, ∞) from continuity on every ℝ^d × (a, ∞), a > 0. -/
lemma contOn_Ioi_of_forall {f : Sp d × ℝ → ℝ}
    (h : ∀ a > 0, ContinuousOn f (univ ×ˢ Ioi a)) : ContinuousOn f (univ ×ˢ Ioi 0) := by
  intro p hp
  have hp2 : (0:ℝ) < p.2 := hp.2
  have ho : IsOpen (univ ×ˢ Ioi (p.2 / 2) : Set (Sp d × ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hmem : p ∈ (univ ×ˢ Ioi (p.2 / 2) : Set (Sp d × ℝ)) := ⟨mem_univ _, by
    simp only [mem_Ioi]; linarith⟩
  exact ((h _ (by linarith)).continuousAt (ho.mem_nhds hmem)).continuousWithinAt

lemma integrableOn_isq_prod :
    IntegrableOn (fun θ : ℝ => (Real.sqrt (1 - θ))⁻¹ * (Real.sqrt θ)⁻¹) (Ioo 0 1) := by
  have hb : IntegrableOn (fun θ : ℝ => (Real.sqrt (1 / 2))⁻¹ * ((Real.sqrt θ)⁻¹ +
      (Real.sqrt (1 - θ))⁻¹)) (Ioo 0 1) := by
    have := ((intervalIntegrable_isq 1 zero_le_one).add
      (intervalIntegrable_isq_sub 1 zero_le_one)).const_mul (Real.sqrt (1 / 2))⁻¹
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 this
  refine hb.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) fun θ hθ => ?_)
      (ContinuousOn.inv₀ (by fun_prop) fun θ hθ => ?_)
    · exact (Real.sqrt_pos.2 (by linarith [hθ.2])).ne'
    · exact (Real.sqrt_pos.2 hθ.1).ne'
  · rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun θ hθ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact isq_prod_le hθ.1 hθ.2

lemma sqrt_mul_inv {t θ : ℝ} (ht : 0 < t) (hθ : 0 ≤ θ) :
    (Real.sqrt (t * θ))⁻¹ = (Real.sqrt t)⁻¹ * (Real.sqrt θ)⁻¹ := by
  rw [Real.sqrt_mul ht.le, mul_inv]

/-- Continuity of a singular Duhamel term on ℝ^d × (a, b), a > 0: the datum F may blow up like
s^{-1/2} at s = 0. -/
theorem contOn_duhamel_sing {k : Sp d → ℝ} (hk : Integrable k) {F : Sp d → ℝ → ℝ}
    (hF : ContinuousOn (fun q : Sp d × ℝ => F q.1 q.2) (univ ×ˢ Ioi 0)) {Cb a b : ℝ}
    (hCb : 0 ≤ Cb) (ha : 0 < a) (hFb : ∀ y, ∀ s ∈ Ioo 0 b, |F y s| ≤ Cb * (Real.sqrt s)⁻¹) :
    ContinuousOn (fun p : Sp d × ℝ => ∫ s in (0:ℝ)..p.2, Real.exp (-(p.2 - s)) *
      ((Real.sqrt (p.2 - s))⁻¹ * KI k (fun y => F y s) p.1 (Real.sqrt (p.2 - s))))
      (univ ×ˢ Ioo a b) := by
  simp_rw [integral_scale _ (Prod.snd _)]
  refine continuousOn_snd.mul ?_
  set A : Set (Sp d × ℝ) := univ ×ˢ Ioo a b with hAdef
  set j : (Sp d × ℝ) × ℝ → ℝ := fun q => Real.exp (-(q.1.2 - q.1.2 * q.2)) *
    ((Real.sqrt (q.1.2 - q.1.2 * q.2))⁻¹ *
      KI k (fun y => F y (q.1.2 * q.2)) q.1.1 (Real.sqrt (q.1.2 - q.1.2 * q.2))) with hj
  -- joint continuity
  have hjc : ContinuousOn j (A ×ˢ Ioo 0 1) := by
    intro q hq
    obtain ⟨⟨-, ht1, ht2⟩, hθ1, hθ2⟩ := hq
    set c := q.2 / 2 with hc
    have hc0 : 0 < c := by simp only [hc]; linarith
    have hcont : ContinuousOn j (A ×ˢ Ioo c 1) := by
      refine ContinuousOn.mul (by fun_prop) (ContinuousOn.mul ?_ ?_)
      · refine ContinuousOn.inv₀ (by fun_prop) fun r hr => ?_
        obtain ⟨⟨-, hr1, hr2⟩, hr3, hr4⟩ := hr
        refine (Real.sqrt_pos.2 ?_).ne'
        nlinarith
      · refine contOn_KI_comp (X := (Sp d × ℝ) × ℝ) hk (T := Ioo (a * c) b)
          (hF.mono (prod_mono subset_rfl fun s hs => lt_trans (mul_pos ha hc0) hs.1))
          (M := Cb * (Real.sqrt (a * c))⁻¹) (fun y s hs => ?_) (by fun_prop) (by fun_prop)
          (by fun_prop) (fun r hr => ?_)
        · refine (hFb y s ⟨lt_trans (mul_pos ha hc0) hs.1, hs.2⟩).trans ?_
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.sqrt_pos.2 (mul_pos ha hc0))
            (Real.sqrt_le_sqrt hs.1.le)) hCb
        · obtain ⟨⟨-, hr1, hr2⟩, hr3, hr4⟩ := hr
          refine ⟨?_, ?_⟩
          · exact mul_lt_mul'' hr1 hr3 ha.le hc0.le
          · nlinarith
    refine (hcont q ⟨⟨mem_univ _, ht1, ht2⟩, by simp only [hc]; linarith,
      hθ2⟩).mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    refine ⟨univ ×ˢ Ioi c, isOpen_univ.prod isOpen_Ioi, ⟨mem_univ _, by
      simp only [hc, mem_Ioi]; linarith⟩, ?_⟩
    rintro r ⟨⟨-, hr1⟩, hr2, hr3⟩
    exact ⟨hr2, hr1, hr3.2⟩
  simp_rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  set Ck := ∫ w, |k w| with hCk
  have hCk0 : 0 ≤ Ck := integral_nonneg fun _ => abs_nonneg _
  refine continuousOn_of_dominated (F := fun p θ => j (p, θ))
    (bound := fun θ => Ck * Cb * a⁻¹ * ((Real.sqrt (1 - θ))⁻¹ * (Real.sqrt θ)⁻¹))
    (fun p hp => ?_) (fun p hp => ?_) (integrableOn_isq_prod.const_mul _) ?_
  · exact (hjc.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ => ⟨hp, hθ⟩)
      |>.aestronglyMeasurable measurableSet_Ioo
  · rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun θ hθ => ?_
    obtain ⟨-, ht1, ht2⟩ := hp
    have ht : 0 < p.2 := lt_trans ha ht1
    have hs : p.2 * θ ∈ Ioo 0 b := ⟨mul_pos ht hθ.1, by nlinarith [hθ.2]⟩
    have hk' := abs_KI_le hk (continuous_slice (F := F) hF (show p.2 * θ ∈ Ioi 0 from hs.1))
      (fun y => hFb y _ hs) p.1 (Real.sqrt (p.2 - p.2 * θ))
    have e1 : p.2 - p.2 * θ = p.2 * (1 - θ) := by ring
    simp only [hj]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    have he : Real.exp (-(p.2 - p.2 * θ)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hθ.2])
    rw [e1] at hk' he ⊢
    rw [sqrt_mul_inv ht (by linarith [hθ.2])] at ⊢
    rw [sqrt_mul_inv ht hθ.1.le] at hk'
    have hinv : (Real.sqrt p.2)⁻¹ * (Real.sqrt p.2)⁻¹ ≤ a⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt ht.le]
      exact inv_anti₀ ha ht1.le
    have hA0 : 0 ≤ (Real.sqrt (1 - θ))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    have hB0 : 0 ≤ (Real.sqrt θ)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    have hP0 : 0 ≤ (Real.sqrt p.2)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    calc Real.exp (-(p.2 * (1 - θ))) * ((Real.sqrt p.2)⁻¹ * (Real.sqrt (1 - θ))⁻¹ *
          |KI k (fun y => F y (p.2 * θ)) p.1 (Real.sqrt (p.2 * (1 - θ)))|)
        ≤ 1 * ((Real.sqrt p.2)⁻¹ * (Real.sqrt (1 - θ))⁻¹ *
          (Ck * (Cb * ((Real.sqrt p.2)⁻¹ * (Real.sqrt θ)⁻¹)))) :=
          mul_le_mul he (mul_le_mul_of_nonneg_left hk' (mul_nonneg hP0 hA0))
            (by positivity) zero_le_one
      _ = Ck * Cb * ((Real.sqrt p.2)⁻¹ * (Real.sqrt p.2)⁻¹) *
          ((Real.sqrt (1 - θ))⁻¹ * (Real.sqrt θ)⁻¹) := by ring
      _ ≤ Ck * Cb * a⁻¹ * ((Real.sqrt (1 - θ))⁻¹ * (Real.sqrt θ)⁻¹) := by gcongr
  · rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun θ hθ => ?_
    exact hjc.comp (continuousOn_id.prodMk continuousOn_const) fun p hp => ⟨hp, hθ⟩

lemma contOn_Ioi_of_Ioo {f : Sp d × ℝ → ℝ}
    (h : ∀ a b : ℝ, 0 < a → ContinuousOn f (univ ×ˢ Ioo a b)) : ContinuousOn f (univ ×ˢ Ioi 0) := by
  intro p hp
  have hp2 : (0:ℝ) < p.2 := hp.2
  have ho : IsOpen (univ ×ˢ Ioo (p.2 / 2) (p.2 + 1) : Set (Sp d × ℝ)) :=
    isOpen_univ.prod isOpen_Ioo
  have hmem : p ∈ (univ ×ˢ Ioo (p.2 / 2) (p.2 + 1) : Set (Sp d × ℝ)) :=
    ⟨mem_univ _, by simp only [mem_Ioo]; constructor <;> linarith⟩
  exact ((h _ _ (by linarith)).continuousAt (ho.mem_nhds hmem)).continuousWithinAt

lemma one_le_sqrt_mul_isq {b s : ℝ} (hs : 0 < s) (hsb : s < b) :
    1 ≤ Real.sqrt b * (Real.sqrt s)⁻¹ := by
  rw [← div_eq_mul_inv, one_le_div (Real.sqrt_pos.2 hs)]
  exact Real.sqrt_le_sqrt hsb.le

/-! ### The gradient formula -/

/-- Candidate for ∂_v U. -/
def Vf (U0 : Sp d → ℝ) (U : Sp d → ℝ → ℝ) (v x : Sp d) (t : ℝ) : ℝ :=
  Real.exp (-t) * ((Real.sqrt t)⁻¹ * KI (psi1 v) U0 x (Real.sqrt t)) +
    ∫ s in (0:ℝ)..t, Real.exp (-(t - s)) *
      ((Real.sqrt (t - s))⁻¹ * KI (psi1 v) (fun y => gR (U y s)) x (Real.sqrt (t - s)))

/-- L¹ norm of ψ₁. -/
def C1 (v : Sp d) : ℝ := ∫ w, |psi1 v w|

lemma C1_nonneg (v : Sp d) : 0 ≤ C1 v := integral_nonneg fun _ => abs_nonneg _

section Grad

variable {U0 : Sp d → ℝ} (hU0c : Continuous U0) (hU0 : ∀ y, 0 ≤ U0 y ∧ U0 y ≤ 1)
  (S : MildSol d U0)
include hU0c hU0

lemma MildSol.adm : Adm S.U := ⟨S.cont, fun x t ht => ⟨S.nonneg x t ht, S.le_one x t ht⟩⟩

/-- Integrand bound: |e^{-(t-s)} (t-s)^{-1/2} KI ψ₁ g(U(s)) x √(t-s)| ≤ C₁ (t-s)^{-1/2}. -/
lemma abs_gradIntegrand_le (v x : Sp d) {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |Real.exp (-(t - s)) * ((Real.sqrt (t - s))⁻¹ *
      KI (psi1 v) (fun y => gR (S.U y s)) x (Real.sqrt (t - s)))| ≤
      C1 v * (Real.sqrt (t - s))⁻¹ := by
  have hA := (S.adm hU0c hU0)
  have hk := abs_KI_le (integrable_psi1 v) (continuous_slice (F := fun y s => gR (S.U y s))
    hA.contG (show s ∈ Ici 0 from hs)) (fun y => hA.boundG y s hs) x (Real.sqrt (t - s))
  rw [mul_one] at hk
  have hk' : |KI (psi1 v) (fun y => gR (S.U y s)) x (Real.sqrt (t - s))| ≤ C1 v := hk
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  have he : Real.exp (-(t - s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  calc Real.exp (-(t - s)) * ((Real.sqrt (t - s))⁻¹ * |KI (psi1 v) (fun y => gR (S.U y s)) x
        (Real.sqrt (t - s))|) ≤ 1 * ((Real.sqrt (t - s))⁻¹ * C1 v) := by
        gcongr
    _ = C1 v * (Real.sqrt (t - s))⁻¹ := by ring

theorem hasDerivAt_U (v x : Sp d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun η : ℝ => S.U (x + η • v) t) (Vf U0 S.U v x t) 0 := by
  have hA := S.adm hU0c hU0
  have hmild : (fun η : ℝ => S.U (x + η • v) t) = fun η => Phi U0 S.U (x + η • v) t :=
    funext fun η => S.mild _ t ht.le
  rw [hmild]
  unfold GrowingHost.SatExist.Phi Vf
  -- term 1
  have h1 := (hasDerivAt_KI_shift' v continuous_phi (continuous_psi1 v) (hasDerivAt_phi_line v)
    GDom_phi (GDom_psi1 v) hU0c (abs_U0 hU0c hU0) (Real.sqrt_pos.2 ht) x 0).const_mul
    (Real.exp (-t))
  simp only [zero_smul, add_zero] at h1
  -- term 2
  set G : Sp d → ℝ → ℝ := fun y s => gR (S.U y s) with hG
  have hGc : ∀ s ∈ Ici (0:ℝ), Continuous fun y => G y s := fun s hs =>
    continuous_slice (F := G) hA.contG hs
  have hrep : ∀ η : ℝ, (∫ s in (0:ℝ)..t, Real.exp (-(t - s)) *
      KI (phi d) (fun y => G y s) (x + η • v) (Real.sqrt (t - s))) =
      ∫ s in Ioo 0 t, Real.exp (-(t - s)) *
        KI (phi d) (fun y => G y s) (x + η • v) (Real.sqrt (t - s)) := fun η => by
    rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
  have hrep' : (∫ s in (0:ℝ)..t, Real.exp (-(t - s)) *
      ((Real.sqrt (t - s))⁻¹ * KI (psi1 v) (fun y => G y s) x (Real.sqrt (t - s)))) =
      ∫ s in Ioo 0 t, Real.exp (-(t - s)) *
        ((Real.sqrt (t - s))⁻¹ * KI (psi1 v) (fun y => G y s) (x + (0:ℝ) • v)
          (Real.sqrt (t - s))) := by
    rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]; simp
  have hbint : Integrable (fun s => C1 v * (Real.sqrt (t - s))⁻¹) (volume.restrict (Ioo 0 t)) := by
    have := ((intervalIntegrable_isq_sub t ht.le).const_mul (C1 v))
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).1 this
  have hcontF : ∀ η : ℝ, ContinuousOn (fun s => Real.exp (-(t - s)) *
      KI (phi d) (fun y => G y s) (x + η • v) (Real.sqrt (t - s))) (Icc 0 t) := fun η =>
    contOn_integrand hU0c hU0 hA (x + η • v) t
  have hcontF' : ContinuousOn (fun s => Real.exp (-(t - s)) *
      ((Real.sqrt (t - s))⁻¹ * KI (psi1 v) (fun y => G y s) (x + (0:ℝ) • v)
        (Real.sqrt (t - s)))) (Ioo 0 t) := by
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.mul ?_ ?_)
    · refine ContinuousOn.inv₀ (by fun_prop) fun s hs => ?_
      exact (Real.sqrt_pos.2 (by linarith [hs.2])).ne'
    · exact contOn_KI_comp (X := ℝ) (integrable_psi1 v) hA.contG hA.boundG
        (xf := fun _ => x + (0:ℝ) • v) (sf := id) (af := fun s => Real.sqrt (t - s))
        (S := Ioo 0 t) continuousOn_const (by fun_prop) continuousOn_id fun s hs => hs.1.le
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioo 0 t))
    (F := fun η s => Real.exp (-(t - s)) * KI (phi d) (fun y => G y s) (x + η • v) (Real.sqrt (t - s)))
    (F' := fun η s => Real.exp (-(t - s)) *
      ((Real.sqrt (t - s))⁻¹ * KI (psi1 v) (fun y => G y s) (x + η • v) (Real.sqrt (t - s))))
    (x₀ := (0:ℝ)) (s := Set.univ) (bound := fun s => C1 v * (Real.sqrt (t - s))⁻¹)
    Filter.univ_mem
    (Eventually.of_forall fun η => ((hcontF η).mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo)
    (((hcontF 0).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
    (hcontF'.aestronglyMeasurable measurableSet_Ioo)
    (by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun s hs η _ => ?_
      rw [Real.norm_eq_abs]
      exact abs_gradIntegrand_le hU0c hU0 S v (x + η • v) hs.1.le hs.2.le)
    hbint
    (by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun s hs η _ => ?_
      have hs0 : s ∈ Ici (0:ℝ) := hs.1.le
      have := hasDerivAt_KI_shift' v continuous_phi (continuous_psi1 v) (hasDerivAt_phi_line v)
        GDom_phi (GDom_psi1 v) (hGc s hs0) (fun y => hA.boundG y s hs0)
        (Real.sqrt_pos.2 (show (0:ℝ) < t - s by linarith [hs.2])) x η
      exact this.const_mul _)
  have h2 := key.2
  rw [← funext hrep, ← hrep'] at h2
  exact h1.add h2

theorem contOn_Vf (v : Sp d) :
    ContinuousOn (fun p : Sp d × ℝ => Vf U0 S.U v p.1 p.2) (univ ×ˢ Ioi 0) := by
  have hA := S.adm hU0c hU0
  unfold Vf
  refine ContinuousOn.add ?_ ?_
  · refine ContinuousOn.mul (by fun_prop) (ContinuousOn.mul ?_ ?_)
    · exact ContinuousOn.inv₀ (by fun_prop) fun p hp => (Real.sqrt_pos.2 hp.2).ne'
    · have hF : ContinuousOn (fun q : Sp d × ℝ => (fun y (_ : ℝ) => U0 y) q.1 q.2)
          (univ ×ˢ Ici 0) := (hU0c.comp continuous_fst).continuousOn
      exact contOn_KI_comp (X := Sp d × ℝ) (integrable_psi1 v) hF (M := 1)
        (fun y s _ => abs_U0 hU0c hU0 y) (xf := Prod.fst) (sf := Prod.snd)
        (af := (fun p => Real.sqrt p.2)) (S := univ ×ˢ Ioi 0) continuousOn_fst
        (by fun_prop) continuousOn_snd (fun p hp => (show (0:ℝ) < p.2 from hp.2).le)
  · refine contOn_Ioi_of_Ioo fun a b ha => ?_
    refine contOn_duhamel_sing (integrable_psi1 v) (F := fun y s => gR (S.U y s))
      (hA.contG.mono (prod_mono subset_rfl fun s hs => (show (0:ℝ) < s from hs).le)) (Real.sqrt_nonneg b) ha
      (fun y s hs => ?_)
    exact (hA.boundG y s hs.1.le).trans (one_le_sqrt_mul_isq hs.1 hs.2)

theorem abs_Vf_le (v x : Sp d) {t T : ℝ} (ht : 0 < t) (htT : t ≤ T) :
    |Vf U0 S.U v x t| ≤ C1 v * (1 + 2 * T) * (Real.sqrt t)⁻¹ := by
  unfold Vf
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have h1 : |Real.exp (-t) * ((Real.sqrt t)⁻¹ * KI (psi1 v) U0 x (Real.sqrt t))| ≤
      C1 v * (Real.sqrt t)⁻¹ := by
    have hk := abs_KI_le (integrable_psi1 v) hU0c (abs_U0 hU0c hU0) x (Real.sqrt t)
    rw [mul_one] at hk
    have hk' : |KI (psi1 v) U0 x (Real.sqrt t)| ≤ C1 v := hk
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (inv_pos.2 hst)]
    have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc Real.exp (-t) * ((Real.sqrt t)⁻¹ * |KI (psi1 v) U0 x (Real.sqrt t)|)
        ≤ 1 * ((Real.sqrt t)⁻¹ * C1 v) :=
          mul_le_mul he (mul_le_mul_of_nonneg_left hk' (inv_pos.2 hst).le)
            (by positivity) zero_le_one
      _ = _ := by ring
  have h2 : |∫ s in (0:ℝ)..t, Real.exp (-(t - s)) *
      ((Real.sqrt (t - s))⁻¹ * KI (psi1 v) (fun y => gR (S.U y s)) x (Real.sqrt (t - s)))| ≤
      C1 v * (2 * Real.sqrt t) := by
    rw [← Real.norm_eq_abs, ← integral_isq_sub ht.le, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.le
      (Eventually.of_forall fun s hs => ?_)
      ((intervalIntegrable_isq_sub t ht.le).const_mul _)
    rw [Real.norm_eq_abs]
    exact abs_gradIntegrand_le hU0c hU0 S v x hs.1.le hs.2
  have h3 : Real.sqrt t ≤ T * (Real.sqrt t)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hst, Real.mul_self_sqrt ht.le]; exact htT
  have hC := C1_nonneg v
  calc _ ≤ C1 v * (Real.sqrt t)⁻¹ + C1 v * (2 * Real.sqrt t) := (abs_add_le _ _).trans
        (add_le_add h1 h2)
    _ ≤ C1 v * (Real.sqrt t)⁻¹ + C1 v * (2 * (T * (Real.sqrt t)⁻¹)) := by gcongr
    _ = _ := by ring

end Grad

end GrowingHost.SatExist
