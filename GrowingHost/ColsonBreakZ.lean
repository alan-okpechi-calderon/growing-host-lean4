/-
  GrowingHost/ColsonBreakZ.lean

  The adapted spatial coordinate
      Z(y, t) = ∫₀^y (1 - M̂(r, t))⁻¹ dr
  for the Colson Case M1 system with M̂ ≤ m̄ < 1.  For ψ(y, t) = Ψ(Z(y, t), t) one has
  (1 - M̂) ψ_yy - M̂_y ψ_y = Ψ_zz / (1 - M̂): the uncontrolled coefficient M̂_y cancels.
  This file proves the calculus facts about Z:
  * `Z_hasDerivAt_y`: ∂_y Z = (1 - M̂)⁻¹; `Zy_hasDerivAt`: ∂_y (1 - M̂)⁻¹ = M̂_y (1 - M̂)⁻²;
  * `Z_hasDerivAt_t`: ∂_t Z = ∫₀^y M̂_t (1 - M̂)⁻² (differentiation under the integral sign);
  * bounds: y - y' ≤ Z(y) - Z(y') ≤ (y - y')/(1 - m̄), |∂_t Z| ≤ C_Z y;
  * `Z_contOn`: joint continuity on [0, ∞) × (0, ∞).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.ColsonBreakBasic

open Real Set Filter Topology MeasureTheory
open scoped Interval

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.ColsonBreak

open MaxPrinciple (slice)

variable {L : GrowthLaw} {d : ℕ} {κ : ℝ} (sol : ColsonSol L d κ .M1)

/-- Z(y, t) = ∫₀^y (1 - M̂(r, t))⁻¹ dr. -/
def Zf (y t : ℝ) : ℝ := ∫ r in (0:ℝ)..y, (1 - sol.MHat r t)⁻¹

/-- ∂_t Z(y, t) = ∫₀^y M̂_t (1 - M̂)⁻² dr. -/
def Ztf (y t : ℝ) : ℝ := ∫ r in (0:ℝ)..y, sol.MHat_t r t * ((1 - sol.MHat r t)⁻¹) ^ 2

variable {sol}

lemma one_sub_M_pos {mb : ℝ} (hmb1 : mb < 1) (hM : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb)
    {y t : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t) : 0 < 1 - sol.MHat y t := by
  linarith [hM y hy t ht]

lemma inv_one_sub_M_bounds {mb : ℝ} (hmb1 : mb < 1) (hM : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb)
    {y t : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t) :
    1 ≤ (1 - sol.MHat y t)⁻¹ ∧ (1 - sol.MHat y t)⁻¹ ≤ (1 - mb)⁻¹ := by
  have h1 := hM y hy t ht
  have h0 := sol.M_nonneg y hy t ht
  have hp : 0 < 1 - sol.MHat y t := by linarith
  constructor
  · rw [one_le_inv₀ hp]; linarith
  · exact inv_anti₀ (by linarith) (by linarith)

lemma contOn_inv {mb : ℝ} (hmb1 : mb < 1) (hM : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb)
    {t : ℝ} (ht : 0 < t) : ContinuousOn (fun r => (1 - sol.MHat r t)⁻¹) (Ici 0) :=
  (continuousOn_const.sub (slice sol.M_cont ht)).inv₀
    (fun _ hr => (one_sub_M_pos hmb1 hM hr ht.le).ne')

lemma uIcc_sub_Ici {y : ℝ} (hy : 0 ≤ y) : uIcc 0 y ⊆ Ici 0 := by
  rw [uIcc_of_le hy]; exact Icc_subset_Ici_self

lemma uIoc_sub_Ici {y : ℝ} (hy : 0 ≤ y) : Ι 0 y ⊆ Ici 0 := by
  rw [uIoc_of_le hy]; exact fun x hx => le_of_lt hx.1

lemma inv_intervalIntegrable {mb : ℝ} (hmb1 : mb < 1)
    (hM : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb) {y t : ℝ} (hy : 0 ≤ y) (ht : 0 < t) :
    IntervalIntegrable (fun r => (1 - sol.MHat r t)⁻¹) volume 0 y :=
  ((contOn_inv hmb1 hM ht).mono (uIcc_sub_Ici hy)).intervalIntegrable

lemma Z_hasDerivAt_y {mb : ℝ} (hmb1 : mb < 1) (hM : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb)
    {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    HasDerivAt (fun r => Zf sol r t) ((1 - sol.MHat y t)⁻¹) y := by
  have hc := contOn_inv hmb1 hM ht
  exact intervalIntegral.integral_hasDerivAt_right (inv_intervalIntegrable hmb1 hM hy.le ht)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hc.mono Ioi_subset_Ici_self) y hy)
    (hc.continuousAt (Ici_mem_nhds hy))

lemma Zy_hasDerivAt {mb : ℝ} (hmb1 : mb < 1) (hM : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb)
    {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    HasDerivAt (fun r => (1 - sol.MHat r t)⁻¹)
      (sol.MHat_y y t * ((1 - sol.MHat y t)⁻¹) ^ 2) y := by
  have hp := one_sub_M_pos hmb1 hM hy.le ht.le
  refine (((sol.hasDeriv_My y hy t ht).const_sub 1).inv hp.ne').congr_deriv ?_
  field_simp

lemma Mt_inv_hasDerivAt {mb : ℝ} (hmb1 : mb < 1) (hM : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb)
    {r τ : ℝ} (hr : 0 ≤ r) (hτ : 0 < τ) :
    HasDerivAt (fun τ => (1 - sol.MHat r τ)⁻¹)
      (sol.MHat_t r τ * ((1 - sol.MHat r τ)⁻¹) ^ 2) τ := by
  have hp := one_sub_M_pos hmb1 hM hr hτ.le
  refine (((sol.hasDeriv_Mt r hr τ hτ).const_sub 1).inv hp.ne').congr_deriv ?_
  field_simp

/-- The integrand of ∂_t Z is bounded by C_Z = κ B (1 - m̄)⁻². -/
lemma Zt_integrand_le {mb : ℝ} (hmb1 : mb < 1) (hM : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb)
    (hκ : 0 ≤ κ) {B : ℝ} (hB : ∀ y ≥ 0, ∀ t ≥ 0, sol.NHat y t ≤ B)
    {r τ : ℝ} (hr : 0 ≤ r) (hτ : 0 < τ) :
    |sol.MHat_t r τ * ((1 - sol.MHat r τ)⁻¹) ^ 2| ≤ κ * B * ((1 - mb)⁻¹) ^ 2 := by
  have hode : sol.MHat_t r τ = -κ * sol.MHat r τ * sol.NHat r τ := sol.matrix_ode r hr τ hτ
  rw [hode]
  obtain ⟨hi1, hi2⟩ := inv_one_sub_M_bounds hmb1 hM hr hτ.le
  have hM0 := sol.M_nonneg r hr τ hτ.le
  have hM1 := sol.M_le_one r hr τ hτ.le
  have hN0 := sol.N_nonneg r hr τ hτ.le
  have hNB := hB r hr τ hτ.le
  have hsq : ((1 - sol.MHat r τ)⁻¹) ^ 2 ≤ ((1 - mb)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hi2 2
  have hval : |-κ * sol.MHat r τ * sol.NHat r τ * ((1 - sol.MHat r τ)⁻¹) ^ 2| =
      κ * sol.MHat r τ * sol.NHat r τ * ((1 - sol.MHat r τ)⁻¹) ^ 2 := by
    rw [abs_of_nonpos]
    · ring
    · have : 0 ≤ κ * sol.MHat r τ * sol.NHat r τ * ((1 - sol.MHat r τ)⁻¹) ^ 2 := by positivity
      linarith
  rw [hval]
  have h1 : sol.MHat r τ * sol.NHat r τ ≤ B := by nlinarith
  have h2 : κ * (sol.MHat r τ * sol.NHat r τ) ≤ κ * B := mul_le_mul_of_nonneg_left h1 hκ
  have h3 : 0 ≤ κ * B := le_trans (by positivity) h2
  calc κ * sol.MHat r τ * sol.NHat r τ * ((1 - sol.MHat r τ)⁻¹) ^ 2
      = (κ * (sol.MHat r τ * sol.NHat r τ)) * ((1 - sol.MHat r τ)⁻¹) ^ 2 := by ring
    _ ≤ (κ * B) * ((1 - mb)⁻¹) ^ 2 := mul_le_mul h2 hsq (by positivity) h3
    _ = κ * B * ((1 - mb)⁻¹) ^ 2 := by ring

lemma Z_hasDerivAt_t {mb : ℝ} (hmb1 : mb < 1) (hM : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb)
    (hκ : 0 ≤ κ) {B : ℝ} (hB : ∀ y ≥ 0, ∀ t ≥ 0, sol.NHat y t ≤ B)
    {y t : ℝ} (hy : 0 ≤ y) (ht : 0 < t) :
    HasDerivAt (fun τ => Zf sol y τ) (Ztf sol y t) t := by
  have hht : t / 2 < t := half_lt_self ht
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := y)
    (F := fun τ r => (1 - sol.MHat r τ)⁻¹)
    (F' := fun τ r => sol.MHat_t r τ * ((1 - sol.MHat r τ)⁻¹) ^ 2)
    (x₀ := t) (s := Ioi (t / 2)) (bound := fun _ => κ * B * ((1 - mb)⁻¹) ^ 2)
    (Ioi_mem_nhds hht) ?_ (inv_intervalIntegrable hmb1 hM hy ht) ?_ ?_
    intervalIntegrable_const ?_
  · exact key.2
  · filter_upwards [Ioi_mem_nhds ht] with τ hτ
    exact ((contOn_inv hmb1 hM hτ).mono (uIoc_sub_Ici hy)).aestronglyMeasurable measurableSet_uIoc
  · exact (((slice sol.cont_Mt ht).mul ((contOn_inv hmb1 hM ht).pow 2)).mono
      (uIoc_sub_Ici hy)).aestronglyMeasurable measurableSet_uIoc
  · refine Eventually.of_forall fun r hr τ hτ => ?_
    have hr0 : 0 ≤ r := uIoc_sub_Ici hy hr
    have hτ0 : 0 < τ := lt_trans (half_pos ht) hτ
    rw [Real.norm_eq_abs]
    exact Zt_integrand_le hmb1 hM hκ hB hr0 hτ0
  · refine Eventually.of_forall fun r hr τ hτ => ?_
    have hr0 : 0 ≤ r := uIoc_sub_Ici hy hr
    have hτ0 : 0 < τ := lt_trans (half_pos ht) hτ
    exact Mt_inv_hasDerivAt hmb1 hM hr0 hτ0

lemma Zt_abs_le {mb : ℝ} (hmb1 : mb < 1) (hM : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb)
    (hκ : 0 ≤ κ) {B : ℝ} (hB : ∀ y ≥ 0, ∀ t ≥ 0, sol.NHat y t ≤ B)
    {y t : ℝ} (hy : 0 ≤ y) (ht : 0 < t) :
    |Ztf sol y t| ≤ κ * B * ((1 - mb)⁻¹) ^ 2 * y := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y)
    (f := fun r => sol.MHat_t r t * ((1 - sol.MHat r t)⁻¹) ^ 2)
    (C := κ * B * ((1 - mb)⁻¹) ^ 2) (fun r hr => by
      rw [Real.norm_eq_abs]; exact Zt_integrand_le hmb1 hM hκ hB (uIoc_sub_Ici hy hr) ht)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hy] at h
  exact h

lemma Z_sub_eq {mb : ℝ} (hmb1 : mb < 1) (hM : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb)
    {y y' t : ℝ} (hy' : 0 ≤ y') (hy : 0 ≤ y) (ht : 0 < t) :
    Zf sol y t - Zf sol y' t = ∫ r in y'..y, (1 - sol.MHat r t)⁻¹ :=
  intervalIntegral.integral_interval_sub_left (inv_intervalIntegrable hmb1 hM hy ht)
    (inv_intervalIntegrable hmb1 hM hy' ht)

lemma Z_sub_ge {mb : ℝ} (hmb1 : mb < 1) (hM : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb)
    {y y' t : ℝ} (hy' : 0 ≤ y') (hyy : y' ≤ y) (ht : 0 < t) :
    y - y' ≤ Zf sol y t - Zf sol y' t := by
  have hy : 0 ≤ y := le_trans hy' hyy
  rw [Z_sub_eq hmb1 hM hy' hy ht]
  have hc : ContinuousOn (fun r => (1 - sol.MHat r t)⁻¹) (Icc y' y) :=
    (contOn_inv hmb1 hM ht).mono (fun r hr => le_trans hy' hr.1)
  have h := intervalIntegral.integral_mono_on hyy (intervalIntegrable_const (μ := volume) (c := (1:ℝ)))
    (hc.intervalIntegrable_of_Icc hyy)
    (fun r hr => (inv_one_sub_M_bounds hmb1 hM (le_trans hy' hr.1) ht.le).1)
  simpa using h

lemma Z_sub_le {mb : ℝ} (hmb1 : mb < 1) (hM : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb)
    {y y' t : ℝ} (hy' : 0 ≤ y') (hyy : y' ≤ y) (ht : 0 < t) :
    Zf sol y t - Zf sol y' t ≤ (y - y') * (1 - mb)⁻¹ := by
  have hy : 0 ≤ y := le_trans hy' hyy
  rw [Z_sub_eq hmb1 hM hy' hy ht]
  have hc : ContinuousOn (fun r => (1 - sol.MHat r t)⁻¹) (Icc y' y) :=
    (contOn_inv hmb1 hM ht).mono (fun r hr => le_trans hy' hr.1)
  have h := intervalIntegral.integral_mono_on hyy (hc.intervalIntegrable_of_Icc hyy)
    (intervalIntegrable_const (μ := volume) (c := (1 - mb)⁻¹))
    (fun r hr => (inv_one_sub_M_bounds hmb1 hM (le_trans hy' hr.1) ht.le).2)
  simpa [mul_comm] using h

lemma Z_zero (t : ℝ) : Zf sol 0 t = 0 := by simp [Zf]

lemma Z_ge_self {mb : ℝ} (hmb1 : mb < 1) (hM : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb)
    {y t : ℝ} (hy : 0 ≤ y) (ht : 0 < t) : y ≤ Zf sol y t := by
  have := Z_sub_ge hmb1 hM le_rfl hy ht
  rw [Z_zero, sub_zero, sub_zero] at this
  exact this

lemma Z_le {mb : ℝ} (hmb1 : mb < 1) (hM : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb)
    {y t : ℝ} (hy : 0 ≤ y) (ht : 0 < t) : Zf sol y t ≤ y * (1 - mb)⁻¹ := by
  have := Z_sub_le hmb1 hM le_rfl hy ht
  rw [Z_zero, sub_zero, sub_zero] at this
  exact this

lemma Z_abs_sub_y {mb : ℝ} (hmb1 : mb < 1) (hM : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb)
    {y y' t : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (ht : 0 < t) :
    |Zf sol y t - Zf sol y' t| ≤ (1 - mb)⁻¹ * |y - y'| := by
  have hinv : 0 < (1 - mb)⁻¹ := inv_pos.mpr (by linarith)
  rcases le_total y' y with h | h
  · have h1 := Z_sub_ge hmb1 hM hy' h ht
    have h2 := Z_sub_le hmb1 hM hy' h ht
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · have h1 := Z_sub_ge hmb1 hM hy h ht
    have h2 := Z_sub_le hmb1 hM hy h ht
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

lemma Z_abs_sub_t {mb : ℝ} (hmb1 : mb < 1) (hM : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb)
    (hκ : 0 ≤ κ) {B : ℝ} (hB : ∀ y ≥ 0, ∀ t ≥ 0, sol.NHat y t ≤ B)
    {y t t' : ℝ} (hy : 0 ≤ y) (ht : 0 < t) (ht' : 0 < t') :
    |Zf sol y t - Zf sol y t'| ≤ κ * B * ((1 - mb)⁻¹) ^ 2 * y * |t - t'| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun τ => Zf sol y τ)
    (f' := fun τ => Ztf sol y τ) (s := Ioi 0) (x := t') (y := t)
    (fun τ hτ => (Z_hasDerivAt_t hmb1 hM hκ hB hy hτ).hasDerivWithinAt)
    (fun τ hτ => by rw [Real.norm_eq_abs]; exact Zt_abs_le hmb1 hM hκ hB hy hτ)
    (convex_Ioi 0) ht' ht
  simpa [Real.norm_eq_abs] using h

lemma Z_contOn {mb : ℝ} (hmb1 : mb < 1) (hM : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb)
    (hκ : 0 ≤ κ) {B : ℝ} (hB : ∀ y ≥ 0, ∀ t ≥ 0, sol.NHat y t ≤ B) :
    ContinuousOn (fun p : ℝ × ℝ => Zf sol p.1 p.2) (Ici 0 ×ˢ Ioi 0) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨b1, b2⟩ ⟨hb1, hb2⟩ ε hε
  simp only [mem_Ici, mem_Ioi] at hb1 hb2
  set CZ := κ * B * ((1 - mb)⁻¹) ^ 2
  have hCZ : 0 ≤ CZ := by
    have h := Zt_integrand_le hmb1 hM hκ hB le_rfl one_pos
    exact le_trans (abs_nonneg _) h
  have hinv : 0 < (1 - mb)⁻¹ := inv_pos.mpr (by linarith)
  set K := CZ * (b1 + 1) + (1 - mb)⁻¹ + 1
  have hK : 0 < K := by positivity
  refine ⟨min 1 (ε / K), lt_min one_pos (div_pos hε hK), ?_⟩
  rintro ⟨a1, a2⟩ ⟨ha1, ha2⟩ hdist
  simp only [mem_Ici, mem_Ioi] at ha1 ha2
  rw [Prod.dist_eq] at hdist
  have hd1 : |a1 - b1| < min 1 (ε / K) :=
    lt_of_le_of_lt (by simp [Real.dist_eq]) hdist
  have hd2 : |a2 - b2| < min 1 (ε / K) :=
    lt_of_le_of_lt (by simp [Real.dist_eq]) hdist
  have hd1' : |a1 - b1| < ε / K := lt_of_lt_of_le hd1 (min_le_right _ _)
  have hd2' : |a2 - b2| < ε / K := lt_of_lt_of_le hd2 (min_le_right _ _)
  have ha1b : a1 ≤ b1 + 1 := by
    have := lt_of_lt_of_le hd1 (min_le_left _ _)
    linarith [le_abs_self (a1 - b1)]
  rw [Real.dist_eq]
  simp only
  have e1 := Z_abs_sub_t hmb1 hM hκ hB ha1 ha2 hb2 (y := a1)
  have e2 := Z_abs_sub_y hmb1 hM ha1 hb1 hb2 (t := b2)
  have htri : |Zf sol a1 a2 - Zf sol b1 b2| ≤
      |Zf sol a1 a2 - Zf sol a1 b2| + |Zf sol a1 b2 - Zf sol b1 b2| := abs_sub_le _ _ _
  have h3 : CZ * a1 * |a2 - b2| ≤ CZ * (b1 + 1) * (ε / K) := by
    have : CZ * a1 ≤ CZ * (b1 + 1) := mul_le_mul_of_nonneg_left ha1b hCZ
    exact mul_le_mul this hd2'.le (abs_nonneg _) (by positivity)
  have h4 : (1 - mb)⁻¹ * |a1 - b1| ≤ (1 - mb)⁻¹ * (ε / K) :=
    mul_le_mul_of_nonneg_left hd1'.le hinv.le
  have h5 : CZ * (b1 + 1) * (ε / K) + (1 - mb)⁻¹ * (ε / K) < ε := by
    have : CZ * (b1 + 1) * (ε / K) + (1 - mb)⁻¹ * (ε / K) = (K - 1) * (ε / K) := by
      simp only [K]; ring
    rw [this]
    have : (K - 1) * (ε / K) = ε - ε / K := by field_simp
    rw [this]
    have : 0 < ε / K := div_pos hε hK
    linarith
  linarith

end GrowingHost.ColsonBreak
