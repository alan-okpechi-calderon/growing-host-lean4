/-
  GrowingHost/SatLiouGreen.lean

  Liouville lemma, part B2: Green's identity for the half-line Dirichlet heat kernel and the
  resulting representation inequality.  For ω with ω(τ,0) = 0, ω_τ = ω_xx + F,
  |ω| ≤ C(1+x), |ω_x| ≤ C eˣ, |F| ≤ C e^{-x/2} (x ≥ 0):

    |ω(s,y) - ∫₀^∞ K(T,y,x) ω(s-T,x) dx| ≤ 3π C √y      (y > 0, T > 0).

  Proof: I_R(τ) = ∫₀^R K(s-τ,y,x) ω(τ,x) dx has I_R' = (boundary term at R) + ∫₀^R K F
  (Leibniz + Green, ∂_t K = ∂_xx K, K(·,·,0) = 0 = ω(·,0)); |∫₀^R K F| ≤ 3Cy/(√t(t+y)), whose
  τ-primitive is -6C√y arctan √((s-τ)/y); the boundary term → 0 as R → ∞; then R → ∞ and
  δ → 0 (approximate identity, `SatLiouApprox`).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatLiouKernel

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatLiou

/-- Data for the representation inequality. -/
structure GreenData (ω : ℝ → ℝ → ℝ) where
  ωs : ℝ → ℝ → ℝ
  ωx : ℝ → ℝ → ℝ
  ωxx : ℝ → ℝ → ℝ
  F : ℝ → ℝ → ℝ
  C : ℝ
  hC : 0 ≤ C
  cont : Continuous (fun p : ℝ × ℝ => ω p.1 p.2)
  cont_s : Continuous (fun p : ℝ × ℝ => ωs p.1 p.2)
  cont_x : Continuous (fun p : ℝ × ℝ => ωx p.1 p.2)
  cont_xx : Continuous (fun p : ℝ × ℝ => ωxx p.1 p.2)
  hs : ∀ τ x, HasDerivAt (fun τ' => ω τ' x) (ωs τ x) τ
  hx : ∀ τ x, HasDerivAt (fun x' => ω τ x') (ωx τ x) x
  hxx : ∀ τ x, HasDerivAt (fun x' => ωx τ x') (ωxx τ x) x
  pde : ∀ τ x, ωs τ x = ωxx τ x + F τ x
  zero : ∀ τ, ω τ 0 = 0
  grow : ∀ τ, ∀ x ≥ 0, |ω τ x| ≤ C * (1 + x)
  gx : ∀ τ, ∀ x ≥ 0, |ωx τ x| ≤ C * Real.exp x
  gF : ∀ τ, ∀ x ≥ 0, |F τ x| ≤ C * Real.exp (-(x / 2))

namespace GreenData

variable {ω : ℝ → ℝ → ℝ} (D : GreenData ω)

lemma cont_F : Continuous (fun p : ℝ × ℝ => D.F p.1 p.2) := by
  have : (fun p : ℝ × ℝ => D.F p.1 p.2) = fun p => D.ωs p.1 p.2 - D.ωxx p.1 p.2 := by
    funext p; rw [D.pde]; ring
  rw [this]; exact D.cont_s.sub D.cont_xx

/-- The truncated kernel integral I_R(τ). -/
def IR (s y R τ : ℝ) : ℝ := ∫ x in (0:ℝ)..R, K (s - τ) y x * ω τ x

/-- The boundary term at x = R. -/
def bd (s y R τ : ℝ) : ℝ := K (s - τ) y R * D.ωx τ R - Kx (s - τ) y R * ω τ R

lemma contOn_shift {f : ℝ → ℝ → ℝ → ℝ} (s y : ℝ)
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 y p.2) (Ioi 0 ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × ℝ => f (s - q.1) y q.2) (Iio s ×ˢ univ) :=
  hf.comp (f := fun q : ℝ × ℝ => (s - q.1, q.2)) (by fun_prop)
    (fun q hq => ⟨Set.mem_Ioi.2 (sub_pos.2 (Set.mem_Iio.1 hq.1)), trivial⟩)

/-- Leibniz rule + Green's identity: I_R' = bd + ∫₀^R K F. -/
lemma hasDerivAt_IR {s y R τ0 : ℝ} (hR : 0 < R) (hτ : τ0 < s) :
    HasDerivAt (fun τ => IR (ω := ω) s y R τ)
      (D.bd s y R τ0 + ∫ x in (0:ℝ)..R, K (s - τ0) y x * D.F τ0 x) τ0 := by
  set η := (s - τ0) / 2 with hη
  have hη0 : 0 < η := by simp only [hη]; linarith
  -- continuity of the τ-derivative integrand on a compact box
  have hcK := contOn_shift (f := K) s y (continuousOn_K y)
  have hcKxx := contOn_shift (f := Kxx) s y (continuousOn_Kxx y)
  have hcd : ContinuousOn (fun q : ℝ × ℝ => -Kxx (s - q.1) y q.2 * ω q.1 q.2 +
      K (s - q.1) y q.2 * D.ωs q.1 q.2) (Iio s ×ˢ univ) :=
    (hcKxx.neg.mul D.cont.continuousOn).add (hcK.mul D.cont_s.continuousOn)
  have hbox : Icc (τ0 - η) (τ0 + η) ×ˢ Icc 0 R ⊆ Iio s ×ˢ univ := by
    intro q hq
    exact ⟨lt_of_le_of_lt hq.1.2 (by simp only [hη]; linarith), trivial⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hcd.mono hbox)
  have hs : Ioo (τ0 - η) (τ0 + η) ∈ 𝓝 τ0 := Ioo_mem_nhds (by linarith) (by linarith)
  have hcontx : ∀ τ < s, ContinuousOn (fun x => K (s - τ) y x * ω τ x) (Icc 0 R) := by
    intro τ hτ'
    have h1 : ContinuousOn (fun x => K (s - τ) y x) univ :=
      (continuousOn_K y).comp (f := fun x : ℝ => (s - τ, x)) (by fun_prop)
        (fun x _ => ⟨sub_pos.2 hτ', trivial⟩)
    have cω : Continuous (fun x => ω τ x) := D.cont.comp (f := fun x : ℝ => (τ, x)) (by fun_prop)
    exact (h1.mono (subset_univ _)).mul cω.continuousOn
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := R) (bound := fun _ => M)
    (F := fun τ x => K (s - τ) y x * ω τ x)
    (F' := fun τ x => -Kxx (s - τ) y x * ω τ x + K (s - τ) y x * D.ωs τ x) hs ?_ ?_ ?_ ?_ ?_ ?_
  · -- identify the derivative
    have hd := key.2
    have hint : ∫ x in (0:ℝ)..R, (-Kxx (s - τ0) y x * ω τ0 x + K (s - τ0) y x * D.ωs τ0 x) =
        D.bd s y R τ0 + ∫ x in (0:ℝ)..R, K (s - τ0) y x * D.F τ0 x := by
      have ht : 0 < s - τ0 := sub_pos.2 hτ
      have h1 : ContinuousOn (fun x => K (s - τ0) y x) univ :=
        (continuousOn_K y).comp (f := fun x : ℝ => (s - τ0, x)) (by fun_prop)
          (fun x _ => ⟨ht, trivial⟩)
      have h1x : ContinuousOn (fun x => Kx (s - τ0) y x) univ :=
        (continuousOn_Kx y).comp (f := fun x : ℝ => (s - τ0, x)) (by fun_prop)
          (fun x _ => ⟨ht, trivial⟩)
      have h1xx : ContinuousOn (fun x => Kxx (s - τ0) y x) univ :=
        (continuousOn_Kxx y).comp (f := fun x : ℝ => (s - τ0, x)) (by fun_prop)
          (fun x _ => ⟨ht, trivial⟩)
      have cω : Continuous (fun x => ω τ0 x) :=
        D.cont.comp (f := fun x : ℝ => (τ0, x)) (by fun_prop)
      have cωx : Continuous (fun x => D.ωx τ0 x) :=
        D.cont_x.comp (f := fun x : ℝ => (τ0, x)) (by fun_prop)
      have cωxx : Continuous (fun x => D.ωxx τ0 x) :=
        D.cont_xx.comp (f := fun x : ℝ => (τ0, x)) (by fun_prop)
      have cF : Continuous (fun x => D.F τ0 x) :=
        D.cont_F.comp (f := fun x : ℝ => (τ0, x)) (by fun_prop)
      -- Green
      have hG : ∫ x in (0:ℝ)..R, (K (s - τ0) y x * D.ωxx τ0 x - Kxx (s - τ0) y x * ω τ0 x) =
          D.bd s y R τ0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le
          (f := fun x => K (s - τ0) y x * D.ωx τ0 x - Kx (s - τ0) y x * ω τ0 x)]
        · simp [bd, K_zero, D.zero]
        · exact ((h1.mul cωx.continuousOn).sub (h1x.mul cω.continuousOn)).mono (subset_univ _)
        · intro x _
          have e1 := (hasDerivAt_K_x ht y x).mul (D.hxx τ0 x)
          have e2 := (hasDerivAt_Kx_x ht y x).mul (D.hx τ0 x)
          exact (e1.sub e2).congr_deriv (by ring)
        · exact (((h1.mul cωxx.continuousOn).sub (h1xx.mul cω.continuousOn)).mono
            (subset_univ _)).intervalIntegrable
      have hi1 : IntervalIntegrable (fun x => K (s - τ0) y x * D.ωxx τ0 x -
          Kxx (s - τ0) y x * ω τ0 x) volume 0 R :=
        (((h1.mul cωxx.continuousOn).sub (h1xx.mul cω.continuousOn)).mono
          (subset_univ _)).intervalIntegrable
      have hi2 : IntervalIntegrable (fun x => K (s - τ0) y x * D.F τ0 x) volume 0 R :=
        ((h1.mul cF.continuousOn).mono (subset_univ _)).intervalIntegrable
      rw [← hG, ← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun x _ => ?_
      show _ = _
      rw [D.pde]; ring
    rw [hint] at hd
    exact hd
  · filter_upwards [Iio_mem_nhds hτ] with τ hτ'
    exact ((hcontx τ hτ').mono (by rw [uIoc_of_le hR.le]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  · exact (hcontx τ0 hτ).intervalIntegrable_of_Icc hR.le
  · have hc0 : ContinuousOn (fun x => -Kxx (s - τ0) y x * ω τ0 x + K (s - τ0) y x * D.ωs τ0 x)
        (Icc 0 R) :=
      hcd.comp (f := fun x : ℝ => (τ0, x)) (Continuous.continuousOn (by fun_prop))
        (fun x _ => ⟨hτ, trivial⟩)
    exact (hc0.mono (by rw [uIoc_of_le hR.le]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  · refine Eventually.of_forall fun x hx τ hτ' => ?_
    rw [uIoc_of_le hR.le] at hx
    exact hM (τ, x) ⟨Ioo_subset_Icc_self hτ', Ioc_subset_Icc_self hx⟩
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun x _ τ hτ' => ?_
    have ht : 0 < s - τ := by
      have := hτ'.2; simp only [hη] at this; linarith
    have hk : HasDerivAt (fun τ => K (s - τ) y x) (Kxx (s - τ) y x * (-1)) τ :=
      (hasDerivAt_K_t ht y x).comp τ ((hasDerivAt_id' τ).const_sub s)
    exact (hk.mul (D.hs τ x)).congr_deriv (by ring)

lemma integral_exp_half_le {R : ℝ} (hR : 0 ≤ R) : ∫ x in (0:ℝ)..R, Real.exp (-(x / 2)) ≤ 2 := by
  have h : ∫ x in (0:ℝ)..R, Real.exp (-(x / 2)) = -2 * Real.exp (-(R / 2)) - -2 * Real.exp (-(0 / 2)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => -2 * Real.exp (-(x / 2))) (fun x _ => ?_)
      ((by fun_prop : Continuous fun x : ℝ => Real.exp (-(x / 2))).intervalIntegrable _ _)
    have := ((hasDerivAt_id' x).div_const 2).neg.exp.const_mul (-2)
    exact this.congr_deriv (by simp only [Pi.neg_apply]; ring)
  rw [h]; simp only [zero_div, neg_zero, Real.exp_zero]
  have := Real.exp_pos (-(R / 2)); linarith

lemma integral_mul_exp_half_le {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in (0:ℝ)..R, x * Real.exp (-(x / 2)) ≤ 4 := by
  have h : ∫ x in (0:ℝ)..R, x * Real.exp (-(x / 2)) =
      -(2 * R + 4) * Real.exp (-(R / 2)) - -(2 * 0 + 4) * Real.exp (-(0 / 2)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => -(2 * x + 4) * Real.exp (-(x / 2))) (fun x _ => ?_)
      ((by fun_prop : Continuous fun x : ℝ => x * Real.exp (-(x / 2))).intervalIntegrable _ _)
    have h1 := ((hasDerivAt_id' x).const_mul 2).add_const 4 |>.neg
    have h2 := ((hasDerivAt_id' x).div_const 2).neg.exp
    exact (h1.mul h2).congr_deriv (by simp only [Pi.neg_apply]; ring)
  rw [h]; simp only [zero_div, neg_zero, Real.exp_zero, mul_zero, zero_add, mul_one]
  have := Real.exp_pos (-(R / 2))
  have : 0 ≤ (2 * R + 4) * Real.exp (-(R / 2)) := by positivity
  linarith

lemma two_sqrt_le {t : ℝ} (ht : 0 < t) : 2 * Real.sqrt t ≤ Real.sqrt (4 * π * t) := by
  rw [show 4 * π * t = (4 * π) * t by ring, Real.sqrt_mul (by positivity)]
  have : (2:ℝ) ≤ Real.sqrt (4 * π) := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)

/-- The source integral bound |∫₀^R K F| ≤ 3Cy/(√t (t+y)). -/
lemma abs_int_KF_le {s y R τ : ℝ} (hy : 0 < y) (hR : 0 ≤ R) (hτ : τ < s) :
    |∫ x in (0:ℝ)..R, K (s - τ) y x * D.F τ x| ≤
      3 * D.C * y / (Real.sqrt (s - τ) * ((s - τ) + y)) := by
  set t := s - τ with htdef
  have ht : 0 < t := sub_pos.2 hτ
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hs4 : 0 < Real.sqrt (4 * π * t) := sqrt4pit_pos ht
  have h2s := two_sqrt_le ht
  have hC := D.hC
  have cK : Continuous (fun x => K t y x) := by
    have := (continuousOn_K y).comp_continuous (f := fun x : ℝ => (t, x)) (by fun_prop)
      (fun x => ⟨ht, trivial⟩)
    exact this
  have cF : Continuous (fun x => D.F τ x) := D.cont_F.comp (f := fun x : ℝ => (τ, x)) (by fun_prop)
  set X := |∫ x in (0:ℝ)..R, K t y x * D.F τ x| with hX
  have hX1 : X ≤ ∫ x in (0:ℝ)..R, |K t y x * D.F τ x| :=
    intervalIntegral.abs_integral_le_integral_abs hR
  have hpt : ∀ x ∈ Icc (0:ℝ) R, |K t y x * D.F τ x| ≤ K t y x * (D.C * Real.exp (-(x / 2))) := by
    intro x hx
    rw [abs_mul, abs_of_nonneg (K_nonneg ht hy.le hx.1)]
    exact mul_le_mul_of_nonneg_left (D.gF τ x hx.1) (K_nonneg ht hy.le hx.1)
  have hiabs : IntervalIntegrable (fun x => |K t y x * D.F τ x|) volume 0 R :=
    (Continuous.intervalIntegrable ((cK.mul cF).abs) _ _)
  -- bound 1
  have hb1 : X ≤ D.C / Real.sqrt t := by
    refine hX1.trans ?_
    calc ∫ x in (0:ℝ)..R, |K t y x * D.F τ x|
        ≤ ∫ x in (0:ℝ)..R, (1 / Real.sqrt (4 * π * t)) * (D.C * Real.exp (-(x / 2))) := by
          refine intervalIntegral.integral_mono_on hR hiabs
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
          refine (hpt x hx).trans ?_
          exact mul_le_mul_of_nonneg_right (K_le_one ht) (by positivity)
      _ = (D.C / Real.sqrt (4 * π * t)) * ∫ x in (0:ℝ)..R, Real.exp (-(x / 2)) := by
          rw [← intervalIntegral.integral_const_mul]; congr 1; funext x; ring
      _ ≤ (D.C / Real.sqrt (4 * π * t)) * 2 :=
          mul_le_mul_of_nonneg_left (integral_exp_half_le hR) (by positivity)
      _ ≤ D.C / Real.sqrt t := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hs4 hst]; nlinarith
  -- bound 2
  have hb2 : X ≤ 2 * D.C * y / (t * Real.sqrt t) := by
    refine hX1.trans ?_
    calc ∫ x in (0:ℝ)..R, |K t y x * D.F τ x|
        ≤ ∫ x in (0:ℝ)..R, (y / t * (1 / Real.sqrt (4 * π * t)) * D.C) *
            (x * Real.exp (-(x / 2))) := by
          refine intervalIntegral.integral_mono_on hR hiabs
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
          refine (hpt x hx).trans ?_
          have := K_le_lin ht hy.le hx.1
          have he : 0 ≤ D.C * Real.exp (-(x / 2)) := by positivity
          calc K t y x * (D.C * Real.exp (-(x / 2)))
              ≤ x * y / t * (1 / Real.sqrt (4 * π * t)) * (D.C * Real.exp (-(x / 2))) :=
                mul_le_mul_of_nonneg_right this he
            _ = _ := by ring
      _ = (y / t * (1 / Real.sqrt (4 * π * t)) * D.C) *
            ∫ x in (0:ℝ)..R, x * Real.exp (-(x / 2)) := intervalIntegral.integral_const_mul _ _
      _ ≤ (y / t * (1 / Real.sqrt (4 * π * t)) * D.C) * 4 :=
          mul_le_mul_of_nonneg_left (integral_mul_exp_half_le hR) (by positivity)
      _ ≤ 2 * D.C * y / (t * Real.sqrt t) := by
          rw [show y / t * (1 / Real.sqrt (4 * π * t)) * D.C * 4 =
            4 * D.C * y / (t * Real.sqrt (4 * π * t)) by field_simp]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : 0 ≤ D.C * y * t := by positivity
          nlinarith
  -- combine
  have hX0 : 0 ≤ X := abs_nonneg _
  rw [le_div_iff₀ (by positivity)]
  have e1 : X * t ≤ 2 * D.C * y / Real.sqrt t := by
    have := mul_le_mul_of_nonneg_right hb2 ht.le
    calc X * t ≤ 2 * D.C * y / (t * Real.sqrt t) * t := this
      _ = 2 * D.C * y / Real.sqrt t := by field_simp
  have e2 : X * y ≤ D.C * y / Real.sqrt t := by
    have := mul_le_mul_of_nonneg_right hb1 hy.le
    calc X * y ≤ D.C / Real.sqrt t * y := this
      _ = D.C * y / Real.sqrt t := by ring
  have e3 : X * (Real.sqrt t * (t + y)) = (X * t + X * y) * Real.sqrt t := by ring
  rw [e3]
  have : X * t + X * y ≤ 3 * D.C * y / Real.sqrt t := by
    have : 2 * D.C * y / Real.sqrt t + D.C * y / Real.sqrt t = 3 * D.C * y / Real.sqrt t := by ring
    linarith
  calc (X * t + X * y) * Real.sqrt t ≤ 3 * D.C * y / Real.sqrt t * Real.sqrt t :=
        mul_le_mul_of_nonneg_right this hst.le
    _ = 3 * D.C * y := by field_simp

/-- The primitive P(τ) = -6C√y arctan √((s-τ)/y). -/
def P (s y τ : ℝ) : ℝ := -(6 * D.C * Real.sqrt y) * Real.arctan (Real.sqrt ((s - τ) / y))

lemma hasDerivAt_P {s y τ : ℝ} (hy : 0 < y) (hτ : τ < s) :
    HasDerivAt (fun τ => D.P s y τ) (3 * D.C * y / (Real.sqrt (s - τ) * ((s - τ) + y))) τ := by
  have ht : 0 < s - τ := sub_pos.2 hτ
  have hq : 0 < (s - τ) / y := div_pos ht hy
  have h1 : HasDerivAt (fun τ => (s - τ) / y) (-1 / y) τ :=
    ((hasDerivAt_id' τ).const_sub s).div_const y |>.congr_deriv (by ring)
  have h2 := h1.sqrt hq.ne'
  have h3 := (Real.hasDerivAt_arctan _).comp τ h2
  have h4 := h3.const_mul (-(6 * D.C * Real.sqrt y))
  unfold P
  refine h4.congr_deriv ?_
  have hsy : Real.sqrt ((s - τ) / y) = Real.sqrt (s - τ) / Real.sqrt y := Real.sqrt_div' _ hy.le
  have hsq : Real.sqrt ((s - τ) / y) ^ 2 = (s - τ) / y := Real.sq_sqrt hq.le
  have hy2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  have hsy0 : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  have hst0 : 0 < Real.sqrt (s - τ) := Real.sqrt_pos.2 ht
  rw [hsq, hsy]
  field_simp
  rw [hy2]
  ring

lemma P_diff_le {s y δ T : ℝ} (hy : 0 < y) (hδ : 0 < δ) (hδT : δ ≤ T) :
    D.P s y (s - δ) - D.P s y (s - T) ≤ 3 * π * D.C * Real.sqrt y ∧
    0 ≤ D.P s y (s - δ) - D.P s y (s - T) := by
  unfold P
  simp only [sub_sub_cancel]
  have hC := D.hC
  have a1 := Real.arctan_lt_pi_div_two (Real.sqrt (T / y))
  have a2 : 0 ≤ Real.arctan (Real.sqrt (δ / y)) := Real.arctan_nonneg.2 (Real.sqrt_nonneg _)
  have a3 : Real.arctan (Real.sqrt (δ / y)) ≤ Real.arctan (Real.sqrt (T / y)) :=
    Real.arctan_strictMono.monotone (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hδT hy.le))
  have hk : 0 ≤ 6 * D.C * Real.sqrt y := by positivity
  constructor
  · nlinarith
  · nlinarith

/-- Integration of I_R' over [s - T, s - δ]. -/
lemma IR_diff_le {s y R δ T ε : ℝ} (hy : 0 < y) (hR : 0 < R) (hδ : 0 < δ) (hδT : δ ≤ T)
    (hε : 0 ≤ ε) (hbd : ∀ τ ∈ Icc (s - T) (s - δ), |D.bd s y R τ| ≤ ε) :
    |IR (ω := ω) s y R (s - δ) - IR (ω := ω) s y R (s - T)| ≤
      3 * π * D.C * Real.sqrt y + ε * T := by
  set Dm := Icc (s - T) (s - δ)
  have hlt : ∀ τ ∈ Dm, τ < s := fun τ hτ => lt_of_le_of_lt hτ.2 (by linarith)
  have hderI : ∀ τ ∈ Dm, HasDerivAt (fun τ => IR (ω := ω) s y R τ)
      (D.bd s y R τ + ∫ x in (0:ℝ)..R, K (s - τ) y x * D.F τ x) τ :=
    fun τ hτ => D.hasDerivAt_IR hR (hlt τ hτ)
  have hint : interior Dm ⊆ Dm := interior_subset
  have hS : ∀ τ ∈ Dm, |∫ x in (0:ℝ)..R, K (s - τ) y x * D.F τ x| ≤
      3 * D.C * y / (Real.sqrt (s - τ) * ((s - τ) + y)) :=
    fun τ hτ => D.abs_int_KF_le hy hR.le (hlt τ hτ)
  have hmem1 : s - T ∈ Dm := ⟨le_rfl, by linarith⟩
  have hmem2 : s - δ ∈ Dm := ⟨by linarith, le_rfl⟩
  have hle12 : s - T ≤ s - δ := by linarith
  obtain ⟨hP1, hP2⟩ := D.P_diff_le (s := s) hy hδ hδT
  -- upper
  have hanti : AntitoneOn (fun τ => IR (ω := ω) s y R τ - D.P s y τ - ε * τ) Dm := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (f' := fun τ => D.bd s y R τ + (∫ x in (0:ℝ)..R, K (s - τ) y x * D.F τ x) -
        3 * D.C * y / (Real.sqrt (s - τ) * ((s - τ) + y)) - ε * 1) ?_ (fun τ hτ => ?_)
      (fun τ hτ => ?_)
    · intro τ hτ
      exact (((hderI τ hτ).continuousAt.sub (D.hasDerivAt_P hy (hlt τ hτ)).continuousAt).sub
        (continuousAt_const.mul continuousAt_id)).continuousWithinAt
    · exact (((hderI τ (hint hτ)).sub (D.hasDerivAt_P hy (hlt τ (hint hτ)))).sub
        ((hasDerivAt_id' τ).const_mul ε)).hasDerivWithinAt
    · have h1 := hbd τ (hint hτ)
      have h2 := hS τ (hint hτ)
      have := le_abs_self (D.bd s y R τ)
      have := le_abs_self (∫ x in (0:ℝ)..R, K (s - τ) y x * D.F τ x)
      linarith
  have hmono : MonotoneOn (fun τ => IR (ω := ω) s y R τ + D.P s y τ + ε * τ) Dm := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun τ => D.bd s y R τ + (∫ x in (0:ℝ)..R, K (s - τ) y x * D.F τ x) +
        3 * D.C * y / (Real.sqrt (s - τ) * ((s - τ) + y)) + ε * 1) ?_ (fun τ hτ => ?_)
      (fun τ hτ => ?_)
    · intro τ hτ
      exact (((hderI τ hτ).continuousAt.add (D.hasDerivAt_P hy (hlt τ hτ)).continuousAt).add
        (continuousAt_const.mul continuousAt_id)).continuousWithinAt
    · exact (((hderI τ (hint hτ)).add (D.hasDerivAt_P hy (hlt τ (hint hτ)))).add
        ((hasDerivAt_id' τ).const_mul ε)).hasDerivWithinAt
    · have h1 := hbd τ (hint hτ)
      have h2 := hS τ (hint hτ)
      have := neg_abs_le (D.bd s y R τ)
      have := neg_abs_le (∫ x in (0:ℝ)..R, K (s - τ) y x * D.F τ x)
      linarith
  have u1 := hanti hmem1 hmem2 hle12
  have u2 := hmono hmem1 hmem2 hle12
  simp only at u1 u2
  rw [abs_le]
  constructor <;> nlinarith

/-- The boundary term tends to 0 as R → ∞, uniformly for τ ∈ [s - T, s - δ]. -/
lemma bd_small {s y δ T : ℝ} (hy : 0 < y) (hδ : 0 < δ) (hδT : δ ≤ T) :
    ∀ ε > 0, ∃ R0, ∀ R ≥ R0, ∀ τ ∈ Icc (s - T) (s - δ), |D.bd s y R τ| ≤ ε := by
  intro ε hε
  have hT : 0 < T := lt_of_lt_of_le hδ hδT
  have hC := D.hC
  set c1 := D.C / Real.sqrt (4 * π * δ) * (1 + 2 * Real.exp (1 + y) / δ) with hc1
  have hc1p : 0 ≤ c1 := by
    have := sqrt4pit_pos hδ
    positivity
  set R0 := max (max (y + 8 * T) 0) (2 * y + Real.log ((c1 + 1) / ε)) with hR0
  refine ⟨R0, fun R hR τ hτ => ?_⟩
  have hR1 : y + 8 * T ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hR2 : 2 * y + Real.log ((c1 + 1) / ε) ≤ R := (le_max_right _ _).trans hR
  have hyR : y ≤ R := by linarith
  have hR0' : 0 ≤ R := by linarith
  set t := s - τ with htdef
  have htδ : δ ≤ t := by simp only [htdef]; linarith [hτ.2]
  have htT : t ≤ T := by simp only [htdef]; linarith [hτ.1]
  have ht : 0 < t := lt_of_lt_of_le hδ htδ
  -- gk bound
  have hg : gk t (R - y) ≤ Real.exp (-(R - y) ^ 2 / (4 * T)) / Real.sqrt (4 * π * δ) := by
    unfold gk
    have e1 : Real.exp (-(R - y) ^ 2 / (4 * t)) ≤ Real.exp (-(R - y) ^ 2 / (4 * T)) := by
      apply Real.exp_le_exp.2
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have e2 : Real.sqrt (4 * π * δ) ≤ Real.sqrt (4 * π * t) :=
      Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
    exact div_le_div₀ (Real.exp_pos _).le e1 (sqrt4pit_pos hδ) e2
  have hgpos : 0 ≤ gk t (R - y) := (gk_pos ht _).le
  -- exponent bound
  have hexp : Real.exp (-(R - y) ^ 2 / (4 * T)) * Real.exp R ≤ Real.exp (2 * y - R) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have h8 : 8 * T ≤ R - y := by linarith
    have : 2 * (R - y) ≤ (R - y) ^ 2 / (4 * T) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    rw [neg_div]; linarith
  have hpoly : (R + y) * (1 + R) ≤ 2 * Real.exp (1 + y) * Real.exp R := by
    have h1 : (R + y) * (1 + R) ≤ (1 + R + y) ^ 2 := by nlinarith
    have h2 : (1 + R + y) ^ 2 / 2 ≤ Real.exp (1 + R + y) := by
      have := Real.pow_div_factorial_le_exp (1 + R + y) (by linarith) 2
      simpa using this
    have h3 : Real.exp (1 + R + y) = Real.exp (1 + y) * Real.exp R := by
      rw [← Real.exp_add]; ring_nf
    nlinarith
  -- the bound
  unfold bd
  have hb1 : |K t y R * D.ωx τ R| ≤ gk t (R - y) * (D.C * Real.exp R) := by
    rw [abs_mul]
    exact mul_le_mul (abs_K_le ht hy.le hR0') (D.gx τ R hR0') (abs_nonneg _) hgpos
  have hb2 : |Kx t y R * ω τ R| ≤ (R + y) / δ * gk t (R - y) * (D.C * (1 + R)) := by
    rw [abs_mul]
    have hk := abs_Kx_le ht hy.le hyR
    have hk' : |Kx t y R| ≤ (R + y) / δ * gk t (R - y) := by
      refine hk.trans (mul_le_mul_of_nonneg_right ?_ hgpos)
      exact div_le_div_of_nonneg_left (by linarith) hδ htδ
    exact mul_le_mul hk' (D.grow τ R hR0') (abs_nonneg _) (by positivity)
  have htot : |K t y R * D.ωx τ R - Kx t y R * ω τ R| ≤
      gk t (R - y) * D.C * (Real.exp R + (R + y) * (1 + R) / δ) := by
    refine (abs_sub _ _).trans ?_
    have : gk t (R - y) * (D.C * Real.exp R) + (R + y) / δ * gk t (R - y) * (D.C * (1 + R)) =
        gk t (R - y) * D.C * (Real.exp R + (R + y) * (1 + R) / δ) := by field_simp
    linarith
  refine htot.trans ?_
  have hE : Real.exp R + (R + y) * (1 + R) / δ ≤ (1 + 2 * Real.exp (1 + y) / δ) * Real.exp R := by
    have : (R + y) * (1 + R) / δ ≤ 2 * Real.exp (1 + y) * Real.exp R / δ :=
      div_le_div_of_nonneg_right hpoly hδ.le
    have e : (1 + 2 * Real.exp (1 + y) / δ) * Real.exp R =
        Real.exp R + 2 * Real.exp (1 + y) * Real.exp R / δ := by field_simp
    linarith
  have hlog : Real.exp (2 * y - R) ≤ ε / (c1 + 1) := by
    have : 2 * y - R ≤ -Real.log ((c1 + 1) / ε) := by linarith
    calc Real.exp (2 * y - R) ≤ Real.exp (-Real.log ((c1 + 1) / ε)) := Real.exp_le_exp.2 this
      _ = ε / (c1 + 1) := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  have hsδ := sqrt4pit_pos hδ
  calc gk t (R - y) * D.C * (Real.exp R + (R + y) * (1 + R) / δ)
      ≤ (Real.exp (-(R - y) ^ 2 / (4 * T)) / Real.sqrt (4 * π * δ)) * D.C *
          ((1 + 2 * Real.exp (1 + y) / δ) * Real.exp R) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hg hC) hE (by positivity) (by positivity)
    _ = c1 * (Real.exp (-(R - y) ^ 2 / (4 * T)) * Real.exp R) := by
        simp only [hc1]; field_simp
    _ ≤ c1 * Real.exp (2 * y - R) := mul_le_mul_of_nonneg_left hexp hc1p
    _ ≤ c1 * (ε / (c1 + 1)) := mul_le_mul_of_nonneg_left hlog hc1p
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith

end GreenData

end GrowingHost.SatLiou
