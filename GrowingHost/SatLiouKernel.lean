/-
  GrowingHost/SatLiouKernel.lean

  Liouville lemma, part B1: the Dirichlet heat kernel of the half-line,
    g(t, u) = e^{-u²/(4t)} / √(4πt),    K(t, y, x) = g(t, x - y) - g(t, x + y)   (t > 0),
  with its derivatives (∂_t g = ∂_uu g), positivity, the two pointwise bounds
    K ≤ 1/√(4πt),   K ≤ (x y / t) / √(4πt)     (x, y ≥ 0),
  and integrability facts.

  Zero `sorry`, zero `axiom`.
-/
import Mathlib

open Real Set Filter Topology MeasureTheory

noncomputable section

namespace GrowingHost.SatLiou

/-- The Gaussian heat kernel g(t,u) = e^{-u²/(4t)}/√(4πt). -/
def gk (t u : ℝ) : ℝ := Real.exp (-(u ^ 2) / (4 * t)) / Real.sqrt (4 * π * t)

/-- ∂_u g. -/
def gku (t u : ℝ) : ℝ := -(u / (2 * t)) * gk t u

/-- ∂_uu g = ∂_t g. -/
def gkuu (t u : ℝ) : ℝ := (u ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * gk t u

/-- The Dirichlet heat kernel of the half-line. -/
def K (t y x : ℝ) : ℝ := gk t (x - y) - gk t (x + y)

/-- ∂_x K. -/
def Kx (t y x : ℝ) : ℝ := gku t (x - y) - gku t (x + y)

/-- ∂_xx K = ∂_t K. -/
def Kxx (t y x : ℝ) : ℝ := gkuu t (x - y) - gkuu t (x + y)

lemma sqrt4pit_pos {t : ℝ} (ht : 0 < t) : 0 < Real.sqrt (4 * π * t) :=
  Real.sqrt_pos.2 (by positivity)

lemma gk_pos {t : ℝ} (ht : 0 < t) (u : ℝ) : 0 < gk t u :=
  div_pos (Real.exp_pos _) (sqrt4pit_pos ht)

lemma gk_le {t : ℝ} (ht : 0 < t) (u : ℝ) : gk t u ≤ 1 / Real.sqrt (4 * π * t) := by
  unfold gk
  have h : Real.exp (-(u ^ 2) / (4 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ u ^ 2 / (4 * t) := by positivity
    rw [neg_div]; linarith
  exact div_le_div_of_nonneg_right h (sqrt4pit_pos ht).le

lemma hasDerivAt_gk_u {t : ℝ} (ht : 0 < t) (u : ℝ) : HasDerivAt (gk t) (gku t u) u := by
  have h1 : HasDerivAt (fun v : ℝ => -(v ^ 2) / (4 * t)) (-(2 * u) / (4 * t)) u :=
    ((hasDerivAt_pow 2 u).neg.div_const (4 * t)).congr_deriv (by simp)
  have h2 := h1.exp.div_const (Real.sqrt (4 * π * t))
  have hs := sqrt4pit_pos ht
  exact h2.congr_deriv (by unfold gku gk; field_simp; ring)

lemma hasDerivAt_gku_u {t : ℝ} (ht : 0 < t) (u : ℝ) : HasDerivAt (gku t) (gkuu t u) u := by
  have h0 : HasDerivAt (fun v : ℝ => -(v / (2 * t))) (-(1 / (2 * t))) u :=
    ((hasDerivAt_id u).div_const (2 * t)).neg
  have h := h0.mul (hasDerivAt_gk_u ht u)
  have hs := sqrt4pit_pos ht
  exact h.congr_deriv (by unfold gku gkuu; field_simp; ring)

lemma hasDerivAt_gk_t {t : ℝ} (ht : 0 < t) (u : ℝ) :
    HasDerivAt (fun τ => gk τ u) (gkuu t u) t := by
  have hs : 0 < Real.sqrt (4 * π * t) := sqrt4pit_pos ht
  have h1 : HasDerivAt (fun τ : ℝ => -(u ^ 2) / (4 * τ)) (u ^ 2 / (4 * t ^ 2)) t := by
    have h := ((hasDerivAt_id t).const_mul 4).inv (by positivity : (4:ℝ) * id t ≠ 0)
    have h' := h.const_mul (-(u ^ 2))
    have e : (fun τ : ℝ => -(u ^ 2) / (4 * τ)) = fun τ => -(u ^ 2) * (4 * id τ)⁻¹ := by
      funext τ; simp [div_eq_mul_inv]
    rw [e]
    exact h'.congr_deriv (by simp only [id]; field_simp)
  have h2 : HasDerivAt (fun τ : ℝ => Real.sqrt (4 * π * τ))
      (4 * π / (2 * Real.sqrt (4 * π * t))) t := by
    have h := ((hasDerivAt_id t).const_mul (4 * π)).sqrt (by positivity : (4 * π * id t) ≠ 0)
    exact h.congr_deriv (by simp only [id, mul_one])
  have h3 := h1.exp.div h2 hs.ne'
  have hsq : Real.sqrt (4 * t * π) ^ 2 = 4 * t * π := Real.sq_sqrt (by positivity)
  exact h3.congr_deriv (by
    unfold gkuu gk
    field_simp
    linear_combination (4 * t) * hsq)

lemma continuousOn_gk : ContinuousOn (fun p : ℝ × ℝ => gk p.1 p.2) (Ioi 0 ×ˢ univ) := by
  intro p hp
  have ht : 0 < p.1 := hp.1
  have hs : 0 < Real.sqrt (4 * π * p.1) := sqrt4pit_pos ht
  unfold gk
  refine ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.div ?_ ?_ hs.ne'
  · refine Real.continuous_exp.continuousAt.comp ?_
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
  · fun_prop

lemma continuousOn_gkuu : ContinuousOn (fun p : ℝ × ℝ => gkuu p.1 p.2) (Ioi 0 ×ˢ univ) := by
  intro p hp
  have ht : 0 < p.1 := hp.1
  unfold gkuu
  refine ContinuousWithinAt.mul ?_ (continuousOn_gk p hp)
  refine ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.sub (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity))
    (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity))

lemma continuousOn_gku : ContinuousOn (fun p : ℝ × ℝ => gku p.1 p.2) (Ioi 0 ×ˢ univ) := by
  intro p hp
  have ht : 0 < p.1 := hp.1
  unfold gku
  refine ContinuousWithinAt.mul ?_ (continuousOn_gk p hp)
  refine ContinuousAt.continuousWithinAt ?_
  exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)).neg

/-! ### The kernel K -/

lemma K_zero (t y : ℝ) : K t y 0 = 0 := by
  unfold K gk; rw [zero_sub, zero_add, neg_sq]; ring

lemma gk_add_eq {t : ℝ} (x y : ℝ) :
    gk t (x + y) = gk t (x - y) * Real.exp (-(x * y) / t) := by
  unfold gk
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  congr 2
  by_cases ht : t = 0
  · simp [ht]
  field_simp
  ring

lemma K_nonneg {t y x : ℝ} (ht : 0 < t) (hy : 0 ≤ y) (hx : 0 ≤ x) : 0 ≤ K t y x := by
  unfold K
  rw [gk_add_eq x y]
  have h1 : Real.exp (-(x * y) / t) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div]
    have : 0 ≤ x * y / t := by positivity
    linarith
  have := gk_pos ht (x - y)
  nlinarith

lemma K_le_gk {t y x : ℝ} (ht : 0 < t) : K t y x ≤ gk t (x - y) := by
  unfold K; linarith [gk_pos ht (x + y)]

lemma K_le_one {t y x : ℝ} (ht : 0 < t) : K t y x ≤ 1 / Real.sqrt (4 * π * t) :=
  (K_le_gk ht).trans (gk_le ht _)

lemma K_le_lin {t y x : ℝ} (ht : 0 < t) (hy : 0 ≤ y) (hx : 0 ≤ x) :
    K t y x ≤ x * y / t * (1 / Real.sqrt (4 * π * t)) := by
  unfold K
  rw [gk_add_eq x y]
  have h1 : 1 - Real.exp (-(x * y) / t) ≤ x * y / t := by
    have := Real.add_one_le_exp (-(x * y) / t)
    rw [neg_div] at this ⊢; linarith
  have h2 := gk_pos ht (x - y)
  have h3 := gk_le ht (x - y)
  have h4 : 0 ≤ x * y / t := by positivity
  calc gk t (x - y) - gk t (x - y) * Real.exp (-(x * y) / t)
      = gk t (x - y) * (1 - Real.exp (-(x * y) / t)) := by ring
    _ ≤ gk t (x - y) * (x * y / t) := mul_le_mul_of_nonneg_left h1 h2.le
    _ ≤ (1 / Real.sqrt (4 * π * t)) * (x * y / t) := mul_le_mul_of_nonneg_right h3 h4
    _ = _ := by ring

lemma hasDerivAt_K_x {t : ℝ} (ht : 0 < t) (y x : ℝ) : HasDerivAt (K t y) (Kx t y x) x := by
  have h1 := (hasDerivAt_gk_u ht (x - y)).comp x ((hasDerivAt_id x).sub_const y)
  have h2 := (hasDerivAt_gk_u ht (x + y)).comp x ((hasDerivAt_id x).add_const y)
  exact (h1.sub h2).congr_deriv (by simp [Kx])

lemma hasDerivAt_Kx_x {t : ℝ} (ht : 0 < t) (y x : ℝ) : HasDerivAt (Kx t y) (Kxx t y x) x := by
  have h1 := (hasDerivAt_gku_u ht (x - y)).comp x ((hasDerivAt_id x).sub_const y)
  have h2 := (hasDerivAt_gku_u ht (x + y)).comp x ((hasDerivAt_id x).add_const y)
  exact (h1.sub h2).congr_deriv (by simp [Kxx])

lemma hasDerivAt_K_t {t : ℝ} (ht : 0 < t) (y x : ℝ) :
    HasDerivAt (fun τ => K τ y x) (Kxx t y x) t :=
  (hasDerivAt_gk_t ht (x - y)).sub (hasDerivAt_gk_t ht (x + y))

lemma continuousOn_K (y : ℝ) : ContinuousOn (fun p : ℝ × ℝ => K p.1 y p.2) (Ioi 0 ×ˢ univ) := by
  have hm : MapsTo (fun p : ℝ × ℝ => (p.1, p.2 - y)) (Ioi 0 ×ˢ univ) (Ioi 0 ×ˢ univ) :=
    fun p hp => ⟨hp.1, trivial⟩
  have hp : MapsTo (fun p : ℝ × ℝ => (p.1, p.2 + y)) (Ioi 0 ×ˢ univ) (Ioi 0 ×ˢ univ) :=
    fun p hp => ⟨hp.1, trivial⟩
  have c1 : ContinuousOn (fun p : ℝ × ℝ => gk p.1 (p.2 - y)) (Ioi 0 ×ˢ univ) :=
    continuousOn_gk.comp (f := fun p : ℝ × ℝ => (p.1, p.2 - y)) (by fun_prop) hm
  have c2 : ContinuousOn (fun p : ℝ × ℝ => gk p.1 (p.2 + y)) (Ioi 0 ×ˢ univ) :=
    continuousOn_gk.comp (f := fun p : ℝ × ℝ => (p.1, p.2 + y)) (by fun_prop) hp
  exact c1.sub c2

lemma continuousOn_Kxx (y : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => Kxx p.1 y p.2) (Ioi 0 ×ˢ univ) := by
  have hm : MapsTo (fun p : ℝ × ℝ => (p.1, p.2 - y)) (Ioi 0 ×ˢ univ) (Ioi 0 ×ˢ univ) :=
    fun p hp => ⟨hp.1, trivial⟩
  have hp : MapsTo (fun p : ℝ × ℝ => (p.1, p.2 + y)) (Ioi 0 ×ˢ univ) (Ioi 0 ×ˢ univ) :=
    fun p hp => ⟨hp.1, trivial⟩
  have c1 : ContinuousOn (fun p : ℝ × ℝ => gkuu p.1 (p.2 - y)) (Ioi 0 ×ˢ univ) :=
    continuousOn_gkuu.comp (f := fun p : ℝ × ℝ => (p.1, p.2 - y)) (by fun_prop) hm
  have c2 : ContinuousOn (fun p : ℝ × ℝ => gkuu p.1 (p.2 + y)) (Ioi 0 ×ˢ univ) :=
    continuousOn_gkuu.comp (f := fun p : ℝ × ℝ => (p.1, p.2 + y)) (by fun_prop) hp
  exact c1.sub c2

lemma continuousOn_Kx (y : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => Kx p.1 y p.2) (Ioi 0 ×ˢ univ) := by
  have hm : MapsTo (fun p : ℝ × ℝ => (p.1, p.2 - y)) (Ioi 0 ×ˢ univ) (Ioi 0 ×ˢ univ) :=
    fun p hp => ⟨hp.1, trivial⟩
  have hp : MapsTo (fun p : ℝ × ℝ => (p.1, p.2 + y)) (Ioi 0 ×ˢ univ) (Ioi 0 ×ˢ univ) :=
    fun p hp => ⟨hp.1, trivial⟩
  have c1 : ContinuousOn (fun p : ℝ × ℝ => gku p.1 (p.2 - y)) (Ioi 0 ×ˢ univ) :=
    continuousOn_gku.comp (f := fun p : ℝ × ℝ => (p.1, p.2 - y)) (by fun_prop) hm
  have c2 : ContinuousOn (fun p : ℝ × ℝ => gku p.1 (p.2 + y)) (Ioi 0 ×ˢ univ) :=
    continuousOn_gku.comp (f := fun p : ℝ × ℝ => (p.1, p.2 + y)) (by fun_prop) hp
  exact c1.sub c2

/-- Boundary-term bound: for R ≥ y ≥ 0, |K(t,y,R)| ≤ g(t,R-y). -/
lemma abs_K_le {t y R : ℝ} (ht : 0 < t) (hy : 0 ≤ y) (hR : 0 ≤ R) :
    |K t y R| ≤ gk t (R - y) := by
  rw [abs_of_nonneg (K_nonneg ht hy hR)]; exact K_le_gk ht

lemma abs_Kx_le {t y R : ℝ} (ht : 0 < t) (hy : 0 ≤ y) (hR : y ≤ R) :
    |Kx t y R| ≤ (R + y) / t * gk t (R - y) := by
  unfold Kx gku
  have hg1 := gk_pos ht (R - y)
  have hg2 := gk_pos ht (R + y)
  have hle : gk t (R + y) ≤ gk t (R - y) := by
    rw [gk_add_eq R y]
    have : Real.exp (-(R * y) / t) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_div]
      have : 0 ≤ R * y / t := by have : 0 ≤ R := hy.trans hR; positivity
      linarith
    nlinarith
  have hRy1 : 0 ≤ (R - y) / (2 * t) := div_nonneg (by linarith) (by positivity)
  have hRy2 : 0 ≤ (R + y) / (2 * t) := div_nonneg (by linarith) (by positivity)
  have e1 : |-((R - y) / (2 * t)) * gk t (R - y)| = (R - y) / (2 * t) * gk t (R - y) := by
    rw [abs_mul, abs_neg, abs_of_nonneg hRy1, abs_of_pos hg1]
  have e2 : |-((R + y) / (2 * t)) * gk t (R + y)| = (R + y) / (2 * t) * gk t (R + y) := by
    rw [abs_mul, abs_neg, abs_of_nonneg hRy2, abs_of_pos hg2]
  calc |-((R - y) / (2 * t)) * gk t (R - y) - -((R + y) / (2 * t)) * gk t (R + y)|
      ≤ |-((R - y) / (2 * t)) * gk t (R - y)| + |-((R + y) / (2 * t)) * gk t (R + y)| :=
        abs_sub _ _
    _ = (R - y) / (2 * t) * gk t (R - y) + (R + y) / (2 * t) * gk t (R + y) := by rw [e1, e2]
    _ ≤ (R + y) / (2 * t) * gk t (R - y) + (R + y) / (2 * t) * gk t (R - y) := by
        have h1 : (R - y) / (2 * t) ≤ (R + y) / (2 * t) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        nlinarith
    _ = (R + y) / t * gk t (R - y) := by field_simp; ring

/-! ### Integrability -/

lemma integrable_gk {t : ℝ} (ht : 0 < t) (y : ℝ) : Integrable (fun x => gk t (x - y)) := by
  have h := (integrable_exp_neg_mul_sq (show 0 < 1 / (4 * t) by positivity)).comp_sub_right y
  refine (h.div_const (Real.sqrt (4 * π * t))).congr (Eventually.of_forall fun x => ?_)
  simp only [gk]
  congr 2
  field_simp

lemma integrable_abs_mul_gk {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Integrable (fun x => |x - y| * gk t (x - y)) := by
  have h := ((integrable_mul_exp_neg_mul_sq (show 0 < 1 / (4 * t) by positivity)).norm).comp_sub_right y
  refine (h.div_const (Real.sqrt (4 * π * t))).congr (Eventually.of_forall fun x => ?_)
  simp only [gk, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [mul_div_assoc]
  congr 3
  field_simp

/-- If |f x| ≤ C(1+x) on x ≥ 0 then K(t,y,·) f is integrable on (0, ∞). -/
lemma integrableOn_K_mul {t y C : ℝ} (ht : 0 < t) (hy : 0 ≤ y) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hfb : ∀ x ≥ 0, |f x| ≤ C * (1 + x)) :
    IntegrableOn (fun x => K t y x * f x) (Ioi 0) := by
  have hb : Integrable (fun x => |C| * ((1 + y) * gk t (x - y) + |x - y| * gk t (x - y))) :=
    (((integrable_gk ht y).const_mul (1 + y)).add (integrable_abs_mul_gk ht y)).const_mul |C|
  refine Integrable.mono' hb.integrableOn ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have hK : ContinuousOn (fun x => K t y x) (Ioi 0) := by
      have := (continuousOn_K y).comp (Continuous.continuousOn (s := Ioi (0:ℝ))
        (continuous_const.prodMk continuous_id)) (fun x _ => ⟨ht, trivial⟩)
      exact this
    exact hK.mul (hf.mono Ioi_subset_Ici_self)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 ≤ x := le_of_lt hx
    have hK0 := K_nonneg ht hy hx0
    have hKle := K_le_gk (y := y) (x := x) ht
    have hg := gk_pos ht (x - y)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK0]
    have h1 : |f x| ≤ |C| * (1 + x) := (hfb x hx0).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith))
    have h2 : 1 + x ≤ (1 + y) + |x - y| := by linarith [le_abs_self (x - y)]
    calc K t y x * |f x| ≤ gk t (x - y) * (|C| * (1 + x)) :=
          mul_le_mul hKle h1 (abs_nonneg _) hg.le
      _ ≤ gk t (x - y) * (|C| * ((1 + y) + |x - y|)) := by
          apply mul_le_mul_of_nonneg_left _ hg.le
          exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = |C| * ((1 + y) * gk t (x - y) + |x - y| * gk t (x - y)) := by ring

end GrowingHost.SatLiou
