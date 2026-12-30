/-
  GrowingHost/SatEstInterp.lean

  Elementary interpolation lemmas for functions of two real variables (r, t), t ≥ T₀:
  from
    ∂_r u = p, ∂_r p = q, ∂_t u = w,   |p| ≤ M_p, |q| ≤ M_q, |w| ≤ M_w   (t ≥ T₀),
  and a uniform spatial modulus of continuity of q, we get uniform moduli of continuity of
  u, p, q jointly in (r, t):
  * u is Lipschitz in r (M_p) and in t (M_w);
  * p is Lipschitz in r (M_q); its time modulus comes from
      |p(r,t) - (u(r+h,t) - u(r,t))/h| ≤ M_q h          (`taylor1`);
  * q has the given spatial modulus; its time modulus comes from
      |q(r,t) - (p(r+h,t) - p(r,t))/h| ≤ ω_q(h)          (`taylor2`).
  Also: closure of "bounded and uniformly continuous on [R₀,∞) × [T₀,∞)" under +, -, ×,
  and the coefficient 1/r for R₀ > 0.

  Zero `sorry`, zero `axiom`.
-/
import Mathlib

open Real Set Filter Topology

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatEst

/-- Mean value inequality on a convex set of ℝ. -/
lemma mvt {f f' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s) (hf : ∀ x ∈ s, HasDerivAt f (f' x) x)
    {C : ℝ} (hb : ∀ x ∈ s, |f' x| ≤ C) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    |f y - f x| ≤ C * |y - x| := by
  have := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f')
    (fun z hz => (hf z hz).hasDerivWithinAt) (fun z hz => by rw [Real.norm_eq_abs]; exact hb z hz)
    hx hy
  simpa only [Real.norm_eq_abs] using this

/-- First-order Taylor bound with a bound on the second derivative. -/
lemma taylor1 {u p q : ℝ → ℝ} (hup : ∀ r, HasDerivAt u (p r) r) (hpq : ∀ r, HasDerivAt p (q r) r)
    {Mq : ℝ} (hq : ∀ r, |q r| ≤ Mq) (r h : ℝ) :
    |u (r + h) - u r - h * p r| ≤ Mq * h ^ 2 := by
  have hMq : 0 ≤ Mq := (abs_nonneg _).trans (hq 0)
  have hg : ∀ z ∈ uIcc r (r + h), HasDerivAt (fun z => u z - z * p r) (p z - p r) z := by
    intro z _
    exact ((hup z).sub ((hasDerivAt_id' z).mul_const (p r))).congr_deriv (by ring)
  have hb : ∀ z ∈ uIcc r (r + h), |p z - p r| ≤ Mq * |h| := by
    intro z hz
    have h1 := mvt convex_univ (fun z _ => hpq z) (fun z _ => hq z) (mem_univ r) (mem_univ z)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hMq)
    rcases le_total r (r + h) with hh | hh
    · rw [uIcc_of_le hh] at hz
      rw [abs_of_nonneg (by linarith [hz.1]), abs_of_nonneg (by linarith)]; linarith [hz.2]
    · rw [uIcc_of_ge hh] at hz
      rw [abs_of_nonpos (by linarith [hz.2]), abs_of_nonpos (by linarith)]; linarith [hz.1]
  have := mvt (convex_uIcc r (r + h)) hg hb left_mem_uIcc right_mem_uIcc
  have e : u (r + h) - (r + h) * p r - (u r - r * p r) = u (r + h) - u r - h * p r := by ring
  rw [e, add_sub_cancel_left] at this
  calc _ ≤ Mq * |h| * |h| := this
    _ = Mq * h ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- First-order Taylor bound with a modulus of continuity of the derivative. -/
lemma taylor2 {p q : ℝ → ℝ} (hpq : ∀ r, HasDerivAt p (q r) r) {r h ε : ℝ}
    (hq : ∀ z ∈ uIcc r (r + h), |q z - q r| ≤ ε) :
    |p (r + h) - p r - h * q r| ≤ ε * |h| := by
  have hg : ∀ z ∈ uIcc r (r + h), HasDerivAt (fun z => p z - z * q r) (q z - q r) z := by
    intro z _
    exact ((hpq z).sub ((hasDerivAt_id' z).mul_const (q r))).congr_deriv (by ring)
  have := mvt (convex_uIcc r (r + h)) hg hq left_mem_uIcc right_mem_uIcc
  have e : p (r + h) - (r + h) * q r - (p r - r * q r) = p (r + h) - p r - h * q r := by ring
  rwa [e, add_sub_cancel_left] at this

section Interp

variable {u p q w : ℝ → ℝ → ℝ} {T0 Mp Mq Mw : ℝ}
  (hup : ∀ r, ∀ t ≥ T0, HasDerivAt (fun r => u r t) (p r t) r)
  (hpq : ∀ r, ∀ t ≥ T0, HasDerivAt (fun r => p r t) (q r t) r)
  (huw : ∀ r, ∀ t ≥ T0, HasDerivAt (fun τ => u r τ) (w r t) t)
  (hp : ∀ r, ∀ t ≥ T0, |p r t| ≤ Mp) (hq : ∀ r, ∀ t ≥ T0, |q r t| ≤ Mq)
  (hw : ∀ r, ∀ t ≥ T0, |w r t| ≤ Mw)

include huw hw in
lemma u_time_lip (r : ℝ) {t t' : ℝ} (ht : T0 ≤ t) (ht' : T0 ≤ t') :
    |u r t - u r t'| ≤ Mw * |t - t'| :=
  mvt (convex_Ici T0) (fun τ hτ => huw r τ hτ) (fun τ hτ => hw r τ hτ) ht' ht

include hup hp in
lemma u_space_lip {r r' t : ℝ} (ht : T0 ≤ t) : |u r t - u r' t| ≤ Mp * |r - r'| :=
  mvt convex_univ (fun z _ => hup z t ht) (fun z _ => hp z t ht) (mem_univ r') (mem_univ r)

include hpq hq in
lemma p_space_lip {r r' t : ℝ} (ht : T0 ≤ t) : |p r t - p r' t| ≤ Mq * |r - r'| :=
  mvt convex_univ (fun z _ => hpq z t ht) (fun z _ => hq z t ht) (mem_univ r') (mem_univ r)

include hup hpq huw hq hw in
/-- Time modulus of p. -/
lemma p_time_mod :
    ∀ ε > 0, ∃ δ > 0, ∀ r t t', T0 ≤ t → T0 ≤ t' → |t - t'| < δ → |p r t - p r t'| < ε := by
  intro ε hε
  have hMq : 0 ≤ Mq := (abs_nonneg _).trans (hq 0 T0 le_rfl)
  have hMw : 0 ≤ Mw := (abs_nonneg _).trans (hw 0 T0 le_rfl)
  set h := ε / (4 * (Mq + 1)) with hh
  have hh0 : 0 < h := by positivity
  refine ⟨ε * h / (4 * (Mw + 1)), by positivity, fun r t t' ht ht' htt => ?_⟩
  have e1 := taylor1 (fun z => hup z t ht) (fun z => hpq z t ht) (fun z => hq z t ht) r h
  have e2 := taylor1 (fun z => hup z t' ht') (fun z => hpq z t' ht') (fun z => hq z t' ht') r h
  have l1 := u_time_lip huw hw (r + h) ht ht'
  have l2 := u_time_lip huw hw r ht ht'
  have key : h * |p r t - p r t'| ≤ 2 * Mw * |t - t'| + 2 * Mq * h ^ 2 := by
    rw [← abs_of_pos hh0, ← abs_mul, abs_of_pos hh0]
    have e : h * (p r t - p r t') = (u (r + h) t - u (r + h) t') - (u r t - u r t') -
        (u (r + h) t - u r t - h * p r t) + (u (r + h) t' - u r t' - h * p r t') := by ring
    rw [e]
    calc _ ≤ |u (r + h) t - u (r + h) t'| + |u r t - u r t'| +
          |u (r + h) t - u r t - h * p r t| + |u (r + h) t' - u r t' - h * p r t'| := by
          refine (abs_add_le _ _).trans ?_
          refine add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _)) le_rfl)) le_rfl
      _ ≤ Mw * |t - t'| + Mw * |t - t'| + Mq * h ^ 2 + Mq * h ^ 2 := by gcongr
      _ = _ := by ring
  have hlt : 2 * Mw * |t - t'| < ε * h / 2 := by
    calc 2 * Mw * |t - t'| ≤ 2 * Mw * (ε * h / (4 * (Mw + 1))) := by gcongr
      _ < ε * h / 2 := by
          rw [show 2 * Mw * (ε * h / (4 * (Mw + 1))) = ε * h / 2 * (Mw / (Mw + 1)) by
            field_simp; ring]
          have : Mw / (Mw + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
          have : 0 < ε * h / 2 := by positivity
          nlinarith
  have hle : 2 * Mq * h ^ 2 ≤ ε * h / 2 := by
    have : 2 * Mq * h ≤ ε / 2 := by
      rw [hh, show 2 * Mq * (ε / (4 * (Mq + 1))) = ε / 2 * (Mq / (Mq + 1)) by field_simp; ring]
      have : Mq / (Mq + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have : 0 < ε / 2 := by positivity
      nlinarith
    nlinarith
  have : h * |p r t - p r t'| < h * ε := by linarith
  exact lt_of_mul_lt_mul_left this hh0.le

include hup hpq huw hq hw in
/-- Time modulus of q, from its spatial modulus. -/
lemma q_time_mod
    (hqmod : ∀ ε > 0, ∃ δ > 0, ∀ r r' t, T0 ≤ t → |r - r'| < δ → |q r t - q r' t| < ε) :
    ∀ ε > 0, ∃ δ > 0, ∀ r t t', T0 ≤ t → T0 ≤ t' → |t - t'| < δ → |q r t - q r t'| < ε := by
  intro ε hε
  obtain ⟨δq, hδq, hδqm⟩ := hqmod (ε / 4) (by positivity)
  set h := δq / 2 with hh
  have hh0 : 0 < h := by positivity
  obtain ⟨δp, hδp, hδpm⟩ := p_time_mod hup hpq huw hq hw (ε * h / 4) (by positivity)
  refine ⟨δp, hδp, fun r t t' ht ht' htt => ?_⟩
  have hseg : ∀ τ ≥ T0, ∀ z ∈ uIcc r (r + h), |q z τ - q r τ| ≤ ε / 4 := by
    intro τ hτ z hz
    refine (hδqm z r τ hτ ?_).le
    rw [uIcc_of_le (by linarith)] at hz
    rw [abs_of_nonneg (by linarith [hz.1])]
    linarith [hz.2]
  have e1 := taylor2 (fun z => hpq z t ht) (hseg t ht)
  have e2 := taylor2 (fun z => hpq z t' ht') (hseg t' ht')
  rw [abs_of_pos hh0] at e1 e2
  have l1 := hδpm (r + h) t t' ht ht' htt
  have l2 := hδpm r t t' ht ht' htt
  have key : h * |q r t - q r t'| < h * ε := by
    rw [← abs_of_pos hh0, ← abs_mul, abs_of_pos hh0]
    have e : h * (q r t - q r t') = (p (r + h) t - p (r + h) t') - (p r t - p r t') -
        (p (r + h) t - p r t - h * q r t) + (p (r + h) t' - p r t' - h * q r t') := by ring
    rw [e]
    calc _ ≤ |p (r + h) t - p (r + h) t'| + |p r t - p r t'| +
          |p (r + h) t - p r t - h * q r t| + |p (r + h) t' - p r t' - h * q r t'| := by
          refine (abs_add_le _ _).trans ?_
          refine add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _)) le_rfl)) le_rfl
      _ < ε * h / 4 + ε * h / 4 + ε / 4 * h + ε / 4 * h := by
          have := add_lt_add l1 l2
          linarith
      _ = h * ε := by ring
  exact lt_of_mul_lt_mul_left key hh0.le

end Interp

/-! ### Bounded uniformly continuous functions on [R₀,∞) × [T₀,∞) -/

/-- Uniform continuity on [R₀,∞) × [T₀,∞). -/
def UCon (f : ℝ → ℝ → ℝ) (R0 T0 : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ r r' t t', R0 ≤ r → R0 ≤ r' → T0 ≤ t → T0 ≤ t' → |r - r'| < δ →
    |t - t'| < δ → |f r t - f r' t'| < ε

/-- Boundedness on [R₀,∞) × [T₀,∞). -/
def BddOn (f : ℝ → ℝ → ℝ) (R0 T0 : ℝ) : Prop := ∃ M, ∀ r ≥ R0, ∀ t ≥ T0, |f r t| ≤ M

lemma UCon.of_space_time {f : ℝ → ℝ → ℝ} {R0 T0 : ℝ}
    (hs : ∀ ε > 0, ∃ δ > 0, ∀ r r' t, R0 ≤ r → R0 ≤ r' → T0 ≤ t → |r - r'| < δ →
      |f r t - f r' t| < ε)
    (ht : ∀ ε > 0, ∃ δ > 0, ∀ r t t', R0 ≤ r → T0 ≤ t → T0 ≤ t' → |t - t'| < δ →
      |f r t - f r t'| < ε) : UCon f R0 T0 := by
  intro ε hε
  obtain ⟨δ1, h1, hm1⟩ := hs (ε / 2) (by positivity)
  obtain ⟨δ2, h2, hm2⟩ := ht (ε / 2) (by positivity)
  refine ⟨min δ1 δ2, lt_min h1 h2, fun r r' t t' hr hr' ht ht' hrr htt => ?_⟩
  have a1 := hm1 r r' t hr hr' ht (hrr.trans_le (min_le_left _ _))
  have a2 := hm2 r' t t' hr' ht ht' (htt.trans_le (min_le_right _ _))
  calc |f r t - f r' t'| ≤ |f r t - f r' t| + |f r' t - f r' t'| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add a1 a2
    _ = ε := by ring

lemma ucon_of_lip_space_time {f : ℝ → ℝ → ℝ} {R0 T0 : ℝ} {A : ℝ}
    (hs : ∀ r r' t, R0 ≤ r → R0 ≤ r' → T0 ≤ t → |f r t - f r' t| ≤ A * |r - r'|)
    (ht : ∀ ε > 0, ∃ δ > 0, ∀ r t t', R0 ≤ r → T0 ≤ t → T0 ≤ t' → |t - t'| < δ →
      |f r t - f r t'| < ε) : UCon f R0 T0 := by
  refine UCon.of_space_time (fun ε hε => ?_) ht
  refine ⟨ε / (|A| + 1), by positivity, fun r r' t hr hr' ht hrr => ?_⟩
  calc |f r t - f r' t| ≤ A * |r - r'| := hs r r' t hr hr' ht
    _ ≤ |A| * |r - r'| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
    _ ≤ |A| * (ε / (|A| + 1)) := by gcongr
    _ < ε := by
        rw [show |A| * (ε / (|A| + 1)) = ε * (|A| / (|A| + 1)) by field_simp]
        have : |A| / (|A| + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
        nlinarith

lemma UCon.add {f g : ℝ → ℝ → ℝ} {R0 T0 : ℝ} (hf : UCon f R0 T0) (hg : UCon g R0 T0) :
    UCon (fun r t => f r t + g r t) R0 T0 := by
  intro ε hε
  obtain ⟨δ1, h1, hm1⟩ := hf (ε / 2) (by positivity)
  obtain ⟨δ2, h2, hm2⟩ := hg (ε / 2) (by positivity)
  refine ⟨min δ1 δ2, lt_min h1 h2, fun r r' t t' hr hr' ht ht' hrr htt => ?_⟩
  have a1 := hm1 r r' t t' hr hr' ht ht' (hrr.trans_le (min_le_left _ _))
    (htt.trans_le (min_le_left _ _))
  have a2 := hm2 r r' t t' hr hr' ht ht' (hrr.trans_le (min_le_right _ _))
    (htt.trans_le (min_le_right _ _))
  calc |f r t + g r t - (f r' t' + g r' t')| = |(f r t - f r' t') + (g r t - g r' t')| := by
        ring_nf
    _ ≤ |f r t - f r' t'| + |g r t - g r' t'| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add a1 a2
    _ = ε := by ring

lemma UCon.neg {f : ℝ → ℝ → ℝ} {R0 T0 : ℝ} (hf : UCon f R0 T0) :
    UCon (fun r t => -f r t) R0 T0 := by
  intro ε hε
  obtain ⟨δ, h, hm⟩ := hf ε hε
  refine ⟨δ, h, fun r r' t t' hr hr' ht ht' hrr htt => ?_⟩
  rw [show -f r t - -f r' t' = -(f r t - f r' t') by ring, abs_neg]
  exact hm r r' t t' hr hr' ht ht' hrr htt

lemma UCon.sub {f g : ℝ → ℝ → ℝ} {R0 T0 : ℝ} (hf : UCon f R0 T0) (hg : UCon g R0 T0) :
    UCon (fun r t => f r t - g r t) R0 T0 := by
  have := hf.add hg.neg
  simpa only [sub_eq_add_neg] using this

lemma UCon.mul {f g : ℝ → ℝ → ℝ} {R0 T0 : ℝ} (hf : UCon f R0 T0) (hg : UCon g R0 T0)
    (hfb : BddOn f R0 T0) (hgb : BddOn g R0 T0) :
    UCon (fun r t => f r t * g r t) R0 T0 := by
  obtain ⟨Mf, hMf⟩ := hfb
  obtain ⟨Mg, hMg⟩ := hgb
  intro ε hε
  set A := |Mf| + |Mg| + 1 with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨δ1, h1, hm1⟩ := hf (ε / (2 * A)) (by positivity)
  obtain ⟨δ2, h2, hm2⟩ := hg (ε / (2 * A)) (by positivity)
  refine ⟨min δ1 δ2, lt_min h1 h2, fun r r' t t' hr hr' ht ht' hrr htt => ?_⟩
  have a1 := hm1 r r' t t' hr hr' ht ht' (hrr.trans_le (min_le_left _ _))
    (htt.trans_le (min_le_left _ _))
  have a2 := hm2 r r' t t' hr hr' ht ht' (hrr.trans_le (min_le_right _ _))
    (htt.trans_le (min_le_right _ _))
  have bf : |f r t| ≤ A := (hMf r hr t ht).trans (by rw [hA]; linarith [le_abs_self Mf, abs_nonneg Mg])
  have bg : |g r' t'| ≤ A :=
    (hMg r' hr' t' ht').trans (by rw [hA]; linarith [le_abs_self Mg, abs_nonneg Mf])
  calc |f r t * g r t - f r' t' * g r' t'| =
        |f r t * (g r t - g r' t') + g r' t' * (f r t - f r' t')| := by ring_nf
    _ ≤ |f r t| * |g r t - g r' t'| + |g r' t'| * |f r t - f r' t'| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ A * |g r t - g r' t'| + A * |f r t - f r' t'| := by gcongr
    _ < A * (ε / (2 * A)) + A * (ε / (2 * A)) := by gcongr
    _ = ε := by field_simp; ring

lemma BddOn.add {f g : ℝ → ℝ → ℝ} {R0 T0 : ℝ} (hf : BddOn f R0 T0) (hg : BddOn g R0 T0) :
    BddOn (fun r t => f r t + g r t) R0 T0 := by
  obtain ⟨Mf, hMf⟩ := hf; obtain ⟨Mg, hMg⟩ := hg
  exact ⟨Mf + Mg, fun r hr t ht => (abs_add_le _ _).trans (add_le_add (hMf r hr t ht) (hMg r hr t ht))⟩

lemma BddOn.sub {f g : ℝ → ℝ → ℝ} {R0 T0 : ℝ} (hf : BddOn f R0 T0) (hg : BddOn g R0 T0) :
    BddOn (fun r t => f r t - g r t) R0 T0 := by
  obtain ⟨Mf, hMf⟩ := hf; obtain ⟨Mg, hMg⟩ := hg
  exact ⟨Mf + Mg, fun r hr t ht => (abs_sub _ _).trans (add_le_add (hMf r hr t ht) (hMg r hr t ht))⟩

lemma BddOn.mul {f g : ℝ → ℝ → ℝ} {R0 T0 : ℝ} (hf : BddOn f R0 T0) (hg : BddOn g R0 T0) :
    BddOn (fun r t => f r t * g r t) R0 T0 := by
  obtain ⟨Mf, hMf⟩ := hf; obtain ⟨Mg, hMg⟩ := hg
  refine ⟨|Mf| * |Mg|, fun r hr t ht => ?_⟩
  rw [abs_mul]
  exact mul_le_mul ((hMf r hr t ht).trans (le_abs_self _)) ((hMg r hr t ht).trans (le_abs_self _))
    (abs_nonneg _) (abs_nonneg _)

/-- The coefficient c / r on r ≥ R₀ > 0. -/
lemma ucon_div_r (c : ℝ) {R0 T0 : ℝ} (hR0 : 0 < R0) : UCon (fun r _ => c / r) R0 T0 := by
  refine ucon_of_lip_space_time (A := |c| / R0 ^ 2) (fun r r' t hr hr' _ => ?_)
    (fun ε hε => ⟨1, one_pos, fun r t t' _ _ _ _ => by simpa using hε⟩)
  have hr0 : 0 < r := hR0.trans_le hr
  have hr0' : 0 < r' := hR0.trans_le hr'
  rw [div_sub_div _ _ hr0.ne' hr0'.ne', abs_div, abs_of_pos (mul_pos hr0 hr0'),
    show c * r' - r * c = c * (r' - r) by ring, abs_mul, abs_sub_comm r' r]
  rw [div_le_iff₀ (mul_pos hr0 hr0')]
  have : R0 ^ 2 ≤ r * r' := by nlinarith
  calc |c| * |r - r'| = |c| / R0 ^ 2 * |r - r'| * R0 ^ 2 := by field_simp
    _ ≤ |c| / R0 ^ 2 * |r - r'| * (r * r') := by gcongr

lemma bdd_div_r (c : ℝ) {R0 T0 : ℝ} (hR0 : 0 < R0) : BddOn (fun r _ => c / r) R0 T0 := by
  refine ⟨|c| / R0, fun r hr t _ => ?_⟩
  have hr0 : 0 < r := hR0.trans_le hr
  rw [abs_div, abs_of_pos hr0]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hR0 hr

end GrowingHost.SatEst
