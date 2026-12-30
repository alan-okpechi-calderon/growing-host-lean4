/-
  GrowingHost/SpreadLower.lean

  Lower-bound stages for rev3 Theorem (unbdd-spread)(c).

  Stage 1 (`phase1`): a tilted bump of width R = M/λ, started at t = 0 inside [0, y_*] where
  û₀ ≥ η₀ and moved with Y(t) = Y₀ + 2λ s(t), is a sub-solution of the linear minorant
  ∂_t w = g⁻² Δ w + (1 - dγ - M₁) w; it gives the Gaussian-type lower bound
      û(Y₀ + 2λ s(t), t) ≥ η₀ e^{-M} exp(G_d(t) - M₁ t - Λ(λ) s(t)).
  Stage 2 (`phase2`): on a fixed window [y_c - 1, y_c + 1] a stationary bump times the solution
  A(t) = e^{H(t)} / (1/A₁ + ∫_{t₁}^t e^{H}) of the Bernoulli ODE A' = H' A - A², with
  H(t) = G_d(t) - G_d(t₁) - μ₂ (s(t) - s(t₁)), is a sub-solution of the full equation
  (the paper's Dirichlet-ball Bernoulli lift, eq. after tex:1131).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SpreadBump
import GrowingHost.SpreadUpper

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.Spread

variable (L : GrowthLaw)

lemma mono_Ici {f f' : ℝ → ℝ} {a : ℝ} (hc : ContinuousOn f (Ici a))
    (hd : ∀ t > a, HasDerivAt f (f' t) t) (hnn : ∀ t > a, 0 ≤ f' t) : MonotoneOn f (Ici a) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici a) hc
  · intro t ht
    rw [interior_Ici] at ht
    exact (hd t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    rw [(hd t ht).deriv]
    exact hnn t ht

lemma Gd_le_self (d : ℕ) {t : ℝ} (ht : 0 ≤ t) : L.Gd d t ≤ t := by
  unfold GrowthLaw.Gd
  have := Real.log_nonneg (L.one_le_g ht)
  have : 0 ≤ (d : ℝ) * Real.log (L.g t) := mul_nonneg (Nat.cast_nonneg d) this
  linarith

lemma rate_le_one (d : ℕ) {t : ℝ} (ht : 0 ≤ t) : 1 - (d : ℝ) * L.gamma t ≤ 1 := by
  have := mul_nonneg (Nat.cast_nonneg d) (L.gamma_nonneg ht)
  linarith

/-! ### Stage 1: the moving tilted bump -/

/-- Λ(λ) = λ² + β₀ λ + (3/8)(5/(M/λ) + β₀)². -/
def Lam1 (β0 M lam : ℝ) : ℝ := lam ^ 2 + β0 * lam + (3 / 8) * (5 / (M / lam) + β0) ^ 2

theorem phase1 (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    (init : CompactInitData (fun y => sol.uHat y 0))
    {M M1 lam : ℝ} (hM : 0 < M) (hM1 : 1 ≤ M1) (hu : ∀ y ≥ 0, ∀ t ≥ 0, sol.uHat y t ≤ M1)
    (hlam : 2 * M / (init.yStar / 2) ≤ lam) :
    ∀ t > 0, init.η0 * Real.exp (-M) *
        Real.exp (L.Gd d t - M1 * t - Lam1 (((d : ℝ) - 1) / (init.yStar / 2 / 2)) M lam * L.s t) ≤
      sol.uHat (init.yStar / 2 + 2 * lam * L.s t) t := by
  set Y0 := init.yStar / 2 with hY0
  set β0 := ((d : ℝ) - 1) / (Y0 / 2) with hβ0
  set Λ := Lam1 β0 M lam with hΛ
  set A0 := init.η0 * Real.exp (-M) with hA0
  have hY0pos : 0 < Y0 := by have := init.hyStar; rw [hY0]; linarith
  have hlampos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  set R := M / lam with hR
  have hRpos : 0 < R := div_pos hM hlampos
  have hRle : R ≤ Y0 / 2 := by
    rw [hR, div_le_iff₀ hlampos]
    rw [div_le_iff₀ hY0pos] at hlam
    nlinarith
  have hΛnn : 0 ≤ Λ := by
    rw [hΛ, Lam1]
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have : 0 ≤ β0 := div_nonneg hd1 (by positivity)
    positivity
  set A : ℝ → ℝ := fun t => A0 * Real.exp (L.Gd d t - M1 * t - Λ * L.s t) with hAdef
  set A' : ℝ → ℝ := fun t =>
    A t * ((1 - (d : ℝ) * L.gamma t) - M1 - Λ * (L.g t)⁻¹ ^ 2) with hA'def
  have hA0pos : 0 < A0 := mul_pos init.hη0 (Real.exp_pos _)
  have hAc : ContinuousOn A (Ici 0) := by
    refine continuousOn_const.mul (continuous_exp.comp_continuousOn ?_)
    exact ((BernoulliComp.Gd_contOn L d).sub (continuousOn_const.mul continuousOn_id)).sub
      (continuousOn_const.mul (BernoulliComp.s_contOn L))
  have hAd : ∀ t > 0, HasDerivAt A (A' t) t := by
    intro t ht
    have h1 := L.hasDerivAt_Gd d ht.le
    have h2 := L.hasDerivAt_s ht
    have h3 := ((h1.sub ((hasDerivAt_id t).const_mul M1)).sub (h2.const_mul Λ)).exp.const_mul A0
    refine h3.congr_deriv ?_
    simp only [hA'def, hAdef, Pi.sub_apply, id]; ring
  have hA'c : ContinuousOn A' (Ioi 0) := by
    refine (hAc.mono Ioi_subset_Ici_self).mul ?_
    refine ((continuousOn_const.sub (continuousOn_const.mul
      ((BernoulliComp.gamma_contOn L).mono Ioi_subset_Ici_self))).sub continuousOn_const).sub
      (continuousOn_const.mul ((BernoulliComp.diff_contOn L).mono Ioi_subset_Ici_self))
  have hAnn : ∀ t ≥ 0, 0 ≤ A t := fun t _ => by positivity
  have hAB : ∀ t > 0, A t ≤ A0 := by
    intro t ht
    simp only [hAdef]
    have h1 := Gd_le_self L d ht.le
    have h2 := L.s_nonneg ht.le
    have : L.Gd d t - M1 * t - Λ * L.s t ≤ 0 := by nlinarith
    calc A0 * Real.exp (L.Gd d t - M1 * t - Λ * L.s t) ≤ A0 * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr this) hA0pos.le
      _ = A0 := mul_one _
  have hβ0' : ((d : ℝ) - 1) / (Y0 - R) ≤ β0 := by
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    exact div_le_div_of_nonneg_left hd1 (by positivity) (by linarith)
  have key := bump_le_sol L d hd sol le_rfl A A' (fun _ => M1) (lam := lam) (R := R) (Y0 := Y0)
    (β0 := β0) (AB := A0) hlampos.le hRpos (by linarith) hβ0' hAc hA'c hAd hAnn hAB
    (fun y hy t ht _ => hu y hy.le t ht.le) ?_ ?_
  · intro t ht
    have := key (cen L lam Y0 t) (by unfold cen; have := L.s_nonneg ht.le; positivity) t ht
    unfold Sb at this
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one, bump_zero] at this
    simpa [cen, hAdef] using this
  · intro t _
    simp only [hA'def]
    have : A t * ((1 - (d : ℝ) * L.gamma t) - M1 - Λ * (L.g t)⁻¹ ^ 2) +
        A t * ((L.g t)⁻¹ ^ 2 * (lam ^ 2 + β0 * lam + 3 / 8 * (5 / R + β0) ^ 2) + M1 -
          (1 - (d : ℝ) * L.gamma t)) = 0 := by
      rw [hΛ, Lam1, hR]; ring
    exact this.le
  · intro y hy
    unfold Sb
    have hcen0 : cen L lam Y0 0 = Y0 := by simp [cen, L.s_zero]
    have hA00 : A 0 = A0 := by simp [hAdef, L.Gd_zero, L.s_zero]
    rw [hcen0, hA00]
    set z := y - Y0
    have hb0 := bump_nonneg R z
    rcases hb0.lt_or_eq with hb | hb
    · have hzR := abs_lt_of_bump_pos hRpos hb
      have hz := abs_lt.mp hzR
      have hyS : y ≤ init.yStar := by
        have : y < Y0 + R := by linarith [hz.2]
        rw [hY0] at this hRle; linarith
      have hη := init.lower y hy hyS
      have hE : Real.exp (-lam * z) ≤ Real.exp M := by
        apply Real.exp_le_exp.mpr
        have : -lam * z ≤ lam * R := by nlinarith [hz.1]
        calc -lam * z ≤ lam * R := this
          _ = M := by rw [hR]; field_simp
      calc A0 * Real.exp (-lam * z) * bump R z ≤ A0 * Real.exp M * 1 := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hE hA0pos.le) (bump_le_one R z) hb0
            positivity
        _ = init.η0 := by rw [hA0, mul_one, mul_assoc, ← Real.exp_add]; simp
        _ ≤ sol.uHat y 0 := hη
    · rw [← hb, mul_zero]; exact sol.nonneg y hy 0 le_rfl

/-! ### Stage 2: the Bernoulli lift on a fixed window -/

/-- H(t) = G_d(t) - G_d(t₁) - μ (s(t) - s(t₁)). -/
def Hf (d : ℕ) (μ t1 t : ℝ) : ℝ := L.Gd d t - L.Gd d t1 - μ * (L.s t - L.s t1)

/-- ∫₀ᵗ e^{H}. -/
def Pf (d : ℕ) (μ t1 t : ℝ) : ℝ := ∫ τ in (0:ℝ)..t, Real.exp (Hf L d μ t1 τ)

/-- A(t) = e^{H(t)} / (1/A₁ + ∫_{t₁}^t e^{H}). -/
def Bern (d : ℕ) (A1 μ t1 t : ℝ) : ℝ :=
  Real.exp (Hf L d μ t1 t) / (1 / A1 + (Pf L d μ t1 t - Pf L d μ t1 t1))

lemma Hf_contOn (d : ℕ) (μ t1 : ℝ) : ContinuousOn (Hf L d μ t1) (Ici 0) :=
  (((BernoulliComp.Gd_contOn L d).sub continuousOn_const)).sub
    (continuousOn_const.mul ((BernoulliComp.s_contOn L).sub continuousOn_const))

lemma Hf_hasDerivAt (d : ℕ) (μ t1 : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Hf L d μ t1) ((1 - (d : ℝ) * L.gamma t) - μ * (L.g t)⁻¹ ^ 2) t := by
  unfold Hf
  have := ((L.hasDerivAt_Gd d ht.le).sub_const (L.Gd d t1)).sub
    (((L.hasDerivAt_s ht).sub_const (L.s t1)).const_mul μ)
  exact this

lemma expHf_contOn (d : ℕ) (μ t1 : ℝ) : ContinuousOn (fun t => Real.exp (Hf L d μ t1 t)) (Ici 0) :=
  continuous_exp.comp_continuousOn (Hf_contOn L d μ t1)

lemma Pf_contOn (d : ℕ) (μ t1 : ℝ) : ContinuousOn (Pf L d μ t1) (Ici 0) :=
  BernoulliComp.primitive_continuousOn (expHf_contOn L d μ t1)

lemma Pf_hasDerivAt (d : ℕ) (μ t1 : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Pf L d μ t1) (Real.exp (Hf L d μ t1 t)) t :=
  BernoulliComp.primitive_hasDerivAt (expHf_contOn L d μ t1) ht

lemma Pf_sub_nonneg (d : ℕ) (μ : ℝ) {t1 t : ℝ} (ht1 : 0 ≤ t1) (ht : t1 ≤ t) :
    0 ≤ Pf L d μ t1 t - Pf L d μ t1 t1 := by
  have hm := mono_Ici (Pf_contOn L d μ t1) (fun t ht => Pf_hasDerivAt L d μ t1 ht)
    (fun t _ => (Real.exp_pos _).le)
  have := hm ht1 (le_trans ht1 ht) ht
  linarith

lemma Bern_den_pos (d : ℕ) {A1 : ℝ} (hA1 : 0 < A1) (μ : ℝ) {t1 t : ℝ} (ht1 : 0 ≤ t1)
    (ht : t1 ≤ t) : 0 < 1 / A1 + (Pf L d μ t1 t - Pf L d μ t1 t1) := by
  have := Pf_sub_nonneg L d μ ht1 ht
  have : 0 < 1 / A1 := by positivity
  linarith

lemma Bern_hasDerivAt (d : ℕ) {A1 : ℝ} (hA1 : 0 < A1) (μ : ℝ) {t1 t : ℝ} (ht1 : 0 ≤ t1)
    (ht : t1 < t) :
    HasDerivAt (Bern L d A1 μ t1)
      (((1 - (d : ℝ) * L.gamma t) - μ * (L.g t)⁻¹ ^ 2) * Bern L d A1 μ t1 t -
        Bern L d A1 μ t1 t ^ 2) t := by
  have ht0 : 0 < t := lt_of_le_of_lt ht1 ht
  have hD := Bern_den_pos L d hA1 μ ht1 ht.le
  have hE := (Hf_hasDerivAt L d μ t1 ht0).exp
  have hP := ((Pf_hasDerivAt L d μ t1 ht0).sub_const (Pf L d μ t1 t1)).const_add (1 / A1)
  refine (hE.div hP hD.ne').congr_deriv ?_
  unfold Bern
  field_simp

lemma Bern_contOn (d : ℕ) {A1 : ℝ} (hA1 : 0 < A1) (μ : ℝ) {t1 : ℝ} (ht1 : 0 ≤ t1) :
    ContinuousOn (Bern L d A1 μ t1) (Ici t1) := by
  have hsub : Ici t1 ⊆ Ici (0:ℝ) := Ici_subset_Ici.mpr ht1
  refine ((expHf_contOn L d μ t1).mono hsub).div
    (continuousOn_const.add (((Pf_contOn L d μ t1).mono hsub).sub continuousOn_const)) ?_
  intro t ht
  exact (Bern_den_pos L d hA1 μ ht1 ht).ne'

lemma Bern_pos (d : ℕ) {A1 : ℝ} (hA1 : 0 < A1) (μ : ℝ) {t1 t : ℝ} (ht1 : 0 ≤ t1) (ht : t1 ≤ t) :
    0 < Bern L d A1 μ t1 t :=
  div_pos (Real.exp_pos _) (Bern_den_pos L d hA1 μ ht1 ht)

/-- A(t) ≤ max(A₁, 1), since H' ≤ 1. -/
lemma Bern_le (d : ℕ) {A1 : ℝ} (hA1 : 0 < A1) {μ : ℝ} (hμ : 0 ≤ μ) {t1 t : ℝ} (ht1 : 0 ≤ t1)
    (ht : t1 ≤ t) : Bern L d A1 μ t1 t ≤ max A1 1 := by
  set m := max A1 1
  have hm1 : 1 ≤ m := le_max_right _ _
  have hmA : A1 ≤ m := le_max_left _ _
  set F : ℝ → ℝ := fun τ => m * (1 / A1 + (Pf L d μ t1 τ - Pf L d μ t1 t1)) -
    Real.exp (Hf L d μ t1 τ) with hF
  have hsub : Ici t1 ⊆ Ici (0:ℝ) := Ici_subset_Ici.mpr ht1
  have hFc : ContinuousOn F (Ici t1) :=
    (continuousOn_const.mul (continuousOn_const.add
      (((Pf_contOn L d μ t1).mono hsub).sub continuousOn_const))).sub
      ((expHf_contOn L d μ t1).mono hsub)
  have hFm := mono_Ici hFc (f' := fun τ => m * Real.exp (Hf L d μ t1 τ) -
      Real.exp (Hf L d μ t1 τ) * ((1 - (d : ℝ) * L.gamma τ) - μ * (L.g τ)⁻¹ ^ 2))
    (fun τ hτ => by
      have hτ0 : 0 < τ := lt_of_le_of_lt ht1 hτ
      have h1 := (((Pf_hasDerivAt L d μ t1 hτ0).sub_const (Pf L d μ t1 t1)).const_add
        (1 / A1)).const_mul m
      have h2 := (Hf_hasDerivAt L d μ t1 hτ0).exp
      exact (h1.sub h2).congr_deriv (by ring))
    (fun τ hτ => by
      have hτ0 : 0 < τ := lt_of_le_of_lt ht1 hτ
      have hr := rate_le_one L d hτ0.le
      have hE := Real.exp_pos (Hf L d μ t1 τ)
      have : 0 ≤ μ * (L.g τ)⁻¹ ^ 2 := by positivity
      have : (1 - (d : ℝ) * L.gamma τ) - μ * (L.g τ)⁻¹ ^ 2 ≤ m := by linarith
      nlinarith)
  have h0 : F t1 ≤ F t := hFm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have hFt1 : F t1 = m / A1 - 1 := by simp [hF, Hf]; ring
  have hFt1' : 0 ≤ F t1 := by
    rw [hFt1, sub_nonneg, le_div_iff₀ hA1]; linarith
  have hD := Bern_den_pos L d hA1 μ ht1 ht
  unfold Bern
  rw [div_le_iff₀ hD]
  simp only [hF] at h0
  linarith

/-- ∫_{t₁}^T e^{H} ≤ e^{H(T)}/ρ when H' ≥ ρ > 0 on (t₁, ∞). -/
lemma Pf_le (d : ℕ) {μ ρ : ℝ} (hρ : 0 < ρ) {t1 : ℝ} (ht1 : 0 ≤ t1)
    (hrate : ∀ t > t1, ρ ≤ (1 - (d : ℝ) * L.gamma t) - μ * (L.g t)⁻¹ ^ 2) {T : ℝ} (hT : t1 ≤ T) :
    Pf L d μ t1 T - Pf L d μ t1 t1 ≤ Real.exp (Hf L d μ t1 T) / ρ := by
  set F : ℝ → ℝ := fun τ => Real.exp (Hf L d μ t1 τ) / ρ - (Pf L d μ t1 τ - Pf L d μ t1 t1)
    with hF
  have hsub : Ici t1 ⊆ Ici (0:ℝ) := Ici_subset_Ici.mpr ht1
  have hFc : ContinuousOn F (Ici t1) :=
    (((expHf_contOn L d μ t1).mono hsub).div_const ρ).sub
      (((Pf_contOn L d μ t1).mono hsub).sub continuousOn_const)
  have hFm := mono_Ici hFc (f' := fun τ => Real.exp (Hf L d μ t1 τ) *
      ((1 - (d : ℝ) * L.gamma τ) - μ * (L.g τ)⁻¹ ^ 2) / ρ - Real.exp (Hf L d μ t1 τ))
    (fun τ hτ => by
      have hτ0 : 0 < τ := lt_of_le_of_lt ht1 hτ
      have h1 := (Hf_hasDerivAt L d μ t1 hτ0).exp.div_const ρ
      have h2 := (Pf_hasDerivAt L d μ t1 hτ0).sub_const (Pf L d μ t1 t1)
      exact h1.sub h2)
    (fun τ hτ => by
      have hE := Real.exp_pos (Hf L d μ t1 τ)
      have h := hrate τ hτ
      rw [sub_nonneg, le_div_iff₀ hρ]
      nlinarith)
  have h0 : F t1 ≤ F T := hFm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT) hT
  have hFt1 : F t1 = 1 / ρ := by simp [hF, Hf]
  have : 0 ≤ F t1 := by rw [hFt1]; positivity
  simp only [hF] at h0
  linarith

theorem phase2 (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d) {yc t1 A1 : ℝ} (hyc : 2 ≤ yc)
    (ht1 : 0 < t1) (hA1 : 0 < A1) (hlow : ∀ y ∈ Icc (yc - 1) (yc + 1), A1 ≤ sol.uHat y t1) :
    ∀ T > t1, Bern L d A1 ((3 / 8) * (5 + ((d : ℝ) - 1)) ^ 2) t1 T ≤ sol.uHat yc T := by
  set μ := (3 / 8) * (5 + ((d : ℝ) - 1)) ^ 2 with hμ
  have hμnn : 0 ≤ μ := by positivity
  set A := Bern L d A1 μ t1 with hAdef
  set A' : ℝ → ℝ := fun t => ((1 - (d : ℝ) * L.gamma t) - μ * (L.g t)⁻¹ ^ 2) * A t - A t ^ 2
    with hA'def
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hβ0 : ((d : ℝ) - 1) / (yc - 1) ≤ (d : ℝ) - 1 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hAc := Bern_contOn L d hA1 μ ht1.le
  have hA'c : ContinuousOn A' (Ioi t1) := by
    have hAI : ContinuousOn A (Ioi t1) := hAc.mono Ioi_subset_Ici_self
    have hsub : Ioi t1 ⊆ Ici (0:ℝ) := fun t ht => le_of_lt (lt_trans ht1 ht)
    exact (((continuousOn_const.sub (continuousOn_const.mul
      ((BernoulliComp.gamma_contOn L).mono hsub))).sub (continuousOn_const.mul
      ((BernoulliComp.diff_contOn L).mono hsub))).mul hAI).sub (hAI.pow 2)
  have key := bump_le_sol L d hd sol ht1.le A A' A (lam := 0) (R := 1) (Y0 := yc)
    (β0 := (d : ℝ) - 1) (AB := max A1 1) le_rfl one_pos (by linarith) hβ0 hAc hA'c
    (fun t ht => Bern_hasDerivAt L d hA1 μ ht1.le ht)
    (fun t ht => (Bern_pos L d hA1 μ ht1.le ht).le)
    (fun t ht => Bern_le L d hA1 hμnn ht1.le ht.le) ?_ ?_ ?_
  · intro T hT
    have := key yc (by linarith) T hT
    unfold Sb cen at this
    simpa [bump_zero] using this
  · intro y _ t ht hlt
    refine hlt.le.trans ?_
    unfold Sb
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
    have hAt := (Bern_pos L d hA1 μ ht1.le ht.le).le
    exact mul_le_of_le_one_right hAt (bump_le_one _ _)
  · intro t _
    simp only [hA'def]
    have : ((1 - (d : ℝ) * L.gamma t) - μ * (L.g t)⁻¹ ^ 2) * A t - A t ^ 2 +
        A t * ((L.g t)⁻¹ ^ 2 * (0 ^ 2 + ((d : ℝ) - 1) * 0 + 3 / 8 * (5 / 1 + ((d : ℝ) - 1)) ^ 2) +
          A t - (1 - (d : ℝ) * L.gamma t)) = 0 := by
      rw [hμ]; ring
    exact this.le
  · intro y hy
    unfold Sb
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
    have hcen : cen L 0 yc t1 = yc := by simp [cen]
    have hAt1 : A t1 = A1 := by simp [hAdef, Bern, Hf]
    rw [hcen, hAt1]
    have hb0 := bump_nonneg 1 (y - yc)
    rcases hb0.lt_or_eq with hb | hb
    · have hz := abs_lt.mp (abs_lt_of_bump_pos one_pos hb)
      have := hlow y ⟨by linarith [hz.1], by linarith [hz.2]⟩
      exact (mul_le_of_le_one_right hA1.le (bump_le_one _ _)).trans this
    · rw [← hb, mul_zero]; exact sol.nonneg y hy t1 ht1.le

end GrowingHost.Spread
