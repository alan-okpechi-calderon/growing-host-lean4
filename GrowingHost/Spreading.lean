/-
  GrowingHost/Spreading.lean

  **rev3 Theorem (unbdd-spread)(c), eq:exact-limit-d (tex:361-364)**: proof of the statement
  `fkpp_spreading_d` of `Deep.lean` (copied verbatim below as `fkpp_spreading_d_proof`).

  Upper bound (`SpreadUpper.lean`): comparison with an explicit radial Gaussian solution of the
  linear equation, with σ₀ = ε s_∞, gives y_f(t; θ) ≤ (1 + ε)√(4 s(t) G_d(t)) eventually.
  Lower bound (`SpreadLower.lean`): a moving tilted bump (linear minorant, t ∈ [0, t₁]) followed by
  a stationary bump times a Bernoulli solution (t ∈ [t₁, T]) gives û(y_c, T) ≥ θ at
  y_c = (1 - ε)√(4 s(T) G_d(T)) for all large T.  This is the paper's two-stage argument
  (tex:1118-1146), with the d-dimensional heat-kernel Gaussian lower bound of Stage 1 replaced by
  the moving-bump sub-solution, which needs only the radial half-line comparison principle.
  FrontWellDefined follows from the two bounds.

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SpreadLower

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost

namespace Spread

variable (L : GrowthLaw)

/-- If s(t) has a finite limit then g(t)⁻² → 0 (in the form used below). -/
lemma ginv_small {sI : ℝ} (hs : Tendsto L.s atTop (𝓝 sI)) {c : ℝ} (hc : 0 < c) :
    ∃ T ≥ 0, ∀ t ≥ T, (L.g t)⁻¹ ^ 2 ≤ c := by
  have hsI := lim_pos L hs
  refine ⟨sI / c + 1, by positivity, fun t ht => ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have hmono : MonotoneOn (fun τ => L.s τ - c * τ) (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact ((BernoulliComp.s_contOn L).mono Icc_subset_Ici_self).sub
        (continuousOn_const.mul continuousOn_id)
    · intro τ hτ
      rw [interior_Icc] at hτ
      exact ((L.hasDerivAt_s hτ.1).fun_sub ((hasDerivAt_id' τ).const_mul c)).differentiableAt.differentiableWithinAt
    · intro τ hτ
      rw [interior_Icc] at hτ
      have hdd : HasDerivAt (fun τ => L.s τ - c * τ) ((L.g τ)⁻¹ ^ 2 - c * 1) τ :=
        (L.hasDerivAt_s hτ.1).fun_sub ((hasDerivAt_id' τ).const_mul c)
      rw [hdd.deriv]
      have hg1 := L.g_pos τ hτ.1.le
      have hg2 : L.g τ ≤ L.g t := L.g_monotoneOn hτ.1.le ht0 hτ.2.le
      have h3 : (L.g t)⁻¹ ≤ (L.g τ)⁻¹ := inv_anti₀ hg1 hg2
      have hgt := L.g_pos t ht0
      have h4 : (L.g t)⁻¹ ^ 2 ≤ (L.g τ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      simp only [mul_one]; linarith
  have h := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  simp only [L.s_zero, mul_zero, sub_zero] at h
  have hle := s_le_lim L hs ht0
  have : c * (sI / c + 1) ≤ c * t := mul_le_mul_of_nonneg_left ht hc.le
  have hcc : c * (sI / c + 1) = sI + c := by field_simp
  linarith

lemma Gd_tendsto (d : ℕ) {γSup : ℝ} (hγSup : (d : ℝ) * γSup < 1)
    (hγ : ∀ᶠ t in atTop, L.gamma t ≤ γSup) : Tendsto (L.Gd d) atTop atTop := by
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp hγ
  set T1 := max T0 0
  set c := 1 - (d : ℝ) * γSup with hc
  have hcpos : 0 < c := by linarith
  have hmono : MonotoneOn (fun τ => L.Gd d τ - c * τ) (Ici T1) := by
    refine mono_Ici (((BernoulliComp.Gd_contOn L d).mono (Ici_subset_Ici.mpr (le_max_right _ _))).sub
      (continuousOn_const.mul continuousOn_id))
      (f' := fun τ => (1 - (d : ℝ) * L.gamma τ) - c * 1)
      (fun τ hτ => (L.hasDerivAt_Gd d (le_trans (le_max_right _ _) hτ.le)).sub
        ((hasDerivAt_id τ).const_mul c)) ?_
    intro τ hτ
    have h1 : L.gamma τ ≤ γSup := hT0 τ (le_trans (le_max_left _ _) hτ.le)
    have h2 : (d : ℝ) * L.gamma τ ≤ (d : ℝ) * γSup := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
    simp only [hc]; linarith
  refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨max T1 (T1 + (b - L.Gd d T1) / c), ?_⟩
  intro t ht
  have ht1 : T1 ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : T1 + (b - L.Gd d T1) / c ≤ t := le_trans (le_max_right _ _) ht
  have h := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht1) ht1
  simp only at h
  have : (b - L.Gd d T1) / c * c ≤ (t - T1) * c := mul_le_mul_of_nonneg_right (by linarith) hcpos.le
  rw [div_mul_cancel₀ _ hcpos.ne'] at this
  nlinarith

/-- The algebra of the lower bound. -/
lemma lower_alg {ε sI s1 yc X β0 C3 : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hsI : 0 < sI)
    (hs1 : (1 - ε / 4) * sI ≤ s1) (hs1pos : 0 < s1) (_hyc : 0 ≤ yc) (_hβ0 : 0 ≤ β0) (hX : 0 ≤ X)
    (hy2 : yc ^ 2 ≤ (1 - ε) ^ 2 * (4 * sI * X))
    (hXbig : 2 * (C3 + (1 + ε / 4) * (1 + 4 / ε) / (4 * s1) + β0 ^ 2 / (16 * (ε / (8 * sI))) +
      β0 / 2) / ε ≤ X) :
    C3 + (1 + ε / 4) * (yc + 1) ^ 2 / (4 * s1) + β0 * (yc + 1) / 2 ≤ X := by
  set η := ε / (8 * sI) with hη
  have hηpos : 0 < η := by positivity
  set C4 := C3 + (1 + ε / 4) * (1 + 4 / ε) / (4 * s1) + β0 ^ 2 / (16 * η) + β0 / 2 with hC4
  have ha : (yc + 1) ^ 2 ≤ (1 + ε / 4) * yc ^ 2 + (1 + 4 / ε) := by
    have hid : (1 + ε / 4) * yc ^ 2 + (1 + 4 / ε) - (yc + 1) ^ 2 = ε / 4 * (yc - 4 / ε) ^ 2 := by
      field_simp; ring
    have : 0 ≤ ε / 4 * (yc - 4 / ε) ^ 2 := by positivity
    linarith
  have hb : β0 * (yc + 1) / 2 ≤ η * yc ^ 2 + β0 ^ 2 / (16 * η) + β0 / 2 := by
    have hid : η * yc ^ 2 + β0 ^ 2 / (16 * η) + β0 / 2 - β0 * (yc + 1) / 2 =
        η * (yc - β0 / (4 * η)) ^ 2 := by
      field_simp; ring
    have : 0 ≤ η * (yc - β0 / (4 * η)) ^ 2 := by positivity
    linarith
  have hc : (1 + ε / 4) * (yc + 1) ^ 2 / (4 * s1) ≤
      (1 + ε / 4) * (1 + 4 / ε) / (4 * s1) + (1 + ε / 4) ^ 2 * yc ^ 2 / (4 * s1) := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ 1 + ε / 4)
    nlinarith
  have hd : (1 + ε / 4) ^ 2 * yc ^ 2 / (4 * s1) ≤ (1 - ε) * X := by
    rw [div_le_iff₀ (by positivity)]
    have hpoly : (1 + ε / 4) ^ 2 * (1 - ε) ^ 2 ≤ (1 - ε) * (1 - ε / 4) := by
      have h1 : 0 < 1 - ε := by linarith
      have h2 : (1 + ε / 4) ^ 2 * (1 - ε) ≤ 1 - ε / 4 := by nlinarith [sq_nonneg ε]
      nlinarith
    have h3 : (1 + ε / 4) ^ 2 * yc ^ 2 ≤ (1 + ε / 4) ^ 2 * ((1 - ε) ^ 2 * (4 * sI * X)) :=
      mul_le_mul_of_nonneg_left hy2 (by positivity)
    have h4 : (1 + ε / 4) ^ 2 * (1 - ε) ^ 2 * (4 * sI * X) ≤ (1 - ε) * (1 - ε / 4) * (4 * sI * X) :=
      mul_le_mul_of_nonneg_right hpoly (by positivity)
    have h5 : (1 - ε) * (1 - ε / 4) * (4 * sI * X) ≤ (1 - ε) * X * (4 * s1) := by
      have h6 : (1 - ε / 4) * sI * X ≤ s1 * X := mul_le_mul_of_nonneg_right hs1 hX
      have h7 : 0 ≤ 1 - ε := by linarith
      nlinarith
    nlinarith
  have he : η * yc ^ 2 ≤ ε / 2 * X := by
    have h1 : η * yc ^ 2 ≤ η * ((1 - ε) ^ 2 * (4 * sI * X)) := mul_le_mul_of_nonneg_left hy2 hηpos.le
    have h2 : (1 - ε) ^ 2 ≤ 1 := by nlinarith
    have h3 : η * ((1 - ε) ^ 2 * (4 * sI * X)) ≤ η * (4 * sI * X) := by
      apply mul_le_mul_of_nonneg_left _ hηpos.le
      have : 0 ≤ 4 * sI * X := by positivity
      nlinarith
    have h4 : η * (4 * sI * X) = ε / 2 * X := by rw [hη]; field_simp; ring
    linarith
  have hC4X : C4 ≤ ε / 2 * X := by
    rw [div_le_iff₀ hε0] at hXbig
    linarith
  linarith

/-- Stage 1 evaluated on a window [y_c - 1, y_c + 1] at time t₁. -/
lemma stage1_window (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    (init : CompactInitData (fun y => sol.uHat y 0))
    {ε M M1 t1 yc : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hM : M = 10 / ε) (hM1 : 1 ≤ M1)
    (hu : ∀ y ≥ 0, ∀ t ≥ 0, sol.uHat y t ≤ M1) (ht1 : 0 < t1)
    (hyc : init.yStar / 2 + 2 * (2 * M / (init.yStar / 2)) * L.s t1 + 1 ≤ yc) :
    ∀ y ∈ Icc (yc - 1) (yc + 1),
      Real.exp (Real.log init.η0 - M + L.Gd d t1 - M1 * t1 -
        3 / 4 * (((d : ℝ) - 1) / (init.yStar / 2 / 2)) ^ 2 * L.s t1 -
        (1 + ε / 4) * (yc + 1) ^ 2 / (4 * L.s t1) -
        ((d : ℝ) - 1) / (init.yStar / 2 / 2) * (yc + 1) / 2) ≤ sol.uHat y t1 := by
  intro y hy
  obtain ⟨Y0, hY0⟩ : ∃ Y0, Y0 = init.yStar / 2 := ⟨_, rfl⟩
  obtain ⟨β0, hβ0⟩ : ∃ β0, β0 = ((d : ℝ) - 1) / (init.yStar / 2 / 2) := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = L.s t1 := ⟨_, rfl⟩
  rw [← hY0] at hyc
  rw [← hβ0, ← hs1]
  have hY0pos : 0 < Y0 := by rw [hY0]; have := init.hyStar; positivity
  have hs1pos : 0 < s1 := by rw [hs1]; exact BernoulliComp.s_pos L ht1
  have hMpos : 0 < M := by rw [hM]; positivity
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hβ0nn : 0 ≤ β0 := by
    rw [hβ0]; exact div_nonneg hd1 (by have := init.hyStar; positivity)
  have hlam0pos : 0 < 2 * M / Y0 := by positivity
  rw [← hs1] at hyc
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = (y - Y0) / (2 * s1) := ⟨_, rfl⟩
  have hyY : 2 * (2 * M / Y0) * s1 ≤ y - Y0 := by linarith [hy.1]
  have hlam0 : 2 * M / Y0 ≤ lam := by
    rw [hlam, le_div_iff₀ (by positivity)]; linarith
  have hlampos : 0 < lam := lt_of_lt_of_le hlam0pos hlam0
  have hP := phase1 L d hd sol init hMpos hM1 hu (lam := lam) (by rw [← hY0]; exact hlam0) t1 ht1
  rw [← hβ0, ← hY0, ← hs1] at hP
  have hpos : Y0 + 2 * lam * s1 = y := by
    rw [hlam]; field_simp; ring
  rw [hpos] at hP
  refine le_trans ?_ hP
  have heq : init.η0 * Real.exp (-M) * Real.exp (L.Gd d t1 - M1 * t1 - Lam1 β0 M lam * s1) =
      Real.exp (Real.log init.η0 + -M + (L.Gd d t1 - M1 * t1 - Lam1 β0 M lam * s1)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log init.hη0]
  rw [heq]
  apply Real.exp_le_exp.mpr
  have hfive : 5 / (M / lam) = lam * ε / 2 := by rw [hM]; field_simp; ring
  have hLam : Lam1 β0 M lam ≤ (1 + ε / 4) * lam ^ 2 + β0 * lam + 3 / 4 * β0 ^ 2 := by
    unfold Lam1
    rw [hfive]
    have h1 : (lam * ε / 2 + β0) ^ 2 ≤ 2 * ((lam * ε / 2) ^ 2 + β0 ^ 2) := by
      nlinarith [sq_nonneg (lam * ε / 2 - β0)]
    have h2 : 3 / 8 * (2 * (lam * ε / 2) ^ 2) ≤ ε / 4 * lam ^ 2 := by
      have : 3 / 16 * ε ^ 2 * lam ^ 2 ≤ ε / 4 * lam ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg lam)
        nlinarith
      nlinarith
    nlinarith
  have hq : 0 ≤ y - Y0 := by nlinarith
  have hq2 : y - Y0 ≤ yc + 1 := by linarith [hy.2]
  have hl2 : lam ^ 2 * s1 = (y - Y0) ^ 2 / (4 * s1) := by rw [hlam]; field_simp; ring
  have hl1 : lam * s1 = (y - Y0) / 2 := by rw [hlam]; field_simp
  have e1 : (y - Y0) ^ 2 / (4 * s1) ≤ (yc + 1) ^ 2 / (4 * s1) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hq hq2 2) (by positivity)
  have e2 : Lam1 β0 M lam * s1 ≤ ((1 + ε / 4) * lam ^ 2 + β0 * lam + 3 / 4 * β0 ^ 2) * s1 :=
    mul_le_mul_of_nonneg_right hLam hs1pos.le
  have e3 : ((1 + ε / 4) * lam ^ 2 + β0 * lam + 3 / 4 * β0 ^ 2) * s1 =
      (1 + ε / 4) * (lam ^ 2 * s1) + β0 * (lam * s1) + 3 / 4 * β0 ^ 2 * s1 := by ring
  have e4 : (1 + ε / 4) * (lam ^ 2 * s1) ≤ (1 + ε / 4) * ((yc + 1) ^ 2 / (4 * s1)) := by
    rw [hl2]; exact mul_le_mul_of_nonneg_left e1 (by positivity)
  have e5 : β0 * (lam * s1) ≤ β0 * ((yc + 1) / 2) := by
    rw [hl1]; exact mul_le_mul_of_nonneg_left (by linarith) hβ0nn
  have e6 : (1 + ε / 4) * ((yc + 1) ^ 2 / (4 * s1)) = (1 + ε / 4) * (yc + 1) ^ 2 / (4 * s1) := by
    ring
  have e7 : β0 * ((yc + 1) / 2) = β0 * (yc + 1) / 2 := by ring
  linarith

/-- The Bernoulli solution exceeds θ once 1/A₁ ≤ e^{H(T)} (1/θ - 1/ρ). -/
lemma bern_ge (d : ℕ) {A1 μ t1 T ρ θ : ℝ} (hθ0 : 0 < θ) (hθρ : θ < ρ) (ht1 : 0 ≤ t1)
    (hT : t1 ≤ T) (hrate : ∀ t > t1, ρ ≤ (1 - (d : ℝ) * L.gamma t) - μ * (L.g t)⁻¹ ^ 2)
    (hA1 : 0 < A1) (hinv : 1 / A1 ≤ Real.exp (Hf L d μ t1 T) * (1 / θ - 1 / ρ)) :
    θ ≤ Bern L d A1 μ t1 T := by
  have hρ0 : 0 < ρ := lt_trans hθ0 hθρ
  have hI := Pf_le L d hρ0 ht1 hrate hT
  have hD := Bern_den_pos L d hA1 μ ht1 hT
  unfold Bern
  rw [le_div_iff₀ hD]
  have hE := Real.exp_pos (Hf L d μ t1 T)
  have h1 : θ * (1 / A1 + (Pf L d μ t1 T - Pf L d μ t1 t1)) ≤
      θ * (Real.exp (Hf L d μ t1 T) * (1 / θ - 1 / ρ) + Real.exp (Hf L d μ t1 T) / ρ) :=
    mul_le_mul_of_nonneg_left (by linarith) hθ0.le
  have h2 : θ * (Real.exp (Hf L d μ t1 T) * (1 / θ - 1 / ρ) + Real.exp (Hf L d μ t1 T) / ρ) =
      Real.exp (Hf L d μ t1 T) := by field_simp; ring
  linarith

/-- **Lower bound, eventually in T.** -/
theorem lower_event (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    (init : CompactInitData (fun y => sol.uHat y 0))
    {sI γSup : ℝ} (hs : Tendsto L.s atTop (𝓝 sI))
    (hγSup : (d : ℝ) * γSup < 1) (hγ : ∀ᶠ t in atTop, L.gamma t ≤ γSup)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 - (d : ℝ) * γSup) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∀ᶠ T in atTop, θ ≤ sol.uHat ((1 - ε) * Real.sqrt (4 * L.s T * L.Gd d T)) T := by
  have hsI := lim_pos L hs
  obtain ⟨Mb, -, hMb⟩ := sol.bdd
  obtain ⟨M1, hM1⟩ : ∃ M1, M1 = max Mb 1 := ⟨_, rfl⟩
  have hM1one : 1 ≤ M1 := hM1 ▸ le_max_right _ _
  have hu : ∀ y ≥ 0, ∀ t ≥ 0, sol.uHat y t ≤ M1 := fun y hy t ht =>
    (hMb y hy t ht).trans (hM1 ▸ le_max_left _ _)
  obtain ⟨gap, hgap⟩ : ∃ gap, gap = 1 - (d : ℝ) * γSup - θ := ⟨_, rfl⟩
  have hgap0 : 0 < gap := by rw [hgap]; linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = θ + gap / 2 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hθρ : θ < ρ := by rw [hρ]; linarith
  obtain ⟨μ2, hμ2⟩ : ∃ μ2, μ2 = (3 / 8) * (5 + ((d : ℝ) - 1)) ^ 2 := ⟨_, rfl⟩
  have hμ2nn : 0 ≤ μ2 := by rw [hμ2]; positivity
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp hγ
  obtain ⟨Tg, -, hTg⟩ := ginv_small L hs (c := gap / (2 * (μ2 + 1))) (by positivity)
  have hlt14 : (1 - ε / 4) * sI < sI := by
    have : 0 < ε / 4 * sI := by positivity
    linarith
  obtain ⟨Ts, hTs⟩ := eventually_atTop.mp (hs.eventually (Ioi_mem_nhds hlt14))
  obtain ⟨t1, ht1def⟩ : ∃ t1, t1 = max (max T0 Tg) (max Ts 1) := ⟨_, rfl⟩
  have ht1_1 : 1 ≤ t1 := by rw [ht1def]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have ht1pos : 0 < t1 := by linarith
  have hT0t1 : T0 ≤ t1 := by rw [ht1def]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hTgt1 : Tg ≤ t1 := by rw [ht1def]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hTst1 : Ts ≤ t1 := by rw [ht1def]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hrate : ∀ t > t1, ρ ≤ (1 - (d : ℝ) * L.gamma t) - μ2 * (L.g t)⁻¹ ^ 2 := by
    intro t ht
    have h1 : L.gamma t ≤ γSup := hT0 t (by linarith)
    have h2 : (d : ℝ) * L.gamma t ≤ (d : ℝ) * γSup :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
    have h3 : (L.g t)⁻¹ ^ 2 ≤ gap / (2 * (μ2 + 1)) := hTg t (by linarith)
    have h5 : μ2 * (L.g t)⁻¹ ^ 2 ≤ μ2 * (gap / (2 * (μ2 + 1))) :=
      mul_le_mul_of_nonneg_left h3 hμ2nn
    have h6 : μ2 * (gap / (2 * (μ2 + 1))) ≤ gap / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    rw [hρ, hgap] at *
    linarith
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = L.s t1 := ⟨_, rfl⟩
  have hs1pos : 0 < s1 := by rw [hs1]; exact BernoulliComp.s_pos L ht1pos
  have hs1ge : (1 - ε / 4) * sI ≤ s1 := by rw [hs1]; exact (hTs t1 hTst1).le
  have hs1le : s1 ≤ sI := by rw [hs1]; exact s_le_lim L hs ht1pos.le
  obtain ⟨M, hM⟩ : ∃ M, M = 10 / ε := ⟨_, rfl⟩
  have hMpos : 0 < M := by rw [hM]; positivity
  obtain ⟨β0, hβ0⟩ : ∃ β0, β0 = ((d : ℝ) - 1) / (init.yStar / 2 / 2) := ⟨_, rfl⟩
  have hβ0nn : 0 ≤ β0 := by
    rw [hβ0]
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have := init.hyStar
    positivity
  obtain ⟨Ymin, hYmin⟩ : ∃ Ymin,
      Ymin = max 2 (init.yStar / 2 + 2 * (2 * M / (init.yStar / 2)) * s1 + 1) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 1 / θ - 1 / ρ := ⟨_, rfl⟩
  have hκpos : 0 < κ := by
    rw [hκ, sub_pos]; exact one_div_lt_one_div_of_lt hθ0 hθρ
  obtain ⟨C3, hC3⟩ : ∃ C3, C3 = -Real.log init.η0 + M + M1 * t1 + 3 / 4 * β0 ^ 2 * s1 +
      μ2 * sI - Real.log κ := ⟨_, rfl⟩
  obtain ⟨Xb, hXb⟩ : ∃ Xb, Xb = 2 * (C3 + (1 + ε / 4) * (1 + 4 / ε) / (4 * s1) +
      β0 ^ 2 / (16 * (ε / (8 * sI))) + β0 / 2) / ε := ⟨_, rfl⟩
  -- The core claim
  have core : ∀ T ≥ t1 + 1, ∀ yc, Ymin ≤ yc → yc ^ 2 ≤ (1 - ε) ^ 2 * (4 * sI * L.Gd d T) →
      Xb ≤ L.Gd d T → 0 ≤ L.Gd d T → θ ≤ sol.uHat yc T := by
    intro T hT yc hyc hy2 hXb' hX0
    have hyc2 : 2 ≤ yc := le_trans (hYmin ▸ le_max_left _ _) hyc
    have hyc3 : init.yStar / 2 + 2 * (2 * M / (init.yStar / 2)) * L.s t1 + 1 ≤ yc := by
      rw [← hs1]; exact le_trans (hYmin ▸ le_max_right _ _) hyc
    have hlow := stage1_window L d hd sol init hε0 hε1 hM hM1one hu ht1pos hyc3
    rw [← hβ0, ← hs1] at hlow
    have hP2 := phase2 L d hd sol hyc2 ht1pos (Real.exp_pos _) hlow T (by linarith)
    rw [← hμ2] at hP2
    refine le_trans ?_ hP2
    have hT1 : t1 ≤ T := by linarith
    refine bern_ge L d hθ0 hθρ ht1pos.le hT1 hrate (Real.exp_pos _) ?_
    have hHge : L.Gd d T - L.Gd d t1 - μ2 * sI ≤ Hf L d μ2 t1 T := by
      unfold Hf
      have h1 := s_le_lim L hs (by linarith : (0:ℝ) ≤ T)
      have h2 := L.s_nonneg ht1pos.le
      rw [← hs1] at h2 ⊢
      have : μ2 * (L.s T - s1) ≤ μ2 * sI := mul_le_mul_of_nonneg_left (by linarith) hμ2nn
      linarith
    have halg := lower_alg hε0 hε1 hsI hs1ge hs1pos (by linarith) hβ0nn hX0 hy2 (hXb ▸ hXb')
    rw [← hκ, one_div, ← Real.exp_neg, ← Real.exp_log hκpos, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [hC3] at halg
    linarith
  -- eventually all conditions hold
  have hGd := Gd_tendsto L d hγSup hγ
  have hs1' : 0 < L.s 1 := BernoulliComp.s_pos L one_pos
  filter_upwards [eventually_ge_atTop (t1 + 1), hGd.eventually_ge_atTop (max (max Xb 0)
    (Ymin ^ 2 / L.s 1))] with T hT hGT
  have hT0 : 0 ≤ T := by linarith
  obtain ⟨X, hXdef⟩ : ∃ X, X = L.Gd d T := ⟨_, rfl⟩
  rw [← hXdef] at hGT ⊢
  have hX0 : 0 ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hGT)
  have hXb' : Xb ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hGT)
  have hXY : Ymin ^ 2 / L.s 1 ≤ X := le_trans (le_max_right _ _) hGT
  have hsT : L.s 1 ≤ L.s T := s_mono L (mem_Ici.mpr zero_le_one) (mem_Ici.mpr hT0) (by linarith)
  have hsTle : L.s T ≤ sI := s_le_lim L hs hT0
  have hsTpos : 0 < L.s T := lt_of_lt_of_le hs1' hsT
  have harg : 0 ≤ 4 * L.s T * X := by positivity
  have hsq := Real.sq_sqrt harg
  obtain ⟨yT, hyT⟩ : ∃ yT, yT = (1 - ε) * Real.sqrt (4 * L.s T * X) := ⟨_, rfl⟩
  rw [← hyT]
  have hyT0 : 0 ≤ yT := by rw [hyT]; exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hyT2 : yT ^ 2 = (1 - ε) ^ 2 * (4 * L.s T * X) := by rw [hyT, mul_pow, hsq]
  refine core T hT yT ?_ ?_ (hXdef ▸ hXb') (hXdef ▸ hX0)
  · -- yT ≥ Ymin
    have hYmin0 : 0 ≤ Ymin := le_trans (by norm_num) (hYmin ▸ le_max_left _ _)
    have h1 : Ymin ^ 2 ≤ L.s 1 * X := by
      rw [div_le_iff₀ hs1'] at hXY; linarith
    have h2 : L.s 1 * X ≤ yT ^ 2 := by
      rw [hyT2]
      have h3 : (1 / 4 : ℝ) ≤ (1 - ε) ^ 2 := by
        have h3a : (1 / 2 : ℝ) ≤ 1 - ε := by linarith
        calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
          _ ≤ (1 - ε) ^ 2 := pow_le_pow_left₀ (by norm_num) h3a 2
      have h4 : L.s 1 * X ≤ L.s T * X := mul_le_mul_of_nonneg_right hsT hX0
      have h5 : (1 / 4) * (4 * L.s T * X) ≤ (1 - ε) ^ 2 * (4 * L.s T * X) :=
        mul_le_mul_of_nonneg_right h3 harg
      linarith
    exact (pow_le_pow_iff_left₀ hYmin0 hyT0 two_ne_zero).mp (h1.trans h2)
  · rw [← hXdef, hyT2]
    have h1 := mul_le_mul_of_nonneg_right hsTle hX0
    have : 4 * L.s T * X ≤ 4 * sI * X := by linarith
    exact mul_le_mul_of_nonneg_left this (sq_nonneg _)

end Spread

open Spread in
/-- **rev3 Theorem (unbdd-spread)(c), eq:exact-limit-d (tex:361-364)** — statement copied verbatim
from `fkpp_spreading_d` in `Deep.lean`. -/
theorem fkpp_spreading_d_proof (L : GrowthLaw) (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    (init : CompactInitData (fun y => sol.uHat y 0))
    {sInf γSup : ℝ} (hs : Tendsto L.s atTop (𝓝 sInf))
    (hγSup : (d : ℝ) * γSup < 1) (hγ : ∀ᶠ t in atTop, L.gamma t ≤ γSup)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 - (d : ℝ) * γSup) :
    (∀ᶠ t in atTop, FrontWellDefined sol.uHat t θ) ∧
    Tendsto (fun t => yFront sol.uHat t θ / Real.sqrt (4 * L.s t * L.Gd d t)) atTop (𝓝 1) := by
  have hsI := lim_pos L hs
  have hGd := Gd_tendsto L d hγSup hγ
  have hs1 : 0 < L.s 1 := BernoulliComp.s_pos L one_pos
  -- the level set is bounded for t > 0
  obtain ⟨C0, hC0⟩ := upper_level L d hd sol init hs hθ0 hsI
  have hbdd : ∀ t > 0, BddAbove {y : ℝ | 0 ≤ y ∧ θ ≤ sol.uHat y t} := by
    intro t ht
    refine ⟨Real.sqrt (4 * (sInf + sInf) * (L.Gd d t + C0)), fun y hy => ?_⟩
    have := hC0 t ht y hy.1 hy.2
    calc y = Real.sqrt (y ^ 2) := (Real.sqrt_sq hy.1).symm
      _ ≤ _ := Real.sqrt_le_sqrt this
  -- positivity of the normaliser
  have hnorm : ∀ᶠ t in atTop, 0 < Real.sqrt (4 * L.s t * L.Gd d t) := by
    filter_upwards [eventually_ge_atTop 1, hGd.eventually_gt_atTop 0] with t ht hG
    have : 0 < L.s t := lt_of_lt_of_le hs1 (s_mono L (mem_Ici.mpr zero_le_one) (mem_Ici.mpr (by linarith)) ht)
    positivity
  have hlow := lower_event L d hd sol init hs hγSup hγ hθ0 hθ1 (ε := 1 / 2) (by norm_num) le_rfl
  have hFW : ∀ᶠ t in atTop, FrontWellDefined sol.uHat t θ := by
    filter_upwards [hlow, eventually_gt_atTop 0, hnorm] with t ht htpos hn
    refine ⟨⟨(1 - 1 / 2) * Real.sqrt (4 * L.s t * L.Gd d t), ?_, ht⟩, hbdd t htpos⟩
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  refine ⟨hFW, ?_⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · -- lower bound
    set ε := min (1 / 2) ((1 - a) / 2) with hε
    have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
    have hε1 : ε ≤ 1 / 2 := min_le_left _ _
    have hεa : a < 1 - ε := by
      have : ε ≤ (1 - a) / 2 := min_le_right _ _
      linarith
    filter_upwards [lower_event L d hd sol init hs hγSup hγ hθ0 hθ1 hε0 hε1, hFW, hnorm]
      with t ht hfw hn
    have hmem : (1 - ε) * Real.sqrt (4 * L.s t * L.Gd d t) ∈ {y : ℝ | 0 ≤ y ∧ θ ≤ sol.uHat y t} :=
      ⟨mul_nonneg (by linarith) (Real.sqrt_nonneg _), ht⟩
    have hle : (1 - ε) * Real.sqrt (4 * L.s t * L.Gd d t) ≤ yFront sol.uHat t θ :=
      le_csSup hfw.2 hmem
    rw [lt_div_iff₀ hn]
    nlinarith
  · -- upper bound
    set ε := min (1 / 2) ((b - 1) / 2) with hε
    have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
    have hεb : 1 + ε < b := by
      have : ε ≤ (b - 1) / 2 := min_le_right _ _
      linarith
    obtain ⟨C, hC⟩ := upper_level L d hd sol init hs hθ0 (σ0 := ε * sInf) (by positivity)
    have hsev : ∀ᶠ t in atTop, sInf / (1 + ε / 2) < L.s t := by
      refine hs.eventually (Ioi_mem_nhds ?_)
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    filter_upwards [hsev, hFW, hnorm, eventually_gt_atTop 0,
      hGd.eventually_ge_atTop (max 0 (C * (2 + ε) / ε))] with t hst hfw hn htpos hG
    have hG0 : 0 ≤ L.Gd d t := le_trans (le_max_left _ _) hG
    have hGC : C * (2 + ε) / ε ≤ L.Gd d t := le_trans (le_max_right _ _) hG
    have hst' : sInf ≤ L.s t * (1 + ε / 2) := by
      rw [div_lt_iff₀ (by positivity)] at hst; linarith
    have hkey : ∀ y ∈ {y : ℝ | 0 ≤ y ∧ θ ≤ sol.uHat y t},
        y ≤ (1 + ε) * Real.sqrt (4 * L.s t * L.Gd d t) := by
      intro y hy
      have h1 := hC t htpos y hy.1 hy.2
      have h2 : sInf * (L.Gd d t + C) ≤ (1 + ε) * L.s t * L.Gd d t := by
        rcases le_or_gt (L.Gd d t + C) 0 with h | h
        · have : 0 ≤ (1 + ε) * L.s t * L.Gd d t := by
            have := L.s_nonneg htpos.le; positivity
          nlinarith
        · have h3 : sInf * (L.Gd d t + C) ≤ L.s t * (1 + ε / 2) * (L.Gd d t + C) :=
            mul_le_mul_of_nonneg_right hst' h.le
          have h4 : (1 + ε / 2) * (L.Gd d t + C) ≤ (1 + ε) * L.Gd d t := by
            rw [div_le_iff₀ hε0] at hGC; nlinarith
          have h5 := L.s_nonneg htpos.le
          nlinarith [mul_le_mul_of_nonneg_left h4 h5]
      have h6 : y ^ 2 ≤ ((1 + ε) * Real.sqrt (4 * L.s t * L.Gd d t)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by have := L.s_nonneg htpos.le; positivity)]
        nlinarith
      exact (pow_le_pow_iff_left₀ hy.1 (by positivity) two_ne_zero).mp h6
    have hle : yFront sol.uHat t θ ≤ (1 + ε) * Real.sqrt (4 * L.s t * L.Gd d t) :=
      csSup_le hfw.1 hkey
    rw [div_lt_iff₀ hn]
    nlinarith

end GrowingHost
