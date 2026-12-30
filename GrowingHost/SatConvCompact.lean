/-
  GrowingHost/SatConvCompact.lean

  Parabolic compactness of the translates of a static radial Fisher–KPP solution, reduced to an
  interior a-priori estimate.

  `StaticInteriorEst d Z`: in a region r ≥ R₀ > 0, σ ≥ T₀ > 0 the four fields Z, Z_σ, Z_r, Z_rr
  are bounded and uniformly continuous (uniformly in the region).  This is what the interior
  Schauder estimate gives for a bounded classical solution (C^{2+α,1+α/2} bounds on unit
  parabolic cylinders depending only on sup |Z|, e.g. [Lieberman 1996, Thm 4.9],
  [Friedman 1964, Ch. 3, Thm 5]).

  `compactness_of_interiorEst`: `StaticInteriorEst d Z → StaticCompactness d Z`.  Proof: the
  clamped field vectors (Z, Z_σ, Z_r, Z_rr)(max(r₀(σ_n)+z, R₀), max(σ_n+s, T₀)) are uniformly
  bounded and uniformly equicontinuous on ℝ², so (`exists_subseq_locUnif`) a subsequence converges
  uniformly on every square; on each square the clamp is eventually inactive; uniform convergence
  of the derivative fields gives the derivatives of the limit
  (`hasDerivAt_of_tendstoUniformlyOn`), and the PDE passes to the limit with the curvature
  coefficient (d-1)/(r₀(σ_n)+z) → 0.  So the limit is a classical entire solution of
  U_s = U_zz + U - U² (`EntireKPP`).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatConvLimit
import GrowingHost.SatConvAA

open Real Set Filter Topology

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatConv

open GrowingHost.SatRadial

/-- Interior a-priori estimate: bounds and a uniform modulus of continuity for Z, Z_σ, Z_r, Z_rr
in a region r ≥ R₀ > 0, σ ≥ T₀ > 0. -/
def StaticInteriorEst (d : ℕ) (Z : FKPPSol L1 d) : Prop :=
  ∃ R0 T0 M : ℝ, 0 < R0 ∧ 0 < T0 ∧
    (∀ r ≥ R0, ∀ σ ≥ T0, |Z.uHat r σ| ≤ M ∧ |Z.uHat_t r σ| ≤ M ∧ |Z.uHat_y r σ| ≤ M ∧
      |Z.uHat_yy r σ| ≤ M) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ r r' σ σ', R0 ≤ r → R0 ≤ r' → T0 ≤ σ → T0 ≤ σ' →
      |r - r'| < δ → |σ - σ'| < δ →
      |Z.uHat r σ - Z.uHat r' σ'| < ε ∧ |Z.uHat_t r σ - Z.uHat_t r' σ'| < ε ∧
      |Z.uHat_y r σ - Z.uHat_y r' σ'| < ε ∧ |Z.uHat_yy r σ - Z.uHat_yy r' σ'| < ε

/-- The field vector (Z, Z_σ, Z_r, Z_rr) at (r, τ). -/
def fields {d : ℕ} (Z : FKPPSol L1 d) (r τ : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (Z.uHat r τ, Z.uHat_t r τ, Z.uHat_y r τ, Z.uHat_yy r τ)

lemma fields_continuousOn {d : ℕ} (Z : FKPPSol L1 d) :
    ContinuousOn (fun q : ℝ × ℝ => fields Z q.1 q.2) (Ici 0 ×ˢ Ioi 0) :=
  Z.cont.prodMk (Z.cont_t.prodMk (Z.cont_y.prodMk Z.cont_yy))

lemma r0_tendsto (d : ℕ) : Tendsto (r0 d) atTop atTop :=
  tendsto_atTop_mono' atTop (r0_ge d) tendsto_id

lemma sq_mem_nhds {p : ℝ × ℝ} {L : ℕ} (h1 : |p.1| < L) (h2 : |p.2| < L) : sq L ∈ 𝓝 p := by
  rw [abs_lt] at h1 h2
  exact prod_mem_nhds (Icc_mem_nhds h1.1 h1.2) (Icc_mem_nhds h2.1 h2.2)

/-- **Interior estimate ⇒ parabolic compactness.** -/
theorem compactness_of_interiorEst {d : ℕ} (Z : FKPPSol L1 d) (hest : StaticInteriorEst d Z) :
    StaticCompactness d Z := by
  obtain ⟨R0, T0, M, hR0, hT0, hbd, hmod⟩ := hest
  intro σ hσ
  set G : ℕ → ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun n p =>
    fields Z (max (r0 d (σ n) + p.2) R0) (max (σ n + p.1) T0) with hG
  have hGc : ∀ n, Continuous (G n) := by
    intro n
    have hcg : Continuous (fun p : ℝ × ℝ => (max (r0 d (σ n) + p.2) R0, max (σ n + p.1) T0)) := by
      fun_prop
    refine (fields_continuousOn Z).comp_continuous hcg fun p => ?_
    exact ⟨Set.mem_Ici.2 (hR0.le.trans (le_max_right _ _)),
      Set.mem_Ioi.2 (hT0.trans_le (le_max_right _ _))⟩
  have hGb : ∀ n p, dist (G n p) 0 ≤ M := by
    intro n p
    obtain ⟨b1, b2, b3, b4⟩ := hbd _ (le_max_right (r0 d (σ n) + p.2) R0) _
      (le_max_right (σ n + p.1) T0)
    rw [dist_zero_right]
    simp only [hG, fields, norm_prod_le_iff, Real.norm_eq_abs]
    exact ⟨b1, b2, b3, b4⟩
  have hGmod : ∀ ε > 0, ∃ δ > 0, ∀ n p q, dist p q < δ → dist (G n p) (G n q) < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδm⟩ := hmod ε hε
    refine ⟨δ, hδ, fun n p q hpq => ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hpq
    have h1 : |max (r0 d (σ n) + p.2) R0 - max (r0 d (σ n) + q.2) R0| < δ :=
      (abs_max_sub_max_le_abs _ _ _).trans_lt (by
        rw [show r0 d (σ n) + p.2 - (r0 d (σ n) + q.2) = p.2 - q.2 by ring]; exact hpq.2)
    have h2 : |max (σ n + p.1) T0 - max (σ n + q.1) T0| < δ :=
      (abs_max_sub_max_le_abs _ _ _).trans_lt (by
        rw [show σ n + p.1 - (σ n + q.1) = p.1 - q.1 by ring]; exact hpq.1)
    obtain ⟨c1, c2, c3, c4⟩ := hδm _ _ _ _ (le_max_right _ _) (le_max_right _ _)
      (le_max_right _ _) (le_max_right _ _) h1 h2
    simp only [hG, fields, Prod.dist_eq, Real.dist_eq, max_lt_iff]
    exact ⟨c1, c2, c3, c4⟩
  obtain ⟨φ, hφ, f, hf⟩ := exists_subseq_locUnif G hGc 0 M hGb hGmod
  have hσφ : Tendsto (fun n => σ (φ n)) atTop atTop := hσ.comp hφ.tendsto_atTop
  -- unclamped translates
  set T : ℕ → ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun n p =>
    fields Z (r0 d (σ (φ n)) + p.2) (σ (φ n) + p.1) with hT
  have hbig : ∀ a : ℝ, ∀ᶠ n in atTop, a ≤ σ (φ n) ∧ a ≤ r0 d (σ (φ n)) := fun a =>
    (hσφ.eventually (eventually_ge_atTop a)).and ((r0_tendsto d).comp hσφ |>.eventually
      (eventually_ge_atTop a))
  have hTu : ∀ L : ℕ, TendstoUniformlyOn T f atTop (sq L) := by
    intro L
    refine (hf L).congr ?_
    filter_upwards [hbig (R0 + T0 + L)] with n ⟨h1, h2⟩ p hp
    have hp1 := hp.1; have hp2 := hp.2
    simp only [hG, hT]
    rw [max_eq_left (by linarith [hp2.1]), max_eq_left (by linarith [hp1.1])]
  have hTpt : ∀ p, Tendsto (fun n => T n p) atTop (𝓝 (f p)) := fun p =>
    (hTu (⌈max |p.1| |p.2|⌉₊)).tendsto_at (mem_sq_of_le ((le_max_left _ _).trans (Nat.le_ceil _))
      ((le_max_right _ _).trans (Nat.le_ceil _)))
  -- continuity of the limit
  have hfc : Continuous f := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    set L : ℕ := ⌈max |p.1| |p.2|⌉₊ + 1
    have hL1 : |p.1| < L := by
      have := (le_max_left |p.1| |p.2|).trans (Nat.le_ceil (max |p.1| |p.2|))
      simp only [L, Nat.cast_add, Nat.cast_one]; linarith
    have hL2 : |p.2| < L := by
      have := (le_max_right |p.1| |p.2|).trans (Nat.le_ceil (max |p.1| |p.2|))
      simp only [L, Nat.cast_add, Nat.cast_one]; linarith
    have hco := (hf L).continuousOn (Frequently.of_forall fun n => (hGc (φ n)).continuousOn)
    exact hco.continuousAt (sq_mem_nhds hL1 hL2)
  -- a square containing a neighbourhood of (s, z) of size 1
  have hsq : ∀ s z : ℝ, ∃ L : ℕ, ∀ s' z' : ℝ, |s' - s| < 1 → |z' - z| < 1 → (s', z') ∈ sq L := by
    intro s z
    refine ⟨⌈|s| + |z| + 1⌉₊, fun s' z' h1 h2 => mem_sq_of_le ?_ ?_⟩
    · have := Nat.le_ceil (|s| + |z| + 1)
      have := abs_sub_abs_le_abs_sub s' s
      linarith [abs_nonneg z]
    · have := Nat.le_ceil (|s| + |z| + 1)
      have := abs_sub_abs_le_abs_sub z' z
      linarith [abs_nonneg s]
  -- uniform convergence of a component along a line segment
  have hline : ∀ {γ : Type} [UniformSpace γ] (pr : ℝ × ℝ × ℝ × ℝ → γ), UniformContinuous pr →
      ∀ (g : ℝ → ℝ × ℝ) (I : Set ℝ) (L : ℕ), (∀ x ∈ I, g x ∈ sq L) →
      TendstoUniformlyOn (fun n x => pr (T n (g x))) (fun x => pr (f (g x))) atTop I := by
    intro γ _ pr hpr g I L hI
    exact (hpr.comp_tendstoUniformlyOn ((hTu L).comp g)).mono hI
  -- the limit inherits the bound M
  have hfb : ∀ p, ‖f p‖ ≤ M := by
    intro p
    have hp : p ∈ sq ⌈max |p.1| |p.2|⌉₊ :=
      mem_sq_of_le ((le_max_left _ _).trans (Nat.le_ceil _))
        ((le_max_right _ _).trans (Nat.le_ceil _))
    have ht := ((hf _).tendsto_at hp).norm
    refine le_of_tendsto' ht fun n => ?_
    have := hGb (φ n) p
    rwa [dist_zero_right] at this
  have hfb2 : ∀ p, |(f p).2.1| ≤ M ∧ |(f p).2.2.1| ≤ M := by
    intro p
    have h1 := norm_snd_le (f p)
    have h2 := norm_fst_le (f p).2
    have h3 := norm_snd_le (f p).2
    have h4 := norm_fst_le (f p).2.2
    simp only [Real.norm_eq_abs] at h2 h4
    exact ⟨by linarith [hfb p], by linarith [hfb p]⟩
  set U : ℝ → ℝ → ℝ := fun s z => (f (s, z)).1 with hU
  refine ⟨φ, hφ, U, ?_, fun L hL => ?_⟩
  · refine ⟨fun s z => (f (s, z)).2.1, fun s z => (f (s, z)).2.2.1, fun s z => (f (s, z)).2.2.2,
      M, continuous_fst.comp hfc, (continuous_fst.comp continuous_snd).comp hfc,
      (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp hfc,
      (continuous_snd.comp (continuous_snd.comp continuous_snd)).comp hfc, ?_, ?_, ?_, ?_,
      fun s z => hfb2 (s, z)⟩
    · -- ∂_s
      intro s z
      obtain ⟨L, hL⟩ := hsq s z
      have huc := hline (fun v => v.2.1) (uniformContinuous_fst.comp uniformContinuous_snd)
        (fun τ => (τ, z)) (Ioo (s - 1) (s + 1)) L fun τ hτ => hL τ z (by
          rw [abs_lt]; constructor <;> linarith [hτ.1, hτ.2]) (by simp)
      refine hasDerivAt_of_tendstoUniformlyOn (f := fun n τ => Z.uHat (r0 d (σ (φ n)) + z)
        (σ (φ n) + τ)) isOpen_Ioo huc ?_ (fun τ _ => (continuous_fst.tendsto _).comp
          (hTpt (τ, z))) ⟨by linarith, by linarith⟩
      filter_upwards [hbig (|s| + |z| + 2)] with n ⟨h1, h2⟩ τ hτ
      refine HasDerivAt.comp_const_add (σ (φ n)) τ (Z.hasDeriv_t _ ?_ _ ?_)
      · linarith [neg_abs_le s, neg_abs_le z, abs_nonneg s, abs_nonneg z]
      · show 0 < σ (φ n) + τ
        linarith [neg_abs_le s, neg_abs_le z, abs_nonneg s, abs_nonneg z, hτ.1]
    · -- ∂_z
      intro s z
      obtain ⟨L, hL⟩ := hsq s z
      have huc := hline (fun v => v.2.2.1)
        (uniformContinuous_fst.comp (uniformContinuous_snd.comp uniformContinuous_snd))
        (fun x => (s, x)) (Ioo (z - 1) (z + 1)) L fun x hx => hL s x (by simp) (by
          rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
      refine hasDerivAt_of_tendstoUniformlyOn (f := fun n x => Z.uHat (r0 d (σ (φ n)) + x)
        (σ (φ n) + s)) isOpen_Ioo huc ?_ (fun x _ => (continuous_fst.tendsto _).comp
          (hTpt (s, x))) ⟨by linarith, by linarith⟩
      filter_upwards [hbig (|s| + |z| + 2)] with n ⟨h1, h2⟩ x hx
      have hy : 0 < r0 d (σ (φ n)) + x := by linarith [neg_abs_le s, neg_abs_le z, abs_nonneg s, abs_nonneg z, hx.1]
      refine HasDerivAt.comp_const_add (r0 d (σ (φ n))) x
        ((Z.hasDeriv_y _ hy.le _ ?_).hasDerivAt (Ici_mem_nhds hy))
      linarith [neg_abs_le s, neg_abs_le z, abs_nonneg s, abs_nonneg z]
    · -- ∂_zz
      intro s z
      obtain ⟨L, hL⟩ := hsq s z
      have huc := hline (fun v => v.2.2.2)
        (uniformContinuous_snd.comp (uniformContinuous_snd.comp uniformContinuous_snd))
        (fun x => (s, x)) (Ioo (z - 1) (z + 1)) L fun x hx => hL s x (by simp) (by
          rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
      refine hasDerivAt_of_tendstoUniformlyOn (f := fun n x => Z.uHat_y (r0 d (σ (φ n)) + x)
        (σ (φ n) + s)) isOpen_Ioo huc ?_ (fun x _ =>
          ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp
          (hTpt (s, x))) ⟨by linarith, by linarith⟩
      filter_upwards [hbig (|s| + |z| + 2)] with n ⟨h1, h2⟩ x hx
      have hy : 0 < r0 d (σ (φ n)) + x := by linarith [neg_abs_le s, neg_abs_le z, abs_nonneg s, abs_nonneg z, hx.1]
      refine HasDerivAt.comp_const_add (r0 d (σ (φ n))) x (Z.hasDeriv_yy _ hy _ ?_)
      linarith [neg_abs_le s, neg_abs_le z, abs_nonneg s, abs_nonneg z]
    · -- the PDE in the limit
      intro s z
      have h := hTpt (s, z)
      have h0 : Tendsto (fun n => (T n (s, z)).1) atTop (𝓝 (f (s, z)).1) :=
        (continuous_fst.tendsto _).comp h
      have h1 : Tendsto (fun n => (T n (s, z)).2.1) atTop (𝓝 (f (s, z)).2.1) :=
        ((continuous_fst.comp continuous_snd).tendsto _).comp h
      have h2 : Tendsto (fun n => (T n (s, z)).2.2.1) atTop (𝓝 (f (s, z)).2.2.1) :=
        ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp h
      have h3 : Tendsto (fun n => (T n (s, z)).2.2.2) atTop (𝓝 (f (s, z)).2.2.2) :=
        ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp h
      have hc : Tendsto (fun n => ((d : ℝ) - 1) / (r0 d (σ (φ n)) + z)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ z ((r0_tendsto d).comp hσφ))
      have hrhs := ((h3.add (hc.mul h2)).add h0).sub (h0.pow 2)
      rw [zero_mul, add_zero] at hrhs
      refine tendsto_nhds_unique h1 (hrhs.congr' ?_)
      filter_upwards [hbig (|s| + |z| + 1)] with n ⟨hn1, hn2⟩
      have hr : 0 < r0 d (σ (φ n)) + z := by linarith [neg_abs_le z, abs_nonneg s]
      have hτ : 0 < σ (φ n) + s := by linarith [neg_abs_le s, abs_nonneg z]
      simp only [hT, fields]
      rw [static_pde Z hr hτ]
  · -- uniform convergence of the translates on the squares
    have hsub : Icc (-L) L ×ˢ Icc (-L) L ⊆ sq ⌈L⌉₊ := by
      rintro p ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
      have := Nat.le_ceil L
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    exact (uniformContinuous_fst.comp_tendstoUniformlyOn (hTu ⌈L⌉₊)).mono hsub

/-- **Interior estimate + Liouville + bounds ⇒ static core.** -/
theorem staticCore_of_interiorEst {d : ℕ} (W : CriticalKPPWave) (Z : FKPPSol L1 d)
    (hZ1 : ∀ r ≥ 0, ∀ σ ≥ 0, Z.uHat r σ ≤ 1)
    (hfront : StaticFrontBounds d Z) (hbehind : StaticBehind d Z) (htail : StaticTail d Z)
    (hest : StaticInteriorEst d Z) (hlio : KPPLiouville W) : StaticCore d W Z :=
  staticCore_of_limit W Z hZ1 hfront hbehind htail (compactness_of_interiorEst Z hest) hlio

end GrowingHost.SatConv
