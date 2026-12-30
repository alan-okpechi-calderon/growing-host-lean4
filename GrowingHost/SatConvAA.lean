/-
  GrowingHost/SatConvAA.lean

  A sequential Arzelà–Ascoli lemma on ℝ² with a diagonal extraction: a uniformly bounded,
  uniformly equicontinuous sequence of continuous maps ℝ × ℝ → β (β proper) has a subsequence
  converging uniformly on every square [-L, L]².  (Mathlib's `BoundedContinuousFunction.arzela_ascoli`
  on each square, Tychonoff on the countable product, and sequential compactness of the
  first-countable product.)

  Zero `sorry`, zero `axiom`.
-/
import Mathlib

open Set Filter Topology

noncomputable section

namespace GrowingHost.SatConv

/-- The square [-L, L]² (L a natural number). -/
def sq (L : ℕ) : Set (ℝ × ℝ) := Icc (-(L : ℝ)) L ×ˢ Icc (-(L : ℝ)) L

lemma isCompact_sq (L : ℕ) : IsCompact (sq L) := isCompact_Icc.prod isCompact_Icc

instance (L : ℕ) : CompactSpace (sq L) := isCompact_iff_compactSpace.1 (isCompact_sq L)

lemma mem_sq_of_le {p : ℝ × ℝ} {L : ℕ} (h1 : |p.1| ≤ L) (h2 : |p.2| ≤ L) : p ∈ sq L :=
  ⟨abs_le.1 h1, abs_le.1 h2⟩

lemma sq_mono {L L' : ℕ} (h : L ≤ L') : sq L ⊆ sq L' := by
  have h' : (L : ℝ) ≤ L' := Nat.cast_le.2 h
  rintro p ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Sequential Arzelà–Ascoli on ℝ² with diagonal extraction.** -/
theorem exists_subseq_locUnif {β : Type*} [MetricSpace β] [ProperSpace β]
    (F : ℕ → ℝ × ℝ → β) (hc : ∀ n, Continuous (F n)) (b : β) (M : ℝ)
    (hb : ∀ n p, dist (F n p) b ≤ M)
    (hmod : ∀ ε > 0, ∃ δ > 0, ∀ n p q, dist p q < δ → dist (F n p) (F n q) < ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℝ × ℝ → β,
      ∀ L : ℕ, TendstoUniformlyOn (fun n => F (φ n)) f atTop (sq L) := by
  -- restrictions as bounded continuous functions on the squares
  let R : ∀ L : ℕ, ℕ → BoundedContinuousFunction (sq L) β := fun L n =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x => F n x, (hc n).comp continuous_subtype_val⟩
  have hR : ∀ L n (x : sq L), R L n x = F n x := fun L n x => rfl
  let A : ∀ L : ℕ, Set (BoundedContinuousFunction (sq L) β) := fun L => Set.range (R L)
  have hAc : ∀ L, IsCompact (closure (A L)) := by
    intro L
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall b M) (isCompact_closedBall b M)
      (A L) ?_ ?_
    · rintro f x ⟨n, rfl⟩
      exact Metric.mem_closedBall.2 (hb n x)
    · intro x₀
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      obtain ⟨δ, hδ, hδF⟩ := hmod ε hε
      filter_upwards [Metric.ball_mem_nhds x₀ hδ] with x hx
      rintro ⟨f, n, rfl⟩
      have hx' : dist (x₀ : ℝ × ℝ) x < δ := by
        rw [dist_comm]; exact hx
      exact hδF n _ _ hx'
  -- the product space and Tychonoff
  let X := ∀ L : ℕ, BoundedContinuousFunction (sq L) β
  let S : Set X := Set.univ.pi fun L => closure (A L)
  have hS : IsCompact S := isCompact_univ_pi hAc
  let x : ℕ → X := fun n L => R L n
  have hx : ∀ n, x n ∈ S := fun n L _ => subset_closure ⟨n, rfl⟩
  obtain ⟨a, -, φ, hφ, hlim⟩ := hS.tendsto_subseq hx
  have hlimL : ∀ L, Tendsto (fun n => R L (φ n)) atTop (𝓝 (a L)) := fun L =>
    tendsto_pi_nhds.1 hlim L
  -- pointwise limits
  have hpt : ∀ L (y : sq L), Tendsto (fun n => F (φ n) y) atTop (𝓝 (a L y)) := by
    intro L y
    have := ((BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (hlimL L)).tendsto_at y)
    simpa [hR] using this
  -- consistency of the limits
  have hcons : ∀ L L' (y : ℝ × ℝ) (h : y ∈ sq L) (h' : y ∈ sq L'), a L ⟨y, h⟩ = a L' ⟨y, h'⟩ :=
    fun L L' y h h' => tendsto_nhds_unique (hpt L ⟨y, h⟩) (hpt L' ⟨y, h'⟩)
  -- the limit function
  let Lp : ℝ × ℝ → ℕ := fun p => ⌈max |p.1| |p.2|⌉₊
  have hLp : ∀ p, p ∈ sq (Lp p) := fun p =>
    mem_sq_of_le ((le_max_left _ _).trans (Nat.le_ceil _))
      ((le_max_right _ _).trans (Nat.le_ceil _))
  let f : ℝ × ℝ → β := fun p => a (Lp p) ⟨p, hLp p⟩
  refine ⟨φ, hφ, f, fun L => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hu := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (hlimL L))
  rw [Metric.tendstoUniformly_iff] at hu
  filter_upwards [hu ε hε] with n hn y hy
  have h1 := hn ⟨y, hy⟩
  have e : f y = a L ⟨y, hy⟩ := hcons _ _ y _ _
  rw [e]
  simpa [hR] using h1

end GrowingHost.SatConv
