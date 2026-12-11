module

public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata.Defs
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank
public import DifferentialGeometry.Geometry.Metric.Approximation.RealSplitting
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale

public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Geometry.Metric.Approximation

universe u v

variable {M : Type u} [m : MetricSpace M]

theorem scaledSplittingRank_le (ρ : M → ℝ) (hρ : ∀ p, 0 < ρ p) (β : ℕ → ℝ)
    (p : M) : SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β p ≤ 3 :=
  @splittingRank_le.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p β 3

theorem scaledSplittingRank_eq_iff {ρ : M → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ}
    {p : M} {k : ℕ} : SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β p = k ↔ k ≤ 3 ∧
      (k ≠ 0 → @SplittingRank.HasEuclideanSplitting.{u, v} M
        (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p k (β k)) ∧
      ∀ j, k < j → j ≤ 3 → ¬ @SplittingRank.HasEuclideanSplitting.{u, v} M
        (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p j (β j) :=
  @splittingRank_eq_iff.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p β 3 k

theorem scaledSplittingStrata_cover (ρ : M → ℝ) (hρ : ∀ p, 0 < ρ p) (β : ℕ → ℝ) :
    (⋃ k : Fin 4, SplittingRankStrata.scaledSplittingStratum.{u, v} ρ hρ β k) = univ := by
  apply eq_univ_of_forall
  intro p
  exact mem_iUnion.mpr ⟨⟨SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β p,
    Nat.lt_succ_of_le (scaledSplittingRank_le ρ hρ β p)⟩, rfl⟩

theorem scaledSplittingStrata_disjoint (ρ : M → ℝ) (hρ : ∀ p, 0 < ρ p) (β : ℕ → ℝ)
    {j k : Fin 4} (hjk : j ≠ k) :
    Disjoint (SplittingRankStrata.scaledSplittingStratum.{u, v} ρ hρ β j)
      (SplittingRankStrata.scaledSplittingStratum.{u, v} ρ hρ β k) := by
  apply disjoint_left.mpr
  intro p hp hq
  exact hjk (Fin.ext (hp.symm.trans hq))

theorem splittingRank_le_two_of_no_three (p : M) (β : ℕ → ℝ)
    (h : ¬ SplittingRank.HasEuclideanSplitting.{u, v} p 3 (β 3)) :
    SplittingRank.splittingRank.{u, v} p β 3 ≤ 2 := by
  have hle := splittingRank_le.{u, v} p β 3
  have hne : SplittingRank.splittingRank.{u, v} p β 3 ≠ 3 := by
    intro heq
    exact h (((splittingRank_eq_iff.{u, v} p β 3 3).mp heq).2.1 (by decide))
  omega

section RankAdapters

variable {M : Type u} [m : MetricSpace M] {ρ : M → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {p : M}

theorem scaledSplittingRank_eq_one
    (h1 : @SplittingRank.HasEuclideanSplitting.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 1 (β 1))
    (not_two : ¬ @SplittingRank.HasEuclideanSplitting.{u, v} M
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 2 (β 2))
    (not_three : ¬ @SplittingRank.HasEuclideanSplitting.{u, v} M
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 3 (β 3)) :
    SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β p = 1 := by
  refine scaledSplittingRank_eq_iff.{u, v}.mpr ⟨by norm_num, fun _ => h1, fun j hj hj3 => ?_⟩
  obtain rfl | rfl : j = 2 ∨ j = 3 := by omega
  · exact not_two
  · exact not_three

theorem scaledSplittingRank_le_one
    (not_two : ¬ @SplittingRank.HasEuclideanSplitting.{u, v} M
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 2 (β 2))
    (not_three : ¬ @SplittingRank.HasEuclideanSplitting.{u, v} M
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 3 (β 3)) :
    SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β p ≤ 1 := by
  have hle := scaledSplittingRank_le.{u, v} ρ hρ β p
  have hk := (scaledSplittingRank_eq_iff.{u, v} (ρ := ρ) (hρ := hρ) (β := β) (p := p)
    (k := SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β p)).mp rfl
  by_contra hgt
  obtain h2 | h3 : SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β p = 2 ∨
      SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β p = 3 := by omega
  · have hs := hk.2.1 (by omega)
    rw [h2] at hs
    exact not_two hs
  · have hs := hk.2.1 (by omega)
    rw [h3] at hs
    exact not_three hs

theorem scaledSplittingRank_eq_two
    (h2 : @SplittingRank.HasEuclideanSplitting.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 2 (β 2))
    (not_three : ¬ @SplittingRank.HasEuclideanSplitting.{u, v} M
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 3 (β 3)) :
    SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β p = 2 := by
  refine scaledSplittingRank_eq_iff.{u, v}.mpr ⟨by norm_num, fun _ => h2, fun j hj hj3 => ?_⟩
  obtain rfl : j = 3 := by omega
  exact not_three

theorem scaledSplittingRank_le_two
    (not_three : ¬ @SplittingRank.HasEuclideanSplitting.{u, v} M
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 3 (β 3)) :
    SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β p ≤ 2 := by
  have hle := scaledSplittingRank_le.{u, v} ρ hρ β p
  have hk := (scaledSplittingRank_eq_iff.{u, v} (ρ := ρ) (hρ := hρ) (β := β) (p := p)
    (k := SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β p)).mp rfl
  by_contra hgt
  have h3 : SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β p = 3 := by omega
  have hs := hk.2.1 (by omega)
  rw [h3] at hs
  exact not_three hs

theorem scaledSplittingRank_eq_one_of_exclusions {M : Type u} [m : MetricSpace M]
    {ρ : M → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {p : M}
    (h0 : SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β p ≠ 0)
    (h2 : ¬ @SplittingRank.HasEuclideanSplitting.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 2 (β 2))
    (h3 : ¬ @SplittingRank.HasEuclideanSplitting.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 3 (β 3)) :
    p ∈ SplittingRankStrata.scaledSplittingStratum.{u, v} ρ hρ β 1 := by
  have hle := scaledSplittingRank_le.{u, v} ρ hρ β p
  have hspl := (scaledSplittingRank_eq_iff.{u, v}.mp rfl).2.1 h0
  change SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β p = 1
  generalize hk : SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β p = k at hle hspl h0
  interval_cases k
  · exact absurd rfl h0
  · rfl
  · exact absurd hspl h2
  · exact absurd hspl h3

end RankAdapters

theorem hasEuclideanSplitting_of_mem_scaledSplittingStratum_two {M : Type u}
    [m : MetricSpace M] {ρ : M → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {p : M}
    (hp : p ∈ SplittingRankStrata.scaledSplittingStratum.{u, v} ρ hρ β 2) :
    @SplittingRank.HasEuclideanSplitting.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 2 (β 2) :=
  @hasEuclideanSplitting_of_splittingRank_eq M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p β 3 2
    (by norm_num) hp

theorem mem_scaledSplittingStratum_two_of_plane_approx {M : Type u} [m : MetricSpace M]
    {ρ : M → ℝ} (hρ : ∀ y, 0 < ρ y) {β : ℕ → ℝ} {x : M}
    (hΦ : Nonempty (@KleinerLottApproximation.KleinerLottApprox M (WithLp 2 (ℝ × ℝ))
      (m.rescale (ρ x)⁻¹ (inv_pos.mpr (hρ x))) _ x (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) (β 2)))
    (h3 : ¬ @SplittingRank.HasEuclideanSplitting.{u, v} M (m.rescale (ρ x)⁻¹ (inv_pos.mpr (hρ x))) x 3
      (β 3)) :
    x ∈ SplittingRankStrata.scaledSplittingStratum.{u, v} ρ hρ β 2 := by
  obtain ⟨Φ⟩ := hΦ
  change SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β x = 2
  refine scaledSplittingRank_eq_iff.{u, v}.mpr ⟨by norm_num, fun _ =>
    @hasEuclideanSplitting_two_of_plane_approximation.{u, v} M
      (m.rescale (ρ x)⁻¹ (inv_pos.mpr (hρ x))) x (β 2) Φ, fun j hj hj3 => ?_⟩
  obtain rfl : j = 3 := by omega
  exact h3

theorem hasEuclideanSplitting_two_and_not_mem_of_mem_two {M : Type u} [m : MetricSpace M]
    {ρ : M → ℝ} {hρ : ∀ y, 0 < ρ y} {β : ℕ → ℝ} {x : M}
    (hx : x ∈ SplittingRankStrata.scaledSplittingStratum.{u, v} ρ hρ β 2) :
    @SplittingRank.HasEuclideanSplitting.{u, v} M (m.rescale (ρ x)⁻¹ (inv_pos.mpr (hρ x))) x 2 (β 2) ∧
      ∀ k : Fin 4, k ≠ 2 → x ∉ SplittingRankStrata.scaledSplittingStratum.{u, v} ρ hρ β k := by
  have hrank : SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β x = 2 := hx
  exact ⟨(scaledSplittingRank_eq_iff.{u, v}.mp hrank).2.1 (by norm_num),
    fun k hk hk' => disjoint_left.mp (scaledSplittingStrata_disjoint.{u, v} ρ hρ β hk) hk' hx⟩

theorem not_hasEuclideanSplitting_three_of_rank_le_two {X : Type} [mX : MetricSpace X]
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {x : X}
    (h : SplittingRankStrata.scaledSplittingRank.{0, 0} ρ hρ β x ≤ 2) :
    ¬ @SplittingRank.HasEuclideanSplitting.{0, 0} X (mX.rescale (ρ x)⁻¹ (inv_pos.mpr (hρ x))) x 3 (β 3) :=
  fun h3 => by
    have h' := @le_splittingRank.{0, 0} X (mX.rescale (ρ x)⁻¹ (inv_pos.mpr (hρ x))) x β 3 3 le_rfl
      h3
    change @SplittingRank.splittingRank.{0, 0} X (mX.rescale (ρ x)⁻¹ (inv_pos.mpr (hρ x))) x β 3 ≤ 2 at h
    omega

end DifferentialGeometry.Geometry.Metric.Approximation
