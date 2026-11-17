module

public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.MetricGeometry

universe u v

variable {M : Type u} [m : MetricSpace M]

def scaledSplittingRank (ρ : M → ℝ) (hρ : ∀ p, 0 < ρ p) (β : ℕ → ℝ) (p : M) : ℕ :=
  @splittingRank.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p β 3

def scaledSplittingStratum (ρ : M → ℝ) (hρ : ∀ p, 0 < ρ p) (β : ℕ → ℝ)
    (k : Fin 4) : Set M := {p | scaledSplittingRank.{u, v} ρ hρ β p = k.val}

def rankZeroProductIsometry (X : Type u) [MetricSpace X] :
    X ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin 0) × X) :=
  (IsometryEquiv.withLpUniqueProd 2 (EuclideanSpace ℝ (Fin 0)) X).symm

theorem scaledSplittingRank_le (ρ : M → ℝ) (hρ : ∀ p, 0 < ρ p) (β : ℕ → ℝ)
    (p : M) : scaledSplittingRank.{u, v} ρ hρ β p ≤ 3 :=
  @splittingRank_le.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p β 3

theorem scaledSplittingRank_eq_iff {ρ : M → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ}
    {p : M} {k : ℕ} : scaledSplittingRank.{u, v} ρ hρ β p = k ↔ k ≤ 3 ∧
      (k ≠ 0 → @HasEuclideanSplitting.{u, v} M
        (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p k (β k)) ∧
      ∀ j, k < j → j ≤ 3 → ¬ @HasEuclideanSplitting.{u, v} M
        (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p j (β j) :=
  @splittingRank_eq_iff.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p β 3 k

theorem scaledSplittingStrata_cover (ρ : M → ℝ) (hρ : ∀ p, 0 < ρ p) (β : ℕ → ℝ) :
    (⋃ k : Fin 4, scaledSplittingStratum.{u, v} ρ hρ β k) = univ := by
  apply eq_univ_of_forall
  intro p
  exact mem_iUnion.mpr ⟨⟨scaledSplittingRank.{u, v} ρ hρ β p,
    Nat.lt_succ_of_le (scaledSplittingRank_le ρ hρ β p)⟩, rfl⟩

theorem scaledSplittingStrata_disjoint (ρ : M → ℝ) (hρ : ∀ p, 0 < ρ p) (β : ℕ → ℝ)
    {j k : Fin 4} (hjk : j ≠ k) :
    Disjoint (scaledSplittingStratum.{u, v} ρ hρ β j)
      (scaledSplittingStratum.{u, v} ρ hρ β k) := by
  apply disjoint_left.mpr
  intro p hp hq
  exact hjk (Fin.ext (hp.symm.trans hq))

theorem splittingRank_le_two_of_no_three (p : M) (β : ℕ → ℝ)
    (h : ¬ HasEuclideanSplitting.{u, v} p 3 (β 3)) :
    splittingRank.{u, v} p β 3 ≤ 2 := by
  have hle := splittingRank_le.{u, v} p β 3
  have hne : splittingRank.{u, v} p β 3 ≠ 3 := by
    intro heq
    exact h (((splittingRank_eq_iff.{u, v} p β 3 3).mp heq).2.1 (by decide))
  omega

section RankAdapters

variable {M : Type u} [m : MetricSpace M] {ρ : M → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {p : M}

theorem scaledSplittingRank_eq_one
    (h1 : @HasEuclideanSplitting.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 1 (β 1))
    (not_two : ¬ @HasEuclideanSplitting.{u, v} M
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 2 (β 2))
    (not_three : ¬ @HasEuclideanSplitting.{u, v} M
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 3 (β 3)) :
    scaledSplittingRank.{u, v} ρ hρ β p = 1 := by
  refine scaledSplittingRank_eq_iff.{u, v}.mpr ⟨by norm_num, fun _ => h1, fun j hj hj3 => ?_⟩
  obtain rfl | rfl : j = 2 ∨ j = 3 := by omega
  · exact not_two
  · exact not_three

theorem scaledSplittingRank_le_one
    (not_two : ¬ @HasEuclideanSplitting.{u, v} M
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 2 (β 2))
    (not_three : ¬ @HasEuclideanSplitting.{u, v} M
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 3 (β 3)) :
    scaledSplittingRank.{u, v} ρ hρ β p ≤ 1 := by
  have hle := scaledSplittingRank_le.{u, v} ρ hρ β p
  have hk := (scaledSplittingRank_eq_iff.{u, v} (ρ := ρ) (hρ := hρ) (β := β) (p := p)
    (k := scaledSplittingRank.{u, v} ρ hρ β p)).mp rfl
  by_contra hgt
  obtain h2 | h3 : scaledSplittingRank.{u, v} ρ hρ β p = 2 ∨
      scaledSplittingRank.{u, v} ρ hρ β p = 3 := by omega
  · have hs := hk.2.1 (by omega)
    rw [h2] at hs
    exact not_two hs
  · have hs := hk.2.1 (by omega)
    rw [h3] at hs
    exact not_three hs

theorem scaledSplittingRank_eq_two
    (h2 : @HasEuclideanSplitting.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 2 (β 2))
    (not_three : ¬ @HasEuclideanSplitting.{u, v} M
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 3 (β 3)) :
    scaledSplittingRank.{u, v} ρ hρ β p = 2 := by
  refine scaledSplittingRank_eq_iff.{u, v}.mpr ⟨by norm_num, fun _ => h2, fun j hj hj3 => ?_⟩
  obtain rfl : j = 3 := by omega
  exact not_three

theorem scaledSplittingRank_le_two
    (not_three : ¬ @HasEuclideanSplitting.{u, v} M
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 3 (β 3)) :
    scaledSplittingRank.{u, v} ρ hρ β p ≤ 2 := by
  have hle := scaledSplittingRank_le.{u, v} ρ hρ β p
  have hk := (scaledSplittingRank_eq_iff.{u, v} (ρ := ρ) (hρ := hρ) (β := β) (p := p)
    (k := scaledSplittingRank.{u, v} ρ hρ β p)).mp rfl
  by_contra hgt
  have h3 : scaledSplittingRank.{u, v} ρ hρ β p = 3 := by omega
  have hs := hk.2.1 (by omega)
  rw [h3] at hs
  exact not_three hs

theorem scaledSplittingRank_eq_one_of_exclusions {M : Type u} [m : MetricSpace M]
    {ρ : M → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {p : M}
    (h0 : scaledSplittingRank.{u, v} ρ hρ β p ≠ 0)
    (h2 : ¬ @HasEuclideanSplitting.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 2 (β 2))
    (h3 : ¬ @HasEuclideanSplitting.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 3 (β 3)) :
    p ∈ scaledSplittingStratum.{u, v} ρ hρ β 1 := by
  have hle := scaledSplittingRank_le.{u, v} ρ hρ β p
  have hspl := (scaledSplittingRank_eq_iff.{u, v}.mp rfl).2.1 h0
  change scaledSplittingRank.{u, v} ρ hρ β p = 1
  generalize hk : scaledSplittingRank.{u, v} ρ hρ β p = k at hle hspl h0
  interval_cases k
  · exact absurd rfl h0
  · rfl
  · exact absurd hspl h2
  · exact absurd hspl h3

end RankAdapters

end DifferentialGeometry.MetricGeometry
