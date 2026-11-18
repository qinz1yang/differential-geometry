/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

@[expose] public section

open MeasureTheory Metric Set

namespace DifferentialGeometry.Analysis.GeometricMeasure.Covering

theorem besicovitch_covering (n : ℕ) :
    ∃ N : ℕ, ∀ B : Set (EuclideanSpace ℝ (Fin n) × ℝ),
      (∀ b ∈ B, 0 < b.2) → BddAbove (Prod.snd '' B) →
      ∃ D : Fin N → Set (EuclideanSpace ℝ (Fin n) × ℝ),
        (∀ j, D j ⊆ B) ∧
        (∀ j, (D j).PairwiseDisjoint (fun b => closedBall b.1 b.2)) ∧
        Prod.fst '' B ⊆ ⋃ j, ⋃ b ∈ D j, closedBall b.1 b.2 := by
  refine ⟨Besicovitch.multiplicity (EuclideanSpace ℝ (Fin n)), fun B hpos ⟨R, hR⟩ => ?_⟩
  let P : Besicovitch.BallPackage (↥B) (EuclideanSpace ℝ (Fin n)) :=
    { c := fun b => b.1.1
      r := fun b => b.1.2
      rpos := fun b => hpos b b.2
      r_bound := R
      r_le := fun b => hR (mem_image_of_mem Prod.snd b.2) }
  obtain ⟨D, hdisj, hcover⟩ := Besicovitch.exist_disjoint_covering_families
    (Besicovitch.one_lt_goodτ (EuclideanSpace ℝ (Fin n)))
    (Besicovitch.isEmpty_satelliteConfig_multiplicity (EuclideanSpace ℝ (Fin n))) P
  refine ⟨fun j => Subtype.val '' D j, fun j => image_subset_iff.2 fun b _ => b.2,
    fun j => Subtype.val_injective.injOn.pairwiseDisjoint_image.2 (hdisj j), ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover ⟨⟨b, hb⟩, rfl⟩)
  obtain ⟨i, hi, hbi⟩ := mem_iUnion₂.1 hj
  exact mem_iUnion.2 ⟨j, mem_iUnion₂.2
    ⟨i, mem_image_of_mem Subtype.val hi, ball_subset_closedBall hbi⟩⟩

end DifferentialGeometry.Analysis.GeometricMeasure.Covering
