/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

@[expose] public section

/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/

section BesicovitchBody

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

end BesicovitchBody

open Metric Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Covering

variable {X ι : Type*} [PseudoMetricSpace X]

theorem exists_fiveTimesCovering
    (B : Set ι) (c : ι → X) (r : ι → ℝ)
    (hr : ∀ i ∈ B, 0 ≤ r i) (R : ℝ)
    (hR : ∀ i ∈ B, diam (closedBall (c i) (r i)) ≤ R) :
    ∃ D ⊆ B,
      D.PairwiseDisjoint (fun i => closedBall (c i) (r i)) ∧
      ∀ i ∈ B, ∃ j ∈ D,
        (closedBall (c i) (r i) ∩ closedBall (c j) (r j)).Nonempty ∧
        diam (closedBall (c i) (r i)) ≤ 2 * diam (closedBall (c j) (r j)) ∧
        closedBall (c i) (r i) ⊆ closedBall (c j) (5 * r j) := by
  obtain ⟨D, hDB, hdisj, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement
      (fun i => closedBall (c i) (r i)) B
      (fun i => diam (closedBall (c i) (r i))) 2 (by norm_num)
      (fun _ _ => diam_nonneg) R hR
      (fun i hi => ⟨c i, mem_closedBall_self (hr i hi)⟩)
  refine ⟨D, hDB, hdisj, fun i hi => ?_⟩
  obtain ⟨j, hj, hij, hdiam⟩ := hcover i hi
  refine ⟨j, hj, hij, hdiam, fun z hz => ?_⟩
  obtain ⟨w, hwi, hwj⟩ := hij
  have hzw := dist_le_diam_of_mem isBounded_closedBall hz hwi
  have hrj := hr j (hDB hj)
  have hdj : diam (closedBall (c j) (r j)) ≤ 2 * r j :=
    diam_le_of_forall_dist_le (by positivity) fun y hy z hz =>
      (dist_triangle y (c j) z).trans (by
        have hy' := mem_closedBall.mp hy
        have hz' := mem_closedBall.mp hz
        rw [dist_comm (c j) z]
        linarith)
  have hwj' := mem_closedBall.mp hwj
  have htri := dist_triangle z w (c j)
  rw [mem_closedBall]
  linarith

theorem fiveTimesCovering_covers
    (B D : Set ι) (c : ι → X) (r : ι → ℝ)
    (hcover : ∀ i ∈ B, ∃ j ∈ D,
      closedBall (c i) (r i) ⊆ closedBall (c j) (5 * r j)) :
    (⋃ i ∈ B, closedBall (c i) (r i)) ⊆
      ⋃ j ∈ D, closedBall (c j) (5 * r j) := by
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
  obtain ⟨j, hj, hij⟩ := hcover i hi
  exact mem_iUnion₂.mpr ⟨j, hj, hij hxi⟩

theorem fiveTimesCovering_finite_remainder
    (A : Set X) (B D : Set ι) (c : ι → X) (r : ι → ℝ)
    (hfine : ∀ x ∈ A, ∀ ε > 0, ∃ i ∈ B,
      x ∈ closedBall (c i) (r i) ∧ diam (closedBall (c i) (r i)) < ε)
    (hcover : ∀ i ∈ B, ∃ j ∈ D,
      (closedBall (c i) (r i) ∩ closedBall (c j) (r j)).Nonempty ∧
      closedBall (c i) (r i) ⊆ closedBall (c j) (5 * r j))
    (F : Finset ι) :
    A \ (⋃ j ∈ F, closedBall (c j) (r j)) ⊆
      ⋃ j ∈ D \ (F : Set ι), closedBall (c j) (5 * r j) := by
  classical
  intro x hx
  have hclosed : IsClosed (⋃ j ∈ F, closedBall (c j) (r j)) :=
    isClosed_biUnion_finset fun _ _ => isClosed_closedBall
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds hx.2)
  obtain ⟨i, hi, hxi, hdiam⟩ := hfine x hx.1 ε hε
  have hiout : closedBall (c i) (r i) ⊆
      (⋃ j ∈ F, closedBall (c j) (r j))ᶜ := by
    intro y hy
    exact hball ((dist_le_diam_of_mem isBounded_closedBall hy hxi).trans_lt hdiam)
  obtain ⟨j, hj, hij, hsub⟩ := hcover i hi
  refine mem_iUnion₂.mpr ⟨j, ⟨hj, ?_⟩, hsub hxi⟩
  intro hjF
  obtain ⟨y, hyi, hyj⟩ := hij
  exact hiout hyi (mem_iUnion₂.mpr ⟨j, hjF, hyj⟩)

def HasSymmetricVitaliProperty (μ : MeasureTheory.OuterMeasure X) : Prop :=
  ∀ (A : Set X), μ A < ∞ → ∀ (B : Set (X × ℝ)),
    (∀ b ∈ B, b.1 ∈ A ∧ 0 < b.2) →
    (∀ x ∈ A, ∀ ε > 0, ∃ r ∈ Set.Ioo 0 ε, (x, r) ∈ B) →
    ∃ D ⊆ B, D.Countable ∧
      D.PairwiseDisjoint (fun b => closedBall b.1 b.2) ∧
      μ (A \ ⋃ b ∈ D, closedBall b.1 b.2) = 0

end DifferentialGeometry.Analysis.GeometricMeasure.Covering
