module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CollarGermAdapter
public import DifferentialGeometry.Topology.Manifold.CollarStretch
public import DifferentialGeometry.Topology.Manifold.CollarFamily
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.Finite.Sum
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Order.OrderClosed
public import DifferentialGeometry.Topology.Manifold.Collar

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff

universe u v

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

private def surgeryClampedHalfPoint (s : {r : ℝ // 0 ≤ r}) : EuclideanHalfSpace 1 :=
  halfSpaceOneLift (min (s : ℝ) (1 / 2))

private theorem surgeryClampedHalfPoint_coord (s : {r : ℝ // 0 ≤ r}) :
    (surgeryClampedHalfPoint s).1 0 = min (s : ℝ) (1 / 2) := by
  change max (min (s : ℝ) (1 / 2)) 0 = min (s : ℝ) (1 / 2)
  exact max_eq_left (le_min s.property (by norm_num))

private theorem surgeryClampedHalfPoint_continuous : Continuous surgeryClampedHalfPoint :=
  continuous_lift.comp (continuous_subtype_val.min continuous_const)

private theorem surgeryClampedHalfPoint_zero :
    surgeryClampedHalfPoint 0 = halfZero := by
  change halfSpaceOneLift (min (0 : ℝ) (1 / 2)) = halfZero
  norm_num
  exact (halfSpaceOneLift_coord halfZero).trans rfl

private theorem shrinkHalfCollar_target_eq_image
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (c : PartialDiffeomorph halfCollarModel I
      (Torus × EuclideanHalfSpace 1) X ∞)
    (hs : c.source = halfCollarSource) :
    (shrinkHalfCollar hδ c).target =
      c '' {p : Torus × EuclideanHalfSpace 1 | p.2.1 0 < δ} := by
  ext y
  constructor
  · intro hy
    let p := (shrinkHalfCollar hδ c).symm y
    have hp : p ∈ (shrinkHalfCollar hδ c).source :=
      (shrinkHalfCollar hδ c).map_target' hy
    have hp1 : p.2.1 0 < 1 := by
      rwa [shrinkHalfCollar_source hδ hδ1 hs] at hp
    refine ⟨(p.1, halfSpaceScale hδ p.2), halfSpaceScale_lt hδ hp1, ?_⟩
    have hright : shrinkHalfCollar hδ c p = y :=
      (shrinkHalfCollar hδ c).right_inv' hy
    rw [← hright, shrinkHalfCollar_apply]
  · rintro ⟨q, hq, rfl⟩
    let p : Torus × EuclideanHalfSpace 1 := (q.1, (halfSpaceScale hδ).symm q.2)
    have hcoord : δ * ((halfSpaceScale hδ).symm q.2).1 0 = q.2.1 0 := by
      have h := halfSpaceScale_coord hδ ((halfSpaceScale hδ).symm q.2)
      rw [(halfSpaceScale hδ).apply_symm_apply] at h
      exact h.symm
    have hs_eq : ((halfSpaceScale hδ).symm q.2).1 0 = q.2.1 0 / δ := by
      rw [eq_div_iff hδ.ne']
      simpa [mul_comm] using hcoord
    have hp1 : ((halfSpaceScale hδ).symm q.2).1 0 < 1 := by
      rw [hs_eq, div_lt_iff₀ hδ]
      simpa using hq
    have hsource : p ∈ (shrinkHalfCollar hδ c).source := by
      rw [shrinkHalfCollar_source hδ hδ1 hs]
      exact hp1
    have hmap : shrinkHalfCollar hδ c p = c q := by
      rw [shrinkHalfCollar_apply]
      change c (q.1, halfSpaceScale hδ ((halfSpaceScale hδ).symm q.2)) = c q
      rw [(halfSpaceScale hδ).apply_symm_apply]
    rw [← hmap]
    exact (shrinkHalfCollar hδ c).map_source' hsource

theorem exists_disjoint_shrunk_halfCollars (C : CompactCarrier.{u})
    {ι : Type v} [Finite ι]
    (c : ι → PartialDiffeomorph halfCollarModel C.model
      (Torus × EuclideanHalfSpace 1) C.Carrier ∞)
    (hs : ∀ i, (c i).source = halfCollarSource)
    (hd : Pairwise fun i j => Disjoint
      (range fun t => c i (t, halfZero)) (range fun t => c j (t, halfZero))) :
    ∃ (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 ∧ Pairwise fun i j =>
      Disjoint (shrinkHalfCollar hδ (c i)).target (shrinkHalfCollar hδ (c j)).target := by
  obtain ⟨δ, hδ, hδ1, hpair⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_disjoint_shrunk_halfCollars c hs hd
  refine ⟨δ, hδ, hδ1, fun i j hij => ?_⟩
  change Disjoint (shrinkHalfCollar hδ (c i)).target (shrinkHalfCollar hδ (c j)).target
  rw [shrinkHalfCollar_target_eq_image hδ hδ1 (c i) (hs i),
    shrinkHalfCollar_target_eq_image hδ hδ1 (c j) (hs j)]
  exact hpair hij

end DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.TorusPairing

open DifferentialGeometry.Topology.ThreeManifold.Seifert

variable {C : CompactCarrier.{u}}

theorem leftCollar_zero_range (P : TorusPairing C) (j : Fin P.count) :
    (range fun t => P.leftCollar j (t, halfZero)) = P.gluing.left j := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    change P.leftCollar j (t, halfZero) ∈ P.gluing.left j
    rw [P.left_zero]
    exact (P.leftParam j t).property
  · intro hx
    refine ⟨(P.leftParam j).symm ⟨x, hx⟩, ?_⟩
    change P.leftCollar j ((P.leftParam j).symm ⟨x, hx⟩, halfZero) = x
    rw [P.left_zero]
    exact congrArg Subtype.val ((P.leftParam j).apply_symm_apply ⟨x, hx⟩)

theorem rightCollar_zero_range (P : TorusPairing C) (j : Fin P.count) :
    (range fun t => P.rightCollar j (t, halfZero)) = P.gluing.right j := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    change P.rightCollar j (t, halfZero) ∈ P.gluing.right j
    rw [P.right_zero]
    exact (P.rightParam j t).property
  · intro hx
    refine ⟨(P.rightParam j).symm ⟨x, hx⟩, ?_⟩
    change P.rightCollar j ((P.rightParam j).symm ⟨x, hx⟩, halfZero) = x
    rw [P.right_zero]
    exact congrArg Subtype.val ((P.rightParam j).apply_symm_apply ⟨x, hx⟩)

def surgerySideCollar (P : TorusPairing C) :
    Fin P.count ⊕ Fin P.count → PartialDiffeomorph halfCollarModel C.model
      (Torus × EuclideanHalfSpace 1) C.Carrier ∞ :=
  Sum.elim P.leftCollar P.rightCollar

theorem surgerySideCollar_source (P : TorusPairing C)
    (i : Fin P.count ⊕ Fin P.count) : (P.surgerySideCollar i).source = halfCollarSource := by
  cases i with
  | inl j => exact P.left_source j
  | inr j => exact P.right_source j

theorem surgerySideCollar_zero_disjoint (P : TorusPairing C) : Pairwise fun i j =>
    Disjoint (range fun t => P.surgerySideCollar i (t, halfZero))
      (range fun t => P.surgerySideCollar j (t, halfZero)) := by
  intro i j hij
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      rw [surgerySideCollar, Sum.elim_inl, Sum.elim_inl,
        P.leftCollar_zero_range, P.leftCollar_zero_range]
      exact (P.gluing.disjoint_blocks a b (fun h => hij (congrArg Sum.inl h))).mono
        subset_union_left subset_union_left
    | inr b =>
      rw [surgerySideCollar, Sum.elim_inl, Sum.elim_inr,
        P.leftCollar_zero_range, P.rightCollar_zero_range]
      by_cases hab : a = b
      · subst b
        exact P.gluing.disjoint_left_right a
      · exact (P.gluing.disjoint_blocks a b hab).mono subset_union_left subset_union_right
  | inr a =>
    cases j with
    | inl b =>
      rw [surgerySideCollar, Sum.elim_inr, Sum.elim_inl,
        P.rightCollar_zero_range, P.leftCollar_zero_range]
      by_cases hab : a = b
      · subst b
        exact (P.gluing.disjoint_left_right a).symm
      · exact (P.gluing.disjoint_blocks a b hab).mono subset_union_right subset_union_left
    | inr b =>
      rw [surgerySideCollar, Sum.elim_inr, Sum.elim_inr,
        P.rightCollar_zero_range, P.rightCollar_zero_range]
      exact (P.gluing.disjoint_blocks a b (fun h => hij (congrArg Sum.inr h))).mono
        subset_union_right subset_union_right

def surgeryBoundaryCollar (P : TorusPairing C) {n : ℕ} (E : BoundaryTori C n) :
    (Fin P.count ⊕ Fin P.count) ⊕ Fin n → PartialDiffeomorph halfCollarModel C.model
      (Torus × EuclideanHalfSpace 1) C.Carrier ∞ :=
  Sum.elim P.surgerySideCollar E.collar

theorem surgeryBoundaryCollar_source (P : TorusPairing C) {n : ℕ} (E : BoundaryTori C n)
    (i : (Fin P.count ⊕ Fin P.count) ⊕ Fin n) :
    (P.surgeryBoundaryCollar E i).source = halfCollarSource := by
  cases i with
  | inl j => exact P.surgerySideCollar_source j
  | inr j => exact E.source_eq j

private theorem surgerySideCollar_zero_subset (P : TorusPairing C)
    (i : Fin P.count ⊕ Fin P.count) :
    (range fun t => P.surgerySideCollar i (t, halfZero)) ⊆ ⋃ j, P.gluing.block j := by
  cases i with
  | inl j =>
    rw [surgerySideCollar, Sum.elim_inl, P.leftCollar_zero_range]
    exact (subset_union_left : P.gluing.left j ⊆ P.gluing.block j).trans
      (subset_iUnion_of_subset j subset_rfl)
  | inr j =>
    rw [surgerySideCollar, Sum.elim_inr, P.rightCollar_zero_range]
    exact (subset_union_right : P.gluing.right j ⊆ P.gluing.block j).trans
      (subset_iUnion_of_subset j subset_rfl)

private theorem surgeryExternal_zero_subset {n : ℕ} (E : BoundaryTori C n) (j : Fin n) :
    (range fun t => E.collar j (t, halfZero)) ⊆ E.image :=
  subset_iUnion_of_subset j subset_rfl

private theorem surgeryExternal_zero_target {n : ℕ} (E : BoundaryTori C n) (j : Fin n) :
    (range fun t => E.collar j (t, halfZero)) ⊆ (E.collar j).target := by
  rintro x ⟨t, rfl⟩
  apply (E.collar j).map_source'
  rw [E.source_eq]
  change (halfZero : EuclideanHalfSpace 1).1 0 < 1
  change (0 : ℝ) < 1
  norm_num

theorem exists_disjoint_surgeryBoundaryCollars (P : TorusPairing C) {n : ℕ}
    (E : BoundaryTori C n) (hd : Disjoint (⋃ j, P.gluing.block j) E.image) :
    ∃ (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 ∧ Pairwise fun i j =>
      Disjoint (shrinkHalfCollar hδ (P.surgeryBoundaryCollar E i)).target
        (shrinkHalfCollar hδ (P.surgeryBoundaryCollar E j)).target := by
  apply DifferentialGeometry.Topology.ThreeManifold.Seifert.exists_disjoint_shrunk_halfCollars C (P.surgeryBoundaryCollar E)
    (P.surgeryBoundaryCollar_source E)
  intro i j hij
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      exact P.surgerySideCollar_zero_disjoint (fun h => hij (congrArg Sum.inl h))
    | inr b =>
      exact hd.mono (P.surgerySideCollar_zero_subset a) (surgeryExternal_zero_subset E b)
  | inr a =>
    cases j with
    | inl b =>
      exact hd.symm.mono (surgeryExternal_zero_subset E a) (P.surgerySideCollar_zero_subset b)
    | inr b =>
      exact (E.disjoint (fun h => hij (congrArg Sum.inr h))).mono
        (surgeryExternal_zero_target E a) (surgeryExternal_zero_target E b)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.TorusPairing
