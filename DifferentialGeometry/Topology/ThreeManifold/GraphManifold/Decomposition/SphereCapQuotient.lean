module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RelativeCaps
public import DifferentialGeometry.Topology.Quotient.SecondCountable
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.Separation.CompletelyRegular
public import DifferentialGeometry.Geometry.Metric.Gluing
public import DifferentialGeometry.Topology.Morse.Attachment.ModelCell
public import DifferentialGeometry.Topology.UniformSpace.Periodic
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCapQuotient.Defs

public section

set_option autoImplicit false

noncomputable section

open Set Function Topology TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

variable {C : CompactCarrier.{u}}

namespace MixedBoundaryCertificate

variable (B : MixedBoundaryCertificate C)

theorem sphereCapQuotientMap_surjective : Surjective B.sphereCapQuotientMap :=
  Quotient.mk''_surjective

theorem sphereCapQuotientMap_eq_iff (x y : SphereCapCut B) :
    B.sphereCapQuotientMap x = B.sphereCapQuotientMap y ↔ B.sphereCapGluing.rel x y :=
  Quotient.eq'

theorem sphereCapGluing_attaching (i : Fin B.sphereCount) (z : ClosureSphere.{u}) :
    (B.sphereCapGluing.attaching i
      ⟨B.sphereCapLeft i z, mem_range_self z⟩).val = B.sphereCapRight i z := by
  change ((B.sphereCapRight_embedding i).toHomeomorph
    ((B.sphereCapLeft_embedding i).toHomeomorph.symm
      ((B.sphereCapLeft_embedding i).toHomeomorph z))).val = _
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem sphereCapGluing_symm_attaching (i : Fin B.sphereCount) (z : ClosureSphere.{u}) :
    ((B.sphereCapGluing.attaching i).symm
      ⟨B.sphereCapRight i z, mem_range_self z⟩).val = B.sphereCapLeft i z := by
  change ((B.sphereCapLeft_embedding i).toHomeomorph
    ((B.sphereCapRight_embedding i).toHomeomorph.symm
      ((B.sphereCapRight_embedding i).toHomeomorph z))).val = _
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem sphereCapGluing_rel_iff (x y : SphereCapCut B) :
    B.sphereCapGluing.rel x y ↔ x = y ∨ ∃ i z,
      (x = B.sphereCapLeft i z ∧ y = B.sphereCapRight i z) ∨
      (x = B.sphereCapRight i z ∧ y = B.sphereCapLeft i z) := by
  constructor
  · rintro (h | ⟨i, hx, hy⟩)
    · exact Or.inl h
    · rcases hx with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · rw [B.sphereCapGluing.flip_of_mem_left (mem_range_self z),
          B.sphereCapGluing_attaching] at hy
        exact Or.inr ⟨i, z, Or.inl ⟨rfl, hy⟩⟩
      · rw [B.sphereCapGluing.flip_of_mem_right (mem_range_self z),
          B.sphereCapGluing_symm_attaching] at hy
        exact Or.inr ⟨i, z, Or.inr ⟨rfl, hy⟩⟩
  · rintro (h | ⟨i, z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl h
    · have h := B.sphereCapGluing.rel_of_mem_left (i := i)
        (x := B.sphereCapLeft i z) (mem_range_self z)
      rw [B.sphereCapGluing_attaching] at h
      exact h
    · have h := B.sphereCapGluing.rel_of_mem_right (i := i)
        (x := B.sphereCapRight i z) (mem_range_self z)
      rw [B.sphereCapGluing_symm_attaching] at h
      exact h

theorem sphereCap_attachment (i : Fin B.sphereCount) (z : ClosureSphere.{u}) :
    B.sphereCapCore (B.sphereMap i z) = B.sphereCapBall i (closureSphereToBall z) := by
  apply Quotient.sound
  have h := B.sphereCapGluing.rel_of_mem_left (i := i)
    (x := B.sphereCapLeft i z) (mem_range_self z)
  rw [B.sphereCapGluing_attaching i z] at h
  exact h

theorem sphereCapCore_injective : Injective B.sphereCapCore := by
  intro x y h
  have hr := (B.sphereCapGluing_rel_iff _ _).mp (Quotient.exact h)
  rcases hr with he | ⟨i, z, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
  · exact Sum.inl_injective he
  · dsimp [sphereCapRight] at hy
    cases hy
  · dsimp [sphereCapRight] at hx
    cases hx

theorem sphereCapBall_injective (i : Fin B.sphereCount) : Injective (B.sphereCapBall i) := by
  intro x y h
  have hr := (B.sphereCapGluing_rel_iff _ _).mp (Quotient.exact h)
  rcases hr with he | ⟨j, z, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
  · exact congrArg Prod.snd (Sum.inr_injective he)
  · dsimp [sphereCapLeft] at hx
    cases hx
  · dsimp [sphereCapLeft] at hy
    cases hy

theorem sphereCapCore_embedding : Topology.IsClosedEmbedding B.sphereCapCore :=
  B.sphereCapCore.continuous.isClosedEmbedding B.sphereCapCore_injective

theorem sphereCapBall_embedding (i : Fin B.sphereCount) :
    Topology.IsClosedEmbedding (B.sphereCapBall i) :=
  (B.sphereCapBall i).continuous.isClosedEmbedding (B.sphereCapBall_injective i)

theorem sphereCapBall_disjoint :
    Pairwise fun i j => Disjoint (range (B.sphereCapBall i)) (range (B.sphereCapBall j)) := by
  intro i j hij
  rw [disjoint_left]
  rintro q ⟨x, hx⟩ ⟨y, hy⟩
  have hr := (B.sphereCapGluing_rel_iff _ _).mp (Quotient.exact (hx.trans hy.symm))
  rcases hr with he | ⟨a, z, ⟨hx', hy'⟩ | ⟨hx', hy'⟩⟩
  · exact hij (congrArg Prod.fst (Sum.inr_injective he))
  · dsimp [sphereCapLeft] at hx'
    cases hx'
  · dsimp [sphereCapLeft] at hy'
    cases hy'

theorem sphereCapCore_ball_intersection (i : Fin B.sphereCount) :
    range B.sphereCapCore ∩ range (B.sphereCapBall i) =
      range fun z => B.sphereCapCore (B.sphereMap i z) := by
  ext q
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hr := (B.sphereCapGluing_rel_iff _ _).mp (Quotient.exact (hx.trans hy.symm))
    rcases hr with he | ⟨j, z, ⟨hx', hy'⟩ | ⟨hx', hy'⟩⟩
    · cases he
    · have hij : i = j := congrArg Prod.fst (Sum.inr_injective hy')
      subst j
      refine ⟨z, ?_⟩
      change B.sphereCapCore (B.sphereMap i z) = q
      rw [← Sum.inl_injective hx']
      exact hx
    · dsimp [sphereCapRight] at hx'
      cases hx'
  · rintro ⟨z, rfl⟩
    exact ⟨⟨B.sphereMap i z, rfl⟩,
      ⟨closureSphereToBall z, (B.sphereCap_attachment i z).symm⟩⟩

theorem sphereCap_covers : range B.sphereCapCore ∪ (⋃ i, range (B.sphereCapBall i)) = univ := by
  apply eq_univ_of_forall
  intro q
  obtain ⟨x, rfl⟩ := B.sphereCapQuotientMap_surjective q
  cases x with
  | inl x => exact Or.inl ⟨x, rfl⟩
  | inr x => exact Or.inr (mem_iUnion.mpr ⟨x.1, x.2, rfl⟩)

theorem sphereCapQuotientMap_isClosedMap : IsClosedMap B.sphereCapQuotientMap :=
  isClosedMap_quotient_mk_of_isClosed_rel B.sphereCapGluing.isClosed_setOf_rel

end MixedBoundaryCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
