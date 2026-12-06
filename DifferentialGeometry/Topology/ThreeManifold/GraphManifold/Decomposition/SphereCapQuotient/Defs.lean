module

public import DifferentialGeometry.Topology.Quotient.SecondCountable
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RelativeCaps
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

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

abbrev SphereCapCut (B : MixedBoundaryCertificate C) :=
  C.Carrier ⊕ (Fin B.sphereCount × ClosedCell 3)

def sphereCapLeft (i : Fin B.sphereCount) : ClosureSphere.{u} → SphereCapCut B :=
  fun z => Sum.inl (B.sphereMap i z)

def sphereCapRight (i : Fin B.sphereCount) : ClosureSphere.{u} → SphereCapCut B :=
  fun z => Sum.inr (i, closureSphereToBall z)

theorem sphereCapLeft_continuous (i : Fin B.sphereCount) : Continuous (B.sphereCapLeft i) :=
  continuous_inl.comp (B.sphereMap i).continuous

theorem sphereCapRight_continuous (i : Fin B.sphereCount) : Continuous (B.sphereCapRight i) := by
  apply continuous_inr.comp
  apply continuous_const.prodMk
  exact (continuous_subtype_val.comp continuous_uliftDown).subtype_mk _

theorem sphereCapLeft_injective (i : Fin B.sphereCount) : Injective (B.sphereCapLeft i) :=
  Sum.inl_injective.comp (B.sphereMap_injective i)

theorem sphereCapRight_injective (i : Fin B.sphereCount) : Injective (B.sphereCapRight i) := by
  intro z w h
  apply ULift.ext
  apply Subtype.ext
  exact congrArg (fun x : Fin B.sphereCount × ClosedCell 3 => x.2.val)
    (Sum.inr_injective h)

theorem sphereCapLeft_embedding (i : Fin B.sphereCount) :
    Topology.IsEmbedding (B.sphereCapLeft i) :=
  (B.sphereCapLeft_continuous i).isClosedEmbedding (B.sphereCapLeft_injective i) |>.isEmbedding

theorem sphereCapRight_embedding (i : Fin B.sphereCount) :
    Topology.IsEmbedding (B.sphereCapRight i) :=
  (B.sphereCapRight_continuous i).isClosedEmbedding (B.sphereCapRight_injective i) |>.isEmbedding

def sphereCapGluing : BoundaryGluing (SphereCapCut B) (Fin B.sphereCount) where
  left i := range (B.sphereCapLeft i)
  right i := range (B.sphereCapRight i)
  attaching i := (B.sphereCapLeft_embedding i).toHomeomorph.symm.trans
    (B.sphereCapRight_embedding i).toHomeomorph
  isClosed_left i := (isCompact_range (B.sphereCapLeft_continuous i)).isClosed
  isClosed_right i := (isCompact_range (B.sphereCapRight_continuous i)).isClosed
  disjoint_left_right i := by
    rw [disjoint_left]
    rintro x ⟨z, rfl⟩ ⟨w, hw⟩
    dsimp [sphereCapLeft, sphereCapRight] at hw
    cases hw
  disjoint_blocks i j hij := by
    rw [disjoint_left]
    rintro x (⟨z, rfl⟩ | ⟨z, rfl⟩) (⟨w, hw⟩ | ⟨w, hw⟩)
    · have hz : (z, halfZero) ∈ (B.sphere i).source := by
        rw [B.sphere_source]
        change (0 : ℝ) < 1
        norm_num
      have hw' : (w, halfZero) ∈ (B.sphere j).source := by
        rw [B.sphere_source]
        change (0 : ℝ) < 1
        norm_num
      have he : B.sphere j (w, halfZero) = B.sphere i (z, halfZero) :=
        Sum.inl_injective hw
      exact (B.sphere_disjoint hij).le_bot
        ⟨(B.sphere i).map_source' hz, he ▸ (B.sphere j).map_source' hw'⟩
    · dsimp [sphereCapLeft, sphereCapRight] at hw
      cases hw
    · dsimp [sphereCapLeft, sphereCapRight] at hw
      cases hw
    · exact hij (congrArg Prod.fst (Sum.inr_injective hw)).symm

abbrev SphereCapQuotient := Quotient B.sphereCapGluing.setoid

def sphereCapQuotientMap : C(SphereCapCut B, B.SphereCapQuotient) :=
  ⟨Quotient.mk'', continuous_quotient_mk'⟩

instance sphereCapQuotientHausdorff : T2Space B.SphereCapQuotient := inferInstance

def sphereCapCore : C(C.Carrier, B.SphereCapQuotient) :=
  B.sphereCapQuotientMap.comp ⟨Sum.inl, continuous_inl⟩

def sphereCapBall (i : Fin B.sphereCount) : C(ClosedCell 3, B.SphereCapQuotient) :=
  B.sphereCapQuotientMap.comp
    ⟨fun z => Sum.inr (i, z), continuous_inr.comp (continuous_const.prodMk continuous_id)⟩

instance sphereCapQuotientSecondCountable :
    SecondCountableTopology B.SphereCapQuotient :=
  secondCountableTopology_quotient_of_isClosed_rel B.sphereCapGluing.isClosed_setOf_rel

end MixedBoundaryCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
