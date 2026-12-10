module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereRecPorts

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace SphereCutCapped

variable {W : CompactCarrier.{u}} {S : SphereSeam W} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}
  (X : SphereCutCapped W S E) (DQ : X.Q.Components)

theorem exists_componentPorts (i : Fin DQ.count) :
    ∃ (m : ℕ) (E' : Geometrization.GraphPresentation.BoundaryTori (DifferentialGeometry.Topology.componentCarrier X.Q DQ i) m),
      (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).model.boundary
          (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).Carrier = E'.image ∧
      ∀ a, ∃ a' : Fin X.B.torusCount, ∀ p ∈ halfCollarSource,
        (E'.collar a p).val = X.capping.core (X.B.tori.collar a' p) ∧
          X.fold (X.B.tori.collar a' p) = E.collar (Fin.cast X.hn a') p := by
  refine ⟨_, X.componentTori DQ i, X.componentTori_boundary DQ i, fun a => ?_⟩
  refine ⟨(GraphManifold.Decomposition.componentPortEquiv X.capping.retained DQ i a).1, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := X.componentTori_collar DQ i a hp
  exact ⟨h1.trans h2, X.componentTori_fold DQ i a hp⟩

theorem sum_card_componentPorts :
    ∑ i, Fintype.card (GraphManifold.Decomposition.ComponentPorts X.capping.retained DQ i) = n :=
  (GraphManifold.Decomposition.sum_card_componentPorts X.capping.retained DQ).trans X.hn

end SphereCutCapped

namespace CircleRegion

variable {W : CompactCarrier.{u}} (R : CircleRegion W) {ι : Type*} [TopologicalSpace ι]
  [DiscreteTopology ι] {O : Set R.domain} {lab : R.domain → ι}

theorem isClopen_label_base (hO : IsOpen O) (hsat : ∀ x y, R.proj x = R.proj y → x ∈ O → y ∈ O)
    (hlab : ContinuousOn lab O) (i : ι) :
    IsClopen ((Subtype.val : R.proj '' O → R.Base) ⁻¹' (R.proj '' (O ∩ lab ⁻¹' {i}))) := by
  have hconn : ∀ b, IsPreconnected (R.proj ⁻¹' {b}) := fun b =>
    DifferentialGeometry.Topology.isPreconnected_fibre_of_mem (p := R.proj)
      (fun y => R.isPreconnected_proj_preimage y) b
  exact DifferentialGeometry.Topology.isClopen_image_fibre_label
    R.isOpenMap_proj_of_submersion hconn hO hsat hlab i

end CircleRegion

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
