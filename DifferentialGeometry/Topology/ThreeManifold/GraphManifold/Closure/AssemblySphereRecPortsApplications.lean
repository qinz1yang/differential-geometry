import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblySphereRecPorts

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace SphereCutCapped

variable {W : CompactCarrier.{u}} {S : SphereSeam W} {n : ℕ} {E : BoundaryTori W n}
  (X : SphereCutCapped W S E) (DQ : X.Q.Components)

theorem exists_componentPorts (i : Fin DQ.count) :
    ∃ (m : ℕ) (E' : BoundaryTori (DifferentialGeometry.Topology.componentCarrier X.Q DQ i) m),
      (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).model.boundary
          (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).Carrier = E'.image ∧
      ∀ a, ∃ a' : Fin X.B.torusCount, ∀ p ∈ halfCollarSource,
        (E'.collar a p).val = X.capping.core (X.B.tori.collar a' p) ∧
          X.fold (X.B.tori.collar a' p) = E.collar (Fin.cast X.hn a') p := by
  refine ⟨_, X.componentTori DQ i, X.componentTori_boundary DQ i, fun a => ?_⟩
  refine ⟨(PortRestriction.componentPortEquiv X.capping.retained DQ i a).1, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := X.componentTori_collar DQ i a hp
  exact ⟨h1.trans h2, X.componentTori_fold DQ i a hp⟩

theorem sum_card_componentPorts :
    ∑ i, Fintype.card (PortRestriction.ComponentPorts X.capping.retained DQ i) = n :=
  (PortRestriction.sum_card_componentPorts X.capping.retained DQ).trans X.hn

end SphereCutCapped

namespace CircleRegion

variable {W : CompactCarrier.{u}} (R : CircleRegion W) {ι : Type*} [TopologicalSpace ι]
  [DiscreteTopology ι] {O : Set R.domain} {lab : R.domain → ι}

theorem isClopen_label_base (hO : IsOpen O) (hsat : ∀ x y, R.proj x = R.proj y → x ∈ O → y ∈ O)
    (hlab : ContinuousOn lab O) (i : ι) :
    IsClopen ((Subtype.val : R.proj '' O → R.Base) ⁻¹' (R.proj '' (O ∩ lab ⁻¹' {i}))) := by
  have hopen : ∀ j, IsOpen ((Subtype.val : R.proj '' O → R.Base) ⁻¹'
      (R.proj '' (O ∩ lab ⁻¹' {j}))) := fun j =>
    (R.isOpen_proj_image_label hO hlab j).preimage continuous_subtype_val
  refine ⟨?_, hopen i⟩
  have hcompl : ((Subtype.val : R.proj '' O → R.Base) ⁻¹' (R.proj '' (O ∩ lab ⁻¹' {i})))ᶜ =
      ⋃ (j : ι) (_ : j ≠ i), (Subtype.val : R.proj '' O → R.Base) ⁻¹'
        (R.proj '' (O ∩ lab ⁻¹' {j})) := by
    ext ⟨b, hb⟩
    simp only [mem_compl_iff, mem_preimage, mem_iUnion, exists_prop]
    constructor
    · intro hni
      rw [← R.iUnion_proj_image_label (lab := lab)] at hb
      obtain ⟨j, hj⟩ := mem_iUnion.mp hb
      exact ⟨j, fun hji => hni (hji ▸ hj), hj⟩
    · rintro ⟨j, hji, hj⟩ hi
      exact Set.disjoint_left.mp (R.disjoint_proj_image_label hsat hlab hji) hj hi
  rw [← isOpen_compl_iff, hcompl]
  exact isOpen_iUnion fun j => isOpen_iUnion fun _ => hopen j

end CircleRegion

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
