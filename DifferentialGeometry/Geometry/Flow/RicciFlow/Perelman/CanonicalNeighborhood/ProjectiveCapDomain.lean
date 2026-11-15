module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ProjectiveCapCore
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.CylinderDiagonalSlab
import all DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalSlab

@[expose] public section

section

open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.CylinderDiagonalQuotient (closedSlab closedSlab_eq_image isCompact_closedSlab isConnected_closedSlab closure_interior_closedSlab)
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.CylinderDiagonalQuotient (exists_boundary_chart_closedSlab_image)

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.CylinderDiagonalQuotient
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe u

theorem exists_compact_domain_diagonal_slab_with_cap_core
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    (d : Geometry.CylinderDiagonalQuotient ≃ₘ⟮CylinderModel, Topology.Manifold.ThreeSpaceModel⟯ M)
    {L : ℝ} (hL : 0 < L) :
    ∃ K : CompactDomain M,
      K.carrier = d '' (Geometry.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-L) L)) ∧
      Nonempty (CapCore K.carrier) := by
  have hr : d '' closedSlab L =
      d '' (Geometry.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-L) L)) := by
    rw [closedSlab_eq_image]
    rfl
  let K : CompactDomain M :=
    { carrier := d '' closedSlab L
      compact := (isCompact_closedSlab L).image d.continuous
      connected := (isConnected_closedSlab hL.le).image d d.continuous.continuousOn
      regular_closed := by
        change closure (interior (d.toHomeomorph '' closedSlab L)) = d.toHomeomorph '' closedSlab L
        rw [← d.toHomeomorph.image_interior, ← d.toHomeomorph.image_closure,
          closure_interior_closedSlab hL]
      boundary_chart := fun x hx => exists_boundary_chart_closedSlab_image d hL x hx }
  refine ⟨K, hr, ?_⟩
  change Nonempty (CapCore (d '' closedSlab L))
  rw [hr]
  exact nonempty_cap_core_diagonal_slab d hL

end DifferentialGeometry.Geometry.Neck

end

end

section

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

theorem exists_compact_domain_diagonal_slab_with_cap_core_around_point
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    (d : Geometry.CylinderDiagonalQuotient ≃ₘ⟮CylinderModel, Topology.Manifold.ThreeSpaceModel⟯ M)
    {L : ℝ} (hL : 0 < L) (p : Cylinder) (hp : |p.2| < L) :
    ∃ K : CompactDomain M,
      K.carrier = d '' (Geometry.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-L) L)) ∧
      Nonempty (CapCore K.carrier) ∧
      d (Geometry.cylinderDiagonalQuotientMap p) ∈ interior K.carrier := by
  obtain ⟨K,hK,hcore⟩ := exists_compact_domain_diagonal_slab_with_cap_core d hL
  refine ⟨K,hK,hcore,?_⟩
  rw [hK]
  exact (Geometry.Metric.Cylinder.CylinderDiagonalQuotient.mem_interior_image_slab_iff d L p).2 hp

end DifferentialGeometry.Geometry.Neck

end

end

section

open DifferentialGeometry.Geometry.Metric.Cylinder.CylinderDiagonalQuotient (exists_normalized_slab_collar_with_frontier)

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.CylinderDiagonalQuotient
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

theorem exists_compact_domain_diagonal_slab_with_cap_core_and_collar
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    (d : Geometry.CylinderDiagonalQuotient ≃ₘ⟮CylinderModel, Topology.Manifold.ThreeSpaceModel⟯ M)
    (p : Cylinder) {L R : ℝ} (hp : |p.2| < L) (hLR : L < R) :
    let U := d '' (Geometry.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-R) R))
    ∃ (K : CompactDomain M) (tube : PartialDiffeomorph CylinderModel Topology.Manifold.ThreeSpaceModel Cylinder M ∞),
      K.carrier = d '' (Geometry.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-L) L)) ∧
      Nonempty (CapCore K.carrier) ∧
      d (Geometry.cylinderDiagonalQuotientMap p) ∈ interior K.carrier ∧
      K.carrier ⊆ interior U ∧
      (∀ q, tube q = d (Geometry.cylinderDiagonalQuotientMap
        (q.1, L + (R - L) * q.2))) ∧
      univ ×ˢ Icc (0 : ℝ) 1 ⊆ tube.source ∧
      tube '' (univ ×ˢ Icc (0 : ℝ) 1) =
        d '' (Geometry.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc L R)) ∧
      tube '' (univ ×ˢ ({0} : Set ℝ)) = frontier K.carrier ∧
      tube '' (univ ×ˢ ({1} : Set ℝ)) = frontier U ∧
      K.carrier ∪ tube '' (univ ×ˢ Icc (0 : ℝ) 1) = U ∧
      K.carrier ∩ tube '' (univ ×ˢ Icc (0 : ℝ) 1) = frontier K.carrier ∧
      frontier (tube '' (univ ×ˢ Icc (0 : ℝ) 1)) = frontier K.carrier ∪ frontier U ∧
      Disjoint (frontier K.carrier) (frontier U) := by
  intro U
  have hL : 0 < L := lt_of_le_of_lt (abs_nonneg p.2) hp
  obtain ⟨K,hK,hcore,hpK⟩ := exists_compact_domain_diagonal_slab_with_cap_core_around_point d hL p hp
  obtain ⟨tube,htube,hdom,himage,hin,hout,hunion,hover,hfront,hdisj⟩ :=
    Geometry.Metric.Cylinder.CylinderDiagonalQuotient.exists_normalized_slab_collar_with_frontier d hL hLR
  refine ⟨K,tube,hK,hcore,hpK,?_⟩
  rw [hK]
  exact ⟨Geometry.Metric.Cylinder.CylinderDiagonalQuotient.image_slab_subset_interior_of_lt d hLR, htube, hdom, himage, hin, hout,
    hunion, hover, hfront, hdisj⟩

end DifferentialGeometry.Geometry.Neck

end

end
