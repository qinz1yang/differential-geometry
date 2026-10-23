import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CyclePartitionGraph
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CycleSeamSides
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.NormRimShrink
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SphereCertificate
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblyCycleSeamSidesApplications

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DecompositionCertificate

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} (D : DecompositionCertificate W E)

theorem exists_shrinkRims_avoiding_interior {k : Fin D.vertexCount} {K : Set W.Carrier}
    (hKc : IsCompact K) (hK : K ⊆ interior (D.vertex k).image ∩ W.interior) :
    ∃ (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2),
      (∀ h b, Disjoint ((D.shrinkRims ε hε hε1).rimChart h b).target K) ∧
      (D.shrinkRims ε hε hε1).sphereMeasure = D.sphereMeasure ∧
      (D.shrinkRims ε hε hε1).circ.region = D.circ.region ∧
      (D.RimProduct → (D.shrinkRims ε hε hε1).RimProduct) := by
  obtain ⟨ε, hε, hε1, hdisj⟩ :=
    D.exists_shrinkRims_disjoint hKc fun h b => D.disjoint_rimCircle_of_subset_interior hK h b
  exact ⟨ε, hε, hε1, hdisj, D.sphereMeasure_shrinkRims ε hε hε1, D.region_shrinkRims ε hε hε1,
    fun hD => RimProduct.shrinkRims ε hε hε1 hD⟩

theorem nonempty_cyclePartition_shrinkRims (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hμ : D.sphereMeasure = 0) : Nonempty (D.shrinkRims ε hε hε1).CyclePartition := by
  have h0 := sphereMeasure_eq_zero_iff.mp ((D.sphereMeasure_shrinkRims ε hε hε1).trans hμ)
  exact (D.shrinkRims ε hε hε1).nonempty_cyclePartition_of_badVertexCount_eq_zero h0.1 h0.2

end DecompositionCertificate

theorem badVertexSet_standardSphereCertificate :
    standardSphereCertificate.{u}.badVertexSet = ∅ := by
  ext k
  simp only [Finset.notMem_empty, iff_false]
  intro hk
  apply (DecompositionCertificate.mem_badVertexSet_iff.mp hk).1
  fin_cases k
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

theorem sphereMeasure_standardSphereCertificate :
    standardSphereCertificate.{u}.sphereMeasure = 1 := by
  rw [DecompositionCertificate.sphereMeasure, ← DecompositionCertificate.card_badVertexSet,
    badVertexSet_standardSphereCertificate]
  rfl

theorem sphereMeasure_shrinkRims_standardSphereCertificate (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    (standardSphereCertificate.{u}.shrinkRims ε hε hε1).sphereMeasure = 1 :=
  (standardSphereCertificate.{u}.sphereMeasure_shrinkRims ε hε hε1).trans
    sphereMeasure_standardSphereCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
