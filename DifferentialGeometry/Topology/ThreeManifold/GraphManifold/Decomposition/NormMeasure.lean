module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CycleSeamSides

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DecompositionCertificate

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} (D : DecompositionCertificate W E)

open Classical in
def badVertexSet : Finset (Fin D.vertexCount) :=
  Finset.univ.filter fun k : Fin D.vertexCount =>
    ¬ (D.vertex k).IsBall ∧
      ∃ f, D.faceOwner f = k ∧ D.faceKind f = .partitioned ∧
        ∃ e : D.face f ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, D.faceModel f = .inl e

theorem card_badVertexSet : D.badVertexSet.card = D.badVertexCount := by
  classical
  unfold badVertexSet badVertexCount
  congr 1

def sphereMeasure : ℕ :=
  D.sphereSeamCount + D.badVertexCount

section Iff

variable {D}

theorem mem_badVertexSet_iff {k : Fin D.vertexCount} :
    k ∈ D.badVertexSet ↔ ¬ (D.vertex k).IsBall ∧
      ∃ f, D.faceOwner f = k ∧ D.faceKind f = .partitioned ∧
        ∃ e : D.face f ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, D.faceModel f = .inl e := by
  classical
  unfold badVertexSet
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem sphereMeasure_eq_zero_iff :
    D.sphereMeasure = 0 ↔ D.sphereSeamCount = 0 ∧ D.badVertexCount = 0 := by
  unfold sphereMeasure
  omega

end Iff

theorem exists_mem_badVertexSet (h : 0 < D.badVertexCount) : ∃ k, k ∈ D.badVertexSet := by
  rw [← D.card_badVertexSet] at h
  exact Finset.card_pos.mp h

theorem isBall_of_sphereMeasure_eq_zero (hμ : D.sphereMeasure = 0) (f : Fin D.faceCount)
    (hf : D.faceKind f = .partitioned)
    (hS : ∃ e : D.face f ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, D.faceModel f = .inl e) :
    (D.vertex (D.faceOwner f)).IsBall :=
  D.partitionedSphereFace_ball_of_badVertexCount_eq_zero (sphereMeasure_eq_zero_iff.mp hμ).2 f hf hS

end DecompositionCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
