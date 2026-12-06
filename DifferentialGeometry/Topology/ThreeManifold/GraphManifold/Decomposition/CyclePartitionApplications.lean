module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CycleIncidence
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CyclePartitionGraph
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.Fintype.Sigma
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance ballChartsCycleIncidenceApplications : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance ballSmoothCycleIncidenceApplications : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 2

namespace DecompositionCertificate

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} (D : DecompositionCertificate W E)

theorem disjoint_handle_vertex_image_of_ne (h : Fin D.handleCount) {v : Fin D.vertexCount}
    (hv : ∀ b, D.handleEnd h b ≠ v) : Disjoint (range (D.handle h).map) (D.vertex v).image := by
  rw [Set.disjoint_iff_inter_eq_empty, D.handle_inter_vertex_image]
  refine eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨b, hb, -⟩ := mem_iUnion₂.mp hz
  exact hv b hb

theorem handle_inter_vertex_image_of_ne (h : Fin D.handleCount) (b : Bool)
    (hne : D.handleEnd h (!b) ≠ D.handleEnd h b) :
    range (D.handle h).map ∩ (D.vertex (D.handleEnd h b)).image = (D.handle h).endDisk b := by
  rw [D.handle_inter_vertex_image]
  apply Subset.antisymm
  · intro z hz
    obtain ⟨b', hb', hz⟩ := mem_iUnion₂.mp hz
    by_cases hbb : b' = b
    · rw [← hbb]
      exact hz
    · have : b' = !b := by cases b <;> cases b' <;> simp_all
      rw [this] at hb'
      exact (hne hb').elim
  · intro z hz
    exact mem_iUnion₂.mpr ⟨b, rfl, hz⟩

end DecompositionCertificate

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

theorem cycle_handle_ball_inter_eq_empty (D : DecompositionCertificate W E) (len : ℕ)
    (ballIdx : Fin len → Fin D.vertexCount) (hbinj : Injective ballIdx)
    (P : Fin len → PieceEmbedding W) (eB : ∀ k, (P k).Piece ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3)
    (hv : ∀ k, D.vertex (ballIdx k) = .zero (P k) (.ball (eB k)))
    (handleIdx : Fin len → Fin D.handleCount) (σ : Fin len → Bool)
    (hends : ∀ k b, D.handleEnd (handleIdx k) (xor b (σ k)) = ballIdx (rimBall len k b))
    {k j : Fin len} (hjk : j ≠ k) (hjk' : j ≠ finRotate len k) :
    range ((D.handle (handleIdx k)).orient (σ k)).map ∩ range (P j).map = ∅ := by
  rw [cycle_handle_ball_inter D len ballIdx hbinj P eB hv handleIdx σ hends k j]
  simp only [hjk, hjk', ↓reduceIte, union_empty]

theorem cycle_pairwise_disjoint (D : DecompositionCertificate W E) (len : ℕ)
    (ballIdx : Fin len → Fin D.vertexCount) (hbinj : Injective ballIdx)
    (P : Fin len → PieceEmbedding W) (eB : ∀ k, (P k).Piece ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3)
    (hv : ∀ k, D.vertex (ballIdx k) = .zero (P k) (.ball (eB k)))
    (handleIdx : Fin len → Fin D.handleCount) (hinj : Injective handleIdx) (σ : Fin len → Bool)
    (hends : ∀ k b, D.handleEnd (handleIdx k) (xor b (σ k)) = ballIdx (rimBall len k b)) :
    (Pairwise fun k k' => Disjoint (range (P k).map) (range (P k').map)) ∧
      Pairwise fun k k' => Disjoint (range ((D.handle (handleIdx k)).orient (σ k)).map)
        (range ((D.handle (handleIdx k')).orient (σ k')).map) :=
  ⟨cycle_ball_disjoint_of_hends D len ballIdx hbinj P eB hv handleIdx σ hends,
    cycle_handle_disjoint D len handleIdx hinj σ⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
end

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance ballChartsCyclePartitionApplications : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance ballSmoothCyclePartitionApplications : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 2

namespace DecompositionCertificate

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} (D : DecompositionCertificate W E)

theorem exists_complete_cycle_partition (hsph : D.sphereSeamCount = 0)
    (hball : ∀ f, D.faceKind f = .partitioned →
      (∃ e : D.face f ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, D.faceModel f = .inl e) →
      (D.vertex (D.faceOwner f)).IsBall) :
    ∃ (cnt : ℕ) (len : Fin cnt → ℕ), (∀ j, 0 < len j) ∧
      ∃ (ballIdx : (Σ j, Fin (len j)) ≃ {k : Fin D.vertexCount // (D.vertex k).IsBall})
        (handleIdx : (Σ j, Fin (len j)) ≃ Fin D.handleCount) (σ : (Σ j, Fin (len j)) → Bool),
        ∀ j k b, D.handleEnd (handleIdx ⟨j, k⟩) (xor b (σ ⟨j, k⟩)) =
          (ballIdx ⟨j, rimBall (len j) k b⟩ : Fin D.vertexCount) := by
  obtain ⟨P⟩ := D.nonempty_cyclePartition hsph hball
  exact ⟨P.cnt, P.len, P.len_pos, P.ballIdx, P.handleIdx, P.orient, P.handleEnd_eq⟩

namespace CyclePartition

variable {D} (P : D.CyclePartition)

theorem builderData (j : Fin P.cnt) :
    0 < P.len j ∧ Injective (P.ball j) ∧
      (∀ k, D.vertex (P.ball j k) = .zero (P.ballPiece j k) (.ball (P.ballModel j k))) ∧
      Injective (P.handle j) ∧
      ∀ k b, D.handleEnd (P.handle j k) (xor b (P.orientation j k)) =
        P.ball j (rimBall (P.len j) k b) :=
  ⟨P.len_pos j, P.ball_injective j, P.vertex_ball j, P.handle_injective j, P.handleEnd_handle j⟩

theorem sum_len_eq_handleCount : ∑ j, P.len j = D.handleCount := by
  have h := Fintype.card_congr P.handleIdx
  rw [Fintype.card_sigma, Fintype.card_fin] at h
  simpa using h

theorem natCard_isBall_eq_sum_len :
    Nat.card {k : Fin D.vertexCount // (D.vertex k).IsBall} = ∑ j, P.len j := by
  rw [← Nat.card_congr P.ballIdx, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp

end CyclePartition

theorem natCard_isBall_eq_handleCount (hsph : D.sphereSeamCount = 0)
    (hball : ∀ f, D.faceKind f = .partitioned →
      (∃ e : D.face f ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, D.faceModel f = .inl e) →
      (D.vertex (D.faceOwner f)).IsBall) :
    Nat.card {k : Fin D.vertexCount // (D.vertex k).IsBall} = D.handleCount := by
  obtain ⟨P⟩ := D.nonempty_cyclePartition hsph hball
  rw [P.natCard_isBall_eq_sum_len, P.sum_len_eq_handleCount]

end DecompositionCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
