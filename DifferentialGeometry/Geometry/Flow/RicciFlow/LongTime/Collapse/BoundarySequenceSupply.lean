import DifferentialGeometry.Geometry.Collapse.BoundaryMemberModel
import DifferentialGeometry.Geometry.Collapse.BoundaryCollarResidual
import DifferentialGeometry.Geometry.Collapse.BoundaryCollarCompletionIndex
import DifferentialGeometry.Geometry.Collapse.BoundarySequenceStageOrder
import DifferentialGeometry.Geometry.Collapse.BoundarySequenceRealization
import DifferentialGeometry.Geometry.Collapse.BoundarySequenceSupply

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem boundarySupply_holds (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    boundarySupply.{u} K A := by
  obtain ⟨δ, hδ, h⟩ := exists_sourced_boundary_sequence_supply K hK A hA
  refine ⟨boundaryEarlyDataSrc K δ hδ, fun W _ g B hs => ?_⟩
  obtain ⟨M, hM⟩ := exists_boundaryModels_standing K A _ W g B hs
  have : ∀ n, ConnectedSpace (M n).W₀.Carrier := fun n => (M n).connected₀
  obtain ⟨P, T, hv, hF⟩ := h (fun n => (M n).W₀) (fun n => (M n).g₀) (fun n => (M n).B₀) hM
  exact ⟨{ models := M, thresholds := T, valid := hv, outputs := P, family := hF }⟩

namespace BoundaryAnalyticSupply

variable {K : ℕ} {A : ℝ → ℝ} {D : BoundaryEarlyData} {W : ℕ → CompactCarrier.{u}}
  {g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier}
  {B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio D.δStar (n + 1))}

end BoundaryAnalyticSupply

end DifferentialGeometry.Geometry.Collapse
