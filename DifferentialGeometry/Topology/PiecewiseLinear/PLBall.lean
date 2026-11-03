module

public import DifferentialGeometry.Topology.PiecewiseLinear.BallRegularClosed

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLBall.isConnected_sdiff_of_subset_frontier
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = n + 1) {B D : Set E}
    (hB : IsPLBall (n + 1) B) (hD : D ⊆ frontier B) :
    IsConnected (B \ D) ∧ closure (B \ D) = B := by
  have hint : interior B ⊆ B \ D := by
    intro x hx
    exact ⟨interior_subset hx, fun hxD => (hD hxD).2 hx⟩
  have hcl : closure (interior B) = B := hB.closure_interior_of_finrank hdim
  have hconn : IsConnected (interior B) := hB.isConnected_interior_of_finrank hdim
  have hBclosure : B ⊆ closure (B \ D) := by
    calc
      B = closure (interior B) := hcl.symm
      _ ⊆ closure (B \ D) := closure_mono hint
  refine ⟨hconn.subset_closure hint ?_, Subset.antisymm ?_ hBclosure⟩
  · rw [hcl]
    exact sdiff_subset
  · calc
      closure (B \ D) ⊆ closure B := closure_mono sdiff_subset
      _ = B := hB.isPolyhedron.isClosed.closure_eq

end DifferentialGeometry.Topology.PiecewiseLinear
