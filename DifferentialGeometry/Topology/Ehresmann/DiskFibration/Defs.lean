module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Maps.Proper.Basic
public import DifferentialGeometry.Topology.FiberBundle.BallTrivialization

public section

set_option autoImplicit false

noncomputable section

open Set Function Bundle Metric
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Ehresmann


local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {M : Type*} [TopologicalSpace M]

@[expose] def diskPreimageOpens (W : Set M) (hW : IsOpen W) (η : M → F) (hη : ContinuousOn η W)
    (r : ℝ) : TopologicalSpace.Opens M :=
  ⟨W ∩ η ⁻¹' ball 0 r, hη.isOpen_inter_preimage hW isOpen_ball⟩

@[expose] def diskPreimageMap (W : Set M) (hW : IsOpen W) (η : M → F) (hη : ContinuousOn η W) (r : ℝ) :
    diskPreimageOpens W hW η hη r → DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallOpens (F := F) r :=
  fun x => ⟨η x, DifferentialGeometry.Topology.FiberBundle.mem_normedBallOpens_iff.mpr (by
    have h := x.2.2
    rwa [mem_preimage, mem_ball, dist_zero_right] at h)⟩

end DifferentialGeometry.Topology.Ehresmann
