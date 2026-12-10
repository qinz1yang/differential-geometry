module

public import DifferentialGeometry.Topology.LoopSpace.FreeLoopClass
public import DifferentialGeometry.Topology.ThreeManifold.Homology

public section

noncomputable section

universe u

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Topology (positiveFreeLoopClass positiveBasedLoopClass positiveFreeContractibleClass toContractibleLoops)

namespace DifferentialGeometry.Topology.LoopSpace

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [SimplyConnectedSpace M]
variable {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ N] [T2Space N] [CompactSpace N]
  [ConnectedSpace N] [SimplyConnectedSpace N]

omit [ConnectedSpace M] [ConnectedSpace N] in
private theorem positiveHomotopyClass_eq_of_integralHomologyMap (oM : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M)
    (oN : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection N) (f : C(M, N)) (p : M)
    (hf : DifferentialGeometry.Topology.integralHomologyMap 3 f (DifferentialGeometry.Topology.ThreeManifold.fundamentalClass oM) = DifferentialGeometry.Topology.ThreeManifold.fundamentalClass oN) :
    DifferentialGeometry.Topology.basedHomotopyMap f p (DifferentialGeometry.Topology.ThreeManifold.positiveHomotopyClass oM p) = DifferentialGeometry.Topology.ThreeManifold.positiveHomotopyClass oN (f p) := by
  apply (DifferentialGeometry.Topology.ThreeManifold.rfs_homotopy_groups (f p)).2.injective
  rw [DifferentialGeometry.Topology.hurewiczThree_natural, DifferentialGeometry.Topology.ThreeManifold.positiveHomotopyClass_hurewicz, hf,
    DifferentialGeometry.Topology.ThreeManifold.positiveHomotopyClass_hurewicz]

private theorem positiveFreeLoopClass_natural_of_integralHomologyMap
    (oM : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (oN : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection N) (f : C(M, N))
    (hf : DifferentialGeometry.Topology.integralHomologyMap 3 f (DifferentialGeometry.Topology.ThreeManifold.fundamentalClass oM) = DifferentialGeometry.Topology.ThreeManifold.fundamentalClass oN) :
    DifferentialGeometry.Topology.Homotopy.LoopModel.FreeHomotopyClass.map (loopPostcompose f) (DifferentialGeometry.Topology.positiveFreeLoopClass oM) =
      DifferentialGeometry.Topology.positiveFreeLoopClass oN := by
  let q₀ : M := Classical.choice (inferInstance : Nonempty M)
  have hstep : DifferentialGeometry.Topology.basedHomotopyMap (loopPostcompose f) (constantLoops q₀)
      (DifferentialGeometry.Topology.positiveBasedLoopClass oM q₀) = DifferentialGeometry.Topology.positiveBasedLoopClass oN (f q₀) := by
    unfold DifferentialGeometry.Topology.positiveBasedLoopClass
    rw [DifferentialGeometry.Topology.freeLoopAdjunction_natural f (DifferentialGeometry.Topology.ThreeManifold.positiveHomotopyClass oM q₀),
      positiveHomotopyClass_eq_of_integralHomologyMap oM oN f q₀ hf]
  rw [DifferentialGeometry.Topology.positiveFreeLoopClass_eq oM q₀, DifferentialGeometry.Topology.positiveFreeLoopClass_eq oN (f q₀),
    DifferentialGeometry.Topology.forgetBasedSphere_natural f (constantLoops q₀)
      (DifferentialGeometry.Topology.positiveBasedLoopClass oM q₀), hstep]
  simp only [DifferentialGeometry.Topology.Homotopy.loopPostcompose_constantLoops]

theorem positiveFreeContractibleClass_natural_of_integralHomologyMap
    (oM : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (oN : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection N) (f : C(M, N))
    (hf : DifferentialGeometry.Topology.integralHomologyMap 3 f (DifferentialGeometry.Topology.ThreeManifold.fundamentalClass oM) = DifferentialGeometry.Topology.ThreeManifold.fundamentalClass oN) :
    DifferentialGeometry.Topology.Homotopy.LoopModel.FreeHomotopyClass.map (contractibleLoopPostcompose f) (DifferentialGeometry.Topology.positiveFreeContractibleClass oM) =
      DifferentialGeometry.Topology.positiveFreeContractibleClass oN := by
  unfold DifferentialGeometry.Topology.positiveFreeContractibleClass
  rw [← DifferentialGeometry.Topology.Homotopy.LoopModel.FreeHomotopyClass.map_comp]
  have hcomp : (contractibleLoopPostcompose f).comp (DifferentialGeometry.Topology.toContractibleLoops (M := M)) =
      (DifferentialGeometry.Topology.toContractibleLoops (M := N)).comp (loopPostcompose f) := rfl
  rw [hcomp, DifferentialGeometry.Topology.Homotopy.LoopModel.FreeHomotopyClass.map_comp,
    positiveFreeLoopClass_natural_of_integralHomologyMap oM oN f hf]

end DifferentialGeometry.Topology.LoopSpace
