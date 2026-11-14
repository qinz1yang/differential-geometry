module

public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import DifferentialGeometry.Topology.Homology.ManifoldLocalization
public import DifferentialGeometry.Topology.ThreeManifold.LocalOrientation

@[expose] public section

noncomputable section
open Set Module
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.Topology.ThreeManifold

theorem absoluteToRelative_family_injective
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M]
    [T2Space M] [CompactSpace M] :
    Function.Injective (fun a : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3 =>
      fun x : M => DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 a) := by
  let uliftChart := (Homeomorph.ulift (X := DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace)).symm.toOpenPartialHomeomorph
  let : ChartedSpace (ULift.{u} DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace) M :=
    { atlas := (fun e : OpenPartialHomeomorph M DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace => e.trans uliftChart) ''
        atlas DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M
      chartAt := fun x => (chartAt DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace x).trans uliftChart
      mem_chart_source := fun x => by
        rw [OpenPartialHomeomorph.trans_source]
        exact ⟨mem_chart_source DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace x, trivial⟩
      chart_mem_atlas := fun x => ⟨chartAt DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace x, chart_mem_atlas DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace x, rfl⟩ }
  exact DifferentialGeometry.Topology.integralAbsoluteToRelative_family_injective
    (E := ULift.{u} DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace) 3 (by
      rw [(ULift.moduleEquiv (R := ℝ) (M := DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace)).finrank_eq]
      simp)

end DifferentialGeometry.Topology.ThreeManifold
