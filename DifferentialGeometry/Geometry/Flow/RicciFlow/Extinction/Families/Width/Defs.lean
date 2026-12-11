module

public import DifferentialGeometry.Topology.ThreeManifold.EventData.Components
public import DifferentialGeometry.Geometry.Metric.SolutionBasic.Defs

@[expose] public section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.Extinction.Families
open DifferentialGeometry.Topology.ThreeManifold.EventData

universe u

def componentHalfScalar (P : OrientedThreeStage.{u})
    (F : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier))
    (c : ConnectedComponents P.Carrier) (t : ℝ) : ℝ :=
  sInf (range (fun x : (P.component c).Carrier => F.scalar t x.1)) / 2

def componentFactor (P : OrientedThreeStage.{u})
    (F : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier))
    (c : ConnectedComponents P.Carrier) (s t : ℝ) : ℝ :=
  Real.exp (∫ r in s..t, componentHalfScalar P F c r)

def componentAffine (P : OrientedThreeStage.{u})
    (F : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier))
    (c : ConnectedComponents P.Carrier) (s t z : ℝ) : ℝ :=
  (componentFactor P F c s t)⁻¹ *
    (z - 2 * Real.pi * ∫ r in s..t, componentFactor P F c s r)

end DifferentialGeometry.RicciFlow.Extinction.Families
