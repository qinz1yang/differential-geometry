import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding
import DifferentialGeometry.Analysis.Calculus.ConformalCoordinate
import DifferentialGeometry.Geometry.Neck.StandardCapMetric
import DifferentialGeometry.Topology.Manifold.Background
import DifferentialGeometry.Geometry.Metric.Convergence.Defs
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Topology.Homotopy.LoopModel
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def standardCapRho (r : ℝ) : ℝ := if r ≤ 0 then 0 else Real.exp (-1 / r)

def standardCapEta (r : ℝ) : ℝ :=
  standardCapRho (1 - r) / (standardCapRho r + standardCapRho (1 - r))

def standardCapA0 : ℝ := Real.pi / Real.sqrt 2 - 1 / 2

def standardCapAngle (r : ℝ) : ℝ :=
  (Real.sqrt 2)⁻¹ * ∫ u in (0 : ℝ)..r, standardCapEta (u - standardCapA0)

def standardCapWarp (r : ℝ) : ℝ := Real.sqrt 2 * Real.sin (standardCapAngle r)

def standardCapInner (x v w : ThreeSpace) : ℝ :=
  if x = 0 then ⟪v, w⟫_ℝ else
    (standardCapWarp ‖x‖ / ‖x‖) ^ 2 * ⟪v, w⟫_ℝ +
      (1 - (standardCapWarp ‖x‖ / ‖x‖) ^ 2) * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ / ‖x‖ ^ 2

structure OrientedThreeStage where
  Carrier : Type u
  [topology : TopologicalSpace Carrier]
  [charts : ChartedSpace ThreeSpace Carrier]
  [smooth : IsManifold ThreeModel ∞ Carrier]
  [hausdorff : T2Space Carrier]
  [compact : CompactSpace Carrier]
  orientation : TangentOrientationSection Carrier

attribute [instance] OrientedThreeStage.topology OrientedThreeStage.charts
  OrientedThreeStage.smooth OrientedThreeStage.hausdorff OrientedThreeStage.compact

namespace OrientedThreeStage

abbrev Metric (P : OrientedThreeStage.{u}) := SmoothRiemannianMetric ThreeModel P.Carrier

def chartVector (P : OrientedThreeStage.{u}) (p x : P.Carrier) (i : Fin 3) :
    TangentSpace ThreeModel x :=
  (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).symmL ℝ x
    (EuclideanSpace.single i (1 : ℝ))

namespace IncomingSlab

variable {P : OrientedThreeStage.{u}} {a s : ℝ} 

end IncomingSlab
end OrientedThreeStage

namespace MetricCutCapEvent

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} 

end MetricCutCapEvent

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

section

open Set

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u v

namespace MetricCutCapEvent

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} 

end MetricCutCapEvent

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

open Set

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe u v

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ}

end DifferentialGeometry.RicciFlow.Surgery.Topology.MetricCutCapEvent
