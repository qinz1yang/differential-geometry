module

public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Analysis.Calculus.Matrix.Continuity

public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace OrientedThreeStage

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
