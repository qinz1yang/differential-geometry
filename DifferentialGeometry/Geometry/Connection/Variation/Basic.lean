import DifferentialGeometry.Geometry.Connection.LeviCivita.Basic
import DifferentialGeometry.Geometry.Metric.Family.Basic
import DifferentialGeometry.Tensor.RSTensor.Coordinates.FieldComponents

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Connection

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def metricVariationComponent
    (v : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (x : M) (X Y : TangentSpace I x) : Real :=
  v x (fun q : Fin 2 => if q = 0 then X else Y)

structure MetricPotentialVariationPath
    (g : SmoothRiemannianMetric I M) (potential : M -> Real) where
  connectionFamily :
    DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real
  potentialPath : Real -> M -> Real
  base : Real
  metricBase : connectionFamily.metric base = g
  potentialBase : potentialPath base = potential

namespace MetricPotentialVariationPath

variable {g : SmoothRiemannianMetric I M} {potential : M -> Real}

omit [FiniteDimensional ℝ E] in
@[simp] theorem metric_base
    (path : MetricPotentialVariationPath (I := I) g potential) :
    path.connectionFamily.metric path.base = g :=
  path.metricBase

omit [FiniteDimensional ℝ E] in
@[simp] theorem potential_base
    (path : MetricPotentialVariationPath (I := I) g potential) :
    path.potentialPath path.base = potential :=
  path.potentialBase

end MetricPotentialVariationPath

structure IsMetricPotentialVariationPath
    {g : SmoothRiemannianMetric I M} {potential : M -> Real}
    (path : MetricPotentialVariationPath (I := I) g potential)
    (metricVariation :
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 2)
    (potentialVariation : M -> Real) : Prop where
  leviCivita :
    ∀ s : Real,
      DifferentialGeometry.Geometry.Connection.IsLeviCivita (I := I) (path.connectionFamily.connection s)
        (path.connectionFamily.metric s)
  metric_deriv :
    ∀ x : M, ∀ X Y : TangentSpace I x,
      HasDerivAt
        (fun s : Real => (path.connectionFamily.metric s).inner x X Y)
        (metricVariationComponent (I := I) metricVariation x X Y)
        path.base
  potential_deriv :
    ∀ x : M,
      HasDerivAt (fun s : Real => path.potentialPath s x)
        (potentialVariation x) path.base

end DifferentialGeometry.Geometry.Connection
