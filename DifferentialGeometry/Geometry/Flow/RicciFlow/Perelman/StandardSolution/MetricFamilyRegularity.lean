module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardSolution
public import DifferentialGeometry.Geometry.Metric.Family.Cartesian

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry.Geometry.Curvature
namespace DifferentialGeometry.RicciFlow

theorem PartialStandardSolution.metricFamilySmoothOn (S : PartialStandardSolution) :
    MetricFamilySmoothOn (lifetimeInterval S.lifetime S.lifetime_pos) S.metric := by
  exact Geometry.Metric.Family.metricFamilySmoothOn_of_cartesian_smooth _ S.metric S.smooth

end DifferentialGeometry.RicciFlow
