import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.OrderClosed
import DifferentialGeometry.Analysis.ODE.Comparison.WeightedComparison
import DifferentialGeometry.Topology.Order.MonotoneEndpoint

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace DifferentialGeometry.RicciFlow.Extinction.Families

theorem antitoneOn_Ioo_le_endpoints {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (ha : AntitoneOn f (Ioo a b)) :
    f b ≤ f a :=
  DifferentialGeometry.Topology.antitoneOn_Ioo_le_right hab hf ha

end DifferentialGeometry.RicciFlow.Extinction.Families
