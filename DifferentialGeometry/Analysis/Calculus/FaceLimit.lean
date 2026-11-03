module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.OrderClosed
public import DifferentialGeometry.Topology.Order.MonotoneEndpoint

@[expose] public section

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace DifferentialGeometry.RicciFlow.Extinction.Families

theorem antitoneOn_Ioo_le_endpoints {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (ha : AntitoneOn f (Ioo a b)) :
    f b ≤ f a :=
  DifferentialGeometry.Topology.antitoneOn_Ioo_le_right hab hf ha

end DifferentialGeometry.RicciFlow.Extinction.Families
