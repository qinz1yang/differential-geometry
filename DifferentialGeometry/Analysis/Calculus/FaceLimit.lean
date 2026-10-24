import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.OrderClosed
import DifferentialGeometry.Analysis.ODE.Comparison.WeightedEndpoint
import DifferentialGeometry.Topology.Order.MonotoneEndpoint

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace DifferentialGeometry.RicciFlow.Extinction.Families

theorem antitoneOn_Ioo_le_endpoints {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (ha : AntitoneOn f (Ioo a b)) :
    f b ≤ f a :=
  DifferentialGeometry.Topology.antitoneOn_Ioo_le_right hab hf ha

theorem integrated_comparison_le_endpoints {rho w : ℝ → ℝ} {a b k : ℝ} (hab : a < b)
    (hrho : ContinuousOn rho (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hint : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo s b,
      Real.exp (∫ r in s..t, rho r) * w t ≤
        w s - k * ∫ v in s..t, Real.exp (∫ r in s..v, rho r)) :
    Real.exp (∫ r in a..b, rho r) * w b ≤
      w a - k * ∫ v in a..b, Real.exp (∫ r in a..v, rho r) :=
  DifferentialGeometry.Analysis.exp_integral_mul_le_of_forall_subinterval hab hrho hw hint

end DifferentialGeometry.RicciFlow.Extinction.Families
