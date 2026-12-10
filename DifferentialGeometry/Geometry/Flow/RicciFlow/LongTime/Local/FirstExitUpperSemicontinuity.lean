module

public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricComparison
public import DifferentialGeometry.Geometry.Metric.Family.QuadraticBounds
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Analysis.Matrix.Continuity

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime.Local

universe u

theorem exists_abs_ricci_bound {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hab : Icc a b ⊆ D.carrier) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q ∈ Icc a b, ∀ z : P.Carrier, ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
      |ricciTensor (S.metric q) z ξ ξ| ≤ K * (S.metric q).inner z ξ ξ := by
  obtain ⟨K, hK, hbound⟩ := DifferentialGeometry.Geometry.Metric.Family.exists_tensor_quadratic_bound_on_compact
    S.metric (fun t y => S.ricci t y) isCompact_Icc isCompact_univ
    (hS.smoothMetric.metricTensor_cont.mono hab) (hS.ricciCont.mono hab)
  refine ⟨K, hK, fun q hq z ξ => ?_⟩
  have hquad : tensorQuadraticForm (S.ricci q z) ξ = ricciTensor (S.metric q) z ξ ξ := by
    simp only [tensorQuadraticForm, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt]
    convert metricRicciAt_apply_eq_ricciTensor (S.metric q) z ξ ξ using 2
    funext i
    fin_cases i <;> rfl
  rw [← hquad]
  exact hbound q hq z (mem_univ z) ξ

theorem edist_lt_near_left {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier)) (hS : IsSolutionOn S D)
    {a s₀ : ℝ} (has : a < s₀) (hreg : Icc a s₀ ⊆ D.regular) (p q : P.Carrier) {X : ℝ≥0∞}
    (hX : riemannianEDistOf (S.metric s₀) p q < X) :
    ∃ s₁ : ℝ, a ≤ s₁ ∧ s₁ < s₀ ∧
      ∀ s ∈ Icc s₁ s₀, riemannianEDistOf (S.metric s) p q < X := by
  obtain ⟨K, -, hric⟩ := exists_abs_ricci_bound S hS
    (hreg.trans D.regular_subset)
  have hpde : ∀ r ∈ Icc a s₀, ∀ z : P.Carrier, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
      HasDerivWithinAt (fun u => (S.metric u).inner z v v)
        (-2 * ricciTensor (S.metric r) z v v) (Icc a s₀) r := by
    intro r hr z v
    have hraw := metricDerivAt S hS ⟨r, hreg hr⟩ z v v
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, metricRicciAt_apply_eq_ricciTensor] using
      hraw.hasDerivWithinAt (s := Icc a s₀)
  have hd : riemannianEDistOf (S.metric s₀) p q ≠ ⊤ := ne_top_of_lt hX
  have hcont : Continuous fun s : ℝ => ENNReal.ofReal (Real.exp (K * |s - s₀|)) :=
    ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const).abs))
  have hT : Tendsto (fun s : ℝ => ENNReal.ofReal (Real.exp (K * |s - s₀|)) *
      riemannianEDistOf (S.metric s₀) p q) (𝓝 s₀)
      (𝓝 (ENNReal.ofReal (Real.exp (K * |s₀ - s₀|)) *
        riemannianEDistOf (S.metric s₀) p q)) :=
    ENNReal.Tendsto.mul_const (hcont.tendsto s₀) (Or.inr hd)
  have h1 : ENNReal.ofReal (Real.exp (K * |s₀ - s₀|)) *
      riemannianEDistOf (S.metric s₀) p q = riemannianEDistOf (S.metric s₀) p q := by
    simp
  rw [h1] at hT
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hT.eventually_lt_const hX)
  refine ⟨max a (s₀ - ε / 2), le_max_left _ _, max_lt has (by linarith), fun s hs => ?_⟩
  have hsI : s ∈ Icc a s₀ := ⟨(le_max_left _ _).trans hs.1, hs.2⟩
  have hs0 : s₀ ∈ Icc a s₀ := ⟨has.le, le_rfl⟩
  have hexp := (riemannianEDistOf_exp_bounds_of_abs_ricciTensor_le (fun u => S.metric u)
    hpde hric hsI hs0 p q).2
  refine lt_of_le_of_lt hexp (hball ?_)
  have h2 : s₀ - ε / 2 ≤ s := (le_max_right _ _).trans hs.1
  rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
  linarith

end DifferentialGeometry.RicciFlow.LongTime.Local
