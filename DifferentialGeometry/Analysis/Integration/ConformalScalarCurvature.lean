module

public import DifferentialGeometry.Analysis.Heat.Kernel.Basic
public import DifferentialGeometry.Analysis.Heat.Smoothing.Scalar.HeatFlow
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Rellich
public import DifferentialGeometry.Analysis.Heat.Parametrix.WeightedDiagonalAsymptotics
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.DenselyOrdered

@[expose] public section
section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Integration

open _root_.Bundle MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem integral_divergence_mul_heatKernel_diagonal_eq_zero_of_conformal
    (hn : Module.finrank Real E = 2) (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : Geometry.IsConformalVectorField g X) {t : Real} (ht : 0 < t) :
    (∫ x, divergenceG g X x * Heat.Kernel.heatKernel g t x x
      ∂riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
  have hdiv := DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (DivergenceTheorem.Local.divergence_g_contMDiff g X).continuous
    (HasCompactSupport.of_compactSpace (divergenceG g X))
  rw [Heat.Kernel.integral_mul_heatKernel_diagonal g ht hdiv]
  calc
    _ = ∑' _i : Heat.Smoothing.Scalar.ScalarTensorEigenIdx g, (0 : Real) := by
      apply tsum_congr
      intro i
      have h := DivergenceTheorem.integral_divergence_mul_sq_eq_zero_of_conformal_of_eigenfunction hn g
        ⟨(Spectral.Scalar.scalarEigenFunction g i).toFun, (Spectral.Scalar.scalarEigenFunction g i).smooth⟩ X hX
        (fun x => congrArg (fun u => u.toFun x) (scalarEigenFunction_laplacian_eq g i))
      change (∫ x, divergenceG g X x * (Spectral.Scalar.scalarEigenFunction g i).toFun x ^ 2
        ∂riemannianVolumeMeasure (I := I) (M := M) g) = 0 at h
      rw [h, mul_zero]
    _ = 0 := tsum_zero

end DifferentialGeometry.Analysis.Integration
end
end

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Integration

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
open DifferentialGeometry.Analysis.Heat.Kernel
open Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem integral_inner_gradientFun_metricScalarAt_eq_zero_of_conformal_of_local_heatKernel_bound
    (g : SmoothRiemannianMetric I M) (hn : Module.finrank ℝ E = 2)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : Geometry.IsConformalVectorField g X) {T : ℝ} (hT : 0 < T)
    (hlocal : ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
        |heatKernel g t x x - 1 / (4 * Real.pi * t) -
          Geometry.Curvature.metricScalarAt g x / (24 * Real.pi)| ≤ t * C) :
    (∫ x, g.inner x (gradientFun g (Geometry.Curvature.metricScalarAt g) x) (X x)
      ∂riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  have hdiv : Integrable (divergenceG g X) μ :=
    DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (DivergenceTheorem.Local.divergence_g_contMDiff g X).continuous (HasCompactSupport.of_compactSpace _)
  have hzero {t : ℝ} (ht : 0 < t) :
      (∫ x, divergenceG g X x * (heatKernel g t x x - 1 / (4 * Real.pi * t)) ∂μ) = 0 := by
    have hkernel : Continuous (fun x => heatKernel g t x x) :=
      (continuousOn_heatKernel g).comp_continuous
        (continuous_const.prodMk (continuous_id.prodMk continuous_id))
        (fun _ => ⟨ht, mem_univ _⟩)
    have hprod : Integrable (fun x => divergenceG g X x * heatKernel g t x x) μ :=
      DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
        ((DivergenceTheorem.Local.divergence_g_contMDiff g X).continuous.mul hkernel)
        (HasCompactSupport.of_compactSpace _)
    simp_rw [mul_sub]
    rw [integral_sub hprod (hdiv.mul_const _), integral_mul_const,
      integral_divergence_mul_heatKernel_diagonal_eq_zero_of_conformal hn g X hX ht,
      DivergenceTheorem.Global.integral_divergence_eq_zero_of_compact g X, zero_mul, sub_zero]
  have hlim := Heat.Parametrix.tendsto_integral_mul_heatKernel_diagonal_sub_leading_of_local_bound
    (g := g) (T := T) hT hlocal hdiv
  have hzlim : Tendsto (fun t => ∫ x, divergenceG g X x *
      (heatKernel g t x x - 1 / (4 * Real.pi * t)) ∂μ) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hzero ht).symm
  have hpair : (∫ x, divergenceG g X x * Geometry.Curvature.metricScalarAt g x ∂μ) = 0 :=
    (div_eq_zero_iff.mp (tendsto_nhds_unique hlim hzlim)).resolve_right (by positivity)
  have hibp := DivergenceTheorem.Global.integral_tangentSectionAction_eq_neg_integral_smul_divergence g
    (Geometry.Curvature.metricScalar_smooth g) X (HasCompactSupport.of_compactSpace X)
  simp_rw [inner_gradientFun]
  change (∫ x, DirectionalDerivative.tangentSectionAction X (Geometry.Curvature.metricScalarAt g) x ∂μ) = 0
  rw [hibp]
  have hpair' : (∫ x, Geometry.Curvature.metricScalarAt g x * divergenceG g X x ∂μ) = 0 := by
    simpa only [mul_comm] using hpair
  rw [hpair', neg_zero]

omit [NeZero (Module.finrank ℝ E)] in
theorem kazdan_warner
    (g : SmoothRiemannianMetric I M) (hn : Module.finrank ℝ E = 2)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : Geometry.IsConformalVectorField g X) :
    (∫ x, g.inner x (gradientFun g (Geometry.Curvature.metricScalarAt g) x) (X x)
      ∂riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  exact integral_inner_gradientFun_metricScalarAt_eq_zero_of_conformal_of_local_heatKernel_bound
    g hn X hX zero_lt_one
    (Heat.Parametrix.exists_heatKernel_diagonal_sub_leading_local_bound g hn 1)

end DifferentialGeometry.Analysis.Integration
