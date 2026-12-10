module

public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling
public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough

public section


set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Operator

noncomputable section

open _root_.Bundle Manifold DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem metricSharp_scaleMetric
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M) (x : M)
    (alpha : Module.Dual Real (TangentSpace I x)) :
    DifferentialGeometry.Geometry.Metric.metricSharp (I := I) (scaleMetric (I := I) c hc g) x alpha =
      c⁻¹ • DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g x alpha := by
  apply DifferentialGeometry.Geometry.Metric.metricFlatLinear_injective (I := I) (scaleMetric (I := I) c hc g) x
  ext w
  simp only [DifferentialGeometry.Geometry.Metric.metricFlatLinear_apply]
  calc
    (scaleMetric (I := I) c hc g).inner x
        (DifferentialGeometry.Geometry.Metric.metricSharp (I := I) (scaleMetric (I := I) c hc g) x alpha) w =
        alpha w := DifferentialGeometry.Geometry.Metric.inner_metricSharp (I := I) (scaleMetric (I := I) c hc g) x alpha w
    _ =
        (scaleMetric (I := I) c hc g).inner x
          (c⁻¹ • DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g x alpha) w := by
          have hinner :
              ((g.inner x) (DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g x alpha)) w =
                alpha w := by
            exact DifferentialGeometry.Geometry.Metric.inner_metricSharp (I := I) g x alpha w
          symm
          calc
            (scaleMetric (I := I) c hc g).inner x
                (c⁻¹ • DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g x alpha) w =
                c * (c⁻¹ *
                  ((g.inner x) (DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g x alpha)) w) := by
                  rw [scaleMetric_inner]
                  simp only [DifferentialGeometry.Geometry.Metric.metricSharp, map_smul, FunLike.coe_smul,
                    Pi.smul_apply, smul_eq_mul]
            _ = c * (c⁻¹ * alpha w) :=
                congrArg (fun z : Real => c * (c⁻¹ * z)) hinner
            _ = alpha w := by
                field_simp [ne_of_gt hc]

theorem gradientFun_scale
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    (f : M -> Real) (x : M) :
    gradientFun (I := I) (scaleMetric (I := I) c hc g) f x =
      c⁻¹ • gradientFun (I := I) g f x := by
  change DifferentialGeometry.Geometry.Metric.metricSharp (I := I) (scaleMetric (I := I) c hc g) x
      (mvfderiv (I := I) f x).toLinearMap =
    c⁻¹ • DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g x (mvfderiv (I := I) f x).toLinearMap
  exact metricSharp_scaleMetric (I := I) c hc g x
    (mvfderiv (I := I) f x).toLinearMap

theorem laplacian_scaleMetric
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (c : Real) (hc : 0 < c)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    {f : M -> Real} {x : M}
    (hgrad : MDiffAt (T% fun y : M => gradientFun (I := I) g f y) x) :
    laplacian (I := I) cov (scaleMetric (I := I) c hc g) f x =
      c⁻¹ * laplacian (I := I) cov g f x := by
  have hgrad_eq :
      gradientFun (I := I) (scaleMetric (I := I) c hc g) f =
        c⁻¹ • gradientFun (I := I) g f := by
    funext y
    exact gradientFun_scale (I := I) c hc g f y
  calc
    laplacian (I := I) cov (scaleMetric (I := I) c hc g) f x =
        divergence (I := I) cov (c⁻¹ • gradientFun (I := I) g f) x := by
          simp [laplacian, hgrad_eq]
    _ = c⁻¹ * laplacian (I := I) cov g f x := by
          simpa [laplacian] using
            divergence_const_smul (I := I) cov inferInstance c⁻¹ hgrad

theorem laplacian_scaleMetric_const_smul
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (c : Real) (hc : 0 < c)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    {f : M -> Real} {x : M}
    (hf : ∀ y : M, MDifferentiableAt I 𝓘(Real, Real) f y)
    (hgrad : MDiffAt (T% fun y : M => gradientFun (I := I) g f y) x) :
    laplacian (I := I) cov (scaleMetric (I := I) c hc g) (c⁻¹ • f) x =
      c⁻¹ * c⁻¹ * laplacian (I := I) cov g f x := by
  have hgradScaled :
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (scaleMetric (I := I) c hc g) f y) x := by
    have hscale :
        MDiffAt (T% fun y : M =>
          c⁻¹ • gradientFun (I := I) g f y) x := by
      simpa [Pi.smul_apply] using
        (mdifferentiableAt_const (I := I) (c := c⁻¹)).smul_section hgrad
    have hpt : ∀ y : M,
        gradientFun (I := I) (scaleMetric (I := I) c hc g) f y =
          c⁻¹ • gradientFun (I := I) g f y := by
      intro y
      exact gradientFun_scale (I := I) c hc g f y
    have htotal :
        (T% fun y : M =>
          gradientFun (I := I) (scaleMetric (I := I) c hc g) f y) =
          (T% fun y : M => c⁻¹ • gradientFun (I := I) g f y) := by
      funext y
      rw [hpt y]
    rw [htotal]
    exact hscale
  rw [laplacian_const_smul (I := I) cov (scaleMetric (I := I) c hc g)
    c⁻¹ hf hgradScaled]
  rw [laplacian_scaleMetric (I := I) c hc cov g hgrad]
  ring

theorem metricTracePair0SAt_scaleMetric
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    {x : M} (B : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 x) :
    metricTracePair0SAt (I := I) (scaleMetric (I := I) c hc g) B =
      c⁻¹ * metricTracePair0SAt (I := I) g B := by
  classical
  let basis : Module.Basis (DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E)
    Real (TangentSpace I x) :=
      DifferentialGeometry.Geometry.Coordinates.coordinateFrameAtToBasis (I := I) x
  let gInv : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E -> Real :=
    fun k l =>
      DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.inverseMetricFlatModelInChartComponent (I := I) g x k
        l (extChartAt I x x)
  have hinv : MetricInverseInBasis (I := I) g x basis gInv :=
    Coordinates.MetricCompatibility.inverseMetricFlatModelInChart_metricInverseInBasis_center (I := I) g x
  have hinvScale :
      MetricInverseInBasis (I := I) (scaleMetric (I := I) c hc g) x basis
        (fun i j => c⁻¹ * gInv i j) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.metricInvBasis_scale (I := I) c hc g basis gInv hinv
  rw [metricTracePair0SAt_eq_sum_basis (I := I) (scaleMetric (I := I) c hc g)
      basis (fun i j => c⁻¹ * gInv i j) hinvScale,
    metricTracePair0SAt_eq_sum_basis (I := I) g basis gInv hinv]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end

end DifferentialGeometry.Geometry.Operator
