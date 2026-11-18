module

public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.Bochner
public import DifferentialGeometry.Geometry.Operator.Hessian
public import DifferentialGeometry.Geometry.Operator.TracelessHessian

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle Filter MeasureTheory
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff BigOperators _root_.Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [I.Boundaryless] [T2Space M]
variable [CompactSpace M] [NeZero (Module.finrank Real E)]

private local instance surfaceGaugeMeasurable : MeasurableSpace M := borel M
private local instance surfaceGaugeBorel : BorelSpace M := ⟨rfl⟩

theorem integral_tracelessHess_normSq (hdim : Module.finrank Real E = 2)
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯) :
    (∫ x, normSq0S (I := I) g x 2 (tracelessHessAt (I := I) g f x)
        ∂riemannianVolumeMeasure I M g) =
      (1 / 2 : Real) * (∫ x, (ΔG (I := I) g f x) ^ 2
        ∂riemannianVolumeMeasure I M g) -
        (1 / 2 : Real) * ∫ x, metricScalarAt (I := I) g x * normGradSqFun (I := I) g f x
          ∂riemannianVolumeMeasure I M g := by
  have hfmc : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  have hint : ∀ {G : M → Real}, Continuous G → Integrable G (riemannianVolumeMeasure I M g) :=
    fun hG => hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hB := integral_laplacian_sq_eq_integral_hessian_sq_add_half_scalar_grad_sq g hdim f
  simp only at hB
  have hΔ : Continuous (fun x : M => ΔG (I := I) g f x) := (Δ_g_contMDiff g f).continuous
  have htr : ∀ x : M, normSq0S (I := I) g x 2 (tracelessHessAt (I := I) g f x) =
      normSq0S (I := I) g x 2 (hessTensorAt (I := I) g f x) - (ΔG (I := I) g f x) ^ 2 / 2 :=
    fun x => surfaceEntropy_traceFree_hessian_norm g hdim f x
  simp_rw [htr]
  have hI1 : Integrable (fun x => normSq0S (I := I) g x 2 (hessTensorAt (I := I) g f x))
      (riemannianVolumeMeasure I M g) := hint (continuous_normSq_hessTensor hdim g f)
  have hI2 : Integrable (fun x => ΔG (I := I) g f x ^ 2 / 2) (riemannianVolumeMeasure I M g) :=
    hint ((hΔ.pow 2).div_const 2)
  rw [integral_sub hI1 hI2, integral_div]
  linarith

end DifferentialGeometry.Geometry.Curvature
