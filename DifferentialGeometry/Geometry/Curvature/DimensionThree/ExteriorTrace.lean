module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.ScalarPositivity
public import DifferentialGeometry.Geometry.Metric.Path.Composition

@[expose] public section

noncomputable section

open Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem trace_traceNormalizedCurvatureEndomorphism_metricRm04At
    (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3) :
    let T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ := metricRm04At g x
    let hT : IsAlgCurvForm (fun a b c d => T ![a, b, c, d]) := by
      exact mem_algebraicCurvatureTensorSubmodule.mp
        (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    letI targetNorm : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := fun y =>
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
    letI : ∀ y : M, SeminormedAddCommGroup (TangentSpace I y) :=
      fun y => (targetNorm y).toSeminormedAddCommGroup
    letI : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) :=
      fun y => Bundle.instInnerProductSpaceReal y
    LinearMap.trace ℝ (⋀[ℝ]^2 (TangentSpace I x))
      (exteriorPower.traceNormalizedCurvatureEndomorphism T hT).toLinearMap =
      metricScalarAt g x := by
  intro T hT
  let _ := hdim
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let targetNorm : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := fun y =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let _ : ∀ y : M, SeminormedAddCommGroup (TangentSpace I y) :=
    fun y => (targetNorm y).toSeminormedAddCommGroup
  let _ : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) :=
    fun y => Bundle.instInnerProductSpaceReal y
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have horth : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    intro i j
    exact b.inner_eq_ite i j
  have htrace := trace_curvature_operator_eq_half_scalar (V := TangentSpace I x)
    (T := metricRm04At g x) hT b
  rw [htrace, DifferentialGeometry.Geometry.Curvature.metricScalarAt_eq_sum_metricRm04_orthonormal g x b.toBasis horth]
  simp only [metricRm04_apply]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  funext k
  fin_cases k <;> simp [vec4]

end DifferentialGeometry.Geometry.Curvature.DimensionThree
