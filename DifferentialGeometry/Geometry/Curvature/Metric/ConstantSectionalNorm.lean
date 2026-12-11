module

public import DifferentialGeometry.Geometry.Curvature.ConstantSectional
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNorm
public import DifferentialGeometry.Geometry.Curvature.Metric.ConstantCurvatureNorm
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open scoped Manifold ContDiff BigOperators InnerProductSpace

namespace DifferentialGeometry.Geometry.Curvature

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem normSq0S_metricRm04At_eq_of_constant_sectional_numerator
    (g : SmoothRiemannianMetric I M) (x : M) (κ : ℝ)
    (hsec : ∀ u v : TangentSpace I x,
      metricRm04StandardAt g x u v v u =
        κ * (g.inner x u u * g.inner x v v - g.inner x u v ^ 2)) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g x 4 (metricRm04At g x) =
      2 * (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 := by
  classical
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis g x
  have hinv := metricInverseInBasis_of_orthonormal g basis hON
  let tuple (X Y Z W : TangentSpace I x) : Fin 4 → TangentSpace I x :=
    show Fin 4 → TangentSpace I x from
      Fin.cons X (Fin.cons Y (Fin.cons Z (fun _ : Fin 1 => W)))
  have htuple (X Y Z W : TangentSpace I x) : tuple X Y Z W = vec4 X Y Z W := by
    funext a
    fin_cases a <;> rfl
  let R : TangentSpace I x → TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ :=
    fun X Y Z W => metricRm04At g x (tuple X Y Z W)
  have hR (X Y Z W : TangentSpace I x) :
      R X Y Z W =
        κ * (g.inner x X W * g.inner x Y Z - g.inner x X Z * g.inner x Y W) := by
    rw [show R X Y Z W = metricRm04StandardAt g x X Y Z W by
      unfold R
      rw [htuple]
      rfl]
    exact metricRm04StandardAt_eq_of_constant_sectional_numerator
      g x κ hsec X Y Z W
  rw [normSq0S_identity_eq_sum_sq g x 4 basis hinv]
  simp_rw [TensorField.Coordinates.component0S_apply]
  rw [sum_fin_succ_fun 3]
  simp_rw [sum_fin_succ_fun 2, sum_fin_succ_fun 1, sum_fin_one_fun]
  have hgen := normSq_eq_of_constant_curvature
    (V := TangentSpace I x) (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))
    κ (fun X Y => g.inner x X Y) R hR basis hON
  let pat (i j k l : Fin (Module.finrank ℝ (TangentSpace I x))) :
      Fin 4 → Fin (Module.finrank ℝ (TangentSpace I x)) :=
    show Fin 4 → Fin (Module.finrank ℝ (TangentSpace I x)) from
      Fin.cons i (Fin.cons j (Fin.cons k (fun _ : Fin 1 => l)))
  have htuple_basis (i j k l : Fin (Module.finrank ℝ (TangentSpace I x))) :
      tuple (basis i) (basis j) (basis k) (basis l) =
        (fun a : Fin 4 => basis (pat i j k l a)) := by
    funext a
    fin_cases a <;> rfl
  change (∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
      ∑ j : Fin (Module.finrank ℝ (TangentSpace I x)),
        ∑ k : Fin (Module.finrank ℝ (TangentSpace I x)),
          ∑ l : Fin (Module.finrank ℝ (TangentSpace I x)),
            (metricRm04At g x (tuple (basis i) (basis j) (basis k) (basis l))) ^ 2) = _
  have hdim : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  simpa only [Fintype.card_fin, hdim, R] using hgen

theorem curvDerivNormSq_zero_eq_of_constant_sectional_numerator
    (g : SmoothRiemannianMetric I M) (x : M) (κ : ℝ)
    (hsec : ∀ u v : TangentSpace I x,
      metricRm04StandardAt g x u v v u =
        κ * (g.inner x u u * g.inner x v v - g.inner x u v ^ 2)) :
    curvDerivNormSq 0 g x =
      2 * (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 := by
  change DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g x 4 (metricRm04At g x) = _
  exact normSq0S_metricRm04At_eq_of_constant_sectional_numerator g x κ hsec

theorem curvatureDerivativeNorm_zero_sq_eq_of_constant_sectional_numerator
    (g : SmoothRiemannianMetric I M) (x : M) (κ : ℝ)
    (hsec : ∀ u v : TangentSpace I x,
      metricRm04StandardAt g x u v v u =
        κ * (g.inner x u u * g.inner x v v - g.inner x u v ^ 2)) :
    curvatureDerivativeNorm g 0 x ^ 2 =
      2 * (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 := by
  rw [curvatureDerivativeNorm_sq_eq_normSq]
  exact normSq0S_metricRm04At_eq_of_constant_sectional_numerator g x κ hsec

theorem curvatureDerivativeNorm_zero_sq_eq_three_quarters_of_constant_sectional_neg_quarter
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ E = 3)
    (hsec : ∀ u v : TangentSpace I x,
      metricRm04StandardAt g x u v v u = -(1 / 4 : ℝ) *
        (g.inner x u u * g.inner x v v - g.inner x u v ^ 2)) :
    curvatureDerivativeNorm g 0 x ^ 2 = 3 / 4 := by
  rw [curvatureDerivativeNorm_zero_sq_eq_of_constant_sectional_numerator
    g x (-(1 / 4 : ℝ)) hsec, hdim]
  norm_num

theorem curvatureDerivativeNorm_zero_le_one_of_constant_sectional_neg_quarter
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ E = 3)
    (hsec : ∀ u v : TangentSpace I x,
      metricRm04StandardAt g x u v v u = -(1 / 4 : ℝ) *
        (g.inner x u u * g.inner x v v - g.inner x u v ^ 2)) :
    curvatureDerivativeNorm g 0 x ≤ 1 := by
  have hs := curvatureDerivativeNorm_zero_sq_eq_three_quarters_of_constant_sectional_neg_quarter
    g x hdim hsec
  nlinarith [sq_nonneg (curvatureDerivativeNorm g 0 x - 1)]

end DifferentialGeometry.Geometry.Curvature
