module

public import DifferentialGeometry.Geometry.Operator.WeightedLaplacianTensorNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MetricCompatibleTimeDerivative
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.RicciScalar
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Topology.Order.Interval

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow DifferentialGeometry.Tensor.RSTensor
open Bundle Filter Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {T : ℝ} {hT : 0 < T}

theorem laplacian_normSq0S_eq (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) (x : M) :
    ΔG g (⟨fun y => normSq0S g y s (A y), normSq0S_smooth g A⟩ : C^∞⟮I, M; ℝ⟯) x =
      2 * inner0S g x s (roughLap0STensor g (iterCov g s A 2 x)) (A x) +
        2 * normSq0S g x (s + 1) (iterCov g s A 1 x) := by
  have h : weightedLaplacian g (0 : C^∞⟮I, M; ℝ⟯)
      (⟨fun y => normSq0S g y s (A y), normSq0S_smooth g A⟩ : C^∞⟮I, M; ℝ⟯) x =
      2 * inner0S g x s (weightedRoughLaplacian0S g 0 A x) (A x) +
        2 * normSq0S g x (s + 1) (iterCov g s A 1 x) :=
    weightedLaplacian_normSq0S g (0 : C^∞⟮I, M; ℝ⟯) A x
  have hgrad0 : gradFun g ((0 : C^∞⟮I, M; ℝ⟯) : M → ℝ) x = 0 := by
    apply SmoothRiemannianMetric.eq_of_inner_eq g
    intro u
    rw [inner_gradFun]
    have h0 : ((0 : C^∞⟮I, M; ℝ⟯) : M → ℝ) = fun _ => 0 := rfl
    rw [h0, mfderiv_const]
    simp only [zero_apply, map_zero]
    rfl
  have h2 : ΔG g (⟨fun y => normSq0S g y s (A y), normSq0S_smooth g A⟩ : C^∞⟮I, M; ℝ⟯) x -
      g.inner x (gradFun g ((0 : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
        (gradFun g (fun y => normSq0S g y s (A y)) x) =
      2 * inner0S g x s (roughLap0STensor g (iterCov g s A 2 x) -
        tensor0SCurry s x (iterCov g s A 1 x) (gradFun g ((0 : C^∞⟮I, M; ℝ⟯) : M → ℝ) x))
          (A x) + 2 * normSq0S g x (s + 1) (iterCov g s A 1 x) := h
  rw [hgrad0, map_zero, zero_apply, sub_zero, map_zero, sub_zero] at h2
  exact h2

theorem ricciTimeCorrection_of_finrank_eq_two (hdim : Module.finrank ℝ E = 2)
    (g : SmoothRiemannianMetric I M) {x : M}
    (A : Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2 x) :
    ricciTimeCorrection g A = metricScalarAt g x • A := by
  have hsharp : ∀ w : TangentSpace I x, ricciSharp g x w = (metricScalarAt g x / 2) • w := by
    intro w
    apply SmoothRiemannianMetric.eq_of_inner_eq g
    intro u
    rw [inner_ricciSharp, ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two g hdim,
      map_smul, smul_apply, smul_eq_mul]
  refine tensor0SSpace_ext 2 x fun v => ?_
  rw [ricciTimeCorrection_apply, Fin.sum_univ_two, Tensor0SSpace.smul_apply, hsharp, hsharp,
    A.map_update_smul, A.map_update_smul, Function.update_eq_self, Function.update_eq_self]
  simp only [smul_eq_mul]
  ring

end DifferentialGeometry.Geometry
