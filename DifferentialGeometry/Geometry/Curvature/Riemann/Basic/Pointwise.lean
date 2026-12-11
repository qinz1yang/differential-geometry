module

public import DifferentialGeometry.Geometry.Curvature.Riemann.Basic.Field
public import DifferentialGeometry.Geometry.Curvature.Riemann.Tensor
public import DifferentialGeometry.Geometry.Metric.Duality
public import DifferentialGeometry.Geometry.Curvature.Riemann.Basic.Pointwise.Defs
import all DifferentialGeometry.Geometry.TensorField.Defs

public section


noncomputable section

set_option autoImplicit false

open Bundle DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Connection
open scoped BigOperators Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {H : Type _} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type _} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace CovariantDerivative

omit [CompleteSpace E] in
@[simp] private theorem riemannCurvatureCotangent_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞) (x : M)
    (α : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (X Y Z : TangentSpace I x) :
    riemannCurvatureCotangent cov hcov x α X Y Z =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual α
        (connectionRiemannCurvatureField cov
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x) := rfl

@[simp]
theorem riemannCurvatureAt_apply_const
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞) {x : M}
    (α : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (X Y Z : TangentSpace I x) :
    riemannCurvatureAt cov hcov x α (vec3 X Y Z) =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual α
        (connectionRiemannCurvatureField cov
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x) := by
  change (riemannCurvatureModel cov hcov x α) (vec3 X Y Z) =
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual α
      (connectionRiemannCurvatureField cov
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x)
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem connectionRiemannCurvatureField_tangentConst_congr
    (D C : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hD : CovariantDerivative.ContMDiffCovariantDerivativeLocally D ∞)
    (hC : CovariantDerivative.ContMDiffCovariantDerivativeLocally C ∞)
    (hDC : ∀ (σ : (y : M) → TangentSpace I y) (y : M),
      MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% σ) y → D σ y = C σ y)
    (x : M) (X Y Z : TangentSpace I x) :
    connectionRiemannCurvatureField D
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x =
      connectionRiemannCurvatureField C
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
        (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x := by
  have hZ : ∀ᶠ y in 𝓝 x,
      D (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) y =
        C (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) y := by
    filter_upwards [(trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I) x)] with y hy
    apply hDC
    exact TensorNabla.mdifferentiableAt_tangentConstInChart_of_mem
      (𝕜 := Real) (I := I) (x₀ := x) (p := y)
      ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z) hy
  have hinner (V : TangentSpace I x) :
      D (fun y => D (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) y
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x V) y)) x =
        C (fun y => C (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) y
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x V) y)) x := by
    calc
      _ = D (fun y => C (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) y
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x V) y)) x := by
        apply D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          (cov_tangentConst_apply_mdiffAt_self D hD x Z V)
          (cov_tangentConst_apply_mdiffAt_self C hC x Z V) (by simp)
        filter_upwards [hZ] with y hy
        rw [hy]
      _ = _ := hDC _ x (cov_tangentConst_apply_mdiffAt_self C hC x Z V)
  unfold connectionRiemannCurvatureField
  rw [hinner Y, hinner X,
    hDC _ x (DifferentialGeometry.Geometry.Connection.mdifferentiableAt_tangentConstInChart_self (I := I) x Z)]

theorem riemannCurvatureAt_congr
    (D C : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hD : CovariantDerivative.ContMDiffCovariantDerivativeLocally D ∞)
    (hC : CovariantDerivative.ContMDiffCovariantDerivativeLocally C ∞)
    (hDC : ∀ (σ : (y : M) → TangentSpace I y) (y : M),
      MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% σ) y → D σ y = C σ y)
    (x : M) :
    riemannCurvatureAt D hD x = riemannCurvatureAt C hC x := by
  apply DFunLike.ext
  intro α
  apply tensor0SSpace_ext 3 x
  intro v
  have hv : v = vec3 (v 0) (v 1) (v 2) := by
    funext i
    fin_cases i <;> simp [vec3]
  rw [hv, riemannCurvatureAt_apply_const, riemannCurvatureAt_apply_const,
    connectionRiemannCurvatureField_tangentConst_congr D C hD hC hDC]

omit [CompleteSpace E] in
@[simp] private theorem tangentFlatCotangentModelCLM_apply
    (g : SmoothRiemannianMetric I M) (x : M) (W : TangentSpace I x) :
    tangentFlatCotangentModelCLM (I := I) g x W =
      (continuousMultilinearCurryFin1 Real E Real).symm
        (LinearMap.toContinuousLinearMap ((DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g x) W)) := by
  simp [tangentFlatCotangentModelCLM]

@[simp]
theorem riemannCurvature04At_apply_const
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞) {x : M}
    (X Y Z W : TangentSpace I x) :
    riemannCurvature04At g cov hcov x (vec4 X Y Z W) =
      g.inner x W
        (connectionRiemannCurvatureField cov
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x) := by
  dsimp [riemannCurvature04At]
  rw [tensor04StandardOfOutAt_apply]
  let modelVec : Fin 4 → E := fun i =>
    tangentSpaceModelContinuousLinearEquiv (I := I) x (vec4 W X Y Z i)
  change
    (ContinuousLinearMap.uncurryLeft
        (𝕜 := Real) (n := 3) (Ei := fun _ : Fin 4 => E) (G := Real)
        (((TensorRSSpace.toModel (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            (riemannCurvatureAt cov hcov x)).comp
          (tangentFlatCotangentModelCLM (I := I) g x)) :
          E →L[Real] ContinuousMultilinearMap Real (fun _ : Fin 3 => E) Real))
        modelVec =
      g.inner x W
        (connectionRiemannCurvatureField cov
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x)
  rw [ContinuousLinearMap.uncurryLeft_apply]
  rw [ContinuousLinearMap.comp_apply]
  unfold TensorRSSpace.toModel
  rw [tensorRSSpace_continuousLinearEquiv_apply_apply]
  change
    riemannCurvatureAt cov hcov x
        (Tensor0SSpace.ofModel (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          (tangentFlatCotangentModelCLM (I := I) g x W))
        (fun i : Fin 3 => vec4 W X Y Z i.succ) =
      g.inner x W
        (connectionRiemannCurvatureField cov
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x)
  rw [show (fun i : Fin 3 => vec4 W X Y Z i.succ) = vec3 X Y Z by
    funext i
    fin_cases i <;> simp [vec3, vec4]]
  rw [riemannCurvatureAt_apply_const]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply]
  change
    (tangentFlatCotangentModelCLM (I := I) g x W)
        (fun _ : Fin 1 =>
          connectionRiemannCurvatureField cov
            (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
            (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x) =
      g.inner x W
        (connectionRiemannCurvatureField cov
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x X)) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Y))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x Z)) x)
  rw [tangentFlatCotangentModelCLM_apply]
  rfl

theorem riemannCurvature04At_congr
    (g : SmoothRiemannianMetric I M)
    (D C : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hD : CovariantDerivative.ContMDiffCovariantDerivativeLocally D ∞)
    (hC : CovariantDerivative.ContMDiffCovariantDerivativeLocally C ∞)
    (hDC : ∀ (σ : (y : M) → TangentSpace I y) (y : M),
      MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% σ) y → D σ y = C σ y)
    (x : M) :
    riemannCurvature04At g D hD x = riemannCurvature04At g C hC x := by
  unfold riemannCurvature04At
  rw [riemannCurvatureAt_congr D C hD hC hDC]

@[simp]
theorem ricciCurvatureAt_eq_trace
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞) (x : M) :
    ricciCurvatureAt cov hcov x = ricciFromRm13At (riemannCurvatureAt cov hcov x) := rfl

theorem riemannCurvature04At_eq_lower_riemannCurvatureAt
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞) {x : M}
    (X Y Z W : TangentSpace I x) :
    riemannCurvature04At g cov hcov x (vec4 X Y Z W) =
      riemannCurvatureAt cov hcov x (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent ((DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear g x) W))
        (vec3 X Y Z) := by
  rw [riemannCurvature04At_apply_const, riemannCurvatureAt_apply_const]
  simp [DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentFlatLinear_apply]

end CovariantDerivative

end DifferentialGeometry.Geometry.Curvature
