module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.HeatEquation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic

public section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
variable [SigmaCompactSpace M] [T2Space M]

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem parabolicNablaKRm04Field
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ R : Real) (hR : 0 < R)
    (s : Real) (k : ℕ) :
    DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) (parabolicSolution (I := I) S τ R hR) s k =
      R • DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (parabolicTime τ R s) k := by
  have hconn :
      (parabolicSolution (I := I) S τ R hR).connection s =
        S.connection (parabolicTime τ R s) := by
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_connection] using
      congrFun (parabolicSolution_connection (I := I) S τ R hR) s
  induction k with
  | zero =>
      let := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology
        (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (4 + 0)
      apply DFunLike.ext
      intro y
      exact parabolicSolution_rm04 (I := I) S τ R hR s y
  | succ k ih =>
      let := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology
        (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (4 + (k + 1))
      apply DFunLike.ext
      intro y
      change
        totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (4 + k)
            ((parabolicSolution (I := I) S τ R hR).connection s)
            (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) (parabolicSolution (I := I) S τ R hR) s k) y =
          R • totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (4 + k)
            (S.connection (parabolicTime τ R s))
            (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (parabolicTime τ R s) k) y
      rw [totalNabla0SFun_congr (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (4 + k) hconn ih y]
      exact totalNabla0SFun_smul (S.connection (parabolicTime τ R s)) R
        (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (parabolicTime τ R s) k) y

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem parabolicNablaKRmNormSq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ R : Real) (hR : 0 < R)
    (k : ℕ) (s : Real) (x : M) :
    nablaKRm04NormSqIntrinsic
        (parabolicSolution (I := I) S τ R hR) k s x =
      (R⁻¹) ^ (2 + k) *
        nablaKRm04NormSqIntrinsic S k (parabolicTime τ R s) x := by
  have hfield :
      DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) (parabolicSolution (I := I) S τ R hR) s k x =
        R • DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (parabolicTime τ R s) k x := by
    rw [parabolicNablaKRm04Field (I := I) S τ R hR s k]
    rfl
  have hcoef : (R⁻¹ : Real) ^ (4 + k) * R ^ 2 = (R⁻¹ : Real) ^ (2 + k) := by
    have hk : 4 + k = 2 + (2 + k) := by omega
    rw [hk, pow_add, mul_comm ((R⁻¹ : Real) ^ 2) ((R⁻¹ : Real) ^ (2 + k)),
      mul_assoc, ← mul_pow, inv_mul_cancel₀ (ne_of_gt hR), one_pow, mul_one]
  unfold nablaKRm04NormSqIntrinsic
  rw [hfield, show
    (parabolicSolution (I := I) S τ R hR).metric s =
      scaleMetric (I := I) R hR (S.metric (parabolicTime τ R s)) by rfl,
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_scale, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_smul,
    ← mul_assoc, hcoef]

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem parabolicNablaRmNormSq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ R : Real) (hR : 0 < R)
    (s : Real) (x : M) :
    nablaKRm04NormSqIntrinsic
        (parabolicSolution (I := I) S τ R hR) 1 s x =
      (R⁻¹) ^ 3 *
        nablaKRm04NormSqIntrinsic S 1 (parabolicTime τ R s) x :=
  parabolicNablaKRmNormSq (I := I) S τ R hR 1 s x

end DifferentialGeometry.RicciFlow
