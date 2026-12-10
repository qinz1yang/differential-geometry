module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Energy.Drift
public import DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.QuadraticTerms
public import DifferentialGeometry.Geometry.Curvature.Estimates
public import DifferentialGeometry.Geometry.Operator.Laplacian.RoughBound
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.LowerTriNorm
import all DifferentialGeometry.Geometry.Curvature.RicciAction

@[expose] public section

set_option autoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff BigOperators _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]

variable [NeZero (Module.finrank Real E)]

def uhlenbeckSpeed (g : SmoothRiemannianMetric I M)
    (R : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (x : M) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
  (roughLap0SField (I := I) g R x - (2 : Real) • curvatureQuadraticCombination (I := I) g R x) -
      ricciDrift (I := I) g x +
    (2 : Real) • DifferentialGeometry.Geometry.TensorField.lowerTri (I := I) (metricRicciAt (I := I) g x)
      (riemannOp (metricCov (I := I) g) x)

omit [NeZero (Module.finrank Real E)] in
omit [SigmaCompactSpace M] in
theorem uhlenbeckSpeed_low {Idx : Type*} [Fintype Idx]
    (g : SmoothRiemannianMetric I M)
    (R : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (x : M) (basis : Module.Basis Idx Real (TangentSpace I x)) :
    lowOfComp (I := I) g basis
        (fun i j k l =>
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (roughLap0SField (I := I) g R x)
              (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)) -
            2 * DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (curvatureQuadraticCombination (I := I) g R x)
              (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)) -
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (ricciDrift (I := I) g x)
              (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)) +
            2 * DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (metricRicciAt (I := I) g x)
              (fun q : Fin 2 =>
                if q = 0 then
                  riemannOp (metricCov (I := I) g) x
                    (basis i) (basis j) (basis k)
                else basis l)) =
      uhlenbeckSpeed (I := I) g R x := by
  apply lowOfComp_ext (I := I)
  intro i j k l
  rw [uhlenbeckSpeed, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_add, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_sub,
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_sub, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_smul, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_smul,
    DifferentialGeometry.Geometry.TensorField.lowerTri_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem uhlSpeedSq_le (g : SmoothRiemannianMetric I M)
    (R : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (x : M) :
    normSq0S (I := I) g x 4 (uhlenbeckSpeed (I := I) g R x) ≤
      8 * (Module.finrank Real E : Real) ^ 6 *
          normSq0S (I := I) g x 6
            (metricNabla0S (I := I) g (metricNabla0S (I := I) g R) x) +
        512 * (Module.finrank Real E : Real) ^ 14 *
          normSq0S (I := I) g x 4 (R x) ^ 2 +
        72 * (Module.finrank Real E : Real) ^ 6 *
          (normSq0S (I := I) g x 2 (metricRicciAt (I := I) g x) *
            normSq0S (I := I) g x 4 (metricRm04At (I := I) g x)) := by
  let L := roughLap0SField (I := I) g R x
  let Q := curvatureQuadraticCombination (I := I) g R x
  let D := ricciDrift (I := I) g x
  let C :=
    DifferentialGeometry.Geometry.TensorField.lowerTri (I := I) (metricRicciAt (I := I) g x)
      (riemannOp (metricCov (I := I) g) x)
  have hL :
      normSq0S (I := I) g x 4 L ≤
        (Module.finrank Real E : Real) ^ 6 *
          normSq0S (I := I) g x 6
            (metricNabla0S (I := I) g (metricNabla0S (I := I) g R) x) := by
    simpa only [L] using normSq0S_roughLap0SField_le (I := I) g R x
  have hQ :
      normSq0S (I := I) g x 4 Q ≤
        16 * (Module.finrank Real E : Real) ^ 14 *
          normSq0S (I := I) g x 4 (R x) ^ 2 := by
    simpa only [Q] using Geometry.Metric.curvatureQuadraticCombination_norm_sq_le (I := I) g R x
  have hD :
      normSq0S (I := I) g x 4 D ≤
        16 * (Module.finrank Real E : Real) ^ 6 *
          (normSq0S (I := I) g x 2 (metricRicciAt (I := I) g x) *
            normSq0S (I := I) g x 4 (metricRm04At (I := I) g x)) := by
    simpa only [D] using DifferentialGeometry.Geometry.normSq_ricciDrift_le (I := I) g x
  have hC0 := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.normSq0S_lowerTri_le (I := I) g
    (metricRicciAt (I := I) g x)
    (riemannOp (metricCov (I := I) g) x)
  rw [lowerTri_riemannOp_self_eq_metricRm04At] at hC0
  have hC :
      normSq0S (I := I) g x 4 C ≤
        (Module.finrank Real E : Real) ^ 6 *
          (normSq0S (I := I) g x 2 (metricRicciAt (I := I) g x) *
            normSq0S (I := I) g x 4 (metricRm04At (I := I) g x)) := by
    simpa only [C] using hC0
  have hLQ := normSq0S_sub_le (I := I) g x 4 L ((2 : Real) • Q)
  have h2Q :
      normSq0S (I := I) g x 4 ((2 : Real) • Q) =
        4 * normSq0S (I := I) g x 4 Q := by
    calc
      normSq0S (I := I) g x 4 ((2 : Real) • Q) =
          (2 : Real) ^ 2 * normSq0S (I := I) g x 4 Q :=
        DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_smul (I := I) g (2 : Real) Q
      _ = 4 * normSq0S (I := I) g x 4 Q := by norm_num
  rw [h2Q] at hLQ
  have hLQD := normSq0S_sub_le (I := I) g x 4 (L - (2 : Real) • Q) D
  have hout := normSq0S_add_le (I := I) g x 4
    ((L - (2 : Real) • Q) - D) ((2 : Real) • C)
  have h2C :
      normSq0S (I := I) g x 4 ((2 : Real) • C) =
        4 * normSq0S (I := I) g x 4 C := by
    calc
      normSq0S (I := I) g x 4 ((2 : Real) • C) =
          (2 : Real) ^ 2 * normSq0S (I := I) g x 4 C :=
        DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_smul (I := I) g (2 : Real) C
      _ = 4 * normSq0S (I := I) g x 4 C := by norm_num
  rw [h2C] at hout
  change normSq0S (I := I) g x 4 (((L - (2 : Real) • Q) - D) +
    (2 : Real) • C) ≤ _
  linarith

end DifferentialGeometry.RicciFlow
