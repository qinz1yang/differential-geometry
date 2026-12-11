module

public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.Reaction.PositiveRicciReaction
public import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.ReactionPreservation
public import DifferentialGeometry.Analysis.InnerProductSpace.PositiveSemidefinite

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open Bundle DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

noncomputable def ricciUpperBoundReactAt
    (g : SmoothRiemannianMetric I M) {x : M}
    (A : Tensor02At (I := I) (M := M) x) :
    Tensor02At (I := I) (M := M) x :=
  let trA := metricTracePair0SAt (I := I) g A
  let Ric := trA • metricTensorField (I := I) g x - A
  let sc := metricTracePair0SAt (I := I) g Ric
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x 2 Ric Ric • metricTensorField (I := I) g x -
    sc • Ric - Analysis.Parabolic.ricciReaction3At (I := I) (M := M) g Ric

theorem ricciUpperBoundReactAt_eq_two_mul_of_ricciDiag
    (g : SmoothRiemannianMetric I M) (x : M)
    (Ric : Tensor02At (I := I) (M := M) x)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (r1 r2 r3 : ℝ)
    (hdiag : ∀ i j : Fin 3,
      Ric (vec2 (I := I) (basis i) (basis j)) =
        ricciDiag3 r1 r2 r3 i j) :
    ricciUpperBoundReactAt g
        (((1 / 2 : ℝ) * metricTracePair0SAt g Ric) •
          metricTensorField g x - Ric)
        (vec2 (I := I) (basis 0) (basis 0)) =
      2 * (r1 - r2) * (r1 - r3) := by
  classical
  let A : Tensor02At (I := I) (M := M) x :=
    ((1 / 2 : ℝ) * metricTracePair0SAt g Ric) •
      metricTensorField g x - Ric
  have htraceA :
      metricTracePair0SAt g A =
        (1 / 2 : ℝ) * metricTracePair0SAt g Ric := by
    dsimp only [A]
    rw [metricTracePair0SAt_sub, metricTracePair0SAt_smul,
      Analysis.Parabolic.metricTrace_metric3 basis horth]
    ring
  have hrecover :
      metricTracePair0SAt g A • metricTensorField g x - A = Ric := by
    rw [htraceA]
    dsimp only [A]
    abel
  have hcomponents :
      (fun i j : Fin 3 =>
        Ric (vec2 (I := I) (basis i) (basis j))) =
          ricciDiag3 r1 r2 r3 := by
    funext i j
    exact hdiag i j
  have hRm :
      (fun a b c d : Fin 3 =>
        Analysis.Parabolic.rm04OfRic3At g Ric
          (vec4 (I := I) (basis a) (basis b) (basis c) (basis d))) =
        Analysis.Parabolic.standardRmOfRic3 (ricciDiag3 r1 r2 r3) := by
    funext a b c d
    rw [Analysis.Parabolic.rm04OfRic3At_comp_orthonormal basis horth Ric a b c d,
      hcomponents]
  have hnorm := Analysis.Parabolic.ricciNorm3_comp_orthonormal basis horth Ric
  rw [hcomponents] at hnorm
  have htrace := Analysis.Parabolic.metricTrace_comp_orthonormal basis horth Ric
  rw [hcomponents] at htrace
  have hreaction :=
    Analysis.Parabolic.ricciReaction3At_comp_orthonormal basis horth Ric 0 0
  rw [hRm, hcomponents] at hreaction
  have hmetric :
      metricTensorField g x
        (vec2 (I := I) (basis 0) (basis 0)) = 1 := by
    simpa [metricTensorField_apply, vec2,
      DifferentialGeometry.Geometry.Curvature.vec2, delta3]
      using horth 0 0
  change ricciUpperBoundReactAt g A
    (vec2 (I := I) (basis 0) (basis 0)) = _
  dsimp only [ricciUpperBoundReactAt]
  rw [hrecover]
  simp only [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.sub_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.smul_apply]
  rw [hnorm, htrace, hreaction, hmetric, hdiag 0 0]
  norm_num [Analysis.Parabolic.ricciNorm3, Analysis.Parabolic.ricciScal3, Analysis.Parabolic.ricciPresReact, Analysis.Parabolic.ricciSq3,
    Analysis.Parabolic.standardRmOfRic3, ricciDiag3, delta3, Fin.sum_univ_three,
    show (2 : Fin 3) ≠ 0 by decide,
    show (0 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 1 by decide]
  ring

theorem ricciUpperBoundReactAt_eq_neg_shiftNAt
    (g : SmoothRiemannianMetric I M) {x : M}
    (A : Tensor02At (I := I) (M := M) x) (v : TangentSpace I x) :
    ricciUpperBoundReactAt (I := I) g A (vec2 (I := I) v v) =
      -shiftNAt (I := I) (M := M) (1 / 2) 0 g x (-A) (vec2 (I := I) v v) := by
  have hscalar :
      shiftScalar3At (I := I) (M := M) (1 / 2) g (-A) =
        2 * metricTracePair0SAt (I := I) g A := by
    unfold shiftScalar3At
    rw [metricTracePair0SAt_neg (I := I) g A]
    field_simp
    ring
  have hshift :
      shiftRic3At (I := I) (M := M) (1 / 2) g (-A) =
        metricTracePair0SAt (I := I) g A • metricTensorField (I := I) g x - A := by
    unfold shiftRic3At
    rw [hscalar]
    have hsc :
        (1 / 2 * (2 * metricTracePair0SAt (I := I) g A)) =
          metricTracePair0SAt (I := I) g A := by
      ring
    rw [hsc]
    rw [sub_eq_add_neg, add_comm]
  unfold ricciUpperBoundReactAt shiftNAt
  rw [hshift]
  let trA : Real := metricTracePair0SAt (I := I) g A
  let Ric : Tensor02At (I := I) (M := M) x := trA • metricTensorField (I := I) g x - A
  let P : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x :=
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) g x 2 Ric Ric • metricTensorField (I := I) g x
  let Q : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x :=
    metricTracePair0SAt (I := I) g Ric • Ric
  let R : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x :=
    ricciReaction3At (I := I) (M := M) g Ric
  let Y : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x := P - Q
  calc
    (P - Q - R) (vec2 (I := I) v v)
        = (P - Q) (vec2 (I := I) v v) - R (vec2 (I := I) v v) :=
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.sub_apply 2 x (P - Q) R (vec2 (I := I) v v)
    _ = (P (vec2 (I := I) v v) - Q (vec2 (I := I) v v)) - R (vec2 (I := I) v v) := by
          rw [show (P - Q) (vec2 (I := I) v v) = P (vec2 (I := I) v v) - Q (vec2 (I := I) v v) from
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.sub_apply 2 x P Q (vec2 (I := I) v v)]
    _ = -(R (vec2 (I := I) v v) - (P (vec2 (I := I) v v) - Q (vec2 (I := I) v v))) := by
          ring
    _ = -(R (vec2 (I := I) v v) - ((2 : Real) * (1 / 2)) * (P (vec2 (I := I) v v) - Q (vec2
      (I := I) v v))) := by
          ring_nf
    _ = -((R - ((2 : Real) * (1 / 2)) • Y) (vec2 (I := I) v v)) := by
          congr 1

theorem ricciUpperBoundReactAt_add_smul_metric
    (g : SmoothRiemannianMetric I M) {x : M}
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (A : Tensor02At (I := I) (M := M) x) (c : Real) (v : TangentSpace I x) :
    ricciUpperBoundReactAt (I := I) g (A + c • metricTensorField (I := I) g x)
        (vec2 (I := I) v v) =
      ricciUpperBoundReactAt (I := I) g A (vec2 (I := I) v v) := by
  have h1 := ricciUpperBoundReactAt_eq_neg_shiftNAt (I := I) g (A + c • metricTensorField
    (I := I) g x) v
  have h2 := ricciUpperBoundReactAt_eq_neg_shiftNAt (I := I) g A v
  have hneg :
      -(A + c • metricTensorField (I := I) g x) =
        -A + (-c) • metricTensorField (I := I) g x := by
    rw [neg_add]
    rw [neg_smul]
  have hshift' :
      shiftNAt (I := I) (M := M) (1 / 2) 0 g x (-A + (-c) • metricTensorField (I := I) g x)
          (vec2 (I := I) v v) =
        shiftNAt (I := I) (M := M) (1 / 2) 0 g x (-A) (vec2 (I := I) v v) := by
    have h := shiftNAt_add_g_quad (I := I) (M := M) (delta := 1 / 2) (c := -c) (t := 0) (g := g)
      (by norm_num : (1 : Real) - 3 * (1 / 2) ≠ 0) hdim (-A) v
    have hzero :
        ((-c) / (1 - 3 * (1 / 2))) * (2 * (1 / 2) - 1) *
            ((3 : Real) • shiftRic3At (I := I) (M := M) (1 / 2) g (-A) -
              metricTracePair0SAt (I := I) g (shiftRic3At (I := I) (M := M) (1 / 2) g (-A)) •
                metricTensorField (I := I) g x) (vec2 (I := I) v v) = 0 := by
      norm_num
    linarith
  rw [h1, h2, hneg]
  exact congrArg Neg.neg hshift'

end DifferentialGeometry.Analysis.Parabolic
