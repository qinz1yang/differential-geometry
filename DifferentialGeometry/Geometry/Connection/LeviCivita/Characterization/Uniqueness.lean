module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import DifferentialGeometry.Geometry.Connection.LeviCivita.LeviCivitaAgreement
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.Torsion
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator


namespace DifferentialGeometry.Geometry.Connection

open _root_.Bundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

def LeviCivitaConnectionUniqueOnSmooth
    (g : SmoothRiemannianMetric I M) : Prop :=
  forall cov cov' : CovariantDerivative I E (TangentSpace I : M -> Type _),
    CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ->
      CovariantDerivative.ContMDiffCovariantDerivative cov' ∞ ->
        IsLeviCivita (I := I) cov g ->
          IsLeviCivita (I := I) cov' g ->
            forall {x : M} (Y : (p : M) -> TangentSpace I p),
              MDiffAt (T% Y) x ->
                forall v : TangentSpace I x,
                  cov Y x v = cov' Y x v

omit [SigmaCompactSpace M] [T2Space M] in
theorem coordinateFrame_christoffel_formula_point_of_isLeviCivita
    {cov : CovariantDerivative I E (TangentSpace I : M -> Type _)}
    (g : SmoothRiemannianMetric I M)
    (hLC : IsLeviCivita (I := I) cov g)
    (x0 : M) {x : M} (hx : x ∈ coordinateFrameSet (I := I) x0)
    (gInv : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real)
    (hinv : MetricInverseInBasis (I := I) g x
      (coordinateFrameAtBasis (I := I) x0 hx) gInv)
    (i j k : CoordinateIdx (𝕜 := Real) E) :
    christoffelSymbolInFrame cov
        (coordinateFrameAt (I := I) x0)
        (coordinateFrameAt_isLocalFrame_one (I := I) x0) x i j k =
      (1 / 2 : Real) *
        ∑ l : CoordinateIdx (𝕜 := Real) E,
          gInv k l *
            (mvfderiv (I := I) ((fun y : M =>
                  g.inner y (coordinateFrameAt (I := I) x0 j y)
                    (coordinateFrameAt (I := I) x0 l y))) (x) (((coordinateFrameAt (I := I) x0 i)) (x)) +
              mvfderiv (I := I) ((fun y : M =>
                  g.inner y (coordinateFrameAt (I := I) x0 i y)
                    (coordinateFrameAt (I := I) x0 l y))) (x) (((coordinateFrameAt (I := I) x0 j)) (x)) -
              mvfderiv (I := I) ((fun y : M =>
                  g.inner y (coordinateFrameAt (I := I) x0 i y)
                    (coordinateFrameAt (I := I) x0 j y))) (x) (((coordinateFrameAt (I := I) x0 l)) (x))) := by
  classical
  let frame := coordinateFrameAt (I := I) x0
  let hframe := coordinateFrameAt_isLocalFrame_one (I := I) x0
  let basis := coordinateFrameAtBasis (I := I) x0 hx
  let A : TangentSpace I x := (cov (frame j) x) (frame i x)
  have hdiff :
      ∀ a : CoordinateIdx (𝕜 := Real) E, MDiffAt (T% (frame a)) x := by
    intro a
    exact (((coordinateFrameAt_isLocalFrame (I := I) x0).contMDiffAt
      (coordinateFrameSet_open (I := I) x0) hx a).mdifferentiableAt
        (by simp))
  have hcoeff :
      christoffelSymbolInFrame cov frame hframe x i j k = basis.coord k A := by
    unfold christoffelSymbolInFrame A
    have hbasis :
        hframe.toBasisAt hx = basis := by
      ext a
      rw [IsLocalFrameOn.toBasisAt_coe]
      rw [coordinateFrameAt_basis_apply]
    unfold IsLocalFrameOn.coeff
    rw [dite_eq_left hx, hbasis]
  have hcoord :
      basis.coord k A =
        ∑ l : CoordinateIdx (𝕜 := Real) E, gInv k l * g.inner x (basis l) A :=
    coord_eq_sum_inverseMetric_mul_inner
      (I := I) g x basis gInv hinv k A
  have hinner :
      ∀ l : CoordinateIdx (𝕜 := Real) E,
        g.inner x (basis l) A =
          (1 / 2 : Real) *
            koszulScalar (I := I) g (frame i) (frame j) (frame l) x := by
    intro l
    have hKos : g.inner x (cov (frame j) x ((frame i) x)) ((frame l) x) =
        (1 / 2 : Real) * koszulScalar (I := I) g (frame i) (frame j) (frame l) x := by
      let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      have hi : ∀ (y : M) (u w : TangentSpace I y), inner ℝ u w = g.inner y u w :=
        fun y u w => rfl
      have hml := CovariantDerivative.IsLeviCivitaConnection.apply_eq I
        ((isLeviCivita_iff_isLeviCivitaConnection cov g).1 hLC)
        (hdiff i) (hdiff j) (hdiff l)
      calc
        g.inner x (cov (frame j) x ((frame i) x)) ((frame l) x)
            = inner ℝ (cov (frame j) x ((frame i) x)) ((frame l) x) := (hi x _ _).symm
        _ = (1 / 2 : Real) * koszulScalar (I := I) g (frame i) (frame j) (frame l) x := by
          simp only [hml]
          simp only [hi]
          unfold koszulScalar
          rw [VectorField.mlieBracket_swap_apply (I := I) (V := frame i) (W := frame l) (x := x)]
          rw [VectorField.mlieBracket_swap_apply (I := I) (V := frame j) (W := frame i) (x := x)]
          rw [VectorField.mlieBracket_swap_apply (I := I) (V := frame l) (W := frame j) (x := x)]
          simp only [map_neg]
          ring
    calc
      g.inner x (basis l) A = g.inner x A (basis l) := by
        exact g.symm x (basis l) A
      _ = (1 / 2 : Real) *
            koszulScalar (I := I) g (frame i) (frame j) (frame l) x := by
        simpa [A, basis, frame] using hKos
  rw [hcoeff, hcoord]
  calc
    (∑ l : CoordinateIdx (𝕜 := Real) E, gInv k l * g.inner x (basis l) A)
        = ∑ l : CoordinateIdx (𝕜 := Real) E,
            gInv k l * ((1 / 2 : Real) *
              koszulScalar (I := I) g (frame i) (frame j) (frame l) x) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hinner l]
    _ = (1 / 2 : Real) *
        ∑ l : CoordinateIdx (𝕜 := Real) E,
          gInv k l * koszulScalar (I := I) g (frame i) (frame j) (frame l) x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
    _ = (1 / 2 : Real) *
        ∑ l : CoordinateIdx (𝕜 := Real) E,
          gInv k l *
            (mvfderiv (I := I) ((fun y : M =>
                  g.inner y (coordinateFrameAt (I := I) x0 j y)
                    (coordinateFrameAt (I := I) x0 l y))) (x) (((coordinateFrameAt (I := I) x0 i)) (x)) +
              mvfderiv (I := I) ((fun y : M =>
                  g.inner y (coordinateFrameAt (I := I) x0 i y)
                    (coordinateFrameAt (I := I) x0 l y))) (x) (((coordinateFrameAt (I := I) x0 j)) (x)) -
              mvfderiv (I := I) ((fun y : M =>
                  g.inner y (coordinateFrameAt (I := I) x0 i y)
                    (coordinateFrameAt (I := I) x0 j y))) (x) (((coordinateFrameAt (I := I) x0 l)) (x))) := by
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [koszulScalar_coordinateFrame_eq_metric_derivs_of_mem
            (I := I) g x0 hx i j l]

omit [SigmaCompactSpace M] [T2Space M] in
theorem leviCivitaConnectionUniqueOnSmooth
    (g : SmoothRiemannianMetric I M) :
    LeviCivitaConnectionUniqueOnSmooth (I := I) g := by
  intro cov cov' _hcovSmooth _hcov'Smooth hcov hcov' x Y hY v
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  exact CovariantDerivative.IsLeviCivitaConnection.uniqueness I
    ((isLeviCivita_iff_isLeviCivitaConnection cov g).1 hcov)
    ((isLeviCivita_iff_isLeviCivitaConnection cov' g).1 hcov')
    hY v

end DifferentialGeometry.Geometry.Connection
