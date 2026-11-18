module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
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
theorem leviCivita_inner_eq_half_koszul
    {cov : CovariantDerivative I E (TangentSpace I : M -> Type _)}
    {g : SmoothRiemannianMetric I M}
    (hlc : IsLeviCivita (I := I) cov g)
    {X Y Z : (p : M) -> TangentSpace I p} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (hZ : MDiffAt (T% Z) x) :
    g.inner x (cov Y x (X x)) (Z x) =
      (1 / 2 : Real) * koszulScalar (I := I) g X Y Z x := by
  have hmc := metricCompatible_of_isLeviCivita (I := I) hlc
  have htf := torsionFree_of_isLeviCivita (I := I) hlc
  have hXYZ := DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner
    (I := I) hmc (X x) hY hZ
  have hYZX := DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner
    (I := I) hmc (Y x) hZ hX
  have hZXY := DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner
    (I := I) hmc (Z x) hX hY
  have htYZ := torsion_free_apply (I := I) htf (X := Y) (Y := Z) hY hZ
  have htZX := torsion_free_apply (I := I) htf (X := Z) (Y := X) hZ hX
  have htXY := torsion_free_apply (I := I) htf (X := X) (Y := Y) hX hY
  change mvfderiv (I := I) ((fun y : M => g.inner y (Y y) (Z y))) (x) ((X) (x)) =
    g.inner x (cov Y x (X x)) (Z x) +
      g.inner x (Y x) (cov Z x (X x)) at hXYZ
  change mvfderiv (I := I) ((fun y : M => g.inner y (Z y) (X y))) (x) ((Y) (x)) =
    g.inner x (cov Z x (Y x)) (X x) +
      g.inner x (Z x) (cov X x (Y x)) at hYZX
  change mvfderiv (I := I) ((fun y : M => g.inner y (X y) (Y y))) (x) ((Z) (x)) =
    g.inner x (cov X x (Z x)) (Y x) +
      g.inner x (X x) (cov Y x (Z x)) at hZXY
  unfold koszulScalar
  rw [hXYZ, hYZX, hZXY, ← htYZ, ← htZX, ← htXY]
  simp only [map_sub]
  rw [g.symm x (cov Z x (Y x)) (X x)]
  rw [g.symm x (Z x) (cov X x (Y x))]
  rw [g.symm x (cov X x (Z x)) (Y x)]
  rw [g.symm x (X x) (cov Y x (Z x))]
  rw [g.symm x (Y x) (cov Z x (X x))]
  rw [← g.symm x (cov Y x (X x)) (Z x)]
  ring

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
    have hKos := leviCivita_inner_eq_half_koszul
      (I := I) (cov := cov) (g := g) hLC
      (X := frame i) (Y := frame j) (Z := frame l)
      (x := x) (hdiff i) (hdiff j) (hdiff l)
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
theorem leviCivita_apply_eq_of_smooth
    {cov cov' : CovariantDerivative I E (TangentSpace I : M -> Type _)}
    {g : SmoothRiemannianMetric I M}
    (hcov : IsLeviCivita (I := I) cov g)
    (hcov' : IsLeviCivita (I := I) cov' g)
    {X Y : (p : M) -> TangentSpace I p} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    cov Y x (X x) = cov' Y x (X x) := by
  apply metricFlatLinear_injective (I := I) g x
  ext v
  simp only [metricFlatLinear_apply]
  let Z : (p : M) -> TangentSpace I p := DifferentialGeometry.TensorLieDeriv.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x v)
  have hZ : MDiffAt (T% Z) x :=
    DifferentialGeometry.Geometry.Connection.mdifferentiableAt_tangentConstInChart_self (I := I) x v
  have hleft := leviCivita_inner_eq_half_koszul
    (I := I) (cov := cov) (g := g) hcov
    (X := X) (Y := Y) (Z := Z) hX hY hZ
  have hright := leviCivita_inner_eq_half_koszul
    (I := I) (cov := cov') (g := g) hcov'
    (X := X) (Y := Y) (Z := Z) hX hY hZ
  have hZx : Z x = v := by
    change DifferentialGeometry.TensorLieDeriv.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x v) x = v
    rw [TensorLieDeriv.tangentConstInChart_self_continuousLinearMapAt]
  rw [hZx] at hleft hright
  exact hleft.trans hright.symm

omit [SigmaCompactSpace M] [T2Space M] in
theorem leviCivita_apply_eq_of_smooth_direction
    {cov cov' : CovariantDerivative I E (TangentSpace I : M -> Type _)}
    {g : SmoothRiemannianMetric I M}
    (hcov : IsLeviCivita (I := I) cov g)
    (hcov' : IsLeviCivita (I := I) cov' g)
    {x : M} (Y : (p : M) -> TangentSpace I p)
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    cov Y x v = cov' Y x v := by
  let X : (p : M) -> TangentSpace I p := DifferentialGeometry.TensorLieDeriv.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x v)
  have hX : MDiffAt (T% X) x :=
    DifferentialGeometry.Geometry.Connection.mdifferentiableAt_tangentConstInChart_self (I := I) x v
  have h := leviCivita_apply_eq_of_smooth
    (I := I) (cov := cov) (cov' := cov') (g := g)
    hcov hcov' (X := X) (Y := Y) hX hY
  have hXx : X x = v := by
    change DifferentialGeometry.TensorLieDeriv.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x v) x = v
    rw [TensorLieDeriv.tangentConstInChart_self_continuousLinearMapAt]
  rw [hXx] at h
  exact h

omit [SigmaCompactSpace M] [T2Space M] in
theorem leviCivitaConnectionUniqueOnSmooth
    (g : SmoothRiemannianMetric I M) :
    LeviCivitaConnectionUniqueOnSmooth (I := I) g := by
  intro cov cov' _hcovSmooth _hcov'Smooth hcov hcov' x Y hY v
  exact leviCivita_apply_eq_of_smooth_direction
    (I := I) (cov := cov) (cov' := cov') (g := g)
    hcov hcov' (x := x) Y hY v

end DifferentialGeometry.Geometry.Connection
