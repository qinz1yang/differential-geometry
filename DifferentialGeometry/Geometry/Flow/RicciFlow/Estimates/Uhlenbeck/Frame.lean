import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.Basic
import DifferentialGeometry.Analysis.ODE.MatrixGram
import DifferentialGeometry.Geometry.TensorField.Coordinates.Expansion
import DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.UhlenbeckReaction

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open scoped BigOperators Matrix

variable {M : Type*}
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

abbrev MatrixComp (M : Type*) (Idx : Type*) := Real -> M -> Idx -> Idx -> Real

abbrev FourComp (M : Type*) (Idx : Type*) :=
  Real -> M -> Idx -> Idx -> Idx -> Idx -> Real

def MetricCompRicciFlowInFrameOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (metricComp Ric : MatrixComp M Idx) : Prop :=
  forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M)
    (i j : Idx),
    HasDerivWithinAt
      (fun s : Real => metricComp s x i j)
      (-2 * Ric (t : Real) x i j)
      D.carrier
      (t : Real)

def FrameRicciODEInFrameOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (frameComp ricciOneUp : MatrixComp M Idx) : Prop :=
  forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M)
    (a k : Idx),
    HasDerivWithinAt
      (fun s : Real => frameComp s x a k)
      (∑ l : Idx, ricciOneUp (t : Real) x l k * frameComp (t : Real) x a l)
      D.carrier
      (t : Real)

def RicciEndomorphismCompatibleInFrame
    (metricComp Ric ricciOneUp : MatrixComp M Idx) : Prop :=
  forall (t : Real) (x : M) (v w : Idx -> Real),
    (∑ l : Idx, ∑ k : Idx, ∑ j : Idx,
        v l * ricciOneUp t x l k * w j * metricComp t x k j) =
      (∑ i : Idx, ∑ j : Idx, v i * w j * Ric t x i j) /\
    (∑ i : Idx, ∑ l : Idx, ∑ k : Idx,
        v i * w l * ricciOneUp t x l k * metricComp t x i k) =
      (∑ i : Idx, ∑ j : Idx, v i * w j * Ric t x i j)

def movingFrameGramInFrame
    (metricComp frameComp : MatrixComp M Idx)
    (t : Real) (x : M) (a b : Idx) : Real :=
  ∑ i : Idx, ∑ j : Idx,
    frameComp t x a i * frameComp t x b j * metricComp t x i j

def MovingFrameGramDerivativeZeroOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (metricComp frameComp : MatrixComp M Idx) : Prop :=
  forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M)
    (a b : Idx),
    HasDerivWithinAt
      (fun s : Real => movingFrameGramInFrame metricComp frameComp s x a b)
      0
      D.carrier
      (t : Real)

abbrev MovingFrameGramConstantOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (metricComp frameComp : MatrixComp M Idx) : Prop :=
  MovingFrameGramDerivativeZeroOn (D := D) metricComp frameComp

def MovingFrameGramValueConstantOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (metricComp frameComp : MatrixComp M Idx) : Prop :=
  forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M)
    (a b : Idx),
    movingFrameGramInFrame metricComp frameComp (t : Real) x a b =
      movingFrameGramInFrame metricComp frameComp D.initial x a b

omit [DecidableEq Idx] in
private theorem gramLeft_eq_ric
    (metricComp Ric ricciOneUp frameComp : MatrixComp M Idx)
    (hcompat : RicciEndomorphismCompatibleInFrame
      metricComp Ric ricciOneUp)
    (t : Real) (x : M) (a b : Idx) :
    (∑ i : Idx, ∑ j : Idx,
      (∑ l : Idx, ricciOneUp t x l i * frameComp t x a l) *
        frameComp t x b j * metricComp t x i j) =
      ∑ i : Idx, ∑ j : Idx,
        frameComp t x a i * frameComp t x b j * Ric t x i j := by
  classical
  let v : Idx -> Real := fun l => frameComp t x a l
  let w : Idx -> Real := fun j => frameComp t x b j
  have h := (hcompat t x v w).1
  calc
    (∑ i : Idx, ∑ j : Idx,
      (∑ l : Idx, ricciOneUp t x l i * frameComp t x a l) *
        frameComp t x b j * metricComp t x i j)
        =
      ∑ i : Idx, ∑ j : Idx, ∑ l : Idx,
        ricciOneUp t x l i * frameComp t x a l *
          frameComp t x b j * metricComp t x i j := by
          simp [Finset.sum_mul]
    _ =
      ∑ i : Idx, ∑ l : Idx, ∑ j : Idx,
        frameComp t x a l * ricciOneUp t x l i *
          frameComp t x b j * metricComp t x i j := by
          refine Finset.sum_congr rfl fun i _hi => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _hl => ?_
          refine Finset.sum_congr rfl fun j _hj => ?_
          ring_nf
    _ =
      ∑ l : Idx, ∑ i : Idx, ∑ j : Idx,
        frameComp t x a l * ricciOneUp t x l i *
          frameComp t x b j * metricComp t x i j := by
          rw [Finset.sum_comm]
    _ = ∑ i : Idx, ∑ j : Idx,
        frameComp t x a i * frameComp t x b j * Ric t x i j := by
          simpa [v, w, mul_assoc, mul_left_comm, mul_comm] using h

omit [DecidableEq Idx] in
private theorem gramRight_eq_ric
    (metricComp Ric ricciOneUp frameComp : MatrixComp M Idx)
    (hcompat : RicciEndomorphismCompatibleInFrame
      metricComp Ric ricciOneUp)
    (t : Real) (x : M) (a b : Idx) :
    (∑ i : Idx, ∑ j : Idx,
      frameComp t x a i *
        (∑ l : Idx, ricciOneUp t x l j * frameComp t x b l) *
        metricComp t x i j) =
      ∑ i : Idx, ∑ j : Idx,
        frameComp t x a i * frameComp t x b j * Ric t x i j := by
  classical
  let v : Idx -> Real := fun i => frameComp t x a i
  let w : Idx -> Real := fun l => frameComp t x b l
  have h := (hcompat t x v w).2
  calc
    (∑ i : Idx, ∑ j : Idx,
      frameComp t x a i *
        (∑ l : Idx, ricciOneUp t x l j * frameComp t x b l) *
        metricComp t x i j)
        =
      ∑ i : Idx, ∑ j : Idx, ∑ l : Idx,
        frameComp t x a i * frameComp t x b l *
          ricciOneUp t x l j * metricComp t x i j := by
          simp [Finset.mul_sum, mul_left_comm, mul_comm]
    _ =
      ∑ i : Idx, ∑ l : Idx, ∑ j : Idx,
        frameComp t x a i * frameComp t x b l *
          ricciOneUp t x l j * metricComp t x i j := by
          refine Finset.sum_congr rfl fun i _hi => ?_
          rw [Finset.sum_comm]
    _ = ∑ i : Idx, ∑ j : Idx,
        frameComp t x a i * frameComp t x b j * Ric t x i j := by
          simpa [v, w, mul_assoc, mul_left_comm, mul_comm] using h

omit [DecidableEq Idx] in
private theorem gramMetric_eq_neg_two_ric
    (Ric frameComp : MatrixComp M Idx)
    (t : Real) (x : M) (a b : Idx) :
    (∑ i : Idx, ∑ j : Idx,
      (frameComp t x a i * frameComp t x b j) *
        (-2 * Ric t x i j)) =
      -2 * (∑ i : Idx, ∑ j : Idx,
        frameComp t x a i * frameComp t x b j * Ric t x i j) := by
  classical
  simp [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

omit [DecidableEq Idx] in
theorem evolvingFrameGram_constant_of_ricciFlow
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (metricComp Ric frameComp ricciOneUp :
      MatrixComp M Idx)
    (hmetric : MetricCompRicciFlowInFrameOn (D := D) metricComp Ric)
    (hframe : FrameRicciODEInFrameOn (D := D) frameComp ricciOneUp)
    (hcompat : RicciEndomorphismCompatibleInFrame
      metricComp Ric ricciOneUp) :
    MovingFrameGramConstantOn (D := D) metricComp frameComp := by
  classical
  intro t x a b
  let M : Real → Matrix Idx Idx Real := fun s => Matrix.of fun i j => metricComp s x i j
  let R : Real → Matrix Idx Idx Real := fun s => Matrix.of fun i j => Ric s x i j
  let U : Real → Matrix Idx Idx Real := fun s => Matrix.of fun i j => ricciOneUp s x i j
  let F : Real → Matrix Idx Idx Real := fun s => Matrix.of fun a i => frameComp s x a i
  have hM : HasDerivWithinAt M (-2 • R t) D.carrier (t : Real) := by
    change HasDerivWithinAt (fun s : Real => fun i j : Idx => metricComp s x i j)
      (fun i j : Idx => (-2 • R t) i j) D.carrier (t : Real)
    rw [hasDerivWithinAt_pi]
    intro i
    rw [hasDerivWithinAt_pi]
    intro j
    have h := hmetric t x i j
    convert h using 1
    simp [R]
  have hF : HasDerivWithinAt F (F t * U t) D.carrier (t : Real) := by
    change HasDerivWithinAt (fun s : Real => fun a k : Idx => frameComp s x a k)
      (fun a k : Idx => (F t * U t) a k) D.carrier (t : Real)
    rw [hasDerivWithinAt_pi]
    intro a
    rw [hasDerivWithinAt_pi]
    intro k
    have h := hframe t x a k
    convert h using 1
    simp [F, U, Matrix.mul_apply, mul_comm]
  have hcompatMat : U t * M t + M t * (U t)ᵀ = (2 : Real) • R t := by
    ext i j
    have h1 : (U t * M t) i j = R t i j := by
      have h := (hcompat t x (fun p => if p = i then 1 else 0)
        (fun p => if p = j then 1 else 0)).1
      simpa [U, M, R, Matrix.mul_apply] using h
    have h2 : (M t * (U t)ᵀ) i j = R t i j := by
      have h := (hcompat t x (fun p => if p = i then 1 else 0)
        (fun p => if p = j then 1 else 0)).2
      simpa [U, M, R, Matrix.mul_apply, Matrix.transpose_apply, mul_comm] using h
    simp [Matrix.add_apply, Matrix.smul_apply, h1, h2]
    ring
  have hderiv := DifferentialGeometry.Analysis.ODE.matrixGram_hasDerivWithinAt_zero
    (M := M) (R := R) (U := U) (F := F) hM hF hcompatMat
  have hfun : (fun s => movingFrameGramInFrame metricComp frameComp s x a b) =
      (fun s => (F s * M s * (F s)ᵀ) a b) := by
    funext s
    simp only [movingFrameGramInFrame, F, M, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hentry : HasDerivWithinAt
      (fun s => (F s * M s * (F s)ᵀ) a b) 0 D.carrier (t : Real) := by
    have hpi : HasDerivWithinAt
        (fun s : Real => fun i j : Idx => (F s * M s * (F s)ᵀ) i j)
        0 D.carrier (t : Real) := hderiv
    exact (hasDerivWithinAt_pi.mp ((hasDerivWithinAt_pi.mp hpi) a)) b
  rw [hfun]
  exact hentry

def MovingFrameOrthonormalInFrame
    (metricComp frameComp : MatrixComp M Idx)
    (t : Real) (x : M) : Prop :=
  forall a b : Idx,
    movingFrameGramInFrame metricComp frameComp t x a b =
      if a = b then 1 else 0

theorem evolvingFrame_orthonormal_of_initial
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (metricComp frameComp : MatrixComp M Idx)
    (hconst : MovingFrameGramValueConstantOn (D := D) metricComp frameComp)
    (_hinit : forall x : M,
      MovingFrameOrthonormalInFrame metricComp frameComp D.initial x) :
    forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
      MovingFrameOrthonormalInFrame metricComp frameComp (t : Real) x := by
  intro t x a b
  rw [hconst t x a b]
  exact _hinit x a b

def BundleIsomorphismODEInFrameOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (iota ricciOneUp : Real -> M -> Idx -> Idx -> Real) : Prop :=
  FrameRicciODEInFrameOn (D := D) iota ricciOneUp

def uhlenbeckPullbackMetricCompInFrame
    (metricComp iota : Real -> M -> Idx -> Idx -> Real)
    (t : Real) (x : M) (a b : Idx) : Real :=
  movingFrameGramInFrame metricComp iota t x a b

def UhlenbeckPullbackMetricComponents
    (metricComp iota hComp : MatrixComp M Idx) : Prop :=
  forall (t : Real) (x : M) (a b : Idx),
    hComp t x a b =
      uhlenbeckPullbackMetricCompInFrame metricComp iota t x a b

omit [DecidableEq Idx] in
theorem uhlenbeck_pullbackMetric_constant_of_ricciFlow
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (metricComp Ric iota ricciOneUp :
      MatrixComp M Idx)
    (hmetric : MetricCompRicciFlowInFrameOn (D := D) metricComp Ric)
    (hiota : BundleIsomorphismODEInFrameOn (D := D) iota ricciOneUp)
    (hcompat : RicciEndomorphismCompatibleInFrame
      metricComp Ric ricciOneUp) :
    MovingFrameGramConstantOn (D := D) metricComp iota :=
  evolvingFrameGram_constant_of_ricciFlow
    (D := D) metricComp Ric iota ricciOneUp hmetric hiota hcompat

def uhlenbeckPullbackRmInFrame
    (iota : MatrixComp M Idx)
    (Rm04 : FourComp M Idx)
    (t : Real) (x : M) (a b c d : Idx) : Real :=
  ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
    iota t x a i * iota t x b j * iota t x c k * iota t x d l *
      Rm04 t x i j k l

def UhlenbeckPullbackRmComponents
    (iota : MatrixComp M Idx)
    (Rm04 pulledRm : FourComp M Idx) : Prop :=
  forall (t : Real) (x : M) (a b c d : Idx),
    pulledRm t x a b c d =
      uhlenbeckPullbackRmInFrame iota Rm04 t x a b c d

def uhlenbeckBTensorInFrame
    (hInv : MatrixComp M Idx)
    (pulledRm : FourComp M Idx)
    (t : Real) (x : M) (a b c d : Idx) : Real :=
  ∑ e : Idx, ∑ g : Idx, ∑ f : Idx, ∑ r : Idx,
    hInv t x e g * hInv t x f r *
      pulledRm t x a e b f * pulledRm t x c g d r

def UhlenbeckBTensorComponents
    (hInv : MatrixComp M Idx)
    (pulledRm B : FourComp M Idx) : Prop :=
  forall (t : Real) (x : M) (a b c d : Idx),
    B t x a b c d = uhlenbeckBTensorInFrame hInv pulledRm t x a b c d

def UhlenbeckPullbackBComponents
    (iota : MatrixComp M Idx)
    (Borig Bpull : FourComp M Idx) : Prop :=
  forall (t : Real) (x : M) (a b c d : Idx),
    Bpull t x a b c d =
      uhlenbeckPullbackRmInFrame iota Borig t x a b c d

def UhlenbeckLaplacianPullbackComponents
    (iota : MatrixComp M Idx)
    (roughLapRm04 roughLapD : FourComp M Idx) : Prop :=
  forall (t : Real) (x : M) (a b c d : Idx),
    roughLapD t x a b c d =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        iota t x a i * iota t x b j * iota t x c k * iota t x d l *
          roughLapRm04 t x i j k l

def riemann04RicciDriftInFrame
    (ricciOneUp : MatrixComp M Idx)
    (Rm04 : FourComp M Idx)
    (t : Real) (x : M) (i j k l : Idx) : Real :=
  (∑ p : Idx, ricciOneUp t x i p * Rm04 t x p j k l) +
    (∑ p : Idx, ricciOneUp t x j p * Rm04 t x i p k l) +
    (∑ p : Idx, ricciOneUp t x k p * Rm04 t x i j p l) +
    (∑ p : Idx, ricciOneUp t x l p * Rm04 t x i j k p)

private def iotaDotInFrame
    (iota ricciOneUp : MatrixComp M Idx)
    (t : Real) (x : M) (a i : Idx) : Real :=
  ∑ p : Idx, ricciOneUp t x p i * iota t x a p

private def derivProduct5RHS
    (u v w y z du dv dw dy dz : Real) : Real :=
  ((((du * v + u * dv) * w + (u * v) * dw) * y +
      ((u * v) * w) * dy) * z +
    (((u * v) * w) * y) * dz)

private theorem derivProduct5RHS_eq
    (u v w y z du dv dw dy dz : Real) :
    derivProduct5RHS u v w y z du dv dw dy dz =
      du * v * w * y * z + u * dv * w * y * z +
        u * v * dw * y * z + u * v * w * dy * z +
          u * v * w * y * dz := by
  unfold derivProduct5RHS
  ring

omit [DecidableEq Idx] in
private theorem sum4_derivProduct5RHS_eq
    (A B C D DA DB DC DD : Idx -> Real)
    (Z DZ : Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      derivProduct5RHS (A i) (B j) (C k) (D l) (Z i j k l)
        (DA i) (DB j) (DC k) (DD l) (DZ i j k l)) =
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        DA i * B j * C k * D l * Z i j k l) +
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        A i * DB j * C k * D l * Z i j k l) +
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        A i * B j * DC k * D l * Z i j k l) +
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        A i * B j * C k * DD l * Z i j k l) +
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        A i * B j * C k * D l * DZ i j k l) := by
  classical
  simp [derivProduct5RHS_eq, Finset.sum_add_distrib, add_assoc]

private def uhlenbeckPullbackRmDerivRHSInFrame
    (iota : MatrixComp M Idx)
    (Rm04 roughLapRm04 B : FourComp M Idx)
    (Rup : MatrixComp M Idx)
    (t : Real) (x : M) (a b c d : Idx) : Real :=
  ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
    derivProduct5RHS
      (iota t x a i) (iota t x b j) (iota t x c k)
      (iota t x d l) (Rm04 t x i j k l)
      (iotaDotInFrame iota Rup t x a i)
      (iotaDotInFrame iota Rup t x b j)
      (iotaDotInFrame iota Rup t x c k)
      (iotaDotInFrame iota Rup t x d l)
      (roughLapRm04 t x i j k l -
        2 * (B t x i j k l - B t x i j l k +
          B t x i k j l - B t x i l j k) -
        riemann04RicciDriftInFrame Rup Rm04 t x i j k l)

private def uhlenbeckIotaDriftInFrame
    (iota : MatrixComp M Idx)
    (Rm04 : FourComp M Idx)
    (Rup : MatrixComp M Idx)
    (t : Real) (x : M) (a b c d : Idx) : Real :=
  ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
    (iotaDotInFrame iota Rup t x a i * iota t x b j *
        iota t x c k * iota t x d l * Rm04 t x i j k l +
      iota t x a i * iotaDotInFrame iota Rup t x b j *
        iota t x c k * iota t x d l * Rm04 t x i j k l +
      iota t x a i * iota t x b j *
        iotaDotInFrame iota Rup t x c k * iota t x d l *
          Rm04 t x i j k l +
      iota t x a i * iota t x b j * iota t x c k *
        iotaDotInFrame iota Rup t x d l * Rm04 t x i j k l)

private def uhlenbeckPullbackDriftInFrame
    (iota : MatrixComp M Idx)
    (Rm04 : FourComp M Idx)
    (Rup : MatrixComp M Idx)
    (t : Real) (x : M) (a b c d : Idx) : Real :=
  ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
    iota t x a i * iota t x b j * iota t x c k * iota t x d l *
      riemann04RicciDriftInFrame Rup Rm04 t x i j k l

omit [DecidableEq Idx] in
private theorem sum4_swap34
    (F : Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, F i j k l) =
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, F i j l k) := by
  classical
  refine Finset.sum_congr rfl ?_
  intro i _hi
  refine Finset.sum_congr rfl ?_
  intro j _hj
  simpa using (Finset.sum_comm :
    (∑ k : Idx, ∑ l : Idx, F i j k l) =
      ∑ l : Idx, ∑ k : Idx, F i j k l)

omit [DecidableEq Idx] in
private theorem sum4_swap23
    (F : Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, F i j k l) =
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, F i k j l) := by
  classical
  refine Finset.sum_congr rfl ?_
  intro i _hi
  simpa using (Finset.sum_comm :
    (∑ j : Idx, ∑ k : Idx, ∑ l : Idx, F i j k l) =
      ∑ k : Idx, ∑ j : Idx, ∑ l : Idx, F i j k l)

omit [DecidableEq Idx] in
private theorem sum4_cycle234
    (F : Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, F i j k l) =
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, F i l j k) := by
  calc
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, F i j k l)
        =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, F i k j l :=
        sum4_swap23 (Idx := Idx) F
    _ =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, F i l j k :=
        sum4_swap34 (Idx := Idx) (fun i j k l => F i k j l)

omit [DecidableEq Idx] in
private theorem sum4_mul_right
    (F : Idx -> Idx -> Idx -> Idx -> Real) (r : Real) :
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, F i j k l * r) =
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, F i j k l) * r := by
  classical
  simp [Finset.sum_mul]

omit [DecidableEq Idx] in
private theorem iotaDrift_first
    (iota : MatrixComp M Idx) (Rm04 : FourComp M Idx)
    (Rup : MatrixComp M Idx)
    (t : Real) (x : M) (a b c d : Idx) :
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      iotaDotInFrame iota Rup t x a i * iota t x b j *
        iota t x c k * iota t x d l * Rm04 t x i j k l) =
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      iota t x a i * iota t x b j * iota t x c k * iota t x d l *
        (∑ p : Idx, Rup t x i p * Rm04 t x p j k l)) := by
  classical
  calc
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      iotaDotInFrame iota Rup t x a i * iota t x b j *
        iota t x c k * iota t x d l * Rm04 t x i j k l)
        =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, ∑ p : Idx,
        Rup t x p i * iota t x a p * iota t x b j *
          iota t x c k * iota t x d l * Rm04 t x i j k l := by
          simp [iotaDotInFrame, Finset.mul_sum, mul_left_comm,
            mul_comm]
    _ =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, ∑ p : Idx,
        Rup t x i p * iota t x a i * iota t x b j *
          iota t x c k * iota t x d l * Rm04 t x p j k l := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using
            (Tensor0SBundle.sum5_swap_first_last (Idx := Idx)
              (fun i j k l p =>
                Rup t x p i * iota t x a p * iota t x b j *
                  iota t x c k * iota t x d l * Rm04 t x i j k l))
    _ =
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        iota t x a i * iota t x b j * iota t x c k * iota t x d l *
          (∑ p : Idx, Rup t x i p * Rm04 t x p j k l)) := by
          simp [Finset.mul_sum, mul_left_comm, mul_comm]

omit [DecidableEq Idx] in
private theorem iotaDrift_second
    (iota : MatrixComp M Idx) (Rm04 : FourComp M Idx)
    (Rup : MatrixComp M Idx)
    (t : Real) (x : M) (a b c d : Idx) :
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      iota t x a i * iotaDotInFrame iota Rup t x b j *
        iota t x c k * iota t x d l * Rm04 t x i j k l) =
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      iota t x a i * iota t x b j * iota t x c k * iota t x d l *
        (∑ p : Idx, Rup t x j p * Rm04 t x i p k l)) := by
  classical
  calc
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      iota t x a i * iotaDotInFrame iota Rup t x b j *
        iota t x c k * iota t x d l * Rm04 t x i j k l)
        =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, ∑ p : Idx,
        iota t x a i * Rup t x p j * iota t x b p *
          iota t x c k * iota t x d l * Rm04 t x i j k l := by
          simp [iotaDotInFrame, Finset.mul_sum,
            mul_left_comm, mul_comm]
    _ =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, ∑ p : Idx,
        iota t x a i * Rup t x j p * iota t x b j *
          iota t x c k * iota t x d l * Rm04 t x i p k l := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using
            (Tensor0SBundle.sum5_swap_second_last (Idx := Idx)
              (fun i j k l p =>
                iota t x a i * Rup t x p j * iota t x b p *
                  iota t x c k * iota t x d l * Rm04 t x i j k l))
    _ =
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        iota t x a i * iota t x b j * iota t x c k * iota t x d l *
          (∑ p : Idx, Rup t x j p * Rm04 t x i p k l)) := by
          simp [Finset.mul_sum, mul_left_comm, mul_comm]

omit [DecidableEq Idx] in
private theorem iotaDrift_third
    (iota : MatrixComp M Idx) (Rm04 : FourComp M Idx)
    (Rup : MatrixComp M Idx)
    (t : Real) (x : M) (a b c d : Idx) :
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      iota t x a i * iota t x b j *
        iotaDotInFrame iota Rup t x c k * iota t x d l *
          Rm04 t x i j k l) =
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      iota t x a i * iota t x b j * iota t x c k * iota t x d l *
        (∑ p : Idx, Rup t x k p * Rm04 t x i j p l)) := by
  classical
  calc
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      iota t x a i * iota t x b j *
        iotaDotInFrame iota Rup t x c k * iota t x d l *
          Rm04 t x i j k l)
        =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, ∑ p : Idx,
        iota t x a i * iota t x b j * Rup t x p k *
          iota t x c p * iota t x d l * Rm04 t x i j k l := by
          simp [iotaDotInFrame, Finset.mul_sum,
            mul_left_comm, mul_comm]
    _ =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, ∑ p : Idx,
        iota t x a i * iota t x b j * Rup t x k p *
          iota t x c k * iota t x d l * Rm04 t x i j p l := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using
            (Tensor0SBundle.sum5_swap_third_last (Idx := Idx)
              (fun i j k l p =>
                iota t x a i * iota t x b j * Rup t x p k *
                  iota t x c p * iota t x d l * Rm04 t x i j k l))
    _ =
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        iota t x a i * iota t x b j * iota t x c k * iota t x d l *
          (∑ p : Idx, Rup t x k p * Rm04 t x i j p l)) := by
          simp [Finset.mul_sum, mul_left_comm, mul_comm]

omit [DecidableEq Idx] in
private theorem iotaDrift_fourth
    (iota : MatrixComp M Idx) (Rm04 : FourComp M Idx)
    (Rup : MatrixComp M Idx)
    (t : Real) (x : M) (a b c d : Idx) :
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      iota t x a i * iota t x b j * iota t x c k *
        iotaDotInFrame iota Rup t x d l * Rm04 t x i j k l) =
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      iota t x a i * iota t x b j * iota t x c k * iota t x d l *
        (∑ p : Idx, Rup t x l p * Rm04 t x i j k p)) := by
  classical
  calc
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      iota t x a i * iota t x b j * iota t x c k *
        iotaDotInFrame iota Rup t x d l * Rm04 t x i j k l)
        =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, ∑ p : Idx,
        iota t x a i * iota t x b j * iota t x c k *
          Rup t x p l * iota t x d p * Rm04 t x i j k l := by
          simp [iotaDotInFrame, Finset.mul_sum,
            mul_left_comm, mul_comm]
    _ =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx, ∑ p : Idx,
        iota t x a i * iota t x b j * iota t x c k *
          Rup t x l p * iota t x d l * Rm04 t x i j k p := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using
            (Tensor0SBundle.sum5_swap_fourth_last (Idx := Idx)
              (fun i j k l p =>
                iota t x a i * iota t x b j * iota t x c k *
                  Rup t x p l * iota t x d p * Rm04 t x i j k l))
    _ =
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        iota t x a i * iota t x b j * iota t x c k * iota t x d l *
          (∑ p : Idx, Rup t x l p * Rm04 t x i j k p)) := by
          simp [Finset.mul_sum, mul_left_comm, mul_comm]

omit [DecidableEq Idx] in
private theorem iotaDrift_eq_pullbackDrift
    (iota : MatrixComp M Idx) (Rm04 : FourComp M Idx)
    (Rup : MatrixComp M Idx)
    (t : Real) (x : M) (a b c d : Idx) :
    uhlenbeckIotaDriftInFrame iota Rm04 Rup t x a b c d =
      uhlenbeckPullbackDriftInFrame iota Rm04 Rup t x a b c d := by
  classical
  calc
    uhlenbeckIotaDriftInFrame iota Rm04 Rup t x a b c d =
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          iotaDotInFrame iota Rup t x a i * iota t x b j *
            iota t x c k * iota t x d l * Rm04 t x i j k l) +
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          iota t x a i * iotaDotInFrame iota Rup t x b j *
            iota t x c k * iota t x d l * Rm04 t x i j k l) +
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          iota t x a i * iota t x b j *
            iotaDotInFrame iota Rup t x c k * iota t x d l *
              Rm04 t x i j k l) +
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          iota t x a i * iota t x b j * iota t x c k *
            iotaDotInFrame iota Rup t x d l * Rm04 t x i j k l) := by
          simp [uhlenbeckIotaDriftInFrame, Finset.sum_add_distrib, add_assoc]
    _ =
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          iota t x a i * iota t x b j * iota t x c k * iota t x d l *
            (∑ p : Idx, Rup t x i p * Rm04 t x p j k l)) +
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          iota t x a i * iota t x b j * iota t x c k * iota t x d l *
            (∑ p : Idx, Rup t x j p * Rm04 t x i p k l)) +
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          iota t x a i * iota t x b j * iota t x c k * iota t x d l *
            (∑ p : Idx, Rup t x k p * Rm04 t x i j p l)) +
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          iota t x a i * iota t x b j * iota t x c k * iota t x d l *
            (∑ p : Idx, Rup t x l p * Rm04 t x i j k p)) := by
          rw [iotaDrift_first iota Rm04 Rup t x a b c d]
          rw [iotaDrift_second iota Rm04 Rup t x a b c d]
          rw [iotaDrift_third iota Rm04 Rup t x a b c d]
          rw [iotaDrift_fourth iota Rm04 Rup t x a b c d]
    _ = uhlenbeckPullbackDriftInFrame iota Rm04 Rup t x a b c d := by
          simp [uhlenbeckPullbackDriftInFrame, riemann04RicciDriftInFrame,
            Finset.sum_add_distrib, Finset.mul_sum, mul_add, add_assoc,
            mul_left_comm, mul_comm]

def Riemann04BTensorWithRicciDriftEvolutionInFrameOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (Rm04 roughLapRm04 B : FourComp M Idx)
    (ricciOneUp : MatrixComp M Idx) : Prop :=
  forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M)
    (i j k l : Idx),
    HasDerivWithinAt
      (fun s : Real => Rm04 s x i j k l)
      (roughLapRm04 (t : Real) x i j k l -
        2 * (B (t : Real) x i j k l - B (t : Real) x i j l k +
          B (t : Real) x i k j l - B (t : Real) x i l j k) -
        riemann04RicciDriftInFrame ricciOneUp Rm04 (t : Real) x i j k l)
      D.carrier
      (t : Real)

def uhlenbeckCurvatureEvolutionRHSInFrame
    (roughLapD B : FourComp M Idx)
    (t : Real) (x : M) (a b c d : Idx) : Real :=
  roughLapD t x a b c d -
    2 * (B t x a b c d - B t x a b d c +
      B t x a c b d - B t x a d b c)

def UhlenbeckCurvatureEvolutionInFrameOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (pulledRm roughLapD B : FourComp M Idx) : Prop :=
  forall (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M)
    (a b c d : Idx),
    HasDerivWithinAt
      (fun s : Real => pulledRm s x a b c d)
      (uhlenbeckCurvatureEvolutionRHSInFrame roughLapD B
        (t : Real) x a b c d)
      D.carrier
      (t : Real)

omit [DecidableEq Idx] in
private theorem uhlenbeckPullbackRm_deriv
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (iota : MatrixComp M Idx)
    (Rm04 roughLapRm04 B : FourComp M Idx)
    (Rup : MatrixComp M Idx)
    (hiota : BundleIsomorphismODEInFrameOn (D := D) iota Rup)
    (hrm : Riemann04BTensorWithRicciDriftEvolutionInFrameOn
      (D := D) Rm04 roughLapRm04 B Rup)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M)
    (a b c d : Idx) :
    HasDerivWithinAt
      (fun s : Real => uhlenbeckPullbackRmInFrame iota Rm04 s x a b c d)
      (uhlenbeckPullbackRmDerivRHSInFrame iota Rm04 roughLapRm04 B Rup
        (t : Real) x a b c d)
      D.carrier
      (t : Real) := by
  classical
  refine HasDerivWithinAt.fun_sum ?_
  intro i _hi
  refine HasDerivWithinAt.fun_sum ?_
  intro j _hj
  refine HasDerivWithinAt.fun_sum ?_
  intro k _hk
  refine HasDerivWithinAt.fun_sum ?_
  intro l _hl
  have hA := hiota t x a i
  have hB := hiota t x b j
  have hC := hiota t x c k
  have hD := hiota t x d l
  have hR := hrm t x i j k l
  have hAB := hA.mul hB
  have hABC := hAB.mul hC
  have hABCD := hABC.mul hD
  have hAll := hABCD.mul hR
  rw [show (fun s : Real =>
      iota s x a i * iota s x b j * iota s x c k * iota s x d l *
        Rm04 s x i j k l) =
      (fun s : Real => iota s x a i) *
        ((fun s : Real => iota s x b j) *
          ((fun s : Real => iota s x c k) *
            ((fun s : Real => iota s x d l) *
              fun s : Real => Rm04 s x i j k l))) by
    funext s
    simp only [Pi.mul_apply]
    ring]
  simpa [uhlenbeckPullbackRmInFrame, uhlenbeckPullbackRmDerivRHSInFrame,
    derivProduct5RHS, iotaDotInFrame, mul_assoc] using hAll

omit [DecidableEq Idx] in
private theorem pullbackDerivRHS_eq_evolutionRHS
    (iota : MatrixComp M Idx)
    (Rm04 roughLapRm04 roughLapD Borig Bpull : FourComp M Idx)
    (Rup : MatrixComp M Idx)
    (hlap : UhlenbeckLaplacianPullbackComponents iota roughLapRm04 roughLapD)
    (hB : UhlenbeckPullbackBComponents iota Borig Bpull)
    (t : Real) (x : M) (a b c d : Idx) :
    uhlenbeckPullbackRmDerivRHSInFrame iota Rm04 roughLapRm04 Borig Rup
        t x a b c d =
      uhlenbeckCurvatureEvolutionRHSInFrame roughLapD Bpull t x a b c d := by
  classical
  let I1 : Real :=
    ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      iotaDotInFrame iota Rup t x a i * iota t x b j *
        iota t x c k * iota t x d l * Rm04 t x i j k l
  let I2 : Real :=
    ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      iota t x a i * iotaDotInFrame iota Rup t x b j *
        iota t x c k * iota t x d l * Rm04 t x i j k l
  let I3 : Real :=
    ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      iota t x a i * iota t x b j *
        iotaDotInFrame iota Rup t x c k * iota t x d l *
          Rm04 t x i j k l
  let I4 : Real :=
    ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      iota t x a i * iota t x b j * iota t x c k *
        iotaDotInFrame iota Rup t x d l * Rm04 t x i j k l
  let L : Real :=
    ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      iota t x a i * iota t x b j * iota t x c k * iota t x d l *
        roughLapRm04 t x i j k l
  let Q1 : Real :=
    ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      iota t x a i * iota t x b j * iota t x c k * iota t x d l *
        Borig t x i j k l
  let Q2 : Real :=
    ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      iota t x a i * iota t x b j * iota t x c k * iota t x d l *
        Borig t x i j l k
  let Q3 : Real :=
    ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      iota t x a i * iota t x b j * iota t x c k * iota t x d l *
        Borig t x i k j l
  let Q4 : Real :=
    ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      iota t x a i * iota t x b j * iota t x c k * iota t x d l *
        Borig t x i l j k
  let Q : Real := Q1 - Q2 + Q3 - Q4
  let Drift : Real :=
    uhlenbeckPullbackDriftInFrame iota Rm04 Rup t x a b c d
  let E : Real :=
    ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      iota t x a i * iota t x b j * iota t x c k * iota t x d l *
        (roughLapRm04 t x i j k l -
          2 * (Borig t x i j k l - Borig t x i j l k +
            Borig t x i k j l - Borig t x i l j k) -
          riemann04RicciDriftInFrame Rup Rm04 t x i j k l)
  have hraw :
      uhlenbeckPullbackRmDerivRHSInFrame iota Rm04 roughLapRm04 Borig Rup
          t x a b c d =
        (I1 + I2 + I3 + I4) + (L - 2 * Q - Drift) := by
    have hprod :
        uhlenbeckPullbackRmDerivRHSInFrame iota Rm04 roughLapRm04 Borig Rup
            t x a b c d =
          I1 + I2 + I3 + I4 + E := by
      simpa [uhlenbeckPullbackRmDerivRHSInFrame, I1, I2, I3, I4, E] using
        (sum4_derivProduct5RHS_eq (Idx := Idx)
          (fun i => iota t x a i)
          (fun j => iota t x b j)
          (fun k => iota t x c k)
          (fun l => iota t x d l)
          (fun i => iotaDotInFrame iota Rup t x a i)
          (fun j => iotaDotInFrame iota Rup t x b j)
          (fun k => iotaDotInFrame iota Rup t x c k)
          (fun l => iotaDotInFrame iota Rup t x d l)
          (fun i j k l => Rm04 t x i j k l)
          (fun i j k l =>
            roughLapRm04 t x i j k l -
              2 * (Borig t x i j k l - Borig t x i j l k +
                Borig t x i k j l - Borig t x i l j k) -
              riemann04RicciDriftInFrame Rup Rm04 t x i j k l))
    have hE : E = L - 2 * Q - Drift := by
      have hmul (w r b₁ b₂ b₃ b₄ d : Real) :
          w * (r - 2 * (b₁ - b₂ + b₃ - b₄) - d) =
            w * r - 2 * (w * b₁ - w * b₂ + w * b₃ - w * b₄) - w * d := by
        ring
      dsimp [E, L, Q, Q1, Q2, Q3, Q4, Drift,
        uhlenbeckPullbackDriftInFrame]
      simp only [hmul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hprod, hE]
  have hiotaDrift :
      I1 + I2 + I3 + I4 = Drift := by
    have h := iotaDrift_eq_pullbackDrift iota Rm04 Rup t x a b c d
    have hI :
        uhlenbeckIotaDriftInFrame iota Rm04 Rup t x a b c d =
          I1 + I2 + I3 + I4 := by
      simp [uhlenbeckIotaDriftInFrame, I1, I2, I3, I4,
        Finset.sum_add_distrib, add_assoc]
    exact hI.symm.trans h
  have hL : L = roughLapD t x a b c d := by
    simpa [L] using (hlap t x a b c d).symm
  have hQ :
      Q =
        Bpull t x a b c d - Bpull t x a b d c +
          Bpull t x a c b d - Bpull t x a d b c := by
    have hQ1 : Q1 = Bpull t x a b c d := by
      simpa [Q1, uhlenbeckPullbackRmInFrame] using (hB t x a b c d).symm
    have hQ2 : Q2 = Bpull t x a b d c := by
      have hswap :
          Q2 =
            (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
              iota t x a i * iota t x b j * iota t x d k *
                iota t x c l * Borig t x i j k l) := by
        change
          (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
            iota t x a i * iota t x b j * iota t x c k *
              iota t x d l * Borig t x i j l k) =
            (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
              iota t x a i * iota t x b j * iota t x d k *
                iota t x c l * Borig t x i j k l)
        convert (sum4_swap34 (Idx := Idx)
          (fun i j k l =>
            iota t x a i * iota t x b j * iota t x d k *
              iota t x c l * Borig t x i j k l)).symm using 5
        ring
      exact hswap.trans <| by
        simpa [uhlenbeckPullbackRmInFrame, mul_assoc, mul_left_comm,
          mul_comm] using (hB t x a b d c).symm
    have hQ3 : Q3 = Bpull t x a c b d := by
      have hswap :
          Q3 =
            (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
              iota t x a i * iota t x c j * iota t x b k *
                iota t x d l * Borig t x i j k l) := by
        change
          (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
            iota t x a i * iota t x b j * iota t x c k *
              iota t x d l * Borig t x i k j l) =
            (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
              iota t x a i * iota t x c j * iota t x b k *
                iota t x d l * Borig t x i j k l)
        convert (sum4_swap23 (Idx := Idx)
          (fun i j k l =>
            iota t x a i * iota t x c j * iota t x b k *
              iota t x d l * Borig t x i j k l)).symm using 5
        ring
      exact hswap.trans <| by
        simpa [uhlenbeckPullbackRmInFrame, mul_assoc, mul_left_comm,
          mul_comm] using (hB t x a c b d).symm
    have hQ4 : Q4 = Bpull t x a d b c := by
      have hswap :
          Q4 =
            (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
              iota t x a i * iota t x d j * iota t x b k *
                iota t x c l * Borig t x i j k l) := by
        change
          (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
            iota t x a i * iota t x b j * iota t x c k *
              iota t x d l * Borig t x i l j k) =
            (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
              iota t x a i * iota t x d j * iota t x b k *
                iota t x c l * Borig t x i j k l)
        convert (sum4_cycle234 (Idx := Idx)
          (fun i j k l =>
            iota t x a i * iota t x d j * iota t x b k *
              iota t x c l * Borig t x i j k l)).symm using 5
        ring
      exact hswap.trans <| by
        simpa [uhlenbeckPullbackRmInFrame, mul_assoc, mul_left_comm,
          mul_comm] using (hB t x a d b c).symm
    change Q1 - Q2 + Q3 - Q4 =
      Bpull t x a b c d - Bpull t x a b d c +
        Bpull t x a c b d - Bpull t x a d b c
    rw [hQ1, hQ2, hQ3, hQ4]
  calc
    uhlenbeckPullbackRmDerivRHSInFrame iota Rm04 roughLapRm04 Borig Rup
        t x a b c d =
      (I1 + I2 + I3 + I4) + (L - 2 * Q - Drift) := hraw
    _ = L - 2 * Q := by
          rw [hiotaDrift]
          ring
    _ = uhlenbeckCurvatureEvolutionRHSInFrame roughLapD Bpull t x a b c d := by
          rw [hL, hQ]
          simp [uhlenbeckCurvatureEvolutionRHSInFrame]

omit [DecidableEq Idx] in
theorem uhlenbeckCurvatureEvolutionInFrameOn_of_ricciFlow
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (iota : MatrixComp M Idx)
    (Rm04 pulledRm roughLapRm04 roughLapD Borig Bpull : FourComp M Idx)
    (ricciOneUp : MatrixComp M Idx)
    (hiota : BundleIsomorphismODEInFrameOn (D := D) iota ricciOneUp)
    (hpull : UhlenbeckPullbackRmComponents iota Rm04 pulledRm)
    (hlap : UhlenbeckLaplacianPullbackComponents iota roughLapRm04 roughLapD)
    (hB : UhlenbeckPullbackBComponents iota Borig Bpull)
    (hrm : Riemann04BTensorWithRicciDriftEvolutionInFrameOn
      (D := D) Rm04 roughLapRm04 Borig ricciOneUp) :
    UhlenbeckCurvatureEvolutionInFrameOn
      (D := D) pulledRm roughLapD Bpull := by
  intro t x a b c d
  have hderiv :=
    uhlenbeckPullbackRm_deriv
      (D := D) iota Rm04 roughLapRm04 Borig ricciOneUp
      hiota hrm t x a b c d
  have hcongr :
      HasDerivWithinAt
        (fun s : Real => pulledRm s x a b c d)
        (uhlenbeckPullbackRmDerivRHSInFrame iota Rm04 roughLapRm04 Borig
          ricciOneUp (t : Real) x a b c d)
        D.carrier
        (t : Real) := by
    exact hderiv.congr
      (fun s _hs => hpull s x a b c d)
      (hpull (t : Real) x a b c d)
  have hrhs :=
    pullbackDerivRHS_eq_evolutionRHS
      iota Rm04 roughLapRm04 roughLapD Borig Bpull ricciOneUp
      hlap hB (t : Real) x a b c d
  exact hcongr.congr_deriv hrhs

section SolutionFrame

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

abbrev solutionMetricCompInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x) :
    MatrixComp M Idx :=
  metricCompInFrame (I := I) S frame

abbrev solutionRicciCompInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x) :
    MatrixComp M Idx :=
  ricciCompInFrame (I := I) S frame

abbrev solutionRicciOneUpInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x) :
    MatrixComp M Idx :=
  ricciOneUpCompInFrame (I := I) S gInv frame

def solutionRm04CompInFrame
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (frame : Idx -> (x : M) -> TangentSpace I x) :
    FourComp M Idx :=
  fun t x i j k l => DifferentialGeometry.Geometry.Curvature.rm04Comp (I := I) (Rm04 t) frame x i j
                       k l

omit [DecidableEq Idx] in
omit [Fintype Idx] in
omit [SigmaCompactSpace M] in
theorem metricCompRicciFlowInFrameOn_of_solution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (frame : Idx -> (x : M) -> TangentSpace I x) :
    MetricCompRicciFlowInFrameOn (D := D)
      (solutionMetricCompInFrame (I := I) S frame)
      (solutionRicciCompInFrame (I := I) S frame) := by
  intro t x i j
  exact metricCompInFrame_hasDerivWithinAt (I := I) S hS frame t x i j

abbrev BundleIsomorphismODEInSolutionFrameOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (iota : MatrixComp M Idx) : Prop :=
  BundleIsomorphismODEInFrameOn (D := D) iota
    (solutionRicciOneUpInFrame (I := I) S gInv frame)

abbrev UhlenbeckPullbackRmComponentsOfSolution
    (iota : MatrixComp M Idx)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (pulledRm : FourComp M Idx) : Prop :=
  UhlenbeckPullbackRmComponents iota
    (solutionRm04CompInFrame (I := I) Rm04 frame) pulledRm

abbrev Riemann04BTensorWithRicciDriftEvolutionInSolutionFrameOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (roughLapRm04 B : FourComp M Idx) : Prop :=
  Riemann04BTensorWithRicciDriftEvolutionInFrameOn (D := D)
    (solutionRm04CompInFrame (I := I) Rm04 frame) roughLapRm04 B
    (solutionRicciOneUpInFrame (I := I) S gInv frame)

omit [DecidableEq Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem uhlenbeckCurvatureEvolution_of_solution_components
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (iota : MatrixComp M Idx)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (pulledRm roughLapRm04 roughLapD Borig Bpull : FourComp M Idx)
    (hiota : BundleIsomorphismODEInSolutionFrameOn (I := I) S gInv frame iota)
    (hpull : UhlenbeckPullbackRmComponentsOfSolution
      (I := I) iota Rm04 frame pulledRm)
    (hlap : UhlenbeckLaplacianPullbackComponents iota roughLapRm04 roughLapD)
    (hB : UhlenbeckPullbackBComponents iota Borig Bpull)
    (hrm : Riemann04BTensorWithRicciDriftEvolutionInSolutionFrameOn
      (I := I) S gInv frame Rm04 roughLapRm04 Borig) :
    UhlenbeckCurvatureEvolutionInFrameOn (D := D) pulledRm roughLapD Bpull :=
  uhlenbeckCurvatureEvolutionInFrameOn_of_ricciFlow
    (D := D) iota (solutionRm04CompInFrame (I := I) Rm04 frame) pulledRm
    roughLapRm04 roughLapD Borig Bpull
    (solutionRicciOneUpInFrame (I := I) S gInv frame)
    hiota hpull hlap hB hrm

end SolutionFrame

end DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.PDE.RicciFlow

open scoped Matrix BigOperators
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Dim3Reaction

def uhlenbeckB (gInv : Fin 3 → Fin 3 → ℝ) (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (a b c d : Fin 3) : ℝ :=
  ∑ e : Fin 3, ∑ g : Fin 3, ∑ f : Fin 3, ∑ r : Fin 3,
    gInv e g * gInv f r * R a e b f * R c g d r

private lemma sum_ginvP_eq_kd (P gInv : Fin 3 → Fin 3 → ℝ)
    (hgInv : ∀ i j : Fin 3,
      (∑ e : Fin 3, ∑ g : Fin 3, P i e * gInv e g * P j g) = kd i j)
    (i j : Fin 3) :
    (∑ e : Fin 3, ∑ g : Fin 3, gInv e g * P i e * P j g) = kd i j := by
  rw [← hgInv i j]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun g _ => ?_
  ring

private def fin4SlotsEquiv : (Fin 4 → Fin 3) ≃ (((Fin 3 × Fin 3) × Fin 3) × Fin 3) where
  toFun f := (((f 0, f 1), f 2), f 3)
  invFun p := slots4 p.1.1.1 p.1.1.2 p.1.2 p.2
  left_inv f := by
    funext a
    fin_cases a <;> simp [slots4]
  right_inv p := by
    rcases p with ⟨⟨⟨i, j⟩, k⟩, l⟩
    simp [slots4]

private lemma sum_fin_four_fun {α : Type*} [AddCommMonoid α]
    (F : (Fin 4 → Fin 3) → α) :
    (∑ I0 : Fin 4 → Fin 3, F I0) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        F (slots4 i j k l) := by
  classical
  rw [Fintype.sum_equiv fin4SlotsEquiv F
    (fun p : (((Fin 3 × Fin 3) × Fin 3) × Fin 3) =>
      F (slots4 p.1.1.1 p.1.1.2 p.1.2 p.2))]
  · repeat rw [Fintype.sum_prod_type]
  · intro I0
    congr
    funext a
    fin_cases a <;> simp [fin4SlotsEquiv, slots4]

private lemma sum3_kd_collapse (a : Fin 3) (X : Fin 3 → ℝ) :
    (∑ j : Fin 3, X j * kd a j) = X a := by
  rw [Finset.sum_eq_single a]
  · simp [kd]
  · intro j _hj hja
    simp [kd, Ne.symm hja]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

private lemma sum4_fix_two
    (J : Fin 4 → Fin 3) (F : (Fin 4 → Fin 3) → ℝ) :
    (∑ K : Fin 4 → Fin 3, F K * kd (J 1) (K 1) * kd (J 3) (K 3)) =
      ∑ E : Fin 3, ∑ F0 : Fin 3, F (slots4 E (J 1) F0 (J 3)) := by
  classical
  rw [sum_fin_four_fun (fun K : Fin 4 → Fin 3 =>
    F K * kd (J 1) (K 1) * kd (J 3) (K 3))]
  simp only [slots4, Fin.isValue, Fin.reduceEq, reduceIte]
  have hre : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        F (slots4 i j k l) * kd (J 1) j * kd (J 3) l) =
      ∑ i : Fin 3, ∑ j : Fin 3, (∑ k : Fin 3, ∑ l : Fin 3,
        F (slots4 i j k l) * kd (J 3) l) * kd (J 1) j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hre]
  have hcol1 : (∑ i : Fin 3, ∑ j : Fin 3, (∑ k : Fin 3, ∑ l : Fin 3,
        F (slots4 i j k l) * kd (J 3) l) * kd (J 1) j) =
      ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, F (slots4 i (J 1) k l) * kd (J 3) l := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact sum3_kd_collapse (J 1) (fun j : Fin 3 => ∑ k : Fin 3, ∑ l : Fin 3,
      F (slots4 i j k l) * kd (J 3) l)
  rw [hcol1]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  exact sum3_kd_collapse (J 3) (fun l : Fin 3 => F (slots4 i (J 1) k l))


private lemma sum6_reorder
    (F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → (Fin 4 → Fin 3) → (Fin 4 → Fin 3) → ℝ) :
    (∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3,
        ∑ J : Fin 4 → Fin 3, ∑ K : Fin 4 → Fin 3, F e0 g0 f0 r0 J K) =
      (∑ J : Fin 4 → Fin 3, ∑ K : Fin 4 → Fin 3,
        ∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3, F e0 g0 f0 r0 J K) := by
  classical
  conv_lhs =>
    enter [2]; intro e0; enter [2]; intro g0; enter [2]; intro f0; enter [2]; intro r0
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro e0; enter [2]; intro g0; enter [2]; intro f0
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro e0; enter [2]; intro g0
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro e0
    rw [Finset.sum_comm]
  conv_lhs =>
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro K; enter [2]; intro e0; enter [2]; intro g0; enter [2]; intro f0
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro K; enter [2]; intro e0; enter [2]; intro g0
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro K; enter [2]; intro e0
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro K
    rw [Finset.sum_comm]
  conv_lhs =>
    rw [Finset.sum_comm]

private lemma sum5_reorder
    (F : Fin 3 → Fin 3 → (Fin 4 → Fin 3) → Fin 3 → Fin 3 → ℝ) :
    (∑ p : Fin 3, ∑ q : Fin 3, ∑ J : Fin 4 → Fin 3, ∑ A : Fin 3, ∑ J' : Fin 3,
        F p q J A J') =
      (∑ A : Fin 3, ∑ J' : Fin 3, ∑ J : Fin 4 → Fin 3,
        ∑ p : Fin 3, ∑ q : Fin 3, F p q J A J') := by
  classical
  conv_lhs =>
    enter [2]; intro p
    rw [Finset.sum_comm]
  conv_lhs =>
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro J; enter [2]; intro p
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro J
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro J; enter [2]; intro A; enter [2]; intro p
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro J; enter [2]; intro A
    rw [Finset.sum_comm]
  conv_lhs =>
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro A
    rw [Finset.sum_comm]

private lemma sum_relabel_slot
    (F : (Fin 4 → Fin 3) → Fin 3 → ℝ) (s : Fin 4) :
    (∑ I0 : Fin 4 → Fin 3, ∑ p0 : Fin 3, F (fun a => if a = s then p0 else I0 a) (I0 s)) =
      ∑ J : Fin 4 → Fin 3, ∑ A : Fin 3, F J A := by
  classical
  calc
    (∑ I0 : Fin 4 → Fin 3, ∑ p0 : Fin 3, F (fun a => if a = s then p0 else I0 a) (I0 s))
        = ∑ p : (Fin 4 → Fin 3) × Fin 3, F (fun a => if a = s then p.2 else p.1 a) (p.1 s) := by
          rw [Fintype.sum_prod_type]
    _ = ∑ p : (Fin 4 → Fin 3) × Fin 3, F p.1 p.2 := by
          let e : ((Fin 4 → Fin 3) × Fin 3) ≃ ((Fin 4 → Fin 3) × Fin 3) := {
            toFun := fun p : (Fin 4 → Fin 3) × Fin 3 =>
              (fun a : Fin 4 => if a = s then p.2 else p.1 a, p.1 s)
            invFun := fun p : (Fin 4 → Fin 3) × Fin 3 =>
              (fun a : Fin 4 => if a = s then p.2 else p.1 a, p.1 s)
            left_inv := by
              intro p
              rcases p with ⟨J, A⟩
              apply Prod.ext
              · funext a
                by_cases h : a = s <;> simp [h]
              · simp
            right_inv := by
              intro p
              rcases p with ⟨J, A⟩
              apply Prod.ext
              · funext a
                by_cases h : a = s <;> simp [h]
              · simp
          }
          exact Fintype.sum_equiv e
            (fun p => F (fun a => if a = s then p.2 else p.1 a) (p.1 s))
            (fun p => F p.1 p.2)
            (by intro p; rfl)
    _ = ∑ J : Fin 4 → Fin 3, ∑ A : Fin 3, F J A := by
          rw [Fintype.sum_prod_type]

private lemma sum_comp_perm
    (σ : Equiv.Perm (Fin 4)) (F : (Fin 4 → Fin 3) → ℝ) :
    (∑ J : Fin 4 → Fin 3, F (fun p : Fin 4 => J (σ p))) = ∑ J : Fin 4 → Fin 3, F J := by
  classical
  let e : (Fin 4 → Fin 3) ≃ (Fin 4 → Fin 3) := {
    toFun := fun J : Fin 4 → Fin 3 => fun p : Fin 4 => J (σ p)
    invFun := fun J : Fin 4 → Fin 3 => fun p : Fin 4 => J (σ.symm p)
    left_inv := by
      intro J
      funext p
      simp
    right_inv := by
      intro J
      funext p
      simp
  }
  exact Fintype.sum_equiv e (fun J => F (fun p : Fin 4 => J (σ p))) (fun J => F J)
    (by intro J; rfl)

private lemma sum6_relabel
    (F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∑ j0 : Fin 3, ∑ j1 : Fin 3, ∑ j2 : Fin 3, ∑ j3 : Fin 3,
        ∑ E : Fin 3, ∑ F0 : Fin 3, F j0 j1 j2 j3 E F0) =
      (∑ A : Fin 3, ∑ B : Fin 3, ∑ C : Fin 3, ∑ D : Fin 3,
        ∑ E : Fin 3, ∑ F0 : Fin 3, F A E B F0 C D) := by
  classical
  conv_lhs =>
    enter [2]; intro j0
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro j0; enter [2]; intro j2; enter [2]; intro j1
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro j0; enter [2]; intro j2
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro j0; enter [2]; intro j2; enter [2]; intro E; enter [2]; intro j1
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro j0; enter [2]; intro j2; enter [2]; intro E
    rw [Finset.sum_comm]

private lemma sum22_const_mul (H : Fin 3 → Fin 3 → ℝ) (c : ℝ) :
    (∑ f0 : Fin 3, ∑ r0 : Fin 3, H f0 r0 * c) =
      (∑ f0 : Fin 3, ∑ r0 : Fin 3, H f0 r0) * c := by
  classical
  calc
    (∑ f0 : Fin 3, ∑ r0 : Fin 3, H f0 r0 * c)
        = ∑ f0 : Fin 3, ∑ r0 : Fin 3, c * H f0 r0 := by
          refine Finset.sum_congr rfl fun f0 _ => Finset.sum_congr rfl fun r0 _ => ?_
          ring
    _ = ∑ f0 : Fin 3, c * (∑ r0 : Fin 3, H f0 r0) := by
          refine Finset.sum_congr rfl fun f0 _ => ?_
          rw [← Finset.mul_sum]
    _ = c * (∑ f0 : Fin 3, ∑ r0 : Fin 3, H f0 r0) := by
          rw [← Finset.mul_sum]
    _ = (∑ f0 : Fin 3, ∑ r0 : Fin 3, H f0 r0) * c := by
          rw [mul_comm]

private lemma sum22_mul (G : Fin 3 → Fin 3 → ℝ) (H : Fin 3 → Fin 3 → ℝ) :
    (∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3, G e0 g0 * H f0 r0) =
      (∑ e0 : Fin 3, ∑ g0 : Fin 3, G e0 g0) *
        (∑ f0 : Fin 3, ∑ r0 : Fin 3, H f0 r0) := by
  classical
  calc
    (∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3, G e0 g0 * H f0 r0)
        = ∑ e0 : Fin 3, ∑ g0 : Fin 3, G e0 g0 * (∑ f0 : Fin 3, ∑ r0 : Fin 3, H f0 r0) := by
          refine Finset.sum_congr rfl fun e0 _ => Finset.sum_congr rfl fun g0 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f0 _ => ?_
          rw [Finset.mul_sum]
    _ = (∑ e0 : Fin 3, ∑ g0 : Fin 3, G e0 g0) *
          (∑ f0 : Fin 3, ∑ r0 : Fin 3, H f0 r0) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e0 _ => ?_
          rw [Finset.sum_mul]

private lemma sum6_relabel2
    (F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∑ j0 : Fin 3, ∑ j1 : Fin 3, ∑ j2 : Fin 3, ∑ j3 : Fin 3,
        ∑ E : Fin 3, ∑ F0 : Fin 3, F j0 j1 j2 j3 E F0) =
      (∑ A : Fin 3, ∑ B : Fin 3, ∑ C : Fin 3, ∑ D : Fin 3,
        ∑ E : Fin 3, ∑ F1 : Fin 3, F A E B F1 C D) := by
  classical
  conv_lhs =>
    enter [2]; intro j0
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro j0; enter [2]; intro j2; enter [2]; intro j1
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro j0; enter [2]; intro j2
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro j0; enter [2]; intro j2; enter [2]; intro E; enter [2]; intro j1
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro j0; enter [2]; intro j2; enter [2]; intro E
    rw [Finset.sum_comm]


theorem uhlenbeckBTensorInFrame_eq_sum_toMatrix
    (P gInv : Fin 3 → Fin 3 → ℝ)
    (R Re : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hgInv : ∀ i j : Fin 3,
      (∑ e : Fin 3, ∑ g : Fin 3, P i e * gInv e g * P j g) = kd i j)
    (hRe : ∀ a b c d : Fin 3, Re a b c d =
      ∑ J : Fin 4 → Fin 3,
        (∏ p : Fin 4, P (J p) (slots4 a b c d p)) *
          R (J 0) (J 1) (J 2) (J 3))
    (a b c d : Fin 3) :
    uhlenbeckB gInv Re a b c d =
      ∑ A : Fin 3, ∑ B : Fin 3, ∑ C : Fin 3, ∑ D : Fin 3,
        ∑ E : Fin 3, ∑ F : Fin 3,
          P A a * P B b * P C c * P D d *
            R A E B F * R C E D F := by
  classical
  unfold uhlenbeckB
  let Rf : (Fin 4 → Fin 3) → ℝ := fun J => R (J 0) (J 1) (J 2) (J 3)
  let X : (Fin 4 → Fin 3) → Fin 3 → Fin 3 → ℝ := fun J e0 f0 =>
    Rf J * (∏ p : Fin 4, P (J p) (slots4 a e0 b f0 p))
  let Y : (Fin 4 → Fin 3) → Fin 3 → Fin 3 → ℝ := fun K g0 r0 =>
    Rf K * (∏ p : Fin 4, P (K p) (slots4 c g0 d r0 p))
  have hX : ∀ e0 f0 : Fin 3,
      Re a e0 b f0 = ∑ J : Fin 4 → Fin 3, X J e0 f0 := by
    intro e0 f0
    simpa [X, Rf, mul_comm] using hRe a e0 b f0
  have hY : ∀ g0 r0 : Fin 3,
      Re c g0 d r0 = ∑ K : Fin 4 → Fin 3, Y K g0 r0 := by
    intro g0 r0
    simpa [Y, Rf, mul_comm] using hRe c g0 d r0
  rw [show (∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3,
        gInv e0 g0 * gInv f0 r0 *
          Re a e0 b f0 *
          Re c g0 d r0) =
      (∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3,
        gInv e0 g0 * gInv f0 r0 *
          (∑ J : Fin 4 → Fin 3, X J e0 f0) * (∑ K : Fin 4 → Fin 3, Y K g0 r0)) from by
    refine Finset.sum_congr rfl fun e0 _ => Finset.sum_congr rfl fun g0 _ =>
      Finset.sum_congr rfl fun f0 _ => Finset.sum_congr rfl fun r0 _ => ?_
    rw [hX e0 f0, hY g0 r0]]
  have hdist : (∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3,
        gInv e0 g0 * gInv f0 r0 *
          (∑ J : Fin 4 → Fin 3, X J e0 f0) * (∑ K : Fin 4 → Fin 3, Y K g0 r0)) =
      (∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3,
        ∑ J : Fin 4 → Fin 3, ∑ K : Fin 4 → Fin 3,
          gInv e0 g0 * gInv f0 r0 * X J e0 f0 * Y K g0 r0) := by
    refine Finset.sum_congr rfl fun e0 _ => Finset.sum_congr rfl fun g0 _ =>
      Finset.sum_congr rfl fun f0 _ => Finset.sum_congr rfl fun r0 _ => ?_
    conv_lhs =>
      enter [1]
      rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    conv_lhs =>
      enter [2]
      intro J
      rw [Finset.mul_sum]
  rw [hdist]
  rw [sum6_reorder (fun e0 g0 f0 r0 J K =>
    gInv e0 g0 * gInv f0 r0 * X J e0 f0 * Y K g0 r0)]
  have hXprod : ∀ (J : Fin 4 → Fin 3) (e0 f0 : Fin 3),
      (∏ p : Fin 4, P (J p) (slots4 a e0 b f0 p)) =
        P (J 0) a * P (J 1) e0 * P (J 2) b * P (J 3) f0 := by
    intro J e0 f0
    simp [Fin.prod_univ_four, slots4]
  have hYprod : ∀ (K : Fin 4 → Fin 3) (g0 r0 : Fin 3),
      (∏ p : Fin 4, P (K p) (slots4 c g0 d r0 p)) =
        P (K 0) c * P (K 1) g0 * P (K 2) d * P (K 3) r0 := by
    intro K g0 r0
    simp [Fin.prod_univ_four, slots4]
  have hcontr : (∑ J : Fin 4 → Fin 3, ∑ K : Fin 4 → Fin 3,
        ∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3,
          gInv e0 g0 * gInv f0 r0 * X J e0 f0 * Y K g0 r0) =
      (∑ J : Fin 4 → Fin 3, ∑ K : Fin 4 → Fin 3,
        kd (J 1) (K 1) * kd (J 3) (K 3) *
          Rf J *
          Rf K *
          P (J 0) a * P (J 2) b * P (K 0) c * P (K 2) d) := by
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun K _ => ?_
    let A : ℝ := Rf J * P (J 0) a * P (J 2) b
    let B : ℝ := Rf K * P (K 0) c * P (K 2) d
    calc
      (∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3,
          gInv e0 g0 * gInv f0 r0 * X J e0 f0 * Y K g0 r0)
          = ∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3,
              (gInv e0 g0 * P (J 1) e0 * P (K 1) g0) *
                (gInv f0 r0 * P (J 3) f0 * P (K 3) r0) * A * B := by
            simp only [X, Y, A, B]
            refine Finset.sum_congr rfl fun e0 _ => Finset.sum_congr rfl fun g0 _ =>
              Finset.sum_congr rfl fun f0 _ => Finset.sum_congr rfl fun r0 _ => ?_
            rw [hXprod J e0 f0, hYprod K g0 r0]
            ring
      _ = (∑ e0 : Fin 3, ∑ g0 : Fin 3, gInv e0 g0 * P (J 1) e0 * P (K 1) g0) *
            (∑ f0 : Fin 3, ∑ r0 : Fin 3, gInv f0 r0 * P (J 3) f0 * P (K 3) r0) * A * B := by
            have hsum : (∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3,
                (gInv e0 g0 * P (J 1) e0 * P (K 1) g0) *
                  (gInv f0 r0 * P (J 3) f0 * P (K 3) r0) * A * B) =
                (∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3,
                  (gInv e0 g0 * P (J 1) e0 * P (K 1) g0) *
                    (gInv f0 r0 * P (J 3) f0 * P (K 3) r0 * A * B)) := by
              refine Finset.sum_congr rfl fun e0 _ => Finset.sum_congr rfl fun g0 _ =>
                Finset.sum_congr rfl fun f0 _ => Finset.sum_congr rfl fun r0 _ => ?_
              ring
            rw [hsum]
            rw [sum22_mul (fun e0 g0 => gInv e0 g0 * P (J 1) e0 * P (K 1) g0)
              (fun f0 r0 => gInv f0 r0 * P (J 3) f0 * P (K 3) r0 * A * B)]
            have hsum2 : (∑ f0 : Fin 3, ∑ r0 : Fin 3,
                gInv f0 r0 * P (J 3) f0 * P (K 3) r0 * A * B) =
                (∑ f0 : Fin 3, ∑ r0 : Fin 3,
                  gInv f0 r0 * P (J 3) f0 * P (K 3) r0 * (A * B)) := by
              refine Finset.sum_congr rfl fun f0 _ => Finset.sum_congr rfl fun r0 _ => ?_
              ring
            rw [hsum2]
            rw [sum22_const_mul (fun f0 r0 => gInv f0 r0 * P (J 3) f0 * P (K 3) r0) (A * B)]
            ring
      _ = kd (J 1) (K 1) * kd (J 3) (K 3) * A * B := by
            have h1 : (∑ e0 : Fin 3, ∑ g0 : Fin 3,
                gInv e0 g0 * P (J 1) e0 * P (K 1) g0) = kd (J 1) (K 1) := by
              simpa [mul_comm, mul_left_comm, mul_assoc] using
                (sum_ginvP_eq_kd P gInv hgInv (J 1) (K 1))
            have h2 : (∑ f0 : Fin 3, ∑ r0 : Fin 3,
                gInv f0 r0 * P (J 3) f0 * P (K 3) r0) = kd (J 3) (K 3) := by
              simpa [mul_comm, mul_left_comm, mul_assoc] using
                (sum_ginvP_eq_kd P gInv hgInv (J 3) (K 3))
            rw [h1, h2]
    simp only [A, B]
    ring
  rw [hcontr]
  have hvec2 : ∀ (w x y z : Fin 3),
      Rf (slots4 w x y z) = R w x y z := fun _ _ _ _ => rfl
  have hvecJ : ∀ J : Fin 4 → Fin 3, Rf J = R (J 0) (J 1) (J 2) (J 3) :=
    fun _ => rfl
  have hcollK : ∀ J : Fin 4 → Fin 3,
      (∑ K : Fin 4 → Fin 3,
        kd (J 1) (K 1) * kd (J 3) (K 3) *
          Rf K * P (K 0) c * P (K 2) d) =
        ∑ E : Fin 3, ∑ F0 : Fin 3,
          R E (J 1) F0 (J 3) *
            P E c * P F0 d := by
    intro J
    have h := sum4_fix_two (J := J) (F := fun K : Fin 4 → Fin 3 =>
      Rf K * P (K 0) c * P (K 2) d)
    calc
      (∑ K : Fin 4 → Fin 3,
        kd (J 1) (K 1) * kd (J 3) (K 3) *
          Rf K * P (K 0) c * P (K 2) d)
          = ∑ K : Fin 4 → Fin 3,
              (Rf K * P (K 0) c * P (K 2) d) *
                kd (J 1) (K 1) * kd (J 3) (K 3) := by
            refine Finset.sum_congr rfl fun K _ => ?_
            ring
      _ = ∑ E : Fin 3, ∑ F0 : Fin 3,
            (Rf (slots4 E (J 1) F0 (J 3)) *
              P (slots4 E (J 1) F0 (J 3) 0) c * P (slots4 E (J 1) F0 (J 3) 2) d) := h
      _ = ∑ E : Fin 3, ∑ F0 : Fin 3,
            Rf (slots4 E (J 1) F0 (J 3)) *
              P E c * P F0 d := by
            refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun F0 _ => ?_
            simp only [slots4, Fin.isValue, Fin.reduceEq, reduceIte]
      _ = ∑ E : Fin 3, ∑ F0 : Fin 3,
            R E (J 1) F0 (J 3) *
              P E c * P F0 d := by
            refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun F0 _ => ?_
            rw [hvec2 E (J 1) F0 (J 3)]
  have hcoll : (∑ J : Fin 4 → Fin 3, ∑ K : Fin 4 → Fin 3,
        kd (J 1) (K 1) * kd (J 3) (K 3) *
          Rf J *
          Rf K *
          P (J 0) a * P (J 2) b * P (K 0) c * P (K 2) d) =
      (∑ J : Fin 4 → Fin 3,
        Rf J *
          P (J 0) a * P (J 2) b *
          (∑ E : Fin 3, ∑ F0 : Fin 3,
            R E (J 1) F0 (J 3) *
            P E c * P F0 d)) := by
    refine Finset.sum_congr rfl fun J _ => ?_
    calc
      (∑ K : Fin 4 → Fin 3,
        kd (J 1) (K 1) * kd (J 3) (K 3) *
          Rf J *
          Rf K *
          P (J 0) a * P (J 2) b * P (K 0) c * P (K 2) d)
          = ∑ K : Fin 4 → Fin 3,
              (Rf J * P (J 0) a * P (J 2) b) *
                (kd (J 1) (K 1) * kd (J 3) (K 3) *
                  Rf K * P (K 0) c * P (K 2) d) := by
            refine Finset.sum_congr rfl fun K _ => ?_
            ring
      _ = (Rf J * P (J 0) a * P (J 2) b) *
            (∑ K : Fin 4 → Fin 3,
              kd (J 1) (K 1) * kd (J 3) (K 3) *
                Rf K * P (K 0) c * P (K 2) d) := by
            rw [Finset.mul_sum]
      _ = Rf J * P (J 0) a * P (J 2) b *
            (∑ E : Fin 3, ∑ F0 : Fin 3,
              R E (J 1) F0 (J 3) *
              P E c * P F0 d) := by
            rw [hcollK J]
      _ = Rf J *
            P (J 0) a * P (J 2) b *
            (∑ E : Fin 3, ∑ F0 : Fin 3,
              R E (J 1) F0 (J 3) *
              P E c * P F0 d) := by
            rw [hvecJ J]
  rw [hcoll]
  have hc : (∑ J : Fin 4 → Fin 3,
        Rf J *
          P (J 0) a * P (J 2) b *
          (∑ E : Fin 3, ∑ F0 : Fin 3,
            R E (J 1) F0 (J 3) *
            P E c * P F0 d)) =
      (∑ A : Fin 3, ∑ B : Fin 3, ∑ C : Fin 3, ∑ D : Fin 3,
        ∑ E : Fin 3, ∑ F : Fin 3,
          P A a * P B b * P C c * P D d *
            R A E B F *
            R C E D F) := by
    rw [sum_fin_four_fun (fun J : Fin 4 → Fin 3 =>
      Rf J *
        P (J 0) a * P (J 2) b *
        (∑ E : Fin 3, ∑ F0 : Fin 3,
          R E (J 1) F0 (J 3) * P E c * P F0 d))]
    calc
      (∑ j0 : Fin 3, ∑ j1 : Fin 3, ∑ j2 : Fin 3, ∑ j3 : Fin 3,
          R j0 j1 j2 j3 *
          P (slots4 j0 j1 j2 j3 0) a * P (slots4 j0 j1 j2 j3 2) b *
          (∑ E : Fin 3, ∑ F0 : Fin 3,
            R E (slots4 j0 j1 j2 j3 1) F0 (slots4 j0 j1 j2 j3 3) * P E c * P F0 d))
          = ∑ j0 : Fin 3, ∑ j1 : Fin 3, ∑ j2 : Fin 3, ∑ j3 : Fin 3,
              R j0 j1 j2 j3 *
                P j0 a * P j2 b *
                (∑ E : Fin 3, ∑ F0 : Fin 3,
                  R E j1 F0 j3 * P E c * P F0 d) := by
            simp only [slots4, Fin.isValue, Fin.reduceEq, reduceIte]
      _ = ∑ j0 : Fin 3, ∑ j1 : Fin 3, ∑ j2 : Fin 3, ∑ j3 : Fin 3,
            ∑ E : Fin 3, ∑ F0 : Fin 3,
              R j0 j1 j2 j3 *
                P j0 a * P j2 b *
                R E j1 F0 j3 * P E c * P F0 d := by
            refine Finset.sum_congr rfl fun j0 _ => Finset.sum_congr rfl fun j1 _ =>
              Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun j3 _ => ?_
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun F0 _ => ?_
            ring
      _ = ∑ j0 : Fin 3, ∑ j2 : Fin 3, ∑ E : Fin 3, ∑ F0 : Fin 3,
            ∑ j1 : Fin 3, ∑ j3 : Fin 3,
              R j0 j1 j2 j3 *
                P j0 a * P j2 b *
                R E j1 F0 j3 * P E c * P F0 d := by
            rw [sum6_relabel2 (fun j0 j1 j2 j3 E F0 =>
              R j0 j1 j2 j3 *
                P j0 a * P j2 b *
                R E j1 F0 j3 * P E c * P F0 d)]
      _ = ∑ A : Fin 3, ∑ B : Fin 3, ∑ C : Fin 3, ∑ D : Fin 3,
            ∑ E : Fin 3, ∑ F : Fin 3,
              P A a * P B b * P C c * P D d *
                R A E B F *
                R C E D F := by
            refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
              Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ =>
                Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun F _ => ?_
            ring
  rw [hc]



end DifferentialGeometry.PDE.RicciFlow
