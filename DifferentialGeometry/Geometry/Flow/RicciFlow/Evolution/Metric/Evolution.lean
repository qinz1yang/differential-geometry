module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.Covariant
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import DifferentialGeometry.Analysis.Matrix.Inverse
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.RicciNorm

public section

open DifferentialGeometry.RicciFlow

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle
open DifferentialGeometry.Geometry.Coordinates.MetricCompatibility
open scoped _root_.Manifold ContDiff BigOperators _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

section Components

variable {Idx : Type*} [Fintype Idx]
variable {u : Set M}

omit [SigmaCompactSpace M] in
theorem inverseMetricEvolutionEquationInFrame_of_inverse_components
    [DecidableEq Idx]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (gInvDt : Real -> M -> Idx -> Idx -> Real)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    {u : Set M}
    (hdt : InvMetricDerivLocal (D := D) gInv gInvDt u)
    (hinv : InvMetricLocal (I := I) S gInv frame u)
    (hunique : forall t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
      UniqueDiffWithinAt Real D.carrier (t : Real)) :
    InverseMetricEvolutionEquationInFrame (I := I) S D gInv frame u := by
  intro t x hx i j
  have hrow : forall m : Idx,
      (∑ a : Idx,
          (gInvDt (t : Real) x i a *
            metricCompInFrame (I := I) S frame (t : Real) x a m +
          gInv (t : Real) x i a *
            ((-2 : Real) * ricciCompInFrame (I := I) S frame (t : Real) x a m))) =
        0 := by
    intro m
    exact inverseMetric_derivative_row_eq
      (I := I) S hS gInv gInvDt frame hdt hinv hunique t x hx i m
  have hsolve :
      gInvDt (t : Real) x i j =
        inverseMetricEvolutionRHSInFrame (I := I) S gInv frame (t : Real) x i j := by
    unfold inverseMetricEvolutionRHSInFrame raisedRicciCompInFrame
    exact inverseMetric_derivative_solve
      (metric := fun a b => metricCompInFrame (I := I) S frame (t : Real) x a b)
      (ric := fun a b => ricciCompInFrame (I := I) S frame (t : Real) x a b)
      (gInv := fun a b => gInv (t : Real) x a b)
      (gInvDt := fun a b => gInvDt (t : Real) x a b)
      i
      hrow
      (fun a b => (hinv (t : Real) x hx a b).1)
      (fun a b => (hinv (t : Real) x hx a b).2)
      (fun a b => by
        simpa [metricCompInFrame] using
          (S.metric (t : Real)).symm x (frame a x) (frame b x))
      j
  exact (hdt t x hx i j).congr_deriv hsolve

omit [SigmaCompactSpace M] in
theorem inverseMetricEvolution_of_metricFrameTimeRegularity
    [DecidableEq Idx]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (gInvDt : Real -> M -> Idx -> Idx -> Real)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    {u : Set M}
    (hreg :
      MetricFrameTimeRegularityInFrameOnLocal
        (I := I) S D gInv gInvDt frame u) :
    InverseMetricEvolutionEquationInFrame (I := I) S D gInv frame u :=
  inverseMetricEvolutionEquationInFrame_of_inverse_components
    (I := I) S hS gInv gInvDt frame
    hreg.inverseMetricDerivative
    hreg.nondegenerateGram
    hreg.uniqueTimeDerivatives

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] [IsManifold I 1 M] in
theorem coordInvLocal
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x0 : M) :
    InvMetricLocal (I := I) S (coordInv (I := I) S x0)
      (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x0)
      (DifferentialGeometry.Geometry.Coordinates.coordinateFrameSet (I := I) x0) := by
  intro t x hx i j
  have hbasis :=
    DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.gInvBasisAt (I := I) (S.metric t) x0 hx
  constructor
  · simpa [coordInv, metricCompInFrame,
      DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt_basis_apply] using (hbasis i j).1
  · simpa [coordInv, metricCompInFrame,
      DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt_basis_apply] using (hbasis i j).2

omit [SigmaCompactSpace M] [T2Space M] in
private theorem inverseMetricComponents_hasDerivWithinAt
    [DecidableEq Idx]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (x : M) (i j : Idx)
    (hmetric : ∀ a c : Idx, HasDerivWithinAt
      (fun s : Real => metricCompInFrame (I := I) S frame s x a c)
      (-2 * ricciCompInFrame (I := I) S frame (t : Real) x a c)
      D.carrier (t : Real))
    (hAB : ∀ (s : Real) (a c : Idx),
      (∑ k : Idx, metricCompInFrame (I := I) S frame s x a k * gInv s x k c) =
        (if a = c then 1 else 0))
    (hBA : ∀ (s : Real) (a c : Idx),
      (∑ k : Idx, gInv s x a k * metricCompInFrame (I := I) S frame s x k c) =
        (if a = c then 1 else 0))
    (hsymm : ∀ a c : Idx,
      metricCompInFrame (I := I) S frame (t : Real) x a c =
        metricCompInFrame (I := I) S frame (t : Real) x c a) :
    HasDerivWithinAt (fun s : Real => gInv s x i j)
      (2 * raisedRicciCompInFrame (I := I) S gInv frame (t : Real) x i j)
      D.carrier (t : Real) := by
  classical
  let A : Real → Matrix Idx Idx Real := fun s =>
    Matrix.of fun a c => metricCompInFrame (I := I) S frame s x a c
  let B : Real → Matrix Idx Idx Real := fun s =>
    Matrix.of fun a c => gInv s x a c
  let A' : Matrix Idx Idx Real :=
    Matrix.of fun a c => -2 * ricciCompInFrame (I := I) S frame (t : Real) x a c
  have hA : HasDerivWithinAt A A' D.carrier (t : Real) := by
    change HasDerivWithinAt (fun s a c => metricCompInFrame (I := I) S frame s x a c)
      (fun a c => -2 * ricciCompInFrame (I := I) S frame (t : Real) x a c)
      D.carrier (t : Real)
    exact hasDerivWithinAt_pi.mpr fun a =>
      hasDerivWithinAt_pi.mpr fun c => hmetric a c
  have hAB' : ∀ s, A s * B s = 1 := by
    intro s
    ext a c
    simpa [A, B, Matrix.mul_apply, Matrix.one_apply] using hAB s a c
  have hBA' : ∀ s, B s * A s = 1 := by
    intro s
    ext a c
    simpa [A, B, Matrix.mul_apply, Matrix.one_apply] using hBA s a c
  have hderiv := DifferentialGeometry.Analysis.Matrix.hasDerivWithinAt_inv hAB' hBA' hA
  have hAsymm : Matrix.transpose (A (t : Real)) = A (t : Real) := by
    ext a c
    exact hsymm c a
  have hcoord := hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hderiv i) j
  change HasDerivWithinAt (fun s => B s i j)
    ((-(B (t : Real) * A' * B (t : Real))) i j) D.carrier (t : Real) at hcoord
  rw [show (-(B (t : Real) * A' * B (t : Real))) i j =
      2 * ∑ a : Idx, ∑ c : Idx, B (t : Real) i a * B (t : Real) j c *
        ricciCompInFrame (I := I) S frame (t : Real) x a c by
    simpa [A'] using
      DifferentialGeometry.Analysis.Matrix.neg_mul_neg_two_mul_apply_eq_sum
        (hBA' (t : Real)) hAsymm
        (fun a c => ricciCompInFrame (I := I) S frame (t : Real) x a c) i j] at hcoord
  simpa [B, raisedRicciCompInFrame_apply] using hcoord

omit [SigmaCompactSpace M] in
theorem coordInvEvolution
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (x0 : M) :
    InverseMetricEvolutionEquationInFrame
      (I := I) S D (coordInv (I := I) S x0)
      (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x0)
      (DifferentialGeometry.Geometry.Coordinates.coordinateFrameSet (I := I) x0) := by
  classical
  intro t x hx i j
  let frame := DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x0
  have hmetric : ∀ a c : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E,
      HasDerivWithinAt
        (fun s : Real => metricCompInFrame (I := I) S frame s x a c)
        (-2 * ricciCompInFrame (I := I) S frame (t : Real) x a c)
        D.carrier (t : Real) := by
    intro a c
    exact metricCompInFrame_hasDerivWithinAt (I := I) S hS frame t x a c
  have hAB : ∀ (s : Real) (a c : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E),
      (∑ k : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E,
        metricCompInFrame (I := I) S frame s x a k *
          coordInv (I := I) S x0 s x k c) = (if a = c then 1 else 0) := by
    intro s a c
    exact (coordInvLocal (I := I) S x0 s x hx a c).2
  have hBA : ∀ (s : Real) (a c : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E),
      (∑ k : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E,
        coordInv (I := I) S x0 s x a k *
          metricCompInFrame (I := I) S frame s x k c) = (if a = c then 1 else 0) := by
    intro s a c
    exact (coordInvLocal (I := I) S x0 s x hx a c).1
  have hsymm : ∀ a c : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E,
      metricCompInFrame (I := I) S frame (t : Real) x a c =
        metricCompInFrame (I := I) S frame (t : Real) x c a := by
    intro a c
    exact (S.metric (t : Real)).symm x (frame a x) (frame c x)
  exact inverseMetricComponents_hasDerivWithinAt (I := I) S (coordInv (I := I) S x0)
    frame t x i j hmetric hAB hBA hsymm

omit [SigmaCompactSpace M] in
theorem evolution_inverse_metric_inFrame
    [DecidableEq Idx]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (gInvDt : Real -> M -> Idx -> Idx -> Real)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    {u : Set M}
    (hreg :
      MetricFrameTimeRegularityInFrameOnLocal
        (I := I) S D gInv gInvDt frame u)
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (x : M) (hx : x ∈ u) (i j : Idx) :
    HasDerivWithinAt
      (fun s : Real => gInv s x i j)
      (2 * raisedRicciCompInFrame (I := I) S gInv frame (t : Real) x i j)
      D.carrier
      (t : Real) := by
  classical
  have hmetric : ∀ a c : Idx, HasDerivWithinAt
      (fun s : Real => metricCompInFrame (I := I) S frame s x a c)
      (-2 * ricciCompInFrame (I := I) S frame (t : Real) x a c)
      D.carrier (t : Real) := by
    intro a c
    exact metricCompInFrame_hasDerivWithinAt (I := I) S hS frame t x a c
  have hAB : ∀ (s : Real) (a c : Idx),
      (∑ k : Idx, metricCompInFrame (I := I) S frame s x a k * gInv s x k c) =
        (if a = c then 1 else 0) := by
    intro s a c
    exact (hreg.nondegenerateGram s x hx a c).2
  have hBA : ∀ (s : Real) (a c : Idx),
      (∑ k : Idx, gInv s x a k * metricCompInFrame (I := I) S frame s x k c) =
        (if a = c then 1 else 0) := by
    intro s a c
    exact (hreg.nondegenerateGram s x hx a c).1
  have hsymm : ∀ a c : Idx,
      metricCompInFrame (I := I) S frame (t : Real) x a c =
        metricCompInFrame (I := I) S frame (t : Real) x c a := by
    intro a c
    exact (S.metric (t : Real)).symm x (frame a x) (frame c x)
  exact inverseMetricComponents_hasDerivWithinAt (I := I) S gInv frame t x i j
    hmetric hAB hBA hsymm

end Components

end DifferentialGeometry.RicciFlow
