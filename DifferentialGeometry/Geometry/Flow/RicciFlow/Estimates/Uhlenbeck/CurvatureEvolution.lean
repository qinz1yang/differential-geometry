module

public import DifferentialGeometry.Geometry.Metric.Family.Curvature

public import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra.ProductLeibniz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Connection.CurvatureDerivative.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.IteratedCovariantDerivativeFields
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Raising
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.Evolution.Solution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.PositiveRicci
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Notation.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.LinearCombination.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Geometry.Metric.Family.DimensionThree

@[expose] public section

open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Coordinates
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
variable {Idx : Type*}

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem solutionCurvatureComponents_eq_lowered_connection_curvature_coefficients
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) (t : Real)
    (hRm : DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
      (S.connection t) (S.rm13 t))
    (hcurv : DifferentialGeometry.Geometry.Curvature.ConnectionCurvatureCoordAt (I := I)
      (S.connection t) x₀)
    (m : Fin 4 -> CoordinateIdx (𝕜 := Real) E) :
    solutionCurvatureComponents (I := I) S x₀ t x₀ m
      = ∑ p : CoordinateIdx (𝕜 := Real) E,
          DifferentialGeometry.Geometry.Connection.Coordinates.christoffelCurvCoeffAt (I := I)
            (S.connection t) x₀ (m 0) (m 1) (m 2) p
            * metricCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀) t x₀ (m 3) p := by
  classical
  have hvec : (fun q : Fin 4 => coordinateFrameAt (I := I) x₀ (m q) x₀)
      = DifferentialGeometry.Geometry.Curvature.vec4
          (coordinateFrameAt (I := I) x₀ (m 0) x₀)
          (coordinateFrameAt (I := I) x₀ (m 1) x₀)
          (coordinateFrameAt (I := I) x₀ (m 2) x₀)
          (coordinateFrameAt (I := I) x₀ (m 3) x₀) := by
    funext q; fin_cases q <;> rfl
  have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (S.connection t) (1 : WithTop ℕ∞) := by
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, metricCov] using
      DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivativeLocally_one
        (I := I) (M := M) (S.metric t)
  rw [solutionCurvatureComponents_apply, hvec,
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04LowersRm13At S t x₀
      (coordinateFrameAt (I := I) x₀ (m 0) x₀)
      (coordinateFrameAt (I := I) x₀ (m 1) x₀)
      (coordinateFrameAt (I := I) x₀ (m 2) x₀)
      (coordinateFrameAt (I := I) x₀ (m 3) x₀),
    DifferentialGeometry.Geometry.Curvature.eval_eq_christoffelCurvCoord
      (I := I) (S.connection t) hcov (S.rm13 t) x₀
      (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I)
        ((DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) (S.metric t) x₀)
          (coordinateFrameAt (I := I) x₀ (m 3) x₀)))
      hRm hcurv (m 0) (m 1) (m 2)]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem solutionCurvatureComponents_hasDerivWithinAt
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (x₀ : M)
    (gInvDt : Real -> M -> CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real)
    (hmetricFrame : MetricFrameTimeRegularityInFrameOnLocal (I := I) S D
      (coordInv (I := I) S x₀) gInvDt (coordinateFrameAt (I := I) x₀)
      (coordinateFrameSet (I := I) x₀))
    (hSmooth : ∀ a b : CoordinateIdx (𝕜 := Real) E, ∀ s, s ∈ D.regular ->
        ∀ x : M, x ∈ coordinateFrameSet (I := I) x₀ ->
      ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) 2
        (fun q : Real × M => (S.metric q.1).inner q.2
          (coordinateFrameAt (I := I) x₀ a q.2) (coordinateFrameAt (I := I) x₀ b q.2)) (s, x))
    (hFdiff : ∀ a b : CoordinateIdx (𝕜 := Real) E, ∀ s, s ∈ D.carrier ->
        ∀ x : M, x ∈ coordinateFrameSet (I := I) x₀ ->
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => (S.metric s).inner y
          (coordinateFrameAt (I := I) x₀ a y) (coordinateFrameAt (I := I) x₀ b y)) x)
    (hFtdiff : ∀ a b : CoordinateIdx (𝕜 := Real) E, ∀ s, s ∈ D.regular ->
        ∀ x : M, x ∈ coordinateFrameSet (I := I) x₀ ->
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => ricciCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀) s y a b) x)
    (hmix : ChristoffelVariationMixedDerivativeInFrameOnRegular (I := I) S D
      (coordinateFrameAt (I := I) x₀)
      (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
      (christoffelEvolutionRHSInFrame (M := M) (coordInv (I := I) S x₀)
        (fun t x d a b => ricciCovDerivCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀) t x d
          a b)))
    (hRm : ∀ s, s ∈ D.carrier ->
      DifferentialGeometry.Geometry.Curvature.rm13RealizesConnection (I := I)
        (S.connection s) (S.rm13 s))
    (hcurv : ∀ s, s ∈ D.carrier ->
      DifferentialGeometry.Geometry.Curvature.ConnectionCurvatureCoordAt (I := I)
        (S.connection s) x₀)
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (m : Fin 4 -> CoordinateIdx (𝕜 := Real) E) :
    HasDerivWithinAt
      (fun s : Real => solutionCurvatureComponents (I := I) S x₀ s x₀ m)
      (∑ p : CoordinateIdx (𝕜 := Real) E,
        ((christoffelVariationCovDerivCoordAt (I := I) (S.connection (t : Real))
              (christoffelEvolutionRHSInFrame (M := M) (coordInv (I := I) S x₀)
                (fun t x d a b => ricciCovDerivCompInFrame (I := I) S
                  (coordinateFrameAt (I := I) x₀) t x d a b))
              (t : Real) x₀ (m 0) p (m 1) (m 2)
            - christoffelVariationCovDerivCoordAt (I := I) (S.connection (t : Real))
              (christoffelEvolutionRHSInFrame (M := M) (coordInv (I := I) S x₀)
                (fun t x d a b => ricciCovDerivCompInFrame (I := I) S
                  (coordinateFrameAt (I := I) x₀) t x d a b))
              (t : Real) x₀ (m 1) p (m 0) (m 2))
            * metricCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀) (t : Real) x₀ (m 3) p
          + DifferentialGeometry.Geometry.Connection.Coordinates.christoffelCurvCoeffAt (I := I)
              (S.connection (t : Real)) x₀ (m 0) (m 1) (m 2) p
            * ((-2 : Real) * ricciCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀) (t : Real)
              x₀ (m 3) p)))
      D.carrier
      (t : Real) := by
  have hbase : ∀ s, s ∈ D.carrier ->
      solutionCurvatureComponents (I := I) S x₀ s x₀ m =
        ∑ p : CoordinateIdx (𝕜 := Real) E,
          DifferentialGeometry.Geometry.Connection.Coordinates.christoffelCurvCoeffAt (I := I)
            (S.connection s) x₀ (m 0) (m 1) (m 2) p
            * metricCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀) s x₀ (m 3) p :=
    fun s hs => solutionCurvatureComponents_eq_lowered_connection_curvature_coefficients S x₀ s (hRm s hs) (hcurv s hs) m
  have hterm : ∀ p ∈ (Finset.univ : Finset (CoordinateIdx (𝕜 := Real) E)),
      HasDerivWithinAt
        (fun s : Real =>
          DifferentialGeometry.Geometry.Connection.Coordinates.christoffelCurvCoeffAt (I := I)
            (S.connection s) x₀ (m 0) (m 1) (m 2) p
            * metricCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀) s x₀ (m 3) p)
        ((christoffelVariationCovDerivCoordAt (I := I) (S.connection (t : Real))
              (christoffelEvolutionRHSInFrame (M := M) (coordInv (I := I) S x₀)
                (fun t x d a b => ricciCovDerivCompInFrame (I := I) S
                  (coordinateFrameAt (I := I) x₀) t x d a b))
              (t : Real) x₀ (m 0) p (m 1) (m 2)
            - christoffelVariationCovDerivCoordAt (I := I) (S.connection (t : Real))
              (christoffelEvolutionRHSInFrame (M := M) (coordInv (I := I) S x₀)
                (fun t x d a b => ricciCovDerivCompInFrame (I := I) S
                  (coordinateFrameAt (I := I) x₀) t x d a b))
              (t : Real) x₀ (m 1) p (m 0) (m 2))
            * metricCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀) (t : Real) x₀ (m 3) p
          + DifferentialGeometry.Geometry.Connection.Coordinates.christoffelCurvCoeffAt (I := I)
              (S.connection (t : Real)) x₀ (m 0) (m 1) (m 2) p
            * ((-2 : Real) * ricciCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀) (t : Real)
              x₀ (m 3) p))
        D.carrier (t : Real) := by
    intro p _
    have h1 := rm13Deriv_of_solution (I := I) S hS x₀ gInvDt hmetricFrame hSmooth hFdiff hFtdiff
      hmix
      t (m 0) (m 1) (m 2) p
    have h2 := metricCompInFrame_hasDerivWithinAt (I := I) S hS (coordinateFrameAt (I := I) x₀) t x₀ (m 3)
      p
    exact h1.mul h2
  exact (HasDerivWithinAt.sum hterm).congr
    (fun y hy => by rw [Finset.sum_apply]; exact hbase y hy)
    (by rw [Finset.sum_apply]; exact hbase (t : Real) (D.regular_subset t.2))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem solution_metricRm04_hasDerivWithinAt_eq_kulkarni_of_finrank_three
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M)
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (X Y Z W : TangentSpace I x)
    {ricXZ' ricYZ' ricXW' ricYW' sc' : Real}
    (hXZ : HasDerivWithinAt
      (fun σ : Real => S.ricciAt σ x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) X Z))
      ricXZ' D.carrier (t : Real))
    (hYZ : HasDerivWithinAt
      (fun σ : Real => S.ricciAt σ x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) Y Z))
      ricYZ' D.carrier (t : Real))
    (hXW : HasDerivWithinAt
      (fun σ : Real => S.ricciAt σ x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) X W))
      ricXW' D.carrier (t : Real))
    (hYW : HasDerivWithinAt
      (fun σ : Real => S.ricciAt σ x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) Y W))
      ricYW' D.carrier (t : Real))
    (hSc : HasDerivWithinAt (fun σ : Real => S.scalar σ x) sc' D.carrier (t : Real)) :
    HasDerivWithinAt
      (fun σ : Real => S.rm04 σ x
        (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) X Y Z W))
      (-(ricXZ' * (S.metric (t : Real)).inner x Y W
          + S.ricciAt (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) X Z)
            * (-2 * S.ricciAt (t : Real) x
              (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) Y W)))
        + (ricYZ' * (S.metric (t : Real)).inner x X W
            + S.ricciAt (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) Y Z)
              * (-2 * S.ricciAt (t : Real) x
                (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) X W)))
        + (ricXW' * (S.metric (t : Real)).inner x Y Z
            + S.ricciAt (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) X W)
              * (-2 * S.ricciAt (t : Real) x
                (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) Y Z)))
        - (ricYW' * (S.metric (t : Real)).inner x X Z
            + S.ricciAt (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) Y W)
              * (-2 * S.ricciAt (t : Real) x
                (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) X Z)))
        + (sc' / 2
            * ((S.metric (t : Real)).inner x X Z * (S.metric (t : Real)).inner x Y W
                - (S.metric (t : Real)).inner x Y Z * (S.metric (t : Real)).inner x X W)
          + S.scalar (t : Real) x / 2
            * ((-2 * S.ricciAt (t : Real) x
              (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) X Z))
                  * (S.metric (t : Real)).inner x Y W
                + (S.metric (t : Real)).inner x X Z
                  * (-2 * S.ricciAt (t : Real) x
                    (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) Y W))
                - ((-2 * S.ricciAt (t : Real) x
                  (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) Y Z))
                      * (S.metric (t : Real)).inner x X W
                    + (S.metric (t : Real)).inner x Y Z
                      * (-2 * S.ricciAt (t : Real) x
                        (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) X W))))))
      D.carrier (t : Real) := by
  have hfield :
      (fun σ : Real => S.rm04 σ x
        (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) X Y Z W))
        = fun σ : Real =>
          -(S.ricciAt σ x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) X Z))
              * (S.metric σ).inner x Y W
            + S.ricciAt σ x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) Y Z)
              * (S.metric σ).inner x X W
            + S.ricciAt σ x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) X W)
              * (S.metric σ).inner x Y Z
            - S.ricciAt σ x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) Y W)
              * (S.metric σ).inner x X Z
            + (S.scalar σ x / 2)
              * ((S.metric σ).inner x X Z * (S.metric σ).inner x Y W
                  - (S.metric σ).inner x Y Z * (S.metric σ).inner x X W) :=
    funext fun σ => DifferentialGeometry.Geometry.Metric.Family.rm04_eq_kulkarni_of_finrank_three (I := I) S σ x hdim X Y Z W
  rw [hfield]
  have hg : ∀ P Q : TangentSpace I x,
      HasDerivWithinAt (fun σ : Real => (S.metric σ).inner x P Q)
        (-2 * S.ricciAt (t : Real) x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) P Q))
        D.carrier (t : Real) := by
    intro P Q
    have h := hS.equation t x P Q
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciAtFamily.toTensorField_apply] using h
  have hd :=
    ((((((hXZ.neg.mul (hg Y W)).add ((hYZ.mul (hg X W)))).add (hXW.mul (hg Y Z))).sub
      (hYW.mul (hg X Z))).add
      (((hSc.div_const 2).mul (((hg X Z).mul (hg Y W)).sub ((hg Y Z).mul (hg X W)))))))
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl) rfl).congr_deriv ?_
  simp only [Pi.neg_apply, Pi.mul_apply, Pi.sub_apply]
  ring

open DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem scalarDot_ortho
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (scalarLap : Real -> M -> Real)
    (hsc : ScalarEvolutionEquationOn (D := D) S.scalar scalarLap (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S))
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M)
    {basis : Module.Basis (Fin 3) Real (TangentSpace I x)}
    (horth : DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
      (I := I) (S.metric (t : Real)) x basis)
    (R : Fin 3 -> Fin 3 -> Real)
    (hRdef : forall i j : Fin 3,
      R i j = S.ricciAt (t : Real) x
        (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis i) (basis j))) :
    HasDerivWithinAt (fun s : Real => S.scalar s x)
      (scalarLap (t : Real) x + 2 * normSq R)
      D.carrier (t : Real) := by
  classical
  refine (hsc t x).congr_deriv ?_
  have hinv := DifferentialGeometry.Geometry.Curvature.orthonormal_invBasis3
    (I := I) (S.metric (t : Real)) basis horth
  have hnorm :
      ricciNormAt (I := I) (S.ricciAt (t : Real) x) basis =
        DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S (t : Real) x := by
    simpa [DifferentialGeometry.Geometry.Metric.Family.ricciNorm] using
      (ricciNorm_inner (I := I) (S.metric (t : Real))
        (S.ricciAt (t : Real) x) basis hinv)
  rw [← hnorm]
  have hcomp : forall i j : Fin 3,
      DifferentialGeometry.Geometry.Curvature.ricciCompAt (I := I) basis
          (S.ricciAt (t : Real) x) i j = R i j := by
    intro i j
    rw [DifferentialGeometry.Geometry.Curvature.ricciCompAt_apply, hRdef]
  unfold ricciNormAt normSq
  simp only [hcomp]

open DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem ricDot_ortho
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M (Fin 3))
    (frame : Fin 3 -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Fin 3 -> Fin 3 -> Real)
    (hlich : RicciLichnerowiczEquationInFrame (I := I) S D Rm04 gInv frame roughLapRic)
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M)
    (hginv : forall i j : Fin 3, gInv (t : Real) x i j = (if i = j then (1 : Real) else 0))
    (R : Real -> Fin 3 -> Fin 3 -> Real)
    (hRdef : forall (s : Real) (i j : Fin 3),
      R s i j = ricciCompInFrame (I := I) S frame s x i j)
    (hsym : forall i j : Fin 3, R (t : Real) i j = R (t : Real) j i)
    (hkn : forall i k j l : Fin 3,
      DifferentialGeometry.Geometry.Curvature.rm04Comp (I := I) (Rm04 (t : Real)) frame x i k j l
        = rm (R (t : Real)) i k j l)
    (i j : Fin 3) :
    HasDerivWithinAt (fun s : Real => R s i j)
      (roughLapRic (t : Real) x i j - 2 * Cc (R (t : Real)) i j - 2 * Rsq (R (t : Real)) i j)
      D.carrier (t : Real) := by
  classical
  have h := hlich t x i j
  have h' := h.congr (fun s _ => (hRdef s i j)) (hRdef (t : Real) i j)
  refine h'.congr_deriv ?_
  have hR' : forall (s : Real) (a b : Fin 3),
      S.ricciAt s x
          (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (frame a x) (frame b x))
        = R s a b := fun s a b => (hRdef s a b).symm
  unfold lichnerowiczRHSInFrame ricciLeftActionCompInFrame ricciRightActionCompInFrame
    ricciOneUpCompInFrame raisedRicciCompInFrame
    DifferentialGeometry.Geometry.Curvature.raisedRicciComponentsInFrame
    ricciTwoTensorField ricciCompInFrame Cc Rsq
  simp only [hginv, hkn, hR', Fin.sum_univ_three, Fin.isValue,
    Fin.reduceEq, reduceIte, ite_mul, mul_ite, one_mul, zero_mul, mul_zero, mul_one,
    add_zero, zero_add]
  simp only [hsym j 0, hsym j 1, hsym j 2, hsym 0 i, hsym 1 i, hsym 2 i]
  ring

open DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem ricDot_of_solution
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (x : M) (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
      (I := I) (S.metric (t : Real)) x basis)
    (R : Real → Fin 3 → Fin 3 → Real)
    (hR : ∀ (s : Real) (i j : Fin 3),
      R s i j = S.ricciAt s x
        (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis i) (basis j)))
    (i j : Fin 3) :
    HasDerivWithinAt (fun s : Real => R s i j)
      (DifferentialGeometry.Geometry.Operator.metricTraceFirstTwo0SAt
          (I := I) (S.metric (t : Real))
          (ricciNabla2WeakMaximumPrinciple (I := I) S (t : Real) x)
          (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis i) (basis j)) -
        2 * Cc (R (t : Real)) i j - 2 * Rsq (R (t : Real)) i j)
      D.carrier (t : Real) := by
  classical
  have hRic : ∀ a b : Fin 3,
      S.ricciAt (t : Real) x
          (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis a) (basis b)) =
        R (t : Real) a b := fun a b => (hR (t : Real) a b).symm
  have hRicSec : ∀ a b : Fin 3,
      S.ricci (t : Real) x
          (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis a) (basis b)) =
        R (t : Real) a b := by
    intro a b
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt] using hRic a b
  have horthf : ∀ a b : Fin 3,
      (S.metric (t : Real)).inner x (basis a) (basis b) =
        (if a = b then (1 : Real) else 0) := by
    intro a b
    simpa [DifferentialGeometry.Geometry.Curvature.delta3] using horth a b
  have htr : S.scalar (t : Real) x = sc (R (t : Real)) := by
    rw [DifferentialGeometry.Geometry.Metric.Family.scalar_eq_trace_orthonormal_basis (I := I) S (t : Real) x horth]
    unfold sc
    rw [hR (t : Real) 0 0, hR (t : Real) 1 1, hR (t : Real) 2 2]
  have hRm : ∀ a k b l : Fin 3,
      S.rm04 (t : Real) x
          (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
            (basis a) (basis k) (basis b) (basis l)) =
        rm (R (t : Real)) a k b l := by
    intro a k b l
    rw [DifferentialGeometry.Geometry.Metric.Family.rm04_eq_kulkarni_of_finrank_three (I := I) S (t : Real) x hdim, htr]
    simp only [horthf, hRic]
    unfold rm kd
    ring
  have hinv :
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (S.metric (t : Real)) x basis
        (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin 3)) :=
    by
      have hinv' :=
        DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal
          (I := I) (S.metric (t : Real)) basis horthf
      unfold DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric
      exact hinv'
  have hreact :
      ricciReactAt (I := I) S (t : Real) x
          (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis i) (basis j)) =
        -2 * Cc (R (t : Real)) i j - 2 * Rsq (R (t : Real)) i j := by
    rw [actualReact_comp (I := I) (M := M) S (t : Real) x basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin 3)) hinv i j]
    unfold DifferentialGeometry.Geometry.Curvature.rm04RicciContractionAt
      DifferentialGeometry.Geometry.Curvature.raised02CompAt
      DifferentialGeometry.Geometry.Curvature.ricciQuadraticAt
      DifferentialGeometry.Geometry.Curvature.raisedSecondCompAt Cc Rsq
    simp only [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric, hRm, hRicSec,
      Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, reduceIte,
      ite_mul, mul_ite, one_mul, zero_mul, mul_zero, mul_one, add_zero, zero_add]
  have hpair := ricciPairDeriv (I := I) S hS t x (basis i) (basis j)
  have hRfun : ∀ s : Real,
      R s i j = S.ricci s x
        (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis i) (basis j)) := by
    intro s
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt] using hR s i j
  have hpair' := hpair.congr (fun s _ => hRfun s) (hRfun (t : Real))
  refine hpair'.congr_deriv ?_
  rw [hreact]
  ring

open DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem rm04BaseEvolution_at
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M)
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (e : Fin 3 -> TangentSpace I x)
    (horth : forall i j : Fin 3,
      (S.metric (t : Real)).inner x (e i) (e j) = (if i = j then (1 : Real) else 0))
    (R : Real -> Fin 3 -> Fin 3 -> Real)
    (hR : forall (s : Real) (i j : Fin 3),
      R s i j = S.ricciAt s x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (e i) (e j)))
    (lap : Fin 3 -> Fin 3 -> Real) (lapS : Real)
    (hRicDot : forall i j : Fin 3, HasDerivWithinAt (fun s : Real => R s i j)
      (lap i j - 2 * Cc (R (t : Real)) i j - 2 * Rsq (R (t : Real)) i j)
      D.carrier (t : Real))
    (hScDot : HasDerivWithinAt (fun s : Real => S.scalar s x)
      (lapS + 2 * normSq (R (t : Real))) D.carrier (t : Real))
    (htr : S.scalar (t : Real) x = sc (R (t : Real)))
    (a b c d : Fin 3) :
    HasDerivWithinAt
      (fun s : Real => S.rm04 s x
        (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) (e a) (e b) (e c) (e d)))
      (-(lap a c) * kd b d + lap b c * kd a d + lap a d * kd b c - lap b d * kd a c
          + lapS / 2 * (kd a c * kd b d - kd b c * kd a d)
        - 2 * (Bt (R (t : Real)) a b c d - Bt (R (t : Real)) a b d c
            + Bt (R (t : Real)) a c b d - Bt (R (t : Real)) a d b c)
        - drift (R (t : Real)) a b c d)
      D.carrier (t : Real) := by
  classical
  have hsym : forall i j : Fin 3, R (t : Real) i j = R (t : Real) j i := by
    intro i j
    rw [hR, hR]
    exact DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt_symm (I := I) S (t : Real) x (e i) (e j)
  have horthk : forall i j : Fin 3,
      (S.metric (t : Real)).inner x (e i) (e j) = kd i j := horth
  have hXZ := (hRicDot a c).congr (fun s _ => (hR s a c).symm) ((hR (t : Real) a c).symm)
  have hYZ := (hRicDot b c).congr (fun s _ => (hR s b c).symm) ((hR (t : Real) b c).symm)
  have hXW := (hRicDot a d).congr (fun s _ => (hR s a d).symm) ((hR (t : Real) a d).symm)
  have hYW := (hRicDot b d).congr (fun s _ => (hR s b d).symm) ((hR (t : Real) b d).symm)
  have hbig :=
    solution_metricRm04_hasDerivWithinAt_eq_kulkarni_of_finrank_three (I := I) S hS t x hdim
      (e a) (e b) (e c) (e d) hXZ hYZ hXW hYW hScDot
  refine hbig.congr_deriv ?_
  have hmatch := DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.reaction_match hsym a b c d
  simp only [DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.kulkarniNomizuQuadratic, DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.QRic,
    DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.quadraticRicciScalar, DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.Gg,
    DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.Bsharp] at hmatch
  simp only [horthk, htr]
  simp only [show forall (s : Real) (i j : Fin 3),
      S.ricciAt s x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (e i) (e j))
        = R s i j from fun s i j => (hR s i j).symm]
  linear_combination hmatch

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem rmBaseDeriv_basis
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (x₀ : M)
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x₀))
    (V : Fin 3 -> Fin 3 -> Fin 3 -> Fin 3 -> Real)
    (hD : forall a b c d : Fin 3, HasDerivWithinAt
      (fun s : Real => S.rm04 s x₀
        (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
          (basis a) (basis b) (basis c) (basis d)))
      (V a b c d) D.carrier (t : Real))
    (m : Fin 4 -> DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E) :
    HasDerivWithinAt
      (fun s : Real => solutionCurvatureComponents (I := I) S x₀ s x₀ m)
      (∑ slots : Fin 4 -> Fin 3,
        V (slots 0) (slots 1) (slots 2) (slots 3) *
          ∏ a : Fin 4, basis.coord (slots a)
            (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x₀ (m a) x₀))
      D.carrier (t : Real) := by
  classical
  have hexp : (fun s : Real => solutionCurvatureComponents (I := I) S x₀ s x₀ m)
      = fun s : Real =>
        ∑ slots : Fin 4 -> Fin 3,
          S.rm04 s x₀
              (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
                (basis (slots 0)) (basis (slots 1)) (basis (slots 2)) (basis (slots 3))) *
            ∏ a : Fin 4, basis.coord (slots a)
              (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x₀ (m a) x₀) := by
    funext s
    rw [solutionCurvatureComponents_apply,
      DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0S_apply_eq_sum (I := I) basis (S.rm04 s x₀)
        (fun q => DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x₀ (m q) x₀)]
    refine Finset.sum_congr rfl fun slots _ => ?_
    have hvec :
        (fun a : Fin 4 => basis (slots a)) =
          DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
            (basis (slots 0)) (basis (slots 1)) (basis (slots 2)) (basis (slots 3)) := by
      funext q
      fin_cases q <;> rfl
    rw [DifferentialGeometry.Geometry.TensorField.Coordinates.component0S_apply, hvec]
  rw [hexp]
  refine HasDerivWithinAt.fun_sum ?_
  intro slots _
  exact (hD (slots 0) (slots 1) (slots 2) (slots 3)).mul_const _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem knTermRealizes
    [IsManifold I 2 M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real)
    (e : Fin (2 + 2) ≃ Fin (2 + 2)) :
    TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (2 + 2) (S.connection t)
      (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) e
        (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2) (q := 2)
          (S.ricci t) (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t))))
      (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
        (TensorNabla.Naturality.frontExtendEquiv e)
        (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv 2 2)
            (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2 + 1) (q := 2)
              (TensorNabla.Iterated.totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
                2 (S.connection t) (S.ricci t)
                (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
                  2 (S.connection t) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection_contMDiffLocally (I := I) S t) (S.ricci t)))
              (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)))
          + Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizRightEquiv 2 2)
            (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2) (q := 2 + 1)
              (S.ricci t) 0))) :=
  TensorNabla.Naturality.totalNabla0SRealizes_domDomCongr (I := I)
    (S.connection t) e _ _
    (TensorNabla.Tensor0S.Algebra.nabla0S_product_realizes (I := I) (S.connection t)
      (S.ricci t) (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)) _ 0
      (TensorNabla.Iterated.totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 (S.connection t) (S.ricci t) _)
      (MetricCompatibility.Tensor.zero_realizes_metric (I := I) (S.connection t)
        (S.metric t) (DifferentialGeometry.Geometry.Metric.Family.solution_isMetricCompatible (I := I) S t)))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem knScalRealizes
    [IsManifold I 2 M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real)
    (e : Fin (2 + 2) ≃ Fin (2 + 2)) :
    TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (2 + 2) (S.connection t)
      (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) e
        (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2) (q := 2)
          (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldSmulByFun (𝕜 := Real) (E := E) (H := H)
            (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s := 2)
            (S.scalar t) (scalarSmoothOfSolution (I := I) S t)
            (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)))
          (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t))))
      (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
        (TensorNabla.Naturality.frontExtendEquiv e)
        (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv 2 2)
            (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2 + 1) (q := 2)
              (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 1) (q := 2)
                (DifferentialGeometry.Geometry.Operator.duSec (I := I)
                  (S.scalar t) (scalarSmoothOfSolution (I := I) S t))
                (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)))
              (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)))
          + Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizRightEquiv 2 2)
            (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2) (q := 2 + 1)
              (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldSmulByFun (𝕜 := Real) (E := E) (H := H)
                (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s := 2)
                (S.scalar t) (scalarSmoothOfSolution (I := I) S t)
                (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)))
              0))) :=
  TensorNabla.Naturality.totalNabla0SRealizes_domDomCongr (I := I)
    (S.connection t) e _ _
    (TensorNabla.Tensor0S.Algebra.nabla0S_product_realizes (I := I) (S.connection t)
      _ (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)) _ 0
      (MetricCompatibility.Tensor.nabla_smul_metric (I := I) (M := M) (S.connection t)
        (S.metric t) (DifferentialGeometry.Geometry.Metric.Family.solution_isMetricCompatible (I := I) S t)
        (S.scalar t) (scalarSmoothOfSolution (I := I) S t)
        (DifferentialGeometry.Geometry.Operator.duSec (I := I)
          (S.scalar t) (scalarSmoothOfSolution (I := I) S t))
        (fun x v => by
          rw [DifferentialGeometry.Geometry.Operator.duSec_apply]
          exact DifferentialGeometry.Geometry.Operator.differential1FormFun_apply_eq_mvfderiv
            (I := I) (S.scalar t) x v))
      (MetricCompatibility.Tensor.zero_realizes_metric (I := I) (S.connection t)
        (S.metric t) (DifferentialGeometry.Geometry.Metric.Family.solution_isMetricCompatible (I := I) S t)))

section KnField

variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

noncomputable def knRicT
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real)
    (e : Fin (2 + 2) ≃ Fin (2 + 2)) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (2 + 2) :=
  Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) e
    (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2) (q := 2)
      (S.ricci t) (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)))

noncomputable def knScalT
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real)
    (e : Fin (2 + 2) ≃ Fin (2 + 2)) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (2 + 2) :=
  Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) e
    (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2) (q := 2)
      (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldSmulByFun (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s := 2)
        (S.scalar t) (scalarSmoothOfSolution (I := I) S t)
        (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)))
      (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)))

def knMiddleSlotSwap : Fin (2 + 2) ≃ Fin (2 + 2) := Equiv.swap 1 2
def knE2 : Fin (2 + 2) ≃ Fin (2 + 2) := (Equiv.swap (1 : Fin (2 + 2)) 2).trans
    (Equiv.swap 0 1)
def knE3 : Fin (2 + 2) ≃ Fin (2 + 2) := (Equiv.swap (2 : Fin (2 + 2)) 3).trans
    (Equiv.swap 1 3)
def knE4 : Fin (2 + 2) ≃ Fin (2 + 2) :=
  ((Equiv.swap (3 : Fin (2 + 2)) 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 0 1)

noncomputable def knField
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (2 + 2) :=
  ((-1 : Real) • knRicT (I := I) S t knMiddleSlotSwap + knRicT (I := I) S t knE2)
    + (knRicT (I := I) S t knE3 + (-1 : Real) • knRicT (I := I) S t knE4)
    + ((1 / 2 : Real) • knScalT (I := I) S t knMiddleSlotSwap
        + (-(1 / 2) : Real) • knScalT (I := I) S t knE2)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem knFieldRealizes
    [IsManifold I 2 M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    ∃ knField' : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (2 + 2 + 1),
      TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (2 + 2) (S.connection t) (knField (I := I) S t) knField' :=
  ⟨_, (((knTermRealizes (I := I) S t knMiddleSlotSwap).smul (-1 : Real)).add
        (knTermRealizes (I := I) S t knE2)).add
      (((knTermRealizes (I := I) S t knE3).add
          ((knTermRealizes (I := I) S t knE4).smul (-1 : Real)))) |>.add
      (((knScalRealizes (I := I) S t knMiddleSlotSwap).smul (1 / 2 : Real)).add
        ((knScalRealizes (I := I) S t knE2).smul (-(1 / 2) : Real)))⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem duNablaRealizes
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      1 (S.connection t)
      (DifferentialGeometry.Geometry.Operator.duSec (I := I)
        (S.scalar t) (scalarSmoothOfSolution (I := I) S t))
      (TensorNabla.Iterated.totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        1 (S.connection t)
        (DifferentialGeometry.Geometry.Operator.duSec (I := I)
          (S.scalar t) (scalarSmoothOfSolution (I := I) S t))
        (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
          1 (S.connection t) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection_contMDiffLocally (I := I) S t) _)) :=
  TensorNabla.Iterated.totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    1 (S.connection t) _ _

noncomputable def knRicD
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real)
    (e : Fin (2 + 2) ≃ Fin (2 + 2)) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (2 + 2 + 1) :=
  Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Naturality.frontExtendEquiv e)
    (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv 2 2)
        (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2 + 1) (q := 2)
          (TensorNabla.Iterated.totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            2 (S.connection t) (S.ricci t)
            (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
              2 (S.connection t) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection_contMDiffLocally (I := I) S t) (S.ricci t)))
          (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)))
      + Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizRightEquiv 2 2)
        (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2) (q := 2 + 1)
          (S.ricci t) 0))

noncomputable def knScalD
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real)
    (e : Fin (2 + 2) ≃ Fin (2 + 2)) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (2 + 2 + 1) :=
  Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Naturality.frontExtendEquiv e)
    (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv 2 2)
        (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2 + 1) (q := 2)
          (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 1) (q := 2)
            (DifferentialGeometry.Geometry.Operator.duSec (I := I)
              (S.scalar t) (scalarSmoothOfSolution (I := I) S t))
            (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)))
          (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)))
      + Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizRightEquiv 2 2)
        (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2) (q := 2 + 1)
          (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldSmulByFun (𝕜 := Real) (E := E) (H := H)
            (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s := 2)
            (S.scalar t) (scalarSmoothOfSolution (I := I) S t)
            (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)))
          0))

noncomputable def knFieldD
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (2 + 2 + 1) :=
  ((-1 : Real) • knRicD (I := I) S t knMiddleSlotSwap + knRicD (I := I) S t knE2)
    + (knRicD (I := I) S t knE3 + (-1 : Real) • knRicD (I := I) S t knE4)
    + ((1 / 2 : Real) • knScalD (I := I) S t knMiddleSlotSwap
        + (-(1 / 2) : Real) • knScalD (I := I) S t knE2)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem knTerm2Realizes
    [IsManifold I 2 M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real)
    (e : Fin (2 + 2) ≃ Fin (2 + 2)) :
    TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (2 + 2 + 1) (S.connection t)
      (knRicD (I := I) S t e)
      (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
        (TensorNabla.Naturality.frontExtendEquiv (TensorNabla.Naturality.frontExtendEquiv e))
        (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
            (TensorNabla.Naturality.frontExtendEquiv (TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv 2 2))
            (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv (2 + 1) 2)
                (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2 + 1 + 1) (q := 2)
                  (TensorNabla.Iterated.totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
                    (2 + 1) (S.connection t)
                    (TensorNabla.Iterated.totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
                      2 (S.connection t) (S.ricci t)
                      (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
                        2 (S.connection t) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection_contMDiffLocally (I := I) S t) (S.ricci t)))
                    (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
                      (2 + 1) (S.connection t) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection_contMDiffLocally (I := I) S t) _))
                  (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)))
              + Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizRightEquiv (2 + 1) 2)
                (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2 + 1) (q := 2 + 1)
                  (TensorNabla.Iterated.totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
                    2 (S.connection t) (S.ricci t)
                    (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
                      2 (S.connection t) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection_contMDiffLocally (I := I) S t) (S.ricci t)))
                  0))
          + Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
            (TensorNabla.Naturality.frontExtendEquiv (TensorNabla.Tensor0S.Algebra.leibnizRightEquiv 2 2))
            (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv 2 (2 + 1))
                (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2 + 1) (q := 2 + 1)
                  (TensorNabla.Iterated.totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
                    2 (S.connection t) (S.ricci t)
                    (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
                      2 (S.connection t) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection_contMDiffLocally (I := I) S t) (S.ricci t)))
                  0)
              + Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizRightEquiv 2 (2 + 1))
                (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2) (q := 2 + 1 + 1)
                  (S.ricci t) 0)))) :=
  TensorNabla.Naturality.totalNabla0SRealizes_domDomCongr (I := I)
    (S.connection t) (TensorNabla.Naturality.frontExtendEquiv e) _ _
    ((TensorNabla.Naturality.totalNabla0SRealizes_domDomCongr (I := I)
        (S.connection t) (TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv 2 2) _ _
        (TensorNabla.Tensor0S.Algebra.nabla0S_product_realizes (I := I) (S.connection t)
          _ (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)) _ 0
          (TensorNabla.Iterated.totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            (2 + 1) (S.connection t) _ _)
          (MetricCompatibility.Tensor.zero_realizes_metric (I := I) (S.connection t)
            (S.metric t) (DifferentialGeometry.Geometry.Metric.Family.solution_isMetricCompatible (I := I) S t)))).add
      (TensorNabla.Naturality.totalNabla0SRealizes_domDomCongr (I := I)
        (S.connection t) (TensorNabla.Tensor0S.Algebra.leibnizRightEquiv 2 2) _ _
        (TensorNabla.Tensor0S.Algebra.nabla0S_product_realizes (I := I) (S.connection t)
          (S.ricci t) 0 _ 0
          (TensorNabla.Iterated.totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            2 (S.connection t) (S.ricci t) _)
          (MetricCompatibility.Tensor.zero_realizes_nabla (I := I) (2 + 1) (S.connection t)))))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem knScal2Realizes
    [IsManifold I 2 M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real)
    (e : Fin (2 + 2) ≃ Fin (2 + 2)) :
    TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (2 + 2 + 1) (S.connection t)
      (knScalD (I := I) S t e)
      (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
        (TensorNabla.Naturality.frontExtendEquiv (TensorNabla.Naturality.frontExtendEquiv e))
        (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
            (TensorNabla.Naturality.frontExtendEquiv (TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv 2 2))
            (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv (2 + 1) 2)
                (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2 + 1 + 1) (q := 2)
                  (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv 1 2)
                      (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 1 + 1) (q := 2)
                        (TensorNabla.Iterated.totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
                          1 (S.connection t)
                          (DifferentialGeometry.Geometry.Operator.duSec (I := I)
                            (S.scalar t) (scalarSmoothOfSolution (I := I) S t))
                          (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
                            1 (S.connection t) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection_contMDiffLocally (I := I) S t) _))
                        (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)))
                    + Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizRightEquiv 1 2)
                      (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 1) (q := 2 + 1)
                        (DifferentialGeometry.Geometry.Operator.duSec (I := I)
                          (S.scalar t) (scalarSmoothOfSolution (I := I) S t))
                        0))
                  (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)))
              + Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizRightEquiv (2 + 1) 2)
                (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2 + 1) (q := 2 + 1)
                  (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 1) (q := 2)
                    (DifferentialGeometry.Geometry.Operator.duSec (I := I)
                      (S.scalar t) (scalarSmoothOfSolution (I := I) S t))
                    (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)))
                  0))
          + Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
            (TensorNabla.Naturality.frontExtendEquiv (TensorNabla.Tensor0S.Algebra.leibnizRightEquiv 2 2))
            (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv 2 (2 + 1))
                (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2 + 1) (q := 2 + 1)
                  (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 1) (q := 2)
                    (DifferentialGeometry.Geometry.Operator.duSec (I := I)
                      (S.scalar t) (scalarSmoothOfSolution (I := I) S t))
                    (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)))
                  0)
              + Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizRightEquiv 2 (2 + 1))
                (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2) (q := 2 + 1 + 1)
                  (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldSmulByFun (𝕜 := Real) (E := E) (H := H)
                    (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s := 2)
                    (S.scalar t) (scalarSmoothOfSolution (I := I) S t)
                    (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)))
                  0)))) :=
  TensorNabla.Naturality.totalNabla0SRealizes_domDomCongr (I := I)
    (S.connection t) (TensorNabla.Naturality.frontExtendEquiv e) _ _
    ((TensorNabla.Naturality.totalNabla0SRealizes_domDomCongr (I := I)
        (S.connection t) (TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv 2 2) _ _
        (TensorNabla.Tensor0S.Algebra.nabla0S_product_realizes (I := I) (S.connection t)
          _ (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)) _ 0
          (TensorNabla.Tensor0S.Algebra.nabla0S_product_realizes (I := I) (S.connection t)
            (DifferentialGeometry.Geometry.Operator.duSec (I := I)
              (S.scalar t) (scalarSmoothOfSolution (I := I) S t))
            (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)) _ 0
            (duNablaRealizes (I := I) S t)
            (MetricCompatibility.Tensor.zero_realizes_metric (I := I) (S.connection t)
              (S.metric t) (DifferentialGeometry.Geometry.Metric.Family.solution_isMetricCompatible (I := I) S t)))
          (MetricCompatibility.Tensor.zero_realizes_metric (I := I) (S.connection t)
            (S.metric t) (DifferentialGeometry.Geometry.Metric.Family.solution_isMetricCompatible (I := I) S t)))).add
      (TensorNabla.Naturality.totalNabla0SRealizes_domDomCongr (I := I)
        (S.connection t) (TensorNabla.Tensor0S.Algebra.leibnizRightEquiv 2 2) _ _
        (TensorNabla.Tensor0S.Algebra.nabla0S_product_realizes (I := I) (S.connection t)
          _ 0 _ 0
          (MetricCompatibility.Tensor.nabla_smul_metric (I := I) (M := M) (S.connection t)
            (S.metric t) (DifferentialGeometry.Geometry.Metric.Family.solution_isMetricCompatible (I := I) S t)
            (S.scalar t) (scalarSmoothOfSolution (I := I) S t)
            (DifferentialGeometry.Geometry.Operator.duSec (I := I)
              (S.scalar t) (scalarSmoothOfSolution (I := I) S t))
            (fun x v => by
              rw [DifferentialGeometry.Geometry.Operator.duSec_apply]
              exact
                DifferentialGeometry.Geometry.Operator.differential1FormFun_apply_eq_mvfderiv
                (I := I) (S.scalar t) x v))
          (MetricCompatibility.Tensor.zero_realizes_nabla (I := I) (2 + 1) (S.connection t)))))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem knField_eq_rm04
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real)
    (hdim : forall x : M, Module.finrank Real (TangentSpace I x) = 3) :
    knField (I := I) S t = S.rm04 t := by
  classical
  let _ := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    (s := 2 + 2)
  apply DFunLike.ext
  intro x
  apply DifferentialGeometry.Geometry.TensorField.tensor0SSpace_ext (I := I) (2 + 2) x
  intro v
  change DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (knField (I := I) S t x) v =
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (S.rm04 t x) v
  have hric : forall (w : Fin 2 -> TangentSpace I x) (a b : Fin 4),
      w 0 = v a -> w 1 = v b ->
      S.ricci t x w =
        S.ricciAt t x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (v a) (v b)) := by
    intro w a b h0 h1
    change S.ricci t x w = S.ricci t x
      (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (v a) (v b))
    congr 1
    funext j
    fin_cases j
    · simpa [DifferentialGeometry.Geometry.Curvature.vec2] using h0
    · simpa [DifferentialGeometry.Geometry.Curvature.vec2] using h1
  have hrm := DifferentialGeometry.Geometry.Metric.Family.rm04_apply_eq_kulkarni_of_finrank_three (I := I) S t x (hdim x) v
  change DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (S.rm04 t x) v = _ at hrm
  rw [hrm]
  have hricT (e : Fin (2 + 2) ≃ Fin (2 + 2)) :
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (knRicT (I := I) S t e x) v =
        S.ricci t x ((fun i => v (e i)) ∘ Fin.castAdd 2) *
          (S.metric t).inner x
            (((fun i => v (e i)) ∘ Fin.natAdd 2) 0)
            (((fun i => v (e i)) ∘ Fin.natAdd 2) 1) := by
    rw [knRicT, Tensor0SField.domDomCongr_apply]
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_domDomCongr, TensorNabla.Tensor0S.Algebra.tensor0SField_product_eval]
    simp only [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_eq]
    rw [MetricCompatibility.Tensor.metricTensorField_apply]
    rfl
  have hscalT (e : Fin (2 + 2) ≃ Fin (2 + 2)) :
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (knScalT (I := I) S t e x) v =
        S.scalar t x *
            (S.metric t).inner x
              (((fun i => v (e i)) ∘ Fin.castAdd 2) 0)
              (((fun i => v (e i)) ∘ Fin.castAdd 2) 1) *
          (S.metric t).inner x
            (((fun i => v (e i)) ∘ Fin.natAdd 2) 0)
            (((fun i => v (e i)) ∘ Fin.natAdd 2) 1) := by
    rw [knScalT, Tensor0SField.domDomCongr_apply]
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_domDomCongr, TensorNabla.Tensor0S.Algebra.tensor0SField_product_eval]
    simp only [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_eq]
    rw [DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SField_smulByFun_apply,
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.smul_apply, smul_eq_mul, MetricCompatibility.Tensor.metricTensorField_apply,
      MetricCompatibility.Tensor.metricTensorField_apply]
    rfl
  have hE1 : (fun i : Fin (2 + 2) => v (knMiddleSlotSwap i)) =
      DifferentialGeometry.Geometry.Curvature.vec4
        (v 0) (v 2) (v 1) (v 3) := by
    funext i
    fin_cases i <;>
      simp [knMiddleSlotSwap, DifferentialGeometry.Geometry.Curvature.vec4,
        Equiv.swap_apply_def]
  have hE2 : (fun i : Fin (2 + 2) => v (knE2 i)) =
      DifferentialGeometry.Geometry.Curvature.vec4
        (v 1) (v 2) (v 0) (v 3) := by
    funext i
    fin_cases i <;>
      simp [knE2, DifferentialGeometry.Geometry.Curvature.vec4,
        Equiv.swap_apply_def]
  have hE3 : (fun i : Fin (2 + 2) => v (knE3 i)) =
      DifferentialGeometry.Geometry.Curvature.vec4
        (v 0) (v 3) (v 1) (v 2) := by
    funext i
    fin_cases i <;>
      simp [knE3, DifferentialGeometry.Geometry.Curvature.vec4,
        Equiv.swap_apply_def]
  have hE4 : (fun i : Fin (2 + 2) => v (knE4 i)) =
      DifferentialGeometry.Geometry.Curvature.vec4
        (v 1) (v 3) (v 0) (v 2) := by
    funext i
    fin_cases i <;>
      simp [knE4, DifferentialGeometry.Geometry.Curvature.vec4,
        Equiv.swap_apply_def]
  unfold knField
  simp only [ContMDiffSection.coe_add, Pi.add_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_add,
    ContMDiffSection.coe_smul, Pi.smul_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_smul, smul_eq_mul]
  rw [hricT knMiddleSlotSwap, hricT knE2, hricT knE3, hricT knE4,
    hscalT knMiddleSlotSwap, hscalT knE2]
  rw [hric _ 0 2 (by simp [knMiddleSlotSwap, Equiv.swap_apply_def])
        (by simp [knMiddleSlotSwap, Equiv.swap_apply_def]),
      hric _ 1 2 (by simp [knE2, Equiv.swap_apply_def])
        (by simp [knE2, Equiv.swap_apply_def]),
      hric _ 0 3 (by simp [knE3, Equiv.swap_apply_def])
        (by simp [knE3, Equiv.swap_apply_def]),
      hric _ 1 3 (by simp [knE4, Equiv.swap_apply_def])
        (by simp [knE4, Equiv.swap_apply_def])]
  rw [hE1, hE2, hE3, hE4]
  simp [DifferentialGeometry.Geometry.Curvature.vec4]
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaRm04Kn
    [IsManifold I 2 M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real)
    (hdim : forall x : M, Module.finrank Real (TangentSpace I x) = 3) :
    TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (2 + 2) (S.connection t) (S.rm04 t) (knFieldD (I := I) S t) := by
  rw [← knField_eq_rm04 (I := I) S t hdim]
  exact (((knTermRealizes (I := I) S t knMiddleSlotSwap).smul (-1 : Real)).add
        (knTermRealizes (I := I) S t knE2)).add
      (((knTermRealizes (I := I) S t knE3).add
          ((knTermRealizes (I := I) S t knE4).smul (-1 : Real)))) |>.add
      (((knScalRealizes (I := I) S t knMiddleSlotSwap).smul (1 / 2 : Real)).add
        ((knScalRealizes (I := I) S t knE2).smul (-(1 / 2) : Real)))

noncomputable def rm04DerivsKn
    [IsManifold I 2 M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real)
    (hdim : forall x : M, Module.finrank Real (TangentSpace I x) = 3) :
    TensorNabla.Iterated.CanonicalSpatialDerivs0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (S.connection t) (S.rm04 t) :=
  ⟨knFieldD (I := I) S t, _,
    nablaRm04Kn (I := I) S t hdim,
    (((knTerm2Realizes (I := I) S t knMiddleSlotSwap).smul (-1 : Real)).add
        (knTerm2Realizes (I := I) S t knE2)).add
      (((knTerm2Realizes (I := I) S t knE3).add
          ((knTerm2Realizes (I := I) S t knE4).smul (-1 : Real)))) |>.add
      (((knScal2Realizes (I := I) S t knMiddleSlotSwap).smul (1 / 2 : Real)).add
        ((knScal2Realizes (I := I) S t knE2).smul (-(1 / 2) : Real)))⟩

omit [IsManifold I 1 M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem rm04Nab2Kn_eq
    [IsManifold I 1 M] [IsManifold I 2 M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real)
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3) :
    (rm04DerivsKn (I := I) S t hdim).nabla2A =
      DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 2 := by
  let P := rm04DerivsKn (I := I) S t hdim
  have hfirst : P.nablaA = DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 1 :=
    TensorNabla.Naturality.totalNabla0SRealizes_unique P.first
      (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_realizes (I := I) S t 0)
  have hsecond := P.second
  rw [hfirst] at hsecond
  exact TensorNabla.Naturality.totalNabla0SRealizes_unique hsecond
    (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_realizes (I := I) S t 1)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I 1 M]
    [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem traceRicWit
    [IsManifold I 1 M]
    (gm : SmoothRiemannianMetric I M)
    (e : Fin (2 + 2) ≃ Fin (2 + 2))
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (2 + 1 + 1))
    (B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (2 + 1))
    (C : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (gf : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2) :
    metricTraceFirstTwoField (I := I) (M := M) gm
        (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
          (TensorNabla.Naturality.frontExtendEquiv (TensorNabla.Naturality.frontExtendEquiv e))
          (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
              (TensorNabla.Naturality.frontExtendEquiv (TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv 2 2))
              (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv (2 + 1) 2)
                  (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2 + 1 + 1) (q := 2)
                    A gf)
                + Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizRightEquiv (2 + 1) 2)
                  (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2 + 1) (q := 2 + 1)
                    B 0))
            + Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
              (TensorNabla.Naturality.frontExtendEquiv (TensorNabla.Tensor0S.Algebra.leibnizRightEquiv 2 2))
              (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv 2 (2 + 1))
                  (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2 + 1) (q := 2 + 1)
                    B 0)
                + Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizRightEquiv 2 (2 + 1))
                  (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2) (q := 2 + 1 + 1)
                    C 0))))
      = Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) e
          (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2) (q := 2)
            (metricTraceFirstTwoField (I := I) (M := M) gm A) gf) := by
  rw [metricTraceFirstTwoField_domDomCongr_frontExtendEquiv]
  congr 1
  simp only [DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SField_product_zero, Tensor0SField.domDomCongr_zero,
    add_zero]
  rw [Tensor0SField.domDomCongr_id_of_valPres (∞ : WithTop ℕ∞)
      (TensorNabla.Naturality.frontExtendEquiv (TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv 2 2)) (by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · rw [TensorNabla.Naturality.frontExtendEquiv_succ]
      simp only [TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv, finCongr_apply, Fin.val_succ, Fin.val_cast])]
  simp only [TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv]
  rw [metricTraceFirstTwoField_product]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I 1 M]
    [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem traceScalWit
    [IsManifold I 1 M]
    (gm : SmoothRiemannianMetric I M)
    (e : Fin (2 + 2) ≃ Fin (2 + 2))
    (Hess : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (1 + 1))
    (D1 : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1)
    (Sg : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (gf : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2) :
    metricTraceFirstTwoField (I := I) (M := M) gm
        (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
          (TensorNabla.Naturality.frontExtendEquiv (TensorNabla.Naturality.frontExtendEquiv e))
          (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
              (TensorNabla.Naturality.frontExtendEquiv (TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv 2 2))
              (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv (2 + 1) 2)
                  (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2 + 1 + 1) (q := 2)
                    (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv 1 2)
                        (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 1 + 1) (q := 2)
                          Hess gf)
                      + Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizRightEquiv 1 2)
                        (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 1) (q := 2 + 1)
                          D1 0))
                    gf)
                + Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizRightEquiv (2 + 1) 2)
                  (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2 + 1) (q := 2 + 1)
                    (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 1) (q := 2)
                      D1 gf)
                    0))
            + Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
              (TensorNabla.Naturality.frontExtendEquiv (TensorNabla.Tensor0S.Algebra.leibnizRightEquiv 2 2))
              (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv 2 (2 + 1))
                  (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2 + 1) (q := 2 + 1)
                    (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 1) (q := 2)
                      D1 gf)
                    0)
                + Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (TensorNabla.Tensor0S.Algebra.leibnizRightEquiv 2 (2 + 1))
                  (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2) (q := 2 + 1 + 1)
                    Sg 0))))
      = Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) e
          (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2) (q := 2)
            (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 0) (q := 2)
              (metricTraceFirstTwoField (I := I) (M := M) gm Hess) gf)
            gf) := by
  rw [metricTraceFirstTwoField_domDomCongr_frontExtendEquiv]
  congr 1
  simp only [DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SField_product_zero, Tensor0SField.domDomCongr_zero,
    add_zero]
  rw [Tensor0SField.domDomCongr_id_of_valPres (∞ : WithTop ℕ∞)
      (TensorNabla.Naturality.frontExtendEquiv (TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv 2 2)) (by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · rw [TensorNabla.Naturality.frontExtendEquiv_succ]
      simp only [TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv, finCongr_apply, Fin.val_succ, Fin.val_cast])]
  simp only [TensorNabla.Tensor0S.Algebra.leibnizLeftEquiv]
  rw [metricTraceFirstTwoField_product, metricTraceFirstTwoField_product]

noncomputable def knRicLapT
    [IsManifold I 2 M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real)
    (e : Fin (2 + 2) ≃ Fin (2 + 2)) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (2 + 2) :=
  Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) e
    (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2) (q := 2)
      (metricTraceFirstTwoField (I := I) (M := M) (S.metric t)
        (TensorNabla.Iterated.totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          (2 + 1) (S.connection t)
          (TensorNabla.Iterated.totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            2 (S.connection t) (S.ricci t)
            (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
              2 (S.connection t) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection_contMDiffLocally (I := I) S t) (S.ricci t)))
          (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
            (2 + 1) (S.connection t) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection_contMDiffLocally (I := I) S t) _)))
      (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)))

noncomputable def knScalLapT
    [IsManifold I 2 M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real)
    (e : Fin (2 + 2) ≃ Fin (2 + 2)) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (2 + 2) :=
  Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) e
    (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 2) (q := 2)
      (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) (s := 0) (q := 2)
        (metricTraceFirstTwoField (I := I) (M := M) (S.metric t)
          (TensorNabla.Iterated.totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            1 (S.connection t)
            (DifferentialGeometry.Geometry.Operator.duSec (I := I)
              (S.scalar t) (scalarSmoothOfSolution (I := I) S t))
            (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
              1 (S.connection t) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection_contMDiffLocally (I := I) S t) _)))
        (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)))
      (MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)))

noncomputable def lapRm04Kn
    [IsManifold I 2 M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (2 + 2) :=
  ((-1 : Real) • knRicLapT (I := I) S t knMiddleSlotSwap + knRicLapT (I := I) S t knE2)
    + (knRicLapT (I := I) S t knE3 + (-1 : Real) • knRicLapT (I := I) S t knE4)
    + ((1 / 2 : Real) • knScalLapT (I := I) S t knMiddleSlotSwap
        + (-(1 / 2) : Real) • knScalLapT (I := I) S t knE2)

omit [IsManifold I 1 M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem lapRm04Kn_apply
    [IsManifold I 1 M] [IsManifold I 2 M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (x : M)
    (v : Fin 4 → TangentSpace I x) :
    lapRm04Kn (I := I) S t x v =
      -metricTraceFirstTwo0SAt (I := I) (S.metric t)
          (ricciNabla2WeakMaximumPrinciple (I := I) S t x) (vec2 (I := I) (v 0) (v 2)) *
          (S.metric t).inner x (v 1) (v 3) +
        metricTraceFirstTwo0SAt (I := I) (S.metric t)
          (ricciNabla2WeakMaximumPrinciple (I := I) S t x) (vec2 (I := I) (v 1) (v 2)) *
          (S.metric t).inner x (v 0) (v 3) +
        metricTraceFirstTwo0SAt (I := I) (S.metric t)
          (ricciNabla2WeakMaximumPrinciple (I := I) S t x) (vec2 (I := I) (v 0) (v 3)) *
          (S.metric t).inner x (v 1) (v 2) -
        metricTraceFirstTwo0SAt (I := I) (S.metric t)
          (ricciNabla2WeakMaximumPrinciple (I := I) S t x) (vec2 (I := I) (v 1) (v 3)) *
          (S.metric t).inner x (v 0) (v 2) +
        metricTraceFirstTwo0SAt (I := I) (S.metric t)
            (scalarHessSec (I := I) S t x) Fin.elim0 / 2 *
          ((S.metric t).inner x (v 0) (v 2) *
              (S.metric t).inner x (v 1) (v 3) -
            (S.metric t).inner x (v 1) (v 2) *
              (S.metric t).inner x (v 0) (v 3)) := by
  classical
  have hadd (A B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (2 + 2)) :
      ((A + B) x) v = A x v + B x v := by
    rw [ContMDiffSection.coe_add, Pi.add_apply, add_apply]
  have hsmul (c : Real)
      (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (2 + 2)) :
      ((c • A) x) v = c * A x v := by
    rw [ContMDiffSection.coe_smul, Pi.smul_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.smul_apply,
      smul_eq_mul]
  have hricT (e : Fin (2 + 2) ≃ Fin (2 + 2)) :
      knRicLapT (I := I) S t e x v =
        metricTraceFirstTwo0SAt (I := I) (S.metric t)
            (ricciNabla2WeakMaximumPrinciple (I := I) S t x)
            ((fun i => v (e i)) ∘ Fin.castAdd 2) *
          (S.metric t).inner x
            (((fun i => v (e i)) ∘ Fin.natAdd 2) 0)
            (((fun i => v (e i)) ∘ Fin.natAdd 2) 1) := by
    rw [knRicLapT, Tensor0SField.domDomCongr_apply]
    change DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.domDomCongr _ e) v = _
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_domDomCongr, TensorNabla.Tensor0S.Algebra.tensor0SField_product_eval]
    simp only [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_eq]
    rw [
      metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
      MetricCompatibility.Tensor.metricTensorField_apply]
    rfl
  have hscalT (e : Fin (2 + 2) ≃ Fin (2 + 2)) :
      knScalLapT (I := I) S t e x v =
        metricTraceFirstTwo0SAt (I := I) (S.metric t)
            (scalarHessSec (I := I) S t x) Fin.elim0 *
          (S.metric t).inner x
            (((fun i => v (e i)) ∘ Fin.castAdd 2) 0)
            (((fun i => v (e i)) ∘ Fin.castAdd 2) 1) *
          (S.metric t).inner x
            (((fun i => v (e i)) ∘ Fin.natAdd 2) 0)
            (((fun i => v (e i)) ∘ Fin.natAdd 2) 1) := by
    let rawHess : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 2 :=
      TensorNabla.Iterated.totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        1 (S.connection t)
        (duSec (I := I) (S.scalar t) (scalarSmoothOfSolution (I := I) S t))
        (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
          1 (S.connection t) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection_contMDiffLocally (I := I) S t) _)
    have hHess : rawHess = scalarHessSec (I := I) S t := by
      simp only [rawHess, scalarHessSec, hessianSec]
    rw [knScalLapT, Tensor0SField.domDomCongr_apply]
    change DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.domDomCongr _ e) v = _
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_domDomCongr, TensorNabla.Tensor0S.Algebra.tensor0SField_product_eval,
      TensorNabla.Tensor0S.Algebra.tensor0SField_product_eval]
    simp only [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_eq]
    have hzero :
        (((v ∘ e) ∘ Fin.castAdd 2) ∘ Fin.castAdd 2) =
          (Fin.elim0 : Fin 0 → TangentSpace I x) := Subsingleton.elim _ _
    rw [hzero]
    change ((metricTraceFirstTwoField (I := I) (M := M)
          (S.metric t) rawHess) x) Fin.elim0 *
        ((MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)) x) _ *
        ((MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t)) x) _ = _
    rw [hHess, metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
      MetricCompatibility.Tensor.metricTensorField_apply, MetricCompatibility.Tensor.metricTensorField_apply]
    rfl
  have hE1 : (fun i : Fin (2 + 2) => v (knMiddleSlotSwap i)) =
      vec4 (I := I) (v 0) (v 2) (v 1) (v 3) := by
    funext i
    fin_cases i <;> rfl
  have hE2 : (fun i : Fin (2 + 2) => v (knE2 i)) =
      vec4 (I := I) (v 1) (v 2) (v 0) (v 3) := by
    funext i
    fin_cases i <;> rfl
  have hE3 : (fun i : Fin (2 + 2) => v (knE3 i)) =
      vec4 (I := I) (v 0) (v 3) (v 1) (v 2) := by
    funext i
    fin_cases i <;> rfl
  have hE4 : (fun i : Fin (2 + 2) => v (knE4 i)) =
      vec4 (I := I) (v 1) (v 3) (v 0) (v 2) := by
    funext i
    fin_cases i <;> rfl
  have hT1 : vec4 (I := I) (v 0) (v 2) (v 1) (v 3) ∘ Fin.castAdd 2 =
      vec2 (I := I) (v 0) (v 2) := by
    funext i
    fin_cases i <;> rfl
  have hT2 : vec4 (I := I) (v 1) (v 2) (v 0) (v 3) ∘ Fin.castAdd 2 =
      vec2 (I := I) (v 1) (v 2) := by
    funext i
    fin_cases i <;> rfl
  have hT3 : vec4 (I := I) (v 0) (v 3) (v 1) (v 2) ∘ Fin.castAdd 2 =
      vec2 (I := I) (v 0) (v 3) := by
    funext i
    fin_cases i <;> rfl
  have hT4 : vec4 (I := I) (v 1) (v 3) (v 0) (v 2) ∘ Fin.castAdd 2 =
      vec2 (I := I) (v 1) (v 3) := by
    funext i
    fin_cases i <;> rfl
  unfold lapRm04Kn
  repeat rw [hadd]
  repeat rw [hsmul]
  rw [hricT knMiddleSlotSwap, hricT knE2, hricT knE3, hricT knE4,
    hscalT knMiddleSlotSwap, hscalT knE2]
  rw [hE1, hE2, hE3, hE4]
  rw [hT1, hT2, hT3, hT4]
  have halgebra (A B C D a b c d h : Real) :
      ((-1) * (A * b) + B * d) + (C * c + (-1) * (D * a)) +
          ((1 / 2) * (h * a * b) + (-(1 / 2)) * (h * c * d)) =
        -A * b + B * d + C * c - D * a + h / 2 * (a * b - c * d) := by
    ring
  exact halgebra _ _ _ _ _ _ _ _ _

omit [IsManifold I 1 M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem traceRm04Kn
    [IsManifold I 1 M] [IsManifold I 2 M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real)
    (hdim : forall x : M, Module.finrank Real (TangentSpace I x) = 3) :
    metricTraceFirstTwoField (I := I) (M := M) (S.metric t)
        (rm04DerivsKn (I := I) S t hdim).nabla2A
      = lapRm04Kn (I := I) S t := by
  simp only [rm04DerivsKn]
  simp only [metricTraceFirstTwoField_add, metricTraceFirstTwoField_smul]
  rw [traceRicWit, traceRicWit, traceRicWit, traceRicWit, traceScalWit, traceScalWit]
  rfl

open DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra in
omit [IsManifold I 1 M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem roughRm04_comp
    [IsManifold I 1 M] [IsManifold I 2 M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real)
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : ∀ i j : Fin 3,
      (S.metric t).inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (I0 : Fin 4 → Fin 3) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent (I := I)
        (metricTrace0S2TensorInBasis (I := I) basis
          (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin 3))
          (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 2 x)) (fun i => basis i) I0 =
      -metricTraceFirstTwo0SAt (I := I) (S.metric t)
          (ricciNabla2WeakMaximumPrinciple (I := I) S t x)
          (vec2 (I := I) (basis (I0 0)) (basis (I0 2))) * kd (I0 1) (I0 3) +
        metricTraceFirstTwo0SAt (I := I) (S.metric t)
          (ricciNabla2WeakMaximumPrinciple (I := I) S t x)
          (vec2 (I := I) (basis (I0 1)) (basis (I0 2))) * kd (I0 0) (I0 3) +
        metricTraceFirstTwo0SAt (I := I) (S.metric t)
          (ricciNabla2WeakMaximumPrinciple (I := I) S t x)
          (vec2 (I := I) (basis (I0 0)) (basis (I0 3))) * kd (I0 1) (I0 2) -
        metricTraceFirstTwo0SAt (I := I) (S.metric t)
          (ricciNabla2WeakMaximumPrinciple (I := I) S t x)
          (vec2 (I := I) (basis (I0 1)) (basis (I0 3))) * kd (I0 0) (I0 2) +
        DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := I)
            (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t (S.scalar t) x / 2 *
          (kd (I0 0) (I0 2) * kd (I0 1) (I0 3) -
            kd (I0 1) (I0 2) * kd (I0 0) (I0 3)) := by
  classical
  let v : Fin 4 → TangentSpace I x := fun p => basis (I0 p)
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (S.metric t) x basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin 3)) := by
    have hinv' := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal
      (I := I) (S.metric t) basis horth
    unfold DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric
    exact hinv'
  have htrace :
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent (I := I)
          (metricTrace0S2TensorInBasis (I := I) basis
            (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin 3))
            (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 2 x)) (fun i => basis i) I0 =
        metricTraceFirstTwo0SAt (I := I) (S.metric t)
          (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 2 x) v := by
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent_apply, metricTrace0S2TensorInBasis_apply]
    exact metricTrace0S2InBasis_eq_metricTrace (I := I) (S.metric t)
      basis (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin 3)) hinv
      (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 2 x) v
  have hfield :
      metricTraceFirstTwoField (I := I) (M := M) (S.metric t)
          (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 2) =
        lapRm04Kn (I := I) S t := by
    rw [← rm04Nab2Kn_eq (I := I) S t hdim]
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using traceRm04Kn (I := I) S t hdim
  have hpoint := congrArg (fun A => A x v) hfield
  simp only [metricTraceFirstTwoField_apply,
    metricTraceFirstTwo0STensor_apply] at hpoint
  rw [htrace, hpoint, lapRm04Kn_apply (I := I) S t x v,
    scalarHessTrace_eq_lap (I := I) S t x]
  simp only [v, horth, kd]

end KnField

open DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem riemann_component_evolution_in_orthonormal_frame_of_solution
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (hdim : ∀ y : M, Module.finrank Real (TangentSpace I y) = 3) :
    ∀ (y : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I y))
      (_horth : ∀ i j : Fin 3,
        (S.metric (t : Real)).inner y (basis i) (basis j) =
          if i = j then (1 : Real) else 0)
      (I0 : Fin 4 → Fin 3),
      HasDerivWithinAt
        (fun r : Real => S.rm04 r y (fun p => basis (I0 p)))
        (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent (I := I)
            (metricTrace0S2TensorInBasis (I := I) basis
              (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin 3))
              (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) 2 y))
            (fun i => basis i) I0 +
          (-2 * (Bt (fun i j => S.ricciAt (t : Real) y
                    (vec2 (I := I) (basis i) (basis j)))
                  (I0 0) (I0 1) (I0 2) (I0 3) -
                Bt (fun i j => S.ricciAt (t : Real) y
                    (vec2 (I := I) (basis i) (basis j)))
                  (I0 0) (I0 1) (I0 3) (I0 2) +
                Bt (fun i j => S.ricciAt (t : Real) y
                    (vec2 (I := I) (basis i) (basis j)))
                  (I0 0) (I0 2) (I0 1) (I0 3) -
                Bt (fun i j => S.ricciAt (t : Real) y
                    (vec2 (I := I) (basis i) (basis j)))
                  (I0 0) (I0 3) (I0 1) (I0 2)) -
            drift (fun i j => S.ricciAt (t : Real) y
                (vec2 (I := I) (basis i) (basis j)))
              (I0 0) (I0 1) (I0 2) (I0 3)))
        D.carrier (t : Real) := by
  classical
  intro y basis horth I0
  let R : Real → Fin 3 → Fin 3 → Real := fun r i j =>
    S.ricciAt r y (vec2 (I := I) (basis i) (basis j))
  let lap : Fin 3 → Fin 3 → Real := fun i j =>
    metricTraceFirstTwo0SAt (I := I) (S.metric (t : Real))
      (ricciNabla2WeakMaximumPrinciple (I := I) S (t : Real) y)
      (vec2 (I := I) (basis i) (basis j))
  let scalarLap : Real → M → Real := fun r z =>
    DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := I)
      (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) r (S.scalar r) z
  let lapS : Real := scalarLap (t : Real) y
  have hRicDot : ∀ i j : Fin 3,
      HasDerivWithinAt (fun r : Real => R r i j)
        (lap i j - 2 * Cc (R (t : Real)) i j - 2 * Rsq (R (t : Real)) i j)
        D.carrier (t : Real) := by
    intro i j
    exact ricDot_of_solution (I := I) S hS t y (hdim y) basis horth R
      (fun _ _ _ => rfl) i j
  have hscalar : ScalarEvolutionEquationOn (D := D) S.scalar scalarLap
      (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) := by
    intro r z
    simpa [scalarLap, DifferentialGeometry.Geometry.Metric.Family.ricciNorm] using
      (scalarEvolution_of_isSolution (I := I) S hS (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S)
        (by intro _; rfl) (by intro _; rfl) r z)
  have hScDot : HasDerivWithinAt (fun r : Real => S.scalar r y)
      (lapS + 2 * normSq (R (t : Real))) D.carrier (t : Real) := by
    simpa [lapS] using scalarDot_ortho (I := I) S scalarLap hscalar t y horth
      (R (t : Real)) (fun _ _ => rfl)
  have htr : S.scalar (t : Real) y = sc (R (t : Real)) := by
    rw [DifferentialGeometry.Geometry.Metric.Family.scalar_eq_trace_orthonormal_basis (I := I) S (t : Real) y horth]
    simp [R, sc]
  have hbase := rm04BaseEvolution_at (I := I) S hS t y (hdim y)
    (fun i => basis i) horth R (fun _ _ _ => rfl) lap lapS hRicDot hScDot htr
    (I0 0) (I0 1) (I0 2) (I0 3)
  have hfun : ∀ r : Real,
      S.rm04 r y (fun p => basis (I0 p)) =
        S.rm04 r y
          (vec4 (I := I) (basis (I0 0)) (basis (I0 1))
            (basis (I0 2)) (basis (I0 3))) := by
    intro r
    congr 1
    funext p
    fin_cases p <;> rfl
  have hbase' := hbase.congr (fun r _ => hfun r) (hfun (t : Real))
  refine hbase'.congr_deriv ?_
  have hrough := roughRm04_comp (I := I) S (t : Real) hdim y basis horth I0
  dsimp only [lap, lapS, scalarLap, R]
  rw [hrough]
  ring

open DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem solutionCurvatureComponents_hasDerivWithinAt_of_lichnerowiczEquation
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (x₀ : M)
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (hdim : Module.finrank Real (TangentSpace I x₀) = 3)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x₀))
    (horthB : DifferentialGeometry.Geometry.Curvature.OrthonormalBasisAt
      (I := I) (S.metric (t : Real)) x₀ basis)
    (frame : Fin 3 -> (x : M) -> TangentSpace I x)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M (Fin 3))
    (hframe0 : forall i : Fin 3, frame i x₀ = basis i)
    (hginv : forall i j : Fin 3, gInv (t : Real) x₀ i j = (if i = j then (1 : Real) else 0))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (hsec : forall v : Fin 4 -> TangentSpace I x₀, Rm04 (t : Real) x₀ v = S.rm04 (t : Real) x₀
      v)
    (roughLapRic : Real -> M -> Fin 3 -> Fin 3 -> Real)
    (hlich : RicciLichnerowiczEquationInFrame (I := I) S D Rm04 gInv frame roughLapRic)
    (scalarLap : Real -> M -> Real)
    (hsc : ScalarEvolutionEquationOn (D := D) S.scalar scalarLap (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S))
    (R : Real -> Fin 3 -> Fin 3 -> Real)
    (hRdef : forall (s : Real) (i j : Fin 3),
      R s i j = ricciCompInFrame (I := I) S frame s x₀ i j)
    (m : Fin 4 -> DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E) :
    HasDerivWithinAt
      (fun s : Real => solutionCurvatureComponents (I := I) S x₀ s x₀ m)
      (∑ slots : Fin 4 -> Fin 3,
        (-(roughLapRic (t : Real) x₀ (slots 0) (slots 2)) * kd (slots 1) (slots 3)
            + roughLapRic (t : Real) x₀ (slots 1) (slots 2) * kd (slots 0) (slots 3)
            + roughLapRic (t : Real) x₀ (slots 0) (slots 3) * kd (slots 1) (slots 2)
            - roughLapRic (t : Real) x₀ (slots 1) (slots 3) * kd (slots 0) (slots 2)
            + scalarLap (t : Real) x₀ / 2 *
              (kd (slots 0) (slots 2) * kd (slots 1) (slots 3)
                - kd (slots 1) (slots 2) * kd (slots 0) (slots 3))
          - 2 * (Bt (R (t : Real)) (slots 0) (slots 1) (slots 2) (slots 3)
              - Bt (R (t : Real)) (slots 0) (slots 1) (slots 3) (slots 2)
              + Bt (R (t : Real)) (slots 0) (slots 2) (slots 1) (slots 3)
              - Bt (R (t : Real)) (slots 0) (slots 3) (slots 1) (slots 2))
          - drift (R (t : Real)) (slots 0) (slots 1) (slots 2) (slots 3)) *
          ∏ a : Fin 4, basis.coord (slots a)
            (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x₀ (m a) x₀))
      D.carrier (t : Real) := by
  classical
  have horthf : forall i j : Fin 3,
      (S.metric (t : Real)).inner x₀ (frame i x₀) (frame j x₀)
        = (if i = j then (1 : Real) else 0) := by
    intro i j
    rw [hframe0 i, hframe0 j]
    exact horthB i j
  have hsym : forall i j : Fin 3, R (t : Real) i j = R (t : Real) j i := by
    intro i j
    rw [hRdef, hRdef]
    exact DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt_symm (I := I) S (t : Real) x₀ (frame i x₀) (frame j x₀)
  have hRdefB : forall i j : Fin 3,
      R (t : Real) i j = S.ricciAt (t : Real) x₀
        (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis i) (basis j)) := by
    intro i j
    rw [hRdef]
    unfold ricciCompInFrame
    rw [hframe0 i, hframe0 j]
  have htr : S.scalar (t : Real) x₀ = sc (R (t : Real)) := by
    rw [DifferentialGeometry.Geometry.Metric.Family.scalar_eq_trace_orthonormal_basis (I := I) S (t : Real) x₀ horthB]
    unfold sc
    rw [hRdefB 0 0, hRdefB 1 1, hRdefB 2 2]
  have hkn : forall i k j l : Fin 3,
      DifferentialGeometry.Geometry.Curvature.rm04Comp (I := I) (Rm04 (t : Real)) frame x₀ i k j l
        = rm (R (t : Real)) i k j l :=
    DifferentialGeometry.Geometry.Metric.Family.rm04_comp_kn_ortho (I := I) S Rm04 frame (t : Real) x₀ hdim hsec horthf (R (t : Real))
      (fun a b => by rw [hRdef]; rfl) htr
  have hRicDot := fun i j : Fin 3 =>
    ricDot_ortho (I := I) S Rm04 gInv frame roughLapRic hlich t x₀ hginv R hRdef hsym hkn i j
  have hScDot :=
    scalarDot_ortho (I := I) S scalarLap hsc t x₀ horthB (R (t : Real)) hRdefB
  have hD := fun a b c d : Fin 3 =>
    rm04BaseEvolution_at (I := I) S hS t x₀ hdim (fun i => basis i)
      (fun i j => horthB i j) R
      (fun s i j => by rw [hRdef]; unfold ricciCompInFrame; rw [hframe0 i, hframe0 j])
      (fun i j => roughLapRic (t : Real) x₀ i j) (scalarLap (t : Real) x₀)
      hRicDot hScDot htr a b c d
  exact rmBaseDeriv_basis (I := I) S x₀ t basis _ hD m

section Dim3Bridges

open DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra

variable {N : Type*}

theorem uhlBt_eq_bt
    (gInv : MatrixComp N (Fin 3)) (Rm04c : FourComp N (Fin 3))
    (R : Fin 3 -> Fin 3 -> Real) (t : Real) (x : N)
    (horth : forall i j, gInv t x i j = (if i = j then (1 : Real) else 0))
    (hcomp : forall a b c d, Rm04c t x a b c d = rm R a b c d)
    (a b c d : Fin 3) :
    uhlenbeckBTensorInFrame gInv Rm04c t x a b c d = Bt R a b c d := by
  unfold uhlenbeckBTensorInFrame Bt
  simp only [horth, hcomp, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, reduceIte,
    one_mul, zero_mul, mul_zero, mul_one, add_zero, zero_add]

theorem uhlDrift_eq_drift
    (Rup : MatrixComp N (Fin 3)) (Rm04c : FourComp N (Fin 3))
    (R : Fin 3 -> Fin 3 -> Real) (t : Real) (x : N)
    (hup : forall i j, Rup t x i j = R i j)
    (hcomp : forall a b c d, Rm04c t x a b c d = rm R a b c d)
    (i j k l : Fin 3) :
    riemann04RicciDriftInFrame Rup Rm04c t x i j k l = drift R i j k l := by
  unfold riemann04RicciDriftInFrame drift
  simp only [hup, hcomp, Fin.sum_univ_three]
  ring

end Dim3Bridges

end DifferentialGeometry.RicciFlow
