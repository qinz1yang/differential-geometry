module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Components
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

def ScalarEvolutionEquationOn
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (scalar scalarLap ricciNormSq : Real -> M -> Real) : Prop :=
  ∀ (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M),
    HasDerivWithinAt
      (fun s : Real => scalar s x)
      (scalarLap (t : Real) x + 2 * ricciNormSq (t : Real) x)
      D.carrier
      (t : Real)

def RicciNormTimeDerivativeComponentsOn
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (ricciNormSq roughLapInner reaction : Real -> M -> Real) : Prop :=
  ∀ (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M),
    HasDerivWithinAt
      (fun s : Real => ricciNormSq s x)
      (2 * roughLapInner (t : Real) x + 4 * reaction (t : Real) x)
      D.carrier
      (t : Real)

section RicciNormDerivative

variable {Idx : Type*} [Fintype Idx]

omit [SigmaCompactSpace M] [T2Space M] in
theorem ricciNormTimeDerivativeComponentsOn_of_ricciEvolution
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (roughLapInner reaction : Real -> M -> Real)
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S D gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame (I := I) S D Rm04 gInv frame roughLapRic)
    (h_simplify : RicciNormDerivativeSimplifiesInFrame
      (I := I) S D Rm04 gInv frame roughLapRic roughLapInner reaction) :
    RicciNormTimeDerivativeComponentsOn
      (D := D) (ricciNormSqInFrame (I := I) S gInv frame)
      roughLapInner reaction := by
  intro t x
  have hnorm :=
    ricciNormSqInFrame_hasDerivWithinAt
      (I := I) S Rm04 gInv frame roughLapRic h_inv h_ricci t x (by simp)
  simpa [h_simplify t x] using hnorm

omit [SigmaCompactSpace M] [T2Space M] in
theorem ricciNormTimeDerivativeComponentsOn_of_ricciEvolution_canonical
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S D gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame (I := I) S D Rm04 gInv frame roughLapRic)
    (hInvSym : forall t x i j, gInv t x i j = gInv t x j i)
    (hRicSym : forall t x i j,
      ricciCompInFrame (I := I) S frame t x i j =
        ricciCompInFrame (I := I) S frame t x j i) :
    RicciNormTimeDerivativeComponentsOn
      (D := D) (ricciNormSqInFrame (I := I) S gInv frame)
      (roughLapRicciInnerInFrame (I := I) S roughLapRic gInv frame)
      (ricciNormCurvatureReactionInFrame (I := I) S Rm04 gInv frame) :=
  ricciNormTimeDerivativeComponentsOn_of_ricciEvolution
    (I := I) S Rm04 gInv frame roughLapRic
    (roughLapRicciInnerInFrame (I := I) S roughLapRic gInv frame)
    (ricciNormCurvatureReactionInFrame (I := I) S Rm04 gInv frame)
    h_inv h_ricci
    (ricciNormDerivativeSimplifiesInFrame_canonical
      (I := I) S Rm04 gInv frame roughLapRic hInvSym hRicSym)

end RicciNormDerivative

def RicciNormLaplacianComponentsOn
    (ricciNormLap roughLapInner nablaRicNormSq : Real -> M -> Real) : Prop :=
  ∀ (t : Real) (x : M),
    ricciNormLap t x = 2 * roughLapInner t x + 2 * nablaRicNormSq t x

omit [SigmaCompactSpace M] [T2Space M] in
theorem ricciNormLaplacianComponentsOn_of_normSq_laplacian_expansion
    {Idx : Type*} [Fintype Idx]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (ricciNormLap : Real -> M -> Real)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (h_lap : DifferentialGeometry.Geometry.Curvature.RicciNormScalarLaplacianExpansionInFrame
      (I := I) (M := M) (Time := Real) ricciNormLap roughLapRic
      (ricciTwoTensorField (I := I) S) gInv frame nablaRic) :
    RicciNormLaplacianComponentsOn
      ricciNormLap
      (roughLapRicciInnerInFrame (I := I) S roughLapRic gInv frame)
      (nablaRicciNormSqInFrame (M := M) nablaRic gInv) := by
  have hrealized :=
    DifferentialGeometry.Geometry.Curvature.ricciNormLaplacianComponentsInFrame_of_normSq_laplacian_expansion
      (I := I) (M := M) (Time := Real) ricciNormLap roughLapRic
      (ricciTwoTensorField (I := I) S) gInv frame nablaRic h_lap
  intro t x
  simpa [roughLapRicciInnerInFrame, nablaRicciNormSqInFrame] using hrealized t x

noncomputable def coordInv
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x0 : M) :
    Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M
      (DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E) :=
  fun t x i j =>
    DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.inverseMetricFlatModelInChartComponent
      (I := I) (S.metric t) x0 i j (extChartAt I x0 x)

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] [IsManifold I 1 M] in
theorem coordInvReal
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x0 : M) (t : Real) :
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis
      (I := I) (M := M) (S.metric t) x0
      (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAtToBasis (I := I) x0)
      (fun i j => coordInv (I := I) S x0 t x0 i j) := by
  simpa [coordInv] using
    DifferentialGeometry.Geometry.Coordinates.MetricCompatibility.inverseMetricFlatModelInChart_metricInverseInBasis_center
      (I := I) (S.metric t) x0

noncomputable def coordRoughRic
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x0 : M)
    (nabla2Ric : Real -> M ->
      DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E -> Real) :
    Real -> M ->
      DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E -> Real :=
  fun t x i j =>
    ∑ a : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E,
      ∑ b : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E,
        coordInv (I := I) S x0 t x a b * nabla2Ric t x a b i j

noncomputable def coordNab2Ric
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x0 : M) :
    Real -> M ->
      DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E -> Real :=
  fun t x d a i j =>
    mvfderiv (I := I)
        (fun y : M =>
          nablaRicComp (I := I) S (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt
            (I := I) x0)
            t y a i j)
        x
        (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x0 d x) -
      (∑ p : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E,
        DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame
            (S.connection t)
            (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x0)
            (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I) x0)
            x d a p *
          nablaRicComp (I := I) S (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt
            (I := I) x0)
            t x p i j) -
      (∑ p : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E,
        DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame
            (S.connection t)
            (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x0)
            (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I) x0)
            x d i p *
          nablaRicComp (I := I) S (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt
            (I := I) x0)
            t x a p j) -
      (∑ p : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E,
        DifferentialGeometry.Geometry.Coordinates.Connection.christoffelSymbolInFrame
            (S.connection t)
            (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x0)
            (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I) x0)
            x d j p *
          nablaRicComp (I := I) S (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt
            (I := I) x0)
            t x a i p)

def RicciNormHeatEquationOn
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (ricciNormSq ricciNormLap nablaRicNormSq reaction : Real -> M -> Real) : Prop :=
  ∀ (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M),
    HasDerivWithinAt
      (fun s : Real => ricciNormSq s x)
      (ricciNormLap (t : Real) x +
        (-2 * nablaRicNormSq (t : Real) x + 4 * reaction (t : Real) x))
      D.carrier
      (t : Real)

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] in
theorem ricciNormHeatEquationOn_of_components
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (ricciNormSq ricciNormLap roughLapInner nablaRicNormSq reaction : Real -> M -> Real)
    (h_dt : RicciNormTimeDerivativeComponentsOn
      (D := D) ricciNormSq roughLapInner reaction)
    (h_lap : RicciNormLaplacianComponentsOn
      ricciNormLap roughLapInner nablaRicNormSq) :
    RicciNormHeatEquationOn
      (D := D) ricciNormSq ricciNormLap nablaRicNormSq reaction := by
  intro t x
  have hvalue :
      ricciNormLap (t : Real) x +
          (-2 * nablaRicNormSq (t : Real) x + 4 * reaction (t : Real) x) =
        2 * roughLapInner (t : Real) x + 4 * reaction (t : Real) x := by
    rw [h_lap (t : Real) x]
    ring
  rw [hvalue]
  exact h_dt t x

structure IsSmoothSolutionOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) : Prop where
  isSolution : IsSolutionOn (I := I) S D
  scalarContinuousOn : ScalarContinuousOn (I := I) (M := M) S D
  scalarRegular : CanonicalScalarRegularOn (I := I) (M := M) S D
  ricciRegular : CanonicalRicciRegularOn (I := I) (M := M) S D
  scalarEvolution : ∀
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real),
      (∀ t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
        G.metric (t : Real) = S.metric (t : Real)) ->
      (∀ t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
        G.connection (t : Real) = S.connection (t : Real)) ->
      ∀ (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M),
        HasDerivWithinAt
          (fun s : Real => S.scalar s x)
          (DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := I) G (t : Real)
              (S.scalar (t : Real)) x +
            2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric (t : Real)) x 2
              (S.ricci (t : Real) x))
          D.carrier
          (t : Real)
  invEvolution :
    ∀ x0 : M,
      InverseMetricEvolutionEquationInFrame
        (I := I) S D (coordInv (I := I) S x0)
        (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x0)
        (DifferentialGeometry.Geometry.Coordinates.coordinateFrameSet (I := I) x0)
  ricciEvolution :
    ∀ x0 : M, ∀ (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
      (i j : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E),
      HasDerivWithinAt
        (fun s : Real =>
          ricciCompInFrame (I := I) S
            (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x0) s x0 i j)
        (ricciEvolutionRHSInFrame
          (I := I) S S.rm04 (coordInv (I := I) S x0)
          (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x0)
          (coordRoughRic (I := I) S x0 (coordNab2Ric (I := I) S x0))
          (t : Real) x0 i j)
        D.carrier
        (t : Real)
  invSymm :
    ∀ x0 : M, ∀ t i j,
      coordInv (I := I) S x0 t x0 i j =
        coordInv (I := I) S x0 t x0 j i
  ricciSymm :
    ∀ x0 : M, ∀ t i j,
      ricciCompInFrame (I := I) S
          (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x0) t x0 i j =
        ricciCompInFrame (I := I) S
          (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x0) t x0 j i
  ricciLap :
    ∀ t x,
      DifferentialGeometry.Geometry.Metric.Family.ricciNormLap (I := I) S t x =
        2 *
            roughLapRicciInnerInFrame
              (I := I) S (coordRoughRic (I := I) S x (coordNab2Ric (I := I) S x))
              (coordInv (I := I) S x)
              (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x) t x +
          2 * DifferentialGeometry.Geometry.Metric.Family.ricciGradSq (I := I) S t x

section RicciNormAssembly

variable {Idx : Type*} [Fintype Idx]

omit [SigmaCompactSpace M] [T2Space M] in
theorem ricciNormHeatEquationOn_of_solution
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (ricciNormLap nablaRicNormSq : Real -> M -> Real)
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S D gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame (I := I) S D Rm04 gInv frame roughLapRic)
    (hInvSym : forall t x i j, gInv t x i j = gInv t x j i)
    (hRicSym : forall t x i j,
      ricciCompInFrame (I := I) S frame t x i j =
        ricciCompInFrame (I := I) S frame t x j i)
    (h_lap : RicciNormLaplacianComponentsOn
      ricciNormLap
      (roughLapRicciInnerInFrame (I := I) S roughLapRic gInv frame)
      nablaRicNormSq) :
    RicciNormHeatEquationOn
      (D := D) (ricciNormSqInFrame (I := I) S gInv frame)
      ricciNormLap nablaRicNormSq
      (ricciNormCurvatureReactionInFrame (I := I) S Rm04 gInv frame) := by
  exact
    ricciNormHeatEquationOn_of_components
      (D := D)
      (ricciNormSqInFrame (I := I) S gInv frame)
      ricciNormLap
      (roughLapRicciInnerInFrame (I := I) S roughLapRic gInv frame)
      nablaRicNormSq
      (ricciNormCurvatureReactionInFrame (I := I) S Rm04 gInv frame)
      (ricciNormTimeDerivativeComponentsOn_of_ricciEvolution_canonical
        (I := I) S Rm04 gInv frame roughLapRic
        h_inv h_ricci hInvSym hRicSym)
      h_lap

omit [SigmaCompactSpace M] [T2Space M] in
theorem ricciNormHeatEquationOn_of_solution_canonical_laplacian
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (ricciNormLap : Real -> M -> Real)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S D gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame (I := I) S D Rm04 gInv frame roughLapRic)
    (hInvSym : forall t x i j, gInv t x i j = gInv t x j i)
    (hRicSym : forall t x i j,
      ricciCompInFrame (I := I) S frame t x i j =
        ricciCompInFrame (I := I) S frame t x j i)
    (h_lap : DifferentialGeometry.Geometry.Curvature.RicciNormScalarLaplacianExpansionInFrame
      (I := I) (M := M) (Time := Real) ricciNormLap roughLapRic
      (ricciTwoTensorField (I := I) S) gInv frame nablaRic) :
    RicciNormHeatEquationOn
      (D := D) (ricciNormSqInFrame (I := I) S gInv frame)
      ricciNormLap (nablaRicciNormSqInFrame (M := M) nablaRic gInv)
      (ricciNormCurvatureReactionInFrame (I := I) S Rm04 gInv frame) := by
  exact
    ricciNormHeatEquationOn_of_solution
      (I := I) S Rm04 gInv frame roughLapRic ricciNormLap
      (nablaRicciNormSqInFrame (M := M) nablaRic gInv)
      h_inv h_ricci hInvSym hRicSym
      (ricciNormLaplacianComponentsOn_of_normSq_laplacian_expansion
        (I := I) S gInv frame roughLapRic ricciNormLap nablaRic h_lap)

omit [SigmaCompactSpace M] in
theorem ricci_heat_mc
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [DecidableEq Idx]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (ricciNormLap : Real -> M -> Real)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (basis : (x : M) -> Module.Basis Idx Real (TangentSpace I x))
    (X : (x : M) -> Idx -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (A : Real -> Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (roughA : Real -> (x : M) -> DifferentialGeometry.Geometry.Curvature.Tensor02At (I := I) x)
    (nablaA : Real -> Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 3)
    (nabla2A : Real -> Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 4)
    (du : Real -> Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 1)
    (normSecond : Real -> (y : M) ->
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 y)
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S D gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame (I := I) S D Rm04 gInv frame roughLapRic)
    (hInvSym : forall t x i j, gInv t x i j = gInv t x j i)
    (hRicSym : forall t x i j,
      ricciCompInFrame (I := I) S frame t x i j =
        ricciCompInFrame (I := I) S frame t x j i)
    (hframe : forall x i, basis x i = frame i x)
    (hinv : forall t x,
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (M := M) (S.metric t) x
        (basis x) (gInv t x))
    (hfields : forall x, DifferentialGeometry.Geometry.Operator.SmoothBasisFieldsAt (I := I)
      (basis x) (X x))
    (hlapTrace : forall t x,
      ricciNormLap t x =
        DifferentialGeometry.Geometry.Operator.metricTrace0S2InBasis (I := I) (basis x) (gInv t x)
          (normSecond t x) Fin.elim0)
    (hA : forall t,
      TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I)
        (M := M) 2 (S.connection t) (A t) (nablaA t))
    (h2 : forall t,
      TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I)
        (M := M) 3 (S.connection t) (nablaA t) (nabla2A t))
    (hdu : forall t,
      DifferentialGeometry.Geometry.Operator.DuFieldRealizes (I := I)
        (fun y : M => DifferentialGeometry.Geometry.Curvature.tensorNormSqAt (I := I) (S.metric t) y
          (A t y))
        (du t))
    (hHess : forall t x,
      DifferentialGeometry.Geometry.Operator.HessianRealizesNablaDuAt (I := I)
        (S.connection t) (du t)
        (normSecond t) x)
    (hrough : forall t x,
      DifferentialGeometry.Geometry.Operator.RoughLap0SRealizesMetricTraceInBasis (I := I)
        (basis x) (gInv t x) (s := 2) (roughA t x) (nabla2A t x))
    (hAComp : forall t x i j,
      A t x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (frame i x) (frame j x)) =
        ricciTwoTensorField (I := I) S t x (frame i x) (frame j x))
    (hroughComp : forall t x i j,
      roughA t x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (frame i x) (frame j x)) =
        roughLapRic t x i j)
    (hnablaComp : forall t x a i j,
      nablaA t x (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (frame a x) (frame i x)
        (frame j x)) =
        nablaRic t x a i j) :
    RicciNormHeatEquationOn
      (D := D) (ricciNormSqInFrame (I := I) S gInv frame)
      ricciNormLap (nablaRicciNormSqInFrame (M := M) nablaRic gInv)
      (ricciNormCurvatureReactionInFrame (I := I) S Rm04 gInv frame) := by
  let G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real :=
    { metric := S.metric
      connection := S.connection
      metricCompatible := by
        intro t
        simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection] using
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_isMetricCompatible
            (I := I) (S.metric t)) }
  exact
    ricciNormHeatEquationOn_of_solution_canonical_laplacian
      (I := I) S Rm04 gInv frame roughLapRic ricciNormLap nablaRic
      h_inv h_ricci hInvSym hRicSym
      (DifferentialGeometry.Geometry.Curvature.ricci_lap_mc (I := I) (Time := Real) G
        ricciNormLap roughLapRic (ricciTwoTensorField (I := I) S)
        gInv frame nablaRic basis X A roughA nablaA nabla2A du normSecond
        hframe hinv hfields hlapTrace hA h2 hdu hHess hrough
        hAComp hroughComp hnablaComp)

end RicciNormAssembly

end DifferentialGeometry.RicciFlow
