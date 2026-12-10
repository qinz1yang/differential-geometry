module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.Reaction.Hamilton
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Regularity
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Analysis.Parabolic.QuotientEvolution
public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Analysis.Parabolic.TraceFreeEvolution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.HeatEquation

@[expose] public section

open DifferentialGeometry.Geometry.Curvature.DimensionThree

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open scoped _root_.Manifold ContDiff BigOperators
open DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]

def scalarGradientNormSq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) :
    Real -> M -> Real :=
  fun t x =>
    (S.metric t).inner x
      (DifferentialGeometry.Geometry.Operator.Family.gradientAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t
        (S.scalar t) x)
      (DifferentialGeometry.Geometry.Operator.Family.gradientAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t
        (S.scalar t) x)

def traceFreeRicciNormLaplacian
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) :
    Real -> M -> Real :=
  fun t x =>
    DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t
      (fun y : M => traceFreeRicciNormSq S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) t y) x

noncomputable def ricciCovariantDerivativeSection
    [CompleteSpace E] [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 3 :=
  (CanonicalSpatialDerivs0S.ofSmoothConnection
    (E := E) (H := H) (I := I) (M := M)
    (S.connection t)
    (by
      simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, metricCov] using
        metricCov_smooth (I := I) (M := M) (S.metric t))
    (S.ricci t)).nablaA

noncomputable def ricciNormDifferentialSection
    [CompleteSpace E] [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1 :=
  DifferentialGeometry.Geometry.Operator.duSec (I := I)
    (fun y : M =>
      DifferentialGeometry.Geometry.Curvature.tensorNormSqAt (I := I) (S.metric t) y (S.ricci t y))
    (by
      exact DifferentialGeometry.Geometry.Curvature.smooth (I := I) (M := M)
        (S.metric t) (S.ricci t))

def ricciGradientCouplingNormSq
    [CompleteSpace E] [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) :
    Real -> M -> Real :=
  ricciGradCoupleSq (I := I)
    (fun t : Real => S.metric t) S.scalar
    (fun t y => S.ricci t y)
    (fun t y => ricciCovariantDerivativeSection (I := I) S t y)

omit [Module.Finite ℝ E] in
theorem pinch_quotient_evolution_of_solution_sections
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (epsilon : Real)
    (hsetup : PinchEvolutionOn (I := I) (D := D) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S)
      S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (DifferentialGeometry.Geometry.Metric.Family.ricciGradSq (I := I) S)
      (scalarGradientNormSq (I := I) S)
      (cubicQ S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (ricciCube (I := I) S))
      epsilon)
    (hscalar : forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
      x,
      0 < S.scalar (t : Real) x)
    (htfDiff : forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
      x,
      MDifferentiableAt I 𝓘(Real, Real)
        (traceFreeRicciNormSq S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (t : Real)) x)
    (hscalarDiff : forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime
      D) x,
      MDifferentiableAt I 𝓘(Real, Real) (S.scalar (t : Real)) x) :
    forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M),
      HasDerivWithinAt
        (fun s : Real =>
          DifferentialGeometry.Analysis.Parabolic.quotField (M := M)
            (traceFreeRicciNormSq S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S))
            S.scalar (1 : Real) (2 - epsilon) s x)
        (DifferentialGeometry.Analysis.Parabolic.quotLap (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S)
            (traceFreeRicciNormSq S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S))
            S.scalar (1 : Real) (2 - epsilon) (t : Real) x +
          pinchEvolutionRHS (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S)
            S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (scalarGradientNormSq (I := I) S)
            (ricciGradientCouplingNormSq (I := I) S)
            (cubicQ S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S)
              (ricciCube (I := I) S))
            epsilon (t : Real) x)
        D.carrier
        (t : Real) := by
  classical
  let Idx := DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E
  let basis :
      forall (_t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M),
        Module.Basis Idx Real (TangentSpace I x) :=
    fun _t x => DifferentialGeometry.Geometry.Coordinates.coordinateFrameAtToBasis (I := I) x
  let gInv :
      forall (_t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
        (_x : M),
        Idx -> Idx -> Real :=
    fun t x i j => coordInv (I := I) S x (t : Real) x i j
  refine pinch_quotient_evolution_of_tensor_sections (I := I) (Idx := Idx) (G := DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S)
    S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (DifferentialGeometry.Geometry.Metric.Family.ricciGradSq (I := I) S)
    (scalarGradientNormSq (I := I) S)
    (cubicQ S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (ricciCube (I := I) S))
    (fun t => S.ricci t) (fun t => ricciCovariantDerivativeSection (I := I) S t)
    (fun t => ricciNormDifferentialSection (I := I) S t)
    epsilon hsetup hscalar ?_ htfDiff hscalarDiff
    basis gInv ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro t x
    simp [scalarGradientNormSq, DifferentialGeometry.Geometry.Metric.Family.flowG]
  · intro t x
    simpa [basis, gInv, DifferentialGeometry.Geometry.Metric.Family.flowG] using coordInvReal (I := I) S x (t : Real)
  · intro t x
    simp [DifferentialGeometry.Geometry.Metric.Family.ricciGradSq, ricciCovariantDerivativeSection, DifferentialGeometry.Geometry.Metric.Family.flowG,
      CanonicalSpatialDerivs0S.ofSmoothConnection]
  · intro t x
    simp [DifferentialGeometry.Geometry.Metric.Family.ricciNorm, DifferentialGeometry.Geometry.Metric.Family.flowG]
  · intro t
    exact (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metricCompatible (t : Real)
  · intro t
    simpa [ricciCovariantDerivativeSection, DifferentialGeometry.Geometry.Metric.Family.flowG] using
      (CanonicalSpatialDerivs0S.ofSmoothConnection
        (E := E) (H := H) (I := I) (M := M)
        (S.connection (t : Real))
        (by
          simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, metricCov] using
            metricCov_smooth (I := I) (M := M)
              (S.metric (t : Real)))
        (S.ricci (t : Real))).first
  · intro t
    simpa [ricciNormDifferentialSection, DifferentialGeometry.Geometry.Metric.Family.flowG] using
      DifferentialGeometry.Geometry.Operator.duSec_realizes (I := I)
        (fun y : M =>
          DifferentialGeometry.Geometry.Curvature.tensorNormSqAt (I := I)
            ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric (t : Real)) y
            (S.ricci (t : Real) y))
        (by
          simpa [DifferentialGeometry.Geometry.Metric.Family.flowG] using
            DifferentialGeometry.Geometry.Curvature.smooth (I := I) (M := M)
              (S.metric (t : Real)) (S.ricci (t : Real)))
  · intro t y
    simp [DifferentialGeometry.Geometry.Metric.Family.ricciNorm, DifferentialGeometry.Geometry.Curvature.tensorNormSqAt,
      DifferentialGeometry.Geometry.Curvature.inner02, DifferentialGeometry.Geometry.Metric.Family.flowG]
  · intro t x
    have hf :
        ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
          (fun y : M =>
            DifferentialGeometry.Geometry.Curvature.tensorNormSqAt (I := I)
              ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric (t : Real)) y
              (S.ricci (t : Real) y)) := by
      simpa [DifferentialGeometry.Geometry.Metric.Family.flowG] using
        DifferentialGeometry.Geometry.Curvature.smooth (I := I) (M := M)
          (S.metric (t : Real)) (S.ricci (t : Real))
    exact hf.contMDiffAt.mdifferentiableAt (by simp)

omit [Module.Finite ℝ E] in
theorem trace_free_ricci_reaction_relation_of_smooth_solution
    [FiniteDimensional Real E]
    [CompleteSpace E] [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hdim : ∀ (_t : Real) (x : M),
      Module.finrank Real (TangentSpace I x) = 3) :
    TraceFreeRicciReactionRelation
      S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S)
      (traceFreeRicciNormSq S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S))
      (cubicQ S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (ricciCube (I := I) S))
      (DifferentialGeometry.Geometry.Metric.Family.ricciReact (I := I) S) := by
  classical
  intro t x hR
  rcases DifferentialGeometry.Geometry.Curvature.ricciEigen3 (I := I) (S.metric t)
      (S.ricciAt t x) (hdim t x) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt_symm (I := I) S t x) with
    ⟨basis, l1, l2, l3, horth, hdiag0⟩
  have hScalarTrace :
      DifferentialGeometry.Geometry.Curvature.ScalarRealizesRicciTraceAt (I := I) (S.scalar t x)
        (S.ricciAt t x) DifferentialGeometry.Geometry.Curvature.delta3 basis := by
    have htr := scalarRealizesRicciTraceAt_delta3 (I := I) (S.metric t)
      (S.ricciAt t x) horth
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar_apply] using htr
  have hscalar :
      S.scalar t x =
        DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 l1 l2 l3 :=
    scalar_eq_of_scalarRealizesRicciTraceAt_of_ricciDiagAt (I := I) hScalarTrace hdiag0
  have hdiag :
      DifferentialGeometry.Geometry.Curvature.RicciDiagAt (I := I) (S.ricciAt t x)
        (S.scalar t x) l1 l2 l3 basis := by
    exact ⟨hscalar, hdiag0.2⟩
  have hcube :
      ricciCube (I := I) S t x =
        DifferentialGeometry.Geometry.Curvature.ricciEigenTraceCube3 l1 l2 l3 :=
    ricciCubeInv_diag (I := I) (S.metric t) horth hdiag0
  have hrel := trace_free_ricci_reaction_relation_of_trace_data (I := I) (g := S.metric t)
    (Ric := S.ricciAt t x) (Rm04 := S.rm04 t x)
    (basis := basis) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.riemannFromRicci3DTraceDataAt (I := I) S horth) hdiag hcube hR
  have hinv :
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (S.metric t) x basis
        DifferentialGeometry.Geometry.Curvature.delta3 :=
    DifferentialGeometry.Geometry.Curvature.orthonormal_invBasis3 (I := I) (S.metric t) basis
      horth
  have hnorm :
      ricciNormAt (I := I) (S.ricciAt t x) basis =
        DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S t x := by
    simpa [DifferentialGeometry.Geometry.Metric.Family.ricciNorm] using
      (ricciNorm_inner (I := I) (S.metric t)
        (S.ricciAt t x) basis hinv)
  have hreact :
      reactAt (I := I) (S.ricciAt t x) (S.rm04 t x) basis =
        DifferentialGeometry.Geometry.Metric.Family.ricciReact (I := I) S t x := by
    simpa [] using
      (reactAt_eq_react (I := I) S horth)
  unfold traceFreeRicciNormSq traceFreeRicciNormSqOf traceFreeRicciNormSqAtOf
  simpa [traceFreeRicciNormSqAt, traceFreeRicciNormSqAtOf, cubicQ,
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar_apply, hnorm, hreact] using hrel

omit [Module.Finite ℝ E] in
theorem ricci_norm_heat_equation_and_laplacian_identity_of_smooth_solution
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (_hS : IsSmoothSolutionOn (I := I) (M := M) S D) :
    RicciNormHeatEquationOn
      (D := D) (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (DifferentialGeometry.Geometry.Metric.Family.ricciNormLap (I := I) S)
      (DifferentialGeometry.Geometry.Metric.Family.ricciGradSq (I := I) S) (DifferentialGeometry.Geometry.Metric.Family.ricciReact (I := I) S) ∧
    (∀ (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) x,
      traceFreeRicciNormLaplacian (I := I) S (t : Real) x =
        traceFreeRicciNormSqLaplacian S.scalar
          (fun t x =>
            DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t
              (S.scalar t) x)
      (scalarGradientNormSq (I := I) S) (DifferentialGeometry.Geometry.Metric.Family.ricciNormLap (I := I) S) (t : Real) x) := by
  refine ⟨ricciHeatSmooth (I := I) S _hS, ?_⟩
  intro t x
  have h := trace_free_ricci_norm_sq_laplacian_identity (I := I) S _hS (t : Real) (D.regular_subset t.2) x
  unfold traceFreeRicciNormLaplacian traceFreeRicciNormSqLaplacian
  unfold traceFreeRicciNormSq traceFreeRicciNormSqOf traceFreeRicciNormSqAtOf
  simpa [scalarCurvatureSqLaplacian, scalarGradientNormSq, DifferentialGeometry.Geometry.Metric.Family.ricciNormLap,
    DifferentialGeometry.Geometry.Metric.Family.flowG] using h

omit [Module.Finite ℝ E] in
theorem trace_free_ricci_norm_laplacian_eq
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSmoothSolutionOn (I := I) (M := M) S D) :
    ∀ (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) x,
      traceFreeRicciNormLaplacian (I := I) S (t : Real) x =
        traceFreeRicciNormSqLaplacian S.scalar
          (fun t x =>
            DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t
              (S.scalar t) x)
          (scalarGradientNormSq (I := I) S) (DifferentialGeometry.Geometry.Metric.Family.ricciNormLap (I := I) S) (t : Real) x :=
  (ricci_norm_heat_equation_and_laplacian_identity_of_smooth_solution (I := I) S hS).2

omit [Module.Finite ℝ E] in
theorem exists_trace_free_ricci_reaction_relation_of_smooth_solution
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (_hS : IsSmoothSolutionOn (I := I) (M := M) S D)
    (_hdim : ∀ (_t : Real) (x : M),
      Module.finrank Real (TangentSpace I x) = 3) :
    ∃ reaction : Real -> M -> Real,
      RicciNormHeatEquationOn
        (D := D) (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (DifferentialGeometry.Geometry.Metric.Family.ricciNormLap (I := I) S)
        (DifferentialGeometry.Geometry.Metric.Family.ricciGradSq (I := I) S) reaction ∧
      (∀ (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) x,
        traceFreeRicciNormLaplacian (I := I) S (t : Real) x =
          traceFreeRicciNormSqLaplacian S.scalar
            (fun t x =>
              DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t
                (S.scalar t) x)
            (scalarGradientNormSq (I := I) S) (DifferentialGeometry.Geometry.Metric.Family.ricciNormLap (I := I) S) (t : Real) x) ∧
      TraceFreeRicciReactionRelation
        S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S)
        (traceFreeRicciNormSq S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S))
        (cubicQ S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (ricciCube (I := I) S))
        reaction := by
  rcases ricci_norm_heat_equation_and_laplacian_identity_of_smooth_solution (I := I) S _hS with ⟨hRic, hLap⟩
  exact ⟨DifferentialGeometry.Geometry.Metric.Family.ricciReact (I := I) S, hRic, hLap, trace_free_ricci_reaction_relation_of_smooth_solution (I := I) S _hdim⟩

omit [Module.Finite ℝ E] in
theorem exists_trace_free_ricci_norm_sq_heat_equation
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (_hS : IsSmoothSolutionOn (I := I) (M := M) S D)
    (_hdim : ∀ (_t : Real) (x : M),
      Module.finrank Real (TangentSpace I x) = 3) :
    ∃ (ricciNormLap reaction : Real -> M -> Real),
      RicciNormHeatEquationOn
        (D := D) (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) ricciNormLap
        (DifferentialGeometry.Geometry.Metric.Family.ricciGradSq (I := I) S) reaction ∧
      (∀ (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) x,
        traceFreeRicciNormLaplacian (I := I) S (t : Real) x =
          traceFreeRicciNormSqLaplacian S.scalar
            (fun t x =>
              DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t
                (S.scalar t) x)
            (scalarGradientNormSq (I := I) S) ricciNormLap (t : Real) x) ∧
      TraceFreeRicciReactionRelation
        S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S)
        (traceFreeRicciNormSq S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S))
        (cubicQ S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (ricciCube (I := I) S))
        reaction := by
  rcases exists_trace_free_ricci_reaction_relation_of_smooth_solution (I := I) S _hS _hdim with ⟨reaction, hRic, hLap, hRel⟩
  exact ⟨DifferentialGeometry.Geometry.Metric.Family.ricciNormLap (I := I) S, reaction, hRic, hLap, hRel⟩

omit [Module.Finite ℝ E] in
private theorem exists_trace_free_ricci_heat_data_of_smooth_solution
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSmoothSolutionOn (I := I) (M := M) S D)
    (hdim : ∀ (_t : Real) (x : M),
      Module.finrank Real (TangentSpace I x) = 3) :
    ∃ (scalarLap ricciNormLap reaction : Real -> M -> Real),
      ScalarEvolutionEquationOn (D := D) S.scalar scalarLap
        (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) ∧
      RicciNormHeatEquationOn
        (D := D) (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) ricciNormLap
        (DifferentialGeometry.Geometry.Metric.Family.ricciGradSq (I := I) S) reaction ∧
      (∀ (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) x,
        traceFreeRicciNormLaplacian (I := I) S (t : Real) x =
          traceFreeRicciNormSqLaplacian S.scalar scalarLap
            (scalarGradientNormSq (I := I) S) ricciNormLap (t : Real) x) ∧
      TraceFreeRicciReactionRelation
        S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S)
        (traceFreeRicciNormSq S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S))
        (cubicQ S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (ricciCube (I := I) S))
        reaction := by
  let G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real :=
    DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S
  let scalarLap : Real -> M -> Real :=
    fun t x => DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := I) G t (S.scalar t) x
  have hmetric : ∀ t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
      G.metric (t : Real) = S.metric (t : Real) := by
    intro t
    rfl
  have hconnection : ∀ t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
      G.connection (t : Real) = S.connection (t : Real) := by
    intro t
    rfl
  have hscalar :
      ScalarEvolutionEquationOn (D := D) S.scalar scalarLap
        (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) := by
    unfold DifferentialGeometry.Geometry.Metric.Family.ricciNorm
    simpa [scalarLap, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S] using
      (scalar_evolution_of_smooth_solution
        (I := I) (M := M) S hS G hmetric hconnection)
  obtain ⟨ricciNormLap, reaction, hRic, hLap, hRel⟩ :=
    exists_trace_free_ricci_norm_sq_heat_equation (I := I) S hS hdim
  exact ⟨scalarLap, ricciNormLap, reaction, hscalar, hRic,
    by simpa [scalarLap, G] using hLap, hRel⟩

omit [Module.Finite ℝ E] in
theorem trace_free_ricci_norm_sq_heat_equation_of_smooth_solution
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSmoothSolutionOn (I := I) (M := M) S D)
    (hdim : ∀ (_t : Real) (x : M),
      Module.finrank Real (TangentSpace I x) = 3) :
    TraceFreeRicciNormSqHeatEquationOn
      (D := D)
      (traceFreeRicciNormSq S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S))
      (traceFreeRicciNormLaplacian (I := I) S)
      (DifferentialGeometry.Geometry.Metric.Family.ricciGradSq (I := I) S)
      (scalarGradientNormSq (I := I) S)
      S.scalar
      (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S)
      (cubicQ S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (ricciCube (I := I) S)) := by
  obtain ⟨scalarLap, ricciNormLap, reaction, hscalar, hRic, hLap, hRel⟩ :=
    exists_trace_free_ricci_heat_data_of_smooth_solution (I := I) S hS hdim
  intro t x hR
  have hcore :=
    DifferentialGeometry.Analysis.Parabolic.traceFreeRicciNormSq_heatEquation_of_reactionRelation
      (D := D)
      S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) ricciNormLap
      (scalarCurvatureSqLaplacian S.scalar scalarLap (scalarGradientNormSq (I := I) S))
      (traceFreeRicciNormSqLaplacian S.scalar scalarLap (scalarGradientNormSq (I := I) S) ricciNormLap)
      (DifferentialGeometry.Geometry.Metric.Family.ricciGradSq (I := I) S) (scalarGradientNormSq (I := I) S)
      (cubicQ S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (ricciCube (I := I) S)) reaction
      hRic
      (scalar_curvature_sq_heat_equation (D := D) S.scalar scalarLap
        (scalarGradientNormSq (I := I) S) (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) hscalar)
      (by intro t x; rfl)
      hRel t x hR
  simpa [traceFreeRicciNormSq, traceFreeRicciNormSqOf, traceFreeRicciNormSqAtOf, hLap t x]
    using hcore

omit [Module.Finite ℝ E] in
theorem trace_free_ricci_norm_sq_heat_equation_of_solution
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    [I.Boundaryless]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (hdim : forall (_t : Real) (x : M),
      Module.finrank Real (TangentSpace I x) = 3) :
    TraceFreeRicciNormSqHeatEquationOn
      (D := D)
      (traceFreeRicciNormSq S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S))
      (traceFreeRicciNormLaplacian (I := I) S)
      (DifferentialGeometry.Geometry.Metric.Family.ricciGradSq (I := I) S)
      (scalarGradientNormSq (I := I) S)
      S.scalar
      (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S)
      (cubicQ S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (ricciCube (I := I) S)) := by
  obtain ⟨scalarLap, ricciNormLap, reaction, hscalar, hRic, hLap, hRel⟩ :=
    exists_trace_free_ricci_heat_data_of_smooth_solution (I := I) S
      (smoothOfSolution (I := I) S hS) hdim
  intro t x hR
  have hcore :=
    DifferentialGeometry.Analysis.Parabolic.traceFreeRicciNormSq_heatEquation_of_reactionRelation
      (D := D)
      S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) ricciNormLap
      (scalarCurvatureSqLaplacian S.scalar scalarLap (scalarGradientNormSq (I := I) S))
      (traceFreeRicciNormSqLaplacian S.scalar scalarLap (scalarGradientNormSq (I := I) S) ricciNormLap)
      (DifferentialGeometry.Geometry.Metric.Family.ricciGradSq (I := I) S) (scalarGradientNormSq (I := I) S)
      (cubicQ S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (ricciCube (I := I) S)) reaction
      hRic
      (scalar_curvature_sq_heat_equation (D := D) S.scalar scalarLap
        (scalarGradientNormSq (I := I) S) (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) hscalar)
      (by intro t x; rfl)
      hRel t x hR
  simpa [traceFreeRicciNormSq, traceFreeRicciNormSqOf, traceFreeRicciNormSqAtOf, hLap t x]
    using hcore

omit [Module.Finite ℝ E] in
theorem trace_free_ricci_norm_sq_nonneg
    [FiniteDimensional Real E]
    [CompleteSpace E] [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hdim : forall (_t : Real) (x : M),
      Module.finrank Real (TangentSpace I x) = 3) :
    forall t x,
      0 <= traceFreeRicciNormSq S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) t x := by
  classical
  intro t x
  rcases DifferentialGeometry.Geometry.Curvature.ricciEigen3 (I := I) (S.metric t)
      (S.ricciAt t x) (hdim t x) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt_symm (I := I) S t x) with
    ⟨basis, l1, l2, l3, horth, hdiag⟩
  have hscalarTrace :=
    scalarRealizesRicciTraceAt_delta3 (I := I) (S.metric t) (S.ricciAt t x) horth
  have hscalar :
      S.scalar t x = DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 l1 l2 l3 := by
    calc
      S.scalar t x =
          DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := I) (S.metric t)
            (S.ricciAt t x) := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar_apply (I := I) S t x
      _ = DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := I) (S.metric t)
            (S.ricciAt t x) := by rfl
      _ = DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3 l1 l2 l3 := by
            exact scalar_eq_of_scalarRealizesRicciTraceAt_of_ricciDiagAt (I := I) hscalarTrace hdiag
  have hinv :
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (S.metric t) x basis
        DifferentialGeometry.Geometry.Curvature.delta3 :=
    DifferentialGeometry.Geometry.Curvature.orthonormal_invBasis3 (I := I) (S.metric t)
      basis horth
  have hnorm :
      DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S t x =
        ricciNormAt (I := I) (S.ricciAt t x) basis := by
    calc
      DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S t x =
          DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric t) x 2 (S.ricciAt t x) := by
            simp [DifferentialGeometry.Geometry.Metric.Family.ricciNorm, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt]
      _ = ricciNormAt (I := I) (S.ricciAt t x) basis := by
            exact (ricciNorm_inner (I := I) (S.metric t)
              (S.ricciAt t x) basis hinv).symm
  have htf :
      traceFreeRicciNormSq S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) t x =
        DifferentialGeometry.Geometry.Curvature.tracefreeRicciEigenNormSq3 l1 l2 l3 := by
    rw [traceFreeRicciNormSq, traceFreeRicciNormSqOf, traceFreeRicciNormSqAtOf,
      hscalar, hnorm, ricciNormAt_diag (I := I) hdiag]
    unfold DifferentialGeometry.Geometry.Curvature.tracefreeRicciEigenNormSq3
      DifferentialGeometry.Geometry.Curvature.ricciEigenPairwiseGapSq3
      DifferentialGeometry.Geometry.Curvature.ricciEigenNormSq3
        DifferentialGeometry.Geometry.Curvature.ricciEigenScalar3
    ring
  rw [htf]
  exact DifferentialGeometry.Geometry.Curvature.tracefreeRicciEigenNormSq3_nonneg l1 l2 l3

omit [Module.Finite ℝ E] in
theorem trace_free_ricci_norm_sq_mdifferentiable
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    [I.Boundaryless]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) :
    forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) x,
      MDifferentiableAt I 𝓘(Real, Real)
        (traceFreeRicciNormSq S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (t : Real)) x := by
  intro t x
  let hSmooth := smoothOfSolution (I := I) S hS
  have ht : (t : Real) ∈ D.carrier := D.regular_subset t.2
  unfold traceFreeRicciNormSq traceFreeRicciNormSqOf traceFreeRicciNormSqAtOf
  exact (hSmooth.ricciRegular.ricci_norm_space (t : Real) ht x).sub
    (hSmooth.scalarRegular.scalar_sq_div_space (t : Real) ht x)

omit [Module.Finite ℝ E] in
theorem gradient_trace_free_ricci_norm_sq
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    [I.Boundaryless]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) :
    forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) x,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
          ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric (t : Real))
          (traceFreeRicciNormSq S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (t : Real)) y) x := by
  intro t x
  let hSmooth := smoothOfSolution (I := I) S hS
  have ht : (t : Real) ∈ D.carrier := D.regular_subset t.2
  let f : M -> Real := DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S (t : Real)
  let h : M -> Real := fun y : M => S.scalar (t : Real) y ^ 2 / 3
  have hgrad_eq :
      (fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
          ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric (t : Real))
          (traceFreeRicciNormSq S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (t : Real)) y) =
        fun y : M =>
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
            ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric (t : Real)) f y -
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
            ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric (t : Real)) h y := by
    funext y
    unfold traceFreeRicciNormSq traceFreeRicciNormSqOf traceFreeRicciNormSqAtOf
    dsimp [f, h]
    exact DifferentialGeometry.Geometry.Operator.gradientFun_sub (I := I)
      ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric (t : Real))
      (hSmooth.ricciRegular.ricci_norm_space (t : Real) ht y)
      (hSmooth.scalarRegular.scalar_sq_div_space (t : Real) ht y)
  have hnormGrad : MDiffAt (T% fun y : M =>
      DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
        ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric (t : Real)) f y) x := by
    simpa [f, DifferentialGeometry.Geometry.Metric.Family.flowG, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using
      hSmooth.ricciRegular.ricci_norm_grad (t : Real) ht x
  have hthirdGrad : MDiffAt (T% fun y : M =>
      DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
        ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric (t : Real)) h y) x := by
    simpa [h, DifferentialGeometry.Geometry.Metric.Family.flowG, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using
      hSmooth.scalarRegular.scalar_sq_div_grad (t : Real) ht x
  have hcombined : MDiffAt (T% fun y : M =>
      DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
        ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric (t : Real)) f y -
      DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
        ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric (t : Real)) h y) x := by
    exact mdifferentiableAt_sub_section hnormGrad hthirdGrad
  have hsection_eq :
      (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
          ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric (t : Real))
          (traceFreeRicciNormSq S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (t : Real)) y) =
        (T% fun y : M =>
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
            ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric (t : Real)) f y -
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
            ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric (t : Real)) h y) := by
    funext y
    simpa using congrFun hgrad_eq y
  rw [hsection_eq]
  exact hcombined

omit [Module.Finite ℝ E] in
theorem gradient_scalar_rpow
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    [I.Boundaryless]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (epsilon : Real)
    (hscalar : forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
      x,
      0 < S.scalar (t : Real) x) :
    forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) y,
      MDiffAt (T% fun z : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
          ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric (t : Real))
          (fun w : M => S.scalar (t : Real) w ^ (-(2 - epsilon))) z) y := by
  intro t y
  let hSmooth := smoothOfSolution (I := I) S hS
  have ht : (t : Real) ∈ D.carrier := D.regular_subset t.2
  let p : Real := -(2 - epsilon)
  let f : M -> Real := S.scalar (t : Real)
  let coeff : M -> Real := fun z : M => p * f z ^ (p - 1)
  have hcoeff : MDifferentiableAt I 𝓘(Real, Real) coeff y := by
    have hp :
        MDifferentiableAt I 𝓘(Real, Real)
          (fun z : M => f z ^ (p - 1)) y :=
      DifferentialGeometry.Geometry.Operator.mdifferentiableAt_rpow (I := I) (p - 1)
        (hSmooth.scalarRegular.scalar_space (t : Real) ht y)
        (hscalar t y)
    dsimp [coeff, p]
    dsimp [p] at hp
    exact mdifferentiableAt_const.mul hp
  have hgrad_eq :
      (fun z : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
          ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric (t : Real))
          (fun w : M => S.scalar (t : Real) w ^ (-(2 - epsilon))) z) =
        coeff • fun z : M =>
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
            ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric (t : Real)) f z := by
    funext z
    simpa [p, f, coeff] using
      DifferentialGeometry.Geometry.Operator.gradientFun_rpow (I := I)
        ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric (t : Real))
        (p := p)
        (hSmooth.scalarRegular.scalar_space (t : Real) ht z)
        (hscalar t z)
  have hscalarGrad : MDiffAt (T% fun z : M =>
      DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
        ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric (t : Real)) f z) y := by
    simpa [f, DifferentialGeometry.Geometry.Metric.Family.flowG, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using
      hSmooth.scalarRegular.scalar_grad (t : Real) ht y
  have hsmul : MDiffAt (T% (coeff • fun z : M =>
      DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
        ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric (t : Real)) f z)) y := by
    exact hcoeff.smul_section hscalarGrad
  have hsection_eq :
      (T% fun z : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
          ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric (t : Real))
          (fun w : M => S.scalar (t : Real) w ^ (-(2 - epsilon))) z) =
        (T% (coeff • fun z : M =>
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
            ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric (t : Real)) f z)) := by
    funext z
    simpa using congrFun hgrad_eq z
  rw [hsection_eq]
  exact hsmul

omit [Module.Finite ℝ E] in
theorem pinch_quotient_evolution_of_solution_components
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [CompleteSpace E] [T2Space M]
    [I.Boundaryless]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (hdim : forall (_t : Real) (x : M),
      Module.finrank Real (TangentSpace I x) = 3)
    (epsilon : Real)
    (hscalar : forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
      x,
      0 < S.scalar (t : Real) x) :
    forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M),
      HasDerivWithinAt
        (fun s : Real =>
          DifferentialGeometry.Analysis.Parabolic.quotField (M := M)
            (traceFreeRicciNormSq S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S))
            S.scalar (1 : Real) (2 - epsilon) s x)
        (DifferentialGeometry.Analysis.Parabolic.quotLap (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S)
            (traceFreeRicciNormSq S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S))
            S.scalar (1 : Real) (2 - epsilon) (t : Real) x +
          pinchEvolutionRHS (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S)
            S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (scalarGradientNormSq (I := I) S)
            (ricciGradientCouplingNormSq (I := I) S)
            (cubicQ S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S)
              (ricciCube (I := I) S))
            epsilon (t : Real) x)
        D.carrier
        (t : Real) := by
  classical
  let scalarLap : Real -> M -> Real :=
    fun t x =>
      DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t
        (S.scalar t) x
  have hscalarHeat :
      ScalarEvolutionEquationOn (D := D) S.scalar scalarLap
        (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) := by
    intro t x
    have h := scalarEvolution_of_isSolution (I := I) S hS (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S)
      (by intro t; rfl) (by intro t; rfl) t x
    simpa [scalarLap, DifferentialGeometry.Geometry.Metric.Family.ricciNorm, DifferentialGeometry.Geometry.Metric.Family.flowG] using h
  have hSmooth := smoothOfSolution (I := I) S hS
  have htfDiff := trace_free_ricci_norm_sq_mdifferentiable (I := I) S hS
  have hscalarDiff :
      forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) x,
        MDifferentiableAt I 𝓘(Real, Real) (S.scalar (t : Real)) x := by
    intro t x
    exact hSmooth.scalarRegular.scalar_space (t : Real)
      (D.regular_subset t.2) x
  have hgradTf := gradient_trace_free_ricci_norm_sq (I := I) S hS
  have hgradScalar :
      forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) x,
        MDiffAt (T% fun y : M =>
          DifferentialGeometry.Geometry.Operator.gradientFun (I := I)
            ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S).metric (t : Real))
            (S.scalar (t : Real)) y) x := by
    intro t x
    exact hSmooth.scalarRegular.scalar_grad (t : Real)
      (D.regular_subset t.2) x
  have hgradScalarPow := gradient_scalar_rpow (I := I) S hS epsilon hscalar
  have hsetup : PinchEvolutionOn (I := I) (D := D) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S)
      S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (DifferentialGeometry.Geometry.Metric.Family.ricciGradSq (I := I) S)
      (scalarGradientNormSq (I := I) S)
      (cubicQ S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (ricciCube (I := I) S))
      epsilon := by
    refine pinch_quotient_evolution_of_heat_equations (I := I) (G := DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S)
      S.scalar scalarLap (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (traceFreeRicciNormLaplacian (I := I) S)
      (DifferentialGeometry.Geometry.Metric.Family.ricciGradSq (I := I) S) (scalarGradientNormSq (I := I) S)
      (cubicQ S.scalar (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) (ricciCube (I := I) S))
      epsilon (trace_free_ricci_norm_sq_heat_equation_of_solution (I := I) S hS hdim) hscalarHeat ?_ ?_
      htfDiff hscalarDiff hscalar hgradTf hgradScalar
      hgradScalarPow
    · intro t x
      rfl
    · intro t x
      rfl
  exact pinch_quotient_evolution_of_solution_sections (I := I) S epsilon hsetup hscalar htfDiff
    hscalarDiff

end DifferentialGeometry.RicciFlow
