module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.RegularityHypotheses

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Filter
open scoped _root_.Manifold ContDiff BigOperators _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

variable {Idx : Type} [Fintype Idx] [DecidableEq Idx]
variable {u : Set M}

omit [NeZero (Module.finrank ℝ E)] [Fintype Idx] [DecidableEq Idx] in
omit [SigmaCompactSpace M] in
theorem metricFrameComp_fixedBaseSwap_of_solution
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (a b : Idx)
    (hSmooth : ∀ t, t ∈ D.regular -> ∀ x : M, x ∈ u ->
      ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) 2
        (fun p : Real × M => (S.metric p.1).inner p.2 (frame a p.2) (frame b p.2))
        (t, x))
    (hFdiff : ∀ s, s ∈ D.carrier -> ∀ x : M, x ∈ u ->
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => (S.metric s).inner y (frame a y) (frame b y)) x)
    (hFtdiff : ∀ t, t ∈ D.regular -> ∀ x : M, x ∈ u ->
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => (-2 : Real) * ricciCompInFrame (I := I) S frame t y a b) x) :
    FixedBaseExtDerivTimeDerivativeOnRegular (I := I) D.carrier D.regular u
      (fun s y => (S.metric s).inner y (frame a y) (frame b y))
      (fun t y => (-2 : Real) * ricciCompInFrame (I := I) S frame t y a b) := by
  refine fixedBaseOnRegularity_of_timeDerivWithin (I := I)
    (D.regular_subset) (fun {t} ht => D.regular_mem_nhds ht)
    hSmooth hFdiff hFtdiff ?hTime
  intro t ht x
  have heq := hS.equation ⟨t, ht⟩ x (frame a x) (frame b x)
  simpa [ricciCompInFrame] using heq

omit [NeZero (Module.finrank ℝ E)] [Fintype Idx] [DecidableEq Idx] in
omit [SigmaCompactSpace M] in
theorem metricCovDerivDeriv_of_solution
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hSmooth : ∀ a b : Idx, ∀ t, t ∈ D.regular -> ∀ x : M, x ∈ u ->
      ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) 2
        (fun p : Real × M => (S.metric p.1).inner p.2 (frame a p.2) (frame b p.2))
        (t, x))
    (hFdiff : ∀ a b : Idx, ∀ s, s ∈ D.carrier -> ∀ x : M, x ∈ u ->
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => (S.metric s).inner y (frame a y) (frame b y)) x)
    (hFtdiff : ∀ a b : Idx, ∀ t, t ∈ D.regular -> ∀ x : M, x ∈ u ->
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => ricciCompInFrame (I := I) S frame t y a b) x) :
    MetricCovDerivDerivativeComponentsInFrameOnLocal (I := I) S D frame u
      (fun t x d a b => (-2 : Real) * ricciCovDerivCompInFrame (I := I) S frame t x d a b) := by
  intro t x hx d a b
  have h1 := (metricFrameComp_fixedBaseSwap_of_solution (I := I) S hS frame a b
    (hSmooth a b) (hFdiff a b)
    (fun t' ht' x' hx' => (mdifferentiableAt_const (c := (-2 : Real))).mul
      (hFtdiff a b t' ht' x' hx'))) (t : Real) t.2 x hx (frame d x)
  have h2 := hS.equation t x
    ((S.connection (t : Real) (frame a) x) (frame d x)) (frame b x)
  have h3 := hS.equation t x
    (frame a x) ((S.connection (t : Real) (frame b) x) (frame d x))
  have hcomb := (h1.sub h2).sub h3
  have hval :
      mvfderiv (I := I)
            (fun y : M => -2 * ricciCompInFrame (I := I) S frame (t : Real) y a b) x (frame d x) -
          (-2 : Real) * DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciAtFamily.toTensorField (I := I) S.ricciAt (t : Real) x
            ((S.connection (t : Real) (frame a) x) (frame d x)) (frame b x) -
          (-2 : Real) * DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciAtFamily.toTensorField (I := I) S.ricciAt (t : Real) x
            (frame a x) ((S.connection (t : Real) (frame b) x) (frame d x)) =
        (-2 : Real) * ricciCovDerivCompInFrame (I := I) S frame (t : Real) x d a b := by
    rw [mvfderiv_const_mul (I := I) (-2 : Real)
      (hFtdiff a b (t : Real) t.2 x hx)]
    simp only [ricciCovDerivCompInFrame, DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciAtFamily.toTensorField_apply,
      smul_apply, smul_eq_mul]
    ring
  change HasDerivWithinAt
      (fun s : Real => metricCovDerivCompInFrameAtBase (I := I) S frame (t : Real) s x d a b)
      ((-2 : Real) * ricciCovDerivCompInFrame (I := I) S frame (t : Real) x d a b)
      D.carrier (t : Real)
  exact hval ▸ hcomb

def connectionVariationDataOfSolution
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hSmooth : ∀ a b : Idx, ∀ t, t ∈ D.regular -> ∀ x : M, x ∈ u ->
      ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) 2
        (fun p : Real × M => (S.metric p.1).inner p.2 (frame a p.2) (frame b p.2)) (t, x))
    (hFdiff : ∀ a b : Idx, ∀ s, s ∈ D.carrier -> ∀ x : M, x ∈ u ->
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => (S.metric s).inner y (frame a y) (frame b y)) x)
    (hFtdiff : ∀ a b : Idx, ∀ t, t ∈ D.regular -> ∀ x : M, x ∈ u ->
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => ricciCompInFrame (I := I) S frame t y a b) x) :
    ConnectionVariationDataInFrameOn (I := I) S D frame u
      (fun t x d a b => ricciCovDerivCompInFrame (I := I) S frame t x d a b) where
  metricCovDerivDt := fun t x d a b => (-2 : Real) * ricciCovDerivCompInFrame (I := I) S frame t x d
                                         a b
  metricCovDerivDerivative :=
    metricCovDerivDeriv_of_solution (I := I) S hS frame hSmooth hFdiff hFtdiff
  metricCovDerivRicciFlow := fun _ _ _ _ _ => rfl

omit [DecidableEq Idx] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem christoffelEvolution_of_solution
    [DecidableEq Idx]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (gInvDt : Real -> M -> Idx -> Idx -> Real)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E 1 frame u) (hu : IsOpen u)
    (hmetricFrame : MetricFrameTimeRegularityInFrameOnLocal (I := I) S D gInv gInvDt frame u)
    (hSmooth : ∀ a b : Idx, ∀ t, t ∈ D.regular -> ∀ x : M, x ∈ u ->
      ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) 2
        (fun p : Real × M => (S.metric p.1).inner p.2 (frame a p.2) (frame b p.2)) (t, x))
    (hFdiff : ∀ a b : Idx, ∀ s, s ∈ D.carrier -> ∀ x : M, x ∈ u ->
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => (S.metric s).inner y (frame a y) (frame b y)) x)
    (hFtdiff : ∀ a b : Idx, ∀ t, t ∈ D.regular -> ∀ x : M, x ∈ u ->
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => ricciCompInFrame (I := I) S frame t y a b) x) :
    ChristoffelEvolutionEquationInFrameOn (I := I) S D gInv frame hframe
      (fun t x d a b => ricciCovDerivCompInFrame (I := I) S frame t x d a b) :=
  christoffel_evolution_of_connection_variation_data
    (I := I) S gInv gInvDt frame hframe hu
    (fun t x d a b => ricciCovDerivCompInFrame (I := I) S frame t x d a b)
    hmetricFrame
    (connectionVariationDataOfSolution (I := I) S hS frame hSmooth hFdiff hFtdiff)

end DifferentialGeometry.RicciFlow
