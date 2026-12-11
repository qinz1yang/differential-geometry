module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Connection.MetricCovariantDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction
public import DifferentialGeometry.Geometry.Curvature.Components.LocalFrame

public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

attribute [local instance] Fintype.ofFinite

open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [I.Boundaryless] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem tailFrameSpaceRegularity
    {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {u : Set M}
    {alpha t0 omega : Real} {hAlphaOmega : alpha < omega}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    (hS : IsSolutionOn (I := I) S (Analysis.TimeInterval.RealTimeInterval.closedOpen alpha omega hAlphaOmega))
    (hAlphaT0 : alpha < t0) (hT0Omega : t0 < omega)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u)
    (hu : IsOpen u) :
    MetricFrameSpacetimeRegularityInFrameOnLocal
      (I := I)
      S (Analysis.TimeInterval.RealTimeInterval.closedOpen t0 omega hT0Omega)
      (localFrameInv (E := E) (I := I)
        S frame hframe)
      (localFrameInvDt (E := E) (I := I)
        S (Analysis.TimeInterval.RealTimeInterval.closedOpen t0 omega hT0Omega) frame hframe)
      frame u := by
  let D' := Analysis.TimeInterval.RealTimeInterval.closedOpen t0 omega hT0Omega
  let S' := S
  have hS' : IsSolutionOn (I := I) S' D' := by
    simpa [S', D'] using isSolutionOn_tailRestrict (I := I) hS hAlphaT0 hT0Omega
  have htime :
      MetricFrameTimeRegularityInFrameOnLocal
        (I := I) S' D'
        (localFrameInv (E := E) (I := I) S' frame hframe)
        (localFrameInvDt (E := E) (I := I) S' D' frame hframe) frame u := by
    simpa [S', D'] using
      tailFrameTimeRegularity (I := I) hS hAlphaT0 hT0Omega frame hframe
  have hSmooth : forall a b : Idx, forall t, t ∈ D'.regular -> forall x : M, x ∈ u ->
      ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
        (modelWithCornersSelf Real Real) 2
        (fun p : Real × M =>
          (S'.metric p.1).inner p.2 (frame a p.2) (frame b p.2)) (t, x) := by
    intro a b t ht x hx
    have hcomp := hS'.smoothMetric.frameCompSmooth (Idx := Idx) frame hframe a b
    exact (hcomp.contMDiffAt ((D'.regular_isOpen.prod hu).mem_nhds ⟨ht, hx⟩)).of_le
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  have hFdiff : forall a b : Idx, forall s, s ∈ D'.carrier -> forall x : M, x ∈ u ->
      MDifferentiableAt I (modelWithCornersSelf Real Real)
        (fun y : M => (S'.metric s).inner y (frame a y) (frame b y)) x := by
    intro a b s hs x hx
    have hsOld : s ∈ (Analysis.TimeInterval.RealTimeInterval.closedOpen alpha omega hAlphaOmega).regular :=
      ⟨lt_of_lt_of_le hAlphaT0 hs.1, hs.2⟩
    have hslice :
        ContMDiffOn I ((modelWithCornersSelf Real Real).prod I) ∞
          (fun y : M => (s, y)) u :=
      (contMDiffOn_const (c := s)).prodMk contMDiffOn_id
    have hcomp :=
      (hS.smoothMetric.frameCompSmooth (Idx := Idx) frame hframe a b).comp hslice
        (fun y hy => ⟨hsOld, hy⟩)
    have hdiff := (hcomp.contMDiffAt (hu.mem_nhds hx)).mdifferentiableAt (by simp)
    simpa [Function.comp_def, S', DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using hdiff
  have hFtdiff : forall a b : Idx, forall t, t ∈ D'.regular -> forall x : M, x ∈ u ->
      MDifferentiableAt I (modelWithCornersSelf Real Real)
        (fun y : M => ricciCompInFrame (I := I) S' frame t y a b) x := by
    intro a b t _ht x hx
    simpa [ricciCompInFrame, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt] using
      DifferentialGeometry.Geometry.Curvature.ricciFrame_mdifferentiableAt (I := I) (g := S'.metric t) frame hframe hu hx a b
  have hspace : forall a b : Idx,
      FixedBaseExtDerivTimeDerivativeOnRegular (I := I) D'.carrier D'.regular u
        (fun s y => (S'.metric s).inner y (frame a y) (frame b y))
        (fun t y => (-2 : Real) * ricciCompInFrame (I := I) S' frame t y a b) := by
    intro a b
    exact metricFrameComp_fixedBaseSwap_of_solution (I := I) S' hS' frame a b
      (hSmooth a b) (hFdiff a b)
      (fun t ht x hx => (mdifferentiableAt_const (c := (-2 : Real))).mul
        (hFtdiff a b t ht x hx))
  have hmetricSmooth : forall i j : Idx,
      ContMDiffOn ((modelWithCornersSelf Real Real).prod I)
        (modelWithCornersSelf Real Real) ∞
        (fun p : Real × M => metricCompInFrame (I := I) S' frame p.1 p.2 i j)
        (D'.carrier ×ˢ u) := by
    intro i j
    have hsub : D'.carrier ×ˢ u ⊆
        (Analysis.TimeInterval.RealTimeInterval.closedOpen alpha omega hAlphaOmega).regular ×ˢ u := by
      intro p hp
      exact ⟨⟨lt_of_lt_of_le hAlphaT0 hp.1.1, hp.1.2⟩, hp.2⟩
    have hcomp :=
      (hS.smoothMetric.frameCompSmooth (Idx := Idx) frame hframe i j).mono hsub
    simpa [metricCompInFrame, S', D', DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using hcomp
  refine
    { toMetricFrameTimeRegularityInFrameOnLocal := htime
      frameMetricSpacetimeSmooth := hmetricSmooth
      frameMetricExtDerivTimeDerivative := ?_ }
  intro t x hx d a b
  have hderiv := hspace a b (t : Real) t.2 x hx (frame d x)
  have heq :
      mvfderiv (I := I)
          (fun y : M => (-2 : Real) * ricciCompInFrame (I := I) S' frame (t : Real) y a b)
          x (frame d x) =
        (-2 : Real) * mvfderiv (I := I)
          (fun y : M => ricciCompInFrame (I := I) S' frame (t : Real) y a b)
          x (frame d x) := by
    rw [mvfderiv_const_mul (I := I) (-2 : Real)
      (hFtdiff a b (t : Real) t.2 x hx)]
    rfl
  exact hderiv.congr_deriv heq

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem tailCoordFrameRegularity
    {alpha t0 omega : Real} {hAlphaOmega : alpha < omega}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    (hS : IsSolutionOn (I := I) S (Analysis.TimeInterval.RealTimeInterval.closedOpen alpha omega hAlphaOmega))
    (hAlphaT0 : alpha < t0) (hT0Omega : t0 < omega)
    (x₀ : M) :
    MetricFrameSpacetimeRegularityInFrameOnLocal
      (I := I)
      S (Analysis.TimeInterval.RealTimeInterval.closedOpen t0 omega hT0Omega)
      (coordInv (I := I)
        S x₀)
      (coordInvDt (I := I)
        S (Analysis.TimeInterval.RealTimeInterval.closedOpen t0 omega hT0Omega) x₀)
      (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x₀)
      (DifferentialGeometry.Geometry.Coordinates.coordinateFrameSet (I := I) x₀) := by
  have hS' : IsSolutionOn (I := I)
      S (Analysis.TimeInterval.RealTimeInterval.closedOpen t0 omega hT0Omega) :=
    isSolutionOn_tailRestrict (I := I) hS hAlphaT0 hT0Omega
  exact
    (tailFrameSpaceRegularity (I := I) hS hAlphaT0 hT0Omega
        (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt (I := I) x₀)
        (DifferentialGeometry.Geometry.Coordinates.coordinateFrameAt_isLocalFrame (I := I) x₀)
        (DifferentialGeometry.Geometry.Coordinates.coordinateFrameSet_open
          (I := I) x₀)).congrInv
      (coordInvLocal (I := I) _ x₀)
      (coordInvDerivLocal (I := I) _ hS' x₀)

end DifferentialGeometry.RicciFlow
