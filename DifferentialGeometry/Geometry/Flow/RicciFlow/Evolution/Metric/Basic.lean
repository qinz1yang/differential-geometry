module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Components

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle
open DifferentialGeometry.Geometry.Coordinates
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

def metricCompInFrame
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M) (i j : Idx) : Real :=
  (S.metric t).inner x (frame i x) (frame j x)

omit [Fintype Idx] in
omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I 1 M] in
@[simp] theorem metricCompInFrame_apply
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M) (i j : Idx) :
    metricCompInFrame (I := I) S frame t x i j =
      (S.metric t).inner x (frame i x) (frame j x) := by
  rfl

omit [Fintype Idx] in
omit [SigmaCompactSpace M] in
theorem metricCompInFrame_hasDerivWithinAt
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (x : M) (i j : Idx) :
    HasDerivWithinAt
      (fun s : Real => metricCompInFrame (I := I) S frame s x i j)
      ((-2 : Real) * ricciCompInFrame (I := I) S frame (t : Real) x i j)
      D.carrier
      (t : Real) := by
  simpa [metricCompInFrame, ricciCompInFrame] using
    metric_derivWithin_eq_neg_two_ricci (I := I) S hS t x
      (frame i x) (frame j x)

omit [SigmaCompactSpace M] in
theorem coordMetricSmooth
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (x₀ : M) (i j : CoordinateIdx (𝕜 := Real) E) :
    ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M =>
        metricCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀)
          p.1 p.2 i j)
      (D.regular ×ˢ coordinateFrameSet (I := I) x₀) := by
  simpa [metricCompInFrame] using
    hS.smoothMetric.frameCompSmooth
      (coordinateFrameAt (I := I) x₀)
      (coordinateFrameAt_isLocalFrame (I := I) x₀) i j

omit [SigmaCompactSpace M] in
theorem coordMetricSmoothAt
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (x₀ : M) (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M)
    (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (i j : CoordinateIdx (𝕜 := Real) E) :
    ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M =>
        metricCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀)
          p.1 p.2 i j)
      ((t : Real), x) := by
  exact
    (coordMetricSmooth (I := I) S hS x₀ i j).contMDiffAt
      (prod_mem_nhds (D.regular_isOpen.mem_nhds t.2)
        ((coordinateFrameSet_open (I := I) x₀).mem_nhds hx))

omit [SigmaCompactSpace M] in
theorem coordMetricContOn
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (x₀ : M) (i j : CoordinateIdx (𝕜 := Real) E) :
    ContinuousOn
      (fun p : Real × M =>
        metricCompInFrame (I := I) S (coordinateFrameAt (I := I) x₀) p.1 p.2 i j)
      (D.carrier ×ˢ coordinateFrameSet (I := I) x₀) := by
  classical
  rw [continuousOn_iff_continuous_domRestrict]
  set s : Set (Real × M) :=
    D.carrier ×ˢ coordinateFrameSet (I := I) x₀ with hs
  have hτ : Continuous (fun q : ↥s => ((q : Real × M)).1) :=
    continuous_fst.comp continuous_subtype_val
  have hb : Continuous (fun q : ↥s => ((q : Real × M)).2) :=
    continuous_snd.comp continuous_subtype_val
  have hτK : ∀ q : ↥s, ((q : Real × M)).1 ∈ D.carrier := fun q => q.2.1
  have hv : ∀ k : Fin 2,
      Continuous (fun q : ↥s =>
        TotalSpace.mk' E (E := fun y : M => TangentSpace I y)
          ((q : Real × M)).2
          (coordinateFrameAt (I := I) x₀ (if k = 0 then i else j) ((q : Real × M)).2)) := by
    intro k
    rw [continuous_iff_continuousAt]
    intro q
    have hframe := (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
      (coordinateFrameSet_open (I := I) x₀) q.2.2 (if k = 0 then i else j)
    exact ContinuousAt.comp
      (g := fun y : M => TotalSpace.mk' E (E := fun y : M => TangentSpace I y) y
        (coordinateFrameAt (I := I) x₀ (if k = 0 then i else j) y))
      hframe.continuousAt hb.continuousAt
  have heval :=
    (hS.smoothMetric.metricTensor_cont).eval_continuous (P := ↥s) hτ hτK hb hv
  refine heval.congr (fun q => ?_)
  rw [DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField_apply]
  simp [metricCompInFrame]

def InverseMetricComponentsInFrameOn [DecidableEq Idx]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x) : Prop :=
  forall t x i j,
    (∑ k : Idx,
        gInv t x i k * metricCompInFrame (I := I) S frame t x k j) =
        (if i = j then 1 else 0) ∧
      (∑ k : Idx,
        metricCompInFrame (I := I) S frame t x i k * gInv t x k j) =
        (if i = j then 1 else 0)

def InvMetricLocal [DecidableEq Idx]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (u : Set M) : Prop :=
  forall t x, x ∈ u -> forall i j,
    (∑ k : Idx,
        gInv t x i k * metricCompInFrame (I := I) S frame t x k j) =
        (if i = j then 1 else 0) ∧
      (∑ k : Idx,
        metricCompInFrame (I := I) S frame t x i k * gInv t x k j) =
        (if i = j then 1 else 0)

def SymmetricInverseMetricComponentsInFrameOn
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx) :
      Prop :=
  forall t x i j, gInv t x i j = gInv t x j i

omit [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I 1 M] in
theorem gInv_symm [DecidableEq Idx]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hinv : InvMetricLocal (I := I) S gInv frame Set.univ) :
    ∀ t x i j, gInv t x i j = gInv t x j i := by
  intro t x i j
  exact DifferentialGeometry.Geometry.Curvature.invComp_symm
    (I := I) (g := S.metric t)
    (gInv := fun x i j => gInv t x i j) frame
    (by
      intro y a b
      simpa [metricCompInFrame] using hinv t y (Set.mem_univ y) a b)
    x i j

def InverseMetricDerivativeComponentsOn
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (gInvDt : Real -> M -> Idx -> Idx -> Real) : Prop :=
  forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M)
    (i j : Idx),
    HasDerivWithinAt
      (fun s : Real => gInv s x i j)
      (gInvDt (t : Real) x i j)
      D.carrier
      (t : Real)

def InvMetricDerivLocal
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.Riemann.InverseMetricComponents M Idx)
    (gInvDt : Real -> M -> Idx -> Idx -> Real)
    (u : Set M) : Prop :=
  forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M),
    x ∈ u -> forall i j : Idx,
      HasDerivWithinAt
        (fun s : Real => gInv s x i j)
        (gInvDt (t : Real) x i j)
        D.carrier
        (t : Real)

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] [Fintype Idx] in
theorem InverseMetricDerivativeComponentsOn.toLocal
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    {gInv : Real -> DifferentialGeometry.Geometry.Curvature.Riemann.InverseMetricComponents M Idx}
    {gInvDt : Real -> M -> Idx -> Idx -> Real}
    (hdt : InverseMetricDerivativeComponentsOn (D := D) gInv gInvDt)
    (u : Set M) :
    InvMetricDerivLocal (D := D) gInv gInvDt u :=
  fun t x _hx i j => hdt t x i j

structure MetricFrameTimeRegularityInFrameOnLocal
    [DecidableEq Idx]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (gInvDt : Real -> M -> Idx -> Idx -> Real)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (u : Set M) : Prop where
  metricSmooth :
    forall x : M, x ∈ u -> forall i j : Idx,
      ContDiffOn Real ∞
        (fun t : Real => metricCompInFrame (I := I) S frame t x i j)
        D.carrier
  nondegenerateGram :
    InvMetricLocal (I := I) S gInv frame u
  inverseMetricDerivative :
    InvMetricDerivLocal (D := D) gInv gInvDt u
  uniqueTimeDerivatives :
    forall t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D,
      UniqueDiffWithinAt Real D.carrier (t : Real)

structure MetricFrameSpacetimeRegularityInFrameOnLocal
    [DecidableEq Idx]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (gInvDt : Real -> M -> Idx -> Idx -> Real)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (u : Set M) : Prop extends
      MetricFrameTimeRegularityInFrameOnLocal
        (I := I) S D gInv gInvDt frame u where
  frameMetricSpacetimeSmooth :
    forall i j : Idx,
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => metricCompInFrame (I := I) S frame p.1 p.2 i j)
        (D.carrier ×ˢ u)
  frameMetricExtDerivTimeDerivative :
    forall (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M), x
      ∈ u ->
      forall d a b : Idx,
        HasDerivWithinAt
          (fun s : Real =>
            mvfderiv (I := I)
              (fun y : M => metricCompInFrame (I := I) S frame s y a b)
              x (frame d x))
          ((-2 : Real) *
            mvfderiv (I := I)
              (fun y : M => ricciCompInFrame (I := I) S frame (t : Real) y a b)
              x (frame d x))
          D.carrier
          (t : Real)

omit [SigmaCompactSpace M] [T2Space M] in
theorem MetricFrameSpacetimeRegularityInFrameOnLocal.congrInv
    [DecidableEq Idx]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    {gInv gInv' : Real -> DifferentialGeometry.Geometry.Curvature.Riemann.InverseMetricComponents M Idx}
    {gInvDt gInvDt' : Real -> M -> Idx -> Idx -> Real}
    {frame : Idx -> (x : M) -> TangentSpace I x}
    {u : Set M}
    (h : MetricFrameSpacetimeRegularityInFrameOnLocal
      (I := I) S D gInv gInvDt frame u)
    (hinv : InvMetricLocal (I := I) S gInv' frame u)
    (hdt : InvMetricDerivLocal (D := D) gInv' gInvDt' u) :
    MetricFrameSpacetimeRegularityInFrameOnLocal
      (I := I) S D gInv' gInvDt' frame u where
  metricSmooth := h.metricSmooth
  nondegenerateGram := hinv
  inverseMetricDerivative := hdt
  uniqueTimeDerivatives := h.uniqueTimeDerivatives
  frameMetricSpacetimeSmooth := h.frameMetricSpacetimeSmooth
  frameMetricExtDerivTimeDerivative := h.frameMetricExtDerivTimeDerivative

end Components

end DifferentialGeometry.RicciFlow
