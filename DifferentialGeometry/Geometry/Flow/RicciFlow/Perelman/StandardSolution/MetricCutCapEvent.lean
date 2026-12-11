module

public import DifferentialGeometry.Geometry.Metric.TerminalRegion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FullRetainedUnchangedLocus
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.OrientedFiniteCutCapGeometry

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.ThreeManifold.Surgery
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MetricCutCapEvent.CylinderModel := (𝓡 2).prod 𝓘(ℝ)
abbrev HalfSpaceModel := (𝓡 2).prod (𝓡∂ 1)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable (a s : ℝ) (has : a < s)
  (incoming : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
variable (gTerminal : SmoothRiemannianMetric I (DifferentialGeometry.Geometry.Metric.terminalRegularRegion incoming.metric a s))
  {ι : Type*} [Finite ι] {precision : ι → ℝ} {L : ℝ}
  (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
  (f : ∀ i : ι, bufferedCylinder (precision i) → M)
  (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
  (hs : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MetricCutCapEvent.CylinderModel I ∞ (f i))
  (hδ1 : ∀ i, precision i < 1) (R : Set (ConnectedComponents (cutCore f)))
  (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R) (DifferentialGeometry.Geometry.Metric.terminalRegularRegion incoming.metric a s))
  (o : SmoothOrientation I M)
local notation "Q" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
local notation "Ret" => finiteCapRetained hL hδ f hf hdisj R

def MetricCutCapEventOn :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    let : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
    let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ Q := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
    SmoothRiemannianMetric (𝓡 3) Ret → Prop :=
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    let : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
    let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ Q := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
    fun gRet =>
      IsSolutionOn incoming (Analysis.TimeInterval.RealTimeInterval.closedOpen a s has) ∧ DifferentialGeometry.Geometry.Metric.IsTerminalLimitMetric incoming.metric a s gTerminal ∧
      OrientedFiniteCutCapGeometry I hdim hL hδ f hf hdisj hs hδ1 R o ∧
      FullRetainedUnchangedLocusGeometry I hdim hL hδ f hf hdisj hs hδ1 R (DifferentialGeometry.Geometry.Metric.terminalRegularRegion incoming.metric a s) hRet ∧
      (let Φ := finiteRetainedCoreInclusion hL hδ f hf hdisj R
       let Ψ := retainedCoreDomainMap f R (DifferentialGeometry.Geometry.Metric.terminalRegularRegion incoming.metric a s) hRet
       ∀ (p : retainedCore f R) (v w : TangentSpace HalfSpaceModel p),
         gTerminal.inner (Ψ p) (mfderiv HalfSpaceModel I Ψ p v) (mfderiv HalfSpaceModel I Ψ p w) =
           gRet.inner (Φ p) (mfderiv HalfSpaceModel (𝓡 3) Φ p v) (mfderiv HalfSpaceModel (𝓡 3) Φ p w)) ∧
      (IsEmpty Ret → ∀ gOther : SmoothRiemannianMetric (𝓡 3) Ret, gOther = gRet)

theorem metricCutCapEventOn_of_retained_identity
    (hIncoming : IsSolutionOn incoming (Analysis.TimeInterval.RealTimeInterval.closedOpen a s has))
    (hTerminal : DifferentialGeometry.Geometry.Metric.IsTerminalLimitMetric incoming.metric a s gTerminal)
    (hGeometry : OrientedFiniteCutCapGeometry I hdim hL hδ f hf hdisj hs hδ1 R o) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    let : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
    let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ Q := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
    ∀ gRet : SmoothRiemannianMetric (𝓡 3) Ret,
      (let Φ := finiteRetainedCoreInclusion hL hδ f hf hdisj R
       let Ψ := retainedCoreDomainMap f R (DifferentialGeometry.Geometry.Metric.terminalRegularRegion incoming.metric a s) hRet
       ∀ (p : retainedCore f R) (v w : TangentSpace HalfSpaceModel p),
         gTerminal.inner (Ψ p) (mfderiv HalfSpaceModel I Ψ p v) (mfderiv HalfSpaceModel I Ψ p w) =
           gRet.inner (Φ p) (mfderiv HalfSpaceModel (𝓡 3) Φ p v) (mfderiv HalfSpaceModel (𝓡 3) Φ p w)) →
      MetricCutCapEventOn I a s has incoming gTerminal hdim hL hδ f hf hdisj hs hδ1 R hRet o gRet := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) (retainedCore f R) := retainedCoreChartedSpace I hdim hδ f hf hdisj R
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ Q := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
  dsimp only
  intro gRet hTensor
  refine ⟨hIncoming, hTerminal, hGeometry,
    fullRetainedUnchangedLocusGeometry I hdim hL hδ f hf hdisj hs hδ1 R (DifferentialGeometry.Geometry.Metric.terminalRegularRegion incoming.metric a s) hRet, hTensor, ?_⟩
  intro hEmpty gOther
  apply SmoothRiemannianMetric.ext_inner
  intro p v w
  exact (hEmpty.false p).elim
end DifferentialGeometry.RicciFlow
