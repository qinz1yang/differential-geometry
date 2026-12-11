module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SlabRicciCoefficientLimit

@[expose] public section


set_option autoImplicit false
noncomputable section
open scoped Topology
namespace DifferentialGeometry.RicciFlow.Compactness
open Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open scoped _root_.Manifold ContDiff ENNReal
universe u
attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

def Foundations.FlowSequence.timeShift (X : FlowSequence.{u}) (s : ℝ) : FlowSequence.{u} where
  interval i := (X.interval i).timeShift s
  term i := {
    M := (X.term i).M
    topology := (X.term i).topology
    charted := (X.term i).charted
    smooth := (X.term i).smooth
    sigmaCompact := (X.term i).sigmaCompact
    t2 := (X.term i).t2
    t2TangentBundle := (X.term i).t2TangentBundle
    basepoint := (X.term i).basepoint
    S := (X.term i).S.timeShift s
    isSolution := isSolutionOn_timeShift (X.term i).isSolution s }

theorem Foundations.FlowSequence.timeShift_atTime (X : FlowSequence.{u}) (s t : ℝ) :
    (X.timeShift s).atTime t = X.atTime (t + s) := rfl

end DifferentialGeometry.RicciFlow.Compactness

end

set_option autoImplicit false
noncomputable section
open scoped Topology
namespace DifferentialGeometry.RicciFlow.Compactness
open Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open scoped _root_.Manifold ContDiff ENNReal
universe u
attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem Limits.ConvergesOn.tendsto_metric_inner
    {X : Foundations.FlowSequence.{u}} {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {f : ℕ → ℕ}
    {F : Convergence.PointedRiemannianConvergenceMaps (X.atTime 0) P f}
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)}
    (hconv : ConvergesOn F S D) {t : ℝ} (ht : t ∈ D.carrier)
    (x : P.M) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :
    Tendsto (fun i => ((X.term (f i)).S.metric t).inner
      (F.partialDiffeomorph i x) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph i) x v)
      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph i) x w))
      atTop (𝓝 ((S.metric t).inner x v w)) := by
  obtain ⟨C, hcanonical⟩ := hconv.exists_canonical_metric_convergence ht
  exact Convergence.pointed_metric_inner_tendsto (Phi := X.sliceMaps F S.metric t)
    (fun K hK => by
      have h := C.converges K hK 0
      rwa [show C.domain = _ from funext hcanonical] at h) x v w

theorem Limits.ConvergesOn.metric_eq_on_overlap
    {X : Foundations.FlowSequence.{u}} {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {f : ℕ → ℕ}
    {F : Convergence.PointedRiemannianConvergenceMaps (X.atTime 0) P f}
    {D₁ D₂ : Analysis.TimeInterval.RealTimeInterval} {S₁ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)}
    {S₂ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)}
    (h₁ : ConvergesOn F S₁ D₁) (h₂ : ConvergesOn F S₂ D₂)
    {t : ℝ} (ht₁ : t ∈ D₁.carrier) (ht₂ : t ∈ D₂.carrier) :
    S₁.metric t = S₂.metric t := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  exact tendsto_nhds_unique (h₁.tendsto_metric_inner ht₁ x v w)
    (h₂.tendsto_metric_inner ht₂ x v w)

end DifferentialGeometry.RicciFlow.Compactness

end
