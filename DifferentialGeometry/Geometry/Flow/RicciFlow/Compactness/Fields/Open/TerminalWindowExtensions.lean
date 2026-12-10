module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PointedPullbackExtensions
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TimeLipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.WindowRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.StaticTerminal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.FlowConvergence

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Compactness.Limits.StaticTerminalLimit

open Set Filter
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

def windowSequence {X : Foundations.FlowSequence.{u}} {depthBound : ℝ}
    (L : StaticTerminalLimit X depthBound) (hdepth : 0 ≤ depthBound) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowSeq.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel :=
  X.timeRestrict (Analysis.TimeInterval.RealTimeInterval.closed (-depthBound) 0 (neg_nonpos.mpr hdepth))
    L.carrier_window L.regular_window

theorem exists_metric_extensions_on_window
    {X : Foundations.FlowSequence.{u}} {depthBound : ℝ} (L : StaticTerminalLimit X depthBound)
    {width : ℝ} (hw : 0 < width) (hwd : width < depthBound) :
    let Y := L.windowSequence (hw.le.trans hwd.le)
    let Phi := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold Y L.space L.subseq L.maps
    ∃ (bf : BumpFamily Phi) (hsrc : SourceIsSigmaCompact Phi)
      (_ : TargetIsSigmaCompact Phi),
      let G := gSeqExt Phi L.space.metric bf hsrc
      (∀ K : Set L.space.M, IsCompact K → ∀ᶠ i in atTop,
        ∃ U : Set L.space.M, IsOpen U ∧ K ⊆ U ∧
          U ⊆ (L.maps.partialDiffeomorph i).source ∧
          ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
            (G i t).inner x v w = ((X.term (L.subseq i)).S.metric t).inner
              (L.maps.partialDiffeomorph i x)
              (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph i) x v)
              (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph i) x w)) ∧
      ∀ i : ℕ, ∀ K : Set L.space.M, IsCompact K → ∀ p : ℕ,
        ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (-width) 0, ∀ t ∈ Icc (-width) 0,
          ∀ q ≤ p, ∀ x ∈ K,
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (G i s) (G i t) L.space.metric x ≤ C * |s - t| := by
  classical
  let Y := L.windowSequence (hw.le.trans hwd.le)
  let Phi := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold Y L.space L.subseq L.maps
  have hsrc : SourceIsSigmaCompact Phi := fun i =>
    DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Phi.source_open i)
  have htgt : TargetIsSigmaCompact Phi := fun i =>
    DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Phi.target_open i)
  obtain ⟨bf⟩ := nonempty_bumpFamily Phi
  refine ⟨bf, hsrc, htgt, ?_, ?_⟩
  · intro K hK
    obtain ⟨N, hN⟩ := bf.grow_cover K hK
    filter_upwards [eventually_ge_atTop N] with i hi
    obtain ⟨W, hW, hgrow, hchi⟩ := bf.chi_one i
    refine ⟨W ∩ Phi.source i, hW.inter (Phi.source_open i),
      fun x hx => ⟨hgrow (hN i hi hx), bf.grow_subset i (hN i hi hx)⟩,
      inter_subset_right, ?_⟩
    intro t x hx v w
    have heq := gSeqExt_inner_of_mem Phi L.space.metric bf hsrc i t x hx.2 v w
    rw [hchi x hx.1, one_smul, sub_self, zero_smul, add_zero] at heq
    exact heq.trans
      (Fields.pointed_srcMetric_inner_eq_pullback Phi hsrc i t x hx.2 v w)
  · intro i K hK p
    let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
    exact exists_metric_extension_time_lipschitz_constant_on_closed_interval
      Phi L.space.metric bf hsrc htgt (a := -width) (b := 0)
      (by linarith)
      (fun t ht => ⟨by linarith [ht.1], ht.2⟩)
      (fun t ht => ⟨by linarith [ht.1], ht.2⟩) i K hK p

end DifferentialGeometry.RicciFlow.Compactness.Limits.StaticTerminalLimit
