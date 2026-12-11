module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.StaticTerminal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.TerminalRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalRegularity
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.SourceCapture
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.CompactClosure

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

section FlowOn

variable {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N] [SigmaCompactSpace N]

def flowOn (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N) :
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := N) :=
  { metric := g }

end FlowOn

structure TerminalBackwardSlab {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ}
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) (D : Analysis.TimeInterval.RealTimeInterval) where
  solution : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M)
  isSolution : IsSolutionOn solution D
  terminal : solution.metric 0 = L.space.metric
  subseq : ℕ → ℕ
  strictMono : StrictMono subseq
  convergence : Compactness.Limits.ConvergesOn (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps L.maps subseq strictMono) solution D
  complete : ∀ t ∈ D.carrier,
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete { L.space with metric := solution.metric t }
  nonnegative : ∀ t ∈ D.carrier, SecLower (solution.metric t) 0 Set.univ
  compact_time_bound : ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ D.carrier →
    ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ x, Noncollapsing.FlowMetricBall.rmNormSq solution t x ≤ C

def TerminalBackwardSlab.pointed {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ}
    {L : Compactness.Limits.StaticTerminalLimit X depthBound} {D : Analysis.TimeInterval.RealTimeInterval}
    (B : TerminalBackwardSlab L D) : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel D where
  M := L.space.M
  topology := L.space.topology
  charted := L.space.charted
  smooth := L.space.smooth
  sigmaCompact := L.space.sigmaCompact
  t2 := L.space.t2
  t2TangentBundle := L.space.t2TangentBundle
  basepoint := L.space.basepoint
  S := B.solution
  isSolution := B.isSolution

theorem TerminalBackwardSlab.pointed_atTime_zero {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ}
    {L : Compactness.Limits.StaticTerminalLimit X depthBound} {D : Analysis.TimeInterval.RealTimeInterval}
    (B : TerminalBackwardSlab L D) : B.pointed.atTime 0 = L.space :=
  congrArg
    (fun m =>
      ({ M := L.space.M
         topology := L.space.topology
         charted := L.space.charted
         smooth := L.space.smooth
         sigmaCompact := L.space.sigmaCompact
         t2 := L.space.t2
         t2TangentBundle := L.space.t2TangentBundle
         basepoint := L.space.basepoint
         metric := m } : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel))
    B.terminal

def IsSlabLimit {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ}
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) (delta : ℝ) (hd : 0 < delta)
    (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M) : Prop :=
  g 0 = L.space.metric ∧ ∃ k : ℕ → ℕ, ∃ hk : StrictMono k,
    Compactness.Limits.ConvergesOn (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps L.maps k hk)
      (flowOn (N := L.space.M)
         g) (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))

def SlabComparison {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ}
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) (delta : ℝ) (k : ℕ → ℕ)
    (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M) : Prop :=
  ∀ K : Set L.space.M, IsCompact K → ∀ a b : ℝ, a ≤ b →
    Set.Icc a b ⊆ Set.Icc (-delta) 0 → ∀ order : ℕ, ∀ eps : ℝ, 0 < eps →
      ∀ᶠ i in Filter.atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun s => g s)
          (fun s => (X.term (L.subseq (k i))).S.metric s)
          (L.maps.partialDiffeomorph (k i)) K (Set.Icc a b) order eps)

theorem convergesOn_of_slabComparison {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ}
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta : ℝ} (hd : 0 < delta)
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hcomp : SlabComparison L delta k g) :
    Compactness.Limits.ConvergesOn (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps L.maps k hk)
      (flowOn (N := L.space.M)
         g) (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith)) := by
  intro K hK a b hab hsub order eps heps
  obtain ⟨k0, hk0⟩ := L.maps.source_subset hK
  filter_upwards [hcomp K hK a b hab hsub order eps heps,
    Filter.eventually_ge_atTop k0] with i hi hik0
  refine ⟨fun t ht => L.window_subset_carrier hle _ (hsub ht), ?_, hi⟩
  exact hk0 (k i) (hik0.trans (StrictMono.le_apply hk))

theorem isSlabLimit_of_slabComparison {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ}
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta : ℝ} (hd : 0 < delta)
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M} (hg0 : g 0 = L.space.metric)
    (hcomp : SlabComparison L delta k g) :
    IsSlabLimit L delta hd g :=
  ⟨hg0, k, hk, convergesOn_of_slabComparison L hd hle hk hcomp⟩

def SlabLimitExists {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ}
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) (delta : ℝ) : Prop :=
  ∃ g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M, g 0 = L.space.metric ∧
    ∃ k : ℕ → ℕ, StrictMono k ∧ SlabComparison L delta k g

def SlabLimitIsFlow {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ}
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) (delta : ℝ) (hd : 0 < delta) : Prop :=
  ∀ g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M, IsSlabLimit L delta hd g →
    IsSolutionOn (flowOn (N := L.space.M)
       g) (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))

def SlabLimitSliceGeometry {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ}
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) (delta : ℝ) (hd : 0 < delta) : Prop :=
  ∀ g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M, IsSlabLimit L delta hd g →
    (∀ t ∈ Set.Icc (-delta) 0, DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete { L.space with metric := g t }) ∧
      ∀ t ∈ Set.Icc (-delta) 0, SecLower (g t) 0 Set.univ

def SlabLimitCurvatureBound {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ}
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) (delta : ℝ) (hd : 0 < delta) : Prop :=
  ∀ g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M, IsSlabLimit L delta hd g →
    ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ Set.Icc (-delta) 0 → ∃ C : ℝ,
      ∀ t ∈ Set.Icc a b, ∀ x : L.space.M,
        Noncollapsing.FlowMetricBall.rmNormSq (flowOn (N := L.space.M)
           g) t x ≤ C

theorem exists_terminalBackwardFlow_of_delta {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ}
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta : ℝ} (hd : 0 < delta)
    (hle : delta ≤ depthBound)
    (h1 : SlabLimitExists L delta) (h2 : SlabLimitIsFlow L delta hd) :
    ∃ g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M,
      IsSlabLimit L delta hd g ∧
        IsSolutionOn (flowOn (N := L.space.M)
           g) (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith)) := by
  obtain ⟨g, hg0, k, hk, hcomp⟩ := h1
  have hlim : IsSlabLimit L delta hd g :=
    isSlabLimit_of_slabComparison L hd hle hk hg0 hcomp
  exact ⟨g, hlim, h2 g hlim⟩

theorem exists_terminalBackwardSlab_of_delta {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ}
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta : ℝ} (hd : 0 < delta)
    (hle : delta ≤ depthBound)
    (h1 : SlabLimitExists L delta) (h2 : SlabLimitIsFlow L delta hd)
    (h3 : SlabLimitSliceGeometry L delta hd) (h4 : SlabLimitCurvatureBound L delta hd) :
    Nonempty (TerminalBackwardSlab L
      (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))) := by
  obtain ⟨g, hlim, hflow⟩ := exists_terminalBackwardFlow_of_delta L hd hle h1 h2
  have hgeometry := h3 g hlim
  have hbound := h4 g hlim
  obtain ⟨hg0, k, hk, hconv⟩ := hlim
  refine ⟨{ solution := flowOn (N := L.space.M)
               g
            isSolution := hflow
            terminal := hg0
            subseq := k
            strictMono := hk
            convergence := hconv
            complete := ?_
            nonnegative := ?_
            compact_time_bound := ?_ }⟩
  · exact fun t ht => hgeometry.1 t ht
  · exact fun t ht => hgeometry.2 t ht
  · exact fun a b hab hsub => hbound a b hab hsub

def TerminalSlabAnalyticInputs {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ}
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) : Prop :=
  ∃ delta : ℝ, ∃ hd : 0 < delta, delta ≤ depthBound ∧
    SlabLimitExists L delta ∧ SlabLimitIsFlow L delta hd ∧
      SlabLimitSliceGeometry L delta hd ∧ SlabLimitCurvatureBound L delta hd

theorem exists_terminalBackwardSlab {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ}
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) (h : TerminalSlabAnalyticInputs L) :
    ∃ delta : ℝ, ∃ hd : 0 < delta,
      Nonempty (TerminalBackwardSlab L
        (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))) := by
  obtain ⟨delta, hd, hle, h1, h2, h3, h4⟩ := h
  exact ⟨delta, hd, exists_terminalBackwardSlab_of_delta L hd hle h1 h2 h3 h4⟩

theorem terminalJetContinuous_of_terminalBackwardSlab
    {X : Compactness.Foundations.FlowSequence.{u}}
    {depthBound : ℝ} {L : Compactness.Limits.StaticTerminalLimit X depthBound} {delta : ℝ}
    (hd : 0 < delta)
    (B : TerminalBackwardSlab L (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))) :
    TerminalJetContinuous (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) B.pointed 0 := by
  intro k x v
  exact solution_nablaKRm04_eval_continuousWithinAt_terminal
    B.solution B.isSolution (a := -delta) (b := 0)
    (by linarith) (fun t ht => ht) (fun t ht => ht) k x v

def _root_.DifferentialGeometry.RicciFlow.Compactness.Foundations.FlowSequence.ofPointedFlowSeq (Y : PointedFlowSeq.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)) :
    Compactness.Foundations.FlowSequence.{u} where
  interval _ := Y.D
  term i := Y.term i

def TerminalSlabBounds {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {Y : NormalizedSequence.{u} eps kappa sigma Phi} (L : TerminalLimit Y)
    (depthBound : ℝ) : Prop :=
  ∀ K : Set L.space.M, IsCompact K → ∀ width : ℝ, 0 < width →
    width < depthBound → ∃ C : ℝ, ∀ᶠ i in Filter.atTop,
      ∀ t ∈ Set.Icc (-width) 0, ∀ y ∈ K,
        PointedFlowData.rmNormSq (Y.term (L.subseq i)) t
          ((L.maps.partialDiffeomorph i) y) ≤ C

def TerminalLimit.toStatic {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {Y : NormalizedSequence.{u} eps kappa sigma Phi} (L : TerminalLimit Y)
    {depthBound : ℝ} (hdepth : depthBound ≤ 2 * modelDepth eps)
    (hb : TerminalSlabBounds L depthBound) :
    Compactness.Limits.StaticTerminalLimit Y.toFlowSequence depthBound where
  carrier_window i := by
    rw [Y.carrier_eq i]
    have h := Y.depth_buffer i
    exact Set.Icc_subset_Icc (by linarith) le_rfl
  regular_window i := by
    rw [Y.regular_eq i]
    have h := Y.depth_buffer i
    exact Set.Ioo_subset_Ioo (by linarith) le_rfl
  space := L.space
  subseq := L.subseq
  strictMono := L.strictMono
  maps := L.maps
  converges := L.converges
  canonical_domains := L.canonical_domains
  capture := L.capture
  precompact := L.precompact
  connected_domains := L.connected_domains
  nested := L.nested
  connected := L.connected
  complete := L.complete
  nonnegative := L.nonnegative
  slab_bounds := hb

def TerminalBackwardSlab.toBackwardExtension {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {Y : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit Y}
    {depthBound : ℝ} {hdepth : depthBound ≤ 2 * modelDepth eps}
    {hb : TerminalSlabBounds L depthBound} {D : Analysis.TimeInterval.RealTimeInterval}
    (B : TerminalBackwardSlab (L.toStatic hdepth hb) D) : BackwardExtension L D where
  solution := B.solution
  isSolution := B.isSolution
  terminal := B.terminal
  subseq := B.subseq
  strictMono := B.strictMono
  convergence := B.convergence
  complete := B.complete
  nonnegative := B.nonnegative
  compact_time_bound := B.compact_time_bound

theorem first_backward_slab_of_terminal {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {Y : NormalizedSequence.{u} eps kappa sigma Phi} (L : TerminalLimit Y)
    {depthBound : ℝ} (hdepth : depthBound ≤ 2 * modelDepth eps)
    (hb : TerminalSlabBounds L depthBound)
    (h : TerminalSlabAnalyticInputs (L.toStatic hdepth hb)) :
    ∃ delta : ℝ, ∃ hd : 0 < delta,
      Nonempty (BackwardExtension L
        (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))) := by
  obtain ⟨delta, hd, hslab⟩ := exists_terminalBackwardSlab (L.toStatic hdepth hb) h
  exact ⟨delta, hd, ⟨TerminalBackwardSlab.toBackwardExtension hslab.some⟩⟩

def TerminalLimitSlabInputs {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X) : Prop :=
  ∃ (depthBound : ℝ) (hdepth : depthBound ≤ 2 * modelDepth eps)
    (hb : TerminalSlabBounds L depthBound),
    0 < depthBound ∧ TerminalSlabAnalyticInputs (L.toStatic hdepth hb)

theorem first_backward_slab_of_terminal_limit_slab_inputs {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X),
        TerminalLimitSlabInputs X L) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X),
        ∃ delta : ℝ, ∃ hd : 0 < delta,
          Nonempty (BackwardExtension L (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))) := by
  obtain ⟨epsStar, hpos, hI⟩ := h
  refine ⟨epsStar, hpos, fun eps heps hle X L => ?_⟩
  obtain ⟨depthBound, hdepth, hb, _hd0, han⟩ := hI eps heps hle X L
  exact first_backward_slab_of_terminal L hdepth hb han

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
