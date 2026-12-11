module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.HighCurvatureModelFrontier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.HighCurvatureInjectivity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.HighCurvatureSequenceEstimates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalBackwardExtension
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Inner
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineWindowConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.TerminalWindowConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.MetricComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PointedGeometry
public import DifferentialGeometry.Geometry.Neck.ModelWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupConvergence
public import DifferentialGeometry.Topology.Manifold.OrientationLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.AncientConvergenceSubsequence
public import DifferentialGeometry.Geometry.Metric.Convergence.Noncollapsing

open DifferentialGeometry.Analysis.TimeInterval

public section

section

open DifferentialGeometry.Topology.Homotopy.LoopModel

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem _root_.DifferentialGeometry.RicciFlow.Compactness.Limits.StaticTerminalLimit.terminal_metric_eq_of_bumpMetricConvergence
    {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ} (L : Compactness.Limits.StaticTerminalLimit X depthBound)
    {width : ℝ} (hw : 0 < width) (hwd : width < depthBound)
    (bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold
      (L.windowSequence (hw.le.trans hwd.le)) L.space L.subseq L.maps))
    (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold
      (L.windowSequence (hw.le.trans hwd.le)) L.space L.subseq L.maps))
    {rho : ℕ → ℕ} (hrho : StrictMono rho) {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hconv : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.BumpMetricConvergence (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold
      (L.windowSequence (hw.le.trans hwd.le)) L.space L.subseq L.maps)
      L.space.metric bf hsrc rho g (-width) 0) :
    g 0 = L.space.metric := by
  let Y := L.windowSequence (hw.le.trans hwd.le)
  let Phi := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold Y L.space L.subseq L.maps
  let co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData Phi L.space.metric bf hsrc (-width) 0 := {
    φ := rho
    strictMono := hrho
    gInf := g
    convergence := hconv.convergence
    convergencePt := hconv.convergencePt }
  apply DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gInf_zero_eq Phi L.space.metric bf hsrc (-width) 0 co
    ⟨by linarith, le_rfl⟩ L.space.metric
  intro x v w epsilon hepsilon
  have hconv0 : ∀ K : Set L.space.M, IsCompact K →
      Convergence.metricSourceConvergesOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) L.maps
        (CanonicalMetricCompactness.canonicalSourceData L.maps) K 0 := by
    intro K hK
    have h := L.converges.converges K hK 0
    rwa [show L.converges.domain = CanonicalMetricCompactness.canonicalSourceData L.maps
      from funext L.canonical_domains] at h
  have hh := Convergence.pointed_metric_inner_tendsto hconv0 x v w
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hh epsilon hepsilon
  refine ⟨N, ?_⟩
  intro i hi hx
  rw [Compactness.Fields.pointed_srcMetric_inner_eq_pullback (hsrc := hsrc)]
  exact (Real.dist_eq _ _ ▸ hN i hi)

theorem _root_.DifferentialGeometry.RicciFlow.Compactness.Limits.StaticTerminalLimit.isSolutionOn_of_bumpMetricConvergence
    {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ} (L : Compactness.Limits.StaticTerminalLimit X depthBound)
    {width : ℝ} (hw : 0 < width) (hwd : width < depthBound)
    (bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold
      (L.windowSequence (hw.le.trans hwd.le)) L.space L.subseq L.maps))
    (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold
      (L.windowSequence (hw.le.trans hwd.le)) L.space L.subseq L.maps))
    (htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold
      (L.windowSequence (hw.le.trans hwd.le)) L.space L.subseq L.maps))
    {rho : ℕ → ℕ} (hrho : StrictMono rho) {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hconv : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.BumpMetricConvergence (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold
      (L.windowSequence (hw.le.trans hwd.le)) L.space L.subseq L.maps)
      L.space.metric bf hsrc rho g (-width) 0) :
    IsSolutionOn (flowOn (N := L.space.M)
       g) (RealTimeInterval.closed (-width) 0 (by linarith)) := by
  let Y := L.windowSequence (hw.le.trans hwd.le)
  let Phi := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold Y L.space L.subseq L.maps
  let co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData Phi L.space.metric bf hsrc (-width) 0 := {
    φ := rho
    strictMono := hrho
    gInf := g
    convergence := hconv.convergence
    convergencePt := hconv.convergencePt }
  apply DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData.isSolutionOn_closed_interval (htgt := htgt) (X := Y) (Φ := Phi)
    (co := co) (by linarith)
    (show Set.Icc (-width) 0 ⊆ Y.D.carrier from by
      intro t ht
      exact ⟨by linarith [ht.1], ht.2⟩)
    (show Set.Ioo (-width) 0 ⊆ Y.D.regular from by
      intro t ht
      exact ⟨by linarith [ht.1], ht.2⟩)
  intro K hK p
  apply Filter.Eventually.of_forall
  intro i
  obtain ⟨C, _hC, hbound⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.exists_metric_extension_time_lipschitz_constant_on_closed_interval
    Phi L.space.metric bf hsrc htgt (a := -width) (b := 0) (by linarith)
    (fun t ht => ⟨by linarith [ht.1], ht.2⟩)
    (fun t ht => ⟨by linarith [ht.1], ht.2⟩) i K hK p
  exact ⟨C, hbound⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem _root_.DifferentialGeometry.RicciFlow.Compactness.Limits.StaticTerminalLimit.slabComparison_of_bumpMetricConvergence
    {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ} (L : Compactness.Limits.StaticTerminalLimit X depthBound)
    {width : ℝ} (hw : 0 < width) (hwd : width < depthBound)
    (bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold
      (L.windowSequence (hw.le.trans hwd.le)) L.space L.subseq L.maps))
    (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold
      (L.windowSequence (hw.le.trans hwd.le)) L.space L.subseq L.maps))
    (htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold
      (L.windowSequence (hw.le.trans hwd.le)) L.space L.subseq L.maps))
    {rho : ℕ → ℕ} (hrho : StrictMono rho) {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hconv : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.BumpMetricConvergence (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold
      (L.windowSequence (hw.le.trans hwd.le)) L.space L.subseq L.maps)
      L.space.metric bf hsrc rho g (-width) 0)
    {delta : ℝ} (hd : 0 < delta) (hdw : delta < width) :
    SlabComparison L delta rho g := by
  let Y := L.windowSequence (hw.le.trans hwd.le)
  let Phi := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold Y L.space L.subseq L.maps
  let S := flowOn (N := L.space.M) g
  have hS : IsSolutionOn S (RealTimeInterval.closed (-width) 0 (by linarith)) := L.isSolutionOn_of_bumpMetricConvergence hw hwd
    bf hsrc htgt hrho hconv
  intro K hK a b hab hsub order epsilon hepsilon
  exact DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.BumpMetricConvergence.eventually_metric_comparison Phi L.space.metric bf hsrc htgt
    hrho S hS hconv
    (a := -width) (c := -delta) (b := 0) (by linarith) (by linarith)
    (show Icc (-width) 0 ⊆ Y.D.carrier from by
      intro t ht
      exact ⟨by linarith [ht.1], ht.2⟩)
    (show Ioo (-width) 0 ⊆ Y.D.regular from by
      intro t ht
      exact ⟨by linarith [ht.1], ht.2⟩)
    Subset.rfl Subset.rfl (fun _ ht => ⟨by linarith [ht.1], ht.2⟩)
    hab hsub K hK order epsilon hepsilon

theorem _root_.DifferentialGeometry.RicciFlow.Compactness.Limits.StaticTerminalLimit.exists_slab_solution
    {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ} (L : Compactness.Limits.StaticTerminalLimit X depthBound)
    {delta : ℝ} (hd : 0 < delta) (hdd : delta < depthBound) :
    ∃ g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M,
      IsSlabLimit L delta hd g ∧ IsSolutionOn (flowOn (N := L.space.M)
         g) (RealTimeInterval.closed (-delta) 0 (by linarith)) := by
  let width := (delta + depthBound) / 2
  have hdw : delta < width := by dsimp only [width]; linarith
  have hw : 0 < width := hd.trans hdw
  have hwd : width < depthBound := by dsimp only [width]; linarith
  obtain ⟨bf, hsrc, htgt, rho, hrho, g, hconv⟩ := L.exists_bumpMetricConvergence_on_window hw hwd
  have hzero := L.terminal_metric_eq_of_bumpMetricConvergence hw hwd bf hsrc hrho hconv
  have hflow := L.isSolutionOn_of_bumpMetricConvergence hw hwd bf hsrc htgt hrho hconv
  have hcomp := L.slabComparison_of_bumpMetricConvergence hw hwd bf hsrc htgt hrho hconv hd hdw
  refine ⟨g, isSlabLimit_of_slabComparison L hd hdd.le hrho hzero hcomp, ?_⟩
  apply isSolutionOn_timeRestrict hflow
  · intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  · intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩

theorem _root_.DifferentialGeometry.RicciFlow.Compactness.Limits.StaticTerminalLimit.slab_limit_exists
    {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ} (L : Compactness.Limits.StaticTerminalLimit X depthBound)
    {delta : ℝ} (hd : 0 < delta) (hdd : delta < depthBound) :
    SlabLimitExists L delta := by
  obtain ⟨g, ⟨hg0, rho, hrho, hconv⟩, _hflow⟩ := L.exists_slab_solution hd hdd
  refine ⟨g, hg0, rho, hrho, ?_⟩
  intro K hK a b hab hsub order epsilon hepsilon
  exact (hconv K hK a b hab hsub order epsilon hepsilon).mono fun _ hi => hi.2.2

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

open DifferentialGeometry.Topology.Homotopy.LoopModel

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open scoped _root_.DifferentialGeometry.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit.convergesOn_of_halfLineMetricConvergenceData
    {X : Compactness.Foundations.FlowSequence.{u}} (P : Convergence.MetricCompactLimit (X.atTime 0))
    (hcanonical : ∀ k, P.convergence.metrics.domain k =
      CanonicalMetricCompactness.canonicalSourceData P.maps k)
    (hconnected : ConnectedSpace P.limit.M)
    (hprecompact : ∀ i, IsCompact (closure (P.maps.source i)))
    (hsourceconn : ∀ i, IsConnected (P.maps.source i))
    (hnested : ∀ i, closure (P.maps.source i) ⊆ P.maps.source (i + 1))
    (hcapture : Convergence.MetricSourceCapture P.maps)
    (hnonnegative : SecLower P.limit.metric 0 Set.univ)
    (hzero : ∀ i, 0 ∈ (X.interval i).carrier)
    (hwindow : ∀ A : ℝ, ∀ᶠ i in atTop,
      Icc (-A) 0 ⊆ (X.interval i).carrier ∧ Ioo (-A) 0 ⊆ (X.interval i).regular)
    {C : ℝ} (hcurv : ∀ᶠ i in atTop, ∀ t ∈ (X.interval i).carrier,
      ∀ y, DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.rmNormSq (X.term i) t y ≤ C)
    {bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily (Compactness.Foundations.FlowSequence.singletonTimeMaps P.maps 0 hzero)}
    {hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact (Compactness.Foundations.FlowSequence.singletonTimeMaps P.maps 0 hzero)}
    (co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData (Compactness.Foundations.FlowSequence.singletonTimeMaps P.maps 0 hzero)
      P.limit.metric bf hsrc) :
    Compactness.Limits.ConvergesOn (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps P.maps co.φ co.strictMono)
      (flowOn (N := P.limit.M) co.gInf) DifferentialGeometry.Geometry.Neck.ancientTimeInterval := by
  apply Compactness.Limits.convergesOn_of_eventually_metricComparisonOn
    (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps P.maps co.φ co.strictMono)
    (flowOn (N := P.limit.M) co.gInf)
  · intro a b hab hsub
    have hb : b ≤ 0 := by
      simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, mem_Iic] using hsub (right_mem_Icc.mpr hab)
    filter_upwards [(P.strictMono.comp co.strictMono).tendsto_atTop.eventually
      (hwindow (|a| + 1))] with i hi
    intro t ht
    exact hi.1 ⟨by linarith [neg_le_abs a, ht.1], ht.2.trans hb⟩
  · intro K hK a b hab hsub order epsilon hepsilon
    have hb : b ≤ 0 := by
      simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, mem_Iic] using hsub (right_mem_Icc.mpr hab)
    let delta : ℝ := |a| + 1
    have hd : 0 < delta := by dsimp only [delta]; positivity
    have hw : 0 < delta + 1 := by linarith
    have hwd : delta + 1 < delta + 2 := by linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((P.strictMono.comp co.strictMono).tendsto_atTop.eventually (hwindow (delta + 2)))
    let k : ℕ → ℕ := fun i => co.φ (i + N)
    have hk : StrictMono k := co.strictMono.comp (fun _ _ h => Nat.add_lt_add_right h N)
    have hcarrier : ∀ i, Icc (-(delta + 2)) 0 ⊆
        (X.interval (P.subseq (k i))).carrier := fun i => (hN (i + N) (by omega)).1
    have hregular : ∀ i, Ioo (-(delta + 2)) 0 ⊆
        (X.interval (P.subseq (k i))).regular := fun i => (hN (i + N) (by omega)).2
    let L := Convergence.MetricCompactLimit.staticTerminalLimitOfWindow P hcanonical hconnected
      hprecompact hsourceconn hnested hcapture hnonnegative k hk hcarrier hregular hcurv
    obtain ⟨cg, ksrc, ktgt, hconv⟩ :=
      Convergence.MetricCompactLimit.window_bumpMetricConvergence_of_halfLine P hcanonical hconnected
        hprecompact hsourceconn hnested hcapture hnonnegative hzero co hw hwd N
        hcarrier hregular hcurv
    have hslab := L.slabComparison_of_bumpMetricConvergence hw hwd
      cg ksrc ktgt strictMono_id hconv hd (by linarith : delta < delta + 1)
    have hsub' : Icc a b ⊆ Icc (-delta) 0 := by
      intro t ht
      exact ⟨by dsimp only [delta]; linarith [neg_le_abs a, ht.1], ht.2.trans hb⟩
    have htail := hslab K hK a b hab hsub' order epsilon hepsilon
    obtain ⟨J, hJ⟩ := eventually_atTop.mp htail
    refine eventually_atTop.mpr ⟨J + N, fun i hi => ?_⟩
    have hNi : N ≤ i := by omega
    obtain ⟨j, rfl⟩ : ∃ j, i = j + N := ⟨i - N, (Nat.sub_add_cancel hNi).symm⟩
    exact hJ j (by omega)

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit.isSolutionOn_of_halfLineMetricConvergenceData
    {X : Compactness.Foundations.FlowSequence.{u}} (P : Convergence.MetricCompactLimit (X.atTime 0))
    (hcanonical : ∀ k, P.convergence.metrics.domain k =
      CanonicalMetricCompactness.canonicalSourceData P.maps k)
    (hconnected : ConnectedSpace P.limit.M)
    (hprecompact : ∀ i, IsCompact (closure (P.maps.source i)))
    (hsourceconn : ∀ i, IsConnected (P.maps.source i))
    (hnested : ∀ i, closure (P.maps.source i) ⊆ P.maps.source (i + 1))
    (hcapture : Convergence.MetricSourceCapture P.maps)
    (hnonnegative : SecLower P.limit.metric 0 Set.univ)
    (hzero : ∀ i, 0 ∈ (X.interval i).carrier)
    (hwindow : ∀ A : ℝ, ∀ᶠ i in atTop,
      Icc (-A) 0 ⊆ (X.interval i).carrier ∧ Ioo (-A) 0 ⊆ (X.interval i).regular)
    {C : ℝ} (hcurv : ∀ᶠ i in atTop, ∀ t ∈ (X.interval i).carrier,
      ∀ y, DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.rmNormSq (X.term i) t y ≤ C)
    {bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily (Compactness.Foundations.FlowSequence.singletonTimeMaps P.maps 0 hzero)}
    {hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact (Compactness.Foundations.FlowSequence.singletonTimeMaps P.maps 0 hzero)}
    (co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData (Compactness.Foundations.FlowSequence.singletonTimeMaps P.maps 0 hzero)
      P.limit.metric bf hsrc) :
    IsSolutionOn (flowOn (N := P.limit.M) co.gInf) DifferentialGeometry.Geometry.Neck.ancientTimeInterval := by
  apply isSolutionOn_of_closed_backward_windows
    (flowOn (N := P.limit.M) co.gInf)
    (T := 0) (by intro t ht; exact ht)
  intro n
  let width : ℝ := ((n + 1 : ℕ) : ℝ)
  have hw : 0 < width := by dsimp only [width]; positivity
  have hwd : width < width + 1 := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((P.strictMono.comp co.strictMono).tendsto_atTop.eventually (hwindow (width + 1)))
  let k : ℕ → ℕ := fun i => co.φ (i + N)
  have hk : StrictMono k := co.strictMono.comp (fun _ _ h => Nat.add_lt_add_right h N)
  have hcarrier : ∀ i, Icc (-(width + 1)) 0 ⊆
      (X.interval (P.subseq (k i))).carrier := fun i => (hN (i + N) (by omega)).1
  have hregular : ∀ i, Ioo (-(width + 1)) 0 ⊆
      (X.interval (P.subseq (k i))).regular := fun i => (hN (i + N) (by omega)).2
  let L := Convergence.MetricCompactLimit.staticTerminalLimitOfWindow P hcanonical hconnected
    hprecompact hsourceconn hnested hcapture hnonnegative k hk hcarrier hregular hcurv
  obtain ⟨cg, ksrc, ktgt, hconv⟩ :=
    Convergence.MetricCompactLimit.window_bumpMetricConvergence_of_halfLine P hcanonical hconnected
      hprecompact hsourceconn hnested hcapture hnonnegative hzero co hw hwd N
      hcarrier hregular hcurv
  have hflow := L.isSolutionOn_of_bumpMetricConvergence hw hwd
    cg ksrc ktgt strictMono_id hconv
  apply isSolutionOn_timeRestrict hflow
  · intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  · intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit.terminal_metric_eq_of_halfLineMetricConvergenceData
    {X : Compactness.Foundations.FlowSequence.{u}} (P : Convergence.MetricCompactLimit (X.atTime 0))
    (hcanonical : ∀ k, P.convergence.metrics.domain k =
      CanonicalMetricCompactness.canonicalSourceData P.maps k)
    (hzero : ∀ i, 0 ∈ (X.interval i).carrier)
    {bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily (Compactness.Foundations.FlowSequence.singletonTimeMaps P.maps 0 hzero)}
    {hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact (Compactness.Foundations.FlowSequence.singletonTimeMaps P.maps 0 hzero)}
    (co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData (Compactness.Foundations.FlowSequence.singletonTimeMaps P.maps 0 hzero)
      P.limit.metric bf hsrc) :
    co.gInf 0 = P.limit.metric := by
  let Φ := Compactness.Foundations.FlowSequence.singletonTimeMaps P.maps 0 hzero
  let coZero : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData Φ P.limit.metric bf hsrc 0 0 := {
    φ := co.φ
    strictMono := co.strictMono
    gInf := co.gInf
    convergence := by simpa only [Nat.cast_zero, neg_zero] using (co.convergenceOn 0).convergence
    convergencePt := by simpa only [Nat.cast_zero, neg_zero] using (co.convergenceOn 0).convergencePt }
  apply DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gInf_zero_eq Φ P.limit.metric bf hsrc 0 0 coZero
    ⟨le_rfl, le_rfl⟩ P.limit.metric
  intro x v w epsilon hepsilon
  have hconv0 : ∀ K : Set P.limit.M, IsCompact K →
      Convergence.metricSourceConvergesOn P.maps
        (CanonicalMetricCompactness.canonicalSourceData P.maps) K 0 := by
    intro K hK
    have h := P.convergence.metrics.converges K hK 0
    rwa [show P.convergence.metrics.domain = CanonicalMetricCompactness.canonicalSourceData P.maps
      from funext hcanonical] at h
  have hh := Convergence.pointed_metric_inner_tendsto hconv0 x v w
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hh epsilon hepsilon
  refine ⟨N, fun i hi hx => ?_⟩
  rw [Compactness.Fields.pointed_srcMetric_inner_eq_pullback (hsrc := hsrc)]
  exact (Real.dist_eq _ _ ▸ hN i hi)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end

section MaximalPointMetricLimit

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)]

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.terminal_metric_lower_of_quadratic_control
    (a b : ℝ) (h : -(1 / 2 * a) ≤ b - a) (hnn : 0 ≤ a) : a ≤ 2 ^ 2 * b := by
  linarith only [h, hnn]

theorem exists_highCurvatureFlowSequence_terminal_metric_limit
    {T theta : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hmax : ∀ i s, s ∈ Icc 0 (t i) → ∀ y : M,
      S.scalar s y ≤ S.scalar (t i) (x i))
    (htheta : 0 < theta) (htlower : ∀ᶠ i in atTop, theta ≤ t i)
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop) :
    ∃ P : Convergence.MetricCompactLimit
      ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0),
      (∀ k, P.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData P.maps k) ∧
      ConnectedSpace P.limit.M ∧
      (∀ n, IsCompact (closure (P.maps.source n))) ∧
      (∀ n, IsConnected (P.maps.source n)) ∧
      (∀ n, closure (P.maps.source n) ⊆ P.maps.source (n + 1)) ∧
      Convergence.MetricSourceCapture P.maps ∧
      SecLower P.limit.metric 0 Set.univ ∧
      metricScalarAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric P.limit.basepoint = 1 ∧
      (∀ y : P.limit.M, metricScalarAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric y ≤ 1) := by
  let X := highCurvatureFlowSequence hT S hS x t htmem htpos hpos
  have hcomplete : SeqMetricComplete (X.atTime 0) := by
    refine ⟨fun i => ?_⟩
    let : CompactSpace (X.term i).M := ‹CompactSpace M›
    exact (RiemannianMetricComplete.of_compact ((X.term i).S.metric 0)).complete
  have hconn : ∀ i, ConnectedSpace ((X.atTime 0).obj i).M :=
    fun _ => ‹ConnectedSpace M›
  have hderiv := highCurvatureFlowSequence_curvDerivNorm_eventually_le_on_closed_window
    hT S hS x t htmem htpos hpos hmax htheta htlower hscalar 0
  obtain ⟨rho, hrho, hinj⟩ := highCurvatureFlowSequence_hasInjRadiusAt_eventually
    hT S hS x t htmem htpos hpos hmax hscalar
  obtain ⟨P, hcanonical, hreference, hconnected, hcompact, hsourceconn, hnested⟩ :=
    exists_canonical_metric_compact_limit_with_source_geometry_of_local_curvature_injectivity
      (X.atTime 0) hcomplete hconn
      (by
        intro R hR p
        refine ⟨max 0 (shiLocalUniformBound 3 p 16 4 * 16), le_max_left _ _, ?_⟩
        filter_upwards [hderiv] with i hi
        intro y _hy
        exact (hi p 0 (by simp) y).trans (le_max_right _ _))
      (by
        intro r _hr
        exact ⟨rho, hrho, hinj.mono fun i hi y _hy => hi y⟩)
  have hconv : ∀ K : Set P.limit.M, IsCompact K →
      Convergence.metricSourceConvergesOn P.maps
        (CanonicalMetricCompactness.canonicalSourceData P.maps) K 2 := by
    intro K hK
    have hd : P.convergence.metrics.domain =
        CanonicalMetricCompactness.canonicalSourceData P.maps := funext hcanonical
    rw [← hd]
    exact P.convergence.metrics.converges K hK 2
  have hcapture : Convergence.MetricSourceCapture P.maps := by
    apply DifferentialGeometry.Geometry.Compactness.CheegerGromov.metricSourceCapture_of_metric_lower_crossModel P.maps P.limit_complete
      (L := 2) (by norm_num)
    intro R _hR
    have hclosed : IsCompact (riemannianClosedBallOf P.limit.metric P.limit.basepoint R) :=
      RiemannianMetricComplete.closedEBall_isCompact
        ⟨MetricComplete.complete P.limit P.limit_complete⟩ P.limit.basepoint R
    obtain ⟨N, hN⟩ := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.exists_pointed_full_ambient_quadratic_control
      P.convergence.metrics hreference _ hclosed (1 / 2) (by norm_num)
    filter_upwards [eventually_ge_atTop N] with i hi
    refine ⟨(hN i hi).1, ?_⟩
    intro y hy v
    have h := (abs_le.mp ((hN i hi).2 y hy v)).1
    have hnn := Bounds.HasCurvDerivBound.inner_self_nonneg P.limit.metric y v
    change P.limit.metric.inner y v v ≤ 2 ^ 2 *
      ((X.atTime 0).obj (P.subseq i)).metric.inner
        (P.maps.map i y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.map i) y v)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.map i) y v)
    exact _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.terminal_metric_lower_of_quadratic_control _ _ h hnn
  obtain ⟨Phi, hPhi, hpinching⟩ :=
    exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) hT S hS (by simp [ThreeSpace])
  have hpin : ∀ i (y : ((X.atTime 0).obj i).M),
      curvatureOperatorLowerBoundAt ((X.atTime 0).obj i).metric y
        (metricAlgebraicCurvatureTensorAt ((X.atTime 0).obj i).metric y)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (S.scalar (t i) (x i)) Phi
          (metricScalarAt ((X.atTime 0).obj i).metric y)) := by
    intro i y
    have hzero : 0 ∈ (highCurvatureInterval S x t htpos hpos i).carrier :=
      ⟨neg_nonpos.mpr (mul_pos (htpos i) (hpos i)).le, le_rfl⟩
    have hpar := phiAlmostNonnegative_paraSolution (tau := t i) (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) S (hpos i) hpinching
    have h : curvatureOperatorLowerBoundAt ((X.term i).S.metric 0) y
        ⟨(X.term i).S.rm04 0 y,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y⟩
        (DifferentialGeometry.Analysis.rescalePinchingFunction (S.scalar (t i) (x i)) Phi ((X.term i).S.scalar 0 y)) :=
      hpar 0 (highCurvatureInterval_carrier_subset hT S x t htpos hpos htmem i hzero) y
    have hval : ((X.term i).S.rm04 (0 : ℝ)) y =
        metricRm04At ((X.term i).S.metric 0) y := by
      simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04]
      exact metricRm04_apply _ _
    have hK : (X.term i).S.scalar (0 : ℝ) y =
        metricScalarAt ((X.term i).S.metric 0) y := by
      simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar]
    simp only [Compactness.Foundations.FlowSequence.atTime, DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.atTime]
    intro n c v w
    have hh := h n c v w
    simp only [algebraicCurvatureOperatorQuadraticEval, algebraicCurvatureIdentityQuadraticEval,
      hval, hK] at hh ⊢
    exact hh
  have hnonnegative : SecLower P.limit.metric 0 Set.univ := by
    have hn := DifferentialGeometry.Geometry.Compactness.CheegerGromov.sectional_nonnegative_of_pointed_admissible_pinching
      P.convergence.metrics hcanonical hPhi (fun i => S.scalar (t i) (x i)) hpos
      (hscalar.comp P.strictMono.tendsto_atTop) hpin
    intro y _ v w
    have hvec : (fun i => ![v, w, w, v] i) = DifferentialGeometry.Geometry.Curvature.vec4 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) v w w v := by
      funext i
      fin_cases i <;> simp [DifferentialGeometry.Geometry.Curvature.vec4]
    simpa only [SecLower, zero_mul, metricRm04StandardAt_apply, hvec] using hn y v w
  refine ⟨P, hcanonical, hconnected, hcompact, hsourceconn, hnested,
    hcapture, hnonnegative, ?_, ?_⟩
  · exact DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.metricScalar_base_eq_one_of_canonical_metricConvergence P.maps hconv
      (fun i => highCurvatureFlowSequence_scalar_at_base
        hT S hS x t htmem htpos hpos (P.subseq i))
  · apply DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.metricScalar_le_one_of_canonical_metric_convergence
      (X.atTime 0) P.limit P.maps P.strictMono hconv
    filter_upwards with i y
    exact highCurvatureFlowSequence_scalar_le_one_of_pastMaximum
      hT S hS x t htmem htpos hpos hmax i 0
      ⟨neg_nonpos.mpr (mul_pos (htpos i) (hpos i)).le, le_rfl⟩ y

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end MaximalPointMetricLimit

section MaximalPointCompactness

open DifferentialGeometry.Geometry.Curvature.DimensionThree

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.DifferentialGeometry.Manifold ContDiff _root_.Topology ENNReal
open DifferentialGeometry.Geometry.Metric.Convergence

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M]

theorem highCurvatureFlowSequence_isAncientKappaSolution_of_convergesOn
    {T theta kappa : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hmax : ∀ i s, s ∈ Icc 0 (t i) → ∀ y : M,
      S.scalar s y ≤ S.scalar (t i) (x i))
    (htheta : 0 < theta) (htlower : ∀ᶠ i in atTop, theta ≤ t i)
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop)
    (hkappa : 0 < kappa) (hbelow : SpatiallyKappaNoncollapsedBelowScale S (RealTimeInterval.closedOpen 0 T hT) kappa 1)
    (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    (hconnected : ConnectedSpace P.M) (hcomplete : MetricComplete P)
    (f : ℕ → ℕ) (hf : StrictMono f)
    (F : Convergence.PointedRiemannianConvergenceMaps
      ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0) P f)
    (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M) (hzero : g 0 = P.metric)
    (hbase : metricScalarAt P.metric P.basepoint = 1)
    (hflow : IsSolutionOn (flowOn g) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (hconv : Compactness.Limits.ConvergesOn F (flowOn g) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) :
    IsAncientKappaSolution kappa (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.flowOfMetric DifferentialGeometry.Geometry.Neck.ancientTimeInterval P g hflow) ∧
      PointedFlowScalarAtBase (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.flowOfMetric DifferentialGeometry.Geometry.Neck.ancientTimeInterval P g hflow) 1 ∧
      PointedFlowScalarBounded (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.flowOfMetric DifferentialGeometry.Geometry.Neck.ancientTimeInterval P g hflow) 1 := by
  let X := highCurvatureFlowSequence hT S hS x t htmem htpos hpos
  let L := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.flowOfMetric DifferentialGeometry.Geometry.Neck.ancientTimeInterval P g hflow
  let SL := flowOn g
  obtain ⟨Phi, hPhi, hpinching⟩ :=
    exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) hT S hS (by simp [ThreeSpace])
  have hpin : ∀ i, PhiAlmostNonnegative (X.term i).S (X.interval i).carrier
      (DifferentialGeometry.Analysis.rescalePinchingFunction (S.scalar (t i) (x i)) Phi) := by
    intro i s hs y
    exact phiAlmostNonnegative_paraSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) S (hpos i)
      hpinching s (highCurvatureInterval_carrier_subset hT S x t htpos hpos htmem i hs) y
  have hbound : ∀ᶠ i in atTop, ∀ s ∈ (X.interval i).carrier,
      ∀ y : (X.term i).M, (X.term i).S.scalar s y ≤ 1 := by
    filter_upwards with i s hs y
    exact highCurvatureFlowSequence_scalar_le_one_of_pastMaximum
      hT S hS x t htmem htpos hpos hmax i s hs y
  have hsec : ∀ s ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier, SecLower (g s) 0 Set.univ := by
    intro s hs
    exact hconv.secLower_zero_of_admissible_pinching hf hPhi
      (fun i => S.scalar (t i) (x i)) hpos hscalar hpin hs
  have hscal : PointedFlowScalarBounded L 1 := by
    intro s hs y
    exact ⟨hconv.scalar_nonneg_of_admissible_pinching hf hPhi
      (fun i => S.scalar (t i) (x i)) hpos hscalar hpin hs y,
      hconv.scalar_le_of_eventually_le hf hbound hs y⟩
  have hrm : ∀ s ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier, ∀ y : P.M,
      Noncollapsing.FlowMetricBall.rmNormSq SL s y ≤ 3 := by
    intro s hs y
    simpa only [one_pow, mul_one] using
      hconv.rmNormSq_le_of_admissible_pinching_of_scalar_le hf hPhi
        (fun i => S.scalar (t i) (x i)) hpos hscalar hpin hbound hs y
  have hcomplete_zero : RiemannianMetricComplete (g 0) := by
    rw [hzero]
    exact ⟨MetricComplete.complete P hcomplete⟩
  have hcomplete_all : ∀ s ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier,
      MetricComplete (L.atTime s) := by
    intro s hs
    have hs0 : s ≤ 0 := hs
    have hc : RiemannianMetricComplete (g s) :=
      complete_of_curvature_bound SL hflow DifferentialGeometry.Geometry.Neck.ancient_carrier_window DifferentialGeometry.Geometry.Neck.ancient_regular_window
        (fun r hr y => hrm r hr.2 y)
        (show s ∈ Icc s 0 from ⟨le_rfl, hs0⟩)
        (show (0 : ℝ) ∈ Icc s 0 from ⟨hs0, le_rfl⟩) hcomplete_zero
    exact hc.complete
  have hnc : PointedFlowNoncollapsedAllScales L kappa := by
    intro time B hB
    obtain ⟨C, hcanonical⟩ := hconv.exists_canonical_metric_convergence time.2
    have hsource : ∀ᶠ i in atTop,
        MetricNoncollapsed ((X.atTime (time : ℝ)).obj i) kappa
          (Ioc 0 (Real.sqrt (S.scalar (t i) (x i)))) := by
      filter_upwards [high_curvature_interval_eventually_contains_closed_window
        S x t htpos hpos htheta htlower hscalar (-(time : ℝ))] with i hi
      have htime : (time : ℝ) ∈ (X.interval i).carrier :=
        hi.1 ⟨by simp, time.2⟩
      simpa only [mul_one] using highCurvatureFlowSequence_metricNoncollapsed
        hT S hS x t htmem htpos hpos hbelow i (time : ℝ) htime
    have hmetric : MetricNoncollapsed (L.atTime (time : ℝ)) kappa Set.univ :=
      by
        intro z r _hrscale hr hcurvature
        let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
        have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
        have hvolume := DifferentialGeometry.Geometry.Comparison.Noncollapse.tensor_noncollapsed_of_eventually_pointed_canonical_convergence
          C hcanonical (hcomplete_all (time : ℝ) time.2) kappa
          (by
            intro radius hradius
            filter_upwards [hf.tendsto_atTop.eventually hsource,
              ((Real.tendsto_sqrt_atTop.comp hscalar).comp hf.tendsto_atTop).eventually
                (eventually_ge_atTop radius)] with i hi hri y hcurv
            have hv := hi y radius ⟨hradius, hri⟩ hradius hcurv
            simpa only [hdim, ← ENNReal.ofReal_pow hradius.le,
              ← ENNReal.ofReal_mul hkappa.le] using hv)
          z r hr hcurvature
        simp only [hdim, ← ENNReal.ofReal_pow hr.le,
          ← ENNReal.ofReal_mul hkappa.le] at hvolume
        with_unfolding_all exact hvolume
    refine ⟨hkappa, ?_⟩
    have hvolume := hmetric B.center B.radius (mem_univ _) B.radius_pos hB
    have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
    rw [hdim, ← ENNReal.ofReal_pow B.radius_pos.le,
      ← ENNReal.ofReal_mul hkappa.le]
    exact hvolume
  have hop : ∀ s ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier,
      PointedFlowNonnegativeCurvatureOperator L s := by
    intro s hs y n c v w
    have ho := (secLower_iff_curvatureOperatorLowerBoundAt (g s)
      (by simp [ThreeSpace]) 0 Set.univ).mp (hsec s hs) y (mem_univ y) n c v w
    simp only [neg_zero, zero_mul, add_zero,
      algebraicCurvatureOperatorQuadraticEval, metricAlgebraicCurvatureTensorAt,
      tensor04StandardAt, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply] at ho ⊢
    with_unfolding_all exact ho
  have hb : PointedFlowScalarAtBase L 1 := by
    change metricScalarAt (g 0) P.basepoint = 1
    rw [hzero]
    exact hbase
  exact ⟨isAncientKappaSolution_of_limit L hkappa rfl rfl hconnected
    hcomplete_all hop hscal hnc hb, hb, hscal⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature.DimensionThree

open Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Topology

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)]

theorem maximal_point_slab_compactness_at_past_maximum
    {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (RealTimeInterval.closedOpen 0 T hT)) (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) :
    MaximalPointSlabCompactnessAtPastMaximum hT S hS o := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  obtain ⟨kappa, hkappa, hbelow⟩ :=
    spatial_no_local_collapsing (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) hT S hS hdim (rho := 1) one_pos
  refine ⟨kappa, hkappa, ?_⟩
  intro theta htheta x t htpos htmem hpos htlower hscalar hmax
  let X := highCurvatureFlowSequence hT S hS x t htmem htpos hpos
  have htlow : ∀ᶠ i in atTop, theta ≤ t i := Filter.Eventually.of_forall htlower
  obtain ⟨P, hcanonical, hconnected, hprecompact, hsourceconn, hnested,
    hcapture, hnonnegative, hbase, _hscalarbound⟩ :=
    exists_highCurvatureFlowSequence_terminal_metric_limit
      hT S hS x t htmem htpos hpos hmax htheta htlow hscalar
  have hzero : ∀ i, 0 ∈ (X.interval i).carrier := by
    intro i
    exact ⟨neg_nonpos.mpr (mul_pos (htpos i) (hpos i)).le, le_rfl⟩
  have hwindow : ∀ A : ℝ, ∀ᶠ i in atTop,
      Icc (-A) 0 ⊆ (X.interval i).carrier ∧ Ioo (-A) 0 ⊆ (X.interval i).regular :=
    high_curvature_interval_eventually_contains_closed_window
      S x t htpos hpos htheta htlow hscalar
  have hcurv := highCurvatureFlowSequence_rmNormSq_eventually_le_of_past_scalar_maximum
    hT S hS x t htmem htpos hpos hmax hscalar
  obtain ⟨bf, hsrc, htgt, ⟨co⟩⟩ :=
    P.exists_halfLineMetricConvergenceData_of_expanding_windows
      hcanonical hconnected hprecompact hsourceconn hnested hcapture hnonnegative
      hzero hwindow hcurv
  have hflow := P.isSolutionOn_of_halfLineMetricConvergenceData
    hcanonical hconnected hprecompact hsourceconn hnested hcapture hnonnegative
    hzero hwindow hcurv co
  have hconv := P.convergesOn_of_halfLineMetricConvergenceData
    hcanonical hconnected hprecompact hsourceconn hnested hcapture hnonnegative
    hzero hwindow hcurv co
  have hgzero := P.terminal_metric_eq_of_halfLineMetricConvergenceData hcanonical hzero co
  let L := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.flowOfMetric DifferentialGeometry.Geometry.Neck.ancientTimeInterval P.limit co.gInf hflow
  let G := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps P.maps co.φ co.strictMono
  have hGconn : ∀ i, IsPreconnected (G.partialDiffeomorph i).source :=
    fun i => (hsourceconn (co.φ i)).2
  obtain ⟨k, hk, ori, hor⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_subsequence_preserves_tangentOrientation G hGconn (fun _ => o)
  let H := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps G k hk
  have hconvH : Compactness.Limits.ConvergesOn H (flowOn co.gInf) DifferentialGeometry.Geometry.Neck.ancientTimeInterval :=
    convergesOn_subsequence hconv hk
  let phi : ℕ → ℕ := (P.subseq ∘ co.φ) ∘ k
  have hphi : StrictMono phi := (P.strictMono.comp co.strictMono).comp hk
  let F : Convergence.PointedRiemannianConvergenceMaps (X.atTime 0) (L.atTime 0) phi :=
    X.sliceMaps H co.gInf 0
  obtain ⟨hanc, hb, _hbounded⟩ := highCurvatureFlowSequence_isAncientKappaSolution_of_convergesOn
    hT S hS x t htmem htpos hpos hmax htheta htlow hscalar hkappa hbelow
    P.limit hconnected P.limit_complete phi hphi H co.gInf hgzero hbase hflow hconvH
  refine ⟨L, phi, F, hphi, hanc, hb, ?_, ?_, ?_, ori, ?_⟩
  · intro s hs
    obtain ⟨C, hC⟩ := hconvH.exists_canonical_metric_convergence hs
    refine ⟨X.sliceMaps H co.gInf s, ?_⟩
    intro K hK
    have h := C.converges K hK 2
    rwa [show C.domain = CanonicalMetricCompactness.canonicalSourceData
      (X.sliceMaps H co.gInf s) from funext hC] at h
  · intro K hK A hA order eta heta
    exact (hconvH K hK (-A) 0 (neg_nonpos.mpr hA.le)
      (fun _ hs => hs.2) order eta heta).mono fun _ hi => hi.2
  · intro r hr
    exact (co.strictMono.comp hk).tendsto_atTop.eventually (hcapture r hr)
  · intro i y hy
    exact hor i y hy

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
end MaximalPointCompactness

section MaximalPointSingularityModel

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.DifferentialGeometry.Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem maximal_point_singularity_model [CompactSpace M] [ConnectedSpace M]
    [T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)] {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (RealTimeInterval.closedOpen 0 T hT)) (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) :
    ∃ kappa : ℝ, 0 < kappa ∧ ∀ theta : ℝ, 0 < theta →
      ∀ (x : ℕ → M) (t : ℕ → ℝ), (∀ i, t i ∈ Set.Ico theta T) →
        (∀ i s, s ∈ Set.Icc 0 (t i) → ∀ y, S.scalar s y ≤ S.scalar (t i) (x i)) →
        Filter.Tendsto (fun i => S.scalar (t i) (x i)) Filter.atTop Filter.atTop →
        ∃ L : BlowupLimit S (RealTimeInterval.closedOpen 0 T hT) o kappa x t, PointedFlowScalarBounded L.model 1 := by
  exact maximal_point_singularity_model_of_atPastMaximum hT S hS o
    (maximal_point_slab_compactness_at_past_maximum hT S hS o)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end MaximalPointSingularityModel
