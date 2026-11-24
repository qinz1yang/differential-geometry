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

@[expose] public section

section

open DifferentialGeometry.RicciFlow.Surgery.Topology

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem StaticTerminalLimit.terminal_metric_eq_of_bumpMetricConvergence
    {X : FlowSequence.{u}} {depthBound : ℝ} (L : StaticTerminalLimit X depthBound)
    {width : ℝ} (hw : 0 < width) (hwd : width < depthBound)
    (bf : BumpFamily (pointedCGHMapsOfManifold
      (L.windowSequence (hw.le.trans hwd.le)) L.space L.subseq L.maps))
    (hsrc : SourceIsSigmaCompact (pointedCGHMapsOfManifold
      (L.windowSequence (hw.le.trans hwd.le)) L.space L.subseq L.maps))
    (htgt : TargetIsSigmaCompact (pointedCGHMapsOfManifold
      (L.windowSequence (hw.le.trans hwd.le)) L.space L.subseq L.maps))
    {rho : ℕ → ℕ} (hrho : StrictMono rho) {g : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel L.space.M}
    (hconv : BumpMetricConvergence (pointedCGHMapsOfManifold
      (L.windowSequence (hw.le.trans hwd.le)) L.space L.subseq L.maps)
      L.space.metric bf hsrc htgt rho g (-width) 0) :
    g 0 = L.space.metric := by
  let Y := L.windowSequence (hw.le.trans hwd.le)
  let Phi := pointedCGHMapsOfManifold Y L.space L.subseq L.maps
  let co : FlowMetricConvergenceData Phi L.space.metric bf hsrc htgt (-width) 0 := {
    φ := rho
    strictMono := hrho
    gInf := g
    convergence := hconv.convergence
    convergencePt := hconv.convergencePt }
  apply gInf_zero_eq Phi L.space.metric bf hsrc htgt (-width) 0 co
    ⟨by linarith, le_rfl⟩ L.space.metric
  intro x v w epsilon hepsilon
  have hconv0 : ∀ K : Set L.space.M, IsCompact K →
      metricSourceConvergesOn (I := Topology.Manifold.ThreeSpaceModel) L.maps
        (CanonicalMetricCompactness.canonicalSourceData L.maps) K 0 := by
    intro K hK
    have h := L.converges.converges K hK 0
    rwa [show L.converges.domain = CanonicalMetricCompactness.canonicalSourceData L.maps
      from funext L.canonical_domains] at h
  have hh := pointed_metric_inner_tendsto hconv0 x v w
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hh epsilon hepsilon
  refine ⟨N, ?_⟩
  intro i hi hx
  rw [KappaSolutions.pointed_srcMetric_inner_eq_pullback]
  exact (Real.dist_eq _ _ ▸ hN i hi)

theorem StaticTerminalLimit.isSolutionOn_of_bumpMetricConvergence
    {X : FlowSequence.{u}} {depthBound : ℝ} (L : StaticTerminalLimit X depthBound)
    {width : ℝ} (hw : 0 < width) (hwd : width < depthBound)
    (bf : BumpFamily (pointedCGHMapsOfManifold
      (L.windowSequence (hw.le.trans hwd.le)) L.space L.subseq L.maps))
    (hsrc : SourceIsSigmaCompact (pointedCGHMapsOfManifold
      (L.windowSequence (hw.le.trans hwd.le)) L.space L.subseq L.maps))
    (htgt : TargetIsSigmaCompact (pointedCGHMapsOfManifold
      (L.windowSequence (hw.le.trans hwd.le)) L.space L.subseq L.maps))
    {rho : ℕ → ℕ} (hrho : StrictMono rho) {g : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel L.space.M}
    (hconv : BumpMetricConvergence (pointedCGHMapsOfManifold
      (L.windowSequence (hw.le.trans hwd.le)) L.space L.subseq L.maps)
      L.space.metric bf hsrc htgt rho g (-width) 0) :
    IsSolutionOn (flowOn (N := L.space.M)
      (RealTimeInterval.closed (-width) 0 (by linarith)) g) := by
  let Y := L.windowSequence (hw.le.trans hwd.le)
  let Phi := pointedCGHMapsOfManifold Y L.space L.subseq L.maps
  let co : FlowMetricConvergenceData Phi L.space.metric bf hsrc htgt (-width) 0 := {
    φ := rho
    strictMono := hrho
    gInf := g
    convergence := hconv.convergence
    convergencePt := hconv.convergencePt }
  apply FlowMetricConvergenceData.isSolutionOn_closed_interval (X := Y) (Φ := Phi)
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
  obtain ⟨C, _hC, hbound⟩ := exists_metric_extension_time_lipschitz_constant_on_closed_interval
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
open DifferentialGeometry.RicciFlow.Surgery.Topology

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem StaticTerminalLimit.slabComparison_of_bumpMetricConvergence
    {X : FlowSequence.{u}} {depthBound : ℝ} (L : StaticTerminalLimit X depthBound)
    {width : ℝ} (hw : 0 < width) (hwd : width < depthBound)
    (bf : BumpFamily (pointedCGHMapsOfManifold
      (L.windowSequence (hw.le.trans hwd.le)) L.space L.subseq L.maps))
    (hsrc : SourceIsSigmaCompact (pointedCGHMapsOfManifold
      (L.windowSequence (hw.le.trans hwd.le)) L.space L.subseq L.maps))
    (htgt : TargetIsSigmaCompact (pointedCGHMapsOfManifold
      (L.windowSequence (hw.le.trans hwd.le)) L.space L.subseq L.maps))
    {rho : ℕ → ℕ} (hrho : StrictMono rho) {g : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel L.space.M}
    (hconv : BumpMetricConvergence (pointedCGHMapsOfManifold
      (L.windowSequence (hw.le.trans hwd.le)) L.space L.subseq L.maps)
      L.space.metric bf hsrc htgt rho g (-width) 0)
    {delta : ℝ} (hd : 0 < delta) (hdw : delta < width) :
    SlabComparison L delta rho g := by
  let Y := L.windowSequence (hw.le.trans hwd.le)
  let Phi := pointedCGHMapsOfManifold Y L.space L.subseq L.maps
  let S := flowOn (N := L.space.M) (RealTimeInterval.closed (-width) 0 (by linarith)) g
  have hS : IsSolutionOn S := L.isSolutionOn_of_bumpMetricConvergence hw hwd
    bf hsrc htgt hrho hconv
  intro K hK a b hab hsub order epsilon hepsilon
  exact BumpMetricConvergence.eventually_metric_comparison Phi L.space.metric bf hsrc htgt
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

theorem StaticTerminalLimit.exists_slab_solution
    {X : FlowSequence.{u}} {depthBound : ℝ} (L : StaticTerminalLimit X depthBound)
    {delta : ℝ} (hd : 0 < delta) (hdd : delta < depthBound) :
    ∃ g : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel L.space.M,
      IsSlabLimit L delta hd g ∧ IsSolutionOn (flowOn (N := L.space.M)
        (RealTimeInterval.closed (-delta) 0 (by linarith)) g) := by
  let width := (delta + depthBound) / 2
  have hdw : delta < width := by dsimp only [width]; linarith
  have hw : 0 < width := hd.trans hdw
  have hwd : width < depthBound := by dsimp only [width]; linarith
  obtain ⟨bf, hsrc, htgt, rho, hrho, g, hconv⟩ := L.exists_bumpMetricConvergence_on_window hw hwd
  have hzero := L.terminal_metric_eq_of_bumpMetricConvergence hw hwd bf hsrc htgt hrho hconv
  have hflow := L.isSolutionOn_of_bumpMetricConvergence hw hwd bf hsrc htgt hrho hconv
  have hcomp := L.slabComparison_of_bumpMetricConvergence hw hwd bf hsrc htgt hrho hconv hd hdw
  refine ⟨g, isSlabLimit_of_slabComparison L hd hdd.le hrho hzero hcomp, ?_⟩
  apply isSolutionOn_timeRestrict hflow
  · intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  · intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩

theorem StaticTerminalLimit.slab_limit_exists
    {X : FlowSequence.{u}} {depthBound : ℝ} (L : StaticTerminalLimit X depthBound)
    {delta : ℝ} (hd : 0 < delta) (hdd : delta < depthBound) :
    SlabLimitExists L delta := by
  obtain ⟨g, ⟨hg0, rho, hrho, hconv⟩, _hflow⟩ := L.exists_slab_solution hd hdd
  refine ⟨g, hg0, rho, hrho, ?_⟩
  intro K hK a b hab hsub order epsilon hepsilon
  exact (hconv K hK a b hab hsub order epsilon hepsilon).mono fun _ hi => hi.2.2

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

open DifferentialGeometry.RicciFlow.Surgery.Topology

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.DifferentialGeometry.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem _root_.DifferentialGeometry.CheegerGromovCompactness.MetricCompactLimit.convergesOn_of_halfLineMetricConvergenceData
    {X : FlowSequence.{u}} (P : MetricCompactLimit (X.atTime 0))
    (hcanonical : ∀ k, P.convergence.metrics.domain k =
      CanonicalMetricCompactness.canonicalSourceData P.maps k)
    (hconnected : ConnectedSpace P.limit.M)
    (hprecompact : ∀ i, IsCompact (closure (P.maps.source i)))
    (hsourceconn : ∀ i, IsConnected (P.maps.source i))
    (hnested : ∀ i, closure (P.maps.source i) ⊆ P.maps.source (i + 1))
    (hcapture : MetricSourceCapture P.maps)
    (hnonnegative : SecLower P.limit.metric 0 Set.univ)
    (hzero : ∀ i, 0 ∈ (X.interval i).carrier)
    (hwindow : ∀ A : ℝ, ∀ᶠ i in atTop,
      Icc (-A) 0 ⊆ (X.interval i).carrier ∧ Ioo (-A) 0 ⊆ (X.interval i).regular)
    {C : ℝ} (hcurv : ∀ᶠ i in atTop, ∀ t ∈ (X.interval i).carrier,
      ∀ y, PointedFlowData.rmNormSq (X.term i) t y ≤ C)
    {bf : BumpFamily (FlowSequence.singletonTimeMaps P.maps 0 hzero)}
    {hsrc : SourceIsSigmaCompact (FlowSequence.singletonTimeMaps P.maps 0 hzero)}
    {htgt : TargetIsSigmaCompact (FlowSequence.singletonTimeMaps P.maps 0 hzero)}
    (co : HalfLineMetricConvergenceData (FlowSequence.singletonTimeMaps P.maps 0 hzero)
      P.limit.metric bf hsrc htgt) :
    ConvergesOn (subsequenceMaps P.maps co.φ co.strictMono)
      (flowOn (N := P.limit.M) ancientTimeInterval co.gInf) := by
  apply convergesOn_of_eventually_metricComparisonOn
    (subsequenceMaps P.maps co.φ co.strictMono)
    (flowOn (N := P.limit.M) ancientTimeInterval co.gInf)
  · intro a b hab hsub
    have hb : b ≤ 0 := by
      simpa only [ancientTimeInterval_carrier, mem_Iic] using hsub (right_mem_Icc.mpr hab)
    filter_upwards [(P.strictMono.comp co.strictMono).tendsto_atTop.eventually
      (hwindow (|a| + 1))] with i hi
    intro t ht
    exact hi.1 ⟨by linarith [neg_le_abs a, ht.1], ht.2.trans hb⟩
  · intro K hK a b hab hsub order epsilon hepsilon
    have hb : b ≤ 0 := by
      simpa only [ancientTimeInterval_carrier, mem_Iic] using hsub (right_mem_Icc.mpr hab)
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
    let L := MetricCompactLimit.staticTerminalLimitOfWindow P hcanonical hconnected
      hprecompact hsourceconn hnested hcapture hnonnegative k hk hcarrier hregular hcurv
    obtain ⟨cg, ksrc, ktgt, hconv⟩ :=
      MetricCompactLimit.window_bumpMetricConvergence_of_halfLine P hcanonical hconnected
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

theorem _root_.DifferentialGeometry.CheegerGromovCompactness.MetricCompactLimit.isSolutionOn_of_halfLineMetricConvergenceData
    {X : FlowSequence.{u}} (P : MetricCompactLimit (X.atTime 0))
    (hcanonical : ∀ k, P.convergence.metrics.domain k =
      CanonicalMetricCompactness.canonicalSourceData P.maps k)
    (hconnected : ConnectedSpace P.limit.M)
    (hprecompact : ∀ i, IsCompact (closure (P.maps.source i)))
    (hsourceconn : ∀ i, IsConnected (P.maps.source i))
    (hnested : ∀ i, closure (P.maps.source i) ⊆ P.maps.source (i + 1))
    (hcapture : MetricSourceCapture P.maps)
    (hnonnegative : SecLower P.limit.metric 0 Set.univ)
    (hzero : ∀ i, 0 ∈ (X.interval i).carrier)
    (hwindow : ∀ A : ℝ, ∀ᶠ i in atTop,
      Icc (-A) 0 ⊆ (X.interval i).carrier ∧ Ioo (-A) 0 ⊆ (X.interval i).regular)
    {C : ℝ} (hcurv : ∀ᶠ i in atTop, ∀ t ∈ (X.interval i).carrier,
      ∀ y, PointedFlowData.rmNormSq (X.term i) t y ≤ C)
    {bf : BumpFamily (FlowSequence.singletonTimeMaps P.maps 0 hzero)}
    {hsrc : SourceIsSigmaCompact (FlowSequence.singletonTimeMaps P.maps 0 hzero)}
    {htgt : TargetIsSigmaCompact (FlowSequence.singletonTimeMaps P.maps 0 hzero)}
    (co : HalfLineMetricConvergenceData (FlowSequence.singletonTimeMaps P.maps 0 hzero)
      P.limit.metric bf hsrc htgt) :
    IsSolutionOn (flowOn (N := P.limit.M) ancientTimeInterval co.gInf) := by
  apply isSolutionOn_of_closed_backward_windows
    (flowOn (N := P.limit.M) ancientTimeInterval co.gInf)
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
  let L := MetricCompactLimit.staticTerminalLimitOfWindow P hcanonical hconnected
    hprecompact hsourceconn hnested hcapture hnonnegative k hk hcarrier hregular hcurv
  obtain ⟨cg, ksrc, ktgt, hconv⟩ :=
    MetricCompactLimit.window_bumpMetricConvergence_of_halfLine P hcanonical hconnected
      hprecompact hsourceconn hnested hcapture hnonnegative hzero co hw hwd N
      hcarrier hregular hcurv
  have hflow := L.isSolutionOn_of_bumpMetricConvergence hw hwd
    cg ksrc ktgt strictMono_id hconv
  apply isSolutionOn_timeRestrict hflow
  · intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  · intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩

theorem _root_.DifferentialGeometry.CheegerGromovCompactness.MetricCompactLimit.terminal_metric_eq_of_halfLineMetricConvergenceData
    {X : FlowSequence.{u}} (P : MetricCompactLimit (X.atTime 0))
    (hcanonical : ∀ k, P.convergence.metrics.domain k =
      CanonicalMetricCompactness.canonicalSourceData P.maps k)
    (hzero : ∀ i, 0 ∈ (X.interval i).carrier)
    {bf : BumpFamily (FlowSequence.singletonTimeMaps P.maps 0 hzero)}
    {hsrc : SourceIsSigmaCompact (FlowSequence.singletonTimeMaps P.maps 0 hzero)}
    {htgt : TargetIsSigmaCompact (FlowSequence.singletonTimeMaps P.maps 0 hzero)}
    (co : HalfLineMetricConvergenceData (FlowSequence.singletonTimeMaps P.maps 0 hzero)
      P.limit.metric bf hsrc htgt) :
    co.gInf 0 = P.limit.metric := by
  let Φ := FlowSequence.singletonTimeMaps P.maps 0 hzero
  let coZero : FlowMetricConvergenceData Φ P.limit.metric bf hsrc htgt 0 0 := {
    φ := co.φ
    strictMono := co.strictMono
    gInf := co.gInf
    convergence := by simpa only [Nat.cast_zero, neg_zero] using (co.convergenceOn 0).convergence
    convergencePt := by simpa only [Nat.cast_zero, neg_zero] using (co.convergenceOn 0).convergencePt }
  apply gInf_zero_eq Φ P.limit.metric bf hsrc htgt 0 0 coZero
    ⟨le_rfl, le_rfl⟩ P.limit.metric
  intro x v w epsilon hepsilon
  have hconv0 : ∀ K : Set P.limit.M, IsCompact K →
      metricSourceConvergesOn P.maps
        (CanonicalMetricCompactness.canonicalSourceData P.maps) K 0 := by
    intro K hK
    have h := P.convergence.metrics.converges K hK 0
    rwa [show P.convergence.metrics.domain = CanonicalMetricCompactness.canonicalSourceData P.maps
      from funext hcanonical] at h
  have hh := pointed_metric_inner_tendsto hconv0 x v w
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hh epsilon hepsilon
  refine ⟨N, fun i hi hx => ?_⟩
  rw [KappaSolutions.pointed_srcMetric_inner_eq_pullback]
  exact (Real.dist_eq _ _ ▸ hN i hi)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end

section MaximalPointMetricLimit

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle Topology.Manifold.ThreeSpaceModel M)]

private theorem _root_.DifferentialGeometry.Geometry.Neck.terminal_metric_lower_of_quadratic_control
    (a b : ℝ) (h : -(1 / 2 * a) ≤ b - a) (hnn : 0 ≤ a) : a ≤ 2 ^ 2 * b := by
  linarith only [h, hnn]

theorem exists_highCurvatureFlowSequence_terminal_metric_limit
    {T theta : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (hS : IsSolutionOn S) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hmax : ∀ i s, s ∈ Icc 0 (t i) → ∀ y : M,
      S.scalar s y ≤ S.scalar (t i) (x i))
    (htheta : 0 < theta) (htlower : ∀ᶠ i in atTop, theta ≤ t i)
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop) :
    ∃ P : MetricCompactLimit
      ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0),
      (∀ k, P.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData P.maps k) ∧
      ConnectedSpace P.limit.M ∧
      (∀ n, IsCompact (closure (P.maps.source n))) ∧
      (∀ n, IsConnected (P.maps.source n)) ∧
      (∀ n, closure (P.maps.source n) ⊆ P.maps.source (n + 1)) ∧
      MetricSourceCapture P.maps ∧
      SecLower P.limit.metric 0 Set.univ ∧
      metricScalarAt (I := Topology.Manifold.ThreeSpaceModel) P.limit.metric P.limit.basepoint = 1 ∧
      (∀ y : P.limit.M, metricScalarAt (I := Topology.Manifold.ThreeSpaceModel) P.limit.metric y ≤ 1) := by
  let X := highCurvatureFlowSequence hT S hS x t htmem htpos hpos
  have hcomplete : SeqMetricComplete (X.atTime 0) := by
    refine ⟨fun i => ?_⟩
    let : CompactSpace (X.term i).M := ‹CompactSpace M›
    exact (RiemannianMetricComplete.of_compact ((X.term i).S.base.metric 0)).complete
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
      metricSourceConvergesOn P.maps
        (CanonicalMetricCompactness.canonicalSourceData P.maps) K 2 := by
    intro K hK
    have hd : P.convergence.metrics.domain =
        CanonicalMetricCompactness.canonicalSourceData P.maps := funext hcanonical
    rw [← hd]
    exact P.convergence.metrics.converges K hK 2
  have hcapture : MetricSourceCapture P.maps := by
    apply metricSourceCapture_of_metric_lower_crossModel P.maps P.limit_complete
      (L := 2) (by norm_num)
    intro R _hR
    have hclosed : IsCompact (riemannianClosedBallOf P.limit.metric P.limit.basepoint R) :=
      RiemannianMetricComplete.closedEBall_isCompact
        ⟨MetricComplete.complete P.limit P.limit_complete⟩ P.limit.basepoint R
    obtain ⟨N, hN⟩ := DifferentialGeometry.CheegerGromovCompactness.exists_pointed_full_ambient_quadratic_control
      P.convergence.metrics hreference _ hclosed (1 / 2) (by norm_num)
    filter_upwards [eventually_ge_atTop N] with i hi
    refine ⟨(hN i hi).1, ?_⟩
    intro y hy v
    have h := (abs_le.mp ((hN i hi).2 y hy v)).1
    have hnn := HasCurvDerivBound.inner_self_nonneg P.limit.metric y v
    change P.limit.metric.inner y v v ≤ 2 ^ 2 *
      ((X.atTime 0).obj (P.subseq i)).metric.inner
        (P.maps.map i y) (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (P.maps.map i) y v)
        (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (P.maps.map i) y v)
    exact _root_.DifferentialGeometry.Geometry.Neck.terminal_metric_lower_of_quadratic_control _ _ h hnn
  obtain ⟨Phi, hPhi, hpinching⟩ :=
    exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen
      (I := Topology.Manifold.ThreeSpaceModel) hT S hS (by simp [ThreeSpace])
  have hpin : ∀ i (y : ((X.atTime 0).obj i).M),
      curvatureOperatorLowerBoundAt ((X.atTime 0).obj i).metric y
        (metricAlgebraicCurvatureTensorAt ((X.atTime 0).obj i).metric y)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (S.scalar (t i) (x i)) Phi
          (metricScalarAt ((X.atTime 0).obj i).metric y)) := by
    intro i y
    have hzero : 0 ∈ (highCurvatureInterval hT S x t htpos hpos i).carrier :=
      ⟨neg_nonpos.mpr (mul_pos (htpos i) (hpos i)).le, le_rfl⟩
    have hpar := phiAlmostNonnegative_paraSolution (I := Topology.Manifold.ThreeSpaceModel) S (hpos i) (htmem i) hpinching
    have h : curvatureOperatorLowerBoundAt ((X.term i).S.base.metric 0) y
        ⟨(X.term i).S.base.rm04 0 y,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := Topology.Manifold.ThreeSpaceModel) ((X.term i).S.base.metric 0) y⟩
        (DifferentialGeometry.Analysis.rescalePinchingFunction (S.scalar (t i) (x i)) Phi ((X.term i).S.scalar 0 y)) :=
      hpar 0 (highCurvatureInterval_carrier_subset hT S x t htpos hpos htmem i hzero) y
    have hval : ((X.term i).S.base.rm04 (0 : ℝ)) y =
        metricRm04At ((X.term i).S.base.metric 0) y := by
      simp only [SolutionFamily.rm04]
      exact metricRm04_apply _ _
    have hK : (X.term i).S.scalar (0 : ℝ) y =
        metricScalarAt ((X.term i).S.base.metric 0) y := by
      simp only [SolutionOn.scalar, SolutionFamily.scalar]
    simp only [FlowSequence.atTime, PointedFlowData.atTime, SolutionOn.family_metric]
    intro n c v w
    have hh := h n c v w
    simp only [algebraicCurvatureOperatorQuadraticEval, algebraicCurvatureIdentityQuadraticEval,
      hval, hK] at hh ⊢
    exact hh
  have hnonnegative : SecLower P.limit.metric 0 Set.univ := by
    have hn := sectional_nonnegative_of_pointed_admissible_pinching
      P.convergence.metrics hcanonical hPhi (fun i => S.scalar (t i) (x i)) hpos
      (hscalar.comp P.strictMono.tendsto_atTop) hpin
    intro y _ v w
    have hvec : (fun i => ![v, w, w, v] i) = DifferentialGeometry.Geometry.Curvature.vec4 (I := Topology.Manifold.ThreeSpaceModel) v w w v := by
      funext i
      fin_cases i <;> simp [DifferentialGeometry.Geometry.Curvature.vec4]
    simpa only [SecLower, zero_mul, metricRm04StandardAt_apply, hvec] using hn y v w
  refine ⟨P, hcanonical, hconnected, hcompact, hsourceconn, hnested,
    hcapture, hnonnegative, ?_, ?_⟩
  · exact metricScalar_base_eq_one_of_canonical_metricConvergence P.maps hconv
      (fun i => highCurvatureFlowSequence_scalar_at_base
        hT S hS x t htmem htpos hpos (P.subseq i))
  · apply metricScalar_le_one_of_canonical_metric_convergence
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

open Set Filter DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.DifferentialGeometry.Manifold ContDiff _root_.Topology ENNReal
open DifferentialGeometry.Geometry.Metric.Convergence

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M]

theorem highCurvatureFlowSequence_isAncientKappaSolution_of_convergesOn
    {T theta kappa : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (hS : IsSolutionOn S) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hmax : ∀ i s, s ∈ Icc 0 (t i) → ∀ y : M,
      S.scalar s y ≤ S.scalar (t i) (x i))
    (htheta : 0 < theta) (htlower : ∀ᶠ i in atTop, theta ≤ t i)
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop)
    (hkappa : 0 < kappa) (hbelow : SpatiallyKappaNoncollapsedBelowScale S kappa 1)
    (P : PointedRiemannianManifold.{u, 0, 0} Topology.Manifold.ThreeSpaceModel)
    (hconnected : ConnectedSpace P.M) (hcomplete : MetricComplete P)
    (f : ℕ → ℕ) (hf : StrictMono f)
    (F : PointedRiemannianConvergenceMaps
      ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0) P f)
    (g : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P.M) (hzero : g 0 = P.metric)
    (hbase : metricScalarAt P.metric P.basepoint = 1)
    (hflow : IsSolutionOn (flowOn ancientTimeInterval g))
    (hconv : ConvergesOn F (flowOn ancientTimeInterval g)) :
    IsAncientKappaSolution kappa (flowOfMetric ancientTimeInterval P g hflow) ∧
      PointedFlowScalarAtBase (flowOfMetric ancientTimeInterval P g hflow) 1 ∧
      PointedFlowScalarBounded (flowOfMetric ancientTimeInterval P g hflow) 1 := by
  let X := highCurvatureFlowSequence hT S hS x t htmem htpos hpos
  let L := flowOfMetric ancientTimeInterval P g hflow
  let SL := flowOn ancientTimeInterval g
  obtain ⟨Phi, hPhi, hpinching⟩ :=
    exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen
      (I := Topology.Manifold.ThreeSpaceModel) hT S hS (by simp [ThreeSpace])
  have hpin : ∀ i, PhiAlmostNonnegative (X.term i).S (X.interval i).carrier
      (DifferentialGeometry.Analysis.rescalePinchingFunction (S.scalar (t i) (x i)) Phi) := by
    intro i s hs y
    exact phiAlmostNonnegative_paraSolution (I := Topology.Manifold.ThreeSpaceModel) S (hpos i) (htmem i)
      hpinching s (highCurvatureInterval_carrier_subset hT S x t htpos hpos htmem i hs) y
  have hbound : ∀ᶠ i in atTop, ∀ s ∈ (X.interval i).carrier,
      ∀ y : (X.term i).M, (X.term i).S.scalar s y ≤ 1 := by
    filter_upwards with i s hs y
    exact highCurvatureFlowSequence_scalar_le_one_of_pastMaximum
      hT S hS x t htmem htpos hpos hmax i s hs y
  have hsec : ∀ s ∈ ancientTimeInterval.carrier, SecLower (g s) 0 Set.univ := by
    intro s hs
    exact hconv.secLower_zero_of_admissible_pinching hf hPhi
      (fun i => S.scalar (t i) (x i)) hpos hscalar hpin hs
  have hscal : PointedFlowScalarBounded L 1 := by
    intro s hs y
    exact ⟨hconv.scalar_nonneg_of_admissible_pinching hf hPhi
      (fun i => S.scalar (t i) (x i)) hpos hscalar hpin hs y,
      hconv.scalar_le_of_eventually_le hf hbound hs y⟩
  have hrm : ∀ s ∈ ancientTimeInterval.carrier, ∀ y : P.M,
      FlowMetricBall.rmNormSq SL s y ≤ 3 := by
    intro s hs y
    simpa only [one_pow, mul_one] using
      hconv.rmNormSq_le_of_admissible_pinching_of_scalar_le hf hPhi
        (fun i => S.scalar (t i) (x i)) hpos hscalar hpin hbound hs y
  have hcomplete_zero : RiemannianMetricComplete (g 0) := by
    rw [hzero]
    exact ⟨MetricComplete.complete P hcomplete⟩
  have hcomplete_all : ∀ s ∈ ancientTimeInterval.carrier,
      MetricComplete (L.atTime s) := by
    intro s hs
    have hs0 : s ≤ 0 := hs
    have hc : RiemannianMetricComplete (g s) :=
      complete_of_curvature_bound SL hflow ancient_carrier_window ancient_regular_window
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
        hT S x t htpos hpos htheta htlower hscalar (-(time : ℝ))] with i hi
      have htime : (time : ℝ) ∈ (X.interval i).carrier :=
        hi.1 ⟨by simp, time.2⟩
      simpa only [mul_one] using highCurvatureFlowSequence_metricNoncollapsed
        hT S hS x t htmem htpos hpos hbelow i (time : ℝ) htime
    have hmetric : MetricNoncollapsed (L.atTime (time : ℝ)) kappa Set.univ :=
      by
        intro z r _hrscale hr hcurvature
        let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
        have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
        have hvolume := KappaSolutions.tensor_noncollapsed_of_eventually_pointed_canonical_convergence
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
  have hop : ∀ s ∈ ancientTimeInterval.carrier,
      PointedFlowNonnegativeCurvatureOperator L s := by
    intro s hs y n c v w
    have ho := (secLower_iff_curvatureOperatorLowerBoundAt (g s)
      (by simp [ThreeSpace]) 0 Set.univ).mp (hsec s hs) y (mem_univ y) n c v w
    simp only [neg_zero, zero_mul, add_zero,
      algebraicCurvatureOperatorQuadraticEval, metricAlgebraicCurvatureTensorAt,
      tensor04StandardAt, SolutionFamily.rm04, metricRm04_apply] at ho ⊢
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
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle Topology.Manifold.ThreeSpaceModel M)]

theorem maximal_point_slab_compactness_at_past_maximum
    {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (hS : IsSolutionOn S) (o : TangentOrientationSection M) :
    MaximalPointSlabCompactnessAtPastMaximum hT S hS o := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  obtain ⟨kappa, hkappa, hbelow⟩ :=
    spatial_no_local_collapsing (I := Topology.Manifold.ThreeSpaceModel) hT S hS hdim (rho := 1) one_pos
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
      hT S x t htpos hpos htheta htlow hscalar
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
  let L := flowOfMetric ancientTimeInterval P.limit co.gInf hflow
  let G := subsequenceMaps P.maps co.φ co.strictMono
  have hGconn : ∀ i, IsPreconnected (G.partialDiffeomorph i).source :=
    fun i => (hsourceconn (co.φ i)).2
  obtain ⟨k, hk, ori, hor⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_subsequence_preserves_tangentOrientation G hGconn (fun _ => o)
  let H := subsequenceMaps G k hk
  have hconvH : ConvergesOn H (flowOn ancientTimeInterval co.gInf) :=
    convergesOn_subsequence hconv hk
  let phi : ℕ → ℕ := (P.subseq ∘ co.φ) ∘ k
  have hphi : StrictMono phi := (P.strictMono.comp co.strictMono).comp hk
  let F : PointedRiemannianConvergenceMaps (X.atTime 0) (L.atTime 0) phi :=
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
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.DifferentialGeometry.Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem maximal_point_singularity_model [CompactSpace M] [ConnectedSpace M]
    [T2Space (TangentBundle Topology.Manifold.ThreeSpaceModel M)] {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (hS : IsSolutionOn S) (o : TangentOrientationSection M) :
    ∃ kappa : ℝ, 0 < kappa ∧ ∀ theta : ℝ, 0 < theta →
      ∀ (x : ℕ → M) (t : ℕ → ℝ), (∀ i, t i ∈ Set.Ico theta T) →
        (∀ i s, s ∈ Set.Icc 0 (t i) → ∀ y, S.scalar s y ≤ S.scalar (t i) (x i)) →
        Filter.Tendsto (fun i => S.scalar (t i) (x i)) Filter.atTop Filter.atTop →
        ∃ L : BlowupLimit S o kappa x t, PointedFlowScalarBounded L.model 1 := by
  exact maximal_point_singularity_model_of_atPastMaximum hT S hS o
    (maximal_point_slab_compactness_at_past_maximum hT S hS o)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end MaximalPointSingularityModel
