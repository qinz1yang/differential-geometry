module

public import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SurvivorChartMetric
public import DifferentialGeometry.Geometry.Metric.Comparison.IsometricBalls
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData

@[expose] public section

noncomputable section

open Set Manifold MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Comparison.Distance
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)

theorem exists_survivor_ambient_ball_images
    (W : TopologicalSpace.Opens E.incoming.terminalRegularOpen)
    (hW : ∀ x ∈ W, x.val ∈ interior (Subtype.val '' E.old))
    (p : E.incoming.terminalRegularOpen) {R : ℝ}
    (hcpt : IsCompact (riemannianClosedBallOf E.terminal.metric p R))
    (hball : riemannianClosedBallOf E.terminal.metric p R ⊆ W) :
    ∃ F : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        E.incoming.terminalRegularOpen Q.Carrier ∞,
      F.source = W ∧
      (∀ x ∈ W, E.RegularCrossing x.val (F x)) ∧
      (∀ z : E.old, E.oldTerminal z ∈ W → F (E.oldTerminal z) = E.oldOutput z) ∧
      (∀ z : E.old, E.oldTerminal z ∈ W →
        E.transition.trace.presentation (E.transition.trace.capping.coreInclusion z.val) =
          Sum.inl (F (E.oldTerminal z))) ∧
      (∀ x ∈ W, ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        E.outputMetric.inner (F x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F : _ → _) x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F : _ → _) x w) =
          E.terminal.metric.inner x v w) ∧
      (∀ r : ℝ, 0 ≤ r → r < R →
        (F : E.incoming.terminalRegularOpen → Q.Carrier) ''
            riemannianClosedBallOf E.terminal.metric p r =
          riemannianClosedBallOf E.outputMetric (F p) r) ∧
      (∀ r : ℝ, 0 < r → r < R →
        (F : E.incoming.terminalRegularOpen → Q.Carrier) ''
            riemannianBallOf E.terminal.metric p r =
          riemannianBallOf E.outputMetric (F p) r) ∧
      ∀ r : ℝ, 0 ≤ r → r < R →
        IsCompact (riemannianClosedBallOf E.outputMetric (F p) r) := by
  have hp : p ∈ W := hball (by
    change riemannianEDistOf E.terminal.metric p p ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact bot_le)
  obtain ⟨F, hsource, hcross, hold, hmetric⟩ :=
    E.exists_survivor_partialDiffeomorph W ⟨p, hp⟩ hW
  have hsourceball : riemannianClosedBallOf E.terminal.metric p R ⊆ F.source := by
    rw [hsource]
    exact hball
  have hmetricball (x) (hx : x ∈ riemannianClosedBallOf E.terminal.metric p R)
      (v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) := hmetric x (hball hx) v v
  have hclosed (r : ℝ) (hr : 0 ≤ r) (hrR : r < R) :=
    DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorph.image_riemannianClosedBall_eq_of_isometric_on_compact_ball
      E.terminal.metric E.outputMetric F p hr hrR hcpt hsourceball hmetricball
  refine ⟨F, hsource, hcross, hold, ?_, hmetric, hclosed, ?_, ?_⟩
  · intro z hz
    rw [hold z hz]
    exact E.oldOutput_eq z
  · intro r hr hrR
    exact DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorph.image_riemannianBall_eq_of_isometric_on_compact_ball
      E.terminal.metric E.outputMetric F p hr hrR hcpt hsourceball hmetricball
  · intro r hr hrR
    rw [← hclosed r hr hrR]
    have hsub := riemannianClosedBallOf_mono E.terminal.metric p hrR.le
    have hclosedball : IsClosed (riemannianClosedBallOf E.terminal.metric p r) :=
      isClosed_le (continuous_riemannianEDist E.terminal.metric p) continuous_const
    exact (hcpt.of_isClosed_subset hclosedball hsub).image_of_continuousOn
      (F.contMDiffOn_toFun.continuousOn.mono (hsub.trans hsourceball))

private local instance : MeasurableSpace E.incoming.terminalRegularOpen :=
  borel E.incoming.terminalRegularOpen
private local instance : BorelSpace E.incoming.terminalRegularOpen := ⟨rfl⟩
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_survivor_ambient_ball_volume_eq
    (W : TopologicalSpace.Opens E.incoming.terminalRegularOpen)
    (hW : ∀ x ∈ W, x.val ∈ interior (Subtype.val '' E.old))
    (p : E.incoming.terminalRegularOpen) {R : ℝ}
    (hcpt : IsCompact (riemannianClosedBallOf E.terminal.metric p R))
    (hball : riemannianClosedBallOf E.terminal.metric p R ⊆ W) :
    ∃ F : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        E.incoming.terminalRegularOpen Q.Carrier ∞,
      F.source = W ∧
      (∀ x ∈ W, E.RegularCrossing x.val (F x)) ∧
      (∀ z : E.old, E.oldTerminal z ∈ W → F (E.oldTerminal z) = E.oldOutput z) ∧
      (∀ z : E.old, E.oldTerminal z ∈ W →
        E.transition.trace.presentation (E.transition.trace.capping.coreInclusion z.val) =
          Sum.inl (F (E.oldTerminal z))) ∧
      (∀ x ∈ W, ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        E.outputMetric.inner (F x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F : _ → _) x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F : _ → _) x w) =
          E.terminal.metric.inner x v w) ∧
      (∀ r : ℝ, 0 ≤ r → r < R →
        (F : E.incoming.terminalRegularOpen → Q.Carrier) ''
            riemannianClosedBallOf E.terminal.metric p r =
          riemannianClosedBallOf E.outputMetric (F p) r) ∧
      (∀ r : ℝ, 0 < r → r < R →
        (F : E.incoming.terminalRegularOpen → Q.Carrier) ''
            riemannianBallOf E.terminal.metric p r =
          riemannianBallOf E.outputMetric (F p) r) ∧
      (∀ r : ℝ, 0 ≤ r → r < R →
        IsCompact (riemannianClosedBallOf E.outputMetric (F p) r)) ∧
      ∀ r : ℝ, 0 < r → r < R →
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier E.outputMetric
          (riemannianBallOf E.outputMetric (F p) r) =
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.incoming.terminalRegularOpen E.terminal.metric
          (riemannianBallOf E.terminal.metric p r) := by
  obtain ⟨F, hsource, hcross, hold, hpresentation, hmetric, hclosed, hopen, hcompact⟩ :=
    E.exists_survivor_ambient_ball_images W hW p hcpt hball
  refine ⟨F, hsource, hcross, hold, hpresentation, hmetric, hclosed, hopen, hcompact, ?_⟩
  intro r hr hrR
  rw [← hopen r hr hrR]
  symm
  let F₁ : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.incoming.terminalRegularOpen Q.Carrier 1 :=
    { F.toPartialEquiv with
      open_source := F.open_source
      open_target := F.open_target
      contMDiffOn_toFun := F.contMDiffOn_toFun.of_le (by norm_num)
      contMDiffOn_invFun := F.contMDiffOn_invFun.of_le (by norm_num) }
  apply Analysis.Integration.Measure.riemannianVolumeMeasure_image_of_partialIsometry E.terminal.metric E.outputMetric F₁
  · intro x hx v w
    change x ∈ F.source at hx
    have hxW : x ∈ W := by
      change x ∈ (W : Set E.incoming.terminalRegularOpen)
      rw [← hsource]
      exact hx
    exact (hmetric x hxW v w).symm
  · exact (isOpen_lt (continuous_riemannianEDist E.terminal.metric p) continuous_const).measurableSet
  · change riemannianBallOf E.terminal.metric p r ⊆ F.source
    rw [hsource]
    intro x hx
    exact hball (hx.le.trans (ENNReal.ofReal_le_ofReal hrR.le))

theorem riemannianVolumeMeasure_ball_eq_of_regularCrossing
    (p : E.incoming.terminalRegularOpen) (q : Q.Carrier)
    (hcross : E.RegularCrossing p.val q) {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hcpt : IsCompact (riemannianClosedBallOf E.terminal.metric p R))
    (hprotected : ∀ x ∈ riemannianClosedBallOf E.terminal.metric p R,
      x.val ∈ interior (Subtype.val '' E.old)) :
    riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier E.outputMetric
      (riemannianBallOf E.outputMetric q r) =
    riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.incoming.terminalRegularOpen E.terminal.metric
      (riemannianBallOf E.terminal.metric p r) := by
  let W : TopologicalSpace.Opens E.incoming.terminalRegularOpen :=
    ⟨Subtype.val ⁻¹' interior (Subtype.val '' E.old), isOpen_interior.preimage continuous_subtype_val⟩
  have hW : ∀ x ∈ W, x.val ∈ interior (Subtype.val '' E.old) := fun _ hx => hx
  obtain ⟨F, _, hFcross, _, _, _, _, _, _, hvolume⟩ :=
    E.exists_survivor_ambient_ball_volume_eq W hW p hcpt hprotected
  have hp : p ∈ W := hprotected p (by
    change riemannianEDistOf E.terminal.metric p p ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact bot_le)
  have heq : F p = q := E.regularCrossing_right_unique (hFcross p hp) hcross
  simpa only [heq] using hvolume r hr hrR

end DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent

end

noncomputable section

open Set Manifold MeasureTheory Filter
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Comparison.Distance
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)

private local instance : MeasurableSpace Q.Carrier := borel Q.Carrier
private local instance : BorelSpace Q.Carrier := ⟨rfl⟩

private local instance : MeasurableSpace E.incoming.terminalRegularOpen :=
  borel E.incoming.terminalRegularOpen
private local instance : BorelSpace E.incoming.terminalRegularOpen := ⟨rfl⟩
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem output_regularCrossing_ball_subset_target
    (q : Q.Carrier)
    (F : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      E.incoming.terminalRegularOpen Q.Carrier ∞)
    (hsource : F.source = {x | x.val ∈ interior (Subtype.val '' E.old)})
    (hFcross : ∀ x ∈ F.source, E.RegularCrossing x.val (F x))
    {R : ℝ}
    (hprotected : ∀ y ∈ riemannianClosedBallOf E.outputMetric q R,
      ∃ x : E.incoming.terminalRegularOpen, E.RegularCrossing x.val y) :
    riemannianClosedBallOf E.outputMetric q R ⊆ F.target := by
  intro y hy
  obtain ⟨x, hx⟩ := hprotected y hy
  have hxs : x ∈ F.source := by
    rw [hsource]
    obtain ⟨G, hGsource, hxG, _, _, _, _⟩ := hx.exists_survivor_partialDiffeomorph E
    rw [hGsource] at hxG
    exact hxG
  have heq : F x = y := E.regularCrossing_right_unique (hFcross x hxs) hx
  exact heq ▸ F.map_source hxs

private theorem exists_inverse_isometric_ball_images
    (p : E.incoming.terminalRegularOpen) (q : Q.Carrier)
    (hcross : E.RegularCrossing p.val q) {R : ℝ}
    (hprotected : riemannianClosedBallOf E.outputMetric q R ⊆ interior (range E.oldOutput)) :
    ∃ F : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        E.incoming.terminalRegularOpen Q.Carrier ∞,
      F.symm q = p ∧
      riemannianClosedBallOf E.outputMetric q R ⊆ F.target ∧
      (∀ y ∈ F.target, ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        E.outputMetric.inner y v w =
          E.terminal.metric.inner (F.symm y)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel F.symm y v)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel F.symm y w)) ∧
      (∀ r : ℝ, 0 ≤ r → r < R →
        (F.symm : Q.Carrier → E.incoming.terminalRegularOpen) ''
            riemannianClosedBallOf E.outputMetric q r =
          riemannianClosedBallOf E.terminal.metric p r) ∧
      ∀ r : ℝ, 0 < r → r < R →
        (F.symm : Q.Carrier → E.incoming.terminalRegularOpen) ''
            riemannianBallOf E.outputMetric q r =
          riemannianBallOf E.terminal.metric p r := by
  obtain ⟨F, hsource, hp, hpq, hq, hFcross, hmetric⟩ :=
    hcross.exists_survivor_partialDiffeomorph E
  have htarget := output_regularCrossing_ball_subset_target E q F hsource hFcross
    (fun y hy => E.exists_terminal_regularCrossing_of_mem_interior_oldOutput y (hprotected hy))
  have hcpt : IsCompact (riemannianClosedBallOf E.outputMetric q R) :=
    (isClosed_le (continuous_riemannianEDist E.outputMetric q) continuous_const).isCompact
  have hinverse (y : Q.Carrier) (hy : y ∈ F.target) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y) :
      E.outputMetric.inner y v w = E.terminal.metric.inner (F.symm y)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel F.symm y v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel F.symm y w) :=
    DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.inner_symm_of_inner
      E.terminal.metric E.outputMetric F (fun x hx v w => (hmetric x hx v w).symm) hy v w
  have hcenter : F.symm q = p := by
    rw [← hpq]
    exact F.left_inv' hp
  have hclosed (r : ℝ) (hr : 0 ≤ r) (hrR : r < R) :
      (F.symm : Q.Carrier → E.incoming.terminalRegularOpen) ''
          riemannianClosedBallOf E.outputMetric q r =
        riemannianClosedBallOf E.terminal.metric p r := by
    rw [← hcenter]
    exact DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorph.image_riemannianClosedBall_eq_of_isometric_on_compact_ball
      E.outputMetric E.terminal.metric F.symm q hr hrR hcpt htarget
      (fun y hy v => (hinverse y (htarget hy) v v).symm)
  have hopen (r : ℝ) (hr : 0 < r) (hrR : r < R) :
      (F.symm : Q.Carrier → E.incoming.terminalRegularOpen) ''
          riemannianBallOf E.outputMetric q r =
        riemannianBallOf E.terminal.metric p r := by
    rw [← hcenter]
    exact DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorph.image_riemannianBall_eq_of_isometric_on_compact_ball
      E.outputMetric E.terminal.metric F.symm q hr hrR hcpt htarget
      (fun y hy v => (hinverse y (htarget hy) v v).symm)
  exact ⟨F, hcenter, htarget, hinverse, hclosed, hopen⟩

private theorem volume_ball_eq_of_output_regularCrossing_buffer
    (p : E.incoming.terminalRegularOpen) (q : Q.Carrier)
    (hcross : E.RegularCrossing p.val q) {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hprotected : riemannianClosedBallOf E.outputMetric q R ⊆ interior (range E.oldOutput)) :
    riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier E.outputMetric
      (riemannianBallOf E.outputMetric q r) =
    riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.incoming.terminalRegularOpen E.terminal.metric
      (riemannianBallOf E.terminal.metric p r) := by
  obtain ⟨F, hcenter, htarget, hinverse, hclosed, hopen⟩ :=
    exists_inverse_isometric_ball_images E p q hcross hprotected
  rw [← hopen r hr hrR]
  let F₁ : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier E.incoming.terminalRegularOpen 1 :=
    { F.symm.toPartialEquiv with
      open_source := F.open_target
      open_target := F.open_source
      contMDiffOn_toFun := F.symm.contMDiffOn_toFun.of_le (by norm_num)
      contMDiffOn_invFun := F.symm.contMDiffOn_invFun.of_le (by norm_num) }
  apply Analysis.Integration.Measure.riemannianVolumeMeasure_image_of_partialIsometry E.outputMetric E.terminal.metric F₁
  · exact hinverse
  · exact (isOpen_lt (continuous_riemannianEDist E.outputMetric q) continuous_const).measurableSet
  · intro y hy
    exact htarget (hy.le.trans (ENNReal.ofReal_le_ofReal hrR.le))

theorem riemannianVolumeMeasure_ball_eq_of_regularCrossing_of_output_buffer
    (p : E.incoming.terminalRegularOpen) (q : Q.Carrier)
    (hcross : E.RegularCrossing p.val q) {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hprotected : riemannianClosedBallOf E.outputMetric q R ⊆ interior (range E.oldOutput)) :
    riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier E.outputMetric
      (riemannianBallOf E.outputMetric q r) =
    riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.incoming.terminalRegularOpen E.terminal.metric
      (riemannianBallOf E.terminal.metric p r) :=
  volume_ball_eq_of_output_regularCrossing_buffer E p q hcross hr hrR hprotected

theorem exists_terminal_ball_volume_eq_of_output_buffer
    (q : Q.Carrier) {R : ℝ}
    (hprotected : riemannianClosedBallOf E.outputMetric q R ⊆ interior (range E.oldOutput)) :
    ∃ p : E.incoming.terminalRegularOpen, E.RegularCrossing p.val q ∧
      ∀ r : ℝ, 0 < r → r < R →
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier E.outputMetric
          (riemannianBallOf E.outputMetric q r) =
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.incoming.terminalRegularOpen E.terminal.metric
          (riemannianBallOf E.terminal.metric p r) := by
  have hq : q ∈ riemannianClosedBallOf E.outputMetric q R := by
    change riemannianEDistOf E.outputMetric q q ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact bot_le
  obtain ⟨p, hp⟩ := E.exists_terminal_regularCrossing_of_mem_interior_oldOutput q (hprotected hq)
  refine ⟨p, hp, ?_⟩
  intro r hr hrR
  exact E.riemannianVolumeMeasure_ball_eq_of_regularCrossing_of_output_buffer p q hp hr hrR hprotected

theorem isCompact_terminal_closedBall_of_regularCrossing_of_output_buffer
    (p : E.incoming.terminalRegularOpen) (q : Q.Carrier)
    (hcross : E.RegularCrossing p.val q) {R r : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hprotected : riemannianClosedBallOf E.outputMetric q R ⊆ interior (range E.oldOutput)) :
    IsCompact (riemannianClosedBallOf E.terminal.metric p r) := by
  obtain ⟨F, hcenter, htarget, hinverse, hclosed, hopen⟩ :=
    exists_inverse_isometric_ball_images E p q hcross hprotected
  rw [← hclosed r hr hrR]
  have hsmall : IsCompact (riemannianClosedBallOf E.outputMetric q r) :=
    (isClosed_le (continuous_riemannianEDist E.outputMetric q) continuous_const).isCompact
  apply hsmall.image_of_continuousOn
  apply F.symm.contMDiffOn_toFun.continuousOn.mono
  exact (riemannianClosedBallOf_mono E.outputMetric q hrR.le).trans htarget

theorem exists_terminal_ball_compact_volume_eq_of_output_buffer
    (q : Q.Carrier) {R : ℝ}
    (hprotected : riemannianClosedBallOf E.outputMetric q R ⊆ interior (range E.oldOutput)) :
    ∃ p : E.incoming.terminalRegularOpen, E.RegularCrossing p.val q ∧
      (∀ r : ℝ, 0 ≤ r → r < R → IsCompact (riemannianClosedBallOf E.terminal.metric p r)) ∧
      ∀ r : ℝ, 0 < r → r < R →
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier E.outputMetric
          (riemannianBallOf E.outputMetric q r) =
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.incoming.terminalRegularOpen E.terminal.metric
          (riemannianBallOf E.terminal.metric p r) := by
  obtain ⟨p, hp, hvolume⟩ := E.exists_terminal_ball_volume_eq_of_output_buffer q hprotected
  exact ⟨p, hp, (fun r hr hrR =>
    E.isCompact_terminal_closedBall_of_regularCrossing_of_output_buffer p q hp hr hrR hprotected), hvolume⟩

end DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
