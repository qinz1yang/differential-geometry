module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.SectionalScalarBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedRegionParameterBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SubMain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MinimalBadBackwardTrace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SurgeryGuardWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedRegionTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedRegionMonotonicity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileDefs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TowerParabolicSeed
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularTracedRegionDepthReach
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnlargedRmOfTracedTower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedRegionOfImprovedRm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegionalScalarCurvatureBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BackwardTraceRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventProtectedBalls
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.TracedTerminalCompactness
public import DifferentialGeometry.Geometry.Metric.Ball
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BackwardTraceCurvatureBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedStripBig
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OfSupplies

public section

section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Comparison
  DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section helper

open Filter
open scoped _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

end helper

theorem regEvent_of_outgoing {P Q : ThreeManifold.EventData.OrientedThreeStage.{u}} {s₀ s₁ : ℝ}
    (E : EventData.MetricCutCapEvent P Q s₀ s₁) {p : P.Carrier} {q : Q.Carrier}
    (hcross : E.RegularCrossing p q) {r : ℝ}
    (hball : riemannianBallOf E.outputMetric q r ⊆ interior (range E.oldOutput)) :
    RegEvent E p q r := by
  have hcross0 := hcross
  obtain ⟨z, -, hzp, -⟩ := hcross0
  set p' : E.incoming.terminalRegularOpen := E.oldTerminal z
  have hp'val : p'.val = p := (E.oldTerminal_eq z).trans hzp
  have hc' : E.RegularCrossing p'.val q := hp'val ▸ hcross
  obtain ⟨F, hsource, hp, hpq, -, hFcross, hmetric⟩ := hc'.exists_survivor_partialDiffeomorph E
  have htarget : riemannianBallOf E.outputMetric q r ⊆ F.target := by
    intro y hy
    obtain ⟨x, hx⟩ := E.exists_terminal_regularCrossing_of_mem_interior_oldOutput y (hball hy)
    have hxs : x ∈ F.source := by
      rw [hsource]
      obtain ⟨G, hGsource, hxG, _, _, _, _⟩ := hx.exists_survivor_partialDiffeomorph E
      rw [hGsource] at hxG
      exact hxG
    have heq : F x = y := E.regularCrossing_right_unique (hFcross x hxs) hx
    exact heq ▸ F.map_source hxs
  have hinverse (y : Q.Carrier) (hy : y ∈ F.target) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y) :
      E.outputMetric.inner y v w = E.terminal.metric.inner (F.symm y)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel F.symm y v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel F.symm y w) :=
    DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.inner_symm_of_inner E.terminal.metric E.outputMetric F (fun x hx v w => (hmetric x hx v w).symm)
      hy v w
  have hcenter : F.symm q = p' := by
    rw [← hpq]
    exact F.left_inv' hp
  have himage : ∀ ρ : ℝ, 0 < ρ → ρ < r →
      (F.symm : Q.Carrier → E.incoming.terminalRegularOpen) '' riemannianBallOf E.outputMetric q ρ =
        riemannianBallOf E.terminal.metric p' ρ := by
    intro ρ hρ hρr
    have hr : 0 < r := hρ.trans hρr
    have hρR : ρ < (ρ + r) / 2 := by linarith
    have hRr : (ρ + r) / 2 < r := by linarith
    have hcpt : IsCompact (riemannianClosedBallOf E.outputMetric q ((ρ + r) / 2)) :=
      (isClosed_le (Distance.continuous_riemannianEDist E.outputMetric q) continuous_const).isCompact
    have hsub : riemannianClosedBallOf E.outputMetric q ((ρ + r) / 2) ⊆ F.target :=
      (riemannianClosedBallOf_subset_riemannianBallOf_of_lt E.outputMetric q hRr hr).trans htarget
    rw [← hcenter]
    exact DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorph.image_riemannianBall_eq_of_isometric_on_compact_ball
      E.outputMetric E.terminal.metric F.symm q hρ hρR hcpt hsub
      (fun y hy v => (hinverse y (hsub hy) v v).symm)
  have hcrossF : ∀ y ∈ F.target, E.RegularCrossing (F.symm y).val y := by
    intro y hy
    have hc := hFcross (F.symm y) (F.map_target hy)
    have h2 : F (F.symm y) = y := F.right_inv' hy
    exact (congrArg (fun w => E.RegularCrossing (F.symm y).val w) h2).mp hc
  refine ⟨p', hp'val, hball, fun ρ hρ hρr => ⟨fun w hw => ?_, fun y hy => ?_⟩, fun ρ hρ0 hρr => ?_⟩
  · obtain ⟨ρ', hρ'0, hρ'ρ, hwρ'⟩ := DifferentialGeometry.Geometry.Metric.exists_lt_radius_of_mem_riemannianBall E.terminal.metric p' w hw
    rw [← himage ρ' hρ'0 (hρ'ρ.trans_le hρr)] at hwρ'
    obtain ⟨y, hy, rfl⟩ := hwρ'
    have hyt : y ∈ F.target :=
      htarget (DifferentialGeometry.riemannianBallOf_mono E.outputMetric q (hρ'ρ.trans_le hρr).le hy)
    have hws : F.symm y ∈ F.source := F.map_target hyt
    rw [hsource] at hws
    exact ⟨hws, y, DifferentialGeometry.riemannianBallOf_mono E.outputMetric q hρ'ρ.le hy, hcrossF y hyt⟩
  · obtain ⟨ρ', hρ'0, hρ'ρ, hyρ'⟩ := DifferentialGeometry.Geometry.Metric.exists_lt_radius_of_mem_riemannianBall E.outputMetric q y hy
    have hyt : y ∈ F.target :=
      htarget (DifferentialGeometry.riemannianBallOf_mono E.outputMetric q (hρ'ρ.trans_le hρr).le hyρ')
    have hmem : F.symm y ∈ riemannianBallOf E.terminal.metric p' ρ' := by
      rw [← himage ρ' hρ'0 (hρ'ρ.trans_le hρr)]
      exact ⟨y, hyρ', rfl⟩
    exact ⟨F.symm y, DifferentialGeometry.riemannianBallOf_mono E.terminal.metric p' hρ'ρ.le hmem, hcrossF y hyt⟩
  · have hr : 0 < r := lt_of_le_of_lt hρ0 hρr
    have hρR : ρ < (ρ + r) / 2 := by linarith
    have hRr : (ρ + r) / 2 < r := by linarith
    exact E.isCompact_terminal_closedBall_of_regularCrossing_of_output_buffer p' q hc' hρ0 hρR
      ((riemannianClosedBallOf_subset_riemannianBallOf_of_lt E.outputMetric q hRr hr).trans hball)

theorem reg_of_outgoing (N : EventData.ObservedHistory.{u}) {a u : Icc (0 : ℝ) N.horizon} (hau : a ≤ u)
    {x : (N.stageAt u).Carrier}
    (X : BackwardPointTrace N (N.activeStage a) (N.activeStage u) (N.activeStage_mono hau) x)
    {r : ℝ}
    (hsec : ∀ (v : Icc (0 : ℝ) N.horizon) (hav : a ≤ v) (hvu : v ≤ u),
      ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
          (X.point (N.activeStage v) (N.activeStage_mono hav) (N.activeStage_mono hvu)) r,
        SectionalBoundedBelowAt (N.stageMetric (N.activeStage v) v) q (-(r ^ 2)⁻¹))
    (hfin : ∃ K : ℝ, ∀ (v : Icc (0 : ℝ) N.horizon) (hav : a ≤ v) (hvu : v ≤ u),
      ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
          (X.point (N.activeStage v) (N.activeStage_mono hav) (N.activeStage_mono hvu)) r,
        metricScalarAt (N.stageMetric (N.activeStage v) v) q ≤ K)
    (hout : ∀ (i : Fin N.eventCount) (hf : N.activeStage a ≤ i.castSucc)
        (hl : i.succ ≤ N.activeStage u),
      riemannianBallOf (N.event i).outputMetric
          (X.point i.succ (hf.trans i.castSucc_lt_succ.le) hl) r ⊆
        interior (range (N.event i).oldOutput)) :
    Reg N hau X r :=
  ⟨hsec, hfin, fun i hf hl =>
    regEvent_of_outgoing (N.event i) (X.crossing i hf hl) (hout i hf hl)⟩

theorem reg_outgoing {N : EventData.ObservedHistory.{u}} {a u : Icc (0 : ℝ) N.horizon} {hau : a ≤ u}
    {x : (N.stageAt u).Carrier}
    {X : BackwardPointTrace N (N.activeStage a) (N.activeStage u) (N.activeStage_mono hau) x}
    {r : ℝ} (h : Reg N hau X r) {ρ : ℝ} (hρ : ρ ≤ r) :
    ∀ (i : Fin N.eventCount) (hf : N.activeStage a ≤ i.castSucc) (hl : i.succ ≤ N.activeStage u),
      riemannianBallOf (N.event i).outputMetric
          (X.point i.succ (hf.trans i.castSucc_lt_succ.le) hl) ρ ⊆
        interior (range (N.event i).oldOutput) := fun i hf hl =>
  (DifferentialGeometry.riemannianBallOf_mono _ _ hρ).trans (h.2.2 i hf hl).choose_spec.2.1

theorem regInput_of_reg (H : EventData.ObservedHistory.{u}) {a top : Icc (0 : ℝ) H.horizon}
    (hat : a ≤ top) {x0 : (H.stageAt top).Carrier}
    (X : BackwardPointTrace H (H.activeStage a) (H.activeStage top) (H.activeStage_mono hat) x0)
    {r0 : ℝ} (h : Reg H hat X r0) :
    (∀ ρ : ℝ, ρ ≤ r0 → ∀ (i : Fin H.eventCount) (hai : H.activeStage a ≤ i.castSucc)
        (hit : i.succ ≤ H.activeStage top),
      riemannianBallOf (H.initialMetric i.succ)
          (X.point i.succ (hai.trans i.castSucc_lt_succ.le) hit) ρ ⊆
        H.backwardSurvivorDomain i.castSucc i.succ i.castSucc_lt_succ.le) ∧
    (∃ K : ℝ, ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top),
      ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
          (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) r0,
        metricScalarAt (H.stageMetric (H.activeStage v) v) q ≤ K) ∧
    (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top),
      ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
          (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) r0,
        SectionalBoundedBelowAt (H.stageMetric (H.activeStage v) v) q (-(r0 ^ 2)⁻¹)) := by
  refine ⟨fun ρ hρ i hai hit y hy => ?_, h.2.1, h.1⟩
  rw [← H.event_output i] at hy
  obtain ⟨z, hz⟩ := (H.event i).exists_terminal_regularCrossing_of_mem_interior_oldOutput y
    (reg_outgoing h hρ i hai hit hy)
  exact ⟨(BackwardPointTrace.singleton H i.succ y).prepend z.val hz⟩

end DifferentialGeometry.RicciFlow.LongTime

end
end

section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric DifferentialGeometry.Geometry.Comparison
  DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.RicciFlow
open scoped NNReal Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem regular_trace_extension_of_strip_seed {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hprof : Hp.parameters.modelAccuracy ≤ (DifferentialGeometry.RicciFlow.LongTime.hscale_of_prof.{u}).choose ∧
      2 ≤ Hp.parameters.modelOrder ∧ DifferentialGeometry.Geometry.Neck.transitionEnd + 1 ≤ Hp.parameters.modelRadius) :
    ∀ σ ℓ wst : ℝ, 0 < σ → σ ≤ 1 → 0 < ℓ → 0 < wst →
      ∃ B c C₀ b₀ T₀ : ℝ, 0 < B ∧ 0 < c ∧ c ≤ ℓ ∧ 1 ≤ C₀ ∧ 0 < b₀ ∧ 0 < T₀ ∧
      ∀ s : RegularSlice F.observation, let N := sliceTowerHistory s;
      ∀ (u : Icc (0 : ℝ) N.horizon), T₀ ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
      ∀ (x : (N.stageAt u).Carrier) (r : ℝ), 0 < r → r ≤ b₀ * Real.sqrt u →
      ∀ (a : Icc (0 : ℝ) N.horizon) (hau : a ≤ u)
        (X : BackwardPointTrace N (N.activeStage a) (N.activeStage u) (N.activeStage_mono hau) x),
        (u : ℝ) - r ^ 2 ≤ a →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc ((a : ℝ) - c * r ^ 2) a →
          ∀ h, C₀ * (Hp.records m i).nominalRadius h ≤ r) →
        Reg N hau X r →
        ∀ y : (N.stageAt a).Carrier,
        y ∈ riemannianBallOf (N.stageMetric (N.activeStage a) a)
            (X.point (N.activeStage a) le_rfl (N.activeStage_mono hau)) (r / 2) →
        (∃ (a' : Icc (0 : ℝ) N.horizon) (ha' : a' ≤ a)
          (Y : BackwardPointTrace N (N.activeStage a') (N.activeStage a) (N.activeStage_mono ha') y),
          (a' : ℝ) = a - ℓ * r ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) N.horizon) (haw : a' ≤ w) (hwa : w ≤ a),
            hasSmallParabolicCurvature N w
              (Y.point (N.activeStage w) (N.activeStage_mono haw) (N.activeStage_mono hwa))
              (σ * r) ∧
            ENNReal.ofReal (wst * (σ * r) ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (N.stageMetric (N.activeStage w) w)
                (Y.point (N.activeStage w) (N.activeStage_mono haw) (N.activeStage_mono hwa))
                (σ * r)) →
        ∃ (ae : Icc (0 : ℝ) N.horizon) (haa : ae ≤ a)
          (Z : BackwardPointTrace N (N.activeStage ae) (N.activeStage a) (N.activeStage_mono haa)
            (X.point (N.activeStage a) le_rfl (N.activeStage_mono hau))),
          (ae : ℝ) = a - c * r ^ 2 ∧
          Reg N (haa.trans hau) (X.concat Z) r ∧
          ∀ (v : Icc (0 : ℝ) N.horizon) (hav : ae ≤ v) (hva : v ≤ a),
            ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
                ((X.concat Z).point (N.activeStage v) (N.activeStage_mono hav)
                  (N.activeStage_mono (hva.trans hau))) r,
              metricScalarAt (N.stageMetric (N.activeStage v) v) q ≤ B / r ^ 2 := by
  intro σ ℓ wst hσ hσ1 hℓ hwst
  obtain ⟨B, c, C₀, b₀, T₀, hB, hc, hcℓ, hC₀, hb₀, hT₀, hS⟩ :=
    strip_R Hp (seedStrip_big Hp) ((DifferentialGeometry.RicciFlow.LongTime.hscale_of_prof.{u}).choose_spec.2 Hp hprof)
      (DifferentialGeometry.RicciFlow.LongTime.hrc_of_decay Hp hdec) σ ℓ wst hσ hσ1 hℓ hwst
  refine ⟨B, c, C₀, b₀, T₀, hB, hc, hcℓ, hC₀, hb₀, hT₀, ?_⟩
  intro s N u hTu hus x r hr hrb a hau X hua hbud hReg y hy hseed
  obtain ⟨ae, haa, Z, hae, hZ, hZout⟩ := hS s u hTu hus r hr hrb a hau hua
    (X.point (N.activeStage a) le_rfl (N.activeStage_mono hau)) hbud y hy hseed
  obtain ⟨hsecX, ⟨KX, hfinX⟩, hevX⟩ := hReg
  have hr20 : r ≤ 20 * r := by linarith
  have hZr : ∀ (v : Icc (0 : ℝ) N.horizon) (hav : ae ≤ v) (hva : v ≤ a),
      ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
          (Z.point (N.activeStage v) (N.activeStage_mono hav) (N.activeStage_mono hva)) r,
        Real.sqrt (normSq0S (N.stageMetric (N.activeStage v) v) q 4
            (metricRm04At (N.stageMetric (N.activeStage v) v) q)) ≤ B / r ^ 2 ∧
          metricScalarAt (N.stageMetric (N.activeStage v) v) q ≤ B / r ^ 2 ∧
          SectionalBoundedBelowAt (N.stageMetric (N.activeStage v) v) q (-(r ^ 2)⁻¹) :=
    fun v hav hva q hq => hZ v hav hva q (riemannianBallOf_mono _ _ hr20 hq)
  refine ⟨ae, haa, Z, hae, reg_of_outgoing N (haa.trans hau) (X.concat Z) ?_ ?_ ?_, ?_⟩
  · intro v hav hvu q hq
    rcases le_total v a with hva | hav'
    · rw [BackwardPointTrace.concat_point_of_le X Z _ _ _ (N.activeStage_mono hva)] at hq
      exact (hZr v hav hva q hq).2.2
    · rw [BackwardPointTrace.concat_point_of_ge X Z _ _ _ (N.activeStage_mono hav')] at hq
      exact hsecX v hav' hvu q hq
  · refine ⟨max KX (B / r ^ 2), fun v hav hvu q hq => ?_⟩
    rcases le_total v a with hva | hav'
    · rw [BackwardPointTrace.concat_point_of_le X Z _ _ _ (N.activeStage_mono hva)] at hq
      exact (hZr v hav hva q hq).2.1.trans (le_max_right _ _)
    · rw [BackwardPointTrace.concat_point_of_ge X Z _ _ _ (N.activeStage_mono hav')] at hq
      exact (hfinX v hav' hvu q hq).trans (le_max_left _ _)
  · intro i hf hl
    by_cases hia : i.succ ≤ N.activeStage a
    · rw [BackwardPointTrace.concat_point_of_le X Z _ _ _ hia]
      exact (riemannianBallOf_mono _ _ hr20).trans (hZout i hf hia)
    · have hai : N.activeStage a ≤ i.castSucc := Fin.le_castSucc_iff.mpr (lt_of_not_ge hia)
      rw [BackwardPointTrace.concat_point_of_ge X Z _ _ _ (hai.trans i.castSucc_lt_succ.le)]
      obtain ⟨_, _, hball, _⟩ := hevX i hai hl
      exact hball
  · intro v hav hva q hq
    rw [BackwardPointTrace.concat_point_of_le X Z _ _ _ (N.activeStage_mono hva)] at hq
    exact (hZr v hav hva q hq).2.1

end DifferentialGeometry.RicciFlow.LongTime

end
end


set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric DifferentialGeometry.Geometry.Comparison
  DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.RicciFlow
open scoped NNReal Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u



theorem exists_regionalVolumeAndCurvatureBounds :
    ∀ w : ℝ, 0 < w → ∃ τ₈₂ M : ℝ, 0 < τ₈₂ ∧ τ₈₂ ≤ 1 ∧ 0 < M ∧
      (∀ (H : EventData.ObservedHistory.{u}) (top : Icc (0 : ℝ) H.horizon) (x0 : (H.stageAt top).Carrier)
          (r0 τ : ℝ) (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ top)
          (X : BackwardPointTrace H (H.activeStage a) (H.activeStage top)
            (H.activeStage_mono hat) x0),
          0 < r0 → 0 < τ → τ ≤ τ₈₂ → (a : ℝ) = top - τ * r0 ^ 2 →
          Reg H hat X r0 →
          ENNReal.ofReal (w * r0 ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage top) top) x0 r0 →
          ENNReal.ofReal (w * (r0 / 4) ^ 3 / 10) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage a) a)
              (X.point (H.activeStage a) le_rfl (H.activeStage_mono hat)) (r0 / 4)) ∧
      (∀ (H : EventData.ObservedHistory.{u}) (top : Icc (0 : ℝ) H.horizon) (x0 : (H.stageAt top).Carrier)
          (r0 : ℝ) (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ top)
          (X : BackwardPointTrace H (H.activeStage a) (H.activeStage top)
            (H.activeStage_mono hat) x0),
          0 < r0 → (a : ℝ) = top - τ₈₂ / 2 * r0 ^ 2 →
          Reg H hat X r0 →
          ENNReal.ofReal (w * r0 ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage top) top) x0 r0 →
          ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top),
            (top : ℝ) - τ₈₂ / 2 * r0 ^ 2 / 2 ≤ v →
            ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
                (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
                (r0 / 4),
              Real.sqrt (normSq0S (H.stageMetric (H.activeStage v) v) q 4
                  (metricRm04At (H.stageMetric (H.activeStage v) v) q)) ≤ M / r0 ^ 2) := by
  intro w hw
  obtain ⟨τ₀, K₀, hτ₀, hτ₀1, hK₀, hmain⟩ := quarter_ball_scalar_and_volume_bound_of_regional_input.{u} w hw
  refine ⟨τ₀, 2 * Real.sqrt 3 * (K₀ / τ₀ + 2), hτ₀, hτ₀1, by positivity, ?_, ?_⟩
  · intro H top x0 r0 τ a hat X hr0 hτ hττ ha hReg hvol
    obtain ⟨hev, ⟨K, hfin⟩, hsec⟩ := regInput_of_reg H hat X hReg
    exact (hmain H top x0 r0 τ K a hat X hr0 hτ hττ ha (hev r0 le_rfl) hfin hsec hvol).2
  · intro H top x0 r0 a hat X hr0 ha hReg hvol v hav hvt hv q hq
    obtain ⟨hev, ⟨K, hfin⟩, hsec⟩ := regInput_of_reg H hat X hReg
    have hD : 0 < τ₀ / 2 := by positivity
    obtain ⟨h1, -⟩ := hmain H top x0 r0 (τ₀ / 2) K a hat X hr0 hD (by linarith) ha
      (hev r0 le_rfl) hfin hsec hvol
    have hp : 0 ≤ τ₀ * r0 ^ 2 := by positivity
    have hv' : (top : ℝ) - 3 / 4 * (τ₀ / 2) * r0 ^ 2 ≤ v := by nlinarith
    have hR := h1 v hav hvt hv' q hq
    have hqr0 : q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
        (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) r0 :=
      riemannianBallOf_mono _ _ (by linarith) hq
    have hRm := DimensionThree.normSq0S_metricRm04At_le_of_sectional_lower_scalar_upper _ q (κ := (r0 ^ 2)⁻¹)
      (Λ := K₀ * (τ₀ / 2)⁻¹ * (r0 ^ 2)⁻¹) (by positivity) (by positivity) (hsec v hav hvt q hqr0) hR
    have hc : 0 ≤ 2 * Real.sqrt 3 * (K₀ * (τ₀ / 2)⁻¹ * (r0 ^ 2)⁻¹ / 2 + 2 * (r0 ^ 2)⁻¹) := by
      positivity
    refine (Real.sqrt_le_sqrt hRm).trans (le_of_eq ?_)
    rw [Real.sqrt_sq hc]
    have hτ₀' : τ₀ ≠ 0 := hτ₀.ne'
    have hr0' : r0 ≠ 0 := hr0.ne'
    field_simp

private theorem exists_uniform_traced_regions_of_combined_bounds {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hBS : ∃ ε θ C K τ₁ τ₂ κ Λ b T : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧ 1 ≤ C ∧ 0 < K ∧
      0 < τ₁ ∧ 0 < τ₂ ∧ 0 < κ ∧ τ₁ + τ₂ ≤ Λ ∧ 0 < b ∧ b ≤ 1 / (2 * (Λ + τ₁ + τ₂ + 1)) ∧ 0 < T ∧
      2 * Λ * Hp.parameters.neckRadius 0 ^ 2 ≤ T ∧
     (∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon), T ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
        (0 < (u : ℝ) ∧ (u : ℝ) ∉ F.observation.eventTimes) →
      ∀ (x : ((sliceTowerHistory s).stageAt u).Carrier) (r : ℝ), 0 < r → r ≤ Hp.parameters.neckRadius (u : ℝ) →
        r ≤ b * Real.sqrt u →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - Λ * r ^ 2) u →
          ∀ h, C * (Hp.records m i).nominalRadius h ≤ r) →
        (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) q (-(r ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) z ρ) →
        (∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ u)
          (X : BackwardPointTrace (sliceTowerHistory s)
            ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage u)
            ((sliceTowerHistory s).activeStage_mono hau) x),
          (a : ℝ) = u - τ₁ * r ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ u),
            (sliceTowerHistory s).isTracedRegion w
              (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
                ((sliceTowerHistory s).activeStage_mono hwu))
              (κ * r) (τ₂ * r ^ 2) (K * (r ^ 2)⁻¹))) ∧
     (∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon), T ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
        (0 < (u : ℝ) ∧ (u : ℝ) ∉ F.observation.eventTimes) →
      ∀ (x : ((sliceTowerHistory s).stageAt u).Carrier) (r : ℝ), 0 < r → Hp.parameters.neckRadius (u : ℝ) < r →
        r ≤ b * Real.sqrt u →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - Λ * r ^ 2) u →
          ∀ h, C * (Hp.records m i).nominalRadius h ≤ r) →
        (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) q (-(r ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) z ρ) →
        (∀ (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon)
          (y : ((sliceTowerHistory s).stageAt v).Carrier) (r' : ℝ), v ≤ u →
          (u : ℝ) - Λ * r ^ 2 ≤ v - Λ * r' ^ 2 → θ * Hp.parameters.neckRadius (u : ℝ) ≤ r' →
          r' ≤ θ * r → (0 < (v : ℝ) ∧ (v : ℝ) ∉ F.observation.eventTimes) → r' ≤ b * Real.sqrt v →
          (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) y r',
            SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) q (-(r' ^ 2)⁻¹)) →
          (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) y r',
            ∀ ρ : ℝ, 0 < ρ → ρ ≤ r' →
              ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
                DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) z ρ) →
          (∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ v)
            (X : BackwardPointTrace (sliceTowerHistory s)
              ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage v)
              ((sliceTowerHistory s).activeStage_mono hau) y),
            (a : ℝ) = v - τ₁ * r' ^ 2 ∧
            ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ v),
              (sliceTowerHistory s).isTracedRegion w
                (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
                  ((sliceTowerHistory s).activeStage_mono hwu))
                (κ * r') (τ₂ * r' ^ 2) (K * (r' ^ 2)⁻¹))) →
        (∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ u)
          (X : BackwardPointTrace (sliceTowerHistory s)
            ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage u)
            ((sliceTowerHistory s).activeStage_mono hau) x),
          (a : ℝ) = u - τ₁ * r ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ u),
            (sliceTowerHistory s).isTracedRegion w
              (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
                ((sliceTowerHistory s).activeStage_mono hwu))
              (κ * r) (τ₂ * r ^ 2) (K * (r ^ 2)⁻¹)))) :
    ∃ ε C₁ K τ₁ τ₂ κ₀ b T : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 1 ≤ C₁ ∧ 0 < K ∧ 0 < τ₁ ∧ 0 < τ₂ ∧
      0 < κ₀ ∧ 0 < b ∧ (τ₁ + τ₂) * b ^ 2 ≤ 1 / 2 ∧ 0 < T ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (x0 : (s.history.stageAt (sliceTop s)).Carrier) (r0 : ℝ), 0 < r0 →
        r0 ≤ b * Real.sqrt s.time →
        (∀ n (i : Fin (F.tower.history n).eventCount),
          (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
          ∀ h, C₁ * (Hp.records n i).nominalRadius h ≤ r0) →
        (∀ q ∈ riemannianBallOf
            (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time) x0 r0,
          SectionalBoundedBelowAt
            (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time)
            q (-(r0 ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf
            (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time) x0 r0,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r0 →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time)
                z ρ) →
        ∃ (a : Icc (0 : ℝ) s.history.horizon) (hat : a ≤ sliceTop s)
          (X : BackwardPointTrace s.history (s.history.activeStage a)
            (s.history.activeStage (sliceTop s)) (s.history.activeStage_mono hat) x0),
          (a : ℝ) = s.time - τ₁ * r0 ^ 2 ∧
          ∀ (u : Icc (0 : ℝ) s.history.horizon) (hau : a ≤ u) (hut : u ≤ sliceTop s),
            s.history.isTracedRegion u
              (X.point (s.history.activeStage u) (s.history.activeStage_mono hau)
                (s.history.activeStage_mono hut))
              (κ₀ * r0) (τ₂ * r0 ^ 2) (K * (r0 ^ 2)⁻¹) := by
  obtain ⟨ε, θ, C, K, τ₁, τ₂, κ, Λ, b, T, hε, hε2, hθ, hθ2, hC, hK, hτ₁, hτ₂, hκ, hΛτ, hb, hbL,
    hT, -, hbase, hstep⟩ := hBS
  have hΛ : 0 < Λ := (add_pos hτ₁ hτ₂).trans_le hΛτ
  have hbL' : b * (2 * (Λ + τ₁ + τ₂ + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hbL
  have hb1 : b ≤ 1 := by
    have hden : 1 ≤ 2 * (Λ + τ₁ + τ₂ + 1) := by linarith only [hΛ, hτ₁, hτ₂]
    exact (le_mul_of_one_le_right hb.le hden).trans hbL'
  have hbb : b ^ 2 ≤ b := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hb1 hb.le
  have hΛb : Λ * b ^ 2 ≤ 1 / 2 := by
    have hΛle : 2 * Λ ≤ 2 * (Λ + τ₁ + τ₂ + 1) := by linarith only [hτ₁, hτ₂]
    have hΛb' : b * (2 * Λ) ≤ 1 := (mul_le_mul_of_nonneg_left hΛle hb.le).trans hbL'
    exact (mul_le_mul_of_nonneg_left hbb hΛ.le).trans (by linarith only [hΛb'])
  have hcert : (τ₁ + τ₂) * b ^ 2 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hΛτ (sq_nonneg b)).trans hΛb
  obtain ⟨Tg, hTg, hg⟩ := guardHalf_of_neck_fraction Hp (zero_lt_one.trans_le hC) hθ
  refine ⟨ε, C, K, τ₁, τ₂, κ, b, max (2 * T) Tg, hε, hε2, hC, hK, hτ₁, hτ₂, hκ, hb, hcert,
    lt_max_of_lt_right hTg, ?_⟩
  intro s hTs
  have h2T : 2 * T ≤ s.time := le_trans (le_max_left _ _) hTs
  have hTs' : T ≤ s.time := by linarith only [hT, h2T]
  have hgs := hg s.time (le_trans (le_max_right _ _) hTs)
  have ht₀ : 0 < s.time := s.positive
  have hind := minimal_bad_history (sliceTowerHistory s)
    (fun u x r => (u : ℝ) ≤ s.time ∧ s.time / 2 ≤ (u : ℝ) - Λ * r ^ 2 ∧
      θ * Hp.parameters.neckRadius s.time ≤ r ∧ r ≤ b * Real.sqrt u ∧ (0 < (u : ℝ) ∧ (u : ℝ) ∉ F.observation.eventTimes) ∧
      (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
        SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) q (-(r ^ 2)⁻¹)) ∧
      (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
          ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) z ρ))
    (fun u x r => (∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ u)
        (X : BackwardPointTrace (sliceTowerHistory s)
          ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage u)
          ((sliceTowerHistory s).activeStage_mono hau) x),
        (a : ℝ) = u - τ₁ * r ^ 2 ∧
        ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ u),
          (sliceTowerHistory s).isTracedRegion w
            (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
              ((sliceTowerHistory s).activeStage_mono hwu))
            (κ * r) (τ₂ * r ^ 2) (K * (r ^ 2)⁻¹)))
    (ρ := θ * Hp.parameters.neckRadius s.time) (θ := θ)
    (mul_pos hθ (Hp.parameters.neckRadius_pos _ ht₀.le)) hθ.le (by linarith only [hθ2])
    (fun _ _ _ hi => hi.2.2.1) (by
      rintro u x r ⟨hut, hwin, hrθ, hrb, hreg, hsecu, hvolu⟩ hIH
      have hu0 : 0 ≤ (u : ℝ) := u.2.1
      have hr : 0 < r :=
        lt_of_lt_of_le (mul_pos hθ (Hp.parameters.neckRadius_pos _ ht₀.le)) hrθ
      have hΛr : 0 ≤ Λ * r ^ 2 := mul_nonneg hΛ.le (sq_nonneg r)
      have hTu : T ≤ (u : ℝ) := by linarith only [h2T, hwin, hΛr]
      have hgw : ∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - Λ * r ^ 2) u →
          ∀ h, C * (Hp.records m i).nominalRadius h ≤ r :=
        fun m i hi h => hgs r hrθ m i ⟨hwin.trans hi.1, le_trans hi.2 hut⟩ h
      by_cases hrn : r ≤ Hp.parameters.neckRadius (u : ℝ)
      · exact hbase s hTs' u hTu hut hreg x r hr hrn hrb hgw hsecu hvolu
      · push Not at hrn
        refine hstep s hTs' u hTu hut hreg x r hr hrn hrb hgw hsecu hvolu ?_
        intro v y r' hvu hwin' hr'θ hr'r hregv hr'b hsecv hvolv
        have hnu : Hp.parameters.neckRadius s.time ≤ Hp.parameters.neckRadius (u : ℝ) :=
          Hp.radius_antitone (mem_Ici.mpr hu0) (mem_Ici.mpr ht₀.le) hut
        have hr'0 : 0 ≤ r' :=
          le_trans (mul_nonneg hθ.le (Hp.parameters.neckRadius_pos _ hu0).le) hr'θ
        exact hIH v y r' hvu hr'0 hr'r
          ⟨le_trans hvu hut, hwin.trans hwin', le_trans (mul_le_mul_of_nonneg_left hnu hθ.le) hr'θ,
            hr'b, hregv, hsecv, hvolv⟩)
  exact exists_uniform_traced_regions_on_slice Hp s hθ2 hΛ hΛb hTs' hbase hind

private theorem exists_baseStepConstants {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hsub86N :
    ∃ ε C₁ K τ₁ τ₂ Λ T κ₀ : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 1 ≤ C₁ ∧ 0 < K ∧ 0 < τ₁ ∧ 0 < τ₂ ∧
      τ₁ + τ₂ ≤ Λ ∧ 0 < T ∧ 0 < κ₀ ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon), T ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
      (0 < (u : ℝ) ∧ (u : ℝ) ∉ F.observation.eventTimes) →
      ∀ (x0 : ((sliceTowerHistory s).stageAt u).Carrier) (r0 : ℝ), 0 < r0 →
        r0 ≤ Hp.parameters.neckRadius u →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - Λ * r0 ^ 2) u →
          ∀ h, C₁ * (Hp.records m i).nominalRadius h ≤ r0) →
        (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x0 r0,
          SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) q (-(r0 ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x0 (r0 / 2),
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r0 / 2 →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
                ((sliceTowerHistory s).activeStage u) u) z ρ) →
        ∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hat : a ≤ u)
          (X : BackwardPointTrace (sliceTowerHistory s)
            ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage u)
            ((sliceTowerHistory s).activeStage_mono hat) x0),
          (a : ℝ) = (u : ℝ) - τ₁ * r0 ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ u),
            (sliceTowerHistory s).isTracedRegion w
              (X.point ((sliceTowerHistory s).activeStage w)
                ((sliceTowerHistory s).activeStage_mono haw)
                ((sliceTowerHistory s).activeStage_mono hwu))
              (κ₀ * r0) (τ₂ * r0 ^ 2) (K * (r0 ^ 2)⁻¹))
    (hSTEP : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ θ τ₆ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ 0 < τ₆ ∧
      ∀ τ₁ τ₂ : ℝ, 0 < τ₁ → τ₁ ≤ τ₆ → 0 < τ₂ → τ₂ ≤ τ₆ →
      ∃ K₆ : ℝ, 0 < K₆ ∧ ∀ K : ℝ, K₆ ≤ K →
      ∃ κ₆ : ℝ, 0 < κ₆ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₆ →
      ∃ C₆ Λ₆ : ℝ, 1 ≤ C₆ ∧ τ₁ + τ₂ ≤ Λ₆ ∧ ∀ C : ℝ, C₆ ≤ C → ∀ Λ : ℝ, Λ₆ ≤ Λ →
      ∃ b₆ : ℝ, 0 < b₆ ∧ ∀ b : ℝ, 0 < b → b ≤ b₆ →
      ∃ T₆ : ℝ, ∀ T : ℝ, T₆ ≤ T →
     (∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon), T ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
        (0 < (u : ℝ) ∧ (u : ℝ) ∉ F.observation.eventTimes) →
      ∀ (x : ((sliceTowerHistory s).stageAt u).Carrier) (r : ℝ), 0 < r → Hp.parameters.neckRadius (u : ℝ) < r →
        r ≤ b * Real.sqrt u →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - Λ * r ^ 2) u →
          ∀ h, C * (Hp.records m i).nominalRadius h ≤ r) →
        (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) q (-(r ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) z ρ) →
        (∀ (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon)
          (y : ((sliceTowerHistory s).stageAt v).Carrier) (r' : ℝ), v ≤ u →
          (u : ℝ) - Λ * r ^ 2 ≤ v - Λ * r' ^ 2 → θ * Hp.parameters.neckRadius (u : ℝ) ≤ r' →
          r' ≤ θ * r → (0 < (v : ℝ) ∧ (v : ℝ) ∉ F.observation.eventTimes) → r' ≤ b * Real.sqrt v →
          (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) y r',
            SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) q (-(r' ^ 2)⁻¹)) →
          (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) y r',
            ∀ ρ : ℝ, 0 < ρ → ρ ≤ r' →
              ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
                DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) z ρ) →
          (∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ v)
            (X : BackwardPointTrace (sliceTowerHistory s)
              ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage v)
              ((sliceTowerHistory s).activeStage_mono hau) y),
            (a : ℝ) = v - τ₁ * r' ^ 2 ∧
            ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ v),
              (sliceTowerHistory s).isTracedRegion w
                (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
                  ((sliceTowerHistory s).activeStage_mono hwu))
                (κ * r') (τ₂ * r' ^ 2) (K * (r' ^ 2)⁻¹))) →
        (∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ u)
          (X : BackwardPointTrace (sliceTowerHistory s)
            ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage u)
            ((sliceTowerHistory s).activeStage_mono hau) x),
          (a : ℝ) = u - τ₁ * r ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ u),
            (sliceTowerHistory s).isTracedRegion w
              (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
                ((sliceTowerHistory s).activeStage_mono hwu))
              (κ * r) (τ₂ * r ^ 2) (K * (r ^ 2)⁻¹)))) :
    ∃ ε θ C K τ₁ τ₂ κ Λ b T : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧ 1 ≤ C ∧ 0 < K ∧
      0 < τ₁ ∧ 0 < τ₂ ∧ 0 < κ ∧ τ₁ + τ₂ ≤ Λ ∧ 0 < b ∧ b ≤ 1 / (2 * (Λ + τ₁ + τ₂ + 1)) ∧ 0 < T ∧
      2 * Λ * Hp.parameters.neckRadius 0 ^ 2 ≤ T ∧
     (∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon), T ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
        (0 < (u : ℝ) ∧ (u : ℝ) ∉ F.observation.eventTimes) →
      ∀ (x : ((sliceTowerHistory s).stageAt u).Carrier) (r : ℝ), 0 < r → r ≤ Hp.parameters.neckRadius (u : ℝ) →
        r ≤ b * Real.sqrt u →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - Λ * r ^ 2) u →
          ∀ h, C * (Hp.records m i).nominalRadius h ≤ r) →
        (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) q (-(r ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) z ρ) →
        (∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ u)
          (X : BackwardPointTrace (sliceTowerHistory s)
            ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage u)
            ((sliceTowerHistory s).activeStage_mono hau) x),
          (a : ℝ) = u - τ₁ * r ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ u),
            (sliceTowerHistory s).isTracedRegion w
              (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
                ((sliceTowerHistory s).activeStage_mono hwu))
              (κ * r) (τ₂ * r ^ 2) (K * (r ^ 2)⁻¹))) ∧
     (∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon), T ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
        (0 < (u : ℝ) ∧ (u : ℝ) ∉ F.observation.eventTimes) →
      ∀ (x : ((sliceTowerHistory s).stageAt u).Carrier) (r : ℝ), 0 < r → Hp.parameters.neckRadius (u : ℝ) < r →
        r ≤ b * Real.sqrt u →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - Λ * r ^ 2) u →
          ∀ h, C * (Hp.records m i).nominalRadius h ≤ r) →
        (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) q (-(r ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) z ρ) →
        (∀ (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon)
          (y : ((sliceTowerHistory s).stageAt v).Carrier) (r' : ℝ), v ≤ u →
          (u : ℝ) - Λ * r ^ 2 ≤ v - Λ * r' ^ 2 → θ * Hp.parameters.neckRadius (u : ℝ) ≤ r' →
          r' ≤ θ * r → (0 < (v : ℝ) ∧ (v : ℝ) ∉ F.observation.eventTimes) → r' ≤ b * Real.sqrt v →
          (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) y r',
            SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) q (-(r' ^ 2)⁻¹)) →
          (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) y r',
            ∀ ρ : ℝ, 0 < ρ → ρ ≤ r' →
              ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
                DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) z ρ) →
          (∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ v)
            (X : BackwardPointTrace (sliceTowerHistory s)
              ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage v)
              ((sliceTowerHistory s).activeStage_mono hau) y),
            (a : ℝ) = v - τ₁ * r' ^ 2 ∧
            ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ v),
              (sliceTowerHistory s).isTracedRegion w
                (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
                  ((sliceTowerHistory s).activeStage_mono hwu))
                (κ * r') (τ₂ * r' ^ 2) (K * (r' ^ 2)⁻¹))) →
        (∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ u)
          (X : BackwardPointTrace (sliceTowerHistory s)
            ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage u)
            ((sliceTowerHistory s).activeStage_mono hau) x),
          (a : ℝ) = u - τ₁ * r ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ u),
            (sliceTowerHistory s).isTracedRegion w
              (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
                ((sliceTowerHistory s).activeStage_mono hwu))
              (κ * r) (τ₂ * r ^ 2) (K * (r ^ 2)⁻¹))) := by
  obtain ⟨ε, C₁', K', τ₁', τ₂', Λ', T', κ', hε, hε2, hC₁', hK', hτ₁', hτ₂', hΛ', hT', hκ', hsub⟩ :=
    hsub86N
  obtain ⟨θ, τ₆, hθ, hθ2, hτ₆, hS⟩ := hSTEP ε hε hε2
  obtain ⟨τ₁, hτ₁def⟩ : ∃ τ : ℝ, τ = min τ₁' τ₆ := ⟨_, rfl⟩
  obtain ⟨τ₂, hτ₂def⟩ : ∃ τ : ℝ, τ = min τ₂' τ₆ := ⟨_, rfl⟩
  have hτ₁pos : 0 < τ₁ := hτ₁def ▸ lt_min hτ₁' hτ₆
  have hτ₂pos : 0 < τ₂ := hτ₂def ▸ lt_min hτ₂' hτ₆
  have hτ₁₆ : τ₁ ≤ τ₆ := hτ₁def ▸ min_le_right _ _
  have hτ₂₆ : τ₂ ≤ τ₆ := hτ₂def ▸ min_le_right _ _
  have hτ₁' : τ₁ ≤ τ₁' := hτ₁def ▸ min_le_left _ _
  have hτ₂' : τ₂ ≤ τ₂' := hτ₂def ▸ min_le_left _ _
  obtain ⟨K₆, hK₆, hS⟩ := hS τ₁ τ₂ hτ₁pos hτ₁₆ hτ₂pos hτ₂₆
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = max K' K₆ := ⟨_, rfl⟩
  have hKK₆ : K₆ ≤ K := hKdef ▸ le_max_right _ _
  have hKK' : K' ≤ K := hKdef ▸ le_max_left _ _
  obtain ⟨κ₆, hκ₆, hS⟩ := hS K hKK₆
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = min κ' κ₆ := ⟨_, rfl⟩
  have hκpos : 0 < κ := hκdef ▸ lt_min hκ' hκ₆
  have hκκ₆ : κ ≤ κ₆ := hκdef ▸ min_le_right _ _
  have hκκ' : κ ≤ κ' := hκdef ▸ min_le_left _ _
  obtain ⟨C₆, Λ₆, hC₆, -, hS⟩ := hS κ hκpos hκκ₆
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max C₁' C₆ := ⟨_, rfl⟩
  have hCC₆ : C₆ ≤ C := hCdef ▸ le_max_right _ _
  have hCC₁ : C₁' ≤ C := hCdef ▸ le_max_left _ _
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = max Λ' Λ₆ := ⟨_, rfl⟩
  have hΛΛ₆ : Λ₆ ≤ Λ := hΛdef ▸ le_max_right _ _
  have hΛΛ' : Λ' ≤ Λ := hΛdef ▸ le_max_left _ _
  have hτΛ : τ₁ + τ₂ ≤ Λ := by linarith
  obtain ⟨b₆, hb₆, hS⟩ := hS C hCC₆ Λ hΛΛ₆
  have hden : 0 < 2 * (Λ + τ₁ + τ₂ + 1) := by linarith
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = min b₆ (1 / (2 * (Λ + τ₁ + τ₂ + 1))) := ⟨_, rfl⟩
  have hbpos : 0 < b := hbdef ▸ lt_min hb₆ (by positivity)
  have hbb₆ : b ≤ b₆ := hbdef ▸ min_le_left _ _
  have hbL : b ≤ 1 / (2 * (Λ + τ₁ + τ₂ + 1)) := hbdef ▸ min_le_right _ _
  obtain ⟨T₆, hS⟩ := hS b hbpos hbb₆
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ,
      T = max (max T' T₆) (2 * Λ * Hp.parameters.neckRadius 0 ^ 2) := ⟨_, rfl⟩
  have hTT₆ : T₆ ≤ T := hTdef ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hTT' : T' ≤ T := hTdef ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hTn : 2 * Λ * Hp.parameters.neckRadius 0 ^ 2 ≤ T := hTdef ▸ le_max_right _ _
  have hC1 : 1 ≤ C := hC₁'.trans hCC₁
  have hKpos : 0 < K := hK'.trans_le hKK'
  exact ⟨ε, θ, C, K, τ₁, τ₂, κ, Λ, b, T, hε, hε2, hθ, hθ2, hC1, hKpos, hτ₁pos, hτ₂pos, hκpos,
    hτΛ, hbpos, hbL, hT'.trans_le hTT', hTn,
    exists_traced_region_of_parameter_bounds Hp (b := b) hCC₁ hΛΛ' hTT' hK' hKK' hτ₁pos hτ₁' hτ₂pos hτ₂' hκpos hκκ'
      hsub,
    hS T hTT₆⟩

theorem exists_traced_regions_of_uniform_step {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    {Ctime : ℝ≥0} (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime)
    (hscale : ∀ n (i : Fin (F.tower.history n).eventCount)
      (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex) (z : Manifold.ThreeBall),
      ((Hp.records n i).static b).neck.scale / 2 ≤
        metricScalarAt ((Hp.records n i).static b).witness.metric
          (((Hp.records n i).static b).witness.cap z))
    (hSTEP : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ θ τ₆ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ 0 < τ₆ ∧
      ∀ τ₁ τ₂ : ℝ, 0 < τ₁ → τ₁ ≤ τ₆ → 0 < τ₂ → τ₂ ≤ τ₆ →
      ∃ K₆ : ℝ, 0 < K₆ ∧ ∀ K : ℝ, K₆ ≤ K →
      ∃ κ₆ : ℝ, 0 < κ₆ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₆ →
      ∃ C₆ Λ₆ : ℝ, 1 ≤ C₆ ∧ τ₁ + τ₂ ≤ Λ₆ ∧ ∀ C : ℝ, C₆ ≤ C → ∀ Λ : ℝ, Λ₆ ≤ Λ →
      ∃ b₆ : ℝ, 0 < b₆ ∧ ∀ b : ℝ, 0 < b → b ≤ b₆ →
      ∃ T₆ : ℝ, ∀ T : ℝ, T₆ ≤ T →
     (∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon), T ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
        (0 < (u : ℝ) ∧ (u : ℝ) ∉ F.observation.eventTimes) →
      ∀ (x : ((sliceTowerHistory s).stageAt u).Carrier) (r : ℝ), 0 < r → Hp.parameters.neckRadius (u : ℝ) < r →
        r ≤ b * Real.sqrt u →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - Λ * r ^ 2) u →
          ∀ h, C * (Hp.records m i).nominalRadius h ≤ r) →
        (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) q (-(r ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) z ρ) →
        (∀ (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon)
          (y : ((sliceTowerHistory s).stageAt v).Carrier) (r' : ℝ), v ≤ u →
          (u : ℝ) - Λ * r ^ 2 ≤ v - Λ * r' ^ 2 → θ * Hp.parameters.neckRadius (u : ℝ) ≤ r' →
          r' ≤ θ * r → (0 < (v : ℝ) ∧ (v : ℝ) ∉ F.observation.eventTimes) → r' ≤ b * Real.sqrt v →
          (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) y r',
            SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) q (-(r' ^ 2)⁻¹)) →
          (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) y r',
            ∀ ρ : ℝ, 0 < ρ → ρ ≤ r' →
              ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
                DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) z ρ) →
          (∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ v)
            (X : BackwardPointTrace (sliceTowerHistory s)
              ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage v)
              ((sliceTowerHistory s).activeStage_mono hau) y),
            (a : ℝ) = v - τ₁ * r' ^ 2 ∧
            ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ v),
              (sliceTowerHistory s).isTracedRegion w
                (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
                  ((sliceTowerHistory s).activeStage_mono hwu))
                (κ * r') (τ₂ * r' ^ 2) (K * (r' ^ 2)⁻¹))) →
        (∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ u)
          (X : BackwardPointTrace (sliceTowerHistory s)
            ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage u)
            ((sliceTowerHistory s).activeStage_mono hau) x),
          (a : ℝ) = u - τ₁ * r ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ u),
            (sliceTowerHistory s).isTracedRegion w
              (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
                ((sliceTowerHistory s).activeStage_mono hwu))
              (κ * r) (τ₂ * r ^ 2) (K * (r ^ 2)⁻¹)))) :
    ∃ ε C₁ K τ₁ τ₂ κ₀ b T : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 1 ≤ C₁ ∧ 0 < K ∧ 0 < τ₁ ∧ 0 < τ₂ ∧
      0 < κ₀ ∧ 0 < b ∧ (τ₁ + τ₂) * b ^ 2 ≤ 1 / 2 ∧ 0 < T ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (x0 : (s.history.stageAt (sliceTop s)).Carrier) (r0 : ℝ), 0 < r0 →
        r0 ≤ b * Real.sqrt s.time →
        (∀ n (i : Fin (F.tower.history n).eventCount),
          (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
          ∀ h, C₁ * (Hp.records n i).nominalRadius h ≤ r0) →
        (∀ q ∈ riemannianBallOf
            (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time) x0 r0,
          SectionalBoundedBelowAt
            (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time)
            q (-(r0 ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf
            (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time) x0 r0,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r0 →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time)
                z ρ) →
        ∃ (a : Icc (0 : ℝ) s.history.horizon) (hat : a ≤ sliceTop s)
          (X : BackwardPointTrace s.history (s.history.activeStage a)
            (s.history.activeStage (sliceTop s)) (s.history.activeStage_mono hat) x0),
          (a : ℝ) = s.time - τ₁ * r0 ^ 2 ∧
          ∀ (u : Icc (0 : ℝ) s.history.horizon) (hau : a ≤ u) (hut : u ≤ sliceTop s),
            s.history.isTracedRegion u
              (X.point (s.history.activeStage u) (s.history.activeStage_mono hau)
                (s.history.activeStage_mono hut))
              (κ₀ * r0) (τ₂ * r0 ^ 2) (K * (r0 ^ 2)⁻¹) :=
  exists_uniform_traced_regions_of_combined_bounds Hp (exists_baseStepConstants Hp (exists_backwardPointTrace_isTracedRegion_of_lower_sectional_bound_and_noncollapsed_ball Hp hdec hP2 hscale) hSTEP)

theorem exists_tracedRegion_of_seed_and_regionalCurvatureBound {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hSeed : ∀ ε K κ τ₁ τ₂ : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < K → 0 < κ → 0 < τ₁ → 0 < τ₂ →
      ∃ σ ℓ wst : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < ℓ ∧ ℓ ≤ τ₁ ∧ 0 < wst ∧
      ∀ s : RegularSlice F.observation, let N := sliceTowerHistory s;
      ∀ (v : Icc (0 : ℝ) N.horizon) (y : (N.stageAt v).Carrier) (r' : ℝ), 0 < r' →
        (∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v) y r',
          SectionalBoundedBelowAt (N.stageMetric (N.activeStage v) v) q (-(r' ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v) y r',
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r' →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (N.stageMetric (N.activeStage v) v) z ρ) →
        (∃ (a : Icc (0 : ℝ) N.horizon) (hav : a ≤ v)
          (X : BackwardPointTrace N (N.activeStage a) (N.activeStage v) (N.activeStage_mono hav) y),
          (a : ℝ) = v - τ₁ * r' ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) N.horizon) (haw : a ≤ w) (hwv : w ≤ v),
            N.isTracedRegion w
              (X.point (N.activeStage w) (N.activeStage_mono haw) (N.activeStage_mono hwv))
              (κ * r') (τ₂ * r' ^ 2) (K * (r' ^ 2)⁻¹)) →
        ∃ (a' : Icc (0 : ℝ) N.horizon) (ha' : a' ≤ v)
          (Y : BackwardPointTrace N (N.activeStage a') (N.activeStage v) (N.activeStage_mono ha') y),
          (a' : ℝ) = v - ℓ * r' ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) N.horizon) (haw : a' ≤ w) (hwv : w ≤ v),
            hasSmallParabolicCurvature N w
              (Y.point (N.activeStage w) (N.activeStage_mono haw) (N.activeStage_mono hwv))
              (σ * r') ∧
            ENNReal.ofReal (wst * (σ * r') ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (N.stageMetric (N.activeStage w) w)
                (Y.point (N.activeStage w) (N.activeStage_mono haw) (N.activeStage_mono hwv))
                (σ * r'))
    (hUR : ∀ σ ℓ wst : ℝ, 0 < σ → σ ≤ 1 → 0 < ℓ → 0 < wst →
      ∃ B c C₀ b₀ T₀ : ℝ, 0 < B ∧ 0 < c ∧ c ≤ ℓ ∧ 1 ≤ C₀ ∧ 0 < b₀ ∧ 0 < T₀ ∧
      ∀ s : RegularSlice F.observation, let N := sliceTowerHistory s;
      ∀ (u : Icc (0 : ℝ) N.horizon), T₀ ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
      ∀ (x : (N.stageAt u).Carrier) (r : ℝ), 0 < r → r ≤ b₀ * Real.sqrt u →
      ∀ (a : Icc (0 : ℝ) N.horizon) (hau : a ≤ u)
        (X : BackwardPointTrace N (N.activeStage a) (N.activeStage u) (N.activeStage_mono hau) x),
        (u : ℝ) - r ^ 2 ≤ a →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc ((a : ℝ) - c * r ^ 2) a →
          ∀ h, C₀ * (Hp.records m i).nominalRadius h ≤ r) →
        Reg N hau X r →
        ∀ y : (N.stageAt a).Carrier,
        y ∈ riemannianBallOf (N.stageMetric (N.activeStage a) a)
            (X.point (N.activeStage a) le_rfl (N.activeStage_mono hau)) (r / 2) →
        (∃ (a' : Icc (0 : ℝ) N.horizon) (ha' : a' ≤ a)
          (Y : BackwardPointTrace N (N.activeStage a') (N.activeStage a) (N.activeStage_mono ha') y),
          (a' : ℝ) = a - ℓ * r ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) N.horizon) (haw : a' ≤ w) (hwa : w ≤ a),
            hasSmallParabolicCurvature N w
              (Y.point (N.activeStage w) (N.activeStage_mono haw) (N.activeStage_mono hwa))
              (σ * r) ∧
            ENNReal.ofReal (wst * (σ * r) ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (N.stageMetric (N.activeStage w) w)
                (Y.point (N.activeStage w) (N.activeStage_mono haw) (N.activeStage_mono hwa))
                (σ * r)) →
        ∃ (ae : Icc (0 : ℝ) N.horizon) (haa : ae ≤ a)
          (Z : BackwardPointTrace N (N.activeStage ae) (N.activeStage a) (N.activeStage_mono haa)
            (X.point (N.activeStage a) le_rfl (N.activeStage_mono hau))),
          (ae : ℝ) = a - c * r ^ 2 ∧
          Reg N (haa.trans hau) (X.concat Z) r ∧
          ∀ (v : Icc (0 : ℝ) N.horizon) (hav : ae ≤ v) (hva : v ≤ a),
            ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
                ((X.concat Z).point (N.activeStage v) (N.activeStage_mono hav)
                  (N.activeStage_mono (hva.trans hau))) r,
              metricScalarAt (N.stageMetric (N.activeStage v) v) q ≤ B / r ^ 2)
    (hKL82R : ∀ w : ℝ, 0 < w → ∃ τ₈₂ M : ℝ, 0 < τ₈₂ ∧ τ₈₂ ≤ 1 ∧ 0 < M ∧
      (∀ (H : EventData.ObservedHistory.{u}) (top : Icc (0 : ℝ) H.horizon) (x0 : (H.stageAt top).Carrier)
          (r0 τ : ℝ) (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ top)
          (X : BackwardPointTrace H (H.activeStage a) (H.activeStage top)
            (H.activeStage_mono hat) x0),
          0 < r0 → 0 < τ → τ ≤ τ₈₂ → (a : ℝ) = top - τ * r0 ^ 2 →
          Reg H hat X r0 →
          ENNReal.ofReal (w * r0 ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage top) top) x0 r0 →
          ENNReal.ofReal (w * (r0 / 4) ^ 3 / 10) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage a) a)
              (X.point (H.activeStage a) le_rfl (H.activeStage_mono hat)) (r0 / 4)) ∧
      (∀ (H : EventData.ObservedHistory.{u}) (top : Icc (0 : ℝ) H.horizon) (x0 : (H.stageAt top).Carrier)
          (r0 : ℝ) (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ top)
          (X : BackwardPointTrace H (H.activeStage a) (H.activeStage top)
            (H.activeStage_mono hat) x0),
          0 < r0 → (a : ℝ) = top - τ₈₂ / 2 * r0 ^ 2 →
          Reg H hat X r0 →
          ENNReal.ofReal (w * r0 ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage top) top) x0 r0 →
          ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top),
            (top : ℝ) - τ₈₂ / 2 * r0 ^ 2 / 2 ≤ v →
            ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
                (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
                (r0 / 4),
              Real.sqrt (normSq0S (H.stageMetric (H.activeStage v) v) q 4
                  (metricRm04At (H.stageMetric (H.activeStage v) v) q)) ≤ M / r0 ^ 2)) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ θ τ₆ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ 0 < τ₆ ∧
      ∀ τ₁ τ₂ : ℝ, 0 < τ₁ → τ₁ ≤ τ₆ → 0 < τ₂ → τ₂ ≤ τ₆ →
      ∃ K₆ : ℝ, 0 < K₆ ∧ ∀ K : ℝ, K₆ ≤ K →
      ∃ κ₆ : ℝ, 0 < κ₆ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₆ →
      ∃ C₆ Λ₆ : ℝ, 1 ≤ C₆ ∧ τ₁ + τ₂ ≤ Λ₆ ∧ ∀ C : ℝ, C₆ ≤ C → ∀ Λ : ℝ, Λ₆ ≤ Λ →
      ∃ b₆ : ℝ, 0 < b₆ ∧ ∀ b : ℝ, 0 < b → b ≤ b₆ →
      ∃ T₆ : ℝ, ∀ T : ℝ, T₆ ≤ T →
     (∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon), T ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
        (0 < (u : ℝ) ∧ (u : ℝ) ∉ F.observation.eventTimes) →
      ∀ (x : ((sliceTowerHistory s).stageAt u).Carrier) (r : ℝ), 0 < r → Hp.parameters.neckRadius (u : ℝ) < r →
        r ≤ b * Real.sqrt u →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - Λ * r ^ 2) u →
          ∀ h, C * (Hp.records m i).nominalRadius h ≤ r) →
        (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) q (-(r ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) z ρ) →
        (∀ (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon)
          (y : ((sliceTowerHistory s).stageAt v).Carrier) (r' : ℝ), v ≤ u →
          (u : ℝ) - Λ * r ^ 2 ≤ v - Λ * r' ^ 2 → θ * Hp.parameters.neckRadius (u : ℝ) ≤ r' →
          r' ≤ θ * r → (0 < (v : ℝ) ∧ (v : ℝ) ∉ F.observation.eventTimes) → r' ≤ b * Real.sqrt v →
          (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) y r',
            SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) q (-(r' ^ 2)⁻¹)) →
          (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) y r',
            ∀ ρ : ℝ, 0 < ρ → ρ ≤ r' →
              ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
                DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) z ρ) →
          (∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ v)
            (X : BackwardPointTrace (sliceTowerHistory s)
              ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage v)
              ((sliceTowerHistory s).activeStage_mono hau) y),
            (a : ℝ) = v - τ₁ * r' ^ 2 ∧
            ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ v),
              (sliceTowerHistory s).isTracedRegion w
                (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
                  ((sliceTowerHistory s).activeStage_mono hwu))
                (κ * r') (τ₂ * r' ^ 2) (K * (r' ^ 2)⁻¹))) →
        (∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ u)
          (X : BackwardPointTrace (sliceTowerHistory s)
            ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage u)
            ((sliceTowerHistory s).activeStage_mono hau) x),
          (a : ℝ) = u - τ₁ * r ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ u),
            (sliceTowerHistory s).isTracedRegion w
              (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
                ((sliceTowerHistory s).activeStage_mono hwu))
              (κ * r) (τ₂ * r ^ 2) (K * (r ^ 2)⁻¹))) := by
  intro ε hε hε2
  have hω : 0 < euclideanUnitBallVolume 3 := euclideanUnitBallVolume_pos 3
  have hw : 0 < (1 - ε) * euclideanUnitBallVolume 3 := mul_pos (by linarith only [hε2]) hω
  obtain ⟨τ₈₂, M, hτ₈₂, hτ₈₂1, hM, hvolR, himpR⟩ := hKL82R _ hw
  obtain ⟨θ, hθ, hθ4, hsel⟩ := child_select.{u} hw hε
  obtain ⟨Phi, hPhi, hpinch⟩ := pinching_prefix Hp
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hθ2 : θ ^ 2 ≤ 1 / 16 := by
    have := pow_le_pow_left₀ hθ.le hθ4 2
    norm_num at this ⊢
    exact this
  refine ⟨θ, min (τ₈₂ / 2 / 8) (Real.log 2 / (36 * M)), hθ, by linarith only [hθ4],
    lt_min (by positivity) (by positivity), ?_⟩
  intro τ₁ τ₂ hτ₁ hτ₁6 hτ₂ hτ₂6
  obtain ⟨hτ₁D, -⟩ := le_min_iff.mp hτ₁6
  obtain ⟨hτ₂D, hτ₂M⟩ := le_min_iff.mp hτ₂6
  have hK6 : 0 < max (max 200 (2 * M)) (max (10 / τ₁) (10 / τ₂)) :=
    lt_of_lt_of_le (by norm_num) ((le_max_left 200 (2 * M)).trans (le_max_left _ _))
  refine ⟨max (max 200 (2 * M)) (max (10 / τ₁) (10 / τ₂)), hK6, fun K hKK => ?_⟩
  have hK : 0 < K := lt_of_lt_of_le hK6 hKK
  have hMK : M ≤ K :=
    le_trans (by linarith only [hM]) (((le_max_right 200 (2 * M)).trans (le_max_left _ _)).trans hKK)
  refine ⟨1 / 40, by norm_num, fun κ hκ hκb => ?_⟩
  obtain ⟨σc, ℓc, wst, hσc, hσc1, hℓc, hℓcτ, hwst, hSeed1⟩ :=
    hSeed ε K κ τ₁ τ₂ hε hε2 hK hκ hτ₁ hτ₂
  have hθ1 : θ ≤ 1 := by linarith only [hθ4]
  obtain ⟨Bu, c, C₀, b₀, T₀, -, hc, hcℓ, hC₀, hb₀, -, hU1⟩ :=
    hUR (σc * θ) (ℓc * θ ^ 2) wst (mul_pos hσc hθ) ((mul_le_of_le_one_right hσc.le hθ1).trans hσc1)
      (by positivity) hwst
  have hcτ₁ : c ≤ τ₁ := hcℓ.trans
    ((mul_le_of_le_one_right hℓc.le (by linarith only [hθ2])).trans hℓcτ)
  refine ⟨C₀, τ₁ + τ₂ + 2, hC₀, by linarith only, fun C hC Λ hΛ => ?_⟩
  refine ⟨min b₀ (1 / 2), lt_min hb₀ (by norm_num), fun b hb hb6 => ?_⟩
  obtain ⟨hba, hbb⟩ : b ≤ b₀ ∧ b ≤ 1 / 2 := le_min_iff.mp hb6
  refine ⟨T₀, fun T hT0 => ?_⟩
  intro s hTs u hTu hus hreg x r hr hneck hrb hguard hsec hvol hIH
  have hu0 : 0 ≤ (u : ℝ) := u.2.1
  have hr2 : 0 < r ^ 2 := by positivity
  have hr2u : r ^ 2 ≤ (u : ℝ) / 4 := by
    have h1 : r ^ 2 ≤ (b * Real.sqrt u) ^ 2 := pow_le_pow_left₀ hr.le hrb 2
    rw [mul_pow, Real.sq_sqrt hu0] at h1
    have hb2 : b ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ hb.le hbb 2
      norm_num at this ⊢
      exact this
    have hb2u : b ^ 2 * u ≤ 1 / 4 * u := mul_le_mul_of_nonneg_right hb2 hu0
    linarith only [h1, hb2u]
  have hru : r ^ 2 < u := by linarith only [hr2u, hreg.1]
  have hΛ2 : 2 ≤ Λ := by linarith only [hΛ, hτ₁, hτ₂]
  have hΛr : 2 * r ^ 2 ≤ Λ * r ^ 2 := mul_le_mul_of_nonneg_right hΛ2 hr2.le
  have hΛr0 : 0 ≤ Λ * r ^ 2 := by linarith only [hΛr, hr2]
  have hfin : (F.observation.eventTimes ∩ Ioc 0 (u : ℝ)).Finite := by
    rw [F.observation.eventTimes_inter u hu0]
    exact EventData.ObservedHistory.eventTimes_finite _
  have hvolr := hvol x (DifferentialGeometry.RicciFlow.LongTime.mem_riemannianBallOf_self _ x hr) r hr le_rfl
  have hvol4 : ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * (r / 4) ^ 3 / 10) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
        ((sliceTowerHistory s).activeStage u) u) x (r / 4) :=
    (ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ (1 - ε) * euclideanUnitBallVolume 3 * (r / 4) ^ 3 := by positivity
      linarith only [this])).trans
      (hvol x (DifferentialGeometry.RicciFlow.LongTime.mem_riemannianBallOf_self _ x hr) (r / 4) (by positivity) (by linarith only [hr]))
  obtain ⟨a, hau, X, ha, hReg⟩ :=
    @depth_reach_R ((1 - ε) * euclideanUnitBallVolume 3) τ₈₂ hτ₈₂1
      (fun H top x0 r0 τ a hat X _ _ _ hr0 hτ hττ ha hRegA hvt =>
        hvolR H top x0 r0 τ a hat X hr0 hτ hττ ha hRegA hvt)
      (sliceTowerHistory s) F.observation.eventTimes Phi u hPhi
      (fun v hv => hpinch s v ((Subtype.coe_le_coe.mpr hv).trans hus)) hfin hreg.2 x r c hr hc hru
      hsec hvolr hvol4 (fun a hau X hrega hlow hRegA hvolb => by
        obtain ⟨y, hy, hchild⟩ := hsel (sliceTowerHistory s) a
          (X.point ((sliceTowerHistory s).activeStage a) le_rfl
            ((sliceTowerHistory s).activeStage_mono hau)) r hr (hRegA.1 a le_rfl hau) hvolb
        have hθr : 0 < θ * r := mul_pos hθ hr
        obtain ⟨hcs, hce⟩ := hchild (θ * r) hθr le_rfl
        have hwin : (u : ℝ) - Λ * r ^ 2 ≤ a - Λ * (θ * r) ^ 2 := by
          have h1 : Λ * r ^ 2 * θ ^ 2 ≤ Λ * r ^ 2 * (1 / 16) :=
            mul_le_mul_of_nonneg_left hθ2 hΛr0
          have e : Λ * (θ * r) ^ 2 = Λ * r ^ 2 * θ ^ 2 := by ring
          rw [e]
          linarith only [h1, hlow, hΛr, hΛr0]
        have hθu : θ * Real.sqrt u ≤ Real.sqrt a := by
          have e : Real.sqrt (θ ^ 2 * u) = θ * Real.sqrt u := by
            rw [Real.sqrt_mul (sq_nonneg θ), Real.sqrt_sq hθ.le]
          rw [← e]
          apply Real.sqrt_le_sqrt
          linarith only [mul_le_mul_of_nonneg_right hθ2 hu0, hlow, hr2u, hu0]
        have hbs : θ * r ≤ b * Real.sqrt a :=
          calc θ * r ≤ θ * (b * Real.sqrt u) := mul_le_mul_of_nonneg_left hrb hθ.le
            _ = b * (θ * Real.sqrt u) := by ring
            _ ≤ b * Real.sqrt a := mul_le_mul_of_nonneg_left hθu hb.le
        have hgood := hIH a y (θ * r) hau hwin (mul_le_mul_of_nonneg_left hneck.le hθ.le) le_rfl
          hrega hbs hcs hce
        obtain ⟨a', ha', Y, ha'eq, hY⟩ := hSeed1 s a y (θ * r) hθr hcs hce hgood
        have hcut : ∀ m (i : Fin (F.tower.history m).eventCount),
            (F.tower.history m).time i.succ ∈ Icc ((a : ℝ) - c * r ^ 2) a →
            ∀ h, C₀ * (Hp.records m i).nominalRadius h ≤ r := by
          intro m i hi h
          have hcr : c * r ^ 2 ≤ τ₁ * r ^ 2 := mul_le_mul_of_nonneg_right hcτ₁ hr2.le
          have hau' : (a : ℝ) ≤ u := hau
          have hΛτ : (τ₁ + 1) * r ^ 2 ≤ Λ * r ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith only [hΛ, hτ₂]) hr2.le
          have hi1 := hi.1
          have hi' : (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - Λ * r ^ 2) u :=
            ⟨by linarith only [hi1, hlow, hcr, hΛτ], hi.2.trans hau'⟩
          have hn := (Hp.records m i).nominal_pos h
          have hg := hguard m i hi' h
          have hCn := mul_le_mul_of_nonneg_right hC hn.le
          exact hCn.trans hg
        exact Exists.imp
          (fun (ae : Icc (0 : ℝ) (sliceTowerHistory s).horizon) => Exists.imp
            (fun (haa : ae ≤ a) => Exists.imp
              (fun (_Z : BackwardPointTrace (sliceTowerHistory s)
                  ((sliceTowerHistory s).activeStage ae) ((sliceTowerHistory s).activeStage a)
                  ((sliceTowerHistory s).activeStage_mono haa)
                  (X.point ((sliceTowerHistory s).activeStage a) le_rfl
                    ((sliceTowerHistory s).activeStage_mono hau))) =>
                And.imp_right And.left)))
          (hU1 s u (hT0.trans hTu) hus x r hr
            (hrb.trans (mul_le_mul_of_nonneg_right hba (Real.sqrt_nonneg _))) a hau X hlow hcut
            hRegA y (riemannianBallOf_mono _ _ (by linarith only [hr]) hy)
            ⟨a', ha', Y, by rw [ha'eq]; ring, fun w haw hwa => by
              rw [mul_assoc σc θ r]; exact hY w haw hwa⟩))
      (τ₈₂ / 2) (by positivity) (by linarith only [hτ₈₂])
  have himp := himpR (sliceTowerHistory s) u x r a hau X hr ha hReg hvolr
  have hDr : 0 ≤ τ₈₂ / 2 * r ^ 2 / 2 := by positivity
  have ha₁0 : (a : ℝ) ≤ (u : ℝ) - τ₈₂ / 2 * r ^ 2 / 2 := by rw [ha]; linarith only [hDr]
  let a₁ : Icc (0 : ℝ) (sliceTowerHistory s).horizon :=
    ⟨(u : ℝ) - τ₈₂ / 2 * r ^ 2 / 2, a.2.1.trans ha₁0, (sub_le_self _ hDr).trans u.2.2⟩
  have haa₁ : a ≤ a₁ := ha₁0
  have ha₁u : a₁ ≤ u := show (u : ℝ) - τ₈₂ / 2 * r ^ 2 / 2 ≤ u from sub_le_self _ hDr
  have hlog : 36 * M * τ₂ ≤ Real.log 2 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 36 * M)).mp hτ₂M
    linarith only [h1]
  have hwin1 : (a₁ : ℝ) + (τ₁ + τ₂) * r ^ 2 ≤ u := by
    have h1 : τ₁ * r ^ 2 ≤ τ₈₂ / 2 / 8 * r ^ 2 := mul_le_mul_of_nonneg_right hτ₁D hr2.le
    have h2 : τ₂ * r ^ 2 ≤ τ₈₂ / 2 / 8 * r ^ 2 := mul_le_mul_of_nonneg_right hτ₂D hr2.le
    have h3 : 0 ≤ τ₈₂ * r ^ 2 := by positivity
    change (u : ℝ) - τ₈₂ / 2 * r ^ 2 / 2 + (τ₁ + τ₂) * r ^ 2 ≤ u
    nlinarith only [h1, h2, h3]
  exact good_of_improved_R (sliceTowerHistory s) ha₁u
    (X.restrictFirst ((sliceTowerHistory s).activeStage_mono haa₁)
      ((sliceTowerHistory s).activeStage_mono ha₁u))
    hr hM hτ₁ hτ₂ hlog hwin1 hκ hκb hMK
    (fun v hav hvu q hq => himp v (haa₁.trans hav) hvu hav q hq)
    (fun i hf hl => by
      obtain ⟨_, _, hball, _⟩ := hReg.2.2 i
        (((sliceTowerHistory s).activeStage_mono haa₁).trans hf) hl
      exact (riemannianBallOf_mono _ _ (by linarith only [hr]) ).trans hball)

theorem exists_tracedRegion_of_regularSlice {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    {Ctime : ℝ≥0} (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime)
    (hprof : Hp.parameters.modelAccuracy ≤ (DifferentialGeometry.RicciFlow.LongTime.hscale_of_prof.{u}).choose ∧
      2 ≤ Hp.parameters.modelOrder ∧ DifferentialGeometry.Geometry.Neck.transitionEnd + 1 ≤ Hp.parameters.modelRadius) :
    ∃ ε C₁ K τ₁ τ₂ κ₀ b T : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 1 ≤ C₁ ∧ 0 < K ∧ 0 < τ₁ ∧ 0 < τ₂ ∧
      0 < κ₀ ∧ 0 < b ∧ (τ₁ + τ₂) * b ^ 2 ≤ 1 / 2 ∧ 0 < T ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (x0 : (s.history.stageAt (sliceTop s)).Carrier) (r0 : ℝ), 0 < r0 →
        r0 ≤ b * Real.sqrt s.time →
        (∀ n (i : Fin (F.tower.history n).eventCount),
          (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
          ∀ h, C₁ * (Hp.records n i).nominalRadius h ≤ r0) →
        (∀ q ∈ riemannianBallOf
            (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time) x0 r0,
          SectionalBoundedBelowAt
            (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time)
            q (-(r0 ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf
            (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time) x0 r0,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r0 →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time)
                z ρ) →
        ∃ (a : Icc (0 : ℝ) s.history.horizon) (hat : a ≤ sliceTop s)
          (X : BackwardPointTrace s.history (s.history.activeStage a)
            (s.history.activeStage (sliceTop s)) (s.history.activeStage_mono hat) x0),
          (a : ℝ) = s.time - τ₁ * r0 ^ 2 ∧
          ∀ (u : Icc (0 : ℝ) s.history.horizon) (hau : a ≤ u) (hut : u ≤ sliceTop s),
            s.history.isTracedRegion u
              (X.point (s.history.activeStage u) (s.history.activeStage_mono hau)
                (s.history.activeStage_mono hut))
              (κ₀ * r0) (τ₂ * r0 ^ 2) (K * (r0 ^ 2)⁻¹) :=
  exists_traced_regions_of_uniform_step Hp hdec hP2
    ((DifferentialGeometry.RicciFlow.LongTime.hscale_of_prof.{u}).choose_spec.2 Hp hprof)
    (exists_tracedRegion_of_seed_and_regionalCurvatureBound Hp (hSeed Hp)
      (regular_trace_extension_of_strip_seed Hp hdec hprof) exists_regionalVolumeAndCurvatureBounds)

end DifferentialGeometry.RicciFlow.LongTime
