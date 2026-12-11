module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EmptyThickCores
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PatchCore
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitInterfaceProps
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceDefectQuad
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StageLift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularInterchange
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WeakBootstrap

public section

section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.LongTime Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem eventually_normalizedRicciDefect_lt_of_seq {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hneg : EventuallyNegativeScalar F)
    (hLTF03 : ∀ (S : LatePointSequence F) (a v L : ℝ),
      SeedHyperbolicOnFixedBallsSeq Hp hdec hneg S a v L)
    (a v L ε : ℝ) (ha : 0 < a) (hv : 0 < v) (hL : 0 < L) (hε : 0 < ε) :
    ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ p : s.stage.Carrier, HasNormalizedSeed s p a v →
        ∀ q ∈ riemannianBallOf s.normalizedMetric p L, NormalizedRicciDefect s q < ε := by
  let Good : ℝ → Prop := fun t =>
    ∀ s : RegularSlice F.observation, t ≤ s.time →
      ∀ p : s.stage.Carrier, HasNormalizedSeed s p a v →
        ∀ q ∈ riemannianBallOf s.normalizedMetric p L, NormalizedRicciDefect s q < ε
  have hGood : ∀ u : ℕ → ℝ, Tendsto u atTop atTop → ∀ᶠ n in atTop, Good (u n) := by
    intro u hu
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    obtain ⟨ns, hns, hbad⟩ := Filter.exists_seq_forall_of_frequently hnot
    have hu' : Tendsto (fun n => u (ns n)) atTop atTop := hu.comp hns
    dsimp only [Good] at hbad
    push Not at hbad
    choose s hsT p hseed q hqL hq using hbad
    let S : LatePointSequence F :=
      { slices := fun j => s j
        times_tendsto := tendsto_atTop_mono (fun j => hsT j) hu'
        point := fun j => p j }
    have hev := hLTF03 S a v L ha hv hL (fun j => hseed j) ε hε
    obtain ⟨j, hj⟩ := hev.exists
    exact absurd (hj (q j) (hqL j)) (not_lt.mpr (hq j))
  have hmain : ∀ᶠ t in atTop, Good t :=
    Filter.eventually_iff_seq_eventually.2 hGood
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hmain
  exact ⟨T, fun s hs => hT s.time hs s le_rfl⟩

end DifferentialGeometry.RicciFlow.LongTime

end
end

section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.LongTime Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem vector_threshold {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hneg : EventuallyNegativeScalar F)
    (hLTF03 : ∀ (S : LatePointSequence F) (a v L : ℝ),
      SeedHyperbolicOnFixedBallsSeq Hp hdec hneg S a v L)
    (a v L ε : ℝ) (ha : 0 < a) (hv : 0 < v) (hL : 0 < L) (hε : 0 < ε) :
    ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ p : s.stage.Carrier, HasNormalizedSeed s p a v →
        ∀ q ∈ riemannianBallOf s.normalizedMetric p L, ∀ V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q,
          |2 * s.time * ricciTensor s.metric q V V + s.metric.inner q V V| ≤
            ε * s.metric.inner q V V := by
  obtain ⟨T, hT⟩ := eventually_normalizedRicciDefect_lt_of_seq Hp hdec hneg hLTF03 a v L ε ha hv hL hε
  refine ⟨T, fun s hs p hp q hq V => ?_⟩
  exact (slice_defect_quad s q V).trans
    (mul_le_mul_of_nonneg_right (hT s hs p hp q hq).le (metric_inner_self_nonneg _ _ _))

end DifferentialGeometry.RicciFlow.LongTime

end
end


set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Comparison DifferentialGeometry.Geometry.Hyperbolic
  DifferentialGeometry.Geometry.Collapse DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section Regular

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

private theorem seed_transport {A B : ThreeManifold.EventData.OrientedThreeStage.{u}} (h : A = B) (gA : A.Metric) (gB : B.Metric)
    (hg : HEq gA gB) {c : ℝ} (hc : 0 < c) (a v L ε : ℝ)
    (HA : ∀ p : A.Carrier,
      (∀ q ∈ riemannianBallOf (scaleMetric c⁻¹ (inv_pos.mpr hc) gA) p a,
        SectionalBoundedBelowAt (scaleMetric c⁻¹ (inv_pos.mpr hc) gA) q (-(a ^ 2)⁻¹)) →
      ENNReal.ofReal (v * a ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric c⁻¹ (inv_pos.mpr hc) gA) p a →
      ∀ q ∈ riemannianBallOf (scaleMetric c⁻¹ (inv_pos.mpr hc) gA) p L, ∀ V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q,
        |2 * c * ricciTensor gA q V V + gA.inner q V V| ≤ ε * gA.inner q V V) :
    ∀ p : B.Carrier,
      (∀ q ∈ riemannianBallOf (scaleMetric c⁻¹ (inv_pos.mpr hc) gB) p a,
        SectionalBoundedBelowAt (scaleMetric c⁻¹ (inv_pos.mpr hc) gB) q (-(a ^ 2)⁻¹)) →
      ENNReal.ofReal (v * a ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric c⁻¹ (inv_pos.mpr hc) gB) p a →
      ∀ q ∈ riemannianBallOf (scaleMetric c⁻¹ (inv_pos.mpr hc) gB) p L, ∀ V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q,
        |2 * c * ricciTensor gB q V V + gB.inner q V V| ≤ ε * gB.inner q V V := by
  subst h
  have h' := eq_of_heq hg
  subst h'
  exact HA

variable {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

theorem uniformVectorThreshold_on_surgeryHistory {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hneg : EventuallyNegativeScalar F)
    (hLTF03 : ∀ (S : LatePointSequence F) (a v L : ℝ),
      SeedHyperbolicOnFixedBallsSeq Hp hdec hneg S a v L)
    (a v L ε : ℝ) (ha : 0 < a) (hv : 0 < v) (hL : 0 < L) (hε : 0 < ε) :
    ∃ T' : ℝ, ∀ n : ℕ, ∀ s' : ℝ, T' ≤ s' → ∀ hs' : 0 < s', s' ≤ (F.tower.history n).toHistory.horizon →
      (F.tower.history n).toHistory.time (actS (F.tower.history n).toHistory s') < s' →
      ∀ p' : ((F.tower.history n).toHistory.stage
          (actS (F.tower.history n).toHistory s')).Carrier,
        (∀ q ∈ riemannianBallOf
            (scaleMetric s'⁻¹ (inv_pos.mpr hs') ((F.tower.history n).toHistory.stageMetric
              (actS (F.tower.history n).toHistory s') s')) p' a,
          SectionalBoundedBelowAt
            (scaleMetric s'⁻¹ (inv_pos.mpr hs') ((F.tower.history n).toHistory.stageMetric
              (actS (F.tower.history n).toHistory s') s')) q (-(a ^ 2)⁻¹)) →
        ENNReal.ofReal (v * a ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric s'⁻¹ (inv_pos.mpr hs') ((F.tower.history n).toHistory.stageMetric
            (actS (F.tower.history n).toHistory s') s')) p' a →
        ∀ q ∈ riemannianBallOf
            (scaleMetric s'⁻¹ (inv_pos.mpr hs') ((F.tower.history n).toHistory.stageMetric
              (actS (F.tower.history n).toHistory s') s')) p' L,
          ∀ V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q,
            |2 * s' * ricciTensor ((F.tower.history n).toHistory.stageMetric
                (actS (F.tower.history n).toHistory s') s') q V V +
                ((F.tower.history n).toHistory.stageMetric
                  (actS (F.tower.history n).toHistory s') s').inner q V V| ≤
              ε * ((F.tower.history n).toHistory.stageMetric
                (actS (F.tower.history n).toHistory s') s').inner q V V := by
  obtain ⟨T', hT'⟩ := vector_threshold Hp hdec hneg hLTF03 a v L ε ha hv hL hε
  refine ⟨T', fun n s' hT hs' hsh hreg => ?_⟩
  have hsn : s' ≤ (n : ℝ) := hsh.trans (F.observation.horizon_eq n).le
  let τ : Icc (0 : ℝ) (F.tower.history n).toHistory.horizon := ⟨s', hs'.le, hsh⟩
  have hact : actS (F.tower.history n).toHistory s' = (F.tower.history n).toHistory.activeStage τ :=
    actS_eq_activeStage (F.tower.history n).toHistory τ
  have hnot : s' ∉ F.observation.eventTimes := by
    rw [ObservationTower.mem_eventTimes_iff_mem_history_eventTimes (T := F.observation) n hs' hsn]
    refine (regular_iff_not_mem_eventTimes (H := (F.tower.history n).toHistory) (t := τ) hs').mp ?_
    rw [← hact]
    exact hreg
  obtain ⟨s, rfl⟩ := regularSlice_exists_of_not_eventTime F.observation s' hs' hnot
  have hA : s.stage = (F.tower.history n).toHistory.stage
      (actS (F.tower.history n).toHistory s.time) :=
    (postStage_regularSlice F.observation s).symm.trans
      ((postStage_eq_stage_active F.observation n τ).trans (congrArg _ hact.symm))
  have hg : HEq s.metric ((F.tower.history n).toHistory.stageMetric
      (actS (F.tower.history n).toHistory s.time) s.time) :=
    (postMetric_regularSlice F.observation s).symm.trans
      ((postMetric_heq_stageMetric F.observation n τ).trans (by rw [hact]; exact HEq.rfl))
  intro p' h1 h2 q hq V
  exact seed_transport hA s.metric _ hg s.positive a v L ε
    (fun p hp1 hp2 q hq V => hT' s hT p ⟨hp1, hp2⟩ q hq V) p' h1 h2 q hq V

end Regular

section JB

theorem jb_facts (H : FiniteVolumeHyperbolicModel.{u}) {A B : ThreeManifold.EventData.OrientedThreeStage.{u}} (hP : A = B)
    (f : H.Carrier → A.Carrier) (U : TopologicalSpace.Opens H.Carrier) {R : ℝ} (hR : 0 < R)
    (hU : riemannianBallOf H.metric H.basepoint (2 * R) ⊆ U)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U)
    (hemb : IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x)) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun p => cast (congrArg ThreeManifold.EventData.OrientedThreeStage.Carrier hP) (f p))
        (riemannianBallOf H.metric H.basepoint (2 * R)) ∧
      Set.InjOn (fun p => cast (congrArg ThreeManifold.EventData.OrientedThreeStage.Carrier hP) (f p))
        (riemannianBallOf H.metric H.basepoint (2 * R)) ∧
      IsOpen ((fun p => cast (congrArg ThreeManifold.EventData.OrientedThreeStage.Carrier hP) (f p)) ''
        riemannianBallOf H.metric H.basepoint (2 * R)) ∧
      IsPreconnected ((fun p => cast (congrArg ThreeManifold.EventData.OrientedThreeStage.Carrier hP) (f p)) ''
        riemannianBallOf H.metric H.basepoint (2 * R)) ∧
      (riemannianBallOf H.metric H.basepoint (2 * R)).Nonempty := by
  subst hP
  have hpos : 0 < 2 * R := mul_pos two_pos hR
  have hconn : IsPreconnected (riemannianBallOf H.metric H.basepoint (2 * R)) :=
    (isPathConnected_riemannianBallOf H.metric H.basepoint hpos).isConnected.isPreconnected
  refine ⟨hf.mono hU, ?_,
    DifferentialGeometry.Topology.Manifold.isOpen_image_of_isSmoothEmbedding_opens U f rfl hemb
      (Geometry.Metric.isOpen_riemannianBallOf H.metric H.basepoint (2 * R)) hU,
    hconn.image f (hf.continuousOn.mono hU), ?_⟩
  · intro x hx y hy hxy
    have := hemb.isEmbedding.injective
      (show (fun x : U => f x) ⟨x, hU hx⟩ = (fun x : U => f x) ⟨y, hU hy⟩ from hxy)
    exact congrArg Subtype.val this
  · refine ⟨H.basepoint, ?_⟩
    change riemannianEDistOf H.metric H.basepoint H.basepoint < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hpos

theorem exists_v (H : FiniteVolumeHyperbolicModel.{u}) {a : ℝ} (ha : 0 < a) :
    ∃ v : ℝ, 0 < v ∧ ENNReal.ofReal (v * a ^ 3) ≤
      ENNReal.ofReal (1 / 8) * DifferentialGeometry.Geometry.Measure.ballVolume H.metric H.basepoint (a / 2) := by
  have hpos : 0 < DifferentialGeometry.Geometry.Measure.ballVolume H.metric H.basepoint (a / 2) := Volume.BishopGromovBoundaryBuffer.ballVolume_pos_of_pos _ _ (half_pos ha)
  have hfin : DifferentialGeometry.Geometry.Measure.ballVolume H.metric H.basepoint (a / 2) ≠ ⊤ :=
    ((MeasureTheory.measure_mono (subset_univ _)).trans_lt H.finite_volume).ne
  set V := (DifferentialGeometry.Geometry.Measure.ballVolume H.metric H.basepoint (a / 2)).toReal with hV
  have hVpos : 0 < V := ENNReal.toReal_pos hpos.ne' hfin
  have ha3 : 0 < a ^ 3 := by positivity
  refine ⟨V / (8 * a ^ 3), by positivity, ?_⟩
  have h1 : V / (8 * a ^ 3) * a ^ 3 = 1 / 8 * V := by field_simp
  rw [h1, ENNReal.ofReal_mul (by norm_num), hV, ENNReal.ofReal_toReal hfin]

end JB

end DifferentialGeometry.RicciFlow.LongTime
