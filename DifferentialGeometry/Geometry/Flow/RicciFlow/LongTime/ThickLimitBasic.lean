module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitInterfaceProps
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.VolumeBridgeMain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData

public section

section

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.LongTime
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem normalizedVolumeBounded_of_eventBound {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hB : ∀ n (i : Fin (F.tower.history n).eventCount),
      ∃ K : Set ((F.tower.history n).toHistory.event i).incoming.terminalRegularOpen, IsCompact K ∧
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((F.tower.history n).toHistory.stage i.succ).Carrier
            ((F.tower.history n).toHistory.event i).outputMetric univ ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            ((F.tower.history n).toHistory.event i).incoming.terminalRegularOpen
            ((F.tower.history n).toHistory.event i).terminal.metric K) :
    NormalizedVolumeBounded Hp :=
  normalized_volume_bounded_of_eventBound Hp hB

end DifferentialGeometry.RicciFlow.LongTime
end
end

section

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.LongTime
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem normalizedVolumeBounded {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ) :
    NormalizedVolumeBounded Hp :=
  normalizedVolumeBounded_of_eventBound Hp
    (fun n i => event_volume_le_compact (Hp.records n i))

end DifferentialGeometry.RicciFlow.LongTime
end
end

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow.LongTime Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

theorem thick_subsequence {S : LatePointSequence F} {w : ℝ}
    (h : IsWThickSequence S w) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    IsWThickSequence (S.subsequence σ hσ) w := fun j => h (σ j)

theorem eventually_no_thick_points {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hneg : EventuallyNegativeScalar F) (w : ℝ) (hw : 0 < w)
    (hextract : ThickSequenceHasHyperbolicSubsequence Hp hdec hneg w)
    (hempty : ∀ M : FiniteVolumeHyperbolicModel.{u}, ¬ IsWThickLimit F w M) :
    ∃ T : ℝ, ∀ s : RegularSlice F.observation, T < s.time → ∀ p : s.stage.Carrier,
      ¬ ∃ r : ℝ, 0 < r ∧ CurvatureRadius.curvatureRadius s.normalizedMetric p = ENNReal.ofReal r ∧
        ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.normalizedMetric p r := by
  classical
  by_contra hn
  push Not at hn
  choose s hs p r hr hrad hvol using fun n : ℕ => hn (n : ℝ)
  let S : LatePointSequence F :=
    { slices := s
      times_tendsto := tendsto_atTop_mono (fun n => (hs n).le) tendsto_natCast_atTop_atTop
      point := p }
  have hthick : IsWThickSequence S w := fun n => ⟨r n, hr n, hrad n, hvol n⟩
  obtain ⟨σ, hσ, M, hconv⟩ := hextract hw S hthick
  exact hempty M ⟨S.subsequence σ hσ, thick_subsequence hthick σ hσ, hconv⟩

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem canonical_limit_volume_bound {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ) :
    ∃ V : ℝ, 0 < V ∧ ∀ (S : LatePointSequence F) (σ : ℕ → ℕ), StrictMono σ →
      ∀ (L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (Φ : Convergence.PointedRiemannianConvergenceMaps S.pointedSeq L σ)
        (C : Convergence.MetricConvergenceData Φ),
        (∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData Φ n) →
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel L.M L.metric univ ≤ ENNReal.ofReal V := by
  obtain ⟨V, hV, hvolume⟩ := normalizedVolumeBounded Hp
  refine ⟨V, hV, ?_⟩
  intro S σ hσ L Φ C hcan
  let ν := Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel L.M L.metric
  have htime : ∀ᶠ n in atTop, 1 ≤ (S.slices (σ n)).time :=
    (S.times_tendsto.comp hσ.tendsto_atTop).eventually (eventually_ge_atTop 1)
  have hcompact : ∀ K : Set L.M, IsCompact K → ν K ≤ ENNReal.ofReal V := by
    intro K hK
    have hlim : Tendsto (fun n => Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (S.slices (σ n)).stage.Carrier (S.slices (σ n)).normalizedMetric (Φ.map n '' K))
        atTop (𝓝 (ν K)) := by
      have h := Φ.tendsto_setLIntegral_image C hcan hK
        (fun _ _ => (1 : ℝ≥0∞)) (fun _ => measurable_const) (f := fun _ => 1) (B := 1)
        ENNReal.one_ne_top (Eventually.of_forall fun _ _ _ => le_rfl)
        (fun _ _ => tendsto_const_nhds)
      dsimp only [LatePointSequence.pointedSeq] at h
      have h' : Tendsto (fun n => Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (S.slices (σ n)).stage.Carrier (S.slices (σ n)).normalizedMetric (Φ.map n '' K))
          atTop (𝓝 (∫⁻ _x in K, (1 : ℝ≥0∞) ∂ν)) :=
        h.congr' (Eventually.of_forall fun n => by
          exact (setLIntegral_const (Φ.map n '' K) (1 : ℝ≥0∞)).trans (one_mul _))
      simpa only [setLIntegral_const, one_mul, ν] using h'
    apply le_of_tendsto hlim
    filter_upwards [htime] with n hn
    exact (measure_mono (subset_univ _)).trans (hvolume _ hn)
  have hlin : ∫⁻ _x, (1 : ℝ≥0∞) ∂ν ≤ ENNReal.ofReal V := by
    calc
      _ = ∫⁻ _x in ⋃ n, compactCovering L.M n, (1 : ℝ≥0∞) ∂ν := by
        rw [iUnion_compactCovering, setLIntegral_univ]
      _ = ⨆ n, ∫⁻ _x in compactCovering L.M n, (1 : ℝ≥0∞) ∂ν :=
        setLIntegral_iUnion_of_directed (fun _ => 1) (fun m n => ⟨max m n,
          compactCovering_subset L.M (le_max_left _ _), compactCovering_subset L.M (le_max_right _ _)⟩)
      _ ≤ _ := iSup_le fun n => by
        simpa only [setLIntegral_const, one_mul] using hcompact _ (isCompact_compactCovering L.M n)
  simpa only [lintegral_const, one_mul] using hlin

end DifferentialGeometry.RicciFlow.LongTime
