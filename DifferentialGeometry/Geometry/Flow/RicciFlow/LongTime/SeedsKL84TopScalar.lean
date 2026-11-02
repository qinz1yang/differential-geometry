import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroGlueSliceTransfer
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroLowPoint
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceSeeds
import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Comparison.AlmostEuclideanRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventRightFamily

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem slice_canonical_neck {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}
    (Hp : AnalyticSurgeryProfile F δ) (s : RegularSlice F.observation)
    (v : Icc (0 : ℝ) s.history.horizon) :
    ∀ x, (Hp.parameters.neckRadius v ^ 2)⁻¹ <
        metricScalarAt (s.history.stageMetric (s.history.activeStage v) v) x →
      ∃ W : SpatialCanonicalWitness (s.history.stageMetric (s.history.activeStage v) v)
        Hp.epsilon Hp.C1 Hp.C2 x, W.capTubeHasNeckChart Hp.epsilon := by
  have hv0 : (0 : ℝ) ≤ v := v.2.1
  have hvs : (v : ℝ) ≤ s.time := v.2.2
  let t : Icc (0 : ℝ) (v : ℝ) := ⟨v, hv0, le_rfl⟩
  have hst := F.observation.observe_slice_stage v s.time hv0 s.positive.le hvs t
  have hmet := F.observation.observe_slice_metric v s.time hv0 s.positive.le hvs t
  obtain ⟨hs0, hm0⟩ := postStage_eq_observe F.observation v hv0
  have hlast : (F.observation.observe v hv0).activeStage t =
      Fin.last (F.observation.observe v hv0).eventCount :=
    (F.observation.observe v hv0).activeStage_at_horizon
  have hst' : postStage F.observation v = s.history.stageAt v := by
    refine hs0.trans ?_
    have h1 : (F.observation.observe v hv0).stageAt t =
        (F.observation.observe v hv0).stage (Fin.last _) := by
      change (F.observation.observe v hv0).stage ((F.observation.observe v hv0).activeStage t) = _
      rw [hlast]
    exact h1.symm.trans hst
  have hm' : HEq (postMetric F.observation v)
      (s.history.stageMetric (s.history.activeStage v) v) := by
    refine hm0.trans ?_
    refine (stageMetric_heq_of_index_eq _ hlast.symm (v : ℝ)).trans ?_
    exact hmet
  exact stageMetric_transport hst' hm'
    (fun Q m => ∀ x : Q.Carrier, (Hp.parameters.neckRadius v ^ 2)⁻¹ < metricScalarAt m x →
      ∃ W : SpatialCanonicalWitness m Hp.epsilon Hp.C1 Hp.C2 x, W.capTubeHasNeckChart Hp.epsilon)
    (fun x hx => Hp.canonical v hv0 x hx)

theorem canonical_prefix_neck {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}
    (Hp : AnalyticSurgeryProfile F δ) (s : RegularSlice F.observation)
    (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hvs : (v : ℝ) ≤ s.time) :
    ∀ x : ((sliceTowerHistory s).stage ((sliceTowerHistory s).activeStage v)).Carrier,
      (Hp.parameters.neckRadius v ^ 2)⁻¹ <
        metricScalarAt ((sliceTowerHistory s).stageMetric
          ((sliceTowerHistory s).activeStage v) v) x →
      ∃ W : SpatialCanonicalWitness ((sliceTowerHistory s).stageMetric
        ((sliceTowerHistory s).activeStage v) v) Hp.epsilon Hp.C1 Hp.C2 x,
        W.capTubeHasNeckChart Hp.epsilon := by
  obtain ⟨v1, h0, h1⟩ := v
  set N := sliceTowerHistory s
  set cut := sliceTowerTime s
  let v' : Icc (0 : ℝ) s.history.horizon := ⟨v1, h0, hvs⟩
  have hst : s.history.stage (s.history.activeStage v') =
      N.stage (N.activeStage (restrictTime N cut v')) := N.restrict_stageAt cut v'
  have hm : HEq (s.history.stageMetric (s.history.activeStage v') v')
      (N.stageMetric (N.activeStage (restrictTime N cut v')) (restrictTime N cut v')) :=
    N.restrict_sliceMetric cut v'
  exact stageMetric_transport hst hm
    (fun Q m => ∀ x : Q.Carrier, (Hp.parameters.neckRadius v1 ^ 2)⁻¹ < metricScalarAt m x →
      ∃ W : SpatialCanonicalWitness m Hp.epsilon Hp.C1 Hp.C2 x, W.capTubeHasNeckChart Hp.epsilon)
    (slice_canonical_neck Hp s v')

theorem top_scalar_le {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}
    (Hp : AnalyticSurgeryProfile F δ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (s : RegularSlice F.observation)
      (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon), (u : ℝ) ≤ s.time →
      ∀ (x0 : ((sliceTowerHistory s).stageAt u).Carrier) {r0 : ℝ}, 0 < r0 →
        r0 ≤ Hp.parameters.neckRadius u → ∀ {ε : ℝ}, ε ≤ 3 / 4 →
        (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x0 (r0 / 2),
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r0 / 2 →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              ballVolume ((sliceTowerHistory s).stageMetric
                ((sliceTowerHistory s).activeStage u) u) z ρ) →
        metricScalarAt ((sliceTowerHistory s).stageMetric
          ((sliceTowerHistory s).activeStage u) u) x0 ≤ 4 * A / r0 ^ 2 := by
  obtain ⟨L, hL, hdef⟩ := canonical_volume_deficit.{u} Hp.C1 Hp.C2
  refine ⟨256 * L ^ 2 + 1, by nlinarith, fun s u hus x0 r0 hr0 hrad ε hε hEuc => ?_⟩
  have hg : RiemannianMetricComplete (I := ThreeSpaceModel) ((sliceTowerHistory s).stageMetric
      ((sliceTowerHistory s).activeStage u) u) :=
    RiemannianMetricComplete.of_compact _
  have h := DifferentialGeometry.Geometry.metricScalarAt_le_of_almost_euclidean_balls
    (I := ThreeSpaceModel) (by simp [ThreeSpace]) L hL
    ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage u) u) hg
    ((Hp.parameters.neckRadius u ^ 2)⁻¹)
    (fun z hz => by
      obtain ⟨W, hW⟩ := canonical_prefix_neck Hp s u hus z hz
      exact hdef ((sliceTowerHistory s).stageMetric
        ((sliceTowerHistory s).activeStage u) u) hg Hp.epsilon_small W hW)
    hε (x0 := x0) (r0 := r0 / 2) (half_pos hr0) hEuc x0
    (mem_riemannianBallOf_self _ _ (by positivity))
  refine h.trans (max_le ?_ ?_)
  · have hsq : r0 ^ 2 ≤ Hp.parameters.neckRadius u ^ 2 := pow_le_pow_left₀ hr0.le hrad 2
    calc (Hp.parameters.neckRadius u ^ 2)⁻¹ ≤ (r0 ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
      _ = 1 / r0 ^ 2 := by rw [one_div]
      _ ≤ 4 * (256 * L ^ 2 + 1) / r0 ^ 2 := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  · apply le_of_eq
    field_simp
    ring

end DifferentialGeometry.RicciFlow.LongTime
