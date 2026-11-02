import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.NeckBandPost
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.NeckBandSliceEstimates
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.MinimalSurface.NeckExclusion

set_option autoImplicit false
noncomputable section
open Set Manifold Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem not_mem_cut_sphere_of_slice_post {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (n : ℕ)
    (i : Fin (F.tower.history n).toHistory.eventCount) {p : CutoffParameters}
    (R : GeometricCutoffRecord (F.tower.history n).toHistory i p)
    (hcol : ∀ b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex,
      100 < ((R.static b).delta)⁻¹)
    (hδ : ∀ b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex,
      R.delta b.1.1 ≤ 1 / 40000) :
    ∃ d : ℝ, 0 < d ∧ ∀ (s : ℝ) (hs0 : 0 ≤ s) (hsh : s ≤ (F.tower.history n).toHistory.horizon)
      (hact : (F.tower.history n).toHistory.activeStage ⟨s, hs0, hsh⟩ = i.castSucc)
      (h0 : (F.tower.history n).toHistory.time i.castSucc ≤ s),
      (F.tower.history n).toHistory.time i.succ - d ≤ s →
      ∀ h1 : s < (F.tower.history n).toHistory.time i.succ,
      ∀ b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex,
      ∀ q : C(closedDisk, (postStage F.observation s).Carrier),
        DiskSmoothInterior (E := ThreeSpace) q →
        (∀ θ : loopCircle, diskTrace q θ ∉
          closure {x : (postStage F.observation s).Carrier |
            x ∈ Set.range (postSliceChart F n (R.backward b.1.1) h0 h1) ∧
              |retainedSign b * postSliceHeight F n (R.backward b.1.1) h0 h1 x - 51| <
                20}) →
        (∀ (z₀ : ℂ) (ρ : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < ρ →
          IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧
            diskEDist (postSliceMetric F n (R.backward b.1.1) s) q z₀ z ≤
              ENNReal.ofReal ρ} →
          (∃ z ∈ Metric.ball (0 : ℂ) 1,
            diskEDist (postSliceMetric F n (R.backward b.1.1) s) q z₀ z =
              ENNReal.ofReal ρ) →
          (∀ z ∈ Metric.ball (0 : ℂ) 1,
            diskEDist (postSliceMetric F n (R.backward b.1.1) s) q z₀ z ≤
              ENNReal.ofReal ρ →
            ∀ᶠ w in 𝓝 z, 1 / 2 ≤
              metricScalarAt (postSliceMetric F n (R.backward b.1.1) s)
                (diskExtension q w)) →
          ρ ≤ 2 * Real.pi * Real.sqrt (2 / (3 * (1 / 2)))) →
        ∀ ζ : closedDisk, q ζ ∉ sliceHomeo F.observation n i s hs0 hsh hact ''
          neckSlab R b {50} := by
  have hex := fun b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex =>
    not_mem_level_sphere_of_slice_post F n (R.backward b.1.1)
      (R.two_le_order b.1.1) (hδ b)
  choose d hd hlevel using hex
  obtain ⟨d₀, hd₀, hle⟩ := DifferentialGeometry.Topology.PiecewiseLinear.exists_pos_forall_le_of_finite d hd
  refine ⟨d₀, hd₀, fun s hs0 hsh hact h0 hs1 h1 b q hq htrace hIMS05 ζ => ?_⟩
  have hδb : (40000 : ℝ) ≤ (R.delta b.1.1)⁻¹ := by
    have hpos := R.delta_pos b.1.1
    rw [le_inv_comm₀ (by norm_num) hpos]
    simpa using hδ b
  have hsb : (F.tower.history n).toHistory.time i.succ - d b ≤ s := by
    linarith only [hle b, hs1]
  have hnot := hlevel b s h0 hsb h1 (retainedSign b) 51 (retainedSign_mul_self b)
    (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 51)]; linarith only [hδb]) q hq htrace hIMS05 ζ
  rintro ⟨x, hx, hxq⟩
  obtain ⟨hxr, hxl⟩ := (neckSlab_fifty_eq_level R b
    (by linarith only [hcol b])).subset hx
  have hcancel : carrierHomeo (postStage_eq_castSucc F n i h0 h1)
      (sliceHomeo F.observation n i s hs0 hsh hact x) = x :=
    carrierHomeo_cancel (postStage_eq_castSucc F n i h0 h1) x
  refine hnot ⟨?_, ?_⟩
  · rw [← hxq, range_postSliceChart, mem_preimage, hcancel]
    exact hxr
  · rw [← hxq, postSliceHeight_apply, hcancel]
    exact hxl

end DifferentialGeometry.RicciFlow.LongTime
