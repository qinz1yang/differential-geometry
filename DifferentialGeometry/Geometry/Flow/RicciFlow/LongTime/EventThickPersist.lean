module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EmptyCoresPost
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventRightFamily

public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.LongTime Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem hevent_of_persist {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (hslice : ∀ w : ℝ, 0 < w → ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (p : s.stage.Carrier) (ρ : ℝ), 0 < ρ →
        CurvatureRadius.curvatureRadius s.normalizedMetric p = ENNReal.ofReal ρ →
        ENNReal.ofReal (w * ρ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.normalizedMetric p ρ → False)
    (hpersist : ∀ (Q : ThreeManifold.EventData.OrientedThreeStage.{u}) (G : ℝ → Q.Metric) (a ε0 : ℝ) (ha : 0 < a),
      0 < ε0 → Q.MetricSmoothUpTo G (Icc a (a + ε0)) → ∀ w : ℝ, 0 < w →
      ∀ (p : Q.Carrier) (r : ℝ), 0 < r →
        CurvatureRadius.curvatureRadius (scaleMetric a⁻¹ (inv_pos.mpr ha) (G a)) p = ENNReal.ofReal r →
        ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric a⁻¹ (inv_pos.mpr ha) (G a)) p r →
        ∃ ε1 : ℝ, 0 < ε1 ∧ ∀ (t : ℝ) (ht : a < t), t ≤ a + ε1 →
          ∃ (p' : Q.Carrier) (ρ : ℝ), 0 < ρ ∧
            CurvatureRadius.curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr (ha.trans ht)) (G t)) p' =
              ENNReal.ofReal ρ ∧
            ENNReal.ofReal (w / 2 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹ (inv_pos.mpr (ha.trans ht)) (G t)) p' ρ) :
    ∀ w : ℝ, 0 < w → ∃ T : ℝ, ∀ (t : ℝ) (ht : 0 < t), T ≤ t →
      t ∈ F.observation.eventTimes →
      ∀ (p : (postStage F.observation t).Carrier) (r : ℝ), 0 < r →
        CurvatureRadius.curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr ht) (postMetric F.observation t)) p =
          ENNReal.ofReal r →
        ENNReal.ofReal (w * r ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹ (inv_pos.mpr ht) (postMetric F.observation t)) p r →
        False := by
  intro w hw
  obtain ⟨T, hT⟩ := hslice (w / 2) (half_pos hw)
  refine ⟨T, fun t ht hTt hev p r hr hcr hvol => ?_⟩
  obtain ⟨Q, G, ε0, hε0, hsm, hQ, hpost, hslices⟩ :=
    exists_smooth_right_family F.observation hev
  subst hQ
  have hpe := eq_of_heq hpost
  rw [hpe] at hcr hvol
  obtain ⟨ε1, hε1, hex⟩ := hpersist _ G t ε0 ht hε0 hsm w hw p r hr hcr hvol
  obtain ⟨ε2, hε2, -, hgap⟩ := exists_eventFree_gap F.observation (te := t)
  have hδ : 0 < min (min ε0 ε1) ε2 := lt_min (lt_min hε0 hε1) hε2
  have hnot : t + min (min ε0 ε1) ε2 ∉ F.observation.eventTimes := fun hmem =>
    hgap _ hmem (by linarith) (by linarith [min_le_right (min ε0 ε1) ε2])
  obtain ⟨s, hs⟩ := regularSlice_exists_of_not_eventTime F.observation _
    (by linarith) hnot
  have hs1 : t < s.time := by rw [hs]; linarith
  have hs2 : s.time ≤ t + ε0 := by
    rw [hs]; linarith [min_le_left (min ε0 ε1) ε2, min_le_left ε0 ε1]
  have hs3 : s.time ≤ t + ε1 := by
    rw [hs]; linarith [min_le_left (min ε0 ε1) ε2, min_le_right ε0 ε1]
  obtain ⟨hst, hsm'⟩ := hslices s hs1 hs2
  obtain ⟨p', ρ, hρ, hc, hv⟩ := hex s.time hs1 hs3
  have key : ∀ (Y : ThreeManifold.EventData.OrientedThreeStage.{u}) (_ : s.stage = Y) (m : Y.Metric), HEq s.metric m →
      ∀ (q : Y.Carrier) (ρ : ℝ), 0 < ρ →
        CurvatureRadius.curvatureRadius (scaleMetric s.time⁻¹ (inv_pos.mpr s.positive) m) q = ENNReal.ofReal ρ →
        ENNReal.ofReal (w / 2 * ρ ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric s.time⁻¹ (inv_pos.mpr s.positive) m) q ρ → False := by
    intro Y hY m hm q ρ hρ hc hv
    subst hY
    have := eq_of_heq hm
    subst this
    exact hT s (hTt.trans hs1.le) q ρ hρ hc hv
  exact key _ hst (G s.time) hsm' p' ρ hρ hc hv

theorem bufferedPersistentCores_count_zero_of_persist {P : ThreeManifold.EventData.OrientedThreeStage.{u}}
    {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ)
    (hslice : ∀ w : ℝ, 0 < w → ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (p : s.stage.Carrier) (ρ : ℝ), 0 < ρ →
        CurvatureRadius.curvatureRadius s.normalizedMetric p = ENNReal.ofReal ρ →
        ENNReal.ofReal (w * ρ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.normalizedMetric p ρ → False)
    (hpersist : ∀ (Q : ThreeManifold.EventData.OrientedThreeStage.{u}) (G : ℝ → Q.Metric) (a ε0 : ℝ) (ha : 0 < a),
      0 < ε0 → Q.MetricSmoothUpTo G (Icc a (a + ε0)) → ∀ w : ℝ, 0 < w →
      ∀ (p : Q.Carrier) (r : ℝ), 0 < r →
        CurvatureRadius.curvatureRadius (scaleMetric a⁻¹ (inv_pos.mpr ha) (G a)) p = ENNReal.ofReal r →
        ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric a⁻¹ (inv_pos.mpr ha) (G a)) p r →
        ∃ ε1 : ℝ, 0 < ε1 ∧ ∀ (t : ℝ) (ht : a < t), t ≤ a + ε1 →
          ∃ (p' : Q.Carrier) (ρ : ℝ), 0 < ρ ∧
            CurvatureRadius.curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr (ha.trans ht)) (G t)) p' =
              ENNReal.ofReal ρ ∧
            ENNReal.ofReal (w / 2 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹ (inv_pos.mpr (ha.trans ht)) (G t)) p' ρ) :
    ∃ B : BufferedPersistentCores F K, B.count = 0 :=
  bufferedPersistentCores_count_zero_of_slice_empty F K hslice
    (hevent_of_persist F hslice hpersist)

end DifferentialGeometry.RicciFlow.LongTime
