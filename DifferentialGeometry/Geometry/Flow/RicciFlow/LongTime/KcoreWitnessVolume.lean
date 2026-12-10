module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.KcanCentreVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SpatialBoundedCurvatureAtDistance

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open Set Filter
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

theorem strong_witness_nonround_volume (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (NK : ∀ (s : RegularSlice F.observation) (x : s.stage.Carrier),
      (Hp.parameters.neckRadius s.time ^ 2)⁻¹ < metricScalarAt s.metric x →
      DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness s.metric Hp.epsilon Hp.C1 Hp.C2 x → Prop)
    (hStrong : ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ x : s.stage.Carrier,
      ∀ hR : (Hp.parameters.neckRadius s.time ^ 2)⁻¹ < metricScalarAt s.metric x,
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness s.metric Hp.epsilon Hp.C1 Hp.C2 x,
        W.capTubeHasNeckChart Hp.epsilon ∧ NK s x hR W) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ x : s.stage.Carrier,
      ∀ hR : (Hp.parameters.neckRadius s.time ^ 2)⁻¹ < metricScalarAt s.metric x,
      ∀ z : s.stage.Carrier, riemannianEDistOf s.metric x z < ⊤ →
        Hp.C2 * metricScalarAt s.metric x < metricScalarAt s.metric z →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness s.metric Hp.epsilon Hp.C1 Hp.C2 x,
        W.capTubeHasNeckChart Hp.epsilon ∧ ¬ W.alternative.isWholeComponent ∧
        (∀ b : ℝ, 0 < b → b ≤ (Real.sqrt Hp.C2)⁻¹ →
          ENNReal.ofReal (κ * b ^ 3) ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel s.stage.Carrier
              (scaleMetric (metricScalarAt s.metric x) W.Q_pos s.metric)
              (riemannianBallOf (scaleMetric (metricScalarAt s.metric x) W.Q_pos s.metric) x b)) ∧
        NK s x hR W := by
  obtain ⟨κ, hκ, hvol⟩ := centre_volume_of_witness.{u} Hp.epsilon Hp.C1 Hp.C2
    (lt_of_lt_of_le one_pos Hp.C2_ge_one)
  obtain ⟨T, hT⟩ := hStrong
  refine ⟨κ, hκ, T, ?_⟩
  intro s hs x hR z hz hzx
  obtain ⟨W, hchart, hstrong⟩ := hT s hs x hR
  have hnw : ¬ W.alternative.isWholeComponent := fun hw =>
    absurd (W.scalar_bounds_of_isWholeComponent hw hz).2 (not_le.mpr hzx)
  have hreq : W.alternative.requiresVolume := by
    cases hA : W.alternative with
    | round whole data =>
      exact (hnw (by rw [hA]; exact True.intro)).elim
    | neck data => exact True.intro
    | cap cap deep => exact True.intro
    | positive whole data sec =>
      exact (hnw (by rw [hA]; exact True.intro)).elim
  exact ⟨W, hchart, hnw, hvol W hchart hreq, hstrong⟩

end DifferentialGeometry.RicciFlow.LongTime
