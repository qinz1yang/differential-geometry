import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem hscale_record_exact_S119 : ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {H : ObservedHistory.{u}} {pp : CutoffParameters} {i : Fin H.eventCount},
      pp.modelAccuracy ≤ ε₀ → 2 ≤ pp.modelOrder → StandardCap.transitionEnd + 1 ≤ pp.modelRadius →
      ∀ (R : GeometricCutoffRecord H i pp) (b : (H.event i).RetainedBoundaryIndex),
        (R.static b).hasCanonicalWindow → ∀ z : ThreeBall,
          (R.static b).neck.scale / 2 ≤
            metricScalarAt (R.static b).witness.metric ((R.static b).witness.cap z) := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_presented_cap_scalar_lower_bound_of_canonical_window_core.{u}
    (StandardCap.transitionEnd + 1) (lt_add_one _)
  refine ⟨ε₀, hε₀, ?_⟩
  intro H pp i hε hm hD R b hcan z
  exact h (H.event i) hD hε hm (R.static b) hcan z

theorem hscale_of_prof_S119 : ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}
      (Hp : AnalyticSurgeryProfile F δ),
      (Hp.parameters.modelAccuracy ≤ ε₀ ∧ 2 ≤ Hp.parameters.modelOrder ∧
        StandardCap.transitionEnd + 1 ≤ Hp.parameters.modelRadius) →
      ∀ n (i : Fin (F.tower.history n).eventCount)
        (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex) (z : ThreeBall),
        ((Hp.records n i).static b).neck.scale / 2 ≤
          metricScalarAt ((Hp.records n i).static b).witness.metric
            (((Hp.records n i).static b).witness.cap z) := by
  obtain ⟨ε₀, hε₀, h⟩ := hscale_record_exact_S119.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro P g F δ Hp ⟨hε, hm, hD⟩ n i b z
  exact h hε hm hD (Hp.records n i) b (Hp.canonical_windows n i b) z

end DifferentialGeometry.RicciFlow.LongTime
