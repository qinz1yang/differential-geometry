import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NormalizedRicciDefectUniform
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceDefectQuad
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.LongTime Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem vector_threshold {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hneg : EventuallyNegativeScalar F)
    (hLTF03 : ∀ (S : LatePointSequence F) (a v L : ℝ),
      SeedHyperbolicOnFixedBallsSeq Hp hdec hneg S a v L)
    (a v L ε : ℝ) (ha : 0 < a) (hv : 0 < v) (hL : 0 < L) (hε : 0 < ε) :
    ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ p : s.stage.Carrier, HasNormalizedSeed s p a v →
        ∀ q ∈ riemannianBallOf s.normalizedMetric p L, ∀ V : TangentSpace ThreeModel q,
          |2 * s.time * ricciTensor s.metric q V V + s.metric.inner q V V| ≤
            ε * s.metric.inner q V V := by
  obtain ⟨T, hT⟩ := eventually_normalizedRicciDefect_lt_of_seq Hp hdec hneg hLTF03 a v L ε ha hv hL hε
  refine ⟨T, fun s hs p hp q hq V => ?_⟩
  exact (slice_defect_quad s q V).trans
    (mul_le_mul_of_nonneg_right (hT s hs p hp q hq).le (metric_inner_self_nonneg _ _ _))

end DifferentialGeometry.RicciFlow.LongTime
