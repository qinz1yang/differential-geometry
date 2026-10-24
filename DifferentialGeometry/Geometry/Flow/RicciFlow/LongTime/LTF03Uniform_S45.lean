import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitInterfaceProps
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.LongTime Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem eventually_normalizedRicciDefect_lt_of_seq {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hneg : EventuallyNegativeScalar F)
    (hLTF03 : ∀ (S : LatePointSequence F) (a v L : ℝ),
      SeedHyperbolicOnFixedBallsSeq Hp hdec hneg S a v L)
    (a v L ε : ℝ) (ha : 0 < a) (hv : 0 < v) (hL : 0 < L) (hε : 0 < ε) :
    ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ p : s.stage.Carrier, HasNormalizedSeed s p a v →
        ∀ q ∈ riemannianBallOf s.normalizedMetric p L, NormalizedRicciDefect s q < ε := by
  by_contra hcon
  simp only [not_exists, not_forall, not_lt] at hcon
  choose s hsT p hseed q hqL hq using hcon
  let S : LatePointSequence F :=
    { slices := fun j : ℕ => s (j : ℝ)
      times_tendsto := tendsto_atTop_mono (fun j : ℕ => hsT (j : ℝ)) tendsto_natCast_atTop_atTop
      point := fun j => p (j : ℝ) }
  have hev := hLTF03 S a v L ha hv hL (fun j => hseed (j : ℝ)) ε hε
  obtain ⟨j, hj⟩ := hev.exists
  exact absurd (hj (q (j : ℝ)) (hqL (j : ℝ))) (not_lt.mpr (hq (j : ℝ)))

end DifferentialGeometry.RicciFlow.LongTime
