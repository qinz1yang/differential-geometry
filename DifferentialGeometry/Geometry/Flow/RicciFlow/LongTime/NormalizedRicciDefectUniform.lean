import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitInterfaceProps
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Topology.Order.SequenceThreshold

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
    DifferentialGeometry.Topology.eventually_atTop_of_forall_tendsto_atTop hGood
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hmain
  exact ⟨T, fun s hs => hT s.time hs s le_rfl⟩

end DifferentialGeometry.RicciFlow.LongTime
