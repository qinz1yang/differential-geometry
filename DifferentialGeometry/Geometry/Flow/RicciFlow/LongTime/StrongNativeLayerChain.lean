import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialChain
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialStepRetention
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Surgery

universe u

theorem exists_stronglyCanonicalFull_of_preparedSpatialChain {pBase : CutoffParameters} {C : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} (S : PreparedSpatialChain pBase C P g)
    (εcut Dcut : ℕ → ℝ) (mcut : ℕ → ℕ)
    (W : ∀ m, PreparedSpatialStepRetention (S.state m) (S.state (m + 1))
      (S.accuracy m) (1 / ((m : ℝ) + 2)) (εcut m) (Dcut m) (mcut m))
    (C1 C2 : ℝ) (hεs : C.epsilon ≤ εStrong.{u}) :
    ∃ (C1hOf C2hOf qhOf δmaxOf ρmaxOf εcapOf DcapOf : ℕ → ℝ) (mcapOf : ℕ → ℕ),
      (∀ m, 1 ≤ C1hOf m ∧ 1 ≤ C2hOf m ∧ (S.state m).prepared.qs ≤ qhOf m ∧ 0 < δmaxOf m ∧
        0 < ρmaxOf m ∧ 0 < εcapOf m ∧ 0 < DcapOf m) ∧
      ((∀ m, (S.state m).prepared.parameters.modelAccuracy ≤ εcapOf m ∧
          DcapOf m ≤ (S.state m).prepared.parameters.modelRadius ∧
          mcapOf m ≤ (S.state m).prepared.parameters.modelOrder ∧
          (S.state m).prepared.deltaBound ≤ δmaxOf m ∧
          (S.state m).prepared.radiusBound ≤ ρmaxOf m) →
        (∀ m, C1hOf m ≤ C1 ∧ C2hOf m ≤ C2 ∧ qhOf m ≤ ((S.state m).radius ^ 2)⁻¹) →
        ∀ m : ℕ,
          (W m).oldNative.EventSlabsStronglyCanonicalFull C.epsilon C.epsilon C1 C2
            (((S.state m).radius ^ 2)⁻¹) (Fin.last (W m).oldNative.eventCount) ∧
          ∀ hfinal : (W m).oldNative.time (Fin.last (W m).oldNative.eventCount) <
              (W m).oldNative.horizon,
            (W m).oldNative.StronglyCanonicalBeforeFull
              (Fin.last (W m).oldNative.eventCount)
              (((W m).oldNative.finalSlab hfinal).restrictIncoming le_rfl hfinal le_rfl)
              C.epsilon C.epsilon C1 C2 (((S.state m).radius ^ 2)⁻¹) (W m).oldNative.horizon) := by
  have hB : ∀ m, 0 < (3 : ℝ) ^ m - (S.state m).shift := fun m =>
    (S.state m).native.horizon_nonneg.trans_lt (S.state m).native_lt_capacity
  have hA := fun m => native_strongFull_of_classFull (S.state m).nativeStage
    (S.state m).nativeMetric _ C.epsilon (hB m) C.epsilon_pos hεs C.C1 C.C2 C.C1s C.C2s
    (S.state m).prepared.qcan (S.state m).prepared.qs C.tauMin C.Ctime C.Cgrad
    (S.state m).prepared.kappa C.C1_ge_one C.C2_ge_one C.C1s_ge_one C.C2s_ge_one
    (S.state m).prepared.qcan_pos (S.state m).prepared.qcan_le_qs C.tauMin_pos
    (S.state m).prepared.kappa_pos
  choose C1hOf C2hOf qhOf δmaxOf ρmaxOf εcapOf DcapOf mcapOf hC1h hC2h hqh hδ hρ hεc hD hX
    using hA
  refine ⟨C1hOf, C2hOf, qhOf, δmaxOf, ρmaxOf, εcapOf, DcapOf, mcapOf,
    fun m => ⟨hC1h m, hC2h m, hqh m, hδ m, hρ m, hεc m, hD m⟩, fun hsmall hQ m => ?_⟩
  obtain ⟨hacc, hrad, hord, hδb, hρb⟩ := hsmall m
  obtain ⟨hC1, hC2, hq⟩ := hQ m
  have hhor : (W m).oldNative.horizon ≤ (3 : ℝ) ^ m - (S.state m).shift :=
    (W m).oldNative_horizon.le
  have hctl := (S.state m).prepared.control (W m).oldNative (W m).oldNativeInitial
    (W m).oldNativeParameters (W m).oldNativeRecords hhor (W m).oldNative_class
  obtain ⟨hev, hfin⟩ := hX m _ _ _ hacc hrad hord hδb hρb (S.state m).prepared.recenter_bound
    (W m).oldNative (W m).oldNativeInitial (W m).oldNativeParameters (W m).oldNativeRecords hhor
    (W m).oldNative_class hctl.1 (W m).oldNative_estimates
  exact ⟨fun j hj => RetainedCoreHistory.stronglyCanonicalBeforeFull_mono hC1 hC2 hq
      (hev j hj),
    fun hfinal => RetainedCoreHistory.stronglyCanonicalBeforeFull_mono hC1 hC2 hq
      (hfin hfinal)⟩

end DifferentialGeometry.RicciFlow.Surgery

end
