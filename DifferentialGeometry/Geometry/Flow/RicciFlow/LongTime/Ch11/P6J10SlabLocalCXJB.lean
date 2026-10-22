import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6J10ScaleSepCXJ10

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem eventSlabsDerivative_qcanSup_upto_CXJB {pBase : CutoffParameters}
    {C : ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric}
    (S : PreparedSpatialChain pBase C P g)
    (εcut Dcut : ℕ → ℝ) (mcut : ℕ → ℕ)
    (W : ∀ m, PreparedSpatialStepRetention (S.state m) (S.state (m + 1))
      (S.accuracy m) (1 / ((m : ℝ) + 2)) (εcut m) (Dcut m) (mcut m))
    (hshift : ∀ m, (S.state (m + 1)).shift =
      (S.state m).history.time (Fin.last (S.state m).history.eventCount))
    (hoffset : ∀ m, (S.state (m + 1)).offset = (S.state m).history.eventCount)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (hTower : F.tower = S.tower) (n : ℕ)
    (k : Fin ((F.tower.history n).eventCount + 1)) :
    (F.tower.history n).EventSlabsDerivative C.Ctime
      (qcanSup_P6WR S ((F.tower.history n).time k)) k := by
  have h := timeDerivativeSupply_of_astra_threshold_C12X S εcut Dcut mcut W hshift hoffset F
    hTower (qcanSup_P6WR S) (hQ_qcanSup_P6WR S)
  intro j hj y t ht hR
  have hjk : j.succ ≤ k := Fin.castSucc_lt_iff_succ_le.mp hj
  have htk : t ≤ (F.tower.history n).time k :=
    ht.2.le.trans ((F.tower.history n).time_strictMono.monotone hjk)
  exact h.1 n j y t ht ((qcanSup_mono_P6WR S htk).trans_lt hR)

theorem eventSlabDerivative_qcanSup_single_CXJB {pBase : CutoffParameters}
    {C : ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric}
    (S : PreparedSpatialChain pBase C P g)
    (εcut Dcut : ℕ → ℝ) (mcut : ℕ → ℕ)
    (W : ∀ m, PreparedSpatialStepRetention (S.state m) (S.state (m + 1))
      (S.accuracy m) (1 / ((m : ℝ) + 2)) (εcut m) (Dcut m) (mcut m))
    (hshift : ∀ m, (S.state (m + 1)).shift =
      (S.state m).history.time (Fin.last (S.state m).history.eventCount))
    (hoffset : ∀ m, (S.state (m + 1)).offset = (S.state m).history.eventCount)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (hTower : F.tower = S.tower) (n : ℕ)
    (j : Fin (F.tower.history n).eventCount) :
    ((F.tower.history n).toHistory.event j).incoming.DerivativeBoundBefore C.Ctime
      (qcanSup_P6WR S ((F.tower.history n).time j.succ)) ((F.tower.history n).time j.succ) :=
  eventSlabsDerivative_qcanSup_upto_CXJB S εcut Dcut mcut W hshift hoffset F hTower n j.succ j
    (Fin.castSucc_lt_succ)

theorem qcanSup_time_last_le_CXJB {pBase : CutoffParameters} {C : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} (S : PreparedSpatialChain pBase C P g)
    (H : RetainedCoreHistory.{u}) :
    qcanSup_P6WR S (H.time (Fin.last H.eventCount)) ≤ qcanSup_P6WR S H.horizon :=
  qcanSup_mono_P6WR S H.time_le_horizon

theorem hsepLoc_of_hsep_CXJB {pBase : CutoffParameters} {C : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} (S : PreparedSpatialChain pBase C P g)
    (Ho : ℕ → RetainedCoreHistory.{u}) {x : ℕ → ℝ}
    (hsep : ∀ n, qcanSup_P6WR S (Ho n).horizon < x n) :
    ∀ n, qcanSup_P6WR S ((Ho n).time (Fin.last (Ho n).eventCount)) < x n :=
  fun n => (qcanSup_time_last_le_CXJB S (Ho n)).trans_lt (hsep n)

theorem hJ9J10_of_slabLocal_CXJB {pBase : CutoffParameters}
    {C : ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric}
    (S : PreparedSpatialChain pBase C P g)
    (εcut Dcut : ℕ → ℝ) (mcut : ℕ → ℕ)
    (W : ∀ m, PreparedSpatialStepRetention (S.state m) (S.state (m + 1))
      (S.accuracy m) (1 / ((m : ℝ) + 2)) (εcut m) (Dcut m) (mcut m))
    (hshift : ∀ m, (S.state (m + 1)).shift =
      (S.state m).history.time (Fin.last (S.state m).history.eventCount))
    (hoffset : ∀ m, (S.state (m + 1)).offset = (S.state m).history.eventCount)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (hTower : F.tower = S.tower) (ind : ℕ → ℕ)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (σ : ∀ n, Icc (0 : ℝ) ((F.tower.history (ind n)).rescale_P6N (c n) (hc n)).toHistory.horizon)
    (y : ∀ n, (((F.tower.history (ind n)).rescale_P6N (c n) (hc n)).toHistory.stageAt
      (σ n)).Carrier) (R : ℕ → ℝ)
    (hRdef : ∀ n, R n = metricScalarAt
      (((F.tower.history (ind n)).rescale_P6N (c n) (hc n)).toHistory.stageMetric
      (((F.tower.history (ind n)).rescale_P6N (c n) (hc n)).toHistory.activeStage (σ n)) (σ n))
      (y n))
    (hsepLoc : ∀ n, qcanSup_P6WR S ((F.tower.history (ind n)).time
        (Fin.last (F.tower.history (ind n)).eventCount)) <
      origScalar_CXJ10 (F.tower.history (ind n)) (hc n) (σ n) (y n)) :
    (∀ n, (F.tower.history (ind n)).EventSlabsDerivative C.Ctime
      (qcanSup_P6WR S ((F.tower.history (ind n)).time
        (Fin.last (F.tower.history (ind n)).eventCount))) (Fin.last _)) ∧
    (∀ n, c n * qcanSup_P6WR S ((F.tower.history (ind n)).time
        (Fin.last (F.tower.history (ind n)).eventCount)) < R n) ∧
    (∀ n, qcanSup_P6WR S ((F.tower.history (ind n)).time
        (Fin.last (F.tower.history (ind n)).eventCount)) ≤
      qcanSup_P6WR S (F.tower.history (ind n)).horizon) :=
  ⟨fun n => eventSlabsDerivative_qcanSup_upto_CXJB S εcut Dcut mcut W hshift hoffset F hTower
      (ind n) (Fin.last _),
    (hJ10_iff_origSep_CXJ10 (fun n => F.tower.history (ind n)) hc σ y R hRdef).2 hsepLoc,
    fun n => qcanSup_time_last_le_CXJB S (F.tower.history (ind n))⟩

theorem exists_Qs_slabLocal_CXJB {pBase : CutoffParameters}
    {C : ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric}
    (S : PreparedSpatialChain pBase C P g)
    (εcut Dcut : ℕ → ℝ) (mcut : ℕ → ℕ)
    (W : ∀ m, PreparedSpatialStepRetention (S.state m) (S.state (m + 1))
      (S.accuracy m) (1 / ((m : ℝ) + 2)) (εcut m) (Dcut m) (mcut m))
    (hshift : ∀ m, (S.state (m + 1)).shift =
      (S.state m).history.time (Fin.last (S.state m).history.eventCount))
    (hoffset : ∀ m, (S.state (m + 1)).offset = (S.state m).history.eventCount)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (hTower : F.tower = S.tower) (ind : ℕ → ℕ)
    (c R Q Cb : ℕ → ℝ) {ι : ℕ → Type*} (scale : ∀ n, ι n → ℝ)
    (hJ : ∀ n, c n * qcanSup_P6WR S ((F.tower.history (ind n)).time
        (Fin.last (F.tower.history (ind n)).eventCount)) < R n)
    (hΘQ : ∀ n, qcanSup_P6WR S ((F.tower.history (ind n)).time
        (Fin.last (F.tower.history (ind n)).eventCount)) ≤ Q n)
    (hQa : ∀ (n : ℕ) b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Q n) ≤ scale n b)
    (hQb : ∀ n b, max (Q n) 1 ≤ Cb n * scale n b) :
    ∃ Qs : ℕ → ℝ, (∀ n, Qs n ≤ Q n) ∧
      (∀ n, (F.tower.history (ind n)).EventSlabsDerivative C.Ctime (Qs n)
        (Fin.last (F.tower.history (ind n)).eventCount)) ∧
      (∀ n, c n * Qs n < R n) ∧
      (∀ (n : ℕ) b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Qs n) ≤ scale n b) ∧
      (∀ n b, max (Qs n) 1 ≤ Cb n * scale n b) :=
  exists_Qs_slab_J10_CXJ10 (fun n => F.tower.history (ind n)) C.Ctime c _ R Q Cb scale
    (fun n => eventSlabsDerivative_qcanSup_upto_CXJB S εcut Dcut mcut W hshift hoffset F hTower
      (ind n) (Fin.last _)) hJ hΘQ hQa hQb

end DifferentialGeometry.RicciFlow.LongTime
