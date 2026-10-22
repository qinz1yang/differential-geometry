import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.HistoryCanonicalTransportC11RD
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalCapCollar
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MasterFlowCompatibility
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TowerInductionStep

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem canonical_strict_of_slabs_C11RD {K : RetainedCoreHistory.{u}} {ε C1s C2s qs : ℝ}
    (hev : ∀ j : Fin K.eventCount,
      (K.toHistory.event j).incoming.SpatiallyCanonicalBefore ε C1s C2s qs (K.time j.succ))
    (hfin : ∀ hfinal : K.time (Fin.last K.eventCount) < K.horizon,
      ((K.finalSlab hfinal).restrictIncoming le_rfl hfinal le_rfl).SpatiallyCanonicalBefore
        ε C1s C2s qs K.horizon)
    (t : Icc (0 : ℝ) K.horizon) (htop : (t : ℝ) < K.horizon)
    (hbirth : K.time (K.toHistory.activeStage t) < (t : ℝ)) :
    ∀ x : (K.toHistory.stageAt t).Carrier,
      qs < metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage t) t) x →
      ∃ W : SpatialCanonicalWitness
        (K.toHistory.stageMetric (K.toHistory.activeStage t) t) ε C1s C2s x,
        W.capTubeHasNeckChart ε := by
  have hdom := K.toHistory.activeStage_mem t
  change ∀ x : (K.stage (K.toHistory.activeStage t)).Carrier, _
  generalize hj : K.toHistory.activeStage t = j at hbirth hdom ⊢
  cases j using Fin.lastCases with
  | last =>
    have hfinal : K.time (Fin.last K.eventCount) < K.horizon := hbirth.trans htop
    intro x hx
    rw [ObservedHistory.stageMetric_last_of_lt (h := hfinal)] at hx ⊢
    exact hfin hfinal x t ⟨hbirth, htop⟩ hx
  | cast i =>
    simp only [ObservedHistory.stageDomain, Fin.lastCases_castSucc, Set.mem_Ico] at hdom
    intro x hx
    rw [ObservedHistory.stageMetric_castSucc_apply] at hx ⊢
    exact hev i x t ⟨hbirth, hdom.2⟩ hx

theorem canonical_native_overlap_C11RD {A : ObservedHistory.{u}} {K : RetainedCoreHistory.{u}}
    {tA : Icc (0 : ℝ) A.horizon} {tK : Icc (0 : ℝ) K.horizon}
    (hstage : A.stageAt tA = K.toHistory.stageAt tK)
    (hmetric : HEq (A.stageMetric (A.activeStage tA) tA)
      (K.toHistory.stageMetric (K.toHistory.activeStage tK) tK))
    {ε C1s C2s Cbirth Cgrad qs Qbirth Qzero Qall : ℝ} (hqs : qs ≤ Qbirth)
    (hQall : Qall = max Qbirth Qzero)
    (hzero : ∀ y : (K.stage 0).Carrier, metricScalarAt (K.initialMetric 0) y < Qzero)
    (hBirth : K.time (K.toHistory.activeStage tK) = (tK : ℝ) → K.toHistory.activeStage tK ≠ 0 →
      ∀ y : (K.toHistory.stageAt tK).Carrier,
      Qbirth < metricScalarAt (K.initialMetric (K.toHistory.activeStage tK)) y →
      ∃ W : SpatialCanonicalWitness (K.initialMetric (K.toHistory.activeStage tK))
        ε Cbirth (max Cbirth Cgrad) y, W.capTubeHasNeckChart ε)
    (hStrict : K.time (K.toHistory.activeStage tK) < (tK : ℝ) →
      ∀ y : (K.toHistory.stageAt tK).Carrier,
      qs < metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage tK) tK) y →
      ∃ W : SpatialCanonicalWitness
        (K.toHistory.stageMetric (K.toHistory.activeStage tK) tK) ε C1s C2s y,
        W.capTubeHasNeckChart ε) :
    ∀ x : (A.stageAt tA).Carrier,
      Qall < metricScalarAt (A.stageMetric (A.activeStage tA) tA) x →
      ∃ W : SpatialCanonicalWitness (A.stageMetric (A.activeStage tA) tA)
        ε (max C1s Cbirth) (max C2s (max Cbirth Cgrad)) x, W.capTubeHasNeckChart ε := by
  have hBirthAll : Qbirth ≤ Qall := by
    rw [hQall]
    exact le_max_left _ _
  have hZeroAll : Qzero ≤ Qall := by
    rw [hQall]
    exact le_max_right _ _
  refine canonical_of_overlap_C11RD hstage hmetric ?_
  intro xK hxK
  by_cases hbirth : K.time (K.toHistory.activeStage tK) = (tK : ℝ)
  · have hmetricBirth :
        K.toHistory.stageMetric (K.toHistory.activeStage tK) tK =
          K.initialMetric (K.toHistory.activeStage tK) := by
      rw [← hbirth]
      exact K.toHistory.stageMetric_initial _
    have hxBirth : Qall < metricScalarAt (K.initialMetric (K.toHistory.activeStage tK)) xK := by
      rw [← hmetricBirth]
      exact hxK
    by_cases hz : K.toHistory.activeStage tK = 0
    · have hzeroK : ∀ y : (K.stage (K.toHistory.activeStage tK)).Carrier,
          metricScalarAt (K.initialMetric (K.toHistory.activeStage tK)) y < Qzero := by
        have key : ∀ j : Fin (K.eventCount + 1), j = 0 →
            ∀ y : (K.stage j).Carrier, metricScalarAt (K.initialMetric j) y < Qzero := by
          rintro j rfl
          exact hzero
        exact key _ hz
      exact ((not_lt_of_ge (hZeroAll.trans hxBirth.le)) (hzeroK xK)).elim
    · obtain ⟨WK, hWK⟩ := hBirth hbirth hz xK (hBirthAll.trans_lt hxBirth)
      rw [hmetricBirth]
      exact ⟨WK.enlargeConstants (le_max_right _ _) (le_max_right _ _),
        hWK.enlarge_constants (le_max_right _ _) (le_max_right _ _)⟩
  · have hstrict : K.time (K.toHistory.activeStage tK) < (tK : ℝ) :=
      lt_of_le_of_ne (K.toHistory.activeStage_time_le tK) hbirth
    obtain ⟨WK, hWK⟩ := hStrict hstrict xK ((hqs.trans hBirthAll).trans_lt hxK)
    exact ⟨WK.enlargeConstants (le_max_left _ _) (le_max_left _ _),
      hWK.enlarge_constants (le_max_left _ _) (le_max_left _ _)⟩

theorem closed_of_native_overlap_C11RD (J K : RetainedCoreHistory.{u}) (b : ℝ)
    {ε C1s C2s Cbirth Cgrad qs Qbirth Qzero Qall : ℝ} (hqs : qs ≤ Qbirth)
    (hQall : Qall = max Qbirth Qzero)
    (hzero : ∀ y : (K.stage 0).Carrier, metricScalarAt (K.initialMetric 0) y < Qzero)
    (hBirth : ∀ tK : Icc (0 : ℝ) K.horizon, (tK : ℝ) < K.horizon →
      K.time (K.toHistory.activeStage tK) = (tK : ℝ) → K.toHistory.activeStage tK ≠ 0 →
      ∀ y : (K.toHistory.stageAt tK).Carrier,
        Qbirth < metricScalarAt (K.initialMetric (K.toHistory.activeStage tK)) y →
        ∃ W : SpatialCanonicalWitness (K.initialMetric (K.toHistory.activeStage tK))
          ε Cbirth (max Cbirth Cgrad) y, W.capTubeHasNeckChart ε)
    (hStrict : ∀ tK : Icc (0 : ℝ) K.horizon, (tK : ℝ) < K.horizon →
      K.time (K.toHistory.activeStage tK) < (tK : ℝ) →
      ∀ y : (K.toHistory.stageAt tK).Carrier,
        qs < metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage tK) tK) y →
        ∃ W : SpatialCanonicalWitness
          (K.toHistory.stageMetric (K.toHistory.activeStage tK) tK) ε C1s C2s y,
          W.capTubeHasNeckChart ε)
    (hshift : ∀ T : Icc (0 : ℝ) J.horizon, (T : ℝ) < J.horizon →
      ∀ t : Icc (0 : ℝ) (J.restrict T).toHistory.horizon, b ≤ (t : ℝ) →
        ∃ tK : Icc (0 : ℝ) K.horizon, (tK : ℝ) < K.horizon ∧
          (J.restrict T).toHistory.stageAt t = K.toHistory.stageAt tK ∧
          HEq ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t) t)
            (K.toHistory.stageMetric (K.toHistory.activeStage tK) tK)) :
    ∀ T : Icc (0 : ℝ) J.horizon, (T : ℝ) < J.horizon →
      ∀ t : Icc (0 : ℝ) (J.restrict T).toHistory.horizon, b ≤ (t : ℝ) →
        ∀ x : ((J.restrict T).toHistory.stageAt t).Carrier,
          Qall < metricScalarAt
            ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t) t) x →
          ∃ W : SpatialCanonicalWitness
            ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t) t)
            ε (max C1s Cbirth) (max C2s (max Cbirth Cgrad)) x,
            W.capTubeHasNeckChart ε := by
  intro T hT t hbt
  obtain ⟨tK, htop, hstage, hmetric⟩ := hshift T hT t hbt
  exact canonical_native_overlap_C11RD hstage hmetric hqs hQall hzero (hBirth tK htop)
    (hStrict tK htop)

theorem closed_of_native_slabs_C11RD (J K : RetainedCoreHistory.{u}) (b : ℝ)
    {ε C1s C2s Cbirth Cgrad qs Qbirth Qzero Qall : ℝ} (hqs : qs ≤ Qbirth)
    (hQall : Qall = max Qbirth Qzero)
    (hzero : ∀ y : (K.stage 0).Carrier, metricScalarAt (K.initialMetric 0) y < Qzero)
    (hBirth : ∀ tK : Icc (0 : ℝ) K.horizon, (tK : ℝ) < K.horizon →
      K.time (K.toHistory.activeStage tK) = (tK : ℝ) → K.toHistory.activeStage tK ≠ 0 →
      ∀ y : (K.toHistory.stageAt tK).Carrier,
        Qbirth < metricScalarAt (K.initialMetric (K.toHistory.activeStage tK)) y →
        ∃ W : SpatialCanonicalWitness (K.initialMetric (K.toHistory.activeStage tK))
          ε Cbirth (max Cbirth Cgrad) y, W.capTubeHasNeckChart ε)
    (hev : ∀ j : Fin K.eventCount,
      (K.toHistory.event j).incoming.SpatiallyCanonicalBefore ε C1s C2s qs (K.time j.succ))
    (hfin : ∀ hfinal : K.time (Fin.last K.eventCount) < K.horizon,
      ((K.finalSlab hfinal).restrictIncoming le_rfl hfinal le_rfl).SpatiallyCanonicalBefore
        ε C1s C2s qs K.horizon)
    (hshift : ∀ T : Icc (0 : ℝ) J.horizon, (T : ℝ) < J.horizon →
      ∀ t : Icc (0 : ℝ) (J.restrict T).toHistory.horizon, b ≤ (t : ℝ) →
        ∃ tK : Icc (0 : ℝ) K.horizon, (tK : ℝ) < K.horizon ∧
          (J.restrict T).toHistory.stageAt t = K.toHistory.stageAt tK ∧
          HEq ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t) t)
            (K.toHistory.stageMetric (K.toHistory.activeStage tK) tK)) :
    ∀ T : Icc (0 : ℝ) J.horizon, (T : ℝ) < J.horizon →
      ∀ t : Icc (0 : ℝ) (J.restrict T).toHistory.horizon, b ≤ (t : ℝ) →
        ∀ x : ((J.restrict T).toHistory.stageAt t).Carrier,
          Qall < metricScalarAt
            ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t) t) x →
          ∃ W : SpatialCanonicalWitness
            ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t) t)
            ε (max C1s Cbirth) (max C2s (max Cbirth Cgrad)) x,
            W.capTubeHasNeckChart ε :=
  closed_of_native_overlap_C11RD J K b hqs hQall hzero hBirth
    (fun tK htop hbirth => canonical_strict_of_slabs_C11RD hev hfin tK htop hbirth) hshift

theorem threshold_of_antitone_C11RD {ρ : ℝ → ℝ} {Q r E : ℝ} (hE : 0 ≤ E)
    (hanti : AntitoneOn ρ (Ici 0)) (hρpos : ∀ t : ℝ, 0 ≤ t → 0 < ρ t) (hρE : ρ E = r)
    (hQ : Q ≤ (r ^ 2)⁻¹) : ∀ t : ℝ, E ≤ t → Q ≤ (ρ t ^ 2)⁻¹ := by
  intro t ht
  have h0 : 0 ≤ t := hE.trans ht
  have hle : ρ t ≤ r := hρE ▸ hanti (mem_Ici.2 hE) (mem_Ici.2 h0) ht
  exact hQ.trans (inv_anti₀ (pow_pos (hρpos t h0) 2) (pow_le_pow_left₀ (hρpos t h0).le hle 2))

end DifferentialGeometry.RicciFlow.LongTime
