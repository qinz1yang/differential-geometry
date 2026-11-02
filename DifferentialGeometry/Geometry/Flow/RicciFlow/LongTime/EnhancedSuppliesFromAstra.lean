import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OfNarrowTuple
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedSupplies
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set Filter TopologicalSpace
open scoped Topology NNReal ContDiff Manifold

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem coneEpsilonSupply_of_closedBirth (C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants) :
    ConeEpsilonSupply C.epsilon :=
  coneEpsilonSupply_of_le_coneAccuracy C.epsilon_cone

theorem collarWindowSupply_of_static {q p : CutoffParameters}
    (hfixed : q.fixed = p.fixed) (hrad : q.modelRadius = p.modelRadius)
    (h : CollarWindowSupply.{u} p) : CollarWindowSupply.{u} q := by
  have key : ∀ (A A' : ℝ) (hA : 0 < A) (hA' : 0 < A'), A = A' →
      collarAdmitsAllOrders.{u} A hA → collarAdmitsAllOrders.{u} A' hA' := by
    intro A A' _ _ e h
    subst e
    exact h
  refine ⟨key _ _ _ _ (congrArg StaticCapScaffold.collarLength hfixed.symm) h.1, ?_⟩
  rw [hrad]
  exact h.2

theorem modelConstraintsSupply_of_static {q p : CutoffParameters} {ε₀ : ℝ}
    (hacc : q.modelAccuracy = p.modelAccuracy) (hord : q.modelOrder = p.modelOrder)
    (hrad : q.modelRadius = p.modelRadius) (h : ModelConstraintsSupply p ε₀) :
    ModelConstraintsSupply q ε₀ := by
  unfold ModelConstraintsSupply at h ⊢
  rw [hacc, hord, hrad]
  exact h

theorem w1_params_of_preparedSpatialChain {pBase : CutoffParameters}
    {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric}
    (S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase C P g)
    (hP3 : CollarWindowSupply.{u} pBase)
    (hprof : ModelConstraintsSupply pBase εProf.{u}) :
    ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (κ : ℝ → ℝ)
      (records : CutoffRecords F q) (ε C1 C2 : ℝ),
      F.tower = S.tower ∧ ε = C.epsilon ∧
      (q.fixed = pBase.fixed ∧ q.modelRadius = pBase.modelRadius ∧
        q.modelOrder = pBase.modelOrder ∧ q.modelAccuracy = pBase.modelAccuracy) ∧
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t) ∧
      CanonicalConstantsSupply ε C1 C2 ∧ (∀ t : ℝ, 0 < κ t) ∧ Antitone κ ∧
      AntitoneOn q.delta (Ici 0) ∧ AntitoneOn q.neckRadius (Ici 0) ∧
      HistoryCanonicalSupply F q.neckRadius ε C1 C2 ∧
      (∀ n i b, ((records n i).static b).hasCanonicalWindow) ∧
      (∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
        (F.tower.history n).NoncollapsedBefore (κ t) ε t) ∧
      Tendsto q.delta atTop (𝓝 0) ∧ RecentCutoffSupply records ∧
      CollarWindowSupply.{u} q ∧ ModelConstraintsSupply q εProf.{u} ∧
      ConeEpsilonSupply ε := by
  obtain ⟨F, q, κ, records, hTower, hstatic, hκ, hκanti, hδanti, hρanti, hpref, -, hcan, hwin,
    hnc, -, hδlim, hrecent⟩ := S.exists_surgery_with_spatial_control_and_decay
  obtain ⟨hfixed, hrad, hord, hacc, -⟩ := hstatic
  refine ⟨F, q, κ, records, C.epsilon, max C.C1s C.Cbirth,
    max C.C2s (max C.Cbirth (C.Cgrad : ℝ)), hTower, rfl, ⟨hfixed, hrad, hord, hacc⟩, fun t ht => ?_,
    canonicalConstantsSupply_of_closedBirthConstants C, hκ, hκanti, hδanti, hρanti,
    hcan, hwin, hnc, hδlim, hrecent, collarWindowSupply_of_static hfixed hrad hP3,
    modelConstraintsSupply_of_static hacc hord hrad hprof,
    coneEpsilonSupply_of_closedBirth C⟩
  change q.delta t = ((S.observation (Nat.ceil t)).parameters).delta t
  exact (hpref (Nat.ceil t) t ⟨ht, Nat.le_ceil t⟩).1

theorem timeDerivativeSupply_of_diagonal {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (ρ : ℝ → ℝ) (Ctime : ℝ≥0)
    (hdiag : ∀ (n : ℕ) (v : Icc (0 : ℝ) (F.tower.history n).toHistory.horizon)
      (z : ((F.tower.history n).toHistory.stageAt v).Carrier),
      (F.tower.history n).time ((F.tower.history n).toHistory.activeStage v) < (v : ℝ) →
      (v : ℝ) < (F.tower.history n).toHistory.horizon →
      (ρ v ^ 2)⁻¹ < metricScalarAt ((F.tower.history n).toHistory.stageMetric
        ((F.tower.history n).toHistory.activeStage v) v) z →
      |derivWithin (fun t => metricScalarAt ((F.tower.history n).toHistory.stageMetric
        ((F.tower.history n).toHistory.activeStage v) t) z) (Iic (v : ℝ)) v| ≤
        Ctime * metricScalarAt ((F.tower.history n).toHistory.stageMetric
          ((F.tower.history n).toHistory.activeStage v) v) z ^ 2) :
    TimeDerivativeSupply F ρ Ctime := by
  constructor
  · intro n j y t ht hR
    let H : ObservedHistory.{u} := (F.tower.history n).toHistory
    have ht' : t ∈ Ioo (H.time j.castSucc) (H.time j.succ) := ht
    have hlt : t < H.horizon := ht'.2.trans_le (H.time_le_horizon_at _)
    let v : Icc (0 : ℝ) H.horizon :=
      ⟨t, (H.time_nonneg _).trans ht'.1.le, hlt.le⟩
    have hact : H.activeStage v = j.castSucc :=
      (H.mem_stageDomain_iff v j.castSucc).mp
        (H.mem_stageDomain_of_mem_Ioo (by simpa only [H.stageEndTime_castSucc] using ht'))
    have key : ∀ k (_ : H.activeStage v = k) (z : (H.stage k).Carrier), H.time k < (v : ℝ) →
        (ρ v ^ 2)⁻¹ < metricScalarAt (H.stageMetric k v) z →
        |derivWithin (fun s => metricScalarAt (H.stageMetric k s) z) (Iic (v : ℝ)) v| ≤
          Ctime * metricScalarAt (H.stageMetric k v) z ^ 2 := by
      intro k hk
      subst hk
      exact fun z h1 h2 => hdiag n v z h1 hlt h2
    have hmain := key j.castSucc hact y ht'.1
    simp only [ObservedHistory.stageMetric_castSucc_apply] at hmain
    exact hmain hR
  · intro n h y t ht hR
    let H : ObservedHistory.{u} := (F.tower.history n).toHistory
    have ht' : t ∈ Ioo (H.time (Fin.last H.eventCount)) H.horizon := ht
    let v : Icc (0 : ℝ) H.horizon :=
      ⟨t, (H.time_nonneg _).trans ht'.1.le, ht'.2.le⟩
    have hact : H.activeStage v = Fin.last H.eventCount :=
      (H.mem_stageDomain_iff v (Fin.last H.eventCount)).mp
        (H.mem_stageDomain_of_mem_Ioo (by simpa only [H.stageEndTime_last] using ht'))
    have key : ∀ k (_ : H.activeStage v = k) (z : (H.stage k).Carrier), H.time k < (v : ℝ) →
        (ρ v ^ 2)⁻¹ < metricScalarAt (H.stageMetric k v) z →
        |derivWithin (fun s => metricScalarAt (H.stageMetric k s) z) (Iic (v : ℝ)) v| ≤
          Ctime * metricScalarAt (H.stageMetric k v) z ^ 2 := by
      intro k hk
      subst hk
      exact fun z h1 h2 => hdiag n v z h1 ht'.2 h2
    have h' : H.time (Fin.last H.eventCount) < H.horizon := h
    have hmain := key (Fin.last H.eventCount) hact y ht'.1
    simp only [ObservedHistory.stageMetric_last_of_lt (h := h')] at hmain
    exact hmain hR

theorem regularOpenBackwardTrace_iff_le_survivorDomain {H : ObservedHistory.{u}}
    {first : Fin (H.eventCount + 1)} {U : Opens (H.stage (Fin.last H.eventCount)).Carrier} :
    Nonempty (RegularOpenBackwardTrace H first U) ↔
      U ≤ H.backwardSurvivorDomain first (Fin.last H.eventCount) (Fin.le_last first) := by
  constructor
  · rintro ⟨E⟩ x hx
    exact E.survive x hx
  · intro hU
    refine ⟨⟨fun x hx => hU hx, fun j hj hl => ?_⟩⟩
    have hinc : IsLocalDiffeomorph ThreeModel ThreeModel ∞ (Opens.inclusion hU) := by
      apply DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv _
        (contMDiff_inclusion hU) _ rfl
      intro x
      rw [mfderiv_opens_incl]
      exact Function.injective_id
    exact DifferentialGeometry.isLocalDiffeomorph_comp
      (H.backwardSurvivorMap_isLocalDiffeomorph first (Fin.last H.eventCount)
        (Fin.le_last first) j hj hl) hinc

theorem a12Enhanced_of_chain {pBase : CutoffParameters}
    {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric}
    (hP3 : CollarWindowSupply.{u} pBase)
    (hprof : ModelConstraintsSupply pBase εProf.{u})
    (hext : ∃ S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase C P g,
      ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (κ : ℝ → ℝ)
        (records : CutoffRecords F q) (ε C1 C2 : ℝ),
        F.tower = S.tower ∧ ε = C.epsilon ∧
        (q.fixed = pBase.fixed ∧ q.modelRadius = pBase.modelRadius ∧
          q.modelOrder = pBase.modelOrder ∧ q.modelAccuracy = pBase.modelAccuracy) ∧
        CanonicalConstantsSupply ε C1 C2 ∧ (∀ t : ℝ, 0 < κ t) ∧ Antitone κ ∧
        AntitoneOn q.delta (Ici 0) ∧ AntitoneOn q.neckRadius (Ici 0) ∧
        HistoryCanonicalSupply F q.neckRadius ε C1 C2 ∧
        (∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
          (F.tower.history n).NoncollapsedBefore (κ t) ε t) ∧
        Tendsto q.delta atTop (𝓝 0) ∧ RecentCutoffSupply records ∧
        LargerBallScalarLargeSupply F q.delta (diagonalAccuracy q.delta) ∧
        LinkedWindowsSupply records ∧ TimeDerivativeSupply F q.neckRadius C.Ctime ∧
        LateLinkedRecordsSupply F q ∧ LargerBallCanonicalLateSupply F ε C1 C2 ∧
        strongCanonicalSupply F q.neckRadius ε C1 C2 ∧
        CompatibleCapsSupply F q records ∧ FrontierCollarSupply F q) :
    enhancedSurgeryExistence P g := by
  obtain ⟨_, F, q, κ, records, ε, C1, C2, -, rfl, ⟨hfixed, hrad, hord, hacc⟩, hconst, hκ, hκanti,
    hδanti, hρanti, hcan, hnc, hδlim, hrecent, hS8, hP1, hP2, hP5, hP6, hStrong, hCompat,
    hRFC⟩ := hext
  refine exists_surgery_with_decaying_accuracy_enhanced_of_supplies P g
    ⟨F, q, records, _, C1, C2, κ, diagonalAccuracy q.delta, C.Ctime,
      ⟨supply1_of_astra q hδanti hδlim, hρanti, hconst,
        supply5_of_astra F q _ C1 C2 hcan, supply6_of_astra F κ _ hκ hκanti hnc,
        largerBallAccuracySupply_diagonal q hδanti, hS8, hrecent⟩,
      hP1, hP2, collarWindowSupply_of_static hfixed hrad hP3,
      coneEpsilonSupply_of_closedBirth C, hP5, hP6, hStrong, hCompat,
      modelConstraintsSupply_of_static hacc hord hrad hprof, hRFC⟩

end DifferentialGeometry.RicciFlow.LongTime
