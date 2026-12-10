module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OfNarrowTuple
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Enhanced
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SuppliesNonempty
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalConstants
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

section EnhancedSuppliesSource

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.RicciFlow.Surgery.Topology
open Set
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def EnhancedDataSupplies {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (records : CutoffRecords F q)
    (ε C1 C2 : ℝ) (Ctime : ℝ≥0) : Prop :=
  LinkedWindowsSupply records ∧ TimeDerivativeSupply F q.neckRadius Ctime ∧
    CollarWindowSupply.{u} q ∧ ConeEpsilonSupply ε ∧
    LateLinkedRecordsSupply F q ∧ LargerBallCanonicalLateSupply F ε C1 C2 ∧
    strongCanonicalSupply F q.neckRadius ε C1 C2 ∧ CompatibleCapsSupply F q records ∧
    ModelConstraintsSupply q εProf.{u} ∧ FrontierCollarSupply F q

theorem canonicalWindowsSupply_of_linked {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {records : CutoffRecords F q}
    (h : LinkedWindowsSupply records) : CanonicalWindowsSupply records :=
  fun n i b => linkedCanonicalWindow_hasCanonicalWindow _ (h n i b)

theorem epsilonSmall_of_cone {ε : ℝ} (h : ConeEpsilonSupply ε) : ε < 1 / 100 :=
  lt_of_le_of_lt h coneAccuracy_lt

theorem coneEpsilonSupply_of_le_coneAccuracy {ε : ℝ} (h : ε ≤ coneAccuracy) :
    ConeEpsilonSupply ε :=
  h

theorem enhancedFields_profileOfSupplies_iff {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : CutoffRecords F q} {eps C1 C2 : ℝ} (κ : ℝ → ℝ) (α : ℝ → ℝ → ℝ)
    (hrad : RadiusAntitoneSupply q) (hwin : CanonicalWindowsSupply records)
    (hconst : CanonicalConstantsSupply eps C1 C2)
    (hcan : CanonicalSupply F q.neckRadius eps C1 C2)
    (hnc : NoncollapseSupply F κ eps)
    (hacc : LargerBallAccuracySupply q.delta α)
    (hLB : LargerBallScalarLargeSupply F q.delta α)
    (hrcs : RecentCutoffSupply records) {Ctime : ℝ≥0} :
    EnhancedFields (profileOfSupplies F q records eps C1 C2 κ α hrad hwin hconst hcan
      hnc hacc hLB hrcs) Ctime ↔ EnhancedDataSupplies F q records eps C1 C2 Ctime :=
  Iff.rfl

def enhancedProfileOfSupplies {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
    (records : CutoffRecords F q) (eps C1 C2 : ℝ) (κ : ℝ → ℝ) (α : ℝ → ℝ → ℝ)
    (Ctime : ℝ≥0) (hrad : RadiusAntitoneSupply q)
    (hconst : CanonicalConstantsSupply eps C1 C2)
    (hcan : CanonicalSupply F q.neckRadius eps C1 C2)
    (hnc : NoncollapseSupply F κ eps)
    (hacc : LargerBallAccuracySupply q.delta α)
    (hLB : LargerBallScalarLargeSupply F q.delta α)
    (hrcs : RecentCutoffSupply records)
    (hE : EnhancedDataSupplies F q records eps C1 C2 Ctime) :
    EnhancedSurgeryProfile F q.delta :=
  EnhancedSurgeryProfile.ofFields
    (profileOfSupplies F q records eps C1 C2 κ α hrad
      (canonicalWindowsSupply_of_linked hE.1) hconst hcan hnc hacc hLB hrcs) Ctime hE

def EnhancedSurgerySupplies (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
    (records : CutoffRecords F q) (ε C1 C2 : ℝ) (κ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (Ctime : ℝ≥0),
    (AccuracyDecaySupply q.delta ∧ RadiusAntitoneSupply q ∧
      CanonicalConstantsSupply ε C1 C2 ∧ CanonicalSupply F q.neckRadius ε C1 C2 ∧
      NoncollapseSupply F κ ε ∧ LargerBallAccuracySupply q.delta α ∧
      LargerBallScalarLargeSupply F q.delta α ∧ RecentCutoffSupply records) ∧
    EnhancedDataSupplies F q records ε C1 C2 Ctime

theorem exists_surgery_with_decaying_accuracy_enhanced_of_supplies
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (h : EnhancedSurgerySupplies P g) :
    enhancedSurgeryExistence P g := by
  obtain ⟨F, q, records, eps, C1, C2, κ, α, Ctime,
    ⟨hδ, hrad, hconst, hcan, hnc, hacc, hLB, hrcs⟩, hE⟩ := h
  exact ⟨q.delta, F, hδ.1, hδ.2, ⟨enhancedProfileOfSupplies F q records eps C1 C2 κ α Ctime
    hrad hconst hcan hnc hacc hLB hrcs hE⟩⟩

theorem surgerySupplies_of_enhanced {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (h : EnhancedSurgerySupplies P g) : SurgerySupplies P g := by
  obtain ⟨F, q, records, eps, C1, C2, κ, α, _,
    ⟨hδ, hrad, hconst, hcan, hnc, hacc, hLB, hrcs⟩, hE⟩ := h
  exact ⟨F, q, records, eps, C1, C2, κ, α, hδ, hrad, canonicalWindowsSupply_of_linked hE.1,
    hconst, hcan, hnc, hacc, hLB, hrcs⟩

theorem enhancedSurgerySupplies_of_conclusion {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (h : enhancedSurgeryExistence P g) : EnhancedSurgerySupplies P g := by
  obtain ⟨δ, F, hanti, hdec, ⟨E⟩⟩ := h
  obtain ⟨Hp, Ctime, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := E
  rcases Hp with ⟨q, rfl, records, _, hrad, eps, heps, hsmall, C1, C2, hC1, hC2, hcan, κ, hκ,
    hκa, hnc, _, _, _, _, _, _, α, hαpos, hαt, hαr, hdiag, hlb, hrcs⟩
  exact ⟨F, q, records, eps, C1, C2, κ, α, Ctime,
    ⟨⟨hanti, hdec⟩, hrad, ⟨heps, hsmall, hC1, hC2⟩, hcan, ⟨hκ, hκa, hnc⟩,
      ⟨hαpos, hαt, hαr, hdiag⟩, fun A hA => hlb A (one_pos.trans hA), hrcs⟩,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem enhancedSurgerySupplies_iff {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} :
    EnhancedSurgerySupplies P g ↔ enhancedSurgeryExistence P g :=
  ⟨exists_surgery_with_decaying_accuracy_enhanced_of_supplies P g,
    enhancedSurgerySupplies_of_conclusion⟩

def sampleEnhancedParameters.{v} : CutoffParameters where
  delta := fun t => 1 / (2 * (t + 1))
  neckRadius := fun t => 1 / (t + 1)
  protectedRadius := fun _ => 1
  delta_pos := fun t ht => by positivity
  delta_lt_one := fun t ht => by
    rw [div_lt_one (by positivity)]
    linarith
  neckRadius_pos := fun t ht => by positivity
  protectedRadius_pos := fun _ _ => one_pos
  fixed := DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold.ofCollarLength (exists_collarLength.{v}).choose
    (exists_collarLength.{v}).choose_spec.choose
  modelRadius := capWindowRadius + 1
  modelRadius_pos := by
    have := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
    unfold capWindowRadius
    positivity
  modelOrder := 2
  modelAccuracy := εProf.{v}
  modelAccuracy_pos := εProf_pos.{v}
  recenterConstant := 4
  recenterConstant_ge_four := le_rfl

theorem sampleEnhancedParameters_supplies :
    AccuracyDecaySupply sampleEnhancedParameters.{u}.delta ∧
      RadiusAntitoneSupply sampleEnhancedParameters.{u} ∧
      CollarWindowSupply.{u} sampleEnhancedParameters.{u} ∧
      ModelConstraintsSupply sampleEnhancedParameters.{u} εProf.{u} ∧
      CanonicalConstantsSupply Surgery.Topology.coneAccuracy 1 1 ∧ ConeEpsilonSupply Surgery.Topology.coneAccuracy := by
  have hT := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
  refine ⟨sampleParameters_accuracyDecay, sampleParameters_radiusAntitone,
    ⟨(exists_collarLength.{u}).choose_spec.choose_spec.2, le_rfl⟩,
    ⟨le_rfl, le_rfl, ?_⟩, ⟨coneAccuracy_pos, coneAccuracy_lt, le_rfl, le_rfl⟩, le_rfl⟩
  change DifferentialGeometry.Geometry.Neck.transitionEnd + 1 ≤
    capWindowRadius + 1
  unfold capWindowRadius
  linarith

end DifferentialGeometry.RicciFlow.LongTime
end
end EnhancedSuppliesSource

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
  refine ⟨key _ _ _ _ (congrArg DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold.collarLength hfixed.symm) h.1, ?_⟩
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
    {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (S : DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain pBase C P g)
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

theorem timeDerivativeSupply_of_diagonal {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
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
    let H : EventData.ObservedHistory.{u} := (F.tower.history n).toHistory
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
    simp only [EventData.ObservedHistory.stageMetric_castSucc_apply] at hmain
    exact hmain hR
  · intro n h y t ht hR
    let H : EventData.ObservedHistory.{u} := (F.tower.history n).toHistory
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
    simp only [EventData.ObservedHistory.stageMetric_last_of_lt (h := h')] at hmain
    exact hmain hR

theorem regularOpenBackwardTrace_iff_le_survivorDomain {H : EventData.ObservedHistory.{u}}
    {first : Fin (H.eventCount + 1)} {U : Opens (H.stage (Fin.last H.eventCount)).Carrier} :
    Nonempty (RegularOpenBackwardTrace H first U) ↔
      U ≤ H.backwardSurvivorDomain first (Fin.last H.eventCount) (Fin.le_last first) := by
  constructor
  · rintro ⟨E⟩ x hx
    exact E.survive x hx
  · intro hU
    refine ⟨⟨fun x hx => hU hx, fun j hj hl => ?_⟩⟩
    have hinc : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Opens.inclusion hU) := by
      apply DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv _
        (contMDiff_inclusion hU) _ rfl
      intro x
      rw [mfderiv_opens_incl]
      exact Function.injective_id
    exact DifferentialGeometry.isLocalDiffeomorph_comp
      (H.backwardSurvivorMap_isLocalDiffeomorph first (Fin.last H.eventCount)
        (Fin.le_last first) j hj hl) hinc

theorem a12Enhanced_of_chain {pBase : CutoffParameters}
    {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (hP3 : CollarWindowSupply.{u} pBase)
    (hprof : ModelConstraintsSupply pBase εProf.{u})
    (hext : ∃ S : DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain pBase C P g,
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
