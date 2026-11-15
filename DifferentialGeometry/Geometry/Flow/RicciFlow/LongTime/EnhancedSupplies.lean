module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Enhanced
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SuppliesNonempty

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.RicciFlow.Surgery.Topology
open Set
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def EnhancedDataSupplies {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (records : CutoffRecords F q)
    (ε C1 C2 : ℝ) (Ctime : ℝ≥0) : Prop :=
  LinkedWindowsSupply records ∧ TimeDerivativeSupply F q.neckRadius Ctime ∧
    CollarWindowSupply.{u} q ∧ ConeEpsilonSupply ε ∧
    LateLinkedRecordsSupply F q ∧ LargerBallCanonicalLateSupply F ε C1 C2 ∧
    strongCanonicalSupply F q.neckRadius ε C1 C2 ∧ CompatibleCapsSupply F q records ∧
    ModelConstraintsSupply q εProf.{u} ∧ FrontierCollarSupply F q

theorem canonicalWindowsSupply_of_linked {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {records : CutoffRecords F q}
    (h : LinkedWindowsSupply records) : CanonicalWindowsSupply records :=
  fun n i b => linkedCanonicalWindow_hasCanonicalWindow _ (h n i b)

theorem epsilonSmall_of_cone {ε : ℝ} (h : ConeEpsilonSupply ε) : ε < 1 / 100 :=
  lt_of_le_of_lt h profile_cone_tolerance_lt_one_hundredth

theorem profile_cone_tolerance_eq_cone_accuracy : Surgery.Topology.coneAccuracy = coneAccuracy :=
  rfl

theorem coneEpsilonSupply_of_le_coneAccuracy {ε : ℝ} (h : ε ≤ coneAccuracy) :
    ConeEpsilonSupply ε :=
  h

theorem enhancedFields_profileOfSupplies_iff {P : OrientedThreeStage.{u}} {g : P.Metric}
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

def enhancedProfileOfSupplies {P : OrientedThreeStage.{u}} {g : P.Metric}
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

def EnhancedSurgerySupplies (P : OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
    (records : CutoffRecords F q) (ε C1 C2 : ℝ) (κ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (Ctime : ℝ≥0),
    (AccuracyDecaySupply q.delta ∧ RadiusAntitoneSupply q ∧
      CanonicalConstantsSupply ε C1 C2 ∧ CanonicalSupply F q.neckRadius ε C1 C2 ∧
      NoncollapseSupply F κ ε ∧ LargerBallAccuracySupply q.delta α ∧
      LargerBallScalarLargeSupply F q.delta α ∧ RecentCutoffSupply records) ∧
    EnhancedDataSupplies F q records ε C1 C2 Ctime

theorem exists_surgery_with_decaying_accuracy_enhanced_of_supplies
    (P : OrientedThreeStage.{u}) (g : P.Metric) (h : EnhancedSurgerySupplies P g) :
    enhancedSurgeryExistence P g := by
  obtain ⟨F, q, records, eps, C1, C2, κ, α, Ctime,
    ⟨hδ, hrad, hconst, hcan, hnc, hacc, hLB, hrcs⟩, hE⟩ := h
  exact ⟨q.delta, F, hδ.1, hδ.2, ⟨enhancedProfileOfSupplies F q records eps C1 C2 κ α Ctime
    hrad hconst hcan hnc hacc hLB hrcs hE⟩⟩

theorem surgerySupplies_of_enhanced {P : OrientedThreeStage.{u}} {g : P.Metric}
    (h : EnhancedSurgerySupplies P g) : SurgerySupplies P g := by
  obtain ⟨F, q, records, eps, C1, C2, κ, α, _,
    ⟨hδ, hrad, hconst, hcan, hnc, hacc, hLB, hrcs⟩, hE⟩ := h
  exact ⟨F, q, records, eps, C1, C2, κ, α, hδ, hrad, canonicalWindowsSupply_of_linked hE.1,
    hconst, hcan, hnc, hacc, hLB, hrcs⟩

theorem enhancedSurgerySupplies_of_conclusion {P : OrientedThreeStage.{u}} {g : P.Metric}
    (h : enhancedSurgeryExistence P g) : EnhancedSurgerySupplies P g := by
  obtain ⟨δ, F, hanti, hdec, ⟨E⟩⟩ := h
  obtain ⟨Hp, Ctime, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := E
  rcases Hp with ⟨q, rfl, records, _, hrad, eps, heps, hsmall, C1, C2, hC1, hC2, hcan, κ, hκ,
    hκa, hnc, _, _, _, _, _, _, α, hαpos, hαt, hαr, hdiag, hlb, hrcs⟩
  exact ⟨F, q, records, eps, C1, C2, κ, α, Ctime,
    ⟨⟨hanti, hdec⟩, hrad, ⟨heps, hsmall, hC1, hC2⟩, hcan, ⟨hκ, hκa, hnc⟩,
      ⟨hαpos, hαt, hαr, hdiag⟩, fun A hA => hlb A (one_pos.trans hA), hrcs⟩,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem enhancedSurgerySupplies_iff {P : OrientedThreeStage.{u}} {g : P.Metric} :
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
  fixed := StaticCapScaffold.ofCollarLength (exists_collarLength.{v}).choose
    (exists_collarLength.{v}).choose_spec.choose
  modelRadius := capWindowRadius + 1
  modelRadius_pos := by
    have := DifferentialGeometry.RicciFlow.StandardCap.transitionEnd_pos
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
  have hT := DifferentialGeometry.RicciFlow.StandardCap.transitionEnd_pos
  refine ⟨sampleParameters_accuracyDecay, sampleParameters_radiusAntitone,
    ⟨(exists_collarLength.{u}).choose_spec.choose_spec.2, le_rfl⟩,
    ⟨le_rfl, le_rfl, ?_⟩, ⟨profile_cone_tolerance_pos, profile_cone_tolerance_lt_one_hundredth, le_rfl, le_rfl⟩, le_rfl⟩
  change DifferentialGeometry.RicciFlow.StandardCap.transitionEnd + 1 ≤
    capWindowRadius + 1
  unfold capWindowRadius
  linarith

end DifferentialGeometry.RicciFlow.LongTime
