import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.A12EnhancedC11E
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.A12SuppliesNonempty_C11S

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.RicciFlow.Surgery.Topology
open Set
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def EnhancedDataSupplies_C11E {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (records : CutoffRecords_C11S F q)
    (ε C1 C2 : ℝ) (Ctime : ℝ≥0) : Prop :=
  LinkedWindowsSupply_C11E records ∧ TimeDerivativeSupply_C11E F q.neckRadius Ctime ∧
    CollarWindowSupply_C11E.{u} q ∧ ConeEpsilonSupply_C11E ε ∧
    LateLinkedRecordsSupply_C11E F q ∧ LargerBallCanonicalLateSupply_C11E F ε C1 C2 ∧
    StrongCanonicalSupplyV2_C11E F q.neckRadius ε C1 C2 ∧ CompatibleCapsSupply_C11E F q records ∧
    ModelConstraintsSupply_C11E q εProf_C11E.{u} ∧ FrontierCollarSupply_C11E F q

theorem canonicalWindowsSupply_of_linked_C11E {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {records : CutoffRecords_C11S F q}
    (h : LinkedWindowsSupply_C11E records) : CanonicalWindowsSupply_C11S records :=
  fun n i b => linkedCanonicalWindow_hasCanonicalWindow_C11E _ (h n i b)

theorem epsilonSmall_of_cone_C11E {ε : ℝ} (h : ConeEpsilonSupply_C11E ε) : ε < 1 / 100 :=
  lt_of_le_of_lt h εKL70_lt_C11E

theorem εKL70_eq_coneAccuracy_C11E : εKL70_C11E = coneAccuracy :=
  rfl

theorem coneEpsilonSupply_of_le_coneAccuracy_C11E {ε : ℝ} (h : ε ≤ coneAccuracy) :
    ConeEpsilonSupply_C11E ε :=
  h

theorem enhancedFields_profileOfSupplies_iff_C11E {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    {records : CutoffRecords_C11S F q} {eps C1 C2 : ℝ} (κ : ℝ → ℝ) (α : ℝ → ℝ → ℝ)
    (hrad : RadiusAntitoneSupply_C11S q) (hwin : CanonicalWindowsSupply_C11S records)
    (hconst : CanonicalConstantsSupply_C11S eps C1 C2)
    (hcan : CanonicalSupply_C11S F q.neckRadius eps C1 C2)
    (hnc : NoncollapseSupply_C11S F κ eps)
    (hacc : LargerBallAccuracySupply_C11S q.delta α)
    (hLB : LargerBallScalarLargeSupply_C11S F q.delta α)
    (hrcs : RecentCutoffSupply_C11S records) {Ctime : ℝ≥0} :
    EnhancedFields_C11E (profileOfSupplies_C11S F q records eps C1 C2 κ α hrad hwin hconst hcan
      hnc hacc hLB hrcs) Ctime ↔ EnhancedDataSupplies_C11E F q records eps C1 C2 Ctime :=
  Iff.rfl

def enhancedProfileOfSupplies_C11E {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
    (records : CutoffRecords_C11S F q) (eps C1 C2 : ℝ) (κ : ℝ → ℝ) (α : ℝ → ℝ → ℝ)
    (Ctime : ℝ≥0) (hrad : RadiusAntitoneSupply_C11S q)
    (hconst : CanonicalConstantsSupply_C11S eps C1 C2)
    (hcan : CanonicalSupply_C11S F q.neckRadius eps C1 C2)
    (hnc : NoncollapseSupply_C11S F κ eps)
    (hacc : LargerBallAccuracySupply_C11S q.delta α)
    (hLB : LargerBallScalarLargeSupply_C11S F q.delta α)
    (hrcs : RecentCutoffSupply_C11S records)
    (hE : EnhancedDataSupplies_C11E F q records eps C1 C2 Ctime) :
    EnhancedSurgeryProfile_C11E F q.delta :=
  EnhancedSurgeryProfile_C11E.ofFields
    (profileOfSupplies_C11S F q records eps C1 C2 κ α hrad
      (canonicalWindowsSupply_of_linked_C11E hE.1) hconst hcan hnc hacc hLB hrcs) Ctime hE

def EnhancedSurgerySupplies_C11E (P : OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
    (records : CutoffRecords_C11S F q) (ε C1 C2 : ℝ) (κ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (Ctime : ℝ≥0),
    (AccuracyDecaySupply_C11S q.delta ∧ RadiusAntitoneSupply_C11S q ∧
      CanonicalConstantsSupply_C11S ε C1 C2 ∧ CanonicalSupply_C11S F q.neckRadius ε C1 C2 ∧
      NoncollapseSupply_C11S F κ ε ∧ LargerBallAccuracySupply_C11S q.delta α ∧
      LargerBallScalarLargeSupply_C11S F q.delta α ∧ RecentCutoffSupply_C11S records) ∧
    EnhancedDataSupplies_C11E F q records ε C1 C2 Ctime

theorem exists_surgery_with_decaying_accuracy_enhanced_of_supplies_C11E
    (P : OrientedThreeStage.{u}) (g : P.Metric) (h : EnhancedSurgerySupplies_C11E P g) :
    A12EnhancedConclusion_C11E P g := by
  obtain ⟨F, q, records, eps, C1, C2, κ, α, Ctime,
    ⟨hδ, hrad, hconst, hcan, hnc, hacc, hLB, hrcs⟩, hE⟩ := h
  exact ⟨q.delta, F, hδ.1, hδ.2, ⟨enhancedProfileOfSupplies_C11E F q records eps C1 C2 κ α Ctime
    hrad hconst hcan hnc hacc hLB hrcs hE⟩⟩

theorem surgerySupplies_of_enhanced_C11E {P : OrientedThreeStage.{u}} {g : P.Metric}
    (h : EnhancedSurgerySupplies_C11E P g) : SurgerySupplies_C11S P g := by
  obtain ⟨F, q, records, eps, C1, C2, κ, α, _,
    ⟨hδ, hrad, hconst, hcan, hnc, hacc, hLB, hrcs⟩, hE⟩ := h
  exact ⟨F, q, records, eps, C1, C2, κ, α, hδ, hrad, canonicalWindowsSupply_of_linked_C11E hE.1,
    hconst, hcan, hnc, hacc, hLB, hrcs⟩

theorem enhancedSurgerySupplies_of_conclusion_C11E {P : OrientedThreeStage.{u}} {g : P.Metric}
    (h : A12EnhancedConclusion_C11E P g) : EnhancedSurgerySupplies_C11E P g := by
  obtain ⟨δ, F, hanti, hdec, ⟨E⟩⟩ := h
  obtain ⟨Hp, Ctime, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := E
  rcases Hp with ⟨q, rfl, records, _, hrad, eps, heps, hsmall, C1, C2, hC1, hC2, hcan, κ, hκ,
    hκa, hnc, _, _, _, _, _, _, α, hαpos, hαt, hαr, hdiag, hlb, hrcs⟩
  exact ⟨F, q, records, eps, C1, C2, κ, α, Ctime,
    ⟨⟨hanti, hdec⟩, hrad, ⟨heps, hsmall, hC1, hC2⟩, hcan, ⟨hκ, hκa, hnc⟩,
      ⟨hαpos, hαt, hαr, hdiag⟩, fun A hA => hlb A (one_pos.trans hA), hrcs⟩,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem enhancedSurgerySupplies_iff_C11E {P : OrientedThreeStage.{u}} {g : P.Metric} :
    EnhancedSurgerySupplies_C11E P g ↔ A12EnhancedConclusion_C11E P g :=
  ⟨exists_surgery_with_decaying_accuracy_enhanced_of_supplies_C11E P g,
    enhancedSurgerySupplies_of_conclusion_C11E⟩

def sampleEnhancedParameters_C11E.{v} : CutoffParameters where
  delta := fun t => 1 / (2 * (t + 1))
  neckRadius := fun t => 1 / (t + 1)
  protectedRadius := fun _ => 1
  delta_pos := fun t ht => by positivity
  delta_lt_one := fun t ht => by
    rw [div_lt_one (by positivity)]
    linarith
  neckRadius_pos := fun t ht => by positivity
  protectedRadius_pos := fun _ _ => one_pos
  fixed := StaticCapScaffold.ofCollarLength (exists_collarLength_P3_C11E.{v}).choose
    (exists_collarLength_P3_C11E.{v}).choose_spec.choose
  modelRadius := capWindowRadius_C11E + 1
  modelRadius_pos := by
    have := DifferentialGeometry.RicciFlow.StandardCap.transitionEnd_pos
    unfold capWindowRadius_C11E
    positivity
  modelOrder := 2
  modelAccuracy := εProf_C11E.{v}
  modelAccuracy_pos := εProf_pos_C11E.{v}
  recenterConstant := 4
  recenterConstant_ge_four := le_rfl

theorem sampleEnhancedParameters_supplies_C11E :
    AccuracyDecaySupply_C11S sampleEnhancedParameters_C11E.{u}.delta ∧
      RadiusAntitoneSupply_C11S sampleEnhancedParameters_C11E.{u} ∧
      CollarWindowSupply_C11E.{u} sampleEnhancedParameters_C11E.{u} ∧
      ModelConstraintsSupply_C11E sampleEnhancedParameters_C11E.{u} εProf_C11E.{u} ∧
      CanonicalConstantsSupply_C11S εKL70_C11E 1 1 ∧ ConeEpsilonSupply_C11E εKL70_C11E := by
  have hT := DifferentialGeometry.RicciFlow.StandardCap.transitionEnd_pos
  refine ⟨sampleParameters_accuracyDecay_C11S, sampleParameters_radiusAntitone_C11S,
    ⟨(exists_collarLength_P3_C11E.{u}).choose_spec.choose_spec.2, le_rfl⟩,
    ⟨le_rfl, le_rfl, ?_⟩, ⟨εKL70_pos_C11E, εKL70_lt_C11E, le_rfl, le_rfl⟩, le_rfl⟩
  change DifferentialGeometry.RicciFlow.StandardCap.transitionEnd + 1 ≤
    capWindowRadius_C11E + 1
  unfold capWindowRadius_C11E
  linarith

end DifferentialGeometry.RicciFlow.LongTime
