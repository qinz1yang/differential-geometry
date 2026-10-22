import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.A12OfSuppliesC11S

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.RicciFlow.Surgery.Topology
open Set

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem surgerySupplies_of_conclusion_C11S (P : OrientedThreeStage.{u}) (g : P.Metric)
    (h : ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ) :
    SurgerySupplies_C11S P g := by
  obtain ⟨δ, F, hanti, hdec, ⟨Hp⟩⟩ := h
  rcases Hp with ⟨q, rfl, records, hwin, hrad, eps, heps, hsmall, C1, C2, hC1, hC2, hcan, κ, hκ,
    hκa, hnc, _, _, _, _, _, _, α, hαpos, hαt, hαr, hdiag, hlb, hrcs⟩
  exact ⟨F, q, records, eps, C1, C2, κ, α, ⟨hanti, hdec⟩, hrad, hwin, ⟨heps, hsmall, hC1, hC2⟩,
    hcan, ⟨hκ, hκa, hnc⟩, ⟨hαpos, hαt, hαr, hdiag⟩, fun A hA => hlb A (one_pos.trans hA), hrcs⟩

theorem surgerySupplies_iff_C11S {P : OrientedThreeStage.{u}} {g : P.Metric} :
    SurgerySupplies_C11S P g ↔
      ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
        AntitoneOn δ (Ici 0) ∧
        (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
        hasAnalyticAdmissibility F δ :=
  ⟨exists_surgery_with_decaying_accuracy_of_supplies_C11S P g,
    surgerySupplies_of_conclusion_C11S P g⟩

def sampleParameters_C11S : CutoffParameters where
  delta := fun t => 1 / (2 * (t + 1))
  neckRadius := fun t => 1 / (t + 1)
  protectedRadius := fun _ => 1
  delta_pos := fun t ht => by positivity
  delta_lt_one := fun t ht => by
    rw [div_lt_one (by positivity)]
    linarith
  neckRadius_pos := fun t ht => by positivity
  protectedRadius_pos := fun _ _ => one_pos
  fixed := StaticCapScaffold.ofCollarLength 1 one_pos
  modelRadius := 1
  modelRadius_pos := one_pos
  modelOrder := 0
  modelAccuracy := 1
  modelAccuracy_pos := one_pos
  recenterConstant := 4
  recenterConstant_ge_four := le_rfl

theorem sampleParameters_delta_antitone_C11S :
    AntitoneOn sampleParameters_C11S.delta (Ici 0) := by
  intro s hs t _ hst
  simp only [mem_Ici] at hs
  change 1 / (2 * (t + 1)) ≤ 1 / (2 * (s + 1))
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem sampleParameters_accuracyDecay_C11S :
    AccuracyDecaySupply_C11S sampleParameters_C11S.delta := by
  refine ⟨sampleParameters_delta_antitone_C11S, fun ε hε => ⟨1 / ε, fun t ht => ?_⟩⟩
  have ht0 : 0 < t := lt_trans (by positivity) ht
  have h1 : 1 < t * ε := by rwa [div_lt_iff₀ hε] at ht
  change 1 / (2 * (t + 1)) < ε
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

theorem sampleParameters_radiusAntitone_C11S : RadiusAntitoneSupply_C11S sampleParameters_C11S := by
  intro s hs t _ hst
  simp only [mem_Ici] at hs
  change 1 / (t + 1) ≤ 1 / (s + 1)
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem sampleParameters_doubling_C11S : RadiusDoublingSupply_C11S sampleParameters_C11S := by
  refine ⟨2, 0, two_pos, fun t ht u hu => ?_⟩
  have hu0 : 0 ≤ u := by linarith [hu.1]
  change 1 / (u + 1) ≤ 2 * (1 / (t + 1))
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [hu.1]

theorem sampleParameters_supplies_C11S :
    AccuracyDecaySupply_C11S sampleParameters_C11S.delta ∧
      RadiusAntitoneSupply_C11S sampleParameters_C11S ∧
      CanonicalConstantsSupply_C11S (1 / 200) 1 1 ∧
      LargerBallAccuracySupply_C11S sampleParameters_C11S.delta
        (diagonalAccuracy_C11S sampleParameters_C11S.delta) ∧
      RadiusDoublingSupply_C11S sampleParameters_C11S ∧
      RecentScaleSupply_C11S sampleParameters_C11S :=
  ⟨sampleParameters_accuracyDecay_C11S, sampleParameters_radiusAntitone_C11S,
    ⟨by norm_num, by norm_num, le_rfl, le_rfl⟩,
    largerBallAccuracySupply_diagonal_C11S _ sampleParameters_delta_antitone_C11S,
    sampleParameters_doubling_C11S,
    recentScaleSupply_of_doubling_C11S _ sampleParameters_accuracyDecay_C11S.2
      sampleParameters_doubling_C11S⟩

end DifferentialGeometry.RicciFlow.LongTime
