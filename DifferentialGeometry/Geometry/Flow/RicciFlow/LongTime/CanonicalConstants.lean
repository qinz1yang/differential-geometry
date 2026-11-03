module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SurgerySupplies

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

theorem coneAccuracy_lt : coneAccuracy < 1 / 100 := by
  unfold coneAccuracy
  rw [div_lt_iff₀ (by norm_num)]
  exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)

theorem canonicalConstantsSupply_of_closedBirth {ε C1s C2s Cbirth Cgrad : ℝ}
    (hε : 0 < ε) (hεs : ε < 1 / 100) (hC1s : 1 ≤ C1s) (hC2s : 1 ≤ C2s) :
    CanonicalConstantsSupply ε (max C1s Cbirth) (max C2s (max Cbirth Cgrad)) :=
  ⟨hε, hεs, hC1s.trans (le_max_left _ _), hC2s.trans (le_max_left _ _)⟩

theorem exists_canonicalConstantsSupply :
    ∃ ε C1 C2 : ℝ, CanonicalConstantsSupply ε C1 C2 :=
  ⟨1 / 200, 1, 1, by norm_num [CanonicalConstantsSupply]⟩

theorem canonicalConstantsSupply_of_le_cone {ε C1 C2 : ℝ} (hε : 0 < ε)
    (hcone : ε ≤ coneAccuracy) (hC1 : 1 ≤ C1) (hC2 : 1 ≤ C2) :
    CanonicalConstantsSupply ε C1 C2 :=
  ⟨hε, hcone.trans_lt coneAccuracy_lt, hC1, hC2⟩

theorem exists_canonicalConstantsSupply_cone :
    ∃ ε C1 C2 : ℝ, CanonicalConstantsSupply ε C1 C2 ∧ ε ≤ coneAccuracy :=
  ⟨coneAccuracy, 1, 1,
    canonicalConstantsSupply_of_le_cone coneAccuracy_pos le_rfl le_rfl le_rfl, le_rfl⟩

theorem canonicalConstantsSupply_mono {ε C1 C2 C1' C2' : ℝ}
    (h : CanonicalConstantsSupply ε C1 C2) (h1 : C1 ≤ C1') (h2 : C2 ≤ C2') :
    CanonicalConstantsSupply ε C1' C2' :=
  ⟨h.1, h.2.1, h.2.2.1.trans h1, h.2.2.2.trans h2⟩

end DifferentialGeometry.RicciFlow.LongTime
