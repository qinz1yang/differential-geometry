import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.SurgerySuppliesC11S
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceConstants

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

theorem coneAccuracy_lt_C11RD : coneAccuracy < 1 / 100 := by
  unfold coneAccuracy
  rw [div_lt_iff₀ (by norm_num)]
  exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)

theorem canonicalConstantsSupply_of_closedBirth_C11RD {ε C1s C2s Cbirth Cgrad : ℝ}
    (hε : 0 < ε) (hεs : ε < 1 / 100) (hC1s : 1 ≤ C1s) (hC2s : 1 ≤ C2s) :
    CanonicalConstantsSupply_C11S ε (max C1s Cbirth) (max C2s (max Cbirth Cgrad)) :=
  ⟨hε, hεs, hC1s.trans (le_max_left _ _), hC2s.trans (le_max_left _ _)⟩

theorem exists_canonicalConstantsSupply_C11RD :
    ∃ ε C1 C2 : ℝ, CanonicalConstantsSupply_C11S ε C1 C2 :=
  ⟨1 / 200, 1, 1, by norm_num [CanonicalConstantsSupply_C11S]⟩

theorem canonicalConstantsSupply_of_le_cone_C11RD {ε C1 C2 : ℝ} (hε : 0 < ε)
    (hcone : ε ≤ coneAccuracy) (hC1 : 1 ≤ C1) (hC2 : 1 ≤ C2) :
    CanonicalConstantsSupply_C11S ε C1 C2 :=
  ⟨hε, hcone.trans_lt coneAccuracy_lt_C11RD, hC1, hC2⟩

theorem exists_canonicalConstantsSupply_cone_C11RD :
    ∃ ε C1 C2 : ℝ, CanonicalConstantsSupply_C11S ε C1 C2 ∧ ε ≤ coneAccuracy :=
  ⟨coneAccuracy, 1, 1,
    canonicalConstantsSupply_of_le_cone_C11RD coneAccuracy_pos le_rfl le_rfl le_rfl, le_rfl⟩

theorem canonicalConstantsSupply_mono_C11RD {ε C1 C2 C1' C2' : ℝ}
    (h : CanonicalConstantsSupply_C11S ε C1 C2) (h1 : C1 ≤ C1') (h2 : C2 ≤ C2') :
    CanonicalConstantsSupply_C11S ε C1' C2' :=
  ⟨h.1, h.2.1, h.2.2.1.trans h1, h.2.2.2.trans h2⟩

end DifferentialGeometry.RicciFlow.LongTime
