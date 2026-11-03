module

public import DifferentialGeometry.Analysis.ODE.Gronwall.SecondOrder

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eq_zero_of_norm_secondDeriv_le
    {Y V W : ℝ → E} {C b : ℝ}
    (hC : 0 ≤ C)
    (hY : ContinuousOn Y (Set.Icc 0 b))
    (hV : ContinuousOn V (Set.Icc 0 b))
    (hdY : ∀ t ∈ Set.Ico 0 b, HasDerivWithinAt Y (V t) (Set.Ici t) t)
    (hdV : ∀ t ∈ Set.Ico 0 b, HasDerivWithinAt V (W t) (Set.Ici t) t)
    (hW : ∀ t ∈ Set.Ico 0 b, ‖W t‖ ≤ C * ‖Y t‖)
    (hY0 : Y 0 = 0) (hV0 : V 0 = 0) :
    ∀ t ∈ Set.Icc 0 b, Y t = 0 := by
  have hbound : ∀ t ∈ Ico 0 b, ‖W t‖ ≤ C * ‖Y t‖ + 0 := by
    intro t ht
    simpa using hW t ht
  have hnormY0 : ‖Y 0‖ ≤ 0 := by simp [hY0]
  have hnormV0 : ‖V 0‖ ≤ 0 := by simp [hV0]
  have hgronwall := norm_le_gronwall_secondOrder
    (Y := Y) (Y' := V) (Y'' := W) hC le_rfl hY hV
    hdY hdV hbound hnormY0 hnormV0
  have hzero : ∀ t : ℝ, gronwallBound 0 (max C 1) 0 t = 0 := by
    intro t
    have h := gronwallBound_zero_mul_eps
      (K := max C 1) (eps := (1 : ℝ)) (a := (0 : ℝ)) (x := t)
    simpa using h
  intro t ht
  have hnorm := hgronwall t ht
  rw [hzero t] at hnorm
  exact norm_le_zero_iff.mp hnorm

end DifferentialGeometry
