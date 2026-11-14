module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import DifferentialGeometry.Analysis.Asymptotics.LogarithmicGrowth

@[expose] public section



set_option autoImplicit false

open Filter Topology

namespace DifferentialGeometry.Analysis.Asymptotics

theorem false_of_hamiltonIvey_lower_bound_for_all_ages
    (scalar q : Real)
    (hq : 0 < q)
    (hbound : ∀ age : Real, 0 < age →
      scalar ≥ q * (Real.log (age * q) - 3)) :
    False := by
  apply DifferentialGeometry.Analysis.not_bddAbove_image_Ioi_mul_log_sub q hq
  refine ⟨scalar, ?_⟩
  rintro _ ⟨age, hage, rfl⟩
  exact hbound age hage

theorem nonnegative_of_hamiltonIvey_lower_bound_for_all_ages
    (scalar leastEigenvalue : Real → Real)
    (hbound : ∀ age : Real, 0 < age →
      ∀ x, leastEigenvalue x < 0 →
        scalar x ≥ (-leastEigenvalue x) *
          (Real.log (age * (-leastEigenvalue x)) - 3)) :
    ∀ x, 0 ≤ leastEigenvalue x := by
  intro x
  by_contra hnonneg
  have hnegative : leastEigenvalue x < 0 := lt_of_not_ge hnonneg
  let q : Real := -leastEigenvalue x
  have hq : 0 < q := by
    dsimp [q]
    linarith
  apply false_of_hamiltonIvey_lower_bound_for_all_ages
    (scalar x) q hq
  intro age hage
  simpa [q] using hbound age hage x hnegative

theorem nonnegative_of_hamilton_ivey_rescaled_upper_limit
    (scalarLimit leastLimit T : Real)
    (scalarSeq leastSeq scaleSeq timeSeq : Nat → Real)
    (hscalar : Tendsto scalarSeq atTop (𝓝 scalarLimit))
    (hleast : ∀ ε : Real, 0 < ε →
      ∀ᶠ i in atTop, leastSeq i < leastLimit + ε)
    (hscale : Tendsto scaleSeq atTop atTop)
    (htime : Tendsto timeSeq atTop (𝓝 T))
    (hT : 0 < T)
    (hbound : ∀ᶠ i in atTop, leastSeq i < 0 →
      scalarSeq i ≥ (-leastSeq i) *
        (Real.log (timeSeq i * scaleSeq i * (-leastSeq i)) - 3)) :
    0 ≤ leastLimit := by
  exact DifferentialGeometry.Analysis.nonnegative_of_eventually_log_lower_bound
    (S := scalarLimit) (E := leastLimit) (T := T)
    (Sseq := scalarSeq) (Eseq := leastSeq) (ascale := scaleSeq) (tseq := timeSeq)
    hscalar hleast hscale htime hT hbound

theorem nonnegative_of_hamilton_ivey_rescaled_limit
    (scalarLimit leastLimit T : Real)
    (scalarSeq leastSeq scaleSeq timeSeq : Nat → Real)
    (hscalar : Tendsto scalarSeq atTop (𝓝 scalarLimit))
    (hleast : Tendsto leastSeq atTop (𝓝 leastLimit))
    (hscale : Tendsto scaleSeq atTop atTop)
    (htime : Tendsto timeSeq atTop (𝓝 T))
    (hT : 0 < T)
    (hbound : ∀ᶠ i in atTop, leastSeq i < 0 →
      scalarSeq i ≥ (-leastSeq i) *
        (Real.log (timeSeq i * scaleSeq i * (-leastSeq i)) - 3)) :
    0 ≤ leastLimit := by
  apply DifferentialGeometry.Analysis.nonnegative_of_eventually_log_lower_bound
    (S := scalarLimit) (E := leastLimit) (T := T)
    (Sseq := scalarSeq) (Eseq := leastSeq) (ascale := scaleSeq) (tseq := timeSeq)
    hscalar ?_ hscale htime hT hbound
  intro ε hε
  exact hleast (Iio_mem_nhds (lt_add_of_pos_right _ hε))

end DifferentialGeometry.Analysis.Asymptotics
