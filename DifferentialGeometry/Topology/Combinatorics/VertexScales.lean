module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Topology

theorem exists_vertex_scales_with_sum_margins {V E : Type*} (ends : E → V × V)
    (hfin : ∀ v, {e | v = (ends e).1 ∨ v = (ends e).2}.Finite)
    (cap : V → ℝ) (hcap : ∀ v, 0 < cap v)
    (margin : E → ℝ) (hmargin : ∀ e, 0 < margin e) :
    ∃ ε : V → ℝ, (∀ v, 0 < ε v) ∧ (∀ v, ε v < cap v) ∧
      ∀ e, ε (ends e).1 + ε (ends e).2 < margin e := by
  classical
  have hw (v : V) :
      ∃ r : ℝ, 0 < r ∧ r < cap v ∧
        ∀ e, v = (ends e).1 ∨ v = (ends e).2 → r < margin e / 2 := by
    let I := {e : E // v = (ends e).1 ∨ v = (ends e).2}
    let : Finite I := hfin v
    let d : Option I → ℝ := fun i => i.elim (cap v) (fun e => margin e.1 / 2)
    have hd : ∀ i, 0 < d i := by
      intro i
      cases i with
      | none => exact hcap v
      | some e => exact half_pos (hmargin e.1)
    obtain ⟨i, hi⟩ := Finite.exists_min d
    refine ⟨d i / 2, half_pos (hd i), ?_, ?_⟩
    · exact (half_lt_self (hd i)).trans_le (hi none)
    · intro e he
      exact (half_lt_self (hd i)).trans_le (hi (some ⟨e, he⟩))
  choose ε hε hcapε hmarginε using hw
  refine ⟨ε, hε, hcapε, ?_⟩
  intro e
  have ha := hmarginε (ends e).1 e (Or.inl rfl)
  have hb := hmarginε (ends e).2 e (Or.inr rfl)
  linarith

end DifferentialGeometry.Topology
