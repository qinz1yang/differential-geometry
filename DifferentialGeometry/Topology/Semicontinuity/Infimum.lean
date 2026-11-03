module

public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Order.WithTop
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Topology

namespace LowerSemicontinuous

universe u v

variable {X : Type u} {Y : Type v}
variable [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]

theorem lowerSemicontinuous_sInf_of_isCompact_sublevel
    (W : X × Y → WithTop ℝ) (hW : LowerSemicontinuous W)
    (hY : Nonempty Y)
    (hbdd : ∀ x, BddBelow (Set.range fun y => W (x, y)))
    (hcomp : ∀ b : ℝ, IsCompact {z : X × Y | W z ≤ (b : WithTop ℝ)}) :
    LowerSemicontinuous (fun x => sInf (Set.range fun y => W (x, y))) ∧
      ∀ x, ∃ y, sInf (Set.range fun y => W (x, y)) = W (x, y) := by
  classical
  let M : X → WithTop ℝ := fun x => sInf (Set.range fun y => W (x, y))
  have hne (x : X) : (Set.range fun y => W (x, y)).Nonempty :=
    hY.elim fun y => ⟨W (x, y), mem_range_self y⟩
  have hmin (x : X) : ∃ y, M x = W (x, y) := by
    by_cases htop : M x = ⊤
    · obtain ⟨y⟩ := hY
      have hy : W (x, y) = ⊤ :=
        top_le_iff.mp (htop ▸ csInf_le (hbdd x) (mem_range_self y))
      exact ⟨y, by rw [htop, hy]⟩
    · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp htop
      let b : ℝ := a + 1
      have hb : M x < (b : WithTop ℝ) := by
        rw [← ha]
        exact_mod_cast lt_add_one a
      obtain ⟨v, hv, hvlt⟩ := exists_lt_of_csInf_lt (hne x) hb
      obtain ⟨y₀, rfl⟩ := hv
      let K : Set (X × Y) := {z | W z ≤ (b : WithTop ℝ)} ∩ {z | z.1 = x}
      have hK : IsCompact K :=
        (hcomp b).inter_right (isClosed_eq continuous_fst continuous_const)
      have hKne : K.Nonempty := ⟨(x, y₀), ⟨hvlt.le, rfl⟩⟩
      obtain ⟨z, hzK, hzmin⟩ :=
        LowerSemicontinuousOn.exists_isMinOn hKne hK (hW.lowerSemicontinuousOn K)
      rcases z with ⟨x', y⟩
      have hx' : x' = x := hzK.2
      subst x'
      have hglobal : ∀ y' : Y, W (x, y) ≤ W (x, y') := by
        intro y'
        by_cases hy' : W (x, y') ≤ (b : WithTop ℝ)
        · simpa only [IsMinOn, IsMinFilter, Filter.Eventually, Set.mem_ofPred_eq] using
            hzmin ⟨hy', rfl⟩
        · exact hzK.1.trans (le_of_lt (lt_of_not_ge hy'))
      refine ⟨y, le_antisymm (csInf_le (hbdd x) (mem_range_self y)) ?_⟩
      exact le_csInf (hne x) fun _ ⟨y', hy'⟩ => hy' ▸ hglobal y'
  have hM : LowerSemicontinuous M := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro bound
    cases bound using WithTop.recTopCoe with
    | top => simpa only [Iic_top, preimage_univ] using isClosed_univ
    | coe bound =>
      have hp := (hcomp bound).image (continuous_fst : Continuous (Prod.fst : X × Y → X))
      convert hp.isClosed using 1
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy⟩ := hmin x
        exact ⟨(x, y), hy.symm.trans_le hx, rfl⟩
      · rintro ⟨⟨x, y⟩, hy, rfl⟩
        exact (csInf_le (hbdd x) (mem_range_self y)).trans hy
  exact ⟨hM, hmin⟩

end LowerSemicontinuous
