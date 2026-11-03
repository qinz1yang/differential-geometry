module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventData
public import DifferentialGeometry.Analysis.Order.FirstFailure

@[expose] public section

set_option autoImplicit false

open Set
open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem first_failure_bootstrap {a b : ℝ} (hab : a ≤ b) (Strong Weak : ℝ → Prop)
    (h0 : Strong a) (hSW : ∀ s, Strong s → Weak s)
    (hclosed : ∀ s ∈ Ioc a b, (∀ r ∈ Ico a s, Weak r) → Weak s)
    (hopen : ∀ s ∈ Ico a b, Strong s → ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Icc s (s + ε), Weak r)
    (himprove : ∀ s ∈ Icc a b, (∀ r ∈ Icc a s, Weak r) → Strong s) :
    ∀ s ∈ Icc a b, Strong s := by
  exact DifferentialGeometry.Analysis.forall_mem_Icc_of_completeOrder_bootstrap
    hab Strong Weak h0 hSW hclosed (fun s hs hst => by
      obtain ⟨ε, hε, hW⟩ := hopen s hs hst
      exact ⟨s + ε, by linarith, hW⟩) himprove

theorem exists_no_event_in_Ioo (H : ObservedHistory.{u}) (s : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j : Fin (H.eventCount + 1), H.time j ∉ Ioo s (s + ε) := by
  classical
  by_cases h : ∃ j : Fin (H.eventCount + 1), s < H.time j
  · obtain ⟨j, hj⟩ := h
    obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun j : Fin (H.eventCount + 1) => s < H.time j) H.time
      ⟨j, by simpa using hj⟩
    have hj₀s : s < H.time j₀ := by simpa using hj₀
    refine ⟨H.time j₀ - s, sub_pos.mpr hj₀s, fun k hk => ?_⟩
    have := hmin k (by simpa using hk.1)
    linarith [hk.2]
  · refine ⟨1, one_pos, fun k hk => h ⟨k, hk.1⟩⟩

theorem exists_no_event_in_Ioo_of_lt (H : ObservedHistory.{u}) (s : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j : Fin (H.eventCount + 1), s < H.time j → s + ε ≤ H.time j := by
  obtain ⟨ε, hε, h⟩ := exists_no_event_in_Ioo H s
  refine ⟨ε, hε, fun j hj => ?_⟩
  by_contra hlt
  exact h j ⟨hj, not_le.mp hlt⟩

end DifferentialGeometry.RicciFlow.LongTime
