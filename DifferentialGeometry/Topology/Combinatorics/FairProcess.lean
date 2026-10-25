import DifferentialGeometry.Topology.Combinatorics.FairEnumeration
import DifferentialGeometry.Topology.Order.AntitoneSteps

set_option autoImplicit false

namespace FairProcess

theorem exists_scheduled_process {State Label : Type*}
    (alive : State → Finset Label) (advance : State → Label → State → Prop)
    (delete : State → State → Prop) (s : State) (hne : (alive s).Nonempty)
    (hadvance : ∀ ⦃t i u⦄, advance t i u → alive u = alive t)
    (hstep : ∀ t i, i ∈ alive t →
      ∃ u, (advance t i u ∨ (delete t u ∧ alive u ⊂ alive t)) ∧ (alive u).Nonempty)
    (schedule : ℕ → Label) :
    ∃ S : ℕ → State, ∃ selected : ℕ → Label,
      S 0 = s ∧ Antitone (fun n => alive (S n)) ∧
      (∀ n, selected n ∈ alive (S n)) ∧
      (∀ n, schedule n ∈ alive (S n) → selected n = schedule n) ∧
      (∀ n, advance (S n) (selected n) (S (n + 1)) ∨
        (delete (S n) (S (n + 1)) ∧ alive (S (n + 1)) ⊂ alive (S n))) ∧
      ∃ N : ℕ, ∀ n, N ≤ n → advance (S n) (selected n) (S (n + 1)) := by
  classical
  let Good := {t : State // (alive t).Nonempty}
  let pick (n : ℕ) (t : Good) : Label :=
    if schedule n ∈ alive t.val then schedule n else t.property.choose
  have hpick (n : ℕ) (t : Good) : pick n t ∈ alive t.val := by
    dsimp only [pick]
    split
    · assumption
    · exact t.property.choose_spec
  have hnext (n : ℕ) (t : Good) : ∃ u : Good,
      advance t.val (pick n t) u.val ∨
        (delete t.val u.val ∧ alive u.val ⊂ alive t.val) := by
    obtain ⟨u, hsucc, hune⟩ := hstep t.val (pick n t) (hpick n t)
    exact ⟨⟨u, hune⟩, hsucc⟩
  choose next hnext using hnext
  let S : ℕ → Good := Nat.rec ⟨s, hne⟩ (fun n t => next n t)
  let S' : ℕ → State := fun n => (S n).val
  let selected : ℕ → Label := fun n => pick n (S n)
  have hS (n : ℕ) : S (n + 1) = next n (S n) := rfl
  have hsteps (n : ℕ) : advance (S' n) (selected n) (S' (n + 1)) ∨
      (delete (S' n) (S' (n + 1)) ∧ alive (S' (n + 1)) ⊂ alive (S' n)) := by
    dsimp only [S', selected]
    rw [hS]
    exact hnext n (S n)
  have hanti : Antitone fun n => alive (S' n) := antitone_nat_of_succ_le (by
    intro n
    rcases hsteps n with h | h
    · rw [hadvance h]
    · exact h.2.le)
  obtain ⟨N, hN⟩ := hanti.exists_forall_ge_of_or_succ_lt
    (fun n => (hsteps n).imp_right And.right)
  have hschedule : ∀ n, schedule n ∈ alive (S' n) → selected n = schedule n := by
    intro n hn
    dsimp only [selected, pick]
    exact ite_eq_left hn
  exact ⟨S', selected, rfl, hanti, fun n => hpick n (S n), hschedule, hsteps, N, hN⟩

theorem exists_fair_scheduled_process {State Label : Type*}
    (alive : State → Finset Label) (advance : State → Label → State → Prop)
    (delete : State → State → Prop) (s : State) (hne : (alive s).Nonempty)
    (hadvance : ∀ ⦃t i u⦄, advance t i u → alive u = alive t)
    (hstep : ∀ t i, i ∈ alive t →
      ∃ u, (advance t i u ∨ (delete t u ∧ alive u ⊂ alive t)) ∧ (alive u).Nonempty)
    (schedule : ℕ → Label)
    (hfair : ∀ i ∈ alive s, {n | schedule n = i}.Infinite) :
    ∃ S : ℕ → State, ∃ selected : ℕ → Label,
      S 0 = s ∧ Antitone (fun n => alive (S n)) ∧
      (∀ n, selected n ∈ alive (S n)) ∧
      (∀ n, schedule n ∈ alive (S n) → selected n = schedule n) ∧
      (∀ n, advance (S n) (selected n) (S (n + 1)) ∨
        (delete (S n) (S (n + 1)) ∧ alive (S (n + 1)) ⊂ alive (S n))) ∧
      ∃ N : ℕ, (∀ n, N ≤ n → advance (S n) (selected n) (S (n + 1))) ∧
        ∀ i ∈ alive (S N), {n | selected n = i}.Infinite := by
  obtain ⟨S, selected, hzero, hanti, hselected, hschedule, hsteps, N, hN⟩ :=
    exists_scheduled_process alive advance delete s hne hadvance hstep schedule
  have hstable (n : ℕ) (hn : N ≤ n) : alive (S n) = alive (S N) := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hadvance (hN n hn)).trans ih
  refine ⟨S, selected, hzero, hanti, hselected, hschedule, hsteps, N, hN, ?_⟩
  intro i hi
  apply Set.infinite_of_forall_exists_gt
  intro a
  have hi0 : i ∈ alive s := by
    simpa only [hzero] using hanti (Nat.zero_le N) hi
  obtain ⟨n, hsi, hgt⟩ := (hfair i hi0).exists_gt (max N a)
  have hNn : N ≤ n := (le_max_left _ _).trans hgt.le
  have hin : i ∈ alive (S n) := by
    rw [hstable n hNn]
    exact hi
  have hschin : schedule n ∈ alive (S n) := by
    rw [hsi]
    exact hin
  have hselectedi : selected n = i := (hschedule n hschin).trans hsi
  exact ⟨n, hselectedi, (le_max_right _ _).trans_lt hgt⟩

end FairProcess
