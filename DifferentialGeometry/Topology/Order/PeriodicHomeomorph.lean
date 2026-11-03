module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Hom.Set
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry.Topology

theorem exists_homeomorph_eq_of_continuous_strictMono_add_const {f : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hcont : Continuous f) (hmono : StrictMono f)
    (hshift : ∀ t : ℝ, f (t + 1) = f t + c) :
    ∃ e : ℝ ≃ₜ ℝ, ∀ t : ℝ, e t = f t := by
  have hshift_nat : ∀ (n : ℕ) (t : ℝ), f (t + n) = f t + n * c := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
        intro t
        calc
          f (t + (n.succ : ℝ)) = f (t + (n : ℝ) + 1) := by
            congr 1
            push_cast
            ring
          _ = f (t + (n : ℝ)) + c := hshift _
          _ = f t + (n : ℝ) * c + c := by rw [ih t]
          _ = f t + (n.succ : ℝ) * c := by
            push_cast
            ring
  have hshift_neg : ∀ (n : ℕ) (t : ℝ), f (t - n) = f t - n * c := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
        intro t
        calc
          f (t - (n.succ : ℝ)) = f (t - (n : ℝ)) - c := by
            have h := hshift (t - (n.succ : ℝ))
            have harg : t - (n.succ : ℝ) + 1 = t - (n : ℝ) := by
              push_cast
              ring
            rw [harg] at h
            linarith
          _ = f t - (n : ℝ) * c - c := by rw [ih t]
          _ = f t - (n.succ : ℝ) * c := by
            push_cast
            ring
  have habove : ∀ y : ℝ, ∃ t : ℝ, y < f t := by
    intro y
    obtain ⟨n, hn⟩ := exists_nat_gt ((y - f 0) / c)
    refine ⟨n, ?_⟩
    have hfn : f (n : ℝ) = f 0 + (n : ℝ) * c := by
      simpa using hshift_nat n 0
    have hnc : y - f 0 < (n : ℝ) * c := (div_lt_iff₀ hc).mp hn
    linarith
  have hbelow : ∀ y : ℝ, ∃ t : ℝ, f t < y := by
    intro y
    obtain ⟨n, hn⟩ := exists_nat_gt ((f 0 - y) / c)
    refine ⟨-(n : ℝ), ?_⟩
    have hfn : f (-(n : ℝ)) = f 0 - (n : ℝ) * c := by
      simpa using hshift_neg n 0
    have hnc : f 0 - y < (n : ℝ) * c := (div_lt_iff₀ hc).mp hn
    linarith
  have hsurj : Function.Surjective f := by
    intro y
    exact mem_range_of_exists_le_of_exists_ge hcont
      (by obtain ⟨a, ha⟩ := hbelow y; exact ⟨a, ha.le⟩)
      (by obtain ⟨b, hb⟩ := habove y; exact ⟨b, hb.le⟩)
  exact ⟨(hmono.orderIsoOfSurjective f hsurj).toHomeomorph, fun _ => rfl⟩

end DifferentialGeometry.Topology
