module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

set_option autoImplicit false
open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]

theorem contDiffWithinAt_derivWithin_tower
    {f : ℕ → 𝕜 → V} {s : Set 𝕜} {x : 𝕜} (hs : UniqueDiffOn 𝕜 s) (hx : x ∈ s)
    (hzero : ContDiffWithinAt 𝕜 ∞ (f 0) s x)
    (hstep : ∀ q y, y ∈ s → f (q + 1) y = derivWithin (f q) s y)
    (q : ℕ) : ContDiffWithinAt 𝕜 ∞ (f q) s x := by
  induction q with
  | zero => exact hzero
  | succ q ih =>
    exact (ih.derivWithin hs (by simp) hx).congr_of_mem (hstep q) hx

theorem derivWithin_tower_eq {s : Set 𝕜} (f g : ℕ → 𝕜 → V)
    (hf : ∀ q x, x ∈ s → f (q + 1) x = derivWithin (f q) s x)
    (hg : ∀ q x, x ∈ s → g (q + 1) x = derivWithin (g q) s x)
    (hzero : EqOn (f 0) (g 0) s) : ∀ q, EqOn (f q) (g q) s := by
  intro q
  induction q with
  | zero => exact hzero
  | succ q ih =>
    intro x hx
    rw [hf q x hx, hg q x hx]
    exact derivWithin_congr ih (ih hx)

theorem iteratedDerivWithin_eq_of_hasDerivWithinAt {s : Set 𝕜}
    (hs : UniqueDiffOn 𝕜 s) (f : 𝕜 → V) (g : ℕ → 𝕜 → V)
    (hg : ∀ q x, x ∈ s → HasDerivWithinAt (g q) (g (q + 1) x) s x)
    (hzero : EqOn f (g 0) s) : ∀ q, EqOn (iteratedDerivWithin q f s) (g q) s := by
  apply derivWithin_tower_eq (fun q => iteratedDerivWithin q f s) g
    (fun q x _ => congrFun (iteratedDerivWithin_succ (n := q)) x)
    (fun q x hx => ((hg q x hx).derivWithin (hs x hx)).symm)
  exact hzero

theorem timeJets_restrict (J : ℕ → ℝ → ℝ) {a b c : ℝ}
    (hab : a < b) (hbc : b < c)
    (hzero : ContDiffOn ℝ ∞ (J 0) (Ioo a c))
    (hstep : ∀ k s, s ∈ Icc a c →
      J (k + 1) s = derivWithin (J k) (Icc a c) s) :
    ∀ k s, s ∈ Icc b c →
      J (k + 1) s = derivWithin (J k) (Icc b c) s := by
  have hsmooth : ∀ k, ContDiffOn ℝ ∞ (J k) (Ioo a c) := by
    intro k
    induction k with
    | zero => exact hzero
    | succ k hk =>
      apply (hk.deriv_of_isOpen isOpen_Ioo (by simp)).congr
      intro s hs
      exact (hstep k s ⟨hs.1.le, hs.2.le⟩).trans
        (derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2))
  intro k s hs
  rw [hstep k s ⟨hab.le.trans hs.1, hs.2⟩]
  rcases hs.2.eq_or_lt with heq | hlt
  · subst s
    apply derivWithin_congr_set
    filter_upwards [Ioi_mem_nhds hbc] with t ht
    have hbt : b < t := ht
    apply propext
    change (a ≤ t ∧ t ≤ c) ↔ (b ≤ t ∧ t ≤ c)
    simp only [(hab.trans hbt).le, hbt.le, true_and]
  · have hsin : s ∈ Ioo a c := ⟨hab.trans_le hs.1, hlt⟩
    have hd : DifferentiableAt ℝ (J k) s :=
      ((hsmooth k).contDiffAt (isOpen_Ioo.mem_nhds hsin)).differentiableAt (by simp)
    rw [hd.derivWithin (uniqueDiffOn_Icc (hab.trans hbc) s ⟨hsin.1.le, hs.2⟩),
      hd.derivWithin (uniqueDiffOn_Icc hbc s hs)]

end DifferentialGeometry.Analysis
