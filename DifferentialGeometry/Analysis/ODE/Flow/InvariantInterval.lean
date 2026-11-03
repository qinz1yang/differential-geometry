module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.Connected.Clopen

@[expose] public section

namespace DifferentialGeometry.Analysis.ODE

open Set Filter

private lemma eventuallyEq_const_of_hasDerivAt_of_vanish
    {v σ : ℝ → ℝ} (hv : ContDiff ℝ 1 v) {r : ℝ} (hr : v r = 0)
    (hσ : ∀ t, HasDerivAt σ (v (σ t)) t) {c : ℝ} (hc : σ c = r) :
    σ =ᶠ[nhds c] (fun _ => r) := by
  rcases (hv.contDiffAt (x := r)).exists_lipschitzOnWith with ⟨K, s, hs, hlip⟩
  have hσc : ContinuousAt σ c := (hσ c).continuousAt
  have hs' : s ∈ nhds (σ c) := by simpa [hc] using hs
  have hsevent : ∀ᶠ t in nhds c, σ t ∈ s := hσc.eventually_mem hs'
  have h := ODE_solution_unique_of_eventually
    (v := fun _ x : ℝ => v x) (s := fun _ => s) (K := K) (f := σ) (g := fun _ : ℝ => r) (t₀ := c)
    (hv := Filter.Eventually.of_forall (fun _ => hlip))
    (hf := hsevent.mono (fun t ht => ⟨hσ t, ht⟩))
    (hg := Filter.Eventually.of_forall (fun t =>
      ⟨by simpa [hr] using (hasDerivAt_const (x := t) (c := r)), mem_of_mem_nhds hs⟩))
    (heq := by simpa using hc)
  exact h

private lemma isClopen_eq_const_of_hasDerivAt_of_vanish
    {v σ : ℝ → ℝ} (hv : ContDiff ℝ 1 v) {r : ℝ} (hr : v r = 0)
    (hσ : ∀ t, HasDerivAt σ (v (σ t)) t) :
    IsClopen {t : ℝ | σ t = r} := by
  have hcont : Continuous σ := continuous_iff_continuousAt.mpr fun t => (hσ t).continuousAt
  constructor
  · exact isClosed_eq hcont continuous_const
  · rw [isOpen_iff_mem_nhds]
    intro t ht
    exact eventuallyEq_const_of_hasDerivAt_of_vanish hv hr hσ ht

theorem integralCurve_mem_Ioo_of_vanish_at_endpoints {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v)
    {a b : ℝ} (hab : a < b) (hva : v a = 0) (hvb : v b = 0) {σ : ℝ → ℝ}
    (hσ : ∀ t, HasDerivAt σ (v (σ t)) t) (h0 : σ 0 ∈ Set.Ioo a b) :
    ∀ t, σ t ∈ Set.Ioo a b := by
  have _ : a ≤ b := le_of_lt hab
  intro t
  by_contra ht
  have hcont : Continuous σ := continuous_iff_continuousAt.mpr fun u => (hσ u).continuousAt
  have hcases : σ t ≤ a ∨ b ≤ σ t := by
    by_cases hle : σ t ≤ a
    · exact Or.inl hle
    · right
      exact le_of_not_gt fun hb => ht ⟨lt_of_not_ge hle, hb⟩
  rcases hcases with hle | hge
  · have hmem : a ∈ Set.uIcc (σ 0) (σ t) := by
      dsimp [Set.uIcc]
      constructor
      · rw [min_eq_right (le_trans hle (le_of_lt h0.1))]
        exact hle
      · rw [max_eq_left (le_trans hle (le_of_lt h0.1))]
        exact le_of_lt h0.1
    rcases intermediate_value_uIcc (f := σ) (a := 0) (b := t)
      (hf := hcont.continuousOn) hmem with ⟨c, hc, hcval⟩
    have huniv := (isClopen_eq_const_of_hasDerivAt_of_vanish hv hva hσ).eq_univ ⟨c, hcval⟩
    have h0a : σ 0 = a := by
      have : (0 : ℝ) ∈ {u : ℝ | σ u = a} := by
        rw [huniv]
        trivial
      exact this
    exact (ne_of_gt h0.1) h0a
  · have hmem : b ∈ Set.uIcc (σ 0) (σ t) := by
      dsimp [Set.uIcc]
      constructor
      · rw [min_eq_left (le_trans (le_of_lt h0.2) hge)]
        exact le_of_lt h0.2
      · rw [max_eq_right (le_trans (le_of_lt h0.2) hge)]
        exact hge
    rcases intermediate_value_uIcc (f := σ) (a := 0) (b := t)
      (hf := hcont.continuousOn) hmem with ⟨c, hc, hcval⟩
    have huniv := (isClopen_eq_const_of_hasDerivAt_of_vanish hv hvb hσ).eq_univ ⟨c, hcval⟩
    have h0b : σ 0 = b := by
      have : (0 : ℝ) ∈ {u : ℝ | σ u = b} := by
        rw [huniv]
        trivial
      exact this
    exact (ne_of_lt h0.2) h0b

end DifferentialGeometry.Analysis.ODE
