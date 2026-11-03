module

public import Mathlib.Topology.Sequences
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

open Set Filter
open scoped Topology

theorem exists_split_tendsto_of_add_tendsto
    (f p q : ℕ → ℝ) (A cp cq ell : ℝ)
    (hsplit : ∀ n, p n + q n = f n)
    (hf : ∀ n, f n ≤ A) (hp : ∀ n, cp ≤ p n) (hq : ∀ n, cq ≤ q n)
    (hconv : Tendsto f atTop (𝓝 ell)) :
    ∃ (l : ℝ) (phi : ℕ → ℕ), StrictMono phi ∧
      Tendsto (p ∘ phi) atTop (𝓝 l) ∧
      Tendsto (q ∘ phi) atTop (𝓝 (ell - l)) := by
  have hmem (n : ℕ) : p n ∈ Icc cp (A - cq) := by
    constructor
    · exact hp n
    · linarith only [hsplit n, hf n, hq n]
  obtain ⟨l, _, phi, hphi, hpre⟩ := isCompact_Icc.tendsto_subseq hmem
  refine ⟨l, phi, hphi, hpre, ?_⟩
  have htail := (hconv.comp hphi.tendsto_atTop).sub hpre
  apply htail.congr'
  exact Eventually.of_forall fun n => by
    simp only [Function.comp_apply]
    linarith only [hsplit (phi n)]

end DifferentialGeometry.Analysis

end
