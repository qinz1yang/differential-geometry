module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

theorem cornerPatch {K Bf V U : Set M} {Z W : M → ℝ} {p : M} (hV : IsOpen V) (hUV : U ⊆ V)
    (hW : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ W V)
    (hZr : ∀ c ∈ V, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) Z c ≠ 0)
    (hZW0 : ∀ c ∈ V, Z c = 0 → W c = 0 → c = p)
    (hKV : ∀ c ∈ V, c ∈ K ↔ 0 ≤ Z c ∧ 0 ≤ W c) (hBV : ∀ c ∈ V, c ∈ Bf ↔ c ∈ K ∧ Z c = 0) :
    (∀ c ∈ U, c ∈ K → -Z c ≤ 0) ∧ (∀ c ∈ U, c ∈ K → (-Z c = 0 ↔ c ∈ Bf)) ∧
      (∀ c ∈ U, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun u => -Z u) c ≠ 0) ∧
      (∀ c ∈ U, c ∈ Bf → c ≠ p → ∀ᶠ u in 𝓝 c, u ∈ K ↔ -Z u ≤ 0) := by
  refine ⟨fun c hc hcK => ?_, fun c hc hcK => ?_, fun c hc => ?_, fun c hc hcB hcp => ?_⟩
  · have := ((hKV c (hUV hc)).1 hcK).1
    linarith
  · rw [hBV c (hUV hc), neg_eq_zero]
    exact ⟨fun h => ⟨hcK, h⟩, fun h => h.2⟩
  · change mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (-Z) c ≠ 0
    rw [mfderiv_neg]
    exact neg_ne_zero.2 (hZr c (hUV hc))
  · have hcV := hUV hc
    obtain ⟨hcK, hZ0⟩ := (hBV c hcV).1 hcB
    have hW0 : 0 < W c := by
      rcases ((hKV c hcV).1 hcK).2.eq_or_lt with h | h
      · exact absurd (hZW0 c hcV hZ0 h.symm) hcp
      · exact h
    have hWc : ContinuousAt W c := ((hW c hcV).contMDiffAt (hV.mem_nhds hcV)).continuousAt
    filter_upwards [hWc.eventually (lt_mem_nhds hW0), hV.mem_nhds hcV] with u hu huV
    rw [hKV u huV]
    constructor
    · rintro ⟨h1, -⟩
      linarith
    · intro h
      exact ⟨by linarith, hu.le⟩

end DifferentialGeometry.Topology.Manifold
