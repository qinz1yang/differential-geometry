module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem exists_contMDiffOn_join {α β : ℝ → M} {a c b : ℝ}
    (hac : a < c) (hcb : c < b)
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 1 α (Icc a c))
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 β (Icc c b))
    (h : α c = β c) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 γ ∧ γ a = α a ∧ γ b = β b := by
  let ε : ℝ := min ((c - a) / 2) ((b - c) / 2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hleft : 0 < c - ε - a := by
    have hε' : ε ≤ (c - a) / 2 := min_le_left _ _
    linarith
  have hright : 0 < b - (c + ε) := by
    have hε' : ε ≤ (b - c) / 2 := min_le_right _ _
    linarith
  let φ : ℝ → ℝ := fun t =>
    a + (c - a) * Real.smoothTransition ((t - a) / (c - ε - a))
  let ψ : ℝ → ℝ := fun t =>
    c + (b - c) * Real.smoothTransition ((t - (c + ε)) / (b - (c + ε)))
  let A : ℝ → M := α ∘ φ
  let B : ℝ → M := β ∘ ψ
  have hφ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 φ := by
    rw [contMDiff_iff_contDiff]
    fun_prop
  have hψ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 ψ := by
    rw [contMDiff_iff_contDiff]
    fun_prop
  have hφmem : ∀ t : ℝ, φ t ∈ Icc a c := by
    intro t
    have h0 : 0 ≤ Real.smoothTransition ((t - a) / (c - ε - a)) :=
      Real.smoothTransition.nonneg _
    have h1 : Real.smoothTransition ((t - a) / (c - ε - a)) ≤ 1 :=
      Real.smoothTransition.le_one _
    constructor <;> nlinarith
  have hψmem : ∀ t : ℝ, ψ t ∈ Icc c b := by
    intro t
    have h0 : 0 ≤ Real.smoothTransition ((t - (c + ε)) / (b - (c + ε))) :=
      Real.smoothTransition.nonneg _
    have h1 : Real.smoothTransition ((t - (c + ε)) / (b - (c + ε))) ≤ 1 :=
      Real.smoothTransition.le_one _
    constructor <;> nlinarith
  have hA : ContMDiff 𝓘(ℝ, ℝ) I 1 A := hα.comp_contMDiff hφ hφmem
  have hB : ContMDiff 𝓘(ℝ, ℝ) I 1 B := hβ.comp_contMDiff hψ hψmem
  have hAconst : ∀ t ∈ Ioo (c - ε) (c + ε), A t = α c := by
    intro t ht
    have harg : 1 ≤ (t - a) / (c - ε - a) := by
      rw [le_div_iff₀ hleft]
      linarith [ht.1]
    have hσ : Real.smoothTransition ((t - a) / (c - ε - a)) = 1 :=
      Real.smoothTransition.one_of_one_le harg
    change α (a + (c - a) * Real.smoothTransition ((t - a) / (c - ε - a))) = α c
    rw [hσ, mul_one]
    congr 1
    ring
  have hBconst : ∀ t ∈ Ioo (c - ε) (c + ε), B t = β c := by
    intro t ht
    have harg : (t - (c + ε)) / (b - (c + ε)) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · linarith [ht.2]
      · exact hright.le
    have hσ : Real.smoothTransition ((t - (c + ε)) / (b - (c + ε))) = 0 :=
      Real.smoothTransition.zero_of_nonpos harg
    change β (c + (b - c) * Real.smoothTransition ((t - (c + ε)) / (b - (c + ε)))) = β c
    rw [hσ, mul_zero, add_zero]
  have heq : A =ᶠ[𝓝 c] B := by
    have hcl : c - ε < c := by linarith
    have hcr : c < c + ε := by linarith
    filter_upwards [Ioo_mem_nhds hcl hcr] with t ht
    rw [hAconst t ht, hBconst t ht, h]
  let γ : ℝ → M := Set.piecewise (Iic c) A B
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ :=
    ContMDiff.piecewise_Iic hA hB heq
  refine ⟨γ, hγ, ?_, ?_⟩
  · dsimp only [γ]
    rw [Set.piecewise_eq_of_mem]
    · dsimp only [A]
      change α (a + (c - a) * Real.smoothTransition ((a - a) / (c - ε - a))) = α a
      rw [sub_self, zero_div, Real.smoothTransition.zero, mul_zero, add_zero]
    · exact mem_Iic.mpr hac.le
  · dsimp only [γ]
    rw [Set.piecewise_eq_of_notMem]
    · dsimp only [B]
      change β (c + (b - c) * Real.smoothTransition ((b - (c + ε)) / (b - (c + ε)))) = β b
      rw [div_self hright.ne', Real.smoothTransition.one, mul_one]
      congr 1
      ring
    · exact not_le.mpr hcb

end DifferentialGeometry
