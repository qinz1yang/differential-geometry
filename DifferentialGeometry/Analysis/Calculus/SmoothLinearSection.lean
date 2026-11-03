module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.Algebra.Support
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Basis.Defs

@[expose] public section

set_option autoImplicit false

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DifferentialGeometry.Analysis

private lemma exists_basis_apply_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (b : Module.Basis (Fin n) ℝ E) {L : E →L[ℝ] ℝ} (hL : L ≠ 0) :
    ∃ i, L (b i) ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  apply hL
  ext v
  rw [← b.sum_repr v, map_sum]
  simp [h]

theorem exists_contMDiff_section_of_tsupport_subset {E H X F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] {L : X → F →L[ℝ] ℝ}
    (hLsm : ContMDiff I 𝓘(ℝ, F →L[ℝ] ℝ) ∞ L) {g : X → ℝ}
    (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) (hsupp : tsupport g ⊆ {x | L x ≠ 0}) :
    ∃ V : X → F, ContMDiff I 𝓘(ℝ, F) ∞ V ∧ (∀ x, L x (V x) = g x) ∧
      ∀ x, g x = 0 → V x = 0 := by
  classical
  let b : Module.Basis (Fin (Module.finrank ℝ F)) ℝ F := Module.finBasis ℝ F
  let A : X → Fin (Module.finrank ℝ F) → ℝ := fun x i => L x (b i)
  let Q : X → ℝ := fun x => ∑ i, (A x i) ^ 2
  let s : X → ℝ := fun x => g x / Q x
  let W : X → F := fun x => s x • ∑ i, A x i • b i
  have hAsm (i : Fin (Module.finrank ℝ F)) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => A x i) := by
    simpa only [A] using hLsm.clm_apply (contMDiff_const (c := b i))
  have hQsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ Q := by
    exact contMDiff_finsetSum (t := Finset.univ) fun i _ => (hAsm i).pow 2
  have hQpos : ∀ x, L x ≠ 0 → 0 < Q x := by
    intro x hx
    obtain ⟨i, hi⟩ := exists_basis_apply_ne_zero b hx
    refine Finset.sum_pos' (fun i _ => sq_nonneg (A x i)) ⟨i, Finset.mem_univ _, ?_⟩
    exact sq_pos_of_ne_zero hi
  have hssm : ContMDiff I 𝓘(ℝ, ℝ) ∞ s := by
    intro x
    by_cases hQx : Q x = 0
    · have hx : x ∉ tsupport g := fun hx => (hQpos x (hsupp hx)).ne' hQx
      have hg0 : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      have hs0 : s =ᶠ[𝓝 x] 0 := by
        filter_upwards [hg0] with y hy
        simp only [s, Pi.zero_apply, hy, zero_div]
      exact (contMDiffAt_const : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun _ : X => (0 : ℝ)) x).congr_of_eventuallyEq hs0
    · exact hg.contMDiffAt.div₀ hQsm.contMDiffAt hQx
  have hWsm : ContMDiff I 𝓘(ℝ, F) ∞ W := by
    refine hssm.smul ?_
    exact contMDiff_finsetSum (t := Finset.univ) fun i _ =>
      (hAsm i).smul (contMDiff_const (c := b i))
  refine ⟨W, hWsm, ?_, ?_⟩
  · intro x
    have hLW : L x (W x) = s x * Q x := by
      simp only [W, Q, s, A, map_smul, map_sum, map_smul, smul_eq_mul, pow_two]
    rw [hLW]
    by_cases hQx : Q x = 0
    · have hx : x ∉ tsupport g := fun hx => (hQpos x (hsupp hx)).ne' hQx
      have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [s, hgx, hQx, div_zero, zero_mul]
    · simp only [s]
      rw [div_mul_cancel₀ (g x) hQx]
  · intro x hx
    simp only [W, s, hx, zero_div, zero_smul]

theorem exists_contMDiff_section_of_forall_ne_zero {E H X F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] {L : X → F →L[ℝ] ℝ}
    (hLsm : ContMDiff I 𝓘(ℝ, F →L[ℝ] ℝ) ∞ L) (hL : ∀ x, L x ≠ 0) {g : X → ℝ}
    (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) :
    ∃ V : X → F, ContMDiff I 𝓘(ℝ, F) ∞ V ∧ ∀ x, L x (V x) = g x := by
  obtain ⟨V, hV, hVe, -⟩ := exists_contMDiff_section_of_tsupport_subset hLsm hg (fun x _ => hL x)
  exact ⟨V, hV, hVe⟩

end DifferentialGeometry.Analysis
