module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import DifferentialGeometry.Geometry.Metric.BlockMapDerivative
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Topology Manifold

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section BlockApply

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem blockDeriv_apply (r z : ℝ) (w : W) (dR dζ : E →L[ℝ] ℝ) (dη : E →L[ℝ] W) (v : E) :
    blockDeriv r z w dR dζ dη v =
      WithLp.toLp 2 ((r * z) • dη v + (r * dζ v + z * dR v) • w, r * dζ v + z * dR v) := by
  simp [blockDeriv, smul_eq_mul]

end BlockApply

section Assembly

variable {κ : Type*} [Fintype κ] {V : κ → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]

open Classical in
theorem norm_mvfderiv_blockMap_apply_le_two_blocks {R ζ : κ → M → ℝ} {η : ∀ i, M → V i} {x : M}
    (hF : MDifferentiableAt I 𝓘(ℝ, BlockSpace V) (blockMap R ζ η) x) (v : TangentSpace I x)
    {ν : ℝ} (hν : 0 ≤ ν) (iρ iE : κ) (hρE : iρ ≠ iE) {Λ B BE : ℝ}
    (hscale : ‖mvfderiv I (fun y => blockMap R ζ η y iρ) x v‖ ≤ Λ * ν)
    (hEblock : x ∈ tsupport (ζ iE) →
      ‖mvfderiv I (fun y => blockMap R ζ η y iE) x v‖ ≤ BE * ν)
    (hblock : ∀ i, i ≠ iρ → i ≠ iE → x ∈ tsupport (ζ i) →
      ‖mvfderiv I (fun y => blockMap R ζ η y i) x v‖ ≤ B * ν)
    {N : ℕ} (hcount : {i | i ≠ iρ ∧ i ≠ iE ∧ x ∈ tsupport (ζ i)}.ncard ≤ N) :
    ‖mvfderiv I (blockMap R ζ η) x v‖ ≤ Real.sqrt (Λ ^ 2 + N * B ^ 2 + BE ^ 2) * ν := by
  let K : κ → ℝ := fun i => if i = iρ then Λ else if i = iE then BE else B
  have hK : ∀ i, x ∈ tsupport (ζ i) →
      ‖mvfderiv I (fun y => blockMap R ζ η y i) x v‖ ≤ K i * ν := by
    intro i hi
    by_cases h1 : i = iρ
    · subst h1
      simpa [K] using hscale
    by_cases h2 : i = iE
    · subst h2
      simpa [K, h1] using hEblock hi
    simpa [K, h1, h2] using hblock i h1 h2 hi
  have hmain := DifferentialGeometry.Geometry.Metric.norm_mvfderiv_blockMap_apply_le hF v hν hK
  set S := Finset.univ.filter (fun i => x ∈ tsupport (ζ i)) with hS
  have hpt : ∀ i, K i ^ 2 = (if i = iρ then Λ ^ 2 else 0) + (if i = iE then BE ^ 2 else 0) +
      (if i ≠ iρ ∧ i ≠ iE then B ^ 2 else 0) := by
    intro i
    by_cases h1 : i = iρ
    · subst h1
      simp [K, hρE]
    by_cases h2 : i = iE
    · subst h2
      simp [K, h1]
    simp [K, h1, h2]
  have h1 : ∑ i ∈ S, (if i = iρ then Λ ^ 2 else 0) ≤ Λ ^ 2 := by
    rw [Finset.sum_ite_eq' S iρ (fun _ => Λ ^ 2)]
    split_ifs
    · exact le_rfl
    · exact sq_nonneg Λ
  have h2 : ∑ i ∈ S, (if i = iE then BE ^ 2 else 0) ≤ BE ^ 2 := by
    rw [Finset.sum_ite_eq' S iE (fun _ => BE ^ 2)]
    split_ifs
    · exact le_rfl
    · exact sq_nonneg BE
  have hcard : (S.filter (fun i => i ≠ iρ ∧ i ≠ iE)).card ≤ N := by
    have hset : ((S.filter (fun i => i ≠ iρ ∧ i ≠ iE) : Finset κ) : Set κ) =
        {i | i ≠ iρ ∧ i ≠ iE ∧ x ∈ tsupport (ζ i)} := by
      ext i
      simp only [hS, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_ofPred_eq]
      tauto
    rw [← Set.ncard_coe_finset, hset]
    exact hcount
  have h3 : ∑ i ∈ S, (if i ≠ iρ ∧ i ≠ iE then B ^ 2 else 0) ≤ N * B ^ 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg B)
  have hsum : ∑ i ∈ S, K i ^ 2 ≤ Λ ^ 2 + N * B ^ 2 + BE ^ 2 := by
    rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith
  exact hmain.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsum) hν)

end Assembly

end DifferentialGeometry.Geometry.Collapse
