module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

@[expose] public section

noncomputable section

open Set Filter
open scoped RealInnerProductSpace InnerProductSpace

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma exists_unit_eigenvector_of_hasEigenvalue
    (T : H →L[ℝ] H) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue T.toLinearMap μ) :
    ∃ u : H, u ∈ Module.End.eigenspace T.toLinearMap μ ∧ ‖u‖ = 1 := by
  obtain ⟨u, hu_mem, hu_ne⟩ := hμ.exists_hasEigenvector
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  refine ⟨‖u‖⁻¹ • u, ?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff] at hu_mem ⊢
    rw [map_smul, hu_mem, smul_comm]
  · rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (ne_of_gt hu_pos)

omit [CompleteSpace H] in
private lemma image_separated_of_distinct_eigenvalues
    (T : H →L[ℝ] H) (hTsym : T.IsSymmetric)
    {ε : ℝ} (hε : 0 < ε)
    {f : ℕ → ℝ} (hf_inj : Function.Injective f)
    (hf_size : ∀ k, ε ≤ |f k|)
    (v : ℕ → H)
    (hv_mem : ∀ k, v k ∈ Module.End.eigenspace T.toLinearMap (f k))
    (hv_norm : ∀ k, ‖v k‖ = 1) :
    ∀ k l, k ≠ l →
      Real.sqrt 2 * ε ≤ ‖T (v k) - T (v l)‖ := by
  intro k l hkl
  have hfne : f k ≠ f l := fun h => hkl (hf_inj h)
  have hortho : ⟪v k, v l⟫_ℝ = 0 := by
    exact hTsym.orthogonalFamily_eigenspaces hfne ⟨v k, hv_mem k⟩ ⟨v l, hv_mem l⟩
  have hTk : T (v k) = f k • v k :=
    Module.End.mem_eigenspace_iff.mp (hv_mem k)
  have hTl : T (v l) = f l • v l :=
    Module.End.mem_eigenspace_iff.mp (hv_mem l)
  have h_norm_sq : ‖f k • v k - f l • v l‖ ^ 2 = f k ^ 2 + f l ^ 2 := by
    rw [@norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
      hv_norm k, hv_norm l, one_pow, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, hortho, mul_zero, mul_zero]
    ring
  have h_norm_sq_lb : 2 * ε ^ 2 ≤ ‖f k • v k - f l • v l‖ ^ 2 := by
    rw [h_norm_sq]
    have hk : ε ^ 2 ≤ f k ^ 2 := by
      have h_abs_sq : ε ^ 2 ≤ |f k| ^ 2 := by
        nlinarith [hf_size k, sq_nonneg (|f k| - ε)]
      rwa [sq_abs] at h_abs_sq
    have hl : ε ^ 2 ≤ f l ^ 2 := by
      have h_abs_sq : ε ^ 2 ≤ |f l| ^ 2 := by
        nlinarith [hf_size l, sq_nonneg (|f l| - ε)]
      rwa [sq_abs] at h_abs_sq
    linarith
  have h_target :
      Real.sqrt (2 * ε ^ 2) ≤ ‖f k • v k - f l • v l‖ := by
    rw [show ‖f k • v k - f l • v l‖ =
        Real.sqrt (‖f k • v k - f l • v l‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm]
    exact Real.sqrt_le_sqrt h_norm_sq_lb
  have h_sqrt_eq : Real.sqrt (2 * ε ^ 2) = Real.sqrt 2 * ε := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      show ε ^ 2 = ε * ε from sq ε, Real.sqrt_mul_self hε.le]
  rw [hTk, hTl, ← h_sqrt_eq]
  exact h_target

omit [CompleteSpace H] in
theorem finite_set_hasEigenvalue_of_le_abs
    (T : H →L[ℝ] H) (hT : IsCompactOperator T) (hTsym : T.IsSymmetric)
    {ε : ℝ} (hε : 0 < ε) :
    {μ : ℝ | Module.End.HasEigenvalue T.toLinearMap μ ∧ ε ≤ |μ|}.Finite := by
  by_contra h_inf
  rw [Set.not_finite] at h_inf
  let f : ℕ ↪ {μ : ℝ | Module.End.HasEigenvalue T.toLinearMap μ ∧ ε ≤ |μ|} :=
    h_inf.natEmbedding
  set f' : ℕ → ℝ := fun k => (f k : ℝ)
  have hf_eig : ∀ k,
      Module.End.HasEigenvalue T.toLinearMap (f' k) :=
    fun k => (f k).property.1
  have hf_size : ∀ k, ε ≤ |f' k| := fun k => (f k).property.2
  have hf_inj : Function.Injective f' := by
    intro k l h
    apply Function.Embedding.injective f
    exact Subtype.ext h
  choose v hv_mem hv_norm using fun k =>
    exists_unit_eigenvector_of_hasEigenvalue T (hf_eig k)
  have h_sep := image_separated_of_distinct_eigenvalues
    T hTsym hε hf_inj hf_size v hv_mem hv_norm
  have h_v_in_ball : ∀ k, v k ∈ Metric.closedBall (0 : H) 1 := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right, hv_norm k]
  obtain ⟨K, hK_compact, hK_subset⟩ := hT.image_closedBall_subset_compact 1
  have h_T_v_in_K : ∀ k, T (v k) ∈ K := by
    intro k
    exact hK_subset ⟨v k, h_v_in_ball k, rfl⟩
  obtain ⟨y, hyK, ψ, hψ_mono, hψy⟩ := hK_compact.tendsto_subseq h_T_v_in_K
  have h_cauchy : CauchySeq (fun k => T (v (ψ k))) := hψy.cauchySeq
  rw [Metric.cauchySeq_iff'] at h_cauchy
  have h_sep_pos : 0 < Real.sqrt 2 * ε :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) hε
  obtain ⟨N, hN⟩ := h_cauchy (Real.sqrt 2 * ε) h_sep_pos
  have h_dist :
      dist (T (v (ψ (N + 1)))) (T (v (ψ N))) < Real.sqrt 2 * ε :=
    hN (N + 1) (Nat.le_succ N)
  have h_ne : ψ (N + 1) ≠ ψ N := by
    intro h_eq
    have h_lt : ψ N < ψ (N + 1) := hψ_mono (Nat.lt_succ_self N)
    rw [h_eq] at h_lt
    exact lt_irrefl _ h_lt
  have h_sep_specific := h_sep (ψ (N + 1)) (ψ N) h_ne
  rw [dist_eq_norm] at h_dist
  linarith

end ContinuousLinearMap

end
