module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

noncomputable section

open Set Filter
open scoped RealInnerProductSpace InnerProductSpace BigOperators

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma eigenvalue_ne_zero_of_injective
    (T : H →L[ℝ] H) (hinj : Function.Injective T)
    (μ : Module.End.Eigenvalues T.toLinearMap) : μ.val ≠ 0 := by
  intro h0
  have hμ : Module.End.HasEigenvalue T.toLinearMap μ.val := μ.property
  obtain ⟨v, hv, hvne⟩ := hμ.exists_hasEigenvector
  have hTv : T v = 0 := by
    simpa [h0] using hv
  exact hvne (hinj (by simpa using hTv))

noncomputable def eigenspaceOrthonormalBasis
    (T : H →L[ℝ] H) (hT : IsCompactOperator T) (hinj : Function.Injective T)
    (μ : Module.End.Eigenvalues T.toLinearMap) :
    OrthonormalBasis
      (Fin (Module.finrank ℝ (Module.End.eigenspace T.toLinearMap μ.val)))
      ℝ (Module.End.eigenspace T.toLinearMap μ.val) :=
  letI : FiniteDimensional ℝ (Module.End.eigenspace T.toLinearMap μ.val) :=
    ContinuousLinearMap.finite_dimensional_eigenspace hT μ.val
      (eigenvalue_ne_zero_of_injective T hinj μ)
  stdOrthonormalBasis ℝ (Module.End.eigenspace T.toLinearMap μ.val)

noncomputable def eigenvectorSigmaVec
    (T : H →L[ℝ] H) (hT : IsCompactOperator T) (hinj : Function.Injective T)
    (i : Σ μ : Module.End.Eigenvalues T.toLinearMap,
      Fin (Module.finrank ℝ (Module.End.eigenspace T.toLinearMap μ.val))) : H :=
  ((eigenspaceOrthonormalBasis T hT hinj i.1 i.2 :
    Module.End.eigenspace T.toLinearMap i.1.val) : H)

theorem eigenvectorSigmaVec_orthonormal
    (T : H →L[ℝ] H) (hT : IsCompactOperator T) (hTsym : T.IsSymmetric)
    (hinj : Function.Injective T) :
    Orthonormal ℝ (eigenvectorSigmaVec T hT hinj) := by
  have hfamily : OrthogonalFamily ℝ
      (fun μ : Module.End.Eigenvalues T.toLinearMap =>
        ↥(Module.End.eigenspace T.toLinearMap μ.val))
      (fun μ => (Module.End.eigenspace T.toLinearMap μ.val).subtypeₗᵢ) :=
    hTsym.orthogonalFamily_eigenspaces'
  have heach : ∀ μ : Module.End.Eigenvalues T.toLinearMap,
      Orthonormal ℝ (eigenspaceOrthonormalBasis T hT hinj μ) :=
    fun μ => (eigenspaceOrthonormalBasis T hT hinj μ).orthonormal
  have hsig := hfamily.orthonormal_sigma_orthonormal heach
  convert hsig using 1
  funext i
  rfl

private lemma span_eigenvectorSigmaVec_le_iSup_eigenspace
    (T : H →L[ℝ] H) (hT : IsCompactOperator T) (hinj : Function.Injective T) :
    Submodule.span ℝ (Set.range (eigenvectorSigmaVec T hT hinj)) ≤
      ⨆ μ : Module.End.Eigenvalues T.toLinearMap,
        Module.End.eigenspace T.toLinearMap μ.val := by
  rw [Submodule.span_le]
  rintro v ⟨i, rfl⟩
  exact Submodule.mem_iSup_of_mem i.1
    (eigenspaceOrthonormalBasis T hT hinj i.1 i.2).property

private lemma eigenspace_le_span_eigenvectorSigmaVec
    (T : H →L[ℝ] H) (hT : IsCompactOperator T) (hinj : Function.Injective T)
    (μ : Module.End.Eigenvalues T.toLinearMap) :
    Module.End.eigenspace T.toLinearMap μ.val ≤
      Submodule.span ℝ (Set.range (eigenvectorSigmaVec T hT hinj)) := by
  intro x hx
  set b := eigenspaceOrthonormalBasis T hT hinj μ
  have hx_span : (⟨x, hx⟩ : Module.End.eigenspace T.toLinearMap μ.val) ∈
      Submodule.span ℝ (Set.range (b : _ → Module.End.eigenspace T.toLinearMap μ.val)) := by
    have hspan : Submodule.span ℝ (Set.range (b : _ →
        Module.End.eigenspace T.toLinearMap μ.val)) = ⊤ := by
      simpa using b.toBasis.span_eq
    rw [hspan]
    trivial
  have hmapped : x ∈ Submodule.map
      (Module.End.eigenspace T.toLinearMap μ.val).subtype
      (Submodule.span ℝ (Set.range (b : _ → Module.End.eigenspace T.toLinearMap μ.val))) :=
    ⟨⟨x, hx⟩, hx_span, rfl⟩
  rw [Submodule.map_span] at hmapped
  have hsub : (Module.End.eigenspace T.toLinearMap μ.val).subtype ''
        Set.range (b : _ → Module.End.eigenspace T.toLinearMap μ.val) ⊆
      Set.range (eigenvectorSigmaVec T hT hinj) := by
    rintro y ⟨z, ⟨k, hk⟩, rfl⟩
    refine ⟨⟨μ, k⟩, ?_⟩
    rw [← hk]
    rfl
  exact Submodule.span_mono hsub hmapped

private theorem span_eigenvectorSigmaVec_eq_iSup_eigenspace
    (T : H →L[ℝ] H) (hT : IsCompactOperator T) (hinj : Function.Injective T) :
    Submodule.span ℝ (Set.range (eigenvectorSigmaVec T hT hinj)) =
      ⨆ μ : Module.End.Eigenvalues T.toLinearMap,
        Module.End.eigenspace T.toLinearMap μ.val := by
  refine le_antisymm
    (span_eigenvectorSigmaVec_le_iSup_eigenspace T hT hinj) ?_
  exact iSup_le (eigenspace_le_span_eigenvectorSigmaVec T hT hinj)

omit [CompleteSpace H] in
private theorem iSup_eigenvalues_eq_iSup_real
    (T : H →L[ℝ] H) (hinj : Function.Injective T) :
    (⨆ μ : Module.End.Eigenvalues T.toLinearMap,
      Module.End.eigenspace T.toLinearMap μ.val) =
    (⨆ μ : ℝ, Module.End.eigenspace T.toLinearMap μ) := by
  refine le_antisymm ?_ ?_
  · exact iSup_le fun μ =>
      le_iSup (fun ν : ℝ => Module.End.eigenspace T.toLinearMap ν) μ.val
  · refine iSup_le fun μ => ?_
    by_cases hμ0 : μ = 0
    · rw [hμ0]
      have hbot : Module.End.eigenspace T.toLinearMap 0 = ⊥ := by
        rw [Module.End.eigenspace_zero, LinearMap.ker_eq_bot]
        exact hinj
      rw [hbot]
      exact bot_le
    · by_cases hbot : Module.End.eigenspace T.toLinearMap μ = ⊥
      · rw [hbot]
        exact bot_le
      · let μe : Module.End.Eigenvalues T.toLinearMap := ⟨μ, hbot⟩
        exact le_iSup
          (fun ν : Module.End.Eigenvalues T.toLinearMap =>
            Module.End.eigenspace T.toLinearMap ν.val) μe

theorem span_eigenvectorSigmaVec_orthogonal_eq_bot
    (T : H →L[ℝ] H) (hT : IsCompactOperator T) (hTsym : T.IsSymmetric)
    (hinj : Function.Injective T) :
    (Submodule.span ℝ (Set.range (eigenvectorSigmaVec T hT hinj)))ᗮ = ⊥ := by
  rw [span_eigenvectorSigmaVec_eq_iSup_eigenspace T hT hinj,
    iSup_eigenvalues_eq_iSup_real T hinj]
  exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hT hTsym

noncomputable def eigenvectorHilbertBasisSigma
    (T : H →L[ℝ] H) (hT : IsCompactOperator T) (hTsym : T.IsSymmetric)
    (hinj : Function.Injective T) :
    HilbertBasis
      (Σ μ : Module.End.Eigenvalues T.toLinearMap,
        Fin (Module.finrank ℝ (Module.End.eigenspace T.toLinearMap μ.val)))
      ℝ H :=
  HilbertBasis.mkOfOrthogonalEqBot
    (eigenvectorSigmaVec_orthonormal T hT hTsym hinj)
    (span_eigenvectorSigmaVec_orthogonal_eq_bot T hT hTsym hinj)

@[simp] theorem eigenvectorHilbertBasisSigma_apply
    (T : H →L[ℝ] H) (hT : IsCompactOperator T) (hTsym : T.IsSymmetric)
    (hinj : Function.Injective T)
    (i : Σ μ : Module.End.Eigenvalues T.toLinearMap,
      Fin (Module.finrank ℝ (Module.End.eigenspace T.toLinearMap μ.val))) :
    eigenvectorHilbertBasisSigma T hT hTsym hinj i =
      eigenvectorSigmaVec T hT hinj i := by
  unfold eigenvectorHilbertBasisSigma
  exact congr_fun
    (HilbertBasis.coe_mkOfOrthogonalEqBot
      (eigenvectorSigmaVec_orthonormal T hT hTsym hinj)
      (span_eigenvectorSigmaVec_orthogonal_eq_bot T hT hTsym hinj)) i

end ContinuousLinearMap

end
