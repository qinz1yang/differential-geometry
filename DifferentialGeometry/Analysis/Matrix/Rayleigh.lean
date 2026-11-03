module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Convex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem bddBelow_rayleighQuotient (T : E →L[ℝ] E) :
    BddBelow (Set.range fun x : {x : E // x ≠ 0} => T.rayleighQuotient x) := by
  refine ⟨-‖T‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (abs_le.mp (T.rayleighQuotient_le_norm x)).1

theorem iInf_rayleighQuotient_eq_min_eigenvalue
    (T : E →L[ℝ] E) (hT : IsSelfAdjoint T) :
    (⨅ x : Metric.sphere (0 : E) 1, T.reApplyInnerSelf x) =
      sInf (spectrum ℝ T) := by
  classical
  let m : ℝ := ⨅ x : {x : E // x ≠ 0}, T.rayleighQuotient x
  have hsphere : m = ⨅ x : Metric.sphere (0 : E) 1, T.reApplyInnerSelf x := by
    dsimp only [m]
    rw [T.iInf_rayleigh_eq_iInf_rayleigh_sphere one_pos]
    congr 1 with x
    have hx : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    simp [ContinuousLinearMap.rayleighQuotient, hx]
  have hsymm : T.toLinearMap.IsSymmetric :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp hT
  have hm_eig : Module.End.HasEigenvalue T.toLinearMap m := by
    have h := hsymm.hasEigenvalue_iInf_of_finiteDimensional
    simpa [m, ContinuousLinearMap.rayleighQuotient,
      ContinuousLinearMap.reApplyInnerSelf_apply] using h
  have hspec_eq : spectrum ℝ T = spectrum ℝ T.toLinearMap :=
    ContinuousLinearMap.spectrum_eq
  have hm_spec : m ∈ spectrum ℝ T := by
    rw [hspec_eq]
    exact hm_eig.mem_spectrum
  have hlower : ∀ μ ∈ spectrum ℝ T, m ≤ μ := by
    intro μ hμ
    rw [hspec_eq] at hμ
    have hμ_eig : Module.End.HasEigenvalue T.toLinearMap μ :=
      Module.End.HasEigenvalue.of_mem_spectrum hμ
    obtain ⟨v, hv⟩ := hμ_eig.exists_hasEigenvector
    have hquot : T.rayleighQuotient v = μ := by
      rw [ContinuousLinearMap.rayleighQuotient,
        ContinuousLinearMap.reApplyInnerSelf_apply]
      have hvsmul : (T : E →ₗ[ℝ] E) v = μ • v := hv.apply_eq_smul
      change inner ℝ ((T : E →ₗ[ℝ] E) v) v / ‖v‖ ^ 2 = μ
      rw [hvsmul]
      simp [inner_smul_left, hv.2]
    exact hquot ▸ ciInf_le (bddBelow_rayleighQuotient T) ⟨v, hv.2⟩
  have hbdd : BddBelow (spectrum ℝ T) := ⟨m, hlower⟩
  have hnonempty : (spectrum ℝ T).Nonempty := ⟨m, hm_spec⟩
  have hsInf : sInf (spectrum ℝ T) = m := by
    apply le_antisymm
    · exact csInf_le hbdd hm_spec
    · exact le_csInf hnonempty hlower
  rw [← hsphere, ← hsInf]

end DifferentialGeometry.Analysis.Convex
