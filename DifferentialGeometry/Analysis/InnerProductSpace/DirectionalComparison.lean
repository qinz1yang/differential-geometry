module

public import DifferentialGeometry.Analysis.InnerProductSpace.BlockNormBounds
public import DifferentialGeometry.Analysis.InnerProductSpace.Coisometry
public import DifferentialGeometry.Analysis.InnerProductSpace.DirectionalSaturation

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace DifferentialGeometry.Analysis

theorem norm_sub_le_of_common_directions {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] {k m : ℕ}
    (f : V →L[ℝ] EuclideanSpace ℝ (Fin k))
    (g : V →L[ℝ] EuclideanSpace ℝ (Fin m))
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (hA : A.comp A.adjoint = ContinuousLinearMap.id ℝ _) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ a : Fin k, ‖(EuclideanSpace.proj a : StrongDual ℝ _).comp f‖ ≤ 1 + ε)
    (hg : ‖g‖ ≤ 1 + ε)
    (ht : ∀ a : Fin k, ∃ w : V, ‖w‖ = 1 ∧ 1 - ε ≤ f w a ∧ 1 - ε ≤ A (g w) a) :
    ‖f - A.comp g‖ ≤ 2 * Real.sqrt (k * (4 * ε + ε ^ 2)) := by
  have hAn := _root_.ContinuousLinearMap.norm_le_one_of_comp_adjoint A hA
  have hrow (a : Fin k) :
      ‖(EuclideanSpace.proj a : StrongDual ℝ _).comp (f - A.comp g)‖ ≤
        2 * Real.sqrt (4 * ε + ε ^ 2) := by
    obtain ⟨w, hw, hwf, hwg⟩ := ht a
    have hp : ‖(EuclideanSpace.proj a : StrongDual ℝ (EuclideanSpace ℝ (Fin k)))‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro y
      change ‖y a‖ ≤ 1 * ‖y‖
      simpa only [one_mul] using PiLp.norm_apply_le y a
    have hAg : ‖(EuclideanSpace.proj a : StrongDual ℝ _).comp (A.comp g)‖ ≤ 1 + ε := by
      apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
      calc
        _ ≤ 1 * (1 * (1 + ε)) := by
          apply mul_le_mul hp
            ((ContinuousLinearMap.opNorm_comp_le A g).trans (by gcongr))
            (norm_nonneg _) zero_le_one
        _ = 1 + ε := by ring
    have hs := ContinuousLinearMap.norm_sub_le_of_common_unit_saturation
      ((EuclideanSpace.proj a : StrongDual ℝ _).comp f)
      ((EuclideanSpace.proj a : StrongDual ℝ _).comp (A.comp g))
      hε (hf a) hAg w hw hwf hwg
    have he : (EuclideanSpace.proj a : StrongDual ℝ _).comp (f - A.comp g) =
        (EuclideanSpace.proj a : StrongDual ℝ _).comp f -
          (EuclideanSpace.proj a : StrongDual ℝ _).comp (A.comp g) := by
      ext v
      rfl
    rwa [he]
  have hh := (f - A.comp g).norm_le_sqrt_active_blocks Finset.univ
    (B := 2 * Real.sqrt (4 * ε + ε ^ 2)) (by positivity)
    (fun v a _ha => (((EuclideanSpace.proj a : StrongDual ℝ _).comp
      (f - A.comp g)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hrow a) (norm_nonneg v)))
    (fun _v a ha => False.elim (ha (Finset.mem_univ a)))
  simpa only [Finset.card_univ, Fintype.card_fin, Real.sqrt_mul (Nat.cast_nonneg k),
    mul_left_comm] using hh

end DifferentialGeometry.Analysis
