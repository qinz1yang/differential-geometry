module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

protected theorem norm_le_one_of_comp_adjoint (A : V →L[ℝ] W)
    (hA : A.comp A.adjoint = ContinuousLinearMap.id ℝ W) : ‖A‖ ≤ 1 := by
  have hs := ContinuousLinearMap.norm_adjoint_comp_self A.adjoint
  rw [ContinuousLinearMap.adjoint_adjoint, hA, LinearIsometryEquiv.norm_map] at hs
  have hb : ‖A‖ * ‖A‖ ≤ 1 := by rw [← hs]; exact ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg A]

theorem coisometry_adjoint_single {m k : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (hA : A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ _) (a : Fin k) :
    ‖ContinuousLinearMap.adjoint A (EuclideanSpace.single a 1)‖ = 1 ∧
      A (ContinuousLinearMap.adjoint A (EuclideanSpace.single a 1)) =
        EuclideanSpace.single a 1 ∧
      ∀ v, A v a = inner ℝ v (ContinuousLinearMap.adjoint A (EuclideanSpace.single a 1)) := by
  have hAA : A (ContinuousLinearMap.adjoint A (EuclideanSpace.single a 1)) =
      EuclideanSpace.single a 1 := by
    have := congrArg (fun T => T (EuclideanSpace.single a (1 : ℝ))) hA
    simpa using this
  have hin : ∀ v, A v a = inner ℝ v (ContinuousLinearMap.adjoint A (EuclideanSpace.single a 1)) :=
    fun v => by
      rw [ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_single_right]
      simp
  refine ⟨?_, hAA, hin⟩
  have h1 := hin (ContinuousLinearMap.adjoint A (EuclideanSpace.single a 1))
  rw [hAA, real_inner_self_eq_norm_sq] at h1
  norm_num at h1
  have hn := norm_nonneg (ContinuousLinearMap.adjoint A (EuclideanSpace.single a (1 : ℝ)))
  nlinarith

end ContinuousLinearMap
