module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

@[expose] public section

set_option autoImplicit false
noncomputable section
open Finset

namespace DifferentialGeometry.Analysis.InnerProductSpace

attribute [local instance] IsWellOrder.toHasWellFounded

variable {ι V E : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι]
  [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def gramSchmidtLift (T : V →ₗ[ℝ] E) (v : ι → V) (i : ι) : V :=
  v i - ∑ j : Finset.Iio i,
    (inner ℝ (InnerProductSpace.gramSchmidt ℝ (fun k => T (v k)) j) (T (v i)) /
      (‖InnerProductSpace.gramSchmidt ℝ (fun k => T (v k)) j‖ : ℝ) ^ 2) •
      gramSchmidtLift T v j
termination_by i
decreasing_by exact Finset.mem_Iio.mp j.2

theorem map_eq_gramSchmidt_of_gramSchmidt_recurrence
    (T : V →ₗ[ℝ] E) (v w : ι → V)
    (hw : ∀ i, w i = v i - ∑ j : Finset.Iio i,
      (inner ℝ (InnerProductSpace.gramSchmidt ℝ (fun k => T (v k)) j) (T (v i)) /
        (‖InnerProductSpace.gramSchmidt ℝ (fun k => T (v k)) j‖ : ℝ) ^ 2) • w j)
    (i : ι) :
    T (w i) = InnerProductSpace.gramSchmidt ℝ (fun k => T (v k)) i := by
  apply wellFounded_lt.induction i
  intro i ih
  rw [hw i, map_sub, map_sum]
  have h := InnerProductSpace.gramSchmidt_def'' ℝ (fun k => T (v k)) i
  rw [← Finset.sum_attach, Finset.attach_eq_univ] at h
  rw [eq_sub_of_add_eq h.symm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, ih j (Finset.mem_Iio.mp j.2)]
  rfl

theorem exists_gramSchmidt_lift (T : V →ₗ[ℝ] E) (v : ι → V) :
    ∃ w : ι → V, ∀ i,
      T (w i) = InnerProductSpace.gramSchmidt ℝ (fun k => T (v k)) i := by
  refine ⟨gramSchmidtLift T v, ?_⟩
  intro i
  exact map_eq_gramSchmidt_of_gramSchmidt_recurrence T v (gramSchmidtLift T v)
    (fun i => by rw [gramSchmidtLift]) i

end DifferentialGeometry.Analysis.InnerProductSpace

end
