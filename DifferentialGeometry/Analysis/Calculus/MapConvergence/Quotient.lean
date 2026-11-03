module

public import DifferentialGeometry.Analysis.Calculus.MapConvergence.Algebra

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped ContDiff

namespace DifferentialGeometry
namespace CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {ι : Type*} [Fintype ι]

theorem mapCInfConvergenceOnCompacts_div_sum {U : Set E} (hU : IsOpen U)
    {f : Nat → ι → E → Real} {g : ι → E → Real}
    {δ : Real} (hδ : 0 < δ)
    (hconv : ∀ i, MapCInfConvergenceOnCompacts U (fun k => f k i) (g i))
    (hc : ∀ k i, ContDiffOn Real (∞ : WithTop ℕ∞) (f k i) U)
    (hcinf : ∀ i, ContDiffOn Real (∞ : WithTop ℕ∞) (g i) U)
    (hlow : ∀ k, ∀ z ∈ U, δ < ∑ j, f k j z)
    (hlowinf : ∀ z ∈ U, δ < ∑ j, g j z) (i : ι) :
    MapCInfConvergenceOnCompacts U
      (fun k z => f k i z / ∑ j, f k j z)
      (fun z => g i z / ∑ j, g j z) := by
  have hpi := mapCInfConvergence_pi hU hconv (fun i k => hc k i) hcinf
  set Lsum : (ι → Real) →L[Real] Real := ∑ j : ι, ContinuousLinearMap.proj j with hLsum
  have hpic : ∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (fun z (j : ι) => f k j z) U :=
    fun k => contDiffOn_pi.mpr fun j => hc k j
  have hpiinfc : ContDiffOn Real (∞ : WithTop ℕ∞) (fun z (j : ι) => g j z) U :=
    contDiffOn_pi.mpr fun j => hcinf j
  have hsum0 := mapCInfConvergence_clm hU Lsum hpi hpic hpiinfc
  have hLapp : ∀ v : ι → Real, Lsum v = ∑ j, v j := by
    intro v
    rw [hLsum, sum_apply]
    exact Finset.sum_congr rfl fun j _ => ContinuousLinearMap.proj_apply j v
  have hsum : MapCInfConvergenceOnCompacts U (fun k z => ∑ j, f k j z)
      (fun z => ∑ j, g j z) := by
    refine hsum0.congr hU (fun k z _ => ?_) (fun z _ => ?_)
    · exact (hLapp (fun j => f k j z)).symm
    · exact (hLapp (fun j => g j z)).symm
  have hsumc : ∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (fun z => ∑ j, f k j z) U :=
    fun k => ContDiffOn.sum fun j _ => hc k j
  have hsuminfc : ContDiffOn Real (∞ : WithTop ℕ∞) (fun z => ∑ j, g j z) U :=
    ContDiffOn.sum fun j _ => hcinf j
  have hinv := mapCInfConvergence_inv hU hδ hsum hsumc hsuminfc hlow hlowinf
  have hinvc : ∀ k, ContDiffOn Real (∞ : WithTop ℕ∞)
      (fun z => (∑ j, f k j z)⁻¹) U :=
    fun k => (hsumc k).inv (fun z hz => ne_of_gt (lt_trans hδ (hlow k z hz)))
  have hinvinfc : ContDiffOn Real (∞ : WithTop ℕ∞)
      (fun z => (∑ j, g j z)⁻¹) U :=
    hsuminfc.inv (fun z hz => ne_of_gt (lt_trans hδ (hlowinf z hz)))
  have hmul := mapCInfConvergence_mul hU (hconv i) hinv
    (fun k => hc k i) (hcinf i) hinvc hinvinfc
  refine hmul.congr hU (fun k z _ => ?_) (fun z _ => ?_) <;>
    simp only [div_eq_mul_inv]

end CheegerGromovCompactness
end DifferentialGeometry

end
