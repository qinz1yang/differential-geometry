module

public import DifferentialGeometry.Analysis.Calculus.Inverse.ContinuousLinearMapNeumann
public import DifferentialGeometry.Analysis.ODE.PhaseFlow.QuantitativeInverse

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators ContDiff Topology NNReal

namespace DifferentialGeometry.Analysis

theorem weightedSum_invVelocity_hasInvertibleFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ι : Type*} [Fintype ι] (e : OpenPartialHomeomorph (E × E) (E × E))
    (μ : ι → ℝ) (ξ : ι → E) {z : E} {η : ℝ≥0}
    (hinv : ContDiffOn ℝ ∞ (e.symm : E × E → E × E) e.target)
    (htgt : ∀ i, (z, ξ i) ∈ e.target)
    (happrox : ApproximatesLinearOn (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm : (E × E) →L[ℝ] (E × E)) e.target η)
    (hμ : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i = 1) (hη : η < 1) :
    ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun u : E => ∑ i, μ i • (e.symm (u, ξ i)).2)
        (L : E →L[ℝ] E) z := by
  classical
  let A : ι → E →L[ℝ] E := fun i =>
    fderiv ℝ (fun u : E => (e.symm (u, ξ i)).2) z
  have hInvDiff : ∀ i,
      DifferentiableAt ℝ (e.symm : E × E → E × E) (z, ξ i) := by
    intro i
    exact ((hinv (z, ξ i) (htgt i)).contDiffAt
      (e.open_target.mem_nhds (htgt i))).differentiableAt (by simp)
  have hA : ∀ i, ‖A i + ContinuousLinearMap.id ℝ E‖ ≤ (η : ℝ) := by
    intro i
    exact PhaseFlow.invVelocity_fderiv_le happrox
      (e.open_target.mem_nhds (htgt i)) (hInvDiff i)
  have hηReal : (η : ℝ) < 1 := by exact_mod_cast hη
  obtain ⟨L, hL⟩ := ContinuousLinearMap.sum_near_neg_inv
    μ A (η : ℝ) hμ hsum hA hηReal
  refine ⟨L, ?_⟩
  have hvel : ∀ i, DifferentiableAt ℝ
      (fun u : E => (e.symm (u, ξ i)).2) z := by
    intro i
    have hpair : DifferentiableAt ℝ (fun u : E => (u, ξ i)) z := by
      fun_prop
    exact ((hInvDiff i).comp z hpair).snd
  have hderiv : HasFDerivAt
      (fun u : E => ∑ i, μ i • (e.symm (u, ξ i)).2)
      (∑ i, μ i • A i) z := by
    with_unfolding_all
      exact HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        (hvel i).hasFDerivAt.const_smul (μ i)
  rw [hL]
  exact hderiv

theorem hasFDerivAt_weightedSum_invVelocity_of_diagonal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (e : OpenPartialHomeomorph (E × E) (E × E))
    (μ : ι → ℝ) {z : E}
    (hderiv : HasFDerivAt (e.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm : (E × E) →L[ℝ] (E × E)) (z, z))
    (hsum : ∑ i, μ i = 1) :
    HasFDerivAt (fun y : E => ∑ i, μ i • (e.symm (y, z)).2)
      (-ContinuousLinearMap.id ℝ E) z := by
  classical
  have heq : (fun y : E => ∑ i, μ i • (e.symm (y, z)).2) =
      fun y => (e.symm (y, z)).2 := by
    funext y
    simp only [← Finset.sum_smul, hsum, one_smul]
  rw [heq]
  have hpair : HasFDerivAt (fun y : E => (y, z))
      ((ContinuousLinearMap.id ℝ E).prod 0) z := by
    fun_prop
  have hcomp := (hderiv.comp z hpair (f := fun y : E => (y, z))).snd
  convert hcomp using 1 <;> ext v <;> simp

end DifferentialGeometry.Analysis

end
