module

public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2.Defs
public import DifferentialGeometry.Analysis.Integration.Lp.PiLp

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

theorem exists_timeL2_piLp_lift_norm_le
    {α X Y : Type*} [Fintype α]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : ℝ) (P : X →L[ℝ] Y)
    (b : ℝ → PiLp 2 (fun _ : α => Y)) (A : α → ℝ) (B : ℝ)
    (h : ∀ j : α, ∃ v : timeL2 X T,
      (fun t => P (v t)) =ᵐ[timeMeasure T] (fun t => b t j) ∧ ‖v‖ ≤ A j * B) :
    ∃ b₂ : timeL2 (PiLp 2 (fun _ : α => X)) T,
      (fun t => (ContinuousLinearMap.piLpMap 2 fun _ : α => P) (b₂ t)) =ᵐ[timeMeasure T] b ∧
      ‖b₂‖ ≤ (∑ j, A j) * B := by
  classical
  obtain ⟨v, hvall⟩ := Classical.axiomOfChoice h
  have hv (j : α) := (hvall j).1
  have hvnorm (j : α) := (hvall j).2
  let e₂ := Lp.piLpEquiv (𝕜 := ℝ) (X := fun _ : α => X) (timeMeasure T)
  let vpi : PiLp 2 (fun _ : α => timeL2 X T) := WithLp.toLp 2 v
  let b₂ := e₂.symm vpi
  have hb₂ : ∀ᵐ t ∂timeMeasure T, ∀ j, b₂ t j = v j t := by
    filter_upwards [Lp.piLpEquiv_symm_apply (𝕜 := ℝ) (timeMeasure T) vpi] with t ht
    intro j
    exact congrArg (fun z : PiLp 2 (fun _ : α => X) => z j) ht
  have hb₂norm : ‖b₂‖ ≤ ∑ j, ‖v j‖ := by
    change ‖e₂.symm vpi‖ ≤ _
    rw [e₂.symm.norm_map]
    have hs : vpi = ∑ j, PiLp.single 2 j (v j) := by
      apply PiLp.ext
      intro j
      simp [vpi]
    rw [hs]
    simpa only [PiLp.norm_single] using norm_sum_le Finset.univ
      (fun j : α => (PiLp.single 2 j (v j) : PiLp 2 (fun _ : α => timeL2 X T)))
  refine ⟨b₂, ?_, hb₂norm.trans ?_⟩
  · filter_upwards [hb₂, Filter.eventually_all.mpr hv] with t ht hvt
    apply PiLp.ext
    intro j
    change P (b₂ t j) = b t j
    rw [ht j]
    exact hvt j
  · calc
      ∑ j, ‖v j‖ ≤ ∑ j, A j * B := Finset.sum_le_sum (fun j _ => hvnorm j)
      _ = (∑ j, A j) * B := (Finset.sum_mul _ _ _).symm

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
