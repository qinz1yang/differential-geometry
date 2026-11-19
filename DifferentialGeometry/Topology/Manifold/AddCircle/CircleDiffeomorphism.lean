module

public import DifferentialGeometry.Topology.Manifold.AddCircle.Circle

@[expose] public section

set_option autoImplicit false

open scoped ContDiff Manifold

namespace AddCircle

@[simp] theorem diffeomorphCircle_apply_coe (t : ℝ) :
    diffeomorphCircle (t : AddCircle (1 : ℝ)) = Circle.exp (2 * Real.pi * t) := by
  change homeomorphCircle one_ne_zero (t : AddCircle (1 : ℝ)) = _
  rw [homeomorphCircle_apply, toCircle_apply_mk]
  congr 1
  ring

@[simp] theorem diffeomorphCircle_symm_apply_exp (t : ℝ) :
    diffeomorphCircle.symm (Circle.exp (2 * Real.pi * t)) = (t : AddCircle (1 : ℝ)) := by
  rw [← diffeomorphCircle_apply_coe]
  exact diffeomorphCircle.symm_apply_apply _

theorem mfderiv_circle_inv_one (v : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡 1) (𝓡 1) (fun z : Circle => z⁻¹) 1 v = -v := by
  have hΦ0 : diffeomorphCircle (0 : AddCircle (1 : ℝ)) = 1 := by
    change diffeomorphCircle ((0 : ℝ) : AddCircle (1 : ℝ)) = 1
    rw [diffeomorphCircle_apply_coe]
    simp
  have hcomp : (fun z : Circle => z⁻¹) ∘
      (fun t : ℝ => diffeomorphCircle (t : AddCircle (1 : ℝ))) =
      fun t : ℝ => diffeomorphCircle ((-t : ℝ) : AddCircle (1 : ℝ)) := by
    funext t
    rw [Function.comp_apply, diffeomorphCircle_apply_coe, diffeomorphCircle_apply_coe,
      show 2 * Real.pi * -t = -(2 * Real.pi * t) by ring, Circle.exp_neg]
  have hnegℝ : ∀ s : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ),
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) 0 s = -s := by
    intro s
    have h : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) 0
        (-ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id (0 : ℝ)).neg).hasMFDerivAt
    rw [h.mfderiv]
    rfl
  have hneg_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) 0 :=
    ((contDiff_neg (n := ∞)).contMDiff.mdifferentiable (by simp)) 0
  have hΦ_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1)
      (diffeomorphCircle : AddCircle (1 : ℝ) → Circle) 0 :=
    diffeomorphCircle.contMDiff.mdifferentiableAt (by simp)
  have hg_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1)
      (fun t : ℝ => diffeomorphCircle (t : AddCircle (1 : ℝ))) 0 :=
    (diffeomorphCircle.contMDiff.comp contMDiff_coe).mdifferentiableAt (by simp)
  have hinv_md : ∀ z : Circle, MDifferentiableAt (𝓡 1) (𝓡 1) (fun z : Circle => z⁻¹) z :=
    (contMDiff_inv (𝓡 1) ∞).mdifferentiable (by simp)
  have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1)
      (fun t : ℝ => diffeomorphCircle (t : AddCircle (1 : ℝ))) 0) := by
    have h1 : Function.Surjective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1)
        ((diffeomorphCircle : AddCircle (1 : ℝ) → Circle)) 0) := by
      rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe (Φ := diffeomorphCircle) (by simp)]
      exact (diffeomorphCircle.mfderivToContinuousLinearEquiv (by simp) 0).surjective
    have h2 : Function.Surjective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (fun t : ℝ => (t : AddCircle (1 : ℝ))) 0) := (bijective_mfderiv_coe 0).2
    have h3 : Function.Surjective ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1)
        ((diffeomorphCircle : AddCircle (1 : ℝ) → Circle)) 0).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => (t : AddCircle (1 : ℝ))) 0)) := by
      intro y
      obtain ⟨x, hx⟩ := h1 y
      obtain ⟨z, hz⟩ := h2 x
      exact ⟨z, by rw [ContinuousLinearMap.comp_apply, hz, hx]⟩
    change Function.Surjective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1)
      ((fun w : AddCircle (1 : ℝ) => diffeomorphCircle w) ∘
        (fun t : ℝ => (t : AddCircle (1 : ℝ)))) 0)
    rw [mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓡 1)
      (f := fun t : ℝ => (t : AddCircle (1 : ℝ)))
      (g := fun w : AddCircle (1 : ℝ) => diffeomorphCircle w) 0 hΦ_md
      (contMDiff_coe.mdifferentiableAt (by simp))]
    exact h3
  have key : ∀ s : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ), mfderiv (𝓡 1) (𝓡 1) (fun z : Circle => z⁻¹) 1
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => diffeomorphCircle (t : AddCircle (1 : ℝ))) 0 s)
      = -(mfderiv 𝓘(ℝ, ℝ) (𝓡 1)
        (fun t : ℝ => diffeomorphCircle (t : AddCircle (1 : ℝ))) 0 s) := by
    intro s
    rw [← mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1) (I'' := 𝓡 1)
      (f := fun t : ℝ => diffeomorphCircle (t : AddCircle (1 : ℝ)))
      (g := fun z : Circle => z⁻¹) (x := (0 : ℝ)) (y := (1 : Circle))
      (hinv_md 1) hg_md hΦ0 s]
    rw [hcomp]
    have e1 : (fun t : ℝ => diffeomorphCircle ((-t : ℝ) : AddCircle (1 : ℝ))) =
        (fun t : ℝ => diffeomorphCircle (t : AddCircle (1 : ℝ))) ∘ (fun t : ℝ => -t) := rfl
    rw [e1, mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓡 1)
      (f := fun t : ℝ => -t) (g := fun t : ℝ => diffeomorphCircle (t : AddCircle (1 : ℝ)))
      (x := (0 : ℝ)) (y := (0 : ℝ)) hg_md hneg_md (by norm_num) s, hnegℝ s, map_neg]
  obtain ⟨s, hs⟩ := hsurj v
  rw [← hs]
  exact key s

end AddCircle
