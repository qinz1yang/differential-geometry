/-
Authors: Jack McCarthy
Modified by: Ziyang Qin
-/
module

public import DifferentialGeometry.Geometry.TensorField.Mixed.Fiber
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Dual
public import Mathlib.LinearAlgebra.Contraction

@[expose] public section
section

open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle

noncomputable section

open Bundle TensorProduct

namespace ContinuousMultilinearMap

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
variable (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W]

noncomputable def homEquivCDualTensor :
    (V →L[𝕜] W) ≃ₗ[𝕜] ((V →L[𝕜] 𝕜) ⊗[𝕜] W) := by
  let e1 : (V →L[𝕜] W) ≃ₗ[𝕜] (V →ₗ[𝕜] W) := LinearMap.toContinuousLinearMap.symm
  let e2 : (V →ₗ[𝕜] W) ≃ₗ[𝕜] (Module.Dual 𝕜 V ⊗[𝕜] W) :=
    (dualTensorHomEquiv 𝕜 V W).symm
  let cdualEquiv : (V →L[𝕜] 𝕜) ≃ₗ[𝕜] Module.Dual 𝕜 V :=
    LinearMap.toContinuousLinearMap.symm
  let e3 : (Module.Dual 𝕜 V ⊗[𝕜] W) ≃ₗ[𝕜] ((V →L[𝕜] 𝕜) ⊗[𝕜] W) :=
    TensorProduct.congr cdualEquiv.symm (LinearEquiv.refl 𝕜 W)
  exact e1.trans (e2.trans e3)

noncomputable def multilinearHomEquivDualMultilinearTensor
    (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (r s : ℕ) :
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜]
       ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) ≃ₗ[𝕜]
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => (F →L[𝕜] 𝕜)) 𝕜 ⊗[𝕜]
       ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) :=
  haveI : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜) :=
    continuousMultilinearMap_finiteDimensional r
  haveI : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) :=
    continuousMultilinearMap_finiteDimensional s
  (homEquivCDualTensor 𝕜
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜)
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)).trans
    (TensorProduct.congr
      (dualMultilinearEquivMultilinearOfDual 𝕜 F r)
      (LinearEquiv.refl 𝕜 _))

end ContinuousMultilinearMap

namespace Bundle.continuousMultilinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {B : Type*} [TopologicalSpace B]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
variable {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
variable [TopologicalSpace (TotalSpace F E)]
variable [FiberBundle F E] [VectorBundle 𝕜 F E]

noncomputable def multilinearHomTensorEquivAt (r s : ℕ) (x : B) :
    ((ContinuousMultilinearMap 𝕜 (fun _ : Fin r => E x) 𝕜) →L[𝕜]
       ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E x) 𝕜) ≃ₗ[𝕜]
    ((ContinuousMultilinearMap 𝕜 (fun _ : Fin r => (E x →L[𝕜] 𝕜)) 𝕜) ⊗[𝕜]
       ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E x) 𝕜) := by
  haveI : FiniteDimensional 𝕜 (E x) := VectorBundle.finiteDimensional 𝕜 F E x
  haveI : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => E x) 𝕜) :=
    continuousMultilinearMap_finiteDimensional r
  haveI : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E x) 𝕜) :=
    continuousMultilinearMap_finiteDimensional s
  let e1 : ((ContinuousMultilinearMap 𝕜 (fun _ : Fin r => E x) 𝕜) →L[𝕜]
            ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E x) 𝕜) ≃ₗ[𝕜]
        ((ContinuousMultilinearMap 𝕜 (fun _ : Fin r => E x) 𝕜) →L[𝕜] 𝕜) ⊗[𝕜]
          ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E x) 𝕜 :=
    ContinuousMultilinearMap.homEquivCDualTensor 𝕜
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => E x) 𝕜)
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E x) 𝕜)
  let e2 : ((ContinuousMultilinearMap 𝕜 (fun _ : Fin r => E x) 𝕜) →L[𝕜] 𝕜) ⊗[𝕜]
            ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E x) 𝕜 ≃ₗ[𝕜]
        (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => (E x →L[𝕜] 𝕜)) 𝕜) ⊗[𝕜]
          ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E x) 𝕜 :=
    TensorProduct.congr
      (dualMultilinearLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) r x)
      (LinearEquiv.refl 𝕜 _)
  exact e1.trans e2

noncomputable def dualTensorMultilinearUntrivializeAt (r s : ℕ) (x : B) :
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => (F →L[𝕜] 𝕜)) 𝕜 ⊗[𝕜]
       ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) ≃ₗ[𝕜]
    (Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x ⊗[𝕜]
       Bundle.continuousMultilinearMap 𝕜 s F E x) :=
  TensorProduct.congr
    (continuousLinearEquivAt (𝕜 := 𝕜) (F := F →L[𝕜] 𝕜)
      (E := Bundle.dual 𝕜 E) r x).symm.toLinearEquiv
    (continuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) s x).symm.toLinearEquiv

noncomputable def multilinearHomTensorEquivAtBundle (r s : ℕ) (x : B) :
    (Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
       Bundle.continuousMultilinearMap 𝕜 s F E x) ≃ₗ[𝕜]
    ((Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x) ⊗[𝕜]
       Bundle.continuousMultilinearMap 𝕜 s F E x) :=
  ((mixedContinuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) r s x).toLinearEquiv.trans
    (ContinuousMultilinearMap.multilinearHomEquivDualMultilinearTensor 𝕜 F r s)).trans
    (dualTensorMultilinearUntrivializeAt (𝕜 := 𝕜) (F := F) (E := E) r s x)

end Bundle.continuousMultilinearMap

end
end

open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle

noncomputable section

open TensorProduct

theorem dualTensorHomEquiv_symm_naturality
    {𝕜 : Type*} [CommRing 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V] [Module.Free 𝕜 V] [Module.Finite 𝕜 V]
    {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    (φ : V ≃ₗ[𝕜] V) (ψ : W ≃ₗ[𝕜] W) (T : V →ₗ[𝕜] W) :
    (dualTensorHomEquiv 𝕜 V W).symm (ψ.toLinearMap.comp (T.comp φ.symm.toLinearMap)) =
      TensorProduct.map φ.symm.toLinearMap.dualMap ψ.toLinearMap
        ((dualTensorHomEquiv 𝕜 V W).symm T) := by
  apply (dualTensorHomEquiv 𝕜 V W).injective
  rw [LinearEquiv.apply_symm_apply]
  set t := (dualTensorHomEquiv 𝕜 V W).symm T
  rw [show T = dualTensorHomEquiv 𝕜 V W t from (LinearEquiv.apply_symm_apply _ T).symm]
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.comp_add, LinearMap.add_comp] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂]
  | tmul f w =>
    ext v
    simp only [← dualTensorHomEquivOfBasis_eq_dualTensorHomEquiv (Module.Free.chooseBasis 𝕜 V),
      dualTensorHomEquivOfBasis_apply, dualTensorHom_apply, TensorProduct.map_tmul, LinearMap.dualMap_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_smul]

namespace ContinuousMultilinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]

theorem dualMultilinearEquivMultilinearOfDual_compContinuousLinearMap (r : ℕ) (L : F →L[𝕜] F)
    (ω : ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜)
    (α : Fin r → (F →L[𝕜] 𝕜)) :
    dualMultilinearEquivMultilinearOfDual 𝕜 F r
        (ω.comp (compContinuousLinearMapL (fun _ : Fin r => L))) α =
      dualMultilinearEquivMultilinearOfDual 𝕜 F r ω (fun i => (α i).comp L) := by
  change ω (compContinuousLinearMapL (fun _ : Fin r => L)
      (tensorOfDualLinearForms 𝕜 F r α)) =
    ω (tensorOfDualLinearForms 𝕜 F r (fun i => (α i).comp L))
  congr 1

theorem dualMultilinearEquivMultilinearOfDual_compContinuousLinearMap_ext (r : ℕ) (L : F →L[𝕜] F)
    (ω : ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜) :
    dualMultilinearEquivMultilinearOfDual 𝕜 F r
        (ω.comp (compContinuousLinearMapL (fun _ : Fin r => L))) =
      compContinuousLinearMapL (fun _ : Fin r => (ContinuousLinearMap.compL 𝕜 F F 𝕜).flip L)
        (dualMultilinearEquivMultilinearOfDual 𝕜 F r ω) := by
  ext α
  rw [dualMultilinearEquivMultilinearOfDual_compContinuousLinearMap r L ω α,
    compContinuousLinearMapL_apply, compContinuousLinearMap_apply]
  rfl

theorem homEquivCDualTensor_symm_tmul
    {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (η : V →L[𝕜] 𝕜) (w : W) (v : V) :
    (homEquivCDualTensor 𝕜 V W).symm (η ⊗ₜ[𝕜] w) v = η v • w := by
  simp only [homEquivCDualTensor, LinearEquiv.symm_trans_apply,
    TensorProduct.congr_symm_tmul, LinearEquiv.refl_symm, LinearEquiv.refl_apply]
  have h_inner : (dualTensorHomEquiv 𝕜 V W
        (LinearMap.toContinuousLinearMap.symm η ⊗ₜ[𝕜] w)) v = η v • w := by
    simp only [← dualTensorHomEquivOfBasis_eq_dualTensorHomEquiv (Module.Free.chooseBasis 𝕜 V),
      dualTensorHomEquivOfBasis_apply, dualTensorHom_apply]
    rfl
  exact h_inner

private lemma multilinearHomEquivDualMultilinearTensor_naturality_tmul
    (r s : ℕ) (Φ : F ≃L[𝕜] F)
    (α : ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜)
    (β : ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) :
    multilinearHomEquivDualMultilinearTensor 𝕜 F r s
        ((compContinuousLinearMapL (fun _ : Fin s => Φ.symm.toContinuousLinearMap)).comp
          (((multilinearHomEquivDualMultilinearTensor 𝕜 F r s).symm (α ⊗ₜ[𝕜] β)).comp
            (compContinuousLinearMapL (fun _ : Fin r => Φ.toContinuousLinearMap)))) =
      TensorProduct.map
        (compContinuousLinearMapL (fun _ : Fin r =>
          (ContinuousLinearMap.compL 𝕜 F F 𝕜).flip Φ.toContinuousLinearMap)).toLinearMap
        (compContinuousLinearMapL
          (fun _ : Fin s => Φ.symm.toContinuousLinearMap)).toLinearMap (α ⊗ₜ[𝕜] β) := by
  have : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜) :=
    continuousMultilinearMap_finiteDimensional r
  have : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) :=
    continuousMultilinearMap_finiteDimensional s
  set MHE := multilinearHomEquivDualMultilinearTensor 𝕜 F r s with hMHE_def
  set η := (dualMultilinearEquivMultilinearOfDual 𝕜 F r).symm α with hη_def
  have hMHE_symm_tmul : MHE.symm (α ⊗ₜ[𝕜] β) =
      (homEquivCDualTensor 𝕜
        (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜)
        (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)).symm (η ⊗ₜ[𝕜] β) := by
    change ((homEquivCDualTensor 𝕜 _ _).trans (TensorProduct.congr
        (dualMultilinearEquivMultilinearOfDual 𝕜 F r) (LinearEquiv.refl 𝕜 _))).symm
          (α ⊗ₜ[𝕜] β) = _
    simp only [LinearEquiv.symm_trans_apply, TensorProduct.congr_symm_tmul,
      LinearEquiv.refl_symm, LinearEquiv.refl_apply]
    rfl
  rw [hMHE_symm_tmul]
  have hconj :
      (compContinuousLinearMapL (fun _ : Fin s => Φ.symm.toContinuousLinearMap)).comp
          (((homEquivCDualTensor 𝕜 _ _).symm (η ⊗ₜ[𝕜] β)).comp
            (compContinuousLinearMapL (fun _ : Fin r => Φ.toContinuousLinearMap))) =
        (homEquivCDualTensor 𝕜 _ _).symm
          ((η.comp (compContinuousLinearMapL
              (fun _ : Fin r => Φ.toContinuousLinearMap))) ⊗ₜ[𝕜]
            ((compContinuousLinearMapL
              (fun _ : Fin s => Φ.symm.toContinuousLinearMap)) β)) := by
    ext M'
    simp only [ContinuousLinearMap.comp_apply, homEquivCDualTensor_symm_tmul, map_smul]
  rw [hconj]
  have hMHE_apply_h_symm :
      MHE ((homEquivCDualTensor 𝕜 _ _).symm
          ((η.comp (compContinuousLinearMapL
              (fun _ : Fin r => Φ.toContinuousLinearMap))) ⊗ₜ[𝕜]
            ((compContinuousLinearMapL
              (fun _ : Fin s => Φ.symm.toContinuousLinearMap)) β))) =
        dualMultilinearEquivMultilinearOfDual 𝕜 F r
            (η.comp (compContinuousLinearMapL
              (fun _ : Fin r => Φ.toContinuousLinearMap))) ⊗ₜ[𝕜]
          ((compContinuousLinearMapL
            (fun _ : Fin s => Φ.symm.toContinuousLinearMap)) β) := by
    change ((homEquivCDualTensor 𝕜 _ _).trans (TensorProduct.congr
        (dualMultilinearEquivMultilinearOfDual 𝕜 F r) (LinearEquiv.refl 𝕜 _))) _ = _
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  rw [hMHE_apply_h_symm]
  rw [dualMultilinearEquivMultilinearOfDual_compContinuousLinearMap_ext r Φ.toContinuousLinearMap η]
  rw [hη_def]
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem multilinearHomEquivDualMultilinearTensor_naturality
    (r s : ℕ) (Φ : F ≃L[𝕜] F)
    (f : ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜]
         ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) :
    multilinearHomEquivDualMultilinearTensor 𝕜 F r s
        ((compContinuousLinearMapL (fun _ : Fin s => Φ.symm.toContinuousLinearMap)).comp
          (f.comp (compContinuousLinearMapL
            (fun _ : Fin r => Φ.toContinuousLinearMap)))) =
      TensorProduct.map
        (compContinuousLinearMapL (fun _ : Fin r =>
          (ContinuousLinearMap.compL 𝕜 F F 𝕜).flip Φ.toContinuousLinearMap)).toLinearMap
        (compContinuousLinearMapL
          (fun _ : Fin s => Φ.symm.toContinuousLinearMap)).toLinearMap
        (multilinearHomEquivDualMultilinearTensor 𝕜 F r s f) := by
  have : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜) :=
    continuousMultilinearMap_finiteDimensional r
  have : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) :=
    continuousMultilinearMap_finiteDimensional s
  set MHE := multilinearHomEquivDualMultilinearTensor 𝕜 F r s with hMHE_def
  set t := MHE f with ht_def
  have hf_eq : f = MHE.symm t := (LinearEquiv.symm_apply_apply _ _).symm
  suffices h : ∀ (u : ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 ⊗[𝕜]
                     ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜),
      MHE ((compContinuousLinearMapL (fun _ : Fin s => Φ.symm.toContinuousLinearMap)).comp
          ((MHE.symm u).comp (compContinuousLinearMapL
            (fun _ : Fin r => Φ.toContinuousLinearMap)))) =
        TensorProduct.map
          (compContinuousLinearMapL (fun _ : Fin r =>
            (ContinuousLinearMap.compL 𝕜 F F 𝕜).flip Φ.toContinuousLinearMap)).toLinearMap
          (compContinuousLinearMapL
            (fun _ : Fin s => Φ.symm.toContinuousLinearMap)).toLinearMap u by
    have := h t
    rw [ht_def] at this
    rw [LinearEquiv.symm_apply_apply] at this
    convert this using 2
  intro u
  induction u using TensorProduct.inductionOn with
  | add t₁ t₂ ih₁ ih₂ =>
    rw [LinearEquiv.map_add MHE.symm]
    rw [ContinuousLinearMap.add_comp]
    rw [ContinuousLinearMap.comp_add]
    rw [LinearEquiv.map_add MHE]
    rw [ih₁, ih₂]
    rw [(TensorProduct.map _ _).map_add]
  | tmul α β =>
    exact multilinearHomEquivDualMultilinearTensor_naturality_tmul r s Φ α β

end ContinuousMultilinearMap

end
