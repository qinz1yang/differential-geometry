/-
Authors: Jack McCarthy
-/
import DifferentialGeometry.Tensor.Mixed.Field
import DifferentialGeometry.Tensor.Mixed.DualFiber
import DifferentialGeometry.Tensor.Mixed.Naturality
import DifferentialGeometry.Tensor.Mixed.DualMultilinearTransition
import DifferentialGeometry.Tensor.Product.Section
import DifferentialGeometry.Tensor.Product.HomEquiv

namespace DifferentialGeometry
open DifferentialGeometry.Tensor.Mixed DifferentialGeometry.Tensor.Multilinear
    DifferentialGeometry.Tensor.Product


noncomputable section

open Bundle Set ContinuousLinearMap

open scoped Manifold Topology Bundle ContDiff BigOperators TensorProduct

section SectionTensorEquiv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
variable {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
variable {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
variable {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]


local instance (r : ℕ) : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜) :=
  continuousMultilinearMap_finiteDimensional r
local instance (s : ℕ) : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) :=
  continuousMultilinearMap_finiteDimensional s
local instance (r : ℕ) : FiniteDimensional 𝕜
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜) :=
  continuousMultilinearMap_finiteDimensional r

local instance instNormedAddCommGroupContinuousMultilinearMapFinContinuousLinearMapIdDifferentialGeometry
    (r : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜) :=
  inferInstance
local instance instNormedSpaceContinuousMultilinearMapFinContinuousLinearMapIdDifferentialGeometry
    (r : ℕ) : NormedSpace 𝕜
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜) :=
  inferInstance

local instance instNormedAddCommGroupTensorProductContinuousMultilinearMapFinContinuousLinearMapIdDifferentialGeometry
    (r s : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 ⊗[𝕜]
     ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) :=
  instNormedAddCommGroupTensor 𝕜
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜)
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
local instance instNormedSpaceTensorProductContinuousMultilinearMapFinContinuousLinearMapIdDifferentialGeometry
    (r s : ℕ) : NormedSpace 𝕜
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 ⊗[𝕜]
     ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) :=
  instNormedSpaceTensor 𝕜
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜)
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)

local instance instDTTop (r s : ℕ) (x : B) :
    TopologicalSpace (Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x ⊗[𝕜]
                      Bundle.continuousMultilinearMap 𝕜 s F E x) :=
  Bundle.TensorProduct.tensorFiberTopology (𝕜:=𝕜) (B:=B)
    (F₁:=ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜)
    (F₂:=ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
    (E₁ := fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x)
    (E₂ := fun x => Bundle.continuousMultilinearMap 𝕜 s F E x) x

local instance instDTAddCommGroup (r s : ℕ) (x : B) :
    AddCommGroup (Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x ⊗[𝕜]
                  Bundle.continuousMultilinearMap 𝕜 s F E x) :=
  Module.addCommMonoidToAddCommGroup 𝕜

local instance instDTTotalTop (r s : ℕ) :
    TopologicalSpace (TotalSpace
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 ⊗[𝕜]
       ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
      (fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x ⊗[𝕜]
                Bundle.continuousMultilinearMap 𝕜 s F E x)) :=
  Bundle.TensorProduct.tensorTotalSpaceTop (𝕜:=𝕜) (B:=B)
    (F₁:=ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜)
    (F₂:=ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
    (E₁ := fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x)
    (E₂ := fun x => Bundle.continuousMultilinearMap 𝕜 s F E x)

local instance instDTFB (r s : ℕ) :
    FiberBundle
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 ⊗[𝕜]
       ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
      (fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x ⊗[𝕜]
                Bundle.continuousMultilinearMap 𝕜 s F E x) :=
  Bundle.TensorProduct.fiberBundle (𝕜:=𝕜) (B:=B)
    (F₁:=ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜)
    (F₂:=ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
    (E₁ := fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x)
    (E₂ := fun x => Bundle.continuousMultilinearMap 𝕜 s F E x)

local instance instDTVB (r s : ℕ) :
    VectorBundle 𝕜
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 ⊗[𝕜]
       ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
      (fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x ⊗[𝕜]
                Bundle.continuousMultilinearMap 𝕜 s F E x) :=
  Bundle.TensorProduct.vectorBundle (𝕜:=𝕜) (B:=B)
    (F₁:=ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜)
    (F₂:=ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
    (E₁ := fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x)
    (E₂ := fun x => Bundle.continuousMultilinearMap 𝕜 s F E x)

variable (n : WithTop ℕ∞) [ContMDiffVectorBundle n F E IB]

local instance instDTCMDVB (r s : ℕ) :
    ContMDiffVectorBundle n
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 ⊗[𝕜]
       ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
      (fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x ⊗[𝕜]
                Bundle.continuousMultilinearMap 𝕜 s F E x) IB :=
  (Bundle.TensorProduct.vectorPrebundle (𝕜:=𝕜) (B:=B)
    (F₁:=ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜)
    (F₂:=ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
    (E₁ := fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x)
    (E₂ := fun x => Bundle.continuousMultilinearMap 𝕜 s F E x)).contMDiffVectorBundle IB

abbrev DualTensorMultilinearSection (r s : ℕ) :=
  ContMDiffSection IB
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 ⊗[𝕜]
     ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) n
    (fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x ⊗[𝕜]
              Bundle.continuousMultilinearMap 𝕜 s F E x)

noncomputable def modelMixedToTensorCLM
    (𝕜 : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (r s : ℕ) :
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜]
     ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) →L[𝕜]
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 ⊗[𝕜]
     ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) :=
  letI : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜) :=
    continuousMultilinearMap_finiteDimensional r
  letI : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) :=
    continuousMultilinearMap_finiteDimensional s
  letI : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜) :=
    continuousMultilinearMap_finiteDimensional (F := F →L[𝕜] 𝕜) r
  let e1 := ContinuousMultilinearMap.homEquivCDualTensor 𝕜
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜)
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
  let e2 := TensorProduct.congr
    (ContinuousMultilinearMap.dualMultilinearEquivMultilinearOfDual 𝕜 F r)
    (LinearEquiv.refl 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜))
  (e1.trans e2).toContinuousLinearMap

noncomputable def modelTensorToMixedCLM
    (𝕜 : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (r s : ℕ) :
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 ⊗[𝕜]
     ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) →L[𝕜]
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜]
     ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) :=
  letI : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜) :=
    continuousMultilinearMap_finiteDimensional r
  letI : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) :=
    continuousMultilinearMap_finiteDimensional s
  letI : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜) :=
    continuousMultilinearMap_finiteDimensional (F := F →L[𝕜] 𝕜) r
  let e1 := ContinuousMultilinearMap.homEquivCDualTensor 𝕜
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜)
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
  let e2 := TensorProduct.congr
    (ContinuousMultilinearMap.dualMultilinearEquivMultilinearOfDual 𝕜 F r)
    (LinearEquiv.refl 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜))
  (e1.trans e2).symm.toContinuousLinearMap

omit [CompleteSpace 𝕜] in
private theorem multilinearTrivTransition {s : ℕ} (x₀ x : B)
    (hx : x ∈ (trivializationAt F E x₀).baseSet)
    (Φ : F ≃L[𝕜] F)
    (hΦ : Φ =
      ((trivializationAt F E x).continuousLinearEquivAt 𝕜 x
        (mem_baseSet_trivializationAt F E x)).symm.trans
        ((trivializationAt F E x₀).continuousLinearEquivAt 𝕜 x hx)) :
    (((trivializationAt
            (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
            (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x)
            x₀).continuousLinearMapAt 𝕜 x).toLinearMap ∘ₗ
        (Bundle.continuousMultilinearMap.continuousLinearEquivAt
          (𝕜 := 𝕜) (F := F) (E := E) s x).symm.toLinearEquiv.toLinearMap) =
      (ContinuousMultilinearMap.compContinuousLinearMapL
        (𝕜 := 𝕜) (E := fun _ : Fin s => F) (E₁ := fun _ : Fin s => F) (F := 𝕜)
        (fun _ => Φ.symm.toContinuousLinearMap)).toLinearMap := by
  apply LinearMap.ext
  intro M
  apply ContinuousMultilinearMap.ext
  intro v
  have hx_ms : x ∈ (trivializationAt
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
      (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x) x₀).baseSet := hx
  change ((trivializationAt
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
      (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x)
      x₀).linearMapAt 𝕜 x
      ((Bundle.continuousMultilinearMap.continuousLinearEquivAt
        (𝕜 := 𝕜) (F := F) (E := E) s x).symm M)) v = _
  rw [Trivialization.coe_linearMapAt_of_mem _ hx_ms]
  change M (fun i => (trivializationAt F E x).continuousLinearMapAt 𝕜 x
      ((trivializationAt F E x₀).symmL 𝕜 x (v i))) =
    M (fun i => Φ.symm (v i))
  congr 1
  funext i
  rw [hΦ]
  simp only [ContinuousLinearEquiv.symm_trans_apply,
    ContinuousLinearEquiv.symm_symm,
    Trivialization.coe_continuousLinearEquivAt_eq _
      (mem_baseSet_trivializationAt F E x)]
  rw [Trivialization.symm_continuousLinearEquivAt_eq _ hx]

omit [CompleteSpace 𝕜] in
private theorem multilinearSymmTrivTransition {r : ℕ} (x₀ x : B)
    (hx : x ∈ (trivializationAt F E x₀).baseSet)
    (Φ : F ≃L[𝕜] F)
    (hΦ_def : Φ =
      ((trivializationAt F E x).continuousLinearEquivAt 𝕜 x
        (mem_baseSet_trivializationAt F E x)).symm.trans
        ((trivializationAt F E x₀).continuousLinearEquivAt 𝕜 x hx))
    (M : ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜) :
    (trivializationAt
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜)
    (fun x => Bundle.continuousMultilinearMap 𝕜 r F E x)
    x₀).symmL 𝕜 x M =
  (Bundle.continuousMultilinearMap.continuousLinearEquivAt
    (𝕜 := 𝕜) (F := F) (E := E) r x).symm
    ((ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin r => Φ.toContinuousLinearMap)) M) := by
  rw [Bundle.continuousMultilinearMap.triv_symmL_eq_compContinuousLinearMap
    (𝕜 := 𝕜) (F := F) (E := E) x₀ x hx]
  apply ContinuousMultilinearMap.ext
  intro w
  change M (fun i => (trivializationAt F E x₀).continuousLinearMapAt 𝕜 x (w i)) =
    M (fun i => Φ ((trivializationAt F E x).continuousLinearMapAt 𝕜 x (w i)))
  congr 1
  funext i
  rw [hΦ_def]
  simp only [ContinuousLinearEquiv.trans_apply,
    Trivialization.coe_continuousLinearEquivAt_eq _ hx]
  congr 1
  rw [← Trivialization.coe_continuousLinearEquivAt_eq _
    (mem_baseSet_trivializationAt F E x)]
  exact (((trivializationAt F E x).continuousLinearEquivAt 𝕜 x
    (mem_baseSet_trivializationAt F E x)).symm_apply_apply (w i)).symm

private theorem dualTensorTrivializationAt_eq {r s : ℕ} (x₀ : B) :
    (trivializationAt
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 ⊗[𝕜]
        ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
      (fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜)
        (Bundle.dual 𝕜 E) x ⊗[𝕜]
        Bundle.continuousMultilinearMap 𝕜 s F E x) x₀) =
      ((trivializationAt
        (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜)
        (fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜)
          (Bundle.dual 𝕜 E) x) x₀).tensorProduct
        (𝕜 := 𝕜)
        (trivializationAt
          (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
          (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x) x₀)) :=
  Bundle.TensorProduct.tensorProduct_trivializationAt x₀

private theorem dualTensorTrivApply {r s : ℕ} (x₀ x : B)
    (T : Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜)
        (Bundle.dual 𝕜 E) x ⊗[𝕜]
      Bundle.continuousMultilinearMap 𝕜 s F E x) :
    (trivializationAt
        (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 ⊗[𝕜]
          ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
        (fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜)
          (Bundle.dual 𝕜 E) x ⊗[𝕜]
          Bundle.continuousMultilinearMap 𝕜 s F E x) x₀
        ⟨x, T⟩).2 =
      TensorProduct.map
        ((trivializationAt
          (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜)
          (fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜)
            (Bundle.dual 𝕜 E) x) x₀).continuousLinearMapAt 𝕜 x).toLinearMap
        ((trivializationAt
          (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
          (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x)
          x₀).continuousLinearMapAt 𝕜 x).toLinearMap
        T := by
  rw [dualTensorTrivializationAt_eq]
  rw [Trivialization.tensorProduct_apply]

private theorem dualTensorMultilinearTrivTransition {r s : ℕ} (x₀ x : B)
    (hx : x ∈ (trivializationAt F E x₀).baseSet)
    (Φ : F ≃L[𝕜] F)
    (hΦ : Φ =
      ((trivializationAt F E x).continuousLinearEquivAt 𝕜 x
        (mem_baseSet_trivializationAt F E x)).symm.trans
        ((trivializationAt F E x₀).continuousLinearEquivAt 𝕜 x hx))
    (u : ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 ⊗[𝕜]
      ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) :
    (trivializationAt
        (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 ⊗[𝕜]
          ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
        (fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜)
          (Bundle.dual 𝕜 E) x ⊗[𝕜]
          Bundle.continuousMultilinearMap 𝕜 s F E x) x₀
        ⟨x, (Bundle.continuousMultilinearMap.dualTensorMultilinearUntrivializeAt
          (𝕜 := 𝕜) (F := F) (E := E) r s x) u⟩).2 =
      TensorProduct.map
        (ContinuousMultilinearMap.compContinuousLinearMapL
          (𝕜 := 𝕜) (E := fun _ : Fin r => F →L[𝕜] 𝕜)
          (E₁ := fun _ : Fin r => F →L[𝕜] 𝕜) (F := 𝕜)
          (fun _ => (ContinuousLinearMap.compL 𝕜 F F 𝕜).flip
            Φ.toContinuousLinearMap)).toLinearMap
        (ContinuousMultilinearMap.compContinuousLinearMapL
          (𝕜 := 𝕜) (E := fun _ : Fin s => F) (E₁ := fun _ : Fin s => F) (F := 𝕜)
          (fun _ => Φ.symm.toContinuousLinearMap)).toLinearMap
        u := by
  rw [dualTensorTrivApply]
  rw [show
      (Bundle.continuousMultilinearMap.dualTensorMultilinearUntrivializeAt
        (𝕜 := 𝕜) (F := F) (E := E) r s x) u =
        TensorProduct.map
          (Bundle.continuousMultilinearMap.continuousLinearEquivAt
            (𝕜 := 𝕜) (F := F →L[𝕜] 𝕜) (E := Bundle.dual 𝕜 E)
            r x).symm.toLinearEquiv.toLinearMap
          (Bundle.continuousMultilinearMap.continuousLinearEquivAt
            (𝕜 := 𝕜) (F := F) (E := E) s x).symm.toLinearEquiv.toLinearMap
          u from rfl]
  simp only [TensorProduct.map_map]
  have h_r := dualMultilinearTrivTransition (r := r) x₀ x hx Φ hΦ
  have h_s := multilinearTrivTransition (s := s) x₀ x hx Φ hΦ
  rw [h_r, h_s]

private theorem mixedToTensorTrivTransition {r s : ℕ} (x₀ x : B)
    (hx : x ∈ (trivializationAt F E x₀).baseSet)
    (T : Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
      Bundle.continuousMultilinearMap 𝕜 s F E x)
    (Φ : F ≃L[𝕜] F)
    (hΦ : Φ =
      ((trivializationAt F E x).continuousLinearEquivAt 𝕜 x
        (mem_baseSet_trivializationAt F E x)).symm.trans
        ((trivializationAt F E x₀).continuousLinearEquivAt 𝕜 x hx)) :
    (trivializationAt
        (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 ⊗[𝕜]
         ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
        (fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜)
          (Bundle.dual 𝕜 E) x ⊗[𝕜]
          Bundle.continuousMultilinearMap 𝕜 s F E x) x₀
        ⟨x, (Bundle.continuousMultilinearMap.multilinearHomTensorEquivAtBundle
          (𝕜 := 𝕜) (F := F) (E := E) r s x) T⟩).2 =
      TensorProduct.map
        (ContinuousMultilinearMap.compContinuousLinearMapL
          (𝕜 := 𝕜) (E := fun _ : Fin r => F →L[𝕜] 𝕜)
          (E₁ := fun _ : Fin r => F →L[𝕜] 𝕜) (F := 𝕜)
          (fun _ => (ContinuousLinearMap.compL 𝕜 F F 𝕜).flip
            Φ.toContinuousLinearMap)).toLinearMap
        (ContinuousMultilinearMap.compContinuousLinearMapL
          (𝕜 := 𝕜) (E := fun _ : Fin s => F) (E₁ := fun _ : Fin s => F) (F := 𝕜)
          (fun _ => Φ.symm.toContinuousLinearMap)).toLinearMap
        ((ContinuousMultilinearMap.multilinearHomEquivDualMultilinearTensor
          𝕜 F r s)
          ((Bundle.continuousMultilinearMap.mixedContinuousLinearEquivAt
            (𝕜 := 𝕜) (F := F) (E := E) r s x) T)) := by
  set u := (ContinuousMultilinearMap.multilinearHomEquivDualMultilinearTensor
    𝕜 F r s)
    ((Bundle.continuousMultilinearMap.mixedContinuousLinearEquivAt
      (𝕜 := 𝕜) (F := F) (E := E) r s x) T) with hu_def
  have hf_eq :
      (Bundle.continuousMultilinearMap.multilinearHomTensorEquivAtBundle
        (𝕜 := 𝕜) (F := F) (E := E) r s x) T =
        (Bundle.continuousMultilinearMap.dualTensorMultilinearUntrivializeAt
          (𝕜 := 𝕜) (F := F) (E := E) r s x) u := by
    unfold Bundle.continuousMultilinearMap.multilinearHomTensorEquivAtBundle
    simp only [LinearEquiv.trans_apply, hu_def,
      ContinuousLinearEquiv.coe_toLinearEquiv]
  rw [hf_eq]
  exact dualTensorMultilinearTrivTransition x₀ x hx Φ hΦ u

theorem mixedToTensor_triv_eq_bundle {r s : ℕ} (x₀ x : B)
    (hx : x ∈ (trivializationAt F E x₀).baseSet)
    (T : Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
         Bundle.continuousMultilinearMap 𝕜 s F E x) :
    (trivializationAt
        (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 ⊗[𝕜]
         ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
        (fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x ⊗[𝕜]
                  Bundle.continuousMultilinearMap 𝕜 s F E x) x₀
        ⟨x, (Bundle.continuousMultilinearMap.multilinearHomTensorEquivAtBundle
              (𝕜 := 𝕜) (F := F) (E := E) r s x) T⟩).2 =
    modelMixedToTensorCLM 𝕜 F r s
      ((trivializationAt
        (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜]
         ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
        (fun x => Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
                  Bundle.continuousMultilinearMap 𝕜 s F E x) x₀
        ⟨x, T⟩).2) := by
  set Φ : F ≃L[𝕜] F :=
    ((trivializationAt F E x).continuousLinearEquivAt 𝕜 x
      (mem_baseSet_trivializationAt F E x)).symm.trans
      ((trivializationAt F E x₀).continuousLinearEquivAt 𝕜 x hx) with hΦ_def
  have hLHS := mixedToTensorTrivTransition x₀ x hx T Φ hΦ_def
  have hRHS : (trivializationAt
        (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜]
         ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
        (fun x => Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
                  Bundle.continuousMultilinearMap 𝕜 s F E x) x₀
        ⟨x, T⟩).2 =
      (ContinuousMultilinearMap.compContinuousLinearMapL
        (𝕜 := 𝕜) (E := fun _ : Fin s => F) (E₁ := fun _ : Fin s => F) (F := 𝕜)
        (fun _ => Φ.symm.toContinuousLinearMap)).comp
        (((Bundle.continuousMultilinearMap.mixedContinuousLinearEquivAt
            (𝕜 := 𝕜) (F := F) (E := E) r s x) T).comp
          (ContinuousMultilinearMap.compContinuousLinearMapL
            (𝕜 := 𝕜) (E := fun _ : Fin r => F) (E₁ := fun _ : Fin r => F) (F := 𝕜)
            (fun _ => Φ.toContinuousLinearMap))) := by
    change ((trivializationAt (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
            (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x) x₀).continuousLinearMapAt 𝕜 x).comp
          (T.comp ((trivializationAt (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜)
            (fun x => Bundle.continuousMultilinearMap 𝕜 r F E x) x₀).symmL 𝕜 x)) = _
    apply ContinuousLinearMap.ext
    intro M
    have h_input := multilinearSymmTrivTransition x₀ x hx Φ hΦ_def M
    let N : Bundle.continuousMultilinearMap 𝕜 s F E x :=
      T ((trivializationAt
        (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜)
        (fun x => Bundle.continuousMultilinearMap 𝕜 r F E x)
        x₀).symmL 𝕜 x M)
    have h_output := congrArg
      (fun f : ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜 →ₗ[𝕜]
          ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜 =>
        f ((Bundle.continuousMultilinearMap.continuousLinearEquivAt
          (𝕜 := 𝕜) (F := F) (E := E) s x) N))
      (multilinearTrivTransition (s := s) x₀ x hx Φ hΦ_def)
    change (trivializationAt
        (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
        (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x)
        x₀).continuousLinearMapAt 𝕜 x
        ((Bundle.continuousMultilinearMap.continuousLinearEquivAt
          (𝕜 := 𝕜) (F := F) (E := E) s x).symm
          ((Bundle.continuousMultilinearMap.continuousLinearEquivAt
            (𝕜 := 𝕜) (F := F) (E := E) s x) N)) = _ at h_output
    rw [ContinuousLinearEquiv.symm_apply_apply] at h_output
    change (trivializationAt
        (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
        (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x)
        x₀).continuousLinearMapAt 𝕜 x N =
      (ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin s => Φ.symm.toContinuousLinearMap))
        ((Bundle.continuousMultilinearMap.continuousLinearEquivAt
          (𝕜 := 𝕜) (F := F) (E := E) s x)
          (T ((Bundle.continuousMultilinearMap.continuousLinearEquivAt
            (𝕜 := 𝕜) (F := F) (E := E) r x).symm
            ((ContinuousMultilinearMap.compContinuousLinearMapL
              (fun _ : Fin r => Φ.toContinuousLinearMap)) M))))
    rw [← h_input]
    exact h_output
  rw [hLHS, hRHS]
  exact (ContinuousMultilinearMap.multilinearHomEquivDualMultilinearTensor_naturality
    r s Φ ((Bundle.continuousMultilinearMap.mixedContinuousLinearEquivAt
      (𝕜 := 𝕜) (F := F) (E := E) r s x) T)).symm

theorem tensorToMixed_triv_eq_bundle {r s : ℕ} (x₀ x : B)
    (hx : x ∈ (trivializationAt F E x₀).baseSet)
    (T : Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x ⊗[𝕜]
         Bundle.continuousMultilinearMap 𝕜 s F E x) :
    (trivializationAt
        (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜]
         ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
        (fun x => Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
                  Bundle.continuousMultilinearMap 𝕜 s F E x) x₀
        ⟨x, (Bundle.continuousMultilinearMap.multilinearHomTensorEquivAtBundle
              (𝕜 := 𝕜) (F := F) (E := E) r s x).symm T⟩).2 =
    modelTensorToMixedCLM 𝕜 F r s
      ((trivializationAt
        (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 ⊗[𝕜]
         ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
        (fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x ⊗[𝕜]
                  Bundle.continuousMultilinearMap 𝕜 s F E x) x₀
        ⟨x, T⟩).2) := by
  have hfwd := mixedToTensor_triv_eq_bundle x₀ x hx
    ((Bundle.continuousMultilinearMap.multilinearHomTensorEquivAtBundle
      (𝕜 := 𝕜) (F := F) (E := E) r s x).symm T)
  rw [LinearEquiv.apply_symm_apply] at hfwd
  rw [hfwd]
  exact (LinearEquiv.symm_apply_apply _ _).symm

omit [ContMDiffVectorBundle n F E IB] in
theorem multilinearHomTensorEquivAt_bundle_smooth {r s : ℕ} :
    ContMDiff
      (IB.prod 𝓘(𝕜,
        ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜]
        ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜))
      (IB.prod 𝓘(𝕜,
        ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 ⊗[𝕜]
        ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜))
      n
      (fun p : TotalSpace
          (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜]
           ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
          (fun x => Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
                    Bundle.continuousMultilinearMap 𝕜 s F E x) =>
        (⟨p.1, (Bundle.continuousMultilinearMap.multilinearHomTensorEquivAtBundle
                  (𝕜 := 𝕜) (F := F) (E := E) r s p.1) p.2⟩ :
          TotalSpace
            (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 ⊗[𝕜]
             ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
            (fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x ⊗[𝕜]
                      Bundle.continuousMultilinearMap 𝕜 s F E x))) := by
  intro p₀
  rw [contMDiffAt_totalSpace]
  refine ⟨?_, ?_⟩
  · exact (contMDiff_proj
      (fun x => Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
                Bundle.continuousMultilinearMap 𝕜 s F E x)).contMDiffAt
  · have h_fiber : ContMDiffAt
        (IB.prod 𝓘(𝕜,
          ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜]
          ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜))
        𝓘(𝕜,
          ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜]
          ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) n
        (fun p => (trivializationAt
          (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜]
           ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
          (fun x => Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
                    Bundle.continuousMultilinearMap 𝕜 s F E x) p₀.proj p).2)
        p₀ :=
      (contMDiffAt_totalSpace.mp contMDiffAt_id).2
    refine ((contMDiffAt_const
      (c := modelMixedToTensorCLM 𝕜 F r s)).clm_apply
        h_fiber).congr_of_eventuallyEq ?_
    filter_upwards [
      ((trivializationAt F E p₀.proj).open_baseSet.preimage
        (FiberBundle.continuous_proj _ _)).mem_nhds
        (mem_baseSet_trivializationAt F E p₀.proj)
    ] with p hp
    exact mixedToTensor_triv_eq_bundle p₀.proj p.proj hp p.snd

omit [ContMDiffVectorBundle n F E IB] in
theorem multilinearHomTensorEquivAt_bundle_symm_smooth {r s : ℕ} :
    ContMDiff
      (IB.prod 𝓘(𝕜,
        ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 ⊗[𝕜]
        ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜))
      (IB.prod 𝓘(𝕜,
        ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜]
        ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜))
      n
      (fun p : TotalSpace
          (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 ⊗[𝕜]
           ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
          (fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x ⊗[𝕜]
                    Bundle.continuousMultilinearMap 𝕜 s F E x) =>
        (⟨p.1, (Bundle.continuousMultilinearMap.multilinearHomTensorEquivAtBundle
                  (𝕜 := 𝕜) (F := F) (E := E) r s p.1).symm p.2⟩ :
          TotalSpace
            (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜]
             ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
            (fun x => Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
                      Bundle.continuousMultilinearMap 𝕜 s F E x))) := by
  intro p₀
  rw [contMDiffAt_totalSpace]
  refine ⟨?_, ?_⟩
  · exact (contMDiff_proj
      (fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x ⊗[𝕜]
                Bundle.continuousMultilinearMap 𝕜 s F E x)).contMDiffAt
  · have h_fiber : ContMDiffAt
        (IB.prod 𝓘(𝕜,
          ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 ⊗[𝕜]
          ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜))
        𝓘(𝕜,
          ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 ⊗[𝕜]
          ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) n
        (fun p => (trivializationAt
          (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 ⊗[𝕜]
           ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
          (fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x ⊗[𝕜]
                    Bundle.continuousMultilinearMap 𝕜 s F E x) p₀.proj p).2)
        p₀ :=
      (contMDiffAt_totalSpace.mp contMDiffAt_id).2
    refine ((contMDiffAt_const
      (c := modelTensorToMixedCLM 𝕜 F r s)).clm_apply
        h_fiber).congr_of_eventuallyEq ?_
    filter_upwards [
      ((trivializationAt F E p₀.proj).open_baseSet.preimage
        (FiberBundle.continuous_proj _ _)).mem_nhds
        (mem_baseSet_trivializationAt F E p₀.proj)
    ] with p hp
    exact tensorToMixed_triv_eq_bundle p₀.proj p.proj hp p.snd

noncomputable def mixedBundleTensorBundleEquiv {r s : ℕ} :
    ContMDiffVectorBundleEquiv 𝕜 IB n
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜]
       ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
      (fun x => Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
                Bundle.continuousMultilinearMap 𝕜 s F E x)
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 ⊗[𝕜]
       ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
      (fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x ⊗[𝕜]
                Bundle.continuousMultilinearMap 𝕜 s F E x) :=
  ContMDiffVectorBundleEquiv.ofFiberwiseLinearEquiv
    (fun x => Bundle.continuousMultilinearMap.multilinearHomTensorEquivAtBundle
                (𝕜 := 𝕜) (F := F) (E := E) r s x)
    (multilinearHomTensorEquivAt_bundle_smooth n)
    (multilinearHomTensorEquivAt_bundle_symm_smooth n)

noncomputable def mixedSectionToTensorBundleSection {r s : ℕ}
    (T : MixedSection 𝕜 F IB E n r s) :
    DualTensorMultilinearSection (𝕜 := 𝕜) (F := F) (IB := IB) (E := E) (n := n) r s :=
  ⟨fun x => (Bundle.continuousMultilinearMap.multilinearHomTensorEquivAtBundle
              (𝕜 := 𝕜) (F := F) (E := E) r s x) (T x),
   ((multilinearHomTensorEquivAt_bundle_smooth n).comp T.contMDiff).congr fun _ => rfl⟩

noncomputable def tensorBundleSectionToMixedSection {r s : ℕ}
    (W : DualTensorMultilinearSection (𝕜 := 𝕜) (F := F) (IB := IB) (E := E) (n := n) r s) :
    MixedSection 𝕜 F IB E n r s :=
  ⟨fun x => (Bundle.continuousMultilinearMap.multilinearHomTensorEquivAtBundle
              (𝕜 := 𝕜) (F := F) (E := E) r s x).symm (W x),
   ((multilinearHomTensorEquivAt_bundle_symm_smooth n).comp W.contMDiff).congr fun _ => rfl⟩

omit [ContMDiffVectorBundle n F E IB] in
@[simp]
theorem tensorBundleSectionToMixedSection_mixedSectionToTensorBundleSection {r s : ℕ}
    (T : MixedSection 𝕜 F IB E n r s) :
    tensorBundleSectionToMixedSection n (mixedSectionToTensorBundleSection n T) = T := by
  apply ContMDiffSection.ext; intro x
  exact LinearEquiv.symm_apply_apply _ _

omit [ContMDiffVectorBundle n F E IB] in
@[simp]
theorem mixedSectionToTensorBundleSection_tensorBundleSectionToMixedSection {r s : ℕ}
    (W : DualTensorMultilinearSection (𝕜 := 𝕜) (F := F) (IB := IB) (E := E) (n := n) r s) :
    mixedSectionToTensorBundleSection n (tensorBundleSectionToMixedSection n W) = W := by
  apply ContMDiffSection.ext; intro x
  exact LinearEquiv.apply_symm_apply _ _

omit [ContMDiffVectorBundle n F E IB] in
theorem mixedSectionToTensorBundleSection_add {r s : ℕ}
    (T₁ T₂ : MixedSection 𝕜 F IB E n r s) :
    mixedSectionToTensorBundleSection n (T₁ + T₂) =
    mixedSectionToTensorBundleSection n T₁ + mixedSectionToTensorBundleSection n T₂ := by
  apply ContMDiffSection.ext; intro x
  exact (Bundle.continuousMultilinearMap.multilinearHomTensorEquivAtBundle
    (𝕜 := 𝕜) (F := F) (E := E) r s x).map_add (T₁ x) (T₂ x)

omit [ContMDiffVectorBundle n F E IB] in
theorem mixedSectionToTensorBundleSection_smul {r s : ℕ}
    (φ : C^n⟮IB, B; 𝕜⟯) (T : MixedSection 𝕜 F IB E n r s) :
    mixedSectionToTensorBundleSection n (φ • T) =
    φ • mixedSectionToTensorBundleSection n T := by
  apply ContMDiffSection.ext; intro x
  exact (Bundle.continuousMultilinearMap.multilinearHomTensorEquivAtBundle
    (𝕜 := 𝕜) (F := F) (E := E) r s x).map_smul (φ x) (T x)

noncomputable def mixedBundleTensorBundleSectionEquiv {r s : ℕ} :
    MixedSection 𝕜 F IB E n r s ≃ₗ[C^n⟮IB, B; 𝕜⟯]
    DualTensorMultilinearSection (𝕜 := 𝕜) (F := F) (IB := IB) (E := E) (n := n) r s where
  toFun := mixedSectionToTensorBundleSection n
  invFun := tensorBundleSectionToMixedSection n
  left_inv := tensorBundleSectionToMixedSection_mixedSectionToTensorBundleSection n
  right_inv := mixedSectionToTensorBundleSection_tensorBundleSectionToMixedSection n
  map_add' := mixedSectionToTensorBundleSection_add n
  map_smul' := mixedSectionToTensorBundleSection_smul n

end SectionTensorEquiv

end
end DifferentialGeometry
