module

public import DifferentialGeometry.Analysis.Calculus.Multilinear
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Fiber
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.TensorProduct

@[expose] public section

noncomputable section
open Bundle Set

protected theorem HasDerivWithinAt.productFun
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {B : Type*} [TopologicalSpace B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, NormedSpace 𝕜 (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
    [FiniteDimensional 𝕜 F]
    {s q : ℕ} {x : B}
    {A : 𝕜 → Bundle.continuousMultilinearMap 𝕜 s F E x}
    {C : 𝕜 → Bundle.continuousMultilinearMap 𝕜 q F E x}
    {Adot : Bundle.continuousMultilinearMap 𝕜 s F E x}
    {Cdot : Bundle.continuousMultilinearMap 𝕜 q F E x}
    {J : Set 𝕜} {t : 𝕜}
    (hA : ∀ v : Fin s → E x, HasDerivWithinAt (fun r => A r v) (Adot v) J t)
    (hC : ∀ v : Fin q → E x, HasDerivWithinAt (fun r => C r v) (Cdot v) J t) :
    HasDerivWithinAt (fun r => Bundle.continuousMultilinearMap.productFun (A r) (C r))
      (Bundle.continuousMultilinearMap.productFun Adot (C t) +
        Bundle.continuousMultilinearMap.productFun (A t) Cdot) J t := by
  let b : Module.Basis (Fin (Module.finrank 𝕜 F)) 𝕜 (E x) :=
    (Module.finBasis 𝕜 F).map ((trivializationAt F E x).linearEquivAt 𝕜 x
      (mem_baseSet_trivializationAt F E x)).symm
  let e : Bundle.continuousMultilinearMap 𝕜 (s + q) F E x ≃L[𝕜]
      ContinuousMultilinearMap 𝕜 (fun _ : Fin (s + q) => E x) 𝕜 :=
    Bundle.continuousMultilinearMap.fiberContinuousLinearEquiv (𝕜 := 𝕜) (F := F) (E := E) (s + q) x
  have hmain : HasDerivWithinAt (fun r => e (Bundle.continuousMultilinearMap.productFun (A r) (C r)))
      (e (Bundle.continuousMultilinearMap.productFun Adot (C t) +
        Bundle.continuousMultilinearMap.productFun (A t) Cdot)) J t := by
    apply ContinuousMultilinearMap.hasDerivWithinAt_of_basis_eval b
    intro m
    change HasDerivWithinAt
      (fun r => Bundle.continuousMultilinearMap.productFun (A r) (C r) (fun i => b (m i)))
      (Bundle.continuousMultilinearMap.productFun Adot (C t) (fun i => b (m i)) +
        Bundle.continuousMultilinearMap.productFun (A t) Cdot (fun i => b (m i))) J t
    simp only [Bundle.continuousMultilinearMap.product_fun_apply]
    exact (hA (fun i => b (m (Fin.castAdd q i)))).mul
      (hC (fun i => b (m (Fin.natAdd s i))))
  convert hmain using 1
  · exact Bundle.continuousMultilinearMap.topology_eq (𝕜 := 𝕜) (F := F) (E := E) (s + q) x
  · rfl
  · rfl
