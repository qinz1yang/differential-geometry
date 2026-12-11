module

public import DifferentialGeometry.Geometry.Connection.HomBundle.Basic

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection.HomBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem map_homBundleCovariantDerivativeGen_conjugate_of_parallel
    {G₁ G₂ : Type*}
    [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [FiniteDimensional ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [FiniteDimensional ℝ G₂]
    {W₁ : M → Type*} [TopologicalSpace (Bundle.TotalSpace G₁ W₁)]
    [∀ y, NormedAddCommGroup (W₁ y)] [∀ y, NormedSpace ℝ (W₁ y)]
    [FiberBundle G₁ W₁] [VectorBundle ℝ G₁ W₁] [ContMDiffVectorBundle ∞ G₁ W₁ I]
    {W₂ : M → Type*} [TopologicalSpace (Bundle.TotalSpace G₂ W₂)]
    [∀ y, NormedAddCommGroup (W₂ y)] [∀ y, NormedSpace ℝ (W₂ y)]
    [FiberBundle G₂ W₂] [VectorBundle ℝ G₂ W₂] [ContMDiffVectorBundle ∞ G₂ W₂ I]
    (D : CovariantDerivative I G₁ W₁) (C : CovariantDerivative I G₂ W₂)
    (Q : ∀ y, W₁ y ≃L[ℝ] W₂ y) (A : ∀ y, W₂ y →L[ℝ] W₂ y) (x : M)
    (hQ : MDifferentiableAt I (I.prod 𝓘(ℝ, G₁ →L[ℝ] G₂))
      (fun y => (⟨y, (Q y).toContinuousLinearMap⟩ : Bundle.TotalSpace (G₁ →L[ℝ] G₂)
        (fun z => W₁ z →L[ℝ] W₂ z))) x)
    (hQinv : MDifferentiableAt I (I.prod 𝓘(ℝ, G₂ →L[ℝ] G₁))
      (fun y => (⟨y, (Q y).symm.toContinuousLinearMap⟩ : Bundle.TotalSpace (G₂ →L[ℝ] G₁)
        (fun z => W₂ z →L[ℝ] W₁ z))) x)
    (hA : MDifferentiableAt I (I.prod 𝓘(ℝ, G₂ →L[ℝ] G₂))
      (fun y => (⟨y, A y⟩ : Bundle.TotalSpace (G₂ →L[ℝ] G₂)
        (fun z => W₂ z →L[ℝ] W₂ z))) x)
    (hp : General.homBundleCovariantDerivativeGen I M G₁ W₁ G₂ W₂ D C
      (fun y => (Q y).toContinuousLinearMap) = 0)
    (X : TangentSpace I x) :
    (Q x).toContinuousLinearMap.comp
        (General.homBundleCovariantDerivativeGen I M G₁ W₁ G₁ W₁ D D
          (fun y => (Q y).symm.toContinuousLinearMap.comp
            ((A y).comp (Q y).toContinuousLinearMap)) x X) =
      (General.homBundleCovariantDerivativeGen I M G₂ W₂ G₂ W₂ C C A x X).comp
        (Q x).toContinuousLinearMap := by
  let B := fun y => (Q y).symm.toContinuousLinearMap.comp
    ((A y).comp (Q y).toContinuousLinearMap)
  have hB := hQinv.clm_bundle_comp (hA.clm_bundle_comp hQ)
  have hl := homBundleCovariantDerivativeGen_comp D D C hB hQ X
  have hr := homBundleCovariantDerivativeGen_comp D C C hQ hA X
  have heq : (fun y => (Q y).toContinuousLinearMap.comp (B y)) =
      (fun y => (A y).comp (Q y).toContinuousLinearMap) := by
    funext y
    apply ContinuousLinearMap.ext
    intro w
    exact (Q y).apply_symm_apply (A y (Q y w))
  change General.homBundleCovariantDerivativeGen I M G₁ W₁ G₂ W₂ D C
    (fun y => (Q y).toContinuousLinearMap.comp (B y)) x X = _ at hl
  rw [hp] at hl hr
  simp only [Pi.zero_apply, zero_apply, ContinuousLinearMap.zero_comp, zero_add,
    ContinuousLinearMap.comp_zero, add_zero] at hl hr
  change (Q x).toContinuousLinearMap.comp
    (General.homBundleCovariantDerivativeGen I M G₁ W₁ G₁ W₁ D D B x X) = _
  exact hl.symm.trans
    ((congrArg (fun s => General.homBundleCovariantDerivativeGen I M G₁ W₁ G₂ W₂ D C s x X)
      heq).trans hr)

end DifferentialGeometry.Geometry.Connection.HomBundle
