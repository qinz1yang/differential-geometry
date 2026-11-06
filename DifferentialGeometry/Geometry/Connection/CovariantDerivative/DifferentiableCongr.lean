module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

@[expose] public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace CovariantDerivative

section VectorBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsManifold I 1 M]

theorem contMDiffCovariantDerivative_congr
    (D C : CovariantDerivative I F V)
    (hDC : ∀ (σ : (y : M) → V y) (y : M),
      MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) y → D σ y = C σ y)
    (k : WithTop ℕ∞) :
    ContMDiffCovariantDerivative D k ↔ ContMDiffCovariantDerivative C k := by
  have transfer (D C : CovariantDerivative I F V)
      (hDC : ∀ (σ : (y : M) → V y) (y : M),
        MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) y → D σ y = C σ y)
      (hD : ContMDiffCovariantDerivative D k) : ContMDiffCovariantDerivative C k := by
    constructor
    constructor
    intro σ hσ
    apply (hD.contMDiff.contMDiff hσ).congr
    intro y _
    congr 1
    exact (hDC σ y ((contMDiffOn_univ.mp hσ).mdifferentiable (by simp) y)).symm
  exact ⟨transfer D C hDC, transfer C D (fun σ y hσ => (hDC σ y hσ).symm)⟩

omit [IsManifold I 1 M] in
theorem difference_congr [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]
    (D₁ C₁ D₂ C₂ : CovariantDerivative I F V) {x : M}
    (hDC₁ : ∀ σ : (y : M) → V y,
      MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) x → D₁ σ x = C₁ σ x)
    (hDC₂ : ∀ σ : (y : M) → V y,
      MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) x → D₂ σ x = C₂ σ x) :
    D₁.difference D₂ x = C₁.difference C₂ x := by
  apply ContinuousLinearMap.ext
  intro v
  have hv := FiberBundle.mdifferentiableAt_extend (I := I) F v
  rw [← FiberBundle.extend_apply_self F v]
  change D₁.isCovariantDerivativeOnUniv.difference D₂.isCovariantDerivativeOnUniv x _ =
    C₁.isCovariantDerivativeOnUniv.difference C₂.isCovariantDerivativeOnUniv x _
  rw [IsCovariantDerivativeOn.difference_apply (hσ := hv),
    IsCovariantDerivativeOn.difference_apply (hσ := hv), hDC₁ _ hv, hDC₂ _ hv]

end VectorBundle

section TangentBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

theorem torsion_congr
    (D C : CovariantDerivative I E (TangentSpace I : M → Type _)) {x : M}
    (hDC : ∀ σ : (y : M) → TangentSpace I y,
      MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% σ) x → D σ x = C σ x) :
    D.torsion x = C.torsion x := by
  ext v w
  rw [torsion_apply_eq_extend, torsion_apply_eq_extend,
    hDC _ (FiberBundle.mdifferentiableAt_extend I E w),
    hDC _ (FiberBundle.mdifferentiableAt_extend I E v)]

end TangentBundle

section RiemannianBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I] [RiemannianBundle V]
  [IsContMDiffRiemannianBundle I 1 F V]

theorem isMetricCompatible_congr
    (D C : CovariantDerivative I F V)
    (hDC : ∀ (σ : (y : M) → V y) (y : M),
      MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) y → D σ y = C σ y) :
    D.IsMetricCompatible ↔ C.IsMetricCompatible := by
  rw [isMetricCompatible_iff, isMetricCompatible_iff]
  constructor
  · intro h x X σ τ hX hσ hτ
    dsimp only
    rw [← hDC σ x hσ, ← hDC τ x hτ]
    exact h hX hσ hτ
  · intro h x X σ τ hX hσ hτ
    dsimp only
    rw [hDC σ x hσ, hDC τ x hτ]
    exact h hX hσ hτ

end RiemannianBundle

end CovariantDerivative
