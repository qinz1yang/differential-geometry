module

public import DifferentialGeometry.Geometry.Metric.Convergence.ComparisonComposition

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric

section PartialTrans

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  {H₃ : Type*} [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H₁ A]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H₂ B]
  {C : Type*} [TopologicalSpace C] [ChartedSpace H₃ C]

@[simp]
theorem coe_partialDiffeomorphTransMixed
    (Φ : PartialDiffeomorph I₁ I₂ A B ∞) (Ψ : PartialDiffeomorph I₂ I₃ B C ∞) :
    (partialDiffeomorphTransMixed Φ Ψ : A → C) = fun y => Ψ (Φ y) := rfl

theorem source_partialDiffeomorphTransMixed
    (Φ : PartialDiffeomorph I₁ I₂ A B ∞) (Ψ : PartialDiffeomorph I₂ I₃ B C ∞) :
    (partialDiffeomorphTransMixed Φ Ψ).source = Φ.source ∩ (Φ : A → B) ⁻¹' Ψ.source := rfl

end PartialTrans

end DifferentialGeometry.Geometry.Metric
