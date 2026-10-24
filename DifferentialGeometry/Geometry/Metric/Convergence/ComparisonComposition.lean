import DifferentialGeometry.Geometry.Neck.Spatial

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

section TensorAlgebra

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

end TensorAlgebra

section Restriction

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
  [T2Space M] [SigmaCompactSpace M]

end Restriction

section Composition

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold I3 ∞ P]
  [T2Space P] [SigmaCompactSpace P]
  {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
  [T2Space M] [SigmaCompactSpace M]

end Composition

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

def partialDiffeomorphTransMixed
    (Φ : PartialDiffeomorph I₁ I₂ A B ∞) (Ψ : PartialDiffeomorph I₂ I₃ B C ∞) :
    PartialDiffeomorph I₁ I₃ A C ∞ where
  toPartialEquiv := Φ.toPartialEquiv.trans Ψ.toPartialEquiv
  open_source := by
    have hsrc : (Φ.toPartialEquiv.trans Ψ.toPartialEquiv).source
        = Φ.source ∩ (Φ : A → B) ⁻¹' Ψ.source := rfl
    rw [hsrc]
    exact Φ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage Φ.open_source Ψ.open_source
  open_target := by
    have htgt : (Φ.toPartialEquiv.trans Ψ.toPartialEquiv).target
        = Ψ.target ∩ (Ψ.symm : C → B) ⁻¹' Φ.target := by
      rw [PartialEquiv.trans_target]
      rfl
    rw [htgt]
    exact Ψ.symm.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage Ψ.open_target
      Φ.open_target
  contMDiffOn_toFun := by
    have hsrc : (Φ.toPartialEquiv.trans Ψ.toPartialEquiv).source
        = Φ.source ∩ (Φ : A → B) ⁻¹' Ψ.source := rfl
    rw [hsrc]
    exact Ψ.contMDiffOn_toFun.comp (Φ.contMDiffOn_toFun.mono Set.inter_subset_left)
      (fun y hy => hy.2)
  contMDiffOn_invFun := by
    have htgt : (Φ.toPartialEquiv.trans Ψ.toPartialEquiv).target
        = Ψ.target ∩ (Ψ.symm : C → B) ⁻¹' Φ.target := by
      rw [PartialEquiv.trans_target]
      rfl
    rw [htgt]
    exact Φ.symm.contMDiffOn_toFun.comp (Ψ.symm.contMDiffOn_toFun.mono Set.inter_subset_left)
      (fun y hy => hy.2)

end PartialTrans

section NeckTransport

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold I3 ∞ P]
  [T2Space P] [SigmaCompactSpace P]

end NeckTransport

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
