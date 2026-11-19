module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

namespace PartialDiffeomorph

open Set Manifold
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'} {K : ModelWithCorners 𝕜 G H''}
  {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace P] [ChartedSpace H'' P] {n : WithTop ℕ∞}

theorem trans_apply (Φ : PartialDiffeomorph I J M N n) (Ψ : PartialDiffeomorph J K N P n)
    (x : M) : (Φ.trans Ψ) x = Ψ (Φ x) := rfl

theorem trans_source (Φ : PartialDiffeomorph I J M N n) (Ψ : PartialDiffeomorph J K N P n) :
    (Φ.trans Ψ).source = Φ.source ∩ Φ ⁻¹' Ψ.source := by
  rw [show (Φ.trans Ψ).source = (Φ.toPartialEquiv.trans Ψ.toPartialEquiv).source from rfl]
  exact PartialEquiv.trans_source _ _

theorem trans_source_eq_of_target_subset (Φ : PartialDiffeomorph I J M N n)
    (Ψ : PartialDiffeomorph J K N P n) (h : Φ.target ⊆ Ψ.source) :
    (Φ.trans Ψ).source = Φ.source := by
  rw [trans_source]
  ext x
  constructor
  · intro hx
    exact hx.1
  · intro hx
    exact ⟨hx, h (Φ.map_source hx)⟩

theorem symm_source (Φ : PartialDiffeomorph I J M N n) : Φ.symm.source = Φ.target := rfl

theorem symm_target (Φ : PartialDiffeomorph I J M N n) : Φ.symm.target = Φ.source := rfl

theorem symm_apply_apply (Φ : PartialDiffeomorph I J M N n) {x : M} (hx : x ∈ Φ.source) :
    Φ.symm (Φ x) = x := Φ.toPartialEquiv.left_inv hx

theorem apply_symm_apply (Φ : PartialDiffeomorph I J M N n) {y : N} (hy : y ∈ Φ.target) :
    Φ (Φ.symm y) = y := Φ.toPartialEquiv.right_inv hy

theorem trans_symm_apply (Φ : PartialDiffeomorph I J M N n) (Ψ : PartialDiffeomorph J K N P n)
    {y : N} (hy : y ∈ Ψ.source) : (Φ.trans Ψ).symm (Ψ y) = Φ.symm y := by
  simp only [PartialDiffeomorph.symm_toPartialEquiv, PartialDiffeomorph.trans_toPartialEquiv,
    OpenPartialHomeomorph.trans_toPartialEquiv, PartialEquiv.coe_trans_symm, Function.comp_apply]
  change (Φ.toPartialEquiv.symm : N → M) ((Ψ.toPartialEquiv.symm : P → N) (Ψ.toPartialEquiv y)) =
    (Φ.toPartialEquiv.symm : N → M) y
  have h2 : (Ψ.toPartialEquiv.symm : P → N) (Ψ.toPartialEquiv y) = y :=
    PartialEquiv.left_inv' Ψ.toPartialEquiv hy
  rw [h2]

end PartialDiffeomorph

namespace PartialDiffeomorph

section RealGeneral

variable {n : WithTop ℕ∞}
variable {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
variable {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
variable {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ E'' H''}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
variable {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]

theorem trans_target (Φ : PartialDiffeomorph I J M N n) (Ψ : PartialDiffeomorph J K N P n) :
    (Φ.trans Ψ).target = Ψ '' (Ψ.source ∩ Φ.target) := by
  rw [PartialDiffeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.trans_toPartialEquiv,
    PartialEquiv.trans_target'']
  rfl

end RealGeneral

end PartialDiffeomorph

namespace PartialDiffeomorph

section RealComposition

open Set Manifold
open scoped Manifold ContDiff Topology

variable {E₁ F₁ G₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
  {H₁ H₁' H₁'' : Type*} [TopologicalSpace H₁] [TopologicalSpace H₁'] [TopologicalSpace H₁'']
  {I₁ : ModelWithCorners ℝ E₁ H₁} {J₁ : ModelWithCorners ℝ F₁ H₁'}
  {K₁ : ModelWithCorners ℝ G₁ H₁''}
  {A B C : Type*} [TopologicalSpace A] [ChartedSpace H₁ A] [TopologicalSpace B] [ChartedSpace H₁' B]
  [TopologicalSpace C] [ChartedSpace H₁'' C]

theorem eq_of_toPartialEquiv_eq {Φ Ψ : PartialDiffeomorph I₁ J₁ A B ∞}
    (h : Φ.toPartialEquiv = Ψ.toPartialEquiv) : Φ = Ψ :=
  (PartialDiffeomorph.mk.injEq Φ.toPartialEquiv Φ.open_source Φ.open_target Φ.contMDiffOn_toFun
    Φ.contMDiffOn_invFun Ψ.toPartialEquiv Ψ.open_source Ψ.open_target Ψ.contMDiffOn_toFun
    Ψ.contMDiffOn_invFun).mpr h

theorem trans_target_infty (Φ : PartialDiffeomorph I₁ J₁ A B ∞)
    (Ψ : PartialDiffeomorph J₁ K₁ B C ∞) :
    (Φ.trans Ψ).target = Ψ.target ∩ Ψ.symm ⁻¹' Φ.target := by
  rw [PartialDiffeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.trans_toPartialEquiv,
    PartialEquiv.trans_target]
  rfl

theorem image_trans {n : WithTop ℕ∞}
    (Φ : PartialDiffeomorph I₁ J₁ A B n) (Ψ : PartialDiffeomorph J₁ K₁ B C n)
    (s : Set A) : (Φ.trans Ψ) '' s = Ψ '' (Φ '' s) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Φ x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨x, hx, rfl⟩, hz⟩
    exact ⟨x, hx, hz⟩

end RealComposition

end PartialDiffeomorph

namespace Diffeomorph

open Set Manifold
open scoped Manifold ContDiff Topology

variable {E₁ F₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {H₁ H₁' : Type*} [TopologicalSpace H₁] [TopologicalSpace H₁']
  {I₁ : ModelWithCorners ℝ E₁ H₁} {J₁ : ModelWithCorners ℝ F₁ H₁'}
  {A B : Type*} [TopologicalSpace A] [ChartedSpace H₁ A] [TopologicalSpace B] [ChartedSpace H₁' B]

theorem toPartialDiffeomorph_trans_target (D : B ≃ₘ⟮J₁, J₁⟯ B)
    (e : PartialDiffeomorph J₁ I₁ B A ∞) :
    (D.toPartialDiffeomorph.trans e).target = e.target := by
  change (D.toPartialDiffeomorph.toPartialEquiv.trans e.toPartialEquiv).target = e.target
  rw [PartialEquiv.trans_target]
  exact Set.inter_univ _

end Diffeomorph
