module

public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans
public import DifferentialGeometry.Topology.OpenPartialHomeomorph.Images
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem exists_partialDiffeomorph_restrict {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] (Φ : PartialDiffeomorph I I' N M' ∞) {O : Set N}
    (hO : IsOpen O) (hOs : O ⊆ Φ.source) :
    ∃ Φ₀ : PartialDiffeomorph I I' N M' ∞, Φ₀.source = O ∧ Φ₀.target = Φ '' O ∧
      ∀ x, Φ₀ x = Φ x := by
  let e := Φ.toOpenPartialHomeomorph.restrOpen O hO
  have hes : e.source = O := by
    change Φ.source ∩ O = O
    exact inter_eq_right.mpr hOs
  have het : e.target = Φ '' O := by
    rw [← e.image_source_eq_target, hes]
    rfl
  refine ⟨{ toPartialEquiv := e.toPartialEquiv
            open_source := e.open_source
            open_target := e.open_target
            contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono fun x hx => (hx : x ∈ e.source).1
            contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono fun y hy => (hy : y ∈ e.target).1 },
    hes, het, fun x => rfl⟩

theorem exists_partialDiffeomorph_interior_of_core_isotopies
    (Φ : PartialDiffeomorph I I N M ∞) {D : Set N} (hD : D ⊆ Φ.source)
    (H₁ : Diffeomorph I I M M ∞) {A : Set M} (hA : H₁ '' (Φ '' D) = A)
    (J : PartialDiffeomorph I I M M ∞) {B : Set M} (hJs : J.source = interior A)
    (hJt : J.target = B) (K₁ : Diffeomorph I I N N ∞) {Du : Set N} (hK : K₁ '' D = Du) :
    ∃ Ψ : PartialDiffeomorph I I N M ∞, Ψ.source = interior Du ∧ Ψ.target = B ∧
      ∀ x ∈ interior Du, Ψ x = J (H₁ (Φ (K₁.symm x))) := by
  obtain ⟨Φ₀, hΦ₀s, hΦ₀t, hΦ₀⟩ :=
    exists_partialDiffeomorph_restrict Φ isOpen_interior (interior_subset.trans hD)
  have hΦint : Φ '' interior D = interior (Φ '' D) :=
    Φ.toOpenPartialHomeomorph.image_interior_of_subset_source hD
  have hAint : H₁ '' (Φ '' interior D) = interior A := by
    rw [hΦint, ← hA]
    exact H₁.toHomeomorph.image_interior _
  have hKint : K₁ '' interior D = interior Du := by
    rw [← hK]
    exact K₁.toHomeomorph.image_interior _
  let X := H₁.toPartialDiffeomorph.trans J
  have hXs : X.source = H₁ ⁻¹' interior A := by
    rw [PartialDiffeomorph.trans_source, ← hJs]
    exact univ_inter _
  have hXt : X.target = B := by
    rw [← hJt]
    ext y
    exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
  let Y := Φ₀.trans X
  have hYs : Y.source = interior D := by
    rw [PartialDiffeomorph.trans_source, hΦ₀s, hXs]
    refine inter_eq_left.mpr fun x hx => ?_
    change H₁ (Φ₀ x) ∈ interior A
    rw [hΦ₀, ← hAint]
    exact ⟨Φ x, ⟨x, hx, rfl⟩, rfl⟩
  have hYt : Y.target = B := by
    rw [← hXt]
    ext y
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    change H₁.symm (J.symm y) ∈ Φ₀.target
    have hJy : J.symm y ∈ interior A := by
      rw [← hJs]
      have hy : y ∈ J.target := h.1
      exact J.toPartialEquiv.map_target hy
    rw [← hAint] at hJy
    obtain ⟨z, hz, hzy⟩ := hJy
    rw [hΦ₀t, ← hzy, Diffeomorph.symm_apply_apply]
    exact hz
  refine ⟨K₁.symm.toPartialDiffeomorph.trans Y, ?_, ?_, fun x _ => ?_⟩
  · rw [PartialDiffeomorph.trans_source, hYs, ← hKint]
    ext x
    constructor
    · rintro ⟨-, hx⟩
      exact ⟨K₁.symm x, hx, K₁.apply_symm_apply x⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨mem_univ _, ?_⟩
      change K₁.symm (K₁ z) ∈ interior D
      rwa [K₁.symm_apply_apply]
  · rw [← hYt]
    ext y
    exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
  · change J (H₁ (Φ₀ (K₁.symm x))) = _
    rw [hΦ₀]

end DifferentialGeometry.Topology.Manifold
