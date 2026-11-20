/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow, OpenAI
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
open Manifold Set Topology
open scoped Manifold ContDiff
noncomputable section


namespace DifferentialGeometry.Topology.PartialDiffeomorph
section Moved

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

theorem image_frontier_subset_frontier_image (j : _root_.PartialDiffeomorph I I N M ∞) {D : Set N}
    (hD : IsClosed D) (hDs : D ⊆ j.source) :
    (j : N → M) '' frontier D ⊆ frontier ((j : N → M) '' D) := by
  rintro _ ⟨x, hx, rfl⟩
  have hxD : x ∈ D := hD.frontier_subset hx
  refine ⟨subset_closure ⟨x, hxD, rfl⟩, fun hint => hx.2 ?_⟩
  let T := interior ((j : N → M) '' D)
  have hO : IsOpen (j.source ∩ (j : N → M) ⁻¹' T) :=
    j.contMDiffOn.continuousOn.isOpen_inter_preimage j.open_source isOpen_interior
  refine interior_maximal ?_ hO ⟨hDs hxD, hint⟩
  rintro y ⟨hys, hyT⟩
  obtain ⟨z, hz, hzy⟩ := interior_subset hyT
  rwa [← j.injOn (hDs hz) hys hzy]

theorem exists_partial_diffeomorph_image_eq_sublevel_of_diffeomorph_comp
    (j : _root_.PartialDiffeomorph I I N M ∞) (n : N)
    (H₁ : Diffeomorph I I M M ∞) {η : M → ℝ} {S : Set M} (hS : S ⊆ η ⁻¹' Ioo (1 / 8) 3)
    (hfix : ∀ x, x ∉ S → H₁ x = x) (hn : η (j n) < 1 / 8) {D : Set N}
    (himg : H₁ '' ((j : N → M) '' D) = {x | η x ≤ 1}) :
    ∃ j₁ : _root_.PartialDiffeomorph I I N M ∞, j₁.source = j.source ∧ (∀ x, j₁ x = H₁ (j x)) ∧
      j₁ n = j n ∧ (j₁ : N → M) '' D = {x | η x ≤ 1} := by
  refine ⟨j.trans H₁.toPartialDiffeomorph, ?_, fun x => rfl, ?_, ?_⟩
  · rw [_root_.PartialDiffeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.trans_source]
    change j.source ∩ (j : N → M) ⁻¹' univ = j.source
    rw [preimage_univ, inter_univ]
  · exact hfix (j n) (fun h => absurd (hS h).1 (not_lt.mpr hn.le))
  · change ((H₁ : M → M) ∘ (j : N → M)) '' D = _
    rw [image_comp]
    exact himg

end Moved

section MfderivInjective

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {X Y : Type*} [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H' Y]

theorem partialDiffeomorph_mfderiv_injective (φ : _root_.PartialDiffeomorph I I' X Y ∞) {x : X}
    (hx : x ∈ φ.source) : Function.Injective (mfderiv I I' φ x) := by
  have hmd : φ.toOpenPartialHomeomorph.MDifferentiable I I' :=
    ⟨φ.contMDiffOn_toFun.mdifferentiableOn (by decide),
      φ.contMDiffOn_invFun.mdifferentiableOn (by decide)⟩
  exact hmd.mfderiv_injective hx

end MfderivInjective

section Transport

local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

theorem image_diffeomorph (Ψ : M ≃ₘ⟮I3, I3⟯ M)
    (Ψ' : _root_.PartialDiffeomorph I3 I3 M N ∞) {A : Set M} (hA : A ⊆ Ψ'.source) :
    Ψ '' A ⊆ (Ψ.symm.toPartialDiffeomorph.trans Ψ').source ∧
      (Ψ.symm.toPartialDiffeomorph.trans Ψ') '' (Ψ '' A) = Ψ' '' A := by
  have hap : ∀ a, (Ψ.symm.toPartialDiffeomorph.trans Ψ') (Ψ a) = Ψ' a := fun a => by
    change Ψ' (Ψ.symm (Ψ a)) = Ψ' a
    rw [Ψ.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨mem_univ _, ?_⟩
    change Ψ.symm (Ψ a) ∈ Ψ'.source
    rw [Ψ.symm_apply_apply]
    exact hA ha
  · rw [image_image]
    exact image_congr fun a _ => hap a

end Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

def extendedChart [I.Boundaryless] [IsManifold I ∞ M] (x : M) :
    _root_.PartialDiffeomorph I (modelWithCornersSelf ℝ E) M E ∞ where
  toPartialEquiv := extChartAt I x
  open_source := isOpen_extChartAt_source x
  open_target := isOpen_extChartAt_target x
  contMDiffOn_toFun := by simpa only [extChartAt_source] using
    (contMDiffOn_extChartAt (I := I) (n := ∞) (x := x))
  contMDiffOn_invFun := contMDiffOn_extChartAt_symm x

def subtypeVal (U : TopologicalSpace.Opens M) (hU : Nonempty U) :
    _root_.PartialDiffeomorph I I U M ∞ where
  __ := U.openPartialHomeomorphSubtypeCoe hU
  contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
  contMDiffOn_invFun := by
    intro x hx
    apply (ContMDiffWithinAt.subtypeVal_comp_iff U _ _ x).mp
    exact contMDiffWithinAt_id.congr
      (fun y hy ↦ (U.openPartialHomeomorphSubtypeCoe hU).right_inv hy)
      ((U.openPartialHomeomorphSubtypeCoe hU).right_inv hx)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

def restrict (φ : _root_.PartialDiffeomorph I J M N ∞) (U : Set M) (hU : IsOpen U) :
    _root_.PartialDiffeomorph I J M N ∞ where
  __ := φ.toOpenPartialHomeomorph.restrOpen U hU
  contMDiffOn_toFun := φ.contMDiffOn_toFun.mono inter_subset_left
  contMDiffOn_invFun := φ.contMDiffOn_invFun.mono inter_subset_left

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'}
    {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N']

def prod (φ : _root_.PartialDiffeomorph I J M N ∞)
    (ψ : _root_.PartialDiffeomorph I' J' M' N' ∞) :
    _root_.PartialDiffeomorph (I.prod I') (J.prod J') (M × M') (N × N') ∞ where
  __ := φ.toOpenPartialHomeomorph.prod ψ.toOpenPartialHomeomorph
  contMDiffOn_toFun := φ.contMDiffOn_toFun.prodMap ψ.contMDiffOn_toFun
  contMDiffOn_invFun := φ.contMDiffOn_invFun.prodMap ψ.contMDiffOn_invFun

end DifferentialGeometry.Topology.PartialDiffeomorph
