module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Calculus.Implicit
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Submodule
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis

private theorem exists_partialDiffeomorph_of_contDiffOn
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {g : A → B} {a : A} {S : Set A} {n : ℕ∞ω} (hn : n ≠ 0) (hS : IsOpen S)
    (hg : ContDiffOn ℝ n g S) (ha : a ∈ S) {L : A ≃L[ℝ] B}
    (hd : HasFDerivAt g L.toContinuousLinearMap a) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, B) A B n,
      a ∈ Φ.source ∧ Φ.source ⊆ S ∧ (Φ : A → B) = g := by
  have hga := hg.contDiffAt (hS.mem_nhds ha)
  let ψ := hga.toOpenPartialHomeomorph g hd hn
  have hψa : a ∈ ψ.source := hga.mem_toOpenPartialHomeomorph_source hd hn
  have hL : {T : A →L[ℝ] B | ∃ e : A ≃L[ℝ] B, ↑e = T} ∈ 𝓝 (fderiv ℝ g a) := by
    rw [hd.fderiv]
    exact L.nhds
  obtain ⟨U, hUsub, hU, haU⟩ := mem_nhds_iff.mp ((hga.continuousAt_fderiv hn).preimage_mem_nhds hL)
  let ψ' := ψ.restrOpen (S ∩ U) (hS.inter hU)
  let Φ : PartialDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, B) A B n := {
    toPartialEquiv := ψ'.toPartialEquiv
    open_source := ψ'.open_source
    open_target := ψ'.open_target
    contMDiffOn_toFun := by
      intro x hx
      exact (hg.contDiffAt (hS.mem_nhds hx.2.1)).contMDiffAt.contMDiffWithinAt
    contMDiffOn_invFun := by
      intro y hy
      have hx := ψ'.map_target hy
      obtain ⟨e, he⟩ := hUsub hx.2.2
      have hgy : ContDiffAt ℝ n g (ψ'.symm y) := hg.contDiffAt (hS.mem_nhds hx.2.1)
      have hd' : HasFDerivAt ψ' e.toContinuousLinearMap (ψ'.symm y) := by
        rw [he]
        exact hgy.differentiableAt hn |>.hasFDerivAt
      exact (ψ'.contDiffAt_symm hy hd' hgy).contMDiffAt.contMDiffWithinAt }
  exact ⟨Φ, ⟨hψa, ha, haU⟩, fun x hx => hx.2.1, rfl⟩

theorem exists_coordinates_of_surjective_fderiv
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {g : A → B} {a : A} {S : Set A} {n : ℕ∞ω} (hn : n ≠ 0) (hS : IsOpen S)
    (hg : ContDiffOn ℝ n g S) (ha : a ∈ S) (hreg : Surjective (fderiv ℝ g a))
    (hker : (fderiv ℝ g a).ker.ClosedComplemented) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, B × (fderiv ℝ g a).ker)
        A (B × (fderiv ℝ g a).ker) n,
      a ∈ Φ.source ∧ Φ.source ⊆ S ∧
      (∀ y, (Φ y).1 = g y) ∧ (Φ a).2 = 0 := by
  let L := fderiv ℝ g a
  let d := ((hg.contDiffAt (hS.mem_nhds ha)).hasStrictFDerivAt hn).implicitFunctionDataOfComplemented g L
    (LinearMap.range_eq_top.mpr hreg) hker
  have hd : ContDiffOn ℝ n d.prodFun S :=
    hg.prodMk (((Classical.choose hker).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn)
  obtain ⟨Φ, haΦ, hΦS, hΦ⟩ := exists_partialDiffeomorph_of_contDiffOn hn hS hd ha
    d.hasStrictFDerivAt.hasFDerivAt
  refine ⟨Φ, haΦ, hΦS, ?_, ?_⟩
  · intro y
    rw [hΦ]
    rfl
  · rw [hΦ]
    change Classical.choose hker (a - a) = 0
    simp

end DifferentialGeometry.Analysis
