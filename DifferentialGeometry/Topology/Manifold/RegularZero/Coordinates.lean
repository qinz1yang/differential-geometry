module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import DifferentialGeometry.Analysis.Calculus.ImplicitFunction
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Submodule
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Manifold.RegularZero
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ∞ω}

theorem exists_coordinates [FiniteDimensional ℝ B]
    {g : A → B} {a : A} {S : Set A} (hn : n ≠ 0) (hS : IsOpen S)
    (hg : ContDiffOn ℝ n g S) (ha : a ∈ S) (hreg : Surjective (fderiv ℝ g a)) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, B × (fderiv ℝ g a).ker)
        A (B × (fderiv ℝ g a).ker) n,
      a ∈ Φ.source ∧ Φ.source ⊆ S ∧
      (∀ y, (Φ y).1 = g y) ∧ (Φ a).2 = 0 := by
  let : CompleteSpace B := FiniteDimensional.completeSpace ℝ B
  exact DifferentialGeometry.Analysis.exists_coordinates_of_surjective_fderiv hn hS hg ha hreg
    (fderiv ℝ g a).ker_closedComplemented_of_finiteDimensional_range

omit [CompleteSpace A] in
theorem exists_coordinates_finrank [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    {g : A → B} {a : A} {S : Set A} (hn : n ≠ 0) (hS : IsOpen S)
    (hg : ContDiffOn ℝ n g S) (ha : a ∈ S) (hreg : Surjective (fderiv ℝ g a)) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, A)
        𝓘(ℝ, B × (Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ))
        A (B × (Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ)) n,
      a ∈ Φ.source ∧ Φ.source ⊆ S ∧
      (∀ y, (Φ y).1 = g y) ∧ (Φ a).2 = 0 := by
  let : CompleteSpace A := FiniteDimensional.completeSpace ℝ A
  let L := fderiv ℝ g a
  have hk : Module.finrank ℝ L.ker = Module.finrank ℝ A - Module.finrank ℝ B := by
    have hh := L.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hreg, _root_.finrank_top] at hh
    omega
  let e : L.ker ≃L[ℝ] (Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_fin_fun]; exact hk)
  obtain ⟨Φ,haΦ,hΦS,hΦ,ha0⟩ := exists_coordinates hn hS hg ha hreg
  let q := (ContinuousLinearEquiv.refl ℝ B).prodCongr e
  let Q : Diffeomorph 𝓘(ℝ, B × L.ker)
      𝓘(ℝ, B × (Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ))
      (B × L.ker) (B × (Fin (Module.finrank ℝ A - Module.finrank ℝ B) → ℝ)) n := {
    toEquiv := q.toEquiv
    contMDiff_toFun := q.contDiff.contMDiff
    contMDiff_invFun := q.symm.contDiff.contMDiff }
  refine ⟨Φ.trans Q.toPartialDiffeomorph,⟨haΦ,mem_univ _⟩,
    fun y hy => hΦS hy.1,fun y => hΦ y,?_⟩
  change e (Φ a).2 = 0
  rw [ha0,map_zero]

section FiberChart
variable {S : Set A} {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]

def fiberChart (g : A → B)
    (Φ : PartialDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, B × C) A (B × C) n)
    (hΦ : ∀ y, (Φ y).1 = g y) (hΦS : Φ.source ⊆ S) (a : {y : A // y ∈ S ∧ g y = 0}) :
    OpenPartialHomeomorph {y : A // y ∈ S ∧ g y = 0} C := by
  classical
  exact {
    toFun := fun x => (Φ x.val).2
    invFun := fun z => if hz : (0, z) ∈ Φ.target then
      ⟨Φ.symm (0, z), hΦS (Φ.map_target hz), (hΦ _).symm.trans (congrArg Prod.fst (Φ.right_inv hz))⟩ else a
    source := Subtype.val ⁻¹' Φ.source
    target := (fun z => (0, z)) ⁻¹' Φ.target
    map_source' := by
      intro x hx
      have he : (0, (Φ x.val).2) = Φ x.val := by
        ext
        · exact (hΦ _ |>.trans x.property.2).symm
        · rfl
      change (0, (Φ x.val).2) ∈ Φ.target
      rw [he]
      exact Φ.map_source hx
    map_target' := by
      intro z hz
      change (0, z) ∈ Φ.target at hz
      simp only [dite_eq_left hz, mem_preimage]
      exact Φ.map_target hz
    left_inv' := by
      intro x hx
      have he : (0, (Φ x.val).2) = Φ x.val := by
        ext
        · exact (hΦ _ |>.trans x.property.2).symm
        · rfl
      have ht : (0, (Φ x.val).2) ∈ Φ.target := he ▸ Φ.map_source hx
      simp only [dite_eq_left ht]
      apply Subtype.ext
      change Φ.symm (0, (Φ x.val).2) = x.val
      rw [he]
      exact Φ.left_inv hx
    right_inv' := by
      intro z hz
      change (0, z) ∈ Φ.target at hz
      simp only [dite_eq_left hz]
      exact congrArg Prod.snd (Φ.right_inv hz)
    open_source := Φ.open_source.preimage continuous_subtype_val
    open_target := Φ.open_target.preimage (continuous_const.prodMk continuous_id)
    continuousOn_toFun :=
      (Φ.toOpenPartialHomeomorph.continuousOn.comp continuous_subtype_val.continuousOn
        (fun _ hx => hx)).snd
    continuousOn_invFun := by
      apply Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
      apply (Φ.symm.toOpenPartialHomeomorph.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => hz)).congr
      intro z hz
      change (0, z) ∈ Φ.target at hz
      simp only [Function.comp_apply, dite_eq_left hz]
      rfl }

omit [CompleteSpace A] in
theorem fiberChart_source (g : A → B)
    (Φ : PartialDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, B × C) A (B × C) n)
    (hΦ : ∀ y, (Φ y).1 = g y) (hΦS : Φ.source ⊆ S) (a : {y : A // y ∈ S ∧ g y = 0}) :
    (fiberChart g Φ hΦ hΦS a).source = Subtype.val ⁻¹' Φ.source := rfl

omit [CompleteSpace A] in
theorem fiberChart_target (g : A → B)
    (Φ : PartialDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, B × C) A (B × C) n)
    (hΦ : ∀ y, (Φ y).1 = g y) (hΦS : Φ.source ⊆ S) (a : {y : A // y ∈ S ∧ g y = 0}) :
    (fiberChart g Φ hΦ hΦS a).target = (fun z => (0, z)) ⁻¹' Φ.target := rfl

omit [CompleteSpace A] in
theorem fiberChart_symm_apply (g : A → B)
    (Φ : PartialDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, B × C) A (B × C) n)
    (hΦ : ∀ y, (Φ y).1 = g y) (hΦS : Φ.source ⊆ S) (a : {y : A // y ∈ S ∧ g y = 0})
    {z : C} (hz : z ∈ (fiberChart g Φ hΦ hΦS a).target) :
    ((fiberChart g Φ hΦ hΦS a).symm z).val = Φ.symm (0, z) := by
  classical
  change (if hz' : (0, z) ∈ Φ.target then
    (⟨Φ.symm (0, z), hΦS (Φ.map_target hz'), (hΦ _).symm.trans (congrArg Prod.fst (Φ.right_inv hz'))⟩ : {y : A // y ∈ S ∧ g y = 0})
    else a).val = Φ.symm (0, z)
  rw [dite_eq_left (show (0, z) ∈ Φ.target from hz)]

omit [CompleteSpace A] in
theorem contDiffOn_fiberChart_symm (g : A → B)
    (Φ : PartialDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, B × C) A (B × C) n)
    (hΦ : ∀ y, (Φ y).1 = g y) (hΦS : Φ.source ⊆ S) (a : {y : A // y ∈ S ∧ g y = 0}) :
    ContDiffOn ℝ n (fun z => ((fiberChart g Φ hΦ hΦS a).symm z).val)
      (fiberChart g Φ hΦ hΦS a).target := by
  apply ((contMDiffOn_iff_contDiffOn.mp Φ.symm.contMDiffOn).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz => hz)).congr
  intro z hz
  exact fiberChart_symm_apply g Φ hΦ hΦS a hz

omit [CompleteSpace A] in
theorem contDiffOn_fiberChart_transition
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (g : A → B)
    (Φ : PartialDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, B × C) A (B × C) n)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, B × D) A (B × D) n)
    (hΦ : ∀ y, (Φ y).1 = g y) (hΨ : ∀ y, (Ψ y).1 = g y)
    (hΦS : Φ.source ⊆ S) (hΨS : Ψ.source ⊆ S) (a b : {y : A // y ∈ S ∧ g y = 0}) :
    ContDiffOn ℝ n ((fiberChart g Ψ hΨ hΨS b) ∘ (fiberChart g Φ hΦ hΦS a).symm)
      ((fiberChart g Φ hΦ hΦS a).target ∩
        (fiberChart g Φ hΦ hΦS a).symm ⁻¹' (fiberChart g Ψ hΨ hΨS b).source) := by
  exact ((contMDiffOn_iff_contDiffOn.mp Ψ.contMDiffOn).snd).comp
    ((contDiffOn_fiberChart_symm g Φ hΦ hΦS a).mono inter_subset_left)
    (fun _ hz => hz.2)
end FiberChart
end DifferentialGeometry.Manifold.RegularZero
