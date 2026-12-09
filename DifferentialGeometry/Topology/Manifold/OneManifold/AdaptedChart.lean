module

public import Mathlib.Geometry.Manifold.Instances.Real
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.InverseFunction
public import DifferentialGeometry.Topology.Embedding.Diffeomorph
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingCompositionBoundarySource
public import DifferentialGeometry.Topology.Manifold.ImmersionCriterion
public import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Sphere
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Push
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold.OneManifold

def coordCLE : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (LinearEquiv.mk
    { toFun := fun x => x 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (fun r => EuclideanSpace.single 0 r)
    (fun x => by
      ext i
      fin_cases i
      simp)
    (fun r => by simp)).toContinuousLinearEquiv

@[simp] theorem coordCLE_apply (x : EuclideanSpace ℝ (Fin 1)) : coordCLE x = x 0 := rfl

@[simp] theorem coordCLE_symm_apply (r : ℝ) :
    coordCLE.symm r = EuclideanSpace.single 0 r := rfl

theorem isInvertible_of_ne_zero {D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ} (hD : D ≠ 0) :
    D.IsInvertible := by
  obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := by
    by_contra h
    push Not at h
    exact hD (ContinuousLinearMap.ext h)
  have hsingle : ∀ w : EuclideanSpace ℝ (Fin 1), w = w 0 • EuclideanSpace.single 0 (1 : ℝ) := by
    intro w
    ext i
    fin_cases i
    simp
  have hform : ∀ w : EuclideanSpace ℝ (Fin 1),
      D w = w 0 * D (EuclideanSpace.single 0 (1 : ℝ)) := by
    intro w
    conv_lhs => rw [hsingle w]
    rw [map_smul, smul_eq_mul]
  have hne : D (EuclideanSpace.single 0 (1 : ℝ)) ≠ 0 := by
    intro h
    apply hv
    rw [hform, h, mul_zero]
  have hinj : LinearMap.ker (D : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    have h0 : w 0 = 0 := by
      have : w 0 * D (EuclideanSpace.single 0 (1 : ℝ)) = 0 := (hform w).symm.trans hw
      exact (mul_eq_zero.mp this).resolve_right hne
    rw [hsingle w, h0, zero_smul]
  have hsurj : LinearMap.range (D : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro r
    refine ⟨(r / D (EuclideanSpace.single 0 (1 : ℝ))) • EuclideanSpace.single 0 (1 : ℝ), ?_⟩
    rw [ContinuousLinearMap.coe_coe, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]
  exact ⟨ContinuousLinearEquiv.ofBijective D hinj hsurj, rfl⟩

variable {Base : Type*} [TopologicalSpace Base]
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Base] [IsManifold (𝓡 1) ∞ Base]

theorem exists_chart_of_regular {U : Set Base} (hU : IsOpen U) {φ : Base → ℝ}
    (hφ : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ U) {c : Base} (hc : c ∈ U)
    (hd : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ c ≠ 0) :
    ∃ ψ : OpenPartialHomeomorph Base (EuclideanSpace ℝ (Fin 1)),
      ψ ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Base ∧ c ∈ ψ.source ∧ ψ.source ⊆ U ∧
        ∀ y ∈ ψ.source, ψ y 0 = φ y := by
  have hinv : (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ c).IsInvertible :=
    isInvertible_of_ne_zero (D := mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ c) hd
  obtain ⟨Φ, hcΦ, heq⟩ :=
    DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
      hU hc hφ hinv
  let Φ' : OpenPartialHomeomorph Base ℝ := Φ.toOpenPartialHomeomorph.restrOpen U hU
  let ψ : OpenPartialHomeomorph Base (EuclideanSpace ℝ (Fin 1)) :=
    Φ'.trans coordCLE.symm.toHomeomorph.toOpenPartialHomeomorph
  have hψs : ψ.source = Φ.source ∩ U := by
    simp [ψ, Φ']
  have hΦs : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ Φ Φ.source := Φ.contMDiffOn_toFun
  have hΦi : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ Φ.symm Φ.target := Φ.contMDiffOn_invFun
  refine ⟨ψ, ?_, by rw [hψs]; exact ⟨hcΦ, hc⟩, ?_, ?_⟩
  · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · have h1 : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ Φ ψ.source :=
        hΦs.mono (by rw [hψs]; exact inter_subset_left)
      exact ((coordCLE.symm.contDiff.contMDiff).comp_contMDiffOn h1).congr fun y hy => rfl
    · have hmaps : MapsTo (fun z : EuclideanSpace ℝ (Fin 1) => coordCLE z) ψ.target
          Φ.target := by
        intro z hz
        have hz' : coordCLE.symm.toHomeomorph.toOpenPartialHomeomorph.symm z ∈ Φ'.target :=
          hz.2
        have : coordCLE z ∈ Φ'.target := hz'
        exact this.1
      have h2 : ContMDiffOn (𝓡 1) (𝓡 1) ∞
          (fun z : EuclideanSpace ℝ (Fin 1) => Φ.symm (coordCLE z)) ψ.target :=
        hΦi.comp (coordCLE.contDiff.contMDiff).contMDiffOn hmaps
      exact h2.congr fun z hz => rfl
  · intro y hy
    rw [hψs] at hy
    exact hy.2
  · intro y hy
    rw [hψs] at hy
    change (coordCLE.symm (Φ y)) 0 = φ y
    rw [coordCLE_symm_apply]
    simp [heq hy.1]

theorem exists_chart_pos {W : Set Base} (hW : IsOpen W) {x : Base} (hx : x ∈ W) :
    ∃ ψ : OpenPartialHomeomorph Base (EuclideanSpace ℝ (Fin 1)),
      ψ ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Base ∧ x ∈ ψ.source ∧ ψ.source ⊆ W ∧
        ∀ y ∈ ψ.source, 0 < ψ y 0 := by
  let c₀ : OpenPartialHomeomorph Base (EuclideanSpace ℝ (Fin 1)) :=
    chartAt (EuclideanSpace ℝ (Fin 1)) x
  have hc₀ : c₀ ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Base := IsManifold.chart_mem_maximalAtlas x
  set a : EuclideanSpace ℝ (Fin 1) := c₀ x with ha
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 - a 0)
  let S : Set Base := W ∩ (c₀.source ∩ c₀ ⁻¹' Metric.ball a (1 / 2))
  have hS : IsOpen S := hW.inter (c₀.isOpen_inter_preimage Metric.isOpen_ball)
  have hxS : x ∈ S := ⟨hx, mem_chart_source _ x, by simp [ha]⟩
  let T : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
    (Homeomorph.addRight v).toOpenPartialHomeomorph
  let ψ : OpenPartialHomeomorph Base (EuclideanSpace ℝ (Fin 1)) := (c₀.restrOpen S hS).trans T
  have hψs : ψ.source = c₀.source ∩ S := by
    simp [ψ, T]
  have hψv : ∀ y, ψ y = c₀ y + v := fun y => rfl
  refine ⟨ψ, ?_, by rw [hψs]; exact ⟨mem_chart_source _ x, hxS⟩, ?_, ?_⟩
  · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · have h1 : ContMDiffOn (𝓡 1) (𝓡 1) ∞ c₀ ψ.source :=
        (contMDiffOn_of_mem_maximalAtlas hc₀).mono (by rw [hψs]; exact inter_subset_left)
      have hT : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun z : EuclideanSpace ℝ (Fin 1) => z + v) :=
        (contDiff_id.add contDiff_const).contMDiff
      exact (hT.comp_contMDiffOn h1).congr fun y hy => rfl
    · have hmaps : MapsTo (fun z : EuclideanSpace ℝ (Fin 1) => z - v) ψ.target c₀.target := by
        intro z hz
        have : z - v ∈ (c₀.restrOpen S hS).target := hz.2
        exact this.1
      have h2 : ContMDiffOn (𝓡 1) (𝓡 1) ∞
          (fun z : EuclideanSpace ℝ (Fin 1) => c₀.symm (z - v)) ψ.target :=
        (contMDiffOn_symm_of_mem_maximalAtlas hc₀).comp
          ((contDiff_id.sub contDiff_const).contMDiff).contMDiffOn hmaps
      exact h2.congr fun z hz => rfl
  · intro y hy
    rw [hψs] at hy
    exact hy.2.1
  · intro y hy
    rw [hψs] at hy
    have hb : c₀ y ∈ Metric.ball a (1 / 2) := hy.2.2.2
    have h1 : |c₀ y 0 - a 0| < 1 / 2 := by
      have := (PiLp.norm_apply_le (c₀ y - a) 0).trans_lt (by simpa [dist_eq_norm] using hb)
      simpa using this
    have h2 : (ψ y) 0 = c₀ y 0 + (1 - a 0) := by
      rw [hψv]
      simp [v]
    rw [h2]
    linarith [(abs_lt.mp h1).1]

theorem exists_adaptedChart {C : Set Base}
    (hdom : ∀ c ∈ frontier C, ∃ U : TopologicalSpace.Opens Base, c ∈ U ∧ ∃ φ : Base → ℝ,
      ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ U ∧ φ c = 0 ∧ mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ c ≠ 0 ∧
        C ∩ U = {c' | c' ∈ U ∧ 0 ≤ φ c'})
    {x : Base} (hx : x ∈ C) :
    ∃ ψ : OpenPartialHomeomorph Base (EuclideanSpace ℝ (Fin 1)),
      ψ ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Base ∧ x ∈ ψ.source ∧
        ∀ y ∈ ψ.source, (y ∈ C ↔ 0 ≤ ψ y 0) := by
  by_cases hint : x ∈ interior C
  · obtain ⟨ψ, hψ, hxψ, hsub, hpos⟩ := exists_chart_pos (isOpen_interior (s := C)) hint
    exact ⟨ψ, hψ, hxψ, fun y hy => ⟨fun _ => (hpos y hy).le, fun _ => interior_subset (hsub hy)⟩⟩
  · have hfr : x ∈ frontier C := ⟨subset_closure hx, hint⟩
    obtain ⟨U, hxU, φ, hφ, -, hd, heq⟩ := hdom x hfr
    obtain ⟨ψ, hψ, hxψ, hsub, hcoord⟩ := exists_chart_of_regular U.isOpen hφ hxU hd
    refine ⟨ψ, hψ, hxψ, fun y hy => ?_⟩
    rw [hcoord y hy]
    constructor
    · intro hyC
      have : y ∈ C ∩ (U : Set Base) := ⟨hyC, hsub hy⟩
      rw [heq] at this
      exact this.2
    · intro h0
      have : y ∈ {c' | c' ∈ U ∧ 0 ≤ φ c'} := ⟨hsub hy, h0⟩
      rw [← heq] at this
      exact this.1

end DifferentialGeometry.Topology.Manifold.OneManifold

namespace DifferentialGeometry.Topology.Manifold.OneManifold

section Embeddings

variable {Base : Type*} [TopologicalSpace Base] [T2Space Base]
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Base] [IsManifold (𝓡 1) ∞ Base] {C : Set Base}
  [ChartedSpace (EuclideanHalfSpace 1) C] [IsManifold (𝓡∂ 1) ∞ C]

omit [IsManifold (𝓡 1) ∞ Base] in
theorem isSmoothEmbedding_arc
    (hι : Manifold.IsImmersion (𝓡∂ 1) (𝓡 1) ∞ (Subtype.val : C → Base))
    (U : TopologicalSpace.Opens C) (φ : Icc (0 : ℝ) 1 ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ U) :
    Manifold.IsSmoothEmbedding (𝓡∂ 1) (𝓡 1) ∞ (fun t => (((φ t : U) : C) : Base)) := by
  have h1 : Manifold.IsImmersion (𝓡∂ 1) (𝓡∂ 1) ∞ (Subtype.val : U → C) :=
    Manifold.IsImmersion.of_opens U
  have h2 := Manifold.IsImmersion.comp_of_smoothBoundary h1 hι
  have h3 := Manifold.IsImmersion.precomp_diffeomorph h2 φ
  have hcont : Continuous (fun t => (((φ t : U) : C) : Base)) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp φ.continuous)
  have hinj : Injective (fun t => (((φ t : U) : C) : Base)) := fun s t h =>
    φ.injective (Subtype.ext (Subtype.ext h))
  exact ⟨h3, (hcont.isClosedEmbedding hinj).isEmbedding⟩

theorem isSmoothEmbedding_loop
    (hι : Manifold.IsImmersion (𝓡∂ 1) (𝓡 1) ∞ (Subtype.val : C → Base))
    (U : TopologicalSpace.Opens C) (ψ : Circle ≃ₘ⟮𝓡 1, 𝓡∂ 1⟯ U) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 1) ∞ (fun z => (((ψ z : U) : C) : Base)) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h1 : Manifold.IsImmersion (𝓡∂ 1) (𝓡∂ 1) ∞ (Subtype.val : U → C) :=
    Manifold.IsImmersion.of_opens U
  have hιs : ContMDiff (𝓡∂ 1) (𝓡 1) ∞ (Subtype.val : C → Base) := hι.contMDiff
  have hvs : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (Subtype.val : U → C) := contMDiff_subtype_val
  have hcomp : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun z => (((ψ z : U) : C) : Base)) :=
    hιs.comp (hvs.comp ψ.contMDiff)
  have hinj : ∀ z, Injective (mfderiv (𝓡 1) (𝓡 1) (fun z => (((ψ z : U) : C) : Base)) z) := by
    intro z
    have hψd : MDifferentiableAt (𝓡 1) (𝓡∂ 1) ψ z := (ψ.contMDiff z).mdifferentiableAt hn
    have hvd : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (Subtype.val : U → C) (ψ z) :=
      (hvs (ψ z)).mdifferentiableAt hn
    have hιd : MDifferentiableAt (𝓡∂ 1) (𝓡 1) (Subtype.val : C → Base) ((ψ z : U) : C) :=
      (hιs _).mdifferentiableAt hn
    have hc : mfderiv (𝓡 1) (𝓡 1) (fun z => (((ψ z : U) : C) : Base)) z =
        (mfderiv (𝓡∂ 1) (𝓡 1) (Subtype.val : C → Base) ((ψ z : U) : C)).comp
          ((mfderiv (𝓡∂ 1) (𝓡∂ 1) (Subtype.val : U → C) (ψ z)).comp
            (mfderiv (𝓡 1) (𝓡∂ 1) ψ z)) := by
      have := mfderiv_comp z hιd (hvd.comp z hψd)
      rw [mfderiv_comp z hvd hψd] at this
      exact this
    have hinv : Injective (mfderiv (𝓡 1) (𝓡∂ 1) ψ z) := by
      obtain ⟨e, he⟩ := ψ.isInvertible_mfderiv (x := z) (by simp)
      rw [← he]
      exact e.injective
    rw [hc]
    exact (hι.mfderiv_injective hn _).comp ((h1.mfderiv_injective hn _).comp hinv)
  have himm := DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv hn hcomp hinj
  have hcont : Continuous (fun z => (((ψ z : U) : C) : Base)) := hcomp.continuous
  have hinj' : Injective (fun z => (((ψ z : U) : C) : Base)) := fun s t h =>
    ψ.injective (Subtype.ext (Subtype.ext h))
  exact ⟨himm, (hcont.isClosedEmbedding hinj').isEmbedding⟩

end Embeddings

end DifferentialGeometry.Topology.Manifold.OneManifold
