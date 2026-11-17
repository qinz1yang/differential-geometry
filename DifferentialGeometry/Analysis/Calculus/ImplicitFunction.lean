module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import DifferentialGeometry.Analysis.InnerProductSpace.RetainedCoordinateOrthogonalGraph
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
    [NormedAddCommGroup B] [NormedSpace ℝ B]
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

theorem exists_continuousOn_section_of_surjective_fderiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E → F} {x : E} (hg : ContDiffAt ℝ 1 g x) (hs : Surjective (fderiv ℝ g x))
    {N : Set E} (hN : N ∈ 𝓝 x) :
    ∃ V : Set F, IsOpen V ∧ g x ∈ V ∧ ∃ s : F → E, ContinuousOn s V ∧
      ∀ y ∈ V, s y ∈ N ∧ g (s y) = y := by
  obtain ⟨O, hON, hOo, hxO⟩ := mem_nhds_iff.mp hN
  have hstrict : HasStrictFDerivAt g (fderiv ℝ g x) x := hg.hasStrictFDerivAt one_ne_zero
  have hrange : (fderiv ℝ g x).range = ⊤ := LinearMap.range_eq_top.mpr hs
  let e := hstrict.implicitToOpenPartialHomeomorph g (fderiv ℝ g x) hrange
  have hxe : x ∈ e.source := hstrict.mem_implicitToOpenPartialHomeomorph_source hrange
  have hea : e x = (g x, 0) := hstrict.implicitToOpenPartialHomeomorph_self hrange
  have hsx : e.symm (g x, 0) = x := by
    rw [← hea]
    exact e.left_inv hxe
  have hxt : (g x, (0 : (fderiv ℝ g x).ker)) ∈ e.target := by
    rw [← hea]
    exact e.map_source hxe
  have hc : Continuous fun y : F => (y, (0 : (fderiv ℝ g x).ker)) :=
    continuous_id.prodMk continuous_const
  refine ⟨(fun y : F => (y, (0 : (fderiv ℝ g x).ker))) ⁻¹' (e.target ∩ e.symm ⁻¹' O),
    (e.isOpen_inter_preimage_symm hOo).preimage hc, ⟨hxt, ?_⟩, fun y => e.symm (y, 0), ?_, ?_⟩
  · change e.symm (g x, 0) ∈ O
    rw [hsx]
    exact hxO
  · exact e.continuousOn_symm.comp hc.continuousOn fun y hy => hy.1
  · intro y hy
    refine ⟨hON hy.2, ?_⟩
    have h1 := congrArg Prod.fst (e.right_inv hy.1)
    rw [hstrict.implicitToOpenPartialHomeomorph_fst hrange] at h1
    exact h1

section Graph

open Metric

theorem injOn_zeroSet_inter_ball_of_graph {H E : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E] (Z : Set H) (L : Submodule ℝ H) (π : H →L[ℝ] E)
    (hπ : ‖π‖ ≤ 1) {m a R₀ ρ : ℝ} (hm : ∀ v ∈ L, m * ‖v‖ ≤ ‖π v‖) (hma : a < m) (g : L → Lᗮ)
    (hg : ∀ t ∈ ball (0 : L) R₀, DifferentiableAt ℝ g t)
    (hDg : ∀ t ∈ ball (0 : L) R₀, ‖fderiv ℝ g t‖ ≤ a) (x : H)
    (hZ : Z ∩ ball x ρ = {z | ∃ t ∈ ball (0 : L) R₀, z = x + orthogonalCoordinateSum L (t, g t)} ∩
      ball x ρ) :
    InjOn π (Z ∩ ball x ρ) := by
  have hinj := injOn_retained_coordinate_graph L π hπ hm hma (fun s : L => ((g s : Lᗮ) : H))
    (fun t ht => Lᗮ.subtypeL.differentiableAt.comp t (hg t ht))
    (fun t ht => (norm_fderiv_coe_le L g (hg t ht)).trans (hDg t ht)) x
  intro w₁ h₁ w₂ h₂ heq
  rw [hZ] at h₁ h₂
  obtain ⟨⟨t₁, ht₁, rfl⟩, -⟩ := h₁
  obtain ⟨⟨t₂, ht₂, rfl⟩, -⟩ := h₂
  have h := hinj ht₁ ht₂ (by
    simp only [← orthogonalGraph_apply]
    exact heq)
  rw [h]

theorem exists_local_section_of_graph {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Z : Set H) (L : Submodule ℝ H) (π : H →L[ℝ] E)
    (hπ : ‖π‖ ≤ 1) {m a R₀ ρ R : ℝ} (hR : 0 < R) (hm : ∀ v ∈ L, m * ‖v‖ ≤ ‖π v‖) (hma : a < m)
    (hdim : Module.finrank ℝ L = Module.finrank ℝ E) (g : L → Lᗮ)
    (hg : ContDiffOn ℝ ∞ g (ball 0 R₀)) (hDg : ∀ t ∈ ball (0 : L) R₀, ‖fderiv ℝ g t‖ ≤ a)
    (x : H)
    (hZ : Z ∩ ball x ρ = {z | ∃ t ∈ ball (0 : L) R₀, z = x + orthogonalCoordinateSum L (t, g t)} ∩
      ball x ρ)
    {w : H} (hw : w ∈ Z ∩ ball x ρ) :
    ∃ U : Set E, IsOpen U ∧ (R⁻¹ • π) w ∈ U ∧ ∃ γ : E → H, ContDiffOn ℝ ∞ γ U ∧
      (∀ b ∈ U, γ b ∈ Z ∧ (R⁻¹ • π) (γ b) = b) ∧ γ ((R⁻¹ • π) w) = w := by
  obtain ⟨-, -, hopen, σ, hinv, hσ⟩ := orthogonal_graph L π hπ hm hma hdim g hg hDg x
  set G : L → H := fun t => x + orthogonalCoordinateSum L (t, g t) with hGdef
  set P : Set E := (fun t : L => π (x + orthogonalCoordinateSum L (t, g t))) '' ball 0 R₀ with hP
  have hG : ContDiffOn ℝ ∞ G (ball 0 R₀) :=
    contDiffOn_const.add ((orthogonalCoordinateSum L).contDiff.comp_contDiffOn
      (contDiffOn_id.prodMk hg))
  have hσmaps : MapsTo σ P (ball 0 R₀) := by
    rintro y ⟨t, ht, rfl⟩
    rw [hinv.1 ht]
    exact ht
  have hGσ : ContDiffOn ℝ ∞ (fun y => G (σ y)) P := hG.comp hσ hσmaps
  have hopen' : IsOpen (P ∩ (fun y => G (σ y)) ⁻¹' ball x ρ) :=
    hGσ.continuousOn.isOpen_inter_preimage hopen isOpen_ball
  set U : Set E := (fun b : E => R • b) ⁻¹' (P ∩ (fun y => G (σ y)) ⁻¹' ball x ρ) with hU
  have hUo : IsOpen U := hopen'.preimage (continuous_const_smul R)
  have hRR (b : H) : R • (R⁻¹ • π) b = π b := by
    rw [smul_apply, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hw' := hw
  rw [hZ] at hw'
  obtain ⟨⟨t₀, ht₀, hwt⟩, -⟩ := hw'
  have hσw : σ (π w) = t₀ := by
    rw [hwt]
    exact hinv.1 ht₀
  refine ⟨U, hUo, ?_, fun b => G (σ (R • b)), ?_, fun b hb => ?_, ?_⟩
  · change R • (R⁻¹ • π) w ∈ P ∩ (fun y => G (σ y)) ⁻¹' ball x ρ
    rw [hRR]
    refine ⟨⟨t₀, ht₀, hwt ▸ rfl⟩, ?_⟩
    change G (σ (π w)) ∈ ball x ρ
    rw [hσw]
    change x + orthogonalCoordinateSum L (t₀, g t₀) ∈ ball x ρ
    rw [← hwt]
    exact hw.2
  · exact hGσ.comp (contDiff_const_smul R).contDiffOn (fun b hb => hb.1)
  · have hbP : R • b ∈ P := hb.1
    have hball : G (σ (R • b)) ∈ ball x ρ := hb.2
    have hZmem : G (σ (R • b)) ∈ Z ∩ ball x ρ := by
      rw [hZ]
      exact ⟨⟨σ (R • b), hσmaps hbP, rfl⟩, hball⟩
    refine ⟨hZmem.1, ?_⟩
    rw [smul_apply]
    change R⁻¹ • π (x + orthogonalCoordinateSum L (σ (R • b), g (σ (R • b)))) = b
    have h2 : π (x + orthogonalCoordinateSum L (σ (R • b), g (σ (R • b)))) = R • b := hinv.2 hbP
    rw [h2, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  · change G (σ (R • (R⁻¹ • π) w)) = w
    rw [hRR, hσw, hwt]

end Graph

end DifferentialGeometry.Analysis
