import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.LinearAlgebra.Trace
import DifferentialGeometry.Geometry.Bundle.ContinuousLinearMapSection.PointwiseSmoothness
import DifferentialGeometry.Geometry.Bundle.Frame
import DifferentialGeometry.Geometry.Bundle.Hom.Trace
import DifferentialGeometry.Geometry.Bundle.ContinuousLinearMapSection.ParametricSmoothness

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set FiberBundle
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem contMDiff_clm_section_iff
    {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    {V₁ : M → Type*} [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
    [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, TopologicalSpace (V₁ x)]
    [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
    [ContMDiffVectorBundle ∞ F₁ V₁ I]
    {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {V₂ : M → Type*} [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
    [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, TopologicalSpace (V₂ x)]
    [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
    [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
    [T2Space M]
    (φ : ∀ x : M, V₁ x →L[ℝ] V₂ x) :
    ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) ∞
      (fun x : M => TotalSpace.mk' (F₁ →L[ℝ] F₂)
        (E := fun x : M => V₁ x →L[ℝ] V₂ x) x (φ x)) ↔
      ∀ (Y : Cₛ^∞⟮I; F₁, V₁⟯),
        ContMDiff I (I.prod 𝓘(ℝ, F₂)) ∞
          (fun x : M => TotalSpace.mk' F₂ (E := V₂) x (φ x (Y x))) := by
  constructor
  · intro h Y
    exact h.clm_bundle_apply Y.contMDiff
  · intro h
    let Φ : ∀ p : M × ℝ, V₁ p.1 →L[ℝ] V₂ p.1 := fun p => φ p.1
    have hΦ : ∀ (Y : Cₛ^∞⟮I; F₁, V₁⟯),
        ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, F₂)) ∞
          (fun p : M × ℝ => TotalSpace.mk' F₂ (E := V₂) p.1 (Φ p (Y p.1))) := by
      intro Y
      simpa only [Φ, Function.comp_def] using
        (h Y).comp (contMDiff_fst : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : M × ℝ => p.1))
    have hmain := contMDiff_clm_section_of_apply (φ := Φ) hΦ
    have hslice : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞ (fun x : M => (x, (0 : ℝ))) :=
      contMDiff_id.prodMk contMDiff_const
    simpa only [Φ, Function.comp_def] using hmain.comp hslice

theorem contMDiff_continuousLinearMap_section_of_apply
    {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {V₂ : M → Type*} [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
    [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, TopologicalSpace (V₂ x)]
    [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
    [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
    [T2Space M]
    (φ : ∀ x : M, TangentSpace I x →L[ℝ] V₂ x)
    (h : ∀ (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
      ContMDiff I (I.prod 𝓘(ℝ, F₂)) ∞
        (fun x => TotalSpace.mk' F₂ (E := V₂) x (φ x (Y x)))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F₂)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] F₂)
        (E := fun x : M => TangentSpace I x →L[ℝ] V₂ x) x (φ x)) := by
  exact (contMDiff_clm_section_iff (φ := φ)).mpr h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem contMDiffAt_linearMap_trace
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    {n : ℕ∞ω} (A : ∀ x : M, V x →L[ℝ] V x) {x : M}
    (hA : ContMDiffAt I (I.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun x : M => (⟨x, A x⟩ : TotalSpace (F →L[ℝ] F)
        (fun y : M => V y →L[ℝ] V y))) x) :
    ContMDiffAt I 𝓘(ℝ) n
      (fun y : M => LinearMap.trace ℝ (V y) (A y).toLinearMap) x := by
  exact hA.trace_bundle

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem contMDiff_linearMap_trace
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    {n : ℕ∞ω} (A : ∀ x : M, V x →L[ℝ] V x)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun x : M => (⟨x, A x⟩ : TotalSpace (F →L[ℝ] F)
        (fun y : M => V y →L[ℝ] V y)))) :
    ContMDiff I 𝓘(ℝ) n
      (fun x : M => LinearMap.trace ℝ (V x) (A x).toLinearMap) :=
  fun x => contMDiffAt_linearMap_trace A (hA x)

end DifferentialGeometry
