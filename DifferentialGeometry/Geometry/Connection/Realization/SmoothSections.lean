import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Derivation.Lie
import DifferentialGeometry.Geometry.Bundle.ContinuousLinearMapSection.PointwiseSmoothness
import DifferentialGeometry.Geometry.Bundle.Dual
import DifferentialGeometry.Geometry.Bundle.Frame
import DifferentialGeometry.Geometry.Bundle.ContinuousLinearMapSection.Basic

namespace DifferentialGeometry.Geometry.Connection.Realization

noncomputable section

open scoped Manifold ContDiff Topology
open _root_.Bundle

section SmoothSections

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem contMDiff_dual_apply_section
    (α : Cₛ^∞⟮I; E →L[ℝ] ℝ, (_root_.Bundle.dual ℝ (TangentSpace I : M → Type _))⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => α y (Y y)) := by
  have hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : M => (TangentSpace I x →L[ℝ] (_root_.Bundle.Trivial M ℝ) x))
        y (α y)) := α.contMDiff
  have hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (Y y)) := Y.contMDiff
  have hap : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun y => TotalSpace.mk' ℝ (E := _root_.Bundle.Trivial M ℝ) y (α y (Y y))) :=
    ContMDiff.clm_bundle_apply (b := id) hα hY
  intro y
  exact (contMDiffAt_section (F := ℝ) (E := _root_.Bundle.Trivial M ℝ) y).mp (hap y)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem contMDiff_mvfderiv_section (h : C^∞⟮I, M; ℝ⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : M => (TangentSpace I x →L[ℝ] (_root_.Bundle.Trivial M ℝ) x))
        x (mvfderiv (I := I) h x)) := by
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_clm_of_pointwise (IB := I) (X := M)
  intro v
  have hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ (h : M → ℝ) := h.contMDiff
  have hmfderiv : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞
      (inTangentCoordinates I 𝓘(ℝ, ℝ) id (h : M → ℝ) (mfderiv I 𝓘(ℝ, ℝ) (h : M → ℝ)) x₀) x₀ :=
    hh.contMDiffAt.mfderiv_const (le_refl _)
  have hmfderiv_v : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun x => inTangentCoordinates I 𝓘(ℝ, ℝ) id (h : M → ℝ)
        (mfderiv I 𝓘(ℝ, ℝ) (h : M → ℝ)) x₀ x v) x₀ :=
    ((ContinuousLinearMap.apply ℝ ℝ v).contMDiff.contMDiffAt).comp x₀ hmfderiv
  convert hmfderiv_v using 1
  ext x
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    _root_.Bundle.Trivial.fiberBundle_trivializationAt',
    _root_.Bundle.Trivial.continuousLinearMapAt_trivialization,
    TangentBundle.continuousLinearMapAt_model_space,
    mvfderiv, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_id', id_eq]
  rfl

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem contMDiff_clm_section_of_pointwise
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
    (φ : ∀ x : M, V₁ x →L[ℝ] V₂ x)
    (h : ∀ (Y : Cₛ^∞⟮I; F₁, V₁⟯),
      ContMDiff I (I.prod 𝓘(ℝ, F₂)) ∞
        (fun x => TotalSpace.mk' F₂ (E := V₂) x (φ x (Y x)))) :
    ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) ∞
      (fun x => TotalSpace.mk' (F₁ →L[ℝ] F₂)
        (E := fun x : M => V₁ x →L[ℝ] V₂ x) x (φ x)) := by
  exact (contMDiff_clm_section_iff (φ := φ)).mpr h

end SmoothSections

end

end DifferentialGeometry.Geometry.Connection.Realization
