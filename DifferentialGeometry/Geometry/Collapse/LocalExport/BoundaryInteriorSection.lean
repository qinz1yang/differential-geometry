module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeParent
public import DifferentialGeometry.Topology.Manifold.LocalSection
import all Mathlib.Analysis.Calculus.Implicit

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

variable {E F HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]

theorem exists_section_of_ne_zero_mvfderiv {t : M → ℝ} {p : M} (hp : I.IsInteriorPoint p)
    (ht : ContMDiffAt I 𝓘(ℝ, ℝ) 1 t p) (hne : mvfderiv I t p ≠ 0) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ V : Set ℝ, IsOpen V ∧ t p ∈ V ∧ ∃ s : ℝ → M, ContinuousOn s V ∧
      ∀ y ∈ V, s y ∈ N ∧ t (s y) = y := by
  refine DifferentialGeometry.Topology.Manifold.exists_continuousOn_section_of_surjective_mvfderiv hp ht ?_ hN
  obtain ⟨v, hv⟩ : ∃ v, mvfderiv I t p v ≠ 0 := by
    by_contra h
    exact hne (ContinuousLinearMap.ext fun v => by_contra fun hv => h ⟨v, hv⟩)
  intro y
  refine ⟨(y / mvfderiv I t p v) • v, ?_⟩
  rw [map_smul]
  change y / mvfderiv I t p v * mvfderiv I t p v = y
  field_simp

theorem exists_section_of_surjective_pair {u t : M → ℝ} {p : M} (hp : I.IsInteriorPoint p)
    (hu : ContMDiffAt I 𝓘(ℝ, ℝ) 1 u p) (ht : ContMDiffAt I 𝓘(ℝ, ℝ) 1 t p)
    (hs : Surjective fun v : TangentSpace I p => (mvfderiv I u p v, mvfderiv I t p v))
    {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ (u p, t p) ∈ V ∧ ∃ s : ℝ × ℝ → M, ContinuousOn s V ∧
      ∀ y ∈ V, s y ∈ N ∧ u (s y) = y.1 ∧ t (s y) = y.2 := by
  have hf : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) 1 (fun x => (u x, t x)) p := hu.prodMk_space ht
  have hmu : MDifferentiableAt I 𝓘(ℝ, ℝ) u p := hu.mdifferentiableAt one_ne_zero
  have hmt : MDifferentiableAt I 𝓘(ℝ, ℝ) t p := ht.mdifferentiableAt one_ne_zero
  have hsurj : Surjective (mvfderiv I (fun x => (u x, t x)) p) := by
    intro w
    obtain ⟨v, hv⟩ := hs w
    exact ⟨v, (mvfderiv_pair hmu hmt v).trans hv⟩
  obtain ⟨V, hV, hVp, s, hsc, hspec⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_continuousOn_section_of_surjective_mvfderiv hp hf hsurj hN
  refine ⟨V, hV, hVp, s, hsc, fun y hy => ⟨(hspec y hy).1, ?_, ?_⟩⟩
  · exact congrArg Prod.fst (hspec y hy).2
  · exact congrArg Prod.snd (hspec y hy).2

end DifferentialGeometry.Geometry.Collapse
