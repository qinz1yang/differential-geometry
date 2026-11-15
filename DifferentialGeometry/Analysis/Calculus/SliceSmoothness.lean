module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Topology.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Calculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
theorem contMDiff_slice_of_contMDiffOn {u : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => u q.1 q.2) (U ×ˢ univ))
    {t : ℝ} (ht : t ∈ U) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := by
  intro x
  have hat : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => u q.1 q.2) (t, x) :=
    hu.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
  have hpair : ContMDiffAt I (𝓘(ℝ, ℝ).prod I) ∞ (fun y : M => (t, y)) x :=
    contMDiffAt_const.prodMk contMDiffAt_id
  exact hat.comp x hpair

end DifferentialGeometry.Analysis.Calculus
