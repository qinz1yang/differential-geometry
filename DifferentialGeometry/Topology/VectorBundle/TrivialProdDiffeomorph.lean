module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Basic

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Topology Manifold

namespace DifferentialGeometry.Topology.VectorBundle

section Product

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  (B : Type*) [TopologicalSpace B] [ChartedSpace HB B]
  (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] def trivialProdDiffeomorph :
    Diffeomorph (IB.prod 𝓘(ℝ, E)) (IB.prod 𝓘(ℝ, E)) (B × E) (TotalSpace E (Trivial B E)) ∞ where
  toFun z := ⟨z.1, z.2⟩
  invFun z := (z.proj, z.2)
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := by
    intro z
    apply Bundle.contMDiffAt_totalSpace_iff.mpr
    refine ⟨contMDiffAt_fst, ?_⟩
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply]
    exact contMDiffAt_snd
  contMDiff_invFun := by
    intro z
    let trivAtlas_LFR54ROW : MemTrivializationAtlas (Trivial.trivialization B E) :=
      ⟨Set.mem_singleton _⟩
    have h := (Trivial.trivialization B E).contMDiffOn (IB := IB) (n := ∞)
    exact h.contMDiffAt (by simpa only [Trivial.trivialization_source] using Filter.univ_mem)

@[simp] theorem trivialProdDiffeomorph_apply (z : B × E) :
    trivialProdDiffeomorph IB B E z = (⟨z.1, z.2⟩ : TotalSpace E (Trivial B E)) := rfl

end Product

end DifferentialGeometry.Topology.VectorBundle
