module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Geometry.Manifold.WhitneyEmbedding
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspBoundaryInverse
public import DifferentialGeometry.Geometry.Collapse.CuspEmbeddingOpenImage

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem NearlyCuspidalBoundary.isOpen_iUnion_collar {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ) : IsOpen (⋃ i, (B.collar i).toFun '' cuspDomain) :=
  isOpen_iUnion fun i => (B.collar i).isOpen_image_openness

theorem NearlyCuspidalBoundary.boundary_subset_iUnion_collar {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ) :
    W.model.boundary W.Carrier ⊆ ⋃ i, (B.collar i).toFun '' cuspDomain := by
  intro w hw
  rw [← B.covers] at hw
  obtain ⟨i, hwi⟩ := mem_iUnion.mp hw
  rw [← (B.collar i).boundary_image] at hwi
  obtain ⟨t, rfl⟩ := hwi
  refine mem_iUnion.mpr ⟨i, (t, halfZero), ?_, rfl⟩
  change (halfZero : EuclideanHalfSpace 1).val 0 < cuspDepth
  change (0 : ℝ) < 100
  norm_num

theorem CuspEmbedding.contMDiffOn_height_invFunOn {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ} {X : Set W.Carrier}
    (e : CuspEmbedding W g K δ X) :
    ContMDiffOn W.model 𝓘(ℝ, ℝ) 1 (fun y => (invFunOn e.toFun cuspDomain y).2.val 0)
      (e.toFun '' cuspDomain) := by
  have hz : ContMDiff halfCollarModel 𝓘(ℝ, ℝ) 1
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ∘ (𝓡∂ 1) ∘
        Prod.snd) :=
    (ContinuousLinearMap.contMDiff _).comp ((𝓡∂ 1).contMDiff.comp
      (contMDiff_snd (M := Topology.Torus) (N := EuclideanHalfSpace 1)))
  exact hz.comp_contMDiffOn e.contMDiffOn_invFunOn

section Interface

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
  {K : ℕ} {δ : ℝ} {X : Set W.Carrier}

end Interface

end DifferentialGeometry.Geometry.Collapse
