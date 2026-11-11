module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.MonodromyOrientation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance diskChartsMonodromyApp : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance diskSmoothMonodromyApp : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

theorem exists_inverseMonodromy_preservesOrientation {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [ConnectedSpace M]
    (oM : ManifoldOrientation (𝓡∂ 3) M 3)
    (p : M → Circle) (hp : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ p)
    (Φ : ℝ → (M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M))
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun x : ℝ × M => Φ x.1 x.2))
    (hΦ0 : ∀ q, Φ 0 q = q) (hΦadd : ∀ s t q, Φ (s + t) q = Φ s (Φ t q))
    (hΦp : ∀ t q, p (Φ t q) = Circle.exp t * p q)
    (fibre : ClosedCell 2 → M) (hfibre : IsSmoothEmbedding (𝓡∂ 2) (𝓡∂ 3) ∞ fibre)
    (hrange : range fibre = p ⁻¹' {1}) (o : ManifoldOrientation (𝓡∂ 2) (ClosedCell 2) 2) :
    ∃ ν : ClosedCell 2 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ ClosedCell 2,
      (∀ x, Φ (2 * Real.pi) (fibre (ν x)) = fibre x) ∧ ν.preservesOrientation o o := by
  let μ := monodromyDiffeomorph hΦ hΦadd hΦp hfibre hrange
  have hμ : ∀ x, fibre (μ x) = Φ (2 * Real.pi) (fibre x) :=
    fibre_monodromyDiffeomorph hΦ hΦadd hΦp hfibre hrange
  have hμo : μ.preservesOrientation o o :=
    DifferentialGeometry.Topology.ThreeManifold.monodromyDiffeomorph_preservesOrientation
      oM hp hΦ hΦ0 hΦadd hΦp hfibre hrange o
  refine ⟨μ.symm, fun x => ?_, Diffeomorph.preservesOrientation_symm hμo⟩
  rw [← hμ, Diffeomorph.apply_symm_apply]

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
