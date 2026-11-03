module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DiskFibrationCircleProduct

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance diskChartsKernelApp : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance diskSmoothKernelApp : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

theorem nonempty_solidTorus_of_product_kernel {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M] (oM : ManifoldOrientation (𝓡∂ 3) M 3) {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {J' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    (ι : M → N) (hι : ContMDiff (𝓡∂ 3) J' ∞ ι)
    (p : M → Circle) (hp : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ p)
    (hsub : ∀ q, Surjective (mfderiv (𝓡∂ 3) (𝓡 1) p q))
    (hbd : ∀ q, (𝓡∂ 3).IsBoundaryPoint q → ∃ γ : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ γ ∧ γ 0 = q ∧ (∀ t, (𝓡∂ 3).IsBoundaryPoint (γ t)) ∧
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (p ∘ γ) 0 ≠ 0)
    (fibre : ClosedCell 2 → M) (hfibre_sm : ContMDiff (𝓡∂ 2) (𝓡∂ 3) ∞ fibre)
    (hφ : IsSmoothEmbedding (𝓡∂ 2) J' ∞ (ι ∘ fibre)) (hrange : range fibre = p ⁻¹' {1}) :
    Nonempty (solidTorusCarrier.{u}.Carrier ≃ₘ⟮solidTorusCarrier.{u}.model, 𝓡∂ 3⟯ M) := by
  obtain ⟨T, -⟩ := edge_circle_product_kernel oM ι hι p hp hsub hbd fibre hfibre_sm hφ hrange
  exact ⟨(solidTorusDiscCircle.{u}.trans
    ((closedCellUnitDiscDiffeomorph.{u}.symm).prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞))).trans
      T⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
