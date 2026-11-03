module

public import DifferentialGeometry.Topology.Ehresmann.WholeDiskTransport
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.Ehresmann

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

universe u

theorem fibreDisk_of_wholeDisk_trace (W : CompactCarrier.{u}) [W.model.Boundaryless]
    {B : Type*} (source : TopologicalSpace.Opens W.Carrier) (proj : source → B)
    (height : source → ℝ) (level : ℝ) (c : B) (O : TopologicalSpace.Opens W.Carrier)
    (h T : W.Carrier × ℝ → ℝ)
    (hh : ContMDiffOn (W.model.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ h ((O : Set W.Carrier) ×ˢ univ))
    (hT : ContMDiffOn (W.model.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ T ((O : Set W.Carrier) ×ˢ univ)) (a : ℝ)
    (hreg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ O, h (y, τ) = a → T (y, τ) ≤ level →
      Surjective (mfderiv W.model 𝓘(ℝ) (fun z => h (z, τ)) y))
    (hface : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ O, h (y, τ) = a → T (y, τ) = level →
      Surjective (mfderiv W.model 𝓘(ℝ, ℝ × ℝ) (fun z => (h (z, τ), T (z, τ))) y))
    {Q : Set W.Carrier} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (hloc : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ O, h (y, τ) = a → T (y, τ) ≤ level → y ∈ Q)
    {φ₀ : ClosedCell 2 → W.Carrier} (hφ₀ : IsSmoothEmbedding (𝓡∂ 2) W.model ∞ φ₀)
    (hφ₀r : range φ₀ = {y | y ∈ O ∧ h (y, 0) = a ∧ T (y, 0) ≤ level})
    (hφ₀b : range (φ₀ ∘ cellBoundaryInclusion 2) =
      {y | y ∈ O ∧ h (y, 0) = a ∧ T (y, 0) = level})
    (hfin : {y | y ∈ O ∧ h (y, 1) = a ∧ T (y, 1) ≤ level} =
      Subtype.val '' {x : source | proj x = c ∧ height x ≤ level})
    (hrim : {y | y ∈ O ∧ h (y, 1) = a ∧ T (y, 1) = level} =
      Subtype.val '' {x : source | proj x = c ∧ height x = level}) :
    ∃ φ : ClosedCell 2 → W.Carrier, IsSmoothEmbedding (𝓡∂ 2) W.model ∞ φ ∧
      range φ = Subtype.val '' {x : source | proj x = c ∧ height x ≤ level} ∧
      range (φ ∘ cellBoundaryInclusion 2) =
        Subtype.val '' {x : source | proj x = c ∧ height x = level} := by
  obtain ⟨φ, hφ, hr, hb, -⟩ := wholeDisk_of_compact_transverse_trace_opens O h T hh hT a level
    hreg hface hQ hQO hloc hφ₀ hφ₀r hφ₀b
  exact ⟨φ, hφ, hr.trans hfin, hb.trans hrim⟩

end DifferentialGeometry.Topology.Ehresmann
