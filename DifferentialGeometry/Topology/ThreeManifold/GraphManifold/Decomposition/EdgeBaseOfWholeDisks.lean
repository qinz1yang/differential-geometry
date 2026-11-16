module

public import DifferentialGeometry.Topology.Ehresmann.DiskPieceCompactDomain
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse.EdgeDisk

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

universe u

theorem edgeBundle_cbase_of_wholeDisks (W : CompactCarrier.{u}) {Base : Type*}
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Base]
    (source : TopologicalSpace.Opens W.Carrier) (proj : source → Base)
    (hproj : ContMDiff W.model (𝓡 1) ∞ proj) (height : source → ℝ) (level : ℝ)
    (M₂ : Set W.Carrier)
    (hfib : ∀ c : Base, ∃ φ : ClosedCell 2 → W.Carrier,
      IsSmoothEmbedding (𝓡∂ 2) W.model ∞ φ ∧
        range φ = Subtype.val '' {x : source | proj x = c ∧ height x ≤ level})
    (hface : ∀ c, (Subtype.val '' {x : source | proj x = c ∧ height x ≤ level} ∩
      frontier M₂).Nonempty →
      Subtype.val '' {x : source | proj x = c ∧ height x ≤ level} ⊆ M₂)
    (hcpt : IsCompact (M₂ ∩ Subtype.val '' {x : source | height x ≤ level}))
    (hdesc : ∀ c₀ ∈ frontier (proj '' {x : source | (x : W.Carrier) ∈ M₂ ∧ height x ≤ level}),
      ∃ U : TopologicalSpace.Opens Base, c₀ ∈ U ∧ ∃ b : Base → ℝ,
        ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ b U ∧
        (∀ x : source, proj x ∈ U → height x ≤ level →
          ((x : W.Carrier) ∈ M₂ ↔ 0 ≤ b (proj x))) ∧
        ∃ x : source, proj x = c₀ ∧ ∃ F : W.Carrier → ℝ,
          MDifferentiableAt W.model 𝓘(ℝ, ℝ) F x ∧ mfderiv W.model 𝓘(ℝ, ℝ) F x ≠ 0 ∧
          (fun z : source => F z) =ᶠ[𝓝 x] b ∘ proj) :
    IsCompact (proj '' {x : source | (x : W.Carrier) ∈ M₂ ∧ height x ≤ level}) ∧
      M₂ ∩ Subtype.val '' {x : source | height x ≤ level} =
        Subtype.val '' {x : source | proj x ∈
          proj '' {x : source | (x : W.Carrier) ∈ M₂ ∧ height x ≤ level} ∧ height x ≤ level} ∧
      ∀ c ∈ frontier (proj '' {x : source | (x : W.Carrier) ∈ M₂ ∧ height x ≤ level}),
        ∃ U : TopologicalSpace.Opens Base, c ∈ U ∧ ∃ φ : Base → ℝ,
          ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ U ∧ φ c = 0 ∧ mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ c ≠ 0 ∧
          proj '' {x : source | (x : W.Carrier) ∈ M₂ ∧ height x ≤ level} ∩ U =
            {c' | c' ∈ U ∧ 0 ≤ φ c'} :=
  Ehresmann.edgeCompactDomain_of_faces (I := W.model) (IB := 𝓡 1)
    source proj hproj height level M₂
    (fun c =>
      let ⟨φ, hφ, hr⟩ := hfib c
      ⟨φ, hφ.isEmbedding.continuous, hr⟩) hface hcpt hdesc

end DifferentialGeometry.Geometry.Collapse.EdgeDisk
