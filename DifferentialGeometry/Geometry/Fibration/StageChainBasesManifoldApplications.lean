import DifferentialGeometry.Geometry.Fibration.StageChainBasesKernelApplications

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] dihedralTinyMetricSpace

theorem submersion_manifold_dihedralTiny (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : Gaf02ChainE (dihedralTinyRowPackets β₂ γc Lmax σs ζ h) Kj Ξ Γ S eg c cw),
      Nonempty (Gaf02Bases C.toChain C.rough) ∧
      (∀ st, gafStageDomain5 (dihedralTinyRowPackets β₂ γc Lmax σs ζ h).toLocalChartPackets
        st = ∅) ∧
      ∀ st, C.toChain.finalBase st = ∅ := by
  obtain ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, ⟨B⟩, -⟩ := gaf02Bases_dihedralTiny Kj
  exact ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, ⟨B⟩,
    fun st => domain5_eq_empty_of_centres_empty _
      (dihedralTinyRow_stageCentres β₂ γc Lmax σs ζ h st),
    fun st => C.toChain.finalBase_eq_empty_of_centres_empty
      (dihedralTinyRow_stageCentres β₂ γc Lmax σs ζ h st)⟩

end DifferentialGeometry.Geometry.Collapse
