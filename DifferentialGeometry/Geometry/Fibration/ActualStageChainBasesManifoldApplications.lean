import DifferentialGeometry.Geometry.Fibration.ActualStageChainBasesManifold
import DifferentialGeometry.Geometry.Fibration.ActualStageChainBasesKernelApplications
import DifferentialGeometry.Geometry.Fibration.ActualStageChainCentresEmpty

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] dihedralTinyMetricSpace_CHI

theorem final_submersion_manifold_dihedralTiny_BAS (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : Gaf02ChainE (dihedralTinyRowPackets_CHI β₂ γc Lmax σs ζ h) Kj Ξ Γ S eg c cw),
      Nonempty (Gaf02Bases C.toChain C.rough) ∧
      (∀ st, gafStageDomain5_BAS (dihedralTinyRowPackets_CHI β₂ γc Lmax σs ζ h).toLocalChartPackets
        st = ∅) ∧
      ∀ st, C.toChain.finalBase_BAS st = ∅ := by
  obtain ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, ⟨B⟩, -⟩ := gaf02Bases_dihedralTiny_BAS Kj
  exact ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, ⟨B⟩,
    fun st => domain5_eq_empty_of_centres_empty_BASP _
      (dihedralTinyRow_stageCentres_BAS β₂ γc Lmax σs ζ h st),
    fun st => C.toChain.finalBase_eq_empty_of_centres_empty_BASP
      (dihedralTinyRow_stageCentres_BAS β₂ γc Lmax σs ζ h st)⟩

end DifferentialGeometry.Geometry.Collapse
