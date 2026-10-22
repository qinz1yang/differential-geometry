import DifferentialGeometry.Geometry.Fibration.ActualStageChainBasesKernel
import DifferentialGeometry.Geometry.Fibration.ActualStageChainBasesApplications
import DifferentialGeometry.Geometry.Fibration.ActualStageChainCentresEmpty

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] dihedralTinyMetricSpace_CHI

theorem dihedralTinyRow_stageCentres_BAS (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4) (st : Fin 3) :
    gafStageCentres (dihedralTinyRowPackets_CHI β₂ γc Lmax σs ζ h).toLocalChartPackets st = ∅ := by
  fin_cases st <;> rfl

theorem ker_final_dihedralRow_BAS (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4) (Kj : ℕ)
    {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : Gaf02ChainE (dihedralTinyRowPackets_CHI β₂ γc Lmax σs ζ h) Kj Ξ Γ S eg c cw)
    (st : Fin 3) (p : dihedralZeroSource) (hp : p ∈ C.toChain.carrier_BAS st) :
    type_of% (C.bases_BAS.ker_final_eq_BAS st hp) :=
  C.bases_BAS.ker_final_eq_BAS st hp

theorem ker_final_dihedralTiny_BAS (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : Gaf02ChainE (dihedralTinyRowPackets_CHI β₂ γc Lmax σs ζ h) Kj Ξ Γ S eg c cw),
      (∀ st, C.toChain.carrier_BAS st = ∅) ∧ Nonempty (Gaf02Bases C.toChain C.rough) := by
  obtain ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, -, -, -, -, -⟩ :=
    exists_gaf02ChainE_row_dihedralTiny_CHI Kj
  exact ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C,
    fun st => C.toChain.rfDomain_eq_empty_of_centres_empty_BASP
      (dihedralTinyRow_stageCentres_BAS β₂ γc Lmax σs ζ h st), ⟨C.bases_BAS⟩⟩

end DifferentialGeometry.Geometry.Collapse
