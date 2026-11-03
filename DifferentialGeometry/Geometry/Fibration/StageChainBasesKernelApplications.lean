module

public import DifferentialGeometry.Geometry.Fibration.StageChainBasesKernel
public import DifferentialGeometry.Geometry.Fibration.StageChainCentresEmpty

@[expose] public section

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

attribute [local instance] dihedralTinyMetricSpace

theorem dihedralTinyRow_stageCentres (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4) (st : Fin 3) :
    gafStageCentres (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).toLocalChartAtlas st = ∅ := by
  fin_cases st <;> rfl

theorem ker_dihedralRow (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4) (Kj : ℕ)
    {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChainWithPlanes (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h) Kj Ξ Γ S eg c cw)
    (st : Fin 3) (p : dihedralZeroSource) (hp : p ∈ C.toChain.carrier st) :
    type_of% (C.bases.ker_eq st hp) :=
  C.bases.ker_eq st hp

theorem ker_dihedralTiny (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChainWithPlanes (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h) Kj Ξ Γ S eg c cw),
      (∀ st, C.toChain.carrier st = ∅) ∧ Nonempty (StageBases C.toChain C.rough) := by
  obtain ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, -, -, -, -, -⟩ :=
    exists_dihedralTiny_chainWithPlanes Kj
  exact ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C,
    fun st => C.toChain.rfDomain_eq_empty_of_centres_empty
      (dihedralTinyRow_stageCentres β₂ γc Lmax σs ζ h st), ⟨C.bases⟩⟩

end DifferentialGeometry.Geometry.Collapse
