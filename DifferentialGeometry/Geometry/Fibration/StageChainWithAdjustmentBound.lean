module

public import DifferentialGeometry.Geometry.Fibration.StageChainE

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

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

structure RoughChartOutputWithAdjustmentBound
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) (cadj : ℝ) : Prop
    extends RoughStratumCharts C where
  c_lt_adj : c 2 < cadj
  c_two_lt : c 2 < 1 / 1000

namespace RoughChartOutputWithAdjustmentBound

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
  {C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw} {cadj : ℝ}

theorem c_two_lt_five_hundred_twelfth (R : RoughChartOutputWithAdjustmentBound C cadj) : c 2 < 1 / 512 :=
  R.c_two_lt.trans (by norm_num)

theorem sigma_le_and_c_two_lt_min (R : RoughChartOutputWithAdjustmentBound C cadj) :
    (∀ j, S j ≤ Ξ j / 10000) ∧ c 2 < min cadj (min (1 / 1000) (1 / 512)) :=
  ⟨fun j => (R.sigma_le j).le, lt_min R.c_lt_adj (lt_min R.c_two_lt R.c_two_lt_five_hundred_twelfth)⟩

end RoughChartOutputWithAdjustmentBound

section Object

structure StageChainWithAdjustmentBound
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (Kj : ℕ) (Ξ Γ S eg c cw : Fin 3 → ℝ) (cadj : ℝ) : Type
    extends StageChainWithPlanes P Kj Ξ Γ S eg c cw where
  c_lt_adj : c 2 < cadj
  c_two_lt : c 2 < 1 / 1000

end Object

namespace StageChainWithAdjustmentBound

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}

theorem roughChartOutputWithAdjustmentBound (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) :
    RoughChartOutputWithAdjustmentBound C.toChain cadj :=
  { C.rough with c_lt_adj := C.c_lt_adj, c_two_lt := C.c_two_lt }

theorem c_two_lt_five_hundred_twelfth (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) : c 2 < 1 / 512 :=
  C.roughChartOutputWithAdjustmentBound.c_two_lt_five_hundred_twelfth

theorem sigma_le_and_c_two_lt_min (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) :
    (∀ j, S j ≤ Ξ j / 10000) ∧ c 2 < min cadj (min (1 / 1000) (1 / 512)) :=
  C.roughChartOutputWithAdjustmentBound.sigma_le_and_c_two_lt_min

theorem toChainWithPlanes_map_eq_and_scale_eq (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) :
    C.toStageChainWithPlanes.E = C.toChain.E ∧ C.toStageChainWithPlanes.scale = C.toChain.scale :=
  ⟨rfl, rfl⟩

end StageChainWithAdjustmentBound

namespace StageChainWithPlanes

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}

def toStageChainWithAdjustmentBound (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (R : RoughChartOutputWithAdjustmentBound C.toChain cadj) :
    StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj :=
  { C with c_lt_adj := R.c_lt_adj, c_two_lt := R.c_two_lt }

theorem toStageChainWithPlanes_toStageChainWithAdjustmentBound (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (R : RoughChartOutputWithAdjustmentBound C.toChain cadj) : (C.toStageChainWithAdjustmentBound R).toStageChainWithPlanes = C :=
  rfl

end StageChainWithPlanes

end DifferentialGeometry.Geometry.Collapse
