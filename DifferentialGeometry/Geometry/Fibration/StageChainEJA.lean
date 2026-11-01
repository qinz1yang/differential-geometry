import DifferentialGeometry.Geometry.Fibration.StageChainE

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

structure Gaf02RoughDataJA
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw) (cadj : ℝ) : Prop
    extends Gaf02RoughData C where
  c_lt_adj : c 2 < cadj
  c_two_lt : c 2 < 1 / 1000

namespace Gaf02RoughDataJA

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
  {C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw} {cadj : ℝ}

theorem c_two_lt_five_hundred_twelfth (R : Gaf02RoughDataJA C cadj) : c 2 < 1 / 512 :=
  R.c_two_lt.trans (by norm_num)

theorem sigma_le_and_c_two_lt_min (R : Gaf02RoughDataJA C cadj) :
    (∀ j, S j ≤ Ξ j / 10000) ∧ c 2 < min cadj (min (1 / 1000) (1 / 512)) :=
  ⟨fun j => (R.sigma_le j).le, lt_min R.c_lt_adj (lt_min R.c_two_lt R.c_two_lt_five_hundred_twelfth)⟩

end Gaf02RoughDataJA

section Object

structure Gaf02ChainEJA
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (Kj : ℕ) (Ξ Γ S eg c cw : Fin 3 → ℝ) (cadj : ℝ) : Type
    extends Gaf02ChainE P Kj Ξ Γ S eg c cw where
  c_lt_adj : c 2 < cadj
  c_two_lt : c 2 < 1 / 1000

end Object

namespace Gaf02ChainEJA

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}

theorem roughJA (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj) :
    Gaf02RoughDataJA C.toChain cadj :=
  { C.rough with c_lt_adj := C.c_lt_adj, c_two_lt := C.c_two_lt }

theorem c_two_lt_five_hundred_twelfth (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj) : c 2 < 1 / 512 :=
  C.roughJA.c_two_lt_five_hundred_twelfth

theorem sigma_le_and_c_two_lt_min (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj) :
    (∀ j, S j ≤ Ξ j / 10000) ∧ c 2 < min cadj (min (1 / 1000) (1 / 512)) :=
  C.roughJA.sigma_le_and_c_two_lt_min

theorem toGaf02ChainE_E_scale (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj) :
    C.toGaf02ChainE.E = C.toChain.E ∧ C.toGaf02ChainE.scale = C.toChain.scale :=
  ⟨rfl, rfl⟩

end Gaf02ChainEJA

namespace Gaf02ChainE

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}

def withJA (C : Gaf02ChainE P Kj Ξ Γ S eg c cw) (R : Gaf02RoughDataJA C.toChain cadj) :
    Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj :=
  { C with c_lt_adj := R.c_lt_adj, c_two_lt := R.c_two_lt }

theorem withJA_toGaf02ChainE (C : Gaf02ChainE P Kj Ξ Γ S eg c cw)
    (R : Gaf02RoughDataJA C.toChain cadj) : (C.withJA R).toGaf02ChainE = C :=
  rfl

end Gaf02ChainE

end DifferentialGeometry.Geometry.Collapse
