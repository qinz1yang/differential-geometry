module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainDihedralInhabitant
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEZeroDomains
public import DifferentialGeometry.Geometry.Collapse.Fibration.ZeroDomainIsotopySupported

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem StageChainWithPlanes.supported_isotopy
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} (Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hεr : εr < 1 / 2)
    (k : P.zero.finite_centres.toFinset) :
    ∃ (K' : Set X) (Φ : ℝ → X ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ X),
      IsCompact K' ∧
      (∀ x ∈ K', 39 / 100 < (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ∧
        (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x < 41 / 100) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E3)) 𝓘(ℝ, E3) ∞ (fun q : ℝ × X => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ t x, x ∉ K' → Φ t x = x) ∧
      (∀ t x, dist x (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center ≤
          (39 / 100 - e) * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius ∨
        (41 / 100 + e) * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius ≤
          dist x (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center →
        Φ t x = x) ∧
      Φ 1 '' {z | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ≤ 2 / 5} =
        zspDomain P.toLocalChartFamily P.zero k Ĉ.E ∧
      Φ 1 '' {z | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z = 2 / 5} =
        frontier (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) := by
  obtain ⟨hf, hF, hδ₀, hZE, ⟨Hd, hHd, hder⟩, he⟩ := Ĉ.inputs
  obtain ⟨K', Φ, hK', hK'η, hΦs, hΦ0, hΦid, h1, h2⟩ :=
    supported_isotopy_kernel P.toLocalChartFamily P.zero k Ĉ.E hf hF hδ₀ (hZE k)
      hHd hder hεr he
  obtain ⟨-, hcl, -, -, -⟩ := zsp_radial_facts P.zero k
  have hR := (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  have hfr := (Ĉ.zeroDomain_isCompact_and_defined hεr k).2.2.1
  refine ⟨K', Φ, hK', hK'η, hΦs, hΦ0, hΦid, fun t x hx => hΦid t x fun hxK => ?_, h1,
    hfr ▸ h2⟩
  obtain ⟨hlo, hhi⟩ := hK'η x hxK
  obtain ⟨hc1, hc2⟩ := abs_lt.mp (hcl x)
  rcases hx with hx | hx
  · have : (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius⁻¹ *
        dist x (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center ≤ 39 / 100 - e := by
      rw [inv_mul_le_iff₀ hR]
      linarith
    linarith
  · have : 41 / 100 + e ≤ (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius⁻¹ *
        dist x (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center := by
      rw [le_inv_mul_iff₀ hR]
      linarith
    linarith

section Final

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem supported_isotopy
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
    (hεr : εr < 1 / 2) (k : P.zero.finite_centres.toFinset) :
    ∃ Φ : ℝ → X ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ X,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E3)) 𝓘(ℝ, E3) ∞ (fun q : ℝ × X => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ t x, dist x (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center ≤
          36 / 100 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius ∨
        44 / 100 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius ≤
          dist x (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center →
        Φ t x = x) ∧
      Φ 1 '' {z | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ≤ 2 / 5} =
        zspDomain P.toLocalChartFamily P.zero k Ĉ.E ∧
      Φ 1 '' {z | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z = 2 / 5} =
        frontier (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) := by
  obtain ⟨-, Φ, -, -, hΦs, hΦ0, -, hmet, h1, h2⟩ := Ĉ.supported_isotopy hεr k
  obtain ⟨-, -, -, -, -, he⟩ := Ĉ.inputs
  have hR := (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  refine ⟨Φ, hΦs, hΦ0, fun t x hx => hmet t x ?_, h1, h2⟩
  rcases hx with hx | hx
  · exact Or.inl (hx.trans (mul_le_mul_of_nonneg_right (by linarith) hR.le))
  · exact Or.inr ((mul_le_mul_of_nonneg_right (by linarith) hR.le).trans hx)

end Final

section DihedralTiny

attribute [local instance] dihedralTinyMetricSpace

theorem supported_isotopy_dihedralTiny (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChainWithAdjustmentBound (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h) Kj Ξ Γ S eg c cw
        (1 / 100000))
      (k : (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero.finite_centres.toFinset)
      (Φ : ℝ → dihedralZeroSource ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ dihedralZeroSource),
      (∀ x, Φ 0 x = x) ∧
      Φ 1 '' {z | ((dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero.zero k.1
          ((Set.Finite.mem_toFinset _).mp k.2)).radial z ≤ 2 / 5} =
        zspDomain (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).toLocalChartFamily
          (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero k C.toChain.E := by
  obtain ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, -, -, -, -, -⟩ :=
    exists_stageChainWithAdjustmentBound_dihedralTiny Kj (cadj := 1 / 100000) (by norm_num)
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp
    ((dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero.covers_stratum
      (dihedralTiny_mem_stratum_zero (dihedralTinyRowBeta_le h) dihedralTinyBase))
  obtain ⟨hk, -⟩ := Set.mem_iUnion.mp hk
  have hk' : k ∈
      (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero.finite_centres.toFinset :=
    (Set.Finite.mem_toFinset _).mpr hk
  obtain ⟨-, Φ, -, -, -, hΦ0, -, -, h1, -⟩ :=
    C.toStageChainWithPlanes.supported_isotopy (by norm_num) ⟨k, hk'⟩
  exact ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, ⟨k, hk'⟩, Φ, hΦ0, h1⟩
end DihedralTiny

end DifferentialGeometry.Geometry.Collapse
