module

public import DifferentialGeometry.Geometry.Fibration.StageChainSlimPiece

@[expose] public section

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithPlanes

theorem slim_far_of_relint
    {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz} (C : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    {Kb : Set (BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))}
    (hK : C.toChain.slimSlabImage ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' Kb : Set C.slimBs))
    {M₁ Msl : Set X} (hsl : ∀ p ∈ M₁, C.slimMap p ∈ Kb → p ∈ Msl) {q : X}
    (hq : q ∈ M₁ \ Subtype.val '' interior (Subtype.val ⁻¹' Msl : Set M₁)) {k : X}
    (hk : k ∈ L.slim.centres) (hd : dist q k < 9 * Δ * ρ k) :
    10 * Δ ≤ |(L.slim.centre k hk).coord q| := by
  have hrk := hρ k
  have hΔ0 : 0 < Δ := (mul_pos_iff_of_pos_right hrk).mp (by
    nlinarith [dist_nonneg (x := q) (y := k)])
  by_contra hlt
  push Not at hlt
  apply hq.2
  let R : Set X := ball k (9 * Δ * ρ k) ∩
    (ball k (10 ^ 6 * Δ * ρ k) ∩ (fun x => |(L.slim.centre k hk).coord x|) ⁻¹' Iio (10 * Δ))
  have hRo : IsOpen R := isOpen_ball.inter
    (((L.slim.centre k hk).contMDiffOn_coord.continuousOn.abs).isOpen_inter_preimage isOpen_ball
      isOpen_Iio)
  have hRslab : R ⊆ slimSlabCover L.toLocalChartAtlas := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨k, (Set.Finite.mem_toFinset _).mpr hk⟩, ?_, ?_⟩
    · exact hx.2.1
    · have h1 : |(L.slim.centre k hk).coord x| < 10 * Δ := hx.2.2
      change |(L.slim.centre k hk).coord x| ≤ 35 / 10 * 10 ^ 5 * Δ
      linarith
  have hqR : q ∈ R := by
    refine ⟨mem_ball.mpr hd, mem_ball.mpr (by nlinarith), ?_⟩
    exact hlt
  have hRK : C.slimMap '' R ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' Kb : Set C.slimBs) := by
    rintro w ⟨x, hxR, rfl⟩
    exact hK ⟨x, hRslab hxR, rfl⟩
  exact DifferentialGeometry.Topology.subset_interior_of_mapsTo_relInterior
    C.continuous_slimMap hRo hRK (fun p hp => hsl p hp.1 hp.2)
    ⟨hqR, hq.1⟩

end StageChainWithPlanes

theorem exists_slimPiece_hS {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) :
    ∃ K₃ : DifferentialGeometry.Topology.SmoothCompactOneDomain Ĉ.slimBs,
      Ĉ.toChain.slimSlabImage ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set Ĉ.slimBs) ∧
      Ĉ.slimPiece K₃.carrier =
        (interior Ĉ.zeroUnion)ᶜ ∩ Ĉ.slimMap ⁻¹' K₃.carrier ∧
      ∀ q ∈ (interior Ĉ.zeroUnion)ᶜ \ Subtype.val '' interior
          (Subtype.val ⁻¹' Ĉ.slimPiece K₃.carrier : Set ↥(interior Ĉ.zeroUnion)ᶜ),
        ∀ k (hk : k ∈ P.slim.centres), dist q k < 9 * Δ * ρ k →
          10 * Δ ≤ |(P.slim.centre k hk).coord q| := by
  obtain ⟨K₃, hKs, -, -, -, hSeq, -⟩ := Ĉ.exists_slim_piece hεr
  refine ⟨K₃, fun w hw => hKs (Or.inl hw), hSeq, fun q hq k hk hd => ?_⟩
  exact Ĉ.toStageChainWithPlanes.slim_far_of_relint (fun w hw => hKs (Or.inl hw))
    (M₁ := (interior Ĉ.zeroUnion)ᶜ) (fun p hp hpK => by rw [hSeq]; exact ⟨hp, hpK⟩) hq hk hd

end DifferentialGeometry.Geometry.Collapse
