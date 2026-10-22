import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainCutChoice
import DifferentialGeometry.Geometry.Fibration.ActualStageChainEdgeSublevel
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39CarrierTransport74

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Kernel

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem Gaf02ChainE.edgeRegion_eq_sublevel_R74
    {L : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz} (C : Gaf02ChainE L Kj Ξ Γ S eg c cw) :
    C.edgeRegion_R74 = C.cutQ_R74 1 ⁻¹' (C.toChain.finalBase_BAS 1 ∩ edgeRatio_R74 L) ∩
      {p | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
        (C.toChain.E p)) / C.toChain.scale p ≤ 4 * Δ} :=
  C.edgeBase_eq_heightSublevel_EFC

end Kernel

namespace ClosedChainEZRowsSource_RGC

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

def stageProjW_R74 (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (j : Fin 3) :
    W.Carrier → BlockSpace (fun _ : CGPTag S.F.family.toLocalChartPacketsC14.toLocalChartFamily
      S.F.family.toLocalChartPacketsC14.zero => ℝ²) :=
  S.chain.toGaf02ChainE.cutQ_R74 j ∘ M.ψ.symm

def edgeHeightW_R74 (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) : W.Carrier → ℝ :=
  S.toE_RGC.toRowsSource_RGC.height ∘ M.ψ.symm

theorem edgeHeightW_eq_R74 (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (x : W.Carrier) :
    S.edgeHeightW_R74 x = EuclideanSpace.proj (0 : Fin 2)
      (gafHeightVector S.F.family.toLocalChartPacketsC14.toLocalChartFamily
        S.F.family.toLocalChartPacketsC14.zero (S.chain.toChain.E (M.ψ.symm x))) /
      S.chain.toChain.scale (M.ψ.symm x) :=
  by
    dsimp only [ClosedChainEZRowsSource_RGC.edgeHeightW_R74,
      ClosedChainEZRowsSource_RGC.toE_RGC,
      ClosedChainERowsSource_RGC.toRowsSource_RGC,
      ClosedChainRowsSource_RGC.height,
      Gaf02Chain.rowsHeight_RGC,
      Gaf02Chain.rowsAxis_RGC,
      ClosedFamilyInstanceC14ZV4.toC14D_RGC,
      Function.comp]

theorem edgeHeightW_smooth_R74 (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) :
    ContMDiff W.model 𝓘(ℝ, ℝ) ∞ S.edgeHeightW_R74 :=
  S.toE_RGC.toRowsSource_RGC.smooth_RGC.2.2.comp M.ψ.symm.contMDiff

theorem stageProjW_smooth_R74 (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (j : Fin 3) :
    ContMDiff W.model 𝓘(ℝ, BlockSpace (fun _ : CGPTag
      S.F.family.toLocalChartPacketsC14.toLocalChartFamily
      S.F.family.toLocalChartPacketsC14.zero => ℝ²)) ∞ (S.stageProjW_R74 j) :=
  (S.chain.toChain.final_contMDiff_BAS j).comp M.ψ.symm.contMDiff

theorem stageProjW_ident_R74 (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz)
    (B : ClosedBases74 S) (j : Fin 3) (x : W.Carrier) :
    S.stageProjW_R74 j x =
      S.chain.toChain.Θ_BAS j (S.chain.toChain.stageMap_BAS j (M.ψ.symm x)) :=
  B.stageMap_ident_R74 j (M.ψ.symm x)

end ClosedChainEZRowsSource_RGC

def ClosedRegisterV4.edgeLevel_R74 {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    (R : ClosedRegisterV4 (earlyDataSharedV4 K) T) : ℝ :=
  4 * R.later.excl.Δ

theorem ClosedCutChoice74.edgeSet_W_R74 {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource_RGC K R M δ εr Λz} {B : ClosedBases74 S}
    (D : ClosedCutChoice74 S B) :
    M.ψ '' D.edgeSet = M.ψ '' D.M₂ ∩ (S.stageProjW_R74 1 ⁻¹'
      (S.chain.toChain.finalBase_BAS 1 ∩ edgeRatio_R74 S.F.family.toLocalChartPacketsC14) ∩
      {x | S.edgeHeightW_R74 x ≤ R.edgeLevel_R74}) := by
  have hX := S.chain.toGaf02ChainE.edgeRegion_eq_sublevel_R74
  change M.ψ '' (D.M₂ ∩ S.chain.toGaf02ChainE.edgeRegion_R74) = _
  rw [hX, image_inter (f := (M.ψ : M.X → W.Carrier)) M.ψ.injective,
    image_inter (f := (M.ψ : M.X → W.Carrier)) M.ψ.injective,
    ← preimage_symm_R74 M.ψ (S.chain.toGaf02ChainE.cutQ_R74 1)]
  congr 2
  have hset : {x : W.Carrier | S.edgeHeightW_R74 x ≤ R.edgeLevel_R74} =
      {x : W.Carrier | (fun p =>
        EuclideanSpace.proj (0 : Fin 2)
          (gafHeightVector S.F.family.toLocalChartPacketsC14.toLocalChartFamily
            S.F.family.toLocalChartPacketsC14.zero (S.chain.toChain.E p)) /
          S.chain.toChain.scale p) (M.ψ.symm x) ≤ R.edgeLevel_R74} := by
    ext x
    simp only [Set.mem_setOf_eq, S.edgeHeightW_eq_R74 x]
  rw [hset]
  exact (preimage_symm_R74 M.ψ (fun p =>
    EuclideanSpace.proj (0 : Fin 2)
      (gafHeightVector S.F.family.toLocalChartPacketsC14.toLocalChartFamily
        S.F.family.toLocalChartPacketsC14.zero (S.chain.toChain.E p)) /
      S.chain.toChain.scale p) (Iic R.edgeLevel_R74)).symm

theorem closed_link_values_R74 {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S) (hεr : εr < 1 / 2)
    (hσc : R.later.err.co.qe ≤ 1 / 2) (hγ : 0 ≤ R.later.circle.γ)
    (hγ1 : R.later.circle.γ ≤ 3 / 4) :
    ∃ D : ClosedCutChoice74 S B,
      M.ψ '' D.edgeSet = M.ψ '' D.M₂ ∩ (S.stageProjW_R74 1 ⁻¹'
        (S.chain.toChain.finalBase_BAS 1 ∩ edgeRatio_R74 S.F.family.toLocalChartPacketsC14) ∩
        {x | S.edgeHeightW_R74 x ≤ R.edgeLevel_R74}) ∧
      M.ψ '' D.M₃ ⊆ S.stageProjW_R74 0 ⁻¹' (S.chain.toChain.finalBase_BAS 0 ∩
        gaf07CircleRatio_G47 S.F.family.toLocalChartPacketsC14.toLocalChartPackets) ∧
      M.ψ '' S.chain.zeroUnion_ZSP35 ∪ M.ψ '' D.slimSet ∪ M.ψ '' D.M₂ = univ ∧
      ∀ j x, S.stageProjW_R74 j x =
        S.chain.toChain.Θ_BAS j (S.chain.toChain.stageMap_BAS j (M.ψ.symm x)) := by
  obtain ⟨D, -, -, hcov, hM3⟩ := exists_closedCutChoice74
    (K := K) (T := T) (R := R) (W := W) (g := g) (M := M)
    (δ := δ) (εr := εr) (Λz := Λz) S B hεr hσc hγ hγ1
  refine ⟨D,
    ClosedCutChoice74.edgeSet_W_R74
      (K := K) (T := T) (R := R) (W := W) (g := g) (M := M)
      (δ := δ) (εr := εr) (Λz := Λz) (S := S) (B := B) D,
    ?_, ?_,
    ClosedChainEZRowsSource_RGC.stageProjW_ident_R74
      (K := K) (T := T) (R := R) (W := W) (g := g) (M := M)
      (δ := δ) (εr := εr) (Λz := Λz) S B⟩
  · rintro _ ⟨x, hx, rfl⟩
    let P : M.X → Prop := fun p =>
      S.chain.toGaf02ChainE.cutQ_R74 0 p ∈ S.chain.toChain.finalBase_BAS 0 ∩
        gaf07CircleRatio_G47 S.F.family.toLocalChartPacketsC14.toLocalChartPackets
    have h : P x := hM3 hx
    change P (M.ψ.symm (M.ψ x))
    exact (congrArg P (M.ψ.symm_apply_apply x)).mpr h
  · rw [← image_union, ← image_union, hcov, image_univ]
    exact M.ψ.surjective.range_eq

end DifferentialGeometry.Geometry.Collapse
