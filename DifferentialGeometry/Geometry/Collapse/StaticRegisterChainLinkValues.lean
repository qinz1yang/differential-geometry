module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCutChoice
public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeSublevel
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransport

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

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

theorem StageChainWithPlanes.edgeRegion_eq_sublevel
    {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz} (C : StageChainWithPlanes L Kj Ξ Γ S eg c cw) :
    C.edgeRegion = C.cutQ 1 ⁻¹' (C.toChain.finalBase 1 ∩ edgeRatio L) ∩
      {p | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
        (C.toChain.E p)) / C.toChain.scale p ≤ 4 * Δ} :=
  C.edgeBase_eq_heightSublevel

end Kernel

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

def stageProjW (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (j : Fin 3) :
    W.Carrier → BlockSpace (fun _ : GlobalBlockIndex S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
      S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero => ℝ²) :=
  S.chain.toStageChainWithPlanes.cutQ j ∘ M.ψ.symm

def edgeHeightW (S : ClosedChainOrientedRowsSource K R M δ εr Λz) : W.Carrier → ℝ :=
  S.toE.toRowsSource.height ∘ M.ψ.symm

theorem edgeHeightW_eq (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (x : W.Carrier) :
    S.edgeHeightW x = EuclideanSpace.proj (0 : Fin 2)
      (gafHeightVector S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
        S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero (S.chain.toChain.E (M.ψ.symm x))) /
      S.chain.toChain.scale (M.ψ.symm x) :=
  by
    dsimp only [ClosedChainOrientedRowsSource.edgeHeightW,
      ClosedChainOrientedRowsSource.toE,
      ClosedChainERowsSource.toRowsSource,
      ClosedChainRowsSource.height,
      StageChain.rowsHeight,
      StageChain.rowsAxis,
      ClosedFamilyInstanceOriented.toDensityInstance,
      Function.comp]

theorem edgeHeightW_smooth (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    ContMDiff W.model 𝓘(ℝ, ℝ) ∞ S.edgeHeightW :=
  S.toE.toRowsSource.smooth.2.2.comp M.ψ.symm.contMDiff

theorem stageProjW_smooth (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (j : Fin 3) :
    ContMDiff W.model 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex
      S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
      S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero => ℝ²)) ∞ (S.stageProjW j) :=
  (S.chain.toChain.contMDiff j).comp M.ψ.symm.contMDiff

theorem stageProjW_ident (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (B : ClosedStageBases S) (j : Fin 3) (x : W.Carrier) :
    S.stageProjW j x =
      S.chain.toChain.laterTransport j (S.chain.toChain.stageMap j (M.ψ.symm x)) :=
  B.stageMap_ident j (M.ψ.symm x)

end ClosedChainOrientedRowsSource

def ClosedStaticRegister.edgeLevel {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    (R : ClosedStaticRegister (earlyDataShared K) T) : ℝ :=
  4 * R.later.excl.Δ

theorem ClosedCutChoice.edgeSet_W {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    (D : ClosedCutChoice S B) :
    M.ψ '' D.edgeSet = M.ψ '' D.M₂ ∩ (S.stageProjW 1 ⁻¹'
      (S.chain.toChain.finalBase 1 ∩ edgeRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections) ∩
      {x | S.edgeHeightW x ≤ R.edgeLevel}) := by
  have hX := S.chain.toStageChainWithPlanes.edgeRegion_eq_sublevel
  change M.ψ '' (D.M₂ ∩ S.chain.toStageChainWithPlanes.edgeRegion) = _
  rw [hX, image_inter (f := (M.ψ : M.X → W.Carrier)) M.ψ.injective,
    image_inter (f := (M.ψ : M.X → W.Carrier)) M.ψ.injective,
    M.ψ.image_eq_preimage_symm (S.chain.toStageChainWithPlanes.cutQ 1 ⁻¹' (S.chain.toChain.finalBase 1 ∩ edgeRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections))]
  congr 2
  have hset : {x : W.Carrier | S.edgeHeightW x ≤ R.edgeLevel} =
      {x : W.Carrier | (fun p =>
        EuclideanSpace.proj (0 : Fin 2)
          (gafHeightVector S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
            S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero (S.chain.toChain.E p)) /
          S.chain.toChain.scale p) (M.ψ.symm x) ≤ R.edgeLevel} := by
    ext x
    simp only [Set.mem_ofPred_eq, S.edgeHeightW_eq x]
  rw [hset]
  exact M.ψ.image_eq_preimage_symm ((fun p =>
    EuclideanSpace.proj (0 : Fin 2)
      (gafHeightVector S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
        S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero (S.chain.toChain.E p)) /
      S.chain.toChain.scale p) ⁻¹' Iic R.edgeLevel)

theorem closed_link_values {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S) (hεr : εr < 1 / 2)
    (hσc : R.later.err.co.qe ≤ 1 / 2) (hγ : 0 ≤ R.later.circle.γ)
    (hγ1 : R.later.circle.γ ≤ 3 / 4) :
    ∃ D : ClosedCutChoice S B,
      M.ψ '' D.edgeSet = M.ψ '' D.M₂ ∩ (S.stageProjW 1 ⁻¹'
        (S.chain.toChain.finalBase 1 ∩ edgeRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections) ∩
        {x | S.edgeHeightW x ≤ R.edgeLevel}) ∧
      M.ψ '' D.M₃ ⊆ S.stageProjW 0 ⁻¹' (S.chain.toChain.finalBase 0 ∩
        circleRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas) ∧
      M.ψ '' S.chain.zeroUnion ∪ M.ψ '' D.slimSet ∪ M.ψ '' D.M₂ = univ ∧
      ∀ j x, S.stageProjW j x =
        S.chain.toChain.laterTransport j (S.chain.toChain.stageMap j (M.ψ.symm x)) := by
  obtain ⟨D, -, -, hcov, hM3⟩ := exists_closedCutChoice
    (K := K) (T := T) (R := R) (W := W) (g := g) (M := M)
    (δ := δ) (εr := εr) (Λz := Λz) S B hεr hσc hγ hγ1
  refine ⟨D,
    ClosedCutChoice.edgeSet_W
      (K := K) (T := T) (R := R) (W := W) (g := g) (M := M)
      (δ := δ) (εr := εr) (Λz := Λz) (S := S) (B := B) D,
    ?_, ?_,
    ClosedChainOrientedRowsSource.stageProjW_ident
      (K := K) (T := T) (R := R) (W := W) (g := g) (M := M)
      (δ := δ) (εr := εr) (Λz := Λz) S B⟩
  · rintro _ ⟨x, hx, rfl⟩
    let P : M.X → Prop := fun p =>
      S.chain.toStageChainWithPlanes.cutQ 0 p ∈ S.chain.toChain.finalBase 0 ∩
        circleRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas
    have h : P x := hM3 hx
    change P (M.ψ.symm (M.ψ x))
    exact (congrArg P (M.ψ.symm_apply_apply x)).mpr h
  · rw [← image_union, ← image_union, hcov, image_univ]
    exact M.ψ.surjective.range_eq

end DifferentialGeometry.Geometry.Collapse
