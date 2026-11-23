module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsB
public import DifferentialGeometry.Geometry.Fibration.StageChainCutChoice
public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeSublevel
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransport
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkRelations

@[expose] public section

set_option autoImplicit false

noncomputable section

section MoveStaticRegisterChainCutChoice

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

structure ClosedCutChoice {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    extends StageChainCutChoice S.chain.toStageChainWithPlanes

theorem exists_closedCutChoice {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S) (hεr : εr < 1 / 2)
    (hσc : R.later.err.co.qe ≤ 1 / 2) (hγ : 0 ≤ R.later.circle.γ)
    (hγ1 : R.later.circle.γ ≤ 3 / 4) :
    ∃ D : ClosedCutChoice S B,
      D.slimSet = (interior S.chain.zeroUnion)ᶜ ∩
        S.chain.slimMap ⁻¹' D.K₃.carrier ∧
      IsCompact D.slimSet ∧ S.chain.zeroUnion ∪ D.slimSet ∪ D.M₂ = univ ∧
      D.M₃ ⊆ {x | S.chain.toStageChainWithPlanes.cutQ 0 x ∈ S.chain.toChain.finalBase 0 ∩
        circleRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas} := by
  exact (S.chain.exists_cutChoice hεr hσc hγ hγ1).elim
    (fun D hD => ⟨{ toStageChainCutChoice := D }, hD⟩)

end DifferentialGeometry.Geometry.Collapse

end MoveStaticRegisterChainCutChoice

section MoveStaticRegisterChainLinkValues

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

end MoveStaticRegisterChainLinkValues

section MoveStaticRegisterChainCutRowsLink

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
  (S : ClosedChainOrientedRowsSource K R M δ εr Λz)

abbrev ZeroCentreIndex : Type :=
  S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero.finite_centres.toFinset

def zeroDomain (k : S.ZeroCentreIndex) : Set M.X :=
  zspDomain S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
    S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero k S.chain.toChain.E

def zeroInnerBall (k : S.ZeroCentreIndex) : Set M.X :=
  closedBall (S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero.zero k.1
      ((Set.Finite.mem_toFinset _).mp k.2)).center
    (38 / 100 * (S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero.zero k.1
      ((Set.Finite.mem_toFinset _).mp k.2)).radius)

def zeroOuterBall (k : S.ZeroCentreIndex) : Set M.X :=
  ball (S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero.zero k.1
      ((Set.Finite.mem_toFinset _).mp k.2)).center
    (42 / 100 * (S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero.zero k.1
      ((Set.Finite.mem_toFinset _).mp k.2)).radius)

def zero (k : S.ZeroCentreIndex) : M.X → ℝ := fun z =>
  ((S.chain.toChain.E z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
    (S.chain.toChain.E z (.inr (.inr (.inr (.inl k))))).snd - 2 / 5

end ClosedChainOrientedRowsSource

structure ClosedRowsLinkAtChoice {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (D : ClosedCutChoice S B) (Rw : Rows W (BoundaryTori.empty W)) : Prop where
  zero : ZeroLink M.ψ.toEquiv Rw.zero S.zeroDomain S.zeroInnerBall S.zeroOuterBall S.zero
  slim : SlimLink M.ψ.toEquiv Rw.slim
    (fun c : Component D.D₃.carrier => S.chain.slimMap ⁻¹' c.1) D.slimSet
  edge : EdgeLink M.ψ.toEquiv Rw.edge (S.chain.toStageChainWithPlanes.cutQ 1)
    S.toE.toRowsSource.height R.edgeLevel D.edgeBaseOpen D.C₂ D.edgeSource D.edgeSet
  circle : CircleLink M.ψ.toEquiv Rw.circle (S.chain.toStageChainWithPlanes.cutQ 0)
    D.circleBaseOpen D.C₁ D.circleSource D.M₃
  regions : RegionsLink M.ψ.toEquiv Rw S.chain.toStageChainWithPlanes.outsideZeroUnionInterior D.M₂ D.M₃

def ClosedRowsLink {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (Rw : Rows W (BoundaryTori.empty W)) : Prop :=
  ∃ D : ClosedCutChoice S B, ClosedRowsLinkAtChoice S B D Rw

namespace ClosedRowsLinkAtChoice

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
  {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
  {D : ClosedCutChoice S B} {Rw : Rows W (BoundaryTori.empty W)}

theorem link (L : ClosedRowsLinkAtChoice S B D Rw) : ClosedRowsLink S B Rw :=
  ⟨D, L⟩

theorem circle_region_subset (L : ClosedRowsLinkAtChoice S B D Rw)
    (hM3 : D.M₃ ⊆ {x : M.X | S.chain.toStageChainWithPlanes.cutQ 0 x ∈ S.chain.toChain.finalBase 0 ∩
      circleRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas}) :
    Rw.circle.region ⊆ S.stageProjW 0 ⁻¹' (S.chain.toChain.finalBase 0 ∩
      circleRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas) := by
  obtain ⟨ι, -, -, -, -, -, -, hreg⟩ := L.circle
  exact hreg.subset.trans ((Set.image_mono hM3).trans
    (M.ψ.image_eq_preimage_symm (S.chain.toStageChainWithPlanes.cutQ 0 ⁻¹' _)).subset)

end ClosedRowsLinkAtChoice

end DifferentialGeometry.Geometry.Collapse

end MoveStaticRegisterChainCutRowsLink

end
