module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsB
public import DifferentialGeometry.Geometry.Fibration.StageChainCutChoice
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChain.CutCore
public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeSublevel
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransport
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkRelations
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStage
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsE
public import DifferentialGeometry.Geometry.Collapse.EdgeStageGeometry
public import DifferentialGeometry.Topology.Manifold.LinearChartSurjectivity

@[expose] public section

set_option autoImplicit false

noncomputable section

section MoveStaticRegisterChainRowsLink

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

def ClosedCutChoice.edgeSourceU {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    (D : ClosedCutChoice S B) : Set M.X :=
  gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas 1 ∩ D.edgeSource

structure ClosedRowsLinkAt {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (D : ClosedCutChoice S B) (Rw : Rows W (BoundaryTori.empty W)) : Prop where
  zero : ZeroLink M.ψ.toEquiv Rw.zero S.zeroDomain S.zeroInnerBall S.zeroOuterBall S.zero
  slim : SlimLink M.ψ.toEquiv Rw.slim
    (fun c : Component D.D₃.carrier => S.chain.slimMap ⁻¹' c.1) D.slimSet
  edge : EdgeLinkU M.ψ.toEquiv Rw.edge (S.chain.toStageChainWithPlanes.cutQ 1)
    S.toE.toRowsSource.height R.edgeLevel D.edgeBaseOpen D.C₂
    (gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas 1) D.edgeSet
  circle : CircleLink M.ψ.toEquiv Rw.circle (S.chain.toStageChainWithPlanes.cutQ 0)
    D.circleBaseOpen D.C₁ D.circleSource D.M₃
  regions : RegionsLink M.ψ.toEquiv Rw S.chain.toStageChainWithPlanes.outsideZeroUnionInterior D.M₂ D.M₃

def closedRowsLink {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (Rw : Rows W (BoundaryTori.empty W)) : Prop :=
  ∃ D : ClosedCutChoice S B, ClosedRowsLinkAt S B D Rw

end DifferentialGeometry.Geometry.Collapse

end MoveStaticRegisterChainRowsLink

section MoveStaticRegisterChainEdpE

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedStaticRegister

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}

theorem collar_le
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (R : ClosedStaticRegister (earlyDataShared K) T) :
    0 < R.later.circle.γc ∧ R.later.circle.γc < 1 / 100 ∧ R.later.circle.βc < 1 / 100000 := by
  have hg := hT.complete_caps.2.2.1
  have hγc : R.later.circle.γc < 1 / 100 := by
    have h1 := R.later.γc_lt.trans_le (hg.circleUp_le _ _ _ _ _)
    exact h1.trans_le (min_le_right _ _)
  have h3 := R.later.three_mul_βc_lt_β₂
  have h6 := R.later.β₂_lt_audit
  refine ⟨R.later.γc_pos, hγc, ?_⟩
  norm_num at h6 ⊢
  linarith only [h3, h6]

theorem eps_lt
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (R : ClosedStaticRegister (earlyDataShared K) T) :
    R.later.err.co.ε < R.later.circle.γc / 2000 ∧ R.later.err.co.ε < 1 := by
  have hrows := hT.complete_caps.2.2.2
  have hsc : ClosedStrategyBelow T (scaleStrategy (earlyDataShared K)) :=
    hrows.transitive ((ClosedStaticThresholds.inf_below_left _ _).transitive
      (ClosedStaticThresholds.inf_below_left _ _))
  have hb := (closedScaleBudget_of_below hsc R).2.2.2.1
  have hΔΛ : 0 ≤ 300 * R.later.excl.Δ * R.later.scale.Λ :=
    mul_nonneg (mul_nonneg (by norm_num) R.later.Δ_pos.le) R.later.Λ_pos.le
  have hsq := Real.sqrt_nonneg (504000 / R.later.excl.Δ + 3780 * R.later.err.bd.τ)
  have hε := R.later.ε_pos
  have hγc := (collar_le (K := K) (T := T) hT R).2.1
  constructor <;> linarith only [hb, hΔΛ, hsq, hε, hγc]

theorem edpE_numerics
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (R : ClosedStaticRegister (earlyDataShared K) T) :
    0 ≤ stageCwAt R.stage 0 ∧
      R.stage.Sig 0 ≤ (earlyDataShared K).Ξ 0 (R.stage.Γ 0) / 10000 ∧
      R.stage.c 2 < 1 / 100000 ∧
      100 * (gafDerivativeBound + 1) *
          (1 + gafCutoffConstant + 1 * stageCwAt R.stage 0 / R.stage.Sig 0) *
          R.later.scale.Λ * R.later.excl.Δ < 1 / 1000000 ∧
      0 ≤ R.later.err.co.ε ∧ R.later.err.co.ε < 1 ∧ 0 < R.later.circle.γc ∧
      R.later.circle.γc ≤ 1 / 100 ∧ R.later.circle.βc ≤ 1 / 100000 := by
  have hcollar := collar_le (K := K) (T := T) hT R
  exact ⟨stageCwAt_nonneg R.stage 0, R.stage.sig_zero_le,
    R.stage.c_two_bounds.2.2.1,
    chain_scale_small (K := K) (T := T) hNb hcw R, R.later.ε_pos.le,
    (eps_lt (K := K) (T := T) hT R).2, hcollar.1, hcollar.2.1.le, hcollar.2.2.le⟩

end ClosedStaticRegister

namespace ClosedChainERowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

theorem rim_rank
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (S : ClosedChainERowsSource K R M δ εr Λz) {j : M.X}
    (hj : j ∈ S.F.family.edge.centres) (p : M.X)
    (hp : p ∈ ball j (100 * R.later.excl.Δ * S.F.ρ j))
    (hη : |S.F.family.edge.coord j p| < 5 * R.later.excl.Δ)
    (ht : S.F.family.edge.smoothing p / S.F.ρ p < 5 * R.later.excl.Δ)
    (hg : |EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector S.F.family.toLocalChartFamily
      S.F.family.zero ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩ (S.chain.toChain.E p)) /
        S.F.ρ j| < 4 * R.later.excl.Δ)
    (hT4 : S.toRowsSource.height p = 4 * R.later.excl.Δ) :
    Function.Surjective (mvfderiv 𝓘(ℝ, E3) (Comparison.Toponogov.edgeReferenceCoordinates
      ![fun z => EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector S.F.family.toLocalChartFamily
          S.F.family.zero ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩ (S.chain.toChain.E z)) /
            S.F.ρ j, S.toRowsSource.height]) p) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := R.edpE_numerics hT hNb hcw
  have hrank := S.chain.toChain.edge_vertical_rank (L := S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections)
    h1 h2 h3 h4 h5 h6 h7 h8 h9 hj
  rw [S.height_fun] at hT4 ⊢
  exact (hrank p hp hη ht hg hT4).2.2.2.1

end ClosedChainERowsSource

end DifferentialGeometry.Geometry.Collapse

end MoveStaticRegisterChainEdpE

section MoveCircleStageGeometry

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
  (S : ClosedChainOrientedRowsSource K R M δ εr Λz)

abbrev circleDomain : Set M.X :=
  gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas 0

def circleParent : TopologicalSpace.Opens W.Carrier :=
  ⟨M.ψ '' S.circleDomain,
    M.ψ.toHomeomorph.isOpenMap _ (isOpen_gafStageDomain5 _ 0)⟩

theorem mem_circleParent {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {x : W.Carrier} :
    x ∈ S.circleParent ↔ M.ψ.symm x ∈ S.circleDomain := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rwa [M.ψ.symm_apply_apply]
  · intro h
    exact ⟨M.ψ.symm x, h, M.ψ.apply_symm_apply x⟩

theorem circleParent_interior : (S.circleParent : Set W.Carrier) ⊆ W.interior := by
  have : BoundarylessManifold W.model W.Carrier :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty M.boundary_empty
  intro x _
  exact BoundarylessManifold.isInteriorPoint

def circleProj (A : SmoothStageBases S) :
    C(S.circleParent, ↥(S.chain.toChain.finalBase 0)) where
  toFun x := ⟨S.stageProjW 0 x.1,
    A.proj.mapsTo_base 0 ((mem_circleParent (S := S)).1 x.2)⟩
  continuous_toFun :=
    ((S.stageProjW_smooth 0).continuous.comp continuous_subtype_val).subtype_mk _

theorem circleProj_smooth (A : SmoothStageBases S) :
    letI := A.circleChartedSpace
    ContMDiff W.model (𝓡 2) ∞ (S.circleProj A) := by
  let _ := A.circleChartedSpace
  have := A.circle_isManifold.1
  refine contMDiff_into_linear (W := S.chain.toChain.finalBase 0) ?_
    (S.circleProj A).continuous ?_
  · intro y
    let j := continuousLinearChartIndex (S.chain.toChain.finalBase 0)
      (fun j => markedCondition
        (gafCircleVector S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas j)
        (gafCircleMarker S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas j)
        (S.F.ρ j.1) 1) A.charts.circle_cover y
    refine ⟨(S.F.ρ j.1)⁻¹ • gafCircleVector
      S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas j, ?_⟩
    intro y' _
    rfl
  · exact (S.stageProjW_smooth 0).comp contMDiff_subtype_val

theorem circleProj_submersion (A : SmoothStageBases S) :
    letI := A.circleChartedSpace
    ∀ x : S.circleParent, Surjective (mfderiv W.model (𝓡 2) (S.circleProj A) x) := by
  let _ := A.circleChartedSpace
  have hman := A.circle_isManifold.1
  rintro ⟨y, hy⟩
  have hy' := hy
  obtain ⟨p, hp, hpx⟩ := hy'
  obtain ⟨j, hjb, hjc⟩ := hp
  obtain ⟨-, hsub⟩ := A.proj.circle_submersion j hjb hjc
  subst hpx
  let κ : S.blockSpace →L[ℝ] ℝ² := (S.F.ρ j.1)⁻¹ • gafCircleVector _ j
  have hg : MDifferentiableAt W.model 𝓘(ℝ, ℝ²) (fun y' => κ (S.stageProjW 0 y')) (M.ψ p) :=
    (κ.contDiff.contMDiff.comp (S.stageProjW_smooth 0) (M.ψ p)).mdifferentiableAt (by simp)
  have hgs := surjective_mfderiv_of_comp_surjective (ψ := (M.ψ : M.X → W.Carrier))
    (g := fun y' => κ (S.stageProjW 0 y')) p
    (f := fun q => κ (S.chain.toStageChainWithPlanes.cutQ 0 q))
    (fun q => congrArg κ (S.stageProjW_apply 0 q).symm) (M.ψ.mdifferentiable (by simp) p) hg
    hsub
  have hgs' := surjective_mfderiv_subtype_val (I := W.model) S.circleParent
    (g := fun z : S.circleParent =>
      κ ((S.circleProj A z : ↥(S.chain.toChain.finalBase 0)) : S.blockSpace))
    (f := fun y' => κ (S.stageProjW 0 y')) (fun _ => rfl) ⟨M.ψ p, hy⟩ hg hgs
  exact surjective_mfderiv_of_coord_surjective A.circle_isManifold.2.1 κ
    (S.circleProj_smooth A) ⟨M.ψ p, hy⟩ hgs'

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse

end MoveCircleStageGeometry

end
