module

public import DifferentialGeometry.Geometry.Collapse.Fibration.CloudManifoldTangent
public import DifferentialGeometry.Analysis.InnerProductSpace.RetainedCoordinateOrthogonalGraph
public import DifferentialGeometry.Analysis.InnerProductSpace.Projection.Basic
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainPlateau
public import DifferentialGeometry.Analysis.InnerProductSpace.AdjustmentMapBounds
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCurvatureEdgeSections

public section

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

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem isOpen_gafStagePlateau_zero (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ
    b s b' s' ε γc βc Lmax τ γ δ εr e T V) : IsOpen (gafStagePlateau P 0) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨j, hpj, hη⟩ := hp
  have hj : j.1 ∈ P.toLocalChartFamily.circle.centres := (Set.Finite.mem_toFinset _).mp j.2
  have hρj := hρ j.1
  have hlip : LipschitzOnWith (Real.toNNReal (2 / ρ j.1))
      (cgpCoord P.toLocalChartFamily P.zero (.inl j)) (ball j.1 (200 * ρ j.1)) := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy w hw => ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
    exact cgpCircleCoord_lipschitz P.toLocalChartFamily hj y hy w hw
  have hU : IsOpen (ball j.1 (200 * ρ j.1) ∩
      cgpCoord P.toLocalChartFamily P.zero (.inl j) ⁻¹' ball (0 : ℝ²) 6) :=
    hlip.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ball
  refine Filter.mem_of_superset (hU.mem_nhds ⟨hpj, by rwa [mem_preimage, mem_ball_zero_iff]⟩)
    fun q hq => ?_
  exact ⟨j, hq.1, by simpa [mem_ball_zero_iff] using hq.2⟩

theorem isOpen_gafStagePlateau_one (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ
    b s b' s' ε γc βc Lmax τ γ δ εr e T V) : IsOpen (gafStagePlateau P 1) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨j, hpj, hη, ht⟩ := hp
  have hj : j.1 ∈ P.edge.centres := (Set.Finite.mem_toFinset _).mp j.2
  have hU : IsOpen ((ball j.1 (100 * Δ * ρ j.1) ∩
      P.edge.coord j.1 ⁻¹' Ioo (-(6 * Δ)) (6 * Δ)) ∩
        cgpHeight P.toLocalChartFamily ⁻¹' Iio (6 * Δ)) :=
    ((P.toLocalChartFamily.edge.contMDiffOn_coord hj).continuousOn.isOpen_inter_preimage
      isOpen_ball isOpen_Ioo).inter (isOpen_Iio.preimage (continuous_cgpHeight _))
  refine Filter.mem_of_superset (hU.mem_nhds ⟨⟨hpj, abs_lt.mp hη⟩, ht⟩) fun q hq => ?_
  exact ⟨j, hq.1.1, abs_lt.mpr hq.1.2, hq.2⟩

theorem isOpen_gafStagePlateau_two (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ
    b s b' s' ε γc βc Lmax τ γ δ εr e T V) : IsOpen (gafStagePlateau P 2) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨j, hpj, hη⟩ := hp
  have hball : ball j.1 (1000000 * Δ * ρ j.1) = ball j.1 (10 ^ 6 * Δ * ρ j.1) := by norm_num
  have hU : IsOpen (ball j.1 (1000000 * Δ * ρ j.1) ∩
      (P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord ⁻¹'
        Ioo (-(6 * (10 ^ 5 * Δ))) (6 * (10 ^ 5 * Δ))) := by
    rw [hball]
    exact (SlimCentre.contMDiffOn_coord _).continuousOn.isOpen_inter_preimage isOpen_ball
      isOpen_Ioo
  refine Filter.mem_of_superset (hU.mem_nhds ⟨hpj, abs_lt.mp hη⟩) fun q hq => ?_
  exact ⟨j, hq.1, abs_lt.mpr hq.2⟩

theorem isOpen_gafStagePlateau (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s'
    ε γc βc Lmax τ γ δ εr e T V) (st : Fin 3) : IsOpen (gafStagePlateau P st) := by
  fin_cases st
  · exact isOpen_gafStagePlateau_zero P
  · exact isOpen_gafStagePlateau_one P
  · exact isOpen_gafStagePlateau_two P

namespace StageChain

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem stageMap_eventuallyEq (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    {st : Fin 3}
    {O : CloudManifold (gafStageDim st) Kj (Ξ st) (cw st) (gafCloud P.toLocalChartFamily P.zero st)
      (gafCloudEnlarged P.toLocalChartFamily P.zero st) (fun x => S st * ρ (C.sel st x))
      (C.plane st)}
    (hO : C.slot st = .active O) {p : X} (hp : p ∈ gafStagePlateau P.toLocalChartAtlas st) :
    C.stageMap st =ᶠ[𝓝 p] fun q => (gafStageQ P.toLocalChartFamily P.zero st).starProjection
      (O.ambient ((gafStageQ P.toLocalChartFamily P.zero st).starProjection
        (C.stageIn st q))) := by
  filter_upwards [(isOpen_gafStagePlateau P.toLocalChartAtlas st).mem_nhds hp] with q hq
  have h1 := C.cutoff_eq_one_of_plateau hq
  rw [stageMap, C.stageOut_eq_adjust st q,
    starProjection_adjustmentMap_of_apply_eq_one _ (C.slot st).map _ h1, hO]
  rfl

end StageChain

end DifferentialGeometry.Geometry.Collapse
