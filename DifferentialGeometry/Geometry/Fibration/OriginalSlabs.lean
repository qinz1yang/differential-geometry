module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyZeroSublevelTypesPEmpty
public import DifferentialGeometry.Geometry.Collapse.LocalExport.OriginalSlabCompactness
public import DifferentialGeometry.Geometry.Fibration.BlockBudgets
public import DifferentialGeometry.Geometry.Fibration.SlimSlabs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Family

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem LocalChartFamilyWithZeroSublevelTypes.circle_closedSlab_normalized
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) {j : X} (hj : j ∈ P.circle.centres) {a : ℝ} (ha : a < 100) :
    IsCompact {x | x ∈ @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))).toPseudoMetricSpace j 200 ∧
        ‖cgpCircleCoord P.toLocalChartFamily j hj x‖ ≤ a} ∧
      {x | x ∈ @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))).toPseudoMetricSpace j 200 ∧
          ‖cgpCircleCoord P.toLocalChartFamily j hj x‖ ≤ a} ⊆
        @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))).toPseudoMetricSpace j 102 ∧
      cgpCircleCoord P.toLocalChartFamily j hj ''
          {x | x ∈ @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))).toPseudoMetricSpace j 200 ∧
            ‖cgpCircleCoord P.toLocalChartFamily j hj x‖ ≤ a} = closedBall 0 a ∧
      ContinuousOn (cgpCircleCoord P.toLocalChartFamily j hj)
        (@ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))).toPseudoMetricSpace j 200) := by
  have hc0 := P.circle.chart_center j hj
  let c := P.circle.chart j hj
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  have hc : c.center = j := hc0
  have h1 := c.isCompact_closedSlab ha
  have h2 := c.closedSlab_subset_ball ha
  have h3 := c.coord_image_closedSlab ha
  have h4 := c.contMDiffOn_coord.continuousOn
  rw [hc] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem LocalChartFamilyWithZeroSublevelTypes.circle_closedSlab
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) {j : X} (hj : j ∈ P.circle.centres) {a : ℝ} (ha : a < 100) :
    IsCompact {x | x ∈ ball j (200 * ρ j) ∧ ‖cgpCircleCoord P.toLocalChartFamily j hj x‖ ≤ a} ∧
      {x | x ∈ ball j (200 * ρ j) ∧ ‖cgpCircleCoord P.toLocalChartFamily j hj x‖ ≤ a} ⊆
        ball j (102 * ρ j) ∧
      cgpCircleCoord P.toLocalChartFamily j hj ''
          {x | x ∈ ball j (200 * ρ j) ∧ ‖cgpCircleCoord P.toLocalChartFamily j hj x‖ ≤ a} =
        closedBall 0 a := by
  have hr := hρ j
  have hball200 : @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hr)).toPseudoMetricSpace j 200 =
      @ball X mX.toPseudoMetricSpace j (200 * ρ j) := by
    have h := MetricSpace.rescale_ball (m := mX) (ρ j)⁻¹ (inv_pos.mpr hr) j (200 * ρ j)
    have hrad : (ρ j)⁻¹ * (200 * ρ j) = 200 := by field_simp
    simpa [hrad] using h
  have hball102 : @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hr)).toPseudoMetricSpace j 102 =
      @ball X mX.toPseudoMetricSpace j (102 * ρ j) := by
    have h := MetricSpace.rescale_ball (m := mX) (ρ j)⁻¹ (inv_pos.mpr hr) j (102 * ρ j)
    have hrad : (ρ j)⁻¹ * (102 * ρ j) = 102 := by field_simp
    simpa [hrad] using h
  obtain ⟨-, h2, h3, -⟩ := P.circle_closedSlab_normalized hj ha
  have hS : {x | x ∈ ball j (200 * ρ j) ∧ ‖cgpCircleCoord P.toLocalChartFamily j hj x‖ ≤ a} =
      {x | x ∈ @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hr)).toPseudoMetricSpace j 200 ∧
        ‖cgpCircleCoord P.toLocalChartFamily j hj x‖ ≤ a} := by
    ext x
    exact and_congr_left' (Set.ext_iff.mp hball200 x).symm
  have hsub : {x | x ∈ ball j (200 * ρ j) ∧
      ‖cgpCircleCoord P.toLocalChartFamily j hj x‖ ≤ a} ⊆ closedBall j (102 * ρ j) := by
    intro x hx
    rw [hS] at hx
    exact mem_closedBall.mpr
      ((Set.ext_iff.mp hball102 x).mp (h2 hx)).le
  have hcont : ContinuousOn (cgpCircleCoord P.toLocalChartFamily j hj)
      (closedBall j (102 * ρ j)) :=
    (cgpCircleCoord_contMDiffOn P.toLocalChartFamily hj).continuousOn.mono
      (closedBall_subset_ball (by nlinarith [hρ j]))
  have hclosed : IsClosed (closedBall j (102 * ρ j) ∩
      cgpCircleCoord P.toLocalChartFamily j hj ⁻¹' closedBall 0 a) :=
    hcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_closedBall
  have hEq : {x | x ∈ ball j (200 * ρ j) ∧
      ‖cgpCircleCoord P.toLocalChartFamily j hj x‖ ≤ a} =
      closedBall j (102 * ρ j) ∩
        cgpCircleCoord P.toLocalChartFamily j hj ⁻¹' closedBall 0 a := by
    ext x
    constructor
    · intro hx
      refine ⟨hsub hx, ?_⟩
      rw [mem_preimage, mem_closedBall, dist_zero_right]
      exact hx.2
    · rintro ⟨hx102, hxcoord⟩
      rw [mem_preimage, mem_closedBall, dist_zero_right] at hxcoord
      exact ⟨closedBall_subset_ball (by nlinarith [hρ j]) hx102, hxcoord⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hEq]
    simpa using isCompact_univ.inter_right hclosed
  · intro x hx
    rw [hS] at hx
    exact (Set.ext_iff.mp hball102 x).mp (h2 hx)
  · rw [hS]
    exact h3

theorem LocalChartFamilyWithZeroSublevelTypes.isCompact_iUnion_circle_closedSlab
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) {a : ℝ} (ha : a < 100) :
    IsCompact (⋃ j : P.circle.centres,
      {x | x ∈ ball j.1 (200 * ρ j.1) ∧ ‖cgpCircleCoord P.toLocalChartFamily j.1 j.2 x‖ ≤ a}) := by
  have := P.circle.finite_centres.to_subtype
  exact isCompact_iUnion fun j => (P.circle_closedSlab j.2 ha).1

theorem LocalChartFamilyWithZeroSublevelTypes.circle_closedSlab_cthickening
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) {j : X} (hj : j ∈ P.circle.centres) :
    IsCompact {x | x ∈ ball j (200 * ρ j) ∧
        ‖cgpCircleCoord P.toLocalChartFamily j hj x‖ ≤ 401 / 100} ∧
      {x | x ∈ ball j (200 * ρ j) ∧ ‖cgpCircleCoord P.toLocalChartFamily j hj x‖ ≤ 401 / 100} ⊆
        ball j (102 * ρ j) ∧
      IsOpen {x | x ∈ ball j (200 * ρ j) ∧ ‖cgpCircleCoord P.toLocalChartFamily j hj x‖ < 5} ∧
      ∃ δ, 0 < δ ∧ cthickening δ
          {x | x ∈ ball j (200 * ρ j) ∧ ‖cgpCircleCoord P.toLocalChartFamily j hj x‖ ≤ 401 / 100} ⊆
        {x | x ∈ ball j (200 * ρ j) ∧ ‖cgpCircleCoord P.toLocalChartFamily j hj x‖ < 5} := by
  have hr := hρ j
  have hball200 : @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hr)).toPseudoMetricSpace j 200 =
      @ball X mX.toPseudoMetricSpace j (200 * ρ j) := by
    have h := MetricSpace.rescale_ball (m := mX) (ρ j)⁻¹ (inv_pos.mpr hr) j (200 * ρ j)
    have hrad : (ρ j)⁻¹ * (200 * ρ j) = 200 := by field_simp
    simpa [hrad] using h
  obtain ⟨hQ, hsub, -⟩ := P.circle_closedSlab hj (a := 401 / 100) (by norm_num)
  obtain ⟨-, -, -, h4⟩ := P.circle_closedSlab_normalized hj (a := 401 / 100) (by norm_num)
  have hball : ball j (200 * ρ j) =
      @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hr)).toPseudoMetricSpace j 200 := by
    ext x
    exact (Set.ext_iff.mp hball200 x).symm
  have hcont : ContinuousOn (cgpCircleCoord P.toLocalChartFamily j hj) (ball j (200 * ρ j)) := by
    rw [hball]
    exact h4
  have hY : IsOpen
      {x | x ∈ ball j (200 * ρ j) ∧ ‖cgpCircleCoord P.toLocalChartFamily j hj x‖ < 5} :=
    hcont.norm.isOpen_inter_preimage isOpen_ball isOpen_Iio
  refine ⟨hQ, hsub, hY, ?_⟩
  exact hQ.exists_cthickening_subset_open hY fun x hx => ⟨hx.1, by linarith [hx.2]⟩

theorem LocalChartFamilyWithZeroSublevelTypes.slim_coord_image_closedSlab
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) {j : X} (hj : j ∈ P.slim.centres) {a : ℝ} (ha : a ≤ 905 * 10 ^ 3 * Δ) :
    (P.slim.centre j hj).coord ''
        {x | x ∈ ball j (10 ^ 6 * Δ * ρ j) ∧ |(P.slim.centre j hj).coord x| ≤ a} =
      Icc (-a) a := by
  have hr := hρ j
  have hball1e6 : @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hr)).toPseudoMetricSpace j (10 ^ 6 * Δ) =
      @ball X mX.toPseudoMetricSpace j ((10 ^ 6 * Δ) * ρ j) := by
    have h := MetricSpace.rescale_ball (m := mX) (ρ j)⁻¹ (inv_pos.mpr hr) j ((10 ^ 6 * Δ) * ρ j)
    have hrad : (ρ j)⁻¹ * ((10 ^ 6 * Δ) * ρ j) = (10 ^ 6 * Δ) := by field_simp
    simpa [hrad] using h
  have hS : {x | x ∈ ball j (10 ^ 6 * Δ * ρ j) ∧ |(P.slim.centre j hj).coord x| ≤ a} =
      {x | x ∈ @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hr)).toPseudoMetricSpace j (10 ^ 6 * Δ) ∧
        |(P.slim.centre j hj).coord x| ≤ a} := by
    ext x
    exact and_congr_left' (Set.ext_iff.mp hball1e6 x).symm
  rw [hS]
  let c := P.slim.centre j hj
  let Pk := c.zeroLevelChart
  let iZ := c.instZ
  let hMc : CompleteSpace X := complete_of_compact
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  exact Pk.coord_image_closedSlab ha

theorem LocalChartFamilyWithZeroSublevelTypes.slim_closedSlab_cthickening
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) (hΔ : 0 < Δ) {j : X} (hj : j ∈ P.slim.centres) :
    IsCompact {x | x ∈ ball j (10 ^ 6 * Δ * ρ j) ∧
        |(P.slim.centre j hj).coord x| ≤ 401 / 100 * (10 ^ 5 * Δ)} ∧
      {x | x ∈ ball j (10 ^ 6 * Δ * ρ j) ∧
          |(P.slim.centre j hj).coord x| ≤ 401 / 100 * (10 ^ 5 * Δ)} ⊆
        ball j (91 / 100 * (10 ^ 6 * Δ) * ρ j) ∧
      IsOpen {x | x ∈ ball j (10 ^ 6 * Δ * ρ j) ∧
        |(P.slim.centre j hj).coord x| < 5 * (10 ^ 5 * Δ)} ∧
      ∃ δ, 0 < δ ∧ cthickening δ {x | x ∈ ball j (10 ^ 6 * Δ * ρ j) ∧
          |(P.slim.centre j hj).coord x| ≤ 401 / 100 * (10 ^ 5 * Δ)} ⊆
        {x | x ∈ ball j (10 ^ 6 * Δ * ρ j) ∧
          |(P.slim.centre j hj).coord x| < 5 * (10 ^ 5 * Δ)} := by
  have hQ : IsCompact {x | x ∈ ball j (10 ^ 6 * Δ * ρ j) ∧
      |(P.slim.centre j hj).coord x| ≤ 401 / 100 * (10 ^ 5 * Δ)} :=
    isCompact_slimSlab P.toLocalChartFamily hΔ
      ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩ (by nlinarith)
  have hY : IsOpen {x | x ∈ ball j (10 ^ 6 * Δ * ρ j) ∧
      |(P.slim.centre j hj).coord x| < 5 * (10 ^ 5 * Δ)} :=
    ((P.slim.centre j hj).contMDiffOn_coord.continuousOn.abs).isOpen_inter_preimage isOpen_ball
      isOpen_Iio
  refine ⟨hQ, fun x hx => (P.slim.centre j hj).dist_lt_of_abs_coord_le hx.1
    (hx.2.trans (by nlinarith)), hY, ?_⟩
  exact hQ.exists_cthickening_subset_open hY fun x hx => ⟨hx.1, by nlinarith [hx.2]⟩

end Family

section Consumer

local instance instMetricSpacePEmpty : MetricSpace PEmpty.{1} :=
  (MetricSpace.induced (PEmpty.elim : PEmpty.{1} → ℝ) (fun x => x.elim)
    inferInstance).replaceTopology (by ext s; simp only [Set.eq_empty_of_isEmpty s, isOpen_empty])

local instance instChartedSpacePEmpty : ChartedSpace E3 PEmpty.{1} :=
  ChartedSpace.empty E3 PEmpty.{1}

theorem original_slabs_pempty (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ) (hΔ : 0 < Δ) :
    ∃ P : LocalChartFamilyWithZeroSublevelTypes PEmpty.{1} metricPEmpty (fun a => a.elim) (fun a => a.elim)
        (fun a => a.elim) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
        manifoldOrientationPEmpty,
      IsCompact (⋃ j : P.circle.centres, {x | x ∈ ball j.1 (200 * (fun a : PEmpty.{1} => a.elim)
        j.1) ∧ ‖cgpCircleCoord P.toLocalChartFamily j.1 j.2 x‖ ≤ 401 / 100}) ∧
      (∀ j (hj : j ∈ P.slim.centres), ∃ δ, 0 < δ ∧ cthickening δ
          {x | x ∈ ball j (10 ^ 6 * Δ * (fun a : PEmpty.{1} => a.elim) j) ∧
            |(P.slim.centre j hj).coord x| ≤ 401 / 100 * (10 ^ 5 * Δ)} ⊆
        {x | x ∈ ball j (10 ^ 6 * Δ * (fun a : PEmpty.{1} => a.elim) j) ∧
          |(P.slim.centre j hj).coord x| < 5 * (10 ^ 5 * Δ)}) := by
  obtain ⟨P⟩ := nonempty_localChartFamilyWithZeroSublevelTypes_pempty Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax
    τ γ δ εr e T V vs ζ Λz manifoldOrientationPEmpty
  exact ⟨P, P.isCompact_iUnion_circle_closedSlab (by norm_num),
    fun j hj => (P.slim_closedSlab_cthickening hΔ hj).2.2.2⟩

end Consumer

end DifferentialGeometry.Geometry.Collapse
