module

public import DifferentialGeometry.Geometry.Operator.Gradient.RegularSublevel
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Thurston.FlatPrime
public import DifferentialGeometry.Geometry.Thurston.ProjectiveSumDihedral
public import DifferentialGeometry.Geometry.Thurston.SphericalProductUniversalCover
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.CompactnessData
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MobiusRefibration
public import DifferentialGeometry.Topology.VectorBundle.DiscCoreTransport
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationOpen
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.SublevelTypesCore
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MobiusBlockPresentation
public import DifferentialGeometry.Geometry.Comparison.Soul.PointOutwardNormalFlow
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalBundleRiemannian
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalFlowOpenCore
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem LocalChartFamilyWithZeroSublevelTypes.zero_sublevel_regular
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) {c : X} (hc : c ∈ P.zero.centres) {a : ℝ} (ha : a ∈ Icc (1 / 5 : ℝ) 2) :
    frontier {x | (P.zero.zero c hc).radial x ≤ a} = {x | (P.zero.zero c hc).radial x = a} ∧
    (∀ q, (P.zero.zero c hc).radial q = a →
      0 < mvfderiv 𝓘(ℝ, E3) (P.zero.zero c hc).radial q
        (gradFun (scaleMetric (((P.zero.zero c hc).radius)⁻¹ ^ 2)
          (pow_pos (inv_pos.mpr (P.zero.zero c hc).radius_pos) 2) g)
          (P.zero.zero c hc).radial q)) ∧
    (∀ x, dist x c < (a - e) * (P.zero.zero c hc).radius → (P.zero.zero c hc).radial x ≤ a) ∧
    (∀ x, (P.zero.zero c hc).radial x ≤ a → dist x c < (a + e) * (P.zero.zero c hc).radius) := by
  have hR := (P.zero.zero c hc).radius_pos
  have hcen := P.zero.zero_center c hc
  obtain ⟨hlip, -, hclose, -, -, -, -, -, -, -, ⟨O', hO'o, hO'sub, hO'sm, hne⟩, -⟩ :=
    (P.zero.zero c hc).radial_spec
  have hηc : Continuous (P.zero.zero c hc).radial :=
    @LipschitzWith.continuous X ℝ (mX.rescale ((P.zero.zero c hc).radius)⁻¹
      (inv_pos.mpr hR)).toPseudoEMetricSpace _ _ _ hlip
  have hlevel : ∀ q, (P.zero.zero c hc).radial q = a → q ∈ O' := fun q hq =>
    hO'sub (show (P.zero.zero c hc).radial q ∈ Icc (1 / 5 : ℝ) 2 by rw [hq]; exact ha)
  have hcl : ∀ x, |(P.zero.zero c hc).radial x - ((P.zero.zero c hc).radius)⁻¹ * dist x c| < e := by
    intro x
    have h1 := hclose x
    rw [@Metric.infDist_singleton X (mX.rescale ((P.zero.zero c hc).radius)⁻¹
      (inv_pos.mpr hR)).toPseudoMetricSpace] at h1
    have h2 : |(P.zero.zero c hc).radial x - ((P.zero.zero c hc).radius)⁻¹ *
        dist x (P.zero.zero c hc).center| < e := h1
    rw [hcen] at h2
    exact h2
  refine ⟨frontier_sublevel_eq_level_of_regular (I := 𝓘(ℝ, E3)) hηc fun q hq =>
      ⟨((hO'sm.contMDiffAt (hO'o.mem_nhds (hlevel q hq))).of_le (by norm_num)),
        mfderiv_ne_zero_of_gradFun_ne_zero _ (hne q (hlevel q hq))⟩,
    fun q hq => mvfderiv_gradFun_pos _ (hne q (hlevel q hq)), fun x hx => ?_, fun x hx => ?_⟩
  · have h1 := (abs_lt.mp (hcl x)).2
    have h2 : ((P.zero.zero c hc).radius)⁻¹ * dist x c < a - e := by
      rw [inv_mul_lt_iff₀ hR]
      linarith
    linarith
  · have h1 := (abs_lt.mp (hcl x)).1
    have h2 : ((P.zero.zero c hc).radius)⁻¹ * dist x c < a + e := by linarith
    rw [inv_mul_lt_iff₀ hR] at h2
    linarith

theorem LocalChartFamilyWithZeroSublevelTypes.zero_sublevel
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) {c : X} (hc : c ∈ P.zero.centres) :
    IsCompact {x | (P.zero.zero c hc).radial x ≤ 2 / 5} ∧
    frontier {x | (P.zero.zero c hc).radial x ≤ 2 / 5} =
      {x | (P.zero.zero c hc).radial x = 2 / 5} ∧
    (∀ q, (P.zero.zero c hc).radial q = 2 / 5 →
      0 < mvfderiv 𝓘(ℝ, E3) (P.zero.zero c hc).radial q
        (gradFun (scaleMetric (((P.zero.zero c hc).radius)⁻¹ ^ 2)
          (pow_pos (inv_pos.mpr (P.zero.zero c hc).radius_pos) 2) g)
          (P.zero.zero c hc).radial q)) ∧
    (∀ x, dist x c < (2 / 5 - e) * (P.zero.zero c hc).radius →
      (P.zero.zero c hc).radial x ≤ 2 / 5) ∧
    (∀ x, (P.zero.zero c hc).radial x ≤ 2 / 5 →
      dist x c < (2 / 5 + e) * (P.zero.zero c hc).radius) ∧
    (CompactModelSublevel oM (P.N (P.zero.zero c hc).model)
        {x | (P.zero.zero c hc).radial x ≤ 2 / 5} ∨
      PointSoulCoreSublevel (P.N (P.zero.zero c hc).model)
        {x | (P.zero.zero c hc).radial x ≤ 2 / 5} ∨
      CircleSoulCoreSublevel (P.N (P.zero.zero c hc).model)
        {x | (P.zero.zero c hc).radial x ≤ 2 / 5} ∨
      ProjectiveSoulCoreSublevel (P.N (P.zero.zero c hc).model)
        {x | (P.zero.zero c hc).radial x ≤ 2 / 5} ∨
      KleinSoulCoreSublevel (P.N (P.zero.zero c hc).model)
        {x | (P.zero.zero c hc).radial x ≤ 2 / 5}) ∧
    ({x | (P.zero.zero c hc).radial x ≤ 2 / 5} = univ ∨
      ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E3) 𝓘(ℝ, E3) X (P.N (P.zero.zero c hc).model) ∞,
        {x | (P.zero.zero c hc).radial x ≤ 2 / 5} ⊆ Ψ.source ∧
        IsClosed (Ψ '' {x | (P.zero.zero c hc).radial x ≤ 2 / 5}) ∧
        Ψ '' {x | (P.zero.zero c hc).radial x = 2 / 5} =
          frontier (Ψ '' {x | (P.zero.zero c hc).radial x ≤ 2 / 5})) := by
  have ha : (2 / 5 : ℝ) ∈ Icc (1 / 5 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hfr, htr, hin, hout⟩ := P.zero_sublevel_regular hc ha
  refine ⟨(P.isClosed_zero_sublevel hc (2 / 5)).isCompact, hfr, htr, hin, hout,
    P.zero_sublevel_types c hc (2 / 5) ha, ?_⟩
  rcases P.zero_sublevel_carrier hc ha with hu | ⟨Ψ, hΨs, hΨc, hΨf⟩
  · exact Or.inl hu
  · exact Or.inr ⟨Ψ, hΨs, hΨc, hfr ▸ hΨf⟩

end DifferentialGeometry.Geometry.Collapse

end

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem LocalChartFamilyWithZeroSublevelTypes.zero_face_type
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) {c : X} (hc : c ∈ P.zero.centres) {a : ℝ} (ha : a ∈ Icc (1 / 5 : ℝ) 2) :
    ({x | (P.zero.zero c hc).radial x ≤ a} = univ ∧ {x | (P.zero.zero c hc).radial x = a} = ∅) ∨
    Nonempty ({x | (P.zero.zero c hc).radial x = a} ≃ₜ Metric.sphere (0 : E3) 1) ∨
    Nonempty ({x | (P.zero.zero c hc).radial x = a} ≃ₜ
      (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))) := by
  have hfr := (P.zero_sublevel_regular hc ha).1
  rcases zero_sublevel_frontier_type (P.isClosed_zero_sublevel hc a)
      (P.zero_sublevel_types c hc a ha) with ⟨hu, he⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact Or.inl ⟨hu, hfr ▸ he⟩
  · exact Or.inr (Or.inl ⟨(Homeomorph.setCongr hfr.symm).trans e⟩)
  · exact Or.inr (Or.inr ⟨(Homeomorph.setCongr hfr.symm).trans e⟩)

theorem LocalChartFamilyWithZeroSublevelTypes.zero_face_empty_iff
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM} {c : X} {hc : c ∈ P.zero.centres} {a : ℝ} (ha : a ∈ Icc (1 / 5 : ℝ) 2) :
    {x | (P.zero.zero c hc).radial x = a} = ∅ ↔ {x | (P.zero.zero c hc).radial x ≤ a} = univ := by
  have hfr := (P.zero_sublevel_regular hc ha).1
  constructor
  · intro hemp
    rcases P.zero_face_type hc ha with ⟨hu, -⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact hu
    · obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : E3)) (r := 1)).mpr zero_le_one
      exact (Set.eq_empty_iff_forall_notMem.mp hemp _ (e.symm ⟨x, hx⟩).2).elim
    · exact (Set.eq_empty_iff_forall_notMem.mp hemp _ (e.symm (0, 0)).2).elim
  · intro hu
    rw [← hfr, hu, frontier_univ]

theorem LocalChartFamilyWithZeroSublevelTypes.zero_face_connected
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) {c : X} (hc : c ∈ P.zero.centres) {a : ℝ} (ha : a ∈ Icc (1 / 5 : ℝ) 2)
    (hne : {x | (P.zero.zero c hc).radial x = a}.Nonempty) :
    IsCompact {x | (P.zero.zero c hc).radial x = a} ∧
    IsConnected {x | (P.zero.zero c hc).radial x = a} ∧
    (Nonempty ({x | (P.zero.zero c hc).radial x = a} ≃ₜ Metric.sphere (0 : E3) 1) ∨
      Nonempty ({x | (P.zero.zero c hc).radial x = a} ≃ₜ
        (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))) := by
  have hfr := (P.zero_sublevel_regular hc ha).1
  have hcpt : IsCompact {x | (P.zero.zero c hc).radial x = a} := by
    rw [← hfr]
    exact isClosed_frontier.isCompact
  rcases P.zero_face_type hc ha with ⟨-, he⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · rw [he] at hne
    exact absurd hne not_nonempty_empty
  · refine ⟨hcpt, ?_, Or.inl ⟨e⟩⟩
    have hS : IsConnected (Metric.sphere (0 : E3) 1) :=
      isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
        0 zero_le_one
    have : ConnectedSpace (Metric.sphere (0 : E3) 1) := isConnected_iff_connectedSpace.mp hS
    exact isConnected_iff_connectedSpace.mpr (e.connectedSpace_iff.mpr this)
  · refine ⟨hcpt, ?_, Or.inr ⟨e⟩⟩
    exact isConnected_iff_connectedSpace.mpr (e.connectedSpace_iff.mpr inferInstance)

theorem LocalChartFamilyWithZeroSublevelTypes.zero_face_regular
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) {c : X} (hc : c ∈ P.zero.centres) :
    IsOpen {x | 1 / 5 < (P.zero.zero c hc).radial x ∧ (P.zero.zero c hc).radial x < 2} ∧
    (∀ a ∈ Ioo (1 / 5 : ℝ) 2, {x | (P.zero.zero c hc).radial x = a} ⊆
      {x | 1 / 5 < (P.zero.zero c hc).radial x ∧ (P.zero.zero c hc).radial x < 2}) ∧
    (∀ x, 1 / 5 < (P.zero.zero c hc).radial x → (P.zero.zero c hc).radial x < 2 →
      ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (P.zero.zero c hc).radial x ∧
      gradFun (scaleMetric (((P.zero.zero c hc).radius)⁻¹ ^ 2)
        (pow_pos (inv_pos.mpr (P.zero.zero c hc).radius_pos) 2) g)
        (P.zero.zero c hc).radial x ≠ 0) ∧
    ∀ x, (P.zero.zero c hc).radial x ∈ Icc (3 / 10 : ℝ) (4 / 5) →
      Calculus.annularCutoff Calculus.cutoffProfile ((P.zero.zero c hc).radial x) = 1 := by
  have hR := (P.zero.zero c hc).radius_pos
  obtain ⟨hlip, -, -, -, -, -, -, -, -, -, ⟨O', hO'o, hO'sub, hO'sm, hne⟩, -, -, -, -, -, hone,
    -⟩ :=
    (P.zero.zero c hc).radial_spec
  have hηc : Continuous (P.zero.zero c hc).radial :=
    @LipschitzWith.continuous X ℝ (mX.rescale ((P.zero.zero c hc).radius)⁻¹
      (inv_pos.mpr hR)).toPseudoEMetricSpace _ _ _ hlip
  refine ⟨(isOpen_lt continuous_const hηc).inter (isOpen_lt hηc continuous_const),
    fun a ha x hx => ⟨(show (P.zero.zero c hc).radial x = a from hx) ▸ ha.1,
      (show (P.zero.zero c hc).radial x = a from hx) ▸ ha.2⟩, fun x h1 h2 => ?_, hone⟩
  have hx : x ∈ O' := hO'sub ⟨h1.le, h2.le⟩
  exact ⟨(hO'sm.contMDiffAt (hO'o.mem_nhds hx)), hne x hx⟩

end DifferentialGeometry.Geometry.Collapse
