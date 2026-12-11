module

public import DifferentialGeometry.Geometry.Operator.Gradient.RegularSublevel
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Thurston.FlatPrime
public import DifferentialGeometry.Geometry.Thurston.ProjectiveSumDihedral
public import DifferentialGeometry.Geometry.Thurston.SphericalProductUniversalCover
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.CompactnessData
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MobiusRefibration
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationOpen
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.SublevelTypesCore
public import DifferentialGeometry.Geometry.Comparison.Soul.PointOutwardNormalFlow
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalBundleRiemannian
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalFlowOpenCore
public import DifferentialGeometry.Topology.VectorBundle.DiscCoreTransport
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLocalChartFamilyWithRankBound
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPairData

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Geometry.Metric.Approximation

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

structure BoundaryLocalChartFamilyWithZeroSublevelTypes (X : Type) [mX : MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [hXc : CompleteSpace X] [SigmaCompactSpace X]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ) (U₁ U₂ Ue₁ Ue₂ : Set X)
    (oM : ManifoldOrientation 𝓘(ℝ, E3) X 3)
    extends LocalChartFamilyWithRankBoundOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ where
  zero_sublevel_types : ∀ c (hc : c ∈ zero.centres), ∀ a ∈ Icc (1 / 5 : ℝ) 2,
    CompactModelSublevel oM (N (zero.zero c hc).model) {x | (zero.zero c hc).radial x ≤ a} ∨
    PointSoulCoreSublevel (N (zero.zero c hc).model) {x | (zero.zero c hc).radial x ≤ a} ∨
    CircleSoulCoreSublevel (N (zero.zero c hc).model) {x | (zero.zero c hc).radial x ≤ a} ∨
    ProjectiveSoulCoreSublevel (N (zero.zero c hc).model) {x | (zero.zero c hc).radial x ≤ a} ∨
    KleinSoulCoreSublevel (N (zero.zero c hc).model) {x | (zero.zero c hc).radial x ≤ a}
  weak_edge_density : ∀ p ∈ U₁, p ∈ SplittingRankStrata.scaledSplittingStratum.{0, 0} ρ hρ β 1 →
    ¬ (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
      Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
      Nonempty (@KleinerLottApproximation.KleinerLottApprox X (WithLp 2 (ℝ × Z))
        (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p (WithLp.toLp 2 ((0 : ℝ), z)) (β 1))) →
    ∀ q : X, @isEdgePoint.{0, 0} X (mX.rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) q Δ b' s' →
      dist q p < 10 * Δ * ρ p →
      ∃ a : X, @isEdgePoint.{0, 0} X (mX.rescale (ρ a)⁻¹ (inv_pos.mpr (hρ a))) a Δ b s ∧
        dist q a < ρ a

attribute [local instance] LocalChartFamilyWithZeroModelsOn.instMetricN LocalChartFamilyWithZeroModelsOn.instChartedN
  LocalChartFamilyWithZeroModelsOn.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem BoundaryLocalChartFamilyWithZeroSublevelTypes.isClosed_zero_sublevel
    (P : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM) {c : X} (hc : c ∈ P.zero.centres) (a : ℝ) :
    IsClosed {x | (P.zero.zero c hc).radial x ≤ a} := by
  obtain ⟨hlip, -⟩ := (P.zero.zero c hc).radial_spec
  exact isClosed_le (@LipschitzWith.continuous X ℝ (mX.rescale ((P.zero.zero c hc).radius)⁻¹
    (inv_pos.mpr (P.zero.zero c hc).radius_pos)).toPseudoEMetricSpace _ _ _ hlip) continuous_const

private theorem boundaryPacketsBFRZ_carrier_of_sublevel_types
    {M Nc : Type} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold 𝓘(ℝ, E3) ∞ M] [TopologicalSpace Nc] [ChartedSpace E3 Nc]
    (o : ManifoldOrientation 𝓘(ℝ, E3) M 3) {A : Set M} (hA : IsClosed A)
    (h : CompactModelSublevel o Nc A ∨ PointSoulCoreSublevel Nc A ∨
      CircleSoulCoreSublevel Nc A ∨ ProjectiveSoulCoreSublevel Nc A ∨
      KleinSoulCoreSublevel Nc A) :
    A = univ ∨ ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E3) 𝓘(ℝ, E3) M Nc ∞,
      A ⊆ Ψ.source ∧ IsClosed (Ψ '' A) ∧ Ψ '' frontier A = frontier (Ψ '' A) := by
  have hcarrier (Ψ : PartialDiffeomorph 𝓘(ℝ, E3) 𝓘(ℝ, E3) M Nc ∞)
      (hΨs : A ⊆ Ψ.source) (hcl : IsClosed (Ψ '' A)) :
      ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E3) 𝓘(ℝ, E3) M Nc ∞,
        A ⊆ Ψ.source ∧ IsClosed (Ψ '' A) ∧ Ψ '' frontier A = frontier (Ψ '' A) :=
    ⟨Ψ, hΨs, hcl,
      Operator.partialDiffeomorph_image_frontier_of_subset_source Ψ hA hΨs hcl⟩
  rcases h with ⟨hu, -⟩ |
      ⟨F, i1, i2, i3, V', j1, j2, j3, j4, j5, j6, j7, D, -, T₀, -, Ψ, hΨs, hΨi, -⟩ |
      ⟨F, i1, i2, i3, V', j1, j2, j3, j4, j5, j6, j7, D, -, T₀, -, Ψ, hΨs, hΨi, -⟩ |
      ⟨B, k1, k2, k3, k4, k5, k6, F, i1, i2, i3, V', j1, j2, j3, j4, j5, j6, j7, D, -, T₀, -, Ψ,
        hΨs, hΨi, -⟩ |
      ⟨B, k1, k2, k3, k4, k5, k6, F, i1, i2, i3, V', j1, j2, j3, j4, j5, j6, j7, D, -, T₀, -, Ψ,
        hΨs, hΨi, -⟩
  · exact Or.inl hu
  all_goals
    exact Or.inr (hcarrier Ψ hΨs ((congrArg IsClosed hΨi).mpr
      (isClosed_le (DifferentialGeometry.Topology.VectorBundle.continuous_discCoreRadius D)
        continuous_const)))

theorem BoundaryLocalChartFamilyWithZeroSublevelTypes.zero_sublevel_carrier
    (P : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM) {c : X} (hc : c ∈ P.zero.centres) {a : ℝ}
    (ha : a ∈ Icc (1 / 5 : ℝ) 2) :
    {x | (P.zero.zero c hc).radial x ≤ a} = univ ∨
    ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E3) 𝓘(ℝ, E3) X (P.N (P.zero.zero c hc).model) ∞,
      {x | (P.zero.zero c hc).radial x ≤ a} ⊆ Ψ.source ∧
      IsClosed (Ψ '' {x | (P.zero.zero c hc).radial x ≤ a}) ∧
      Ψ '' frontier {x | (P.zero.zero c hc).radial x ≤ a} =
        frontier (Ψ '' {x | (P.zero.zero c hc).radial x ≤ a}) := by
  exact boundaryPacketsBFRZ_carrier_of_sublevel_types oM
    (P.isClosed_zero_sublevel hc a) (P.zero_sublevel_types c hc a ha)

theorem BoundaryLocalChartFamilyWithZeroSublevelTypes.weak_edge_centre
    (P : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM) {p : X} (hpU : p ∈ U₁)
    (hp : p ∈ SplittingRankStrata.scaledSplittingStratum.{0, 0} ρ hρ β 1)
    (hns : ¬ (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
      Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
      Nonempty (@KleinerLottApproximation.KleinerLottApprox X (WithLp 2 (ℝ × Z))
        (mX.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p (WithLp.toLp 2 ((0 : ℝ), z)) (β 1))))
    {q : X} (hq : @isEdgePoint.{0, 0} X (mX.rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) q Δ b' s')
    (hqp : dist q p < 10 * Δ * ρ p)
    (helig : ∀ a : X, dist q a < ρ a → a ∈ Ue₁) :
    ∃ a : X, @isEdgePoint.{0, 0} X (mX.rescale (ρ a)⁻¹ (inv_pos.mpr (hρ a))) a Δ b s ∧
      dist q a < ρ a ∧ a ∈ Ue₁ ∧ ∃ j ∈ P.edgeB.centres, dist a j < Δ * ρ j := by
  obtain ⟨a, ha, hqa⟩ := P.weak_edge_density p hpU hp hns q hq hqp
  have haU := helig a hqa
  obtain ⟨j, hj, haj⟩ := P.edgeB.covers_strong a haU ha
  exact ⟨a, ha, hqa, haU, j, hj, haj⟩

end DifferentialGeometry.Geometry.Collapse

section MoveBoundaryWeakEdgeEligibility

set_option autoImplicit false

noncomputable section

open Set Function Metric Manifold Bundle Filter
open scoped ContDiff Manifold Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Metric.Approximation

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

theorem ofReal_twenty_lt_of_near (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier)
    (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))
    (hle : ∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
      (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v)
    (v z : W.pieceInterior ⊤) {ρv V m n : ℝ} (hρv : 0 < ρv) (hV : 0 ≤ V) (hm : 0 < m)
    (hVn : 23 * V ≤ m * n)
    (hbcp : n * (distanceToBoundary W g v).toReal / ((distanceToBoundary W g v).toReal + 3) <
      (distanceToBoundary W g v).toReal / ρv)
    (hz : ENNReal.ofReal (20 + m) ≤ distanceToBoundary W g z)
    (hvz : riemannianEDistOf ĝ v z < ENNReal.ofReal (V * ρv)) :
    ENNReal.ofReal 20 < distanceToBoundary W g v := by
  by_contra h20
  have hD20 : distanceToBoundary W g v ≤ ENNReal.ofReal 20 := not_lt.mp h20
  have htop : distanceToBoundary W g v ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD20
  have hd0 : 0 ≤ (distanceToBoundary W g v).toReal := ENNReal.toReal_nonneg
  have hd20 : (distanceToBoundary W g v).toReal ≤ 20 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num), ENNReal.ofReal_toReal htop]
    exact hD20
  have hdpos : 0 < (distanceToBoundary W g v).toReal := by
    by_contra hd0'
    have hd00 : (distanceToBoundary W g v).toReal = 0 := le_antisymm (not_lt.mp hd0') hd0
    rw [hd00] at hbcp
    simp at hbcp
  have hnρ : n * ρv < (distanceToBoundary W g v).toReal + 3 := by
    rw [div_lt_div_iff₀ (by linarith) hρv] at hbcp
    nlinarith
  have hVρ : V * ρv < m := by
    have h23 : n * ρv < 23 := by linarith
    by_cases hV0 : V = 0
    · rw [hV0, zero_mul]; exact hm
    have hVpos : 0 < V := lt_of_le_of_ne hV (Ne.symm hV0)
    have hn : 0 < n := by nlinarith
    nlinarith
  have : Nonempty (W.pieceInterior ⊤) := ⟨v⟩
  have hdist := (DifferentialGeometry.Geometry.Boundary.riemannianEDistOf_val_le_completion W g ĝ hle v z).trans_lt hvz
  have htri := distanceToBoundary_le_add W g z.val v.val
  rw [riemannianEDistOf_comm] at htri
  have hlt : distanceToBoundary W g z < ENNReal.ofReal (20 + m) := by
    calc distanceToBoundary W g z ≤ distanceToBoundary W g v + riemannianEDistOf g v.val z.val :=
          htri
      _ < ENNReal.ofReal 20 + ENNReal.ofReal m := by
          exact ENNReal.add_lt_add_of_le_of_lt htop hD20
            (hdist.trans_le (ENNReal.ofReal_le_ofReal hVρ.le))
      _ = ENNReal.ofReal (20 + m) := by
          rw [← ENNReal.ofReal_add (by norm_num) hm.le]
  exact (lt_irrefl _) (hz.trans_lt hlt)

theorem BoundaryLocalChartFamilyWithZeroSublevelTypes.weak_edge_eligible (W : CompactCarrier.{0})
    [ConnectedSpace W.Carrier] (g : SmoothRiemannianMetric W.model W.Carrier)
    (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))
    (hle : ∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
      (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v)
    (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {n : ℝ} (hn : 2 ≤ n)
    (hbcp : ∀ p, 0 < distanceToBoundary W g p →
      n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
        (distanceToBoundary W g p).toReal / ρ p)
    {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3) :
    letI := inducedMetricSpace ĝ
    ∀ [CompleteSpace (W.pieceInterior ⊤)]
      (F : BoundaryLocalChartFamilyWithZeroSublevelTypes (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ)
        (fun x => ρ x) (fun x => hρ x) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz {x | ENNReal.ofReal 10 < distanceToBoundary W g x}
        {x | ENNReal.ofReal 20 ≤ distanceToBoundary W g x}
        {x | ENNReal.ofReal 20 < distanceToBoundary W g x}
        {x | ENNReal.ofReal 35 ≤ distanceToBoundary W g x} oM)
      (p : W.pieceInterior ⊤), ENNReal.ofReal 10 < distanceToBoundary W g p →
      p ∈ SplittingRankStrata.scaledSplittingStratum.{0, 0} (fun x : W.pieceInterior ⊤ => ρ x) (fun x => hρ x) β 1 →
      ¬ (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
        Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
        Nonempty (@KleinerLottApproximation.KleinerLottApprox (W.pieceInterior ⊤) (WithLp 2 (ℝ × Z))
          ((inducedMetricSpace ĝ).rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p
          (WithLp.toLp 2 ((0 : ℝ), z)) (β 1))) →
      ∀ q : W.pieceInterior ⊤, @isEdgePoint.{0, 0} (W.pieceInterior ⊤)
          ((inducedMetricSpace ĝ).rescale (ρ q)⁻¹ (inv_pos.mpr (hρ q))) q Δ b' s' →
        ENNReal.ofReal 35 ≤ distanceToBoundary W g q → dist q p < 10 * Δ * ρ p →
        ∃ a : W.pieceInterior ⊤, @isEdgePoint.{0, 0} (W.pieceInterior ⊤)
            ((inducedMetricSpace ĝ).rescale (ρ a)⁻¹ (inv_pos.mpr (hρ a))) a Δ b s ∧
          dist q a < ρ a ∧ ENNReal.ofReal 20 < distanceToBoundary W g a ∧
          ∃ j ∈ F.edgeB.centres, dist a j < Δ * ρ j := by
  let _ : MetricSpace (W.pieceInterior ⊤) := inducedMetricSpace ĝ
  intro _ F p hp10 hp hns q hq hq35 hqp
  obtain ⟨a, ha, hqa⟩ := F.weak_edge_density p hp10 hp hns q hq hqp
  have hint : a.val ∈ W.model.interior W.Carrier := by
    rw [← DifferentialGeometry.Geometry.Boundary.coe_pieceInterior_top W]
    exact a.property
  have hD0 := distanceToBoundary_pos_of_mem_interior W g hint
  have hvz : riemannianEDistOf ĝ a q < ENNReal.ofReal (1 * ρ a) := by
    rw [inducedMetricSpace_hmetric ĝ a q, one_mul, dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff (hρ a)).mpr hqa
  have hq35' : ENNReal.ofReal (20 + 15) ≤ distanceToBoundary W g q := by
    rw [show (20 : ℝ) + 15 = 35 by norm_num]
    exact hq35
  have h20 := ofReal_twenty_lt_of_near W g ĝ hle a q (hρ a) zero_le_one
    (by norm_num : (0 : ℝ) < 15) (by linarith) (hbcp a.val hD0) hq35' hvz
  obtain ⟨j, hj, haj⟩ := F.edgeB.covers_strong a h20 ha
  exact ⟨a, ha, hqa, h20, j, hj, haj⟩

end DifferentialGeometry.Geometry.Collapse

end

end MoveBoundaryWeakEdgeEligibility
