module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterRows
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterWholeSupportCount

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem ClosedStrategyBelow.below_partialRows {D : ClosedEarlyData}
    {T : ClosedStaticThresholds D} (hTU : ClosedStrategyBelow T (rowsStrategy D)) :
    ClosedStrategyBelow T (staticPartialRowsStrategy D) :=
  hTU.transitive ((ClosedStaticThresholds.inf_below_left _ _).transitive
    (ClosedStaticThresholds.inf_below_right _ _))

local instance instMetricNC14I_CNTb {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNC14I_CNTb {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCC14I_CNTb {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem wholeSupportCounts_of_below_rows {D : ClosedEarlyData} (hN : gafMultiplicity ≤ D.N)
    {T : ClosedStaticThresholds D} (hTU : ClosedStrategyBelow T (rowsStrategy D))
    (R : ClosedStaticRegister D T) {K : ℕ} {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {δ εr Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ R.later.scale.Λ R.β R.later.excl.Δ
      R.later.err.co.qs K R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc R.later.circle.βc
      R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀ R.later.split.T₀
      R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz) :
    supportCountBound + 1 ≤ D.N ∧
    (∀ i : X,
      (circleSupportCentres P.toLocalChartFamily i).ncard +
          (edgeSupportCentres P.toLocalChartFamily i).ncard +
          (slimSupportCentres P.toLocalChartFamily i).ncard ≤ supportCountBound ∧
        (zeroMeetingList P.zero i 10).ncard ≤ 1 ∧
        (circleSupportCentres P.toLocalChartFamily i).ncard +
            (edgeSupportCentres P.toLocalChartFamily i).ncard +
            (slimSupportCentres P.toLocalChartFamily i).ncard +
            (zeroMeetingList P.zero i 10).ncard ≤ D.N) ∧
    (∀ i : X, (egpEdgeList P.toLocalChartFamily i).ncard +
        (egpSlimList P.toLocalChartFamily i).ncard ≤ supportCountBound) ∧
    (∀ i : X, (sgpSlimList P.slim i).ncard ≤ supportCountBound) ∧
    (∀ x : X, (P.circle.centres ∩ {j | x ∈ tsupport (P.circle.cutoff j)}).ncard +
        (P.slim.centres ∩ {j | x ∈ tsupport (P.slim.cutoff j)}).ncard +
        (P.edge.centres ∩ {j | x ∈ tsupport (P.edge.cutoff j)}).ncard ≤ supportCountBound) :=
  wholeSupportCounts_of_below hN hTU.below_partialRows R P

theorem ClosedFamilyInstanceAtRegister.wholeSupportCounts {K : ℕ} {D : ClosedEarlyData}
    (hN : gafMultiplicity ≤ D.N) {T : ClosedStaticThresholds D}
    (hTU : ClosedStrategyBelow T (staticPartialRowsStrategy D)) {R : ClosedStaticRegister D T}
    {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g}
    {δ εr Λz : ℝ} (F : ClosedFamilyInstanceAtRegister K R M δ εr Λz) :
    supportCountBound + 1 ≤ D.N ∧
    (∀ i : M.X,
      (circleSupportCentres F.family.toLocalChartFamily i).ncard +
          (edgeSupportCentres F.family.toLocalChartFamily i).ncard +
          (slimSupportCentres F.family.toLocalChartFamily i).ncard ≤ supportCountBound ∧
        (zeroMeetingList F.family.zero i 10).ncard ≤ 1 ∧
        (circleSupportCentres F.family.toLocalChartFamily i).ncard +
            (edgeSupportCentres F.family.toLocalChartFamily i).ncard +
            (slimSupportCentres F.family.toLocalChartFamily i).ncard +
            (zeroMeetingList F.family.zero i 10).ncard ≤ D.N) ∧
    (∀ i : M.X, (egpEdgeList F.family.toLocalChartFamily i).ncard +
        (egpSlimList F.family.toLocalChartFamily i).ncard ≤ supportCountBound) ∧
    (∀ i : M.X, (sgpSlimList F.family.slim i).ncard ≤ supportCountBound) ∧
    (∀ x : M.X, (F.family.circle.centres ∩ {j | x ∈ tsupport (F.family.circle.cutoff j)}).ncard +
        (F.family.slim.centres ∩ {j | x ∈ tsupport (F.family.slim.cutoff j)}).ncard +
        (F.family.edge.centres ∩ {j | x ∈ tsupport (F.family.edge.cutoff j)}).ncard ≤
          supportCountBound) :=
  wholeSupportCounts_of_below hN hTU R F.family

theorem ClosedFamilyInstanceDensity.wholeSupportCounts {K : ℕ} {D : ClosedEarlyData}
    (hN : gafMultiplicity ≤ D.N) {T : ClosedStaticThresholds D}
    (hTU : ClosedStrategyBelow T (staticPartialRowsStrategy D)) {R : ClosedStaticRegister D T}
    {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g}
    {δ εr Λz : ℝ} (F : ClosedFamilyInstanceDensity K R M δ εr Λz) :
    supportCountBound + 1 ≤ D.N ∧
    (∀ i : M.X,
      (circleSupportCentres F.family.toLocalChartFamily i).ncard +
          (edgeSupportCentres F.family.toLocalChartFamily i).ncard +
          (slimSupportCentres F.family.toLocalChartFamily i).ncard ≤ supportCountBound ∧
        (zeroMeetingList F.family.zero i 10).ncard ≤ 1 ∧
        (circleSupportCentres F.family.toLocalChartFamily i).ncard +
            (edgeSupportCentres F.family.toLocalChartFamily i).ncard +
            (slimSupportCentres F.family.toLocalChartFamily i).ncard +
            (zeroMeetingList F.family.zero i 10).ncard ≤ D.N) ∧
    (∀ i : M.X, (egpEdgeList F.family.toLocalChartFamily i).ncard +
        (egpSlimList F.family.toLocalChartFamily i).ncard ≤ supportCountBound) ∧
    (∀ i : M.X, (sgpSlimList F.family.slim i).ncard ≤ supportCountBound) ∧
    (∀ x : M.X, (F.family.circle.centres ∩ {j | x ∈ tsupport (F.family.circle.cutoff j)}).ncard +
        (F.family.slim.centres ∩ {j | x ∈ tsupport (F.family.slim.cutoff j)}).ncard +
        (F.family.edge.centres ∩ {j | x ∈ tsupport (F.family.edge.cutoff j)}).ncard ≤
          supportCountBound) :=
  F.toUnorientedInstance.wholeSupportCounts hN hTU

theorem PartialClosedStaticThresholdValidity.wholeSupportCounts {K : ℕ} {A : ℝ → ℝ}
    {Wseq : ℕ → CompactCarrier.{u}}
    {gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier} {D : ClosedEarlyData}
    {T : ClosedStaticThresholds D} (hv : PartialClosedStaticThresholdValidity K A Wseq gseq D T)
    (hTU : ClosedStrategyBelow T (staticPartialRowsStrategy D)) {R : ClosedStaticRegister D T}
    {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g}
    {δ εr Λz : ℝ} (F : ClosedFamilyInstanceAtRegister K R M δ εr Λz) :
    supportCountBound + 1 ≤ D.N ∧
    (∀ i : M.X,
      (circleSupportCentres F.family.toLocalChartFamily i).ncard +
          (edgeSupportCentres F.family.toLocalChartFamily i).ncard +
          (slimSupportCentres F.family.toLocalChartFamily i).ncard ≤ supportCountBound ∧
        (zeroMeetingList F.family.zero i 10).ncard ≤ 1 ∧
        (circleSupportCentres F.family.toLocalChartFamily i).ncard +
            (edgeSupportCentres F.family.toLocalChartFamily i).ncard +
            (slimSupportCentres F.family.toLocalChartFamily i).ncard +
            (zeroMeetingList F.family.zero i 10).ncard ≤ D.N) ∧
    (∀ i : M.X, (egpEdgeList F.family.toLocalChartFamily i).ncard +
        (egpSlimList F.family.toLocalChartFamily i).ncard ≤ supportCountBound) ∧
    (∀ i : M.X, (sgpSlimList F.family.slim i).ncard ≤ supportCountBound) ∧
    (∀ x : M.X, (F.family.circle.centres ∩ {j | x ∈ tsupport (F.family.circle.cutoff j)}).ncard +
        (F.family.slim.centres ∩ {j | x ∈ tsupport (F.family.slim.cutoff j)}).ncard +
        (F.family.edge.centres ∩ {j | x ∈ tsupport (F.family.edge.cutoff j)}).ncard ≤
          supportCountBound) :=
  F.wholeSupportCounts hv.N_ge hTU

end DifferentialGeometry.Geometry.Collapse
