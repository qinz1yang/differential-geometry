module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterRows
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterSharedModulus
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterPartialRowsStrategy
public import DifferentialGeometry.Geometry.Collapse.Fibration.WholeSupportCount
public import DifferentialGeometry.Geometry.Metric.Family.Curvature

public section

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

theorem support_bound_add_one_le_of_multiplicity_le {N : ℕ} (hN : gafMultiplicity ≤ N) :
    supportCountBound + 1 ≤ N := by
  rw [supportCountBound_add_one]
  exact hN

theorem PartialClosedStaticThresholdValidity.supportBound_add_one_le_N {K : ℕ} {A : ℝ → ℝ}
    {Wseq : ℕ → CompactCarrier.{u}}
    {gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier} {D : ClosedEarlyData}
    {T : ClosedStaticThresholds D} (hv : PartialClosedStaticThresholdValidity K A Wseq gseq D T) :
    supportCountBound + 1 ≤ D.N :=
  support_bound_add_one_le_of_multiplicity_le hv.N_ge

theorem earlyDataShared_N_eq (K : ℕ) : (earlyDataShared K).N = supportCountBound + 1 :=
  supportCountBound_add_one.symm

theorem lmax_of_below {D : ClosedEarlyData} {T : ClosedStaticThresholds D}
    (hTU : ClosedStrategyBelow T (staticPartialRowsStrategy D)) (R : ClosedStaticRegister D T) :
    4 * (10 + 2 * (2000000 * R.later.excl.Δ) + R.later.excl.Δ / 3) < R.later.Lmax := by
  have hLU := (hTU.LmaxLow_ge _ _ _ _ _ _).trans_lt ((le_max_right _ _).trans_lt R.later.Lmax_gt)
  simp only [staticPartialRowsStrategy, max_lt_iff] at hLU
  exact hLU.1

theorem wholeSupportCounts_of_below {D : ClosedEarlyData} (hN : gafMultiplicity ≤ D.N)
    {T : ClosedStaticThresholds D} (hTU : ClosedStrategyBelow T (staticPartialRowsStrategy D))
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
        (P.edge.centres ∩ {j | x ∈ tsupport (P.edge.cutoff j)}).ncard ≤ supportCountBound) := by
  have hΔ1 : 1 ≤ R.later.excl.Δ :=
    ((by norm_num : (1 : ℝ) < 100).trans R.later.hundred_lt_Δ).le
  have hΛ0 : 0 ≤ R.later.scale.Λ := R.later.Λ_pos.le
  have hLΛ : 1000000 * R.later.excl.Δ * R.later.scale.Λ < 1 / 100000 := by
    have h := R.later.regScale_L
    unfold closedLongLength at h
    linarith
  have hT1600 : 1600 * (1000000 * R.later.excl.Δ) ≤ R.later.split.T₀ := by
    have h := (le_max_left _ _).trans R.later.T₀_ge
    unfold closedLongLength at h
    linarith
  have he40 : R.later.err.co.e₀ < 1 / 40 := R.later.e₀_lt_fortieth
  have hL := (lmax_of_below hTU R).le
  have hNT := support_bound_add_one_le_of_multiplicity_le hN
  refine ⟨hNT, fun i => ?_, fun i => ?_, fun i => ?_, fun x => ?_⟩
  · obtain ⟨h3, hz⟩ := support_count_family P hΛ0 hΔ1 hLΛ hL he40 hT1600 i
    exact ⟨h3, hz, by omega⟩
  · exact P.toLocalChartFamilyQ.whole_count hΛ0 hΔ1 hLΛ hL i
  · exact P.toLocalChartFamilyQ.slim_support_count hΛ0 hΔ1 hLΛ hL i
  · exact P.toLocalChartFamilyQ.pointwise_le hΛ0 hΔ1 hLΛ hL x

theorem ClosedStrategyBelow.below_partialRows {D : ClosedEarlyData}
    {T : ClosedStaticThresholds D} (hTU : ClosedStrategyBelow T (rowsStrategy D)) :
    ClosedStrategyBelow T (staticPartialRowsStrategy D) :=
  hTU.transitive ((ClosedStaticThresholds.inf_below_left _ _).transitive
    (ClosedStaticThresholds.inf_below_right _ _))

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
    {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g}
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
    {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g}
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
    {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g}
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
