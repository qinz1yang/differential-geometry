module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterSharedModulus
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterRows
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedDensityRealization

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem exists_closed_realization_with_rows (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2)))
    {D : Collapse.ClosedEarlyData} (hC : ∀ j, Collapse.gafGraphConst j ≤ D.C j) :
    ∃ T : Collapse.ClosedStaticThresholds D, Collapse.ClosedStaticStrategyRefines T (Collapse.rowsStrategy D) ∧
      (∀ m, T.H m = (m : ℝ) + 2) ∧ T.threeSplittingExclusionBound ≤ Collapse.threeSplittingExclusionThreshold.{0, 0} ∧
      Collapse.closedFamilyAtRegisters K Wseq gseq T ∧ (∀ R : Collapse.ClosedStaticRegister D T, Collapse.closedScaleBudget R) ∧
      ∀ (R : Collapse.ClosedStaticRegister D T) (δ εr Λz : ℝ), εr < R.later.err.co.ε₀ →
        20 * Λz ≤ R.later.split.T₀ → ∀ m (M : Boundary.ClosedModel (Wseq m) (gseq m))
        (F : Collapse.ClosedFamilyInstanceAtRegister K R M δ εr Λz), Collapse.closedRowConclusions F := by
  obtain ⟨T, hTU, hH, hlc, hfam⟩ :=
    exists_closed_realization_with_registers K hK A hA Wseq gseq hf hg (Collapse.rowsStrategy D)
  have hb := hTU.below
  have hsc : Collapse.ClosedStrategyBelow T (Collapse.scaleStrategy D) :=
    hb.transitive ((Collapse.ClosedStaticThresholds.inf_below_left _ _).transitive
      (Collapse.ClosedStaticThresholds.inf_below_left _ _))
  exact ⟨T, hTU, hH, hlc, hfam, Collapse.closedScaleBudget_of_below hsc,
    fun _ _ _ _ hεr hΛz _ _ F => Collapse.closedRowOuts_of_below hC hb F hεr hΛz⟩

theorem exists_partialClosedThresholdValidityRows (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, Collapse.closedCollapseHypotheses (Wseq m) (gseq m) K A (Collapse.closedCounterexampleRatio (m + 2))) :
    ∃ T : Collapse.ClosedStaticThresholds (Collapse.earlyDataShared K),
      Collapse.PartialClosedStaticThresholdValidityRows K A Wseq gseq (Collapse.earlyDataShared K) T := by
  obtain ⟨hN, hP, hPs, hPz, hL₀, hΞ, hΞr, hC⟩ := Collapse.earlyDataShared_fields K
  obtain ⟨T, hTU, hH, hlc, hfam, hsc, hrows⟩ :=
    exists_closed_realization_with_rows K hK A hA Wseq gseq hf hg hC
  refine ⟨T, ⟨⟨hN, hP, hPs, hPz, hL₀, hΞ, hΞr, hlc, hTU.I₁_eq, fun m p => ?_, fun _ => hfam⟩,
    hC, hsc, fun R δ εr Λz hεr hΛz m M F => hrows R δ εr Λz hεr hΛz m M F⟩⟩
  rw [hH m]
  exact Collapse.closed_standing_clauses K A Wseq gseq hg m p

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
