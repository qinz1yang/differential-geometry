module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Bounds.PointwiseLipschitz

public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral


open DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Metric.DeTurck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem abstractRHSFrameComponent_eq_ricci_add_lie
    (g_bg g : SmoothRiemannianMetric I M) (α x : M)
    (i j : Fin (Module.finrank ℝ E)) :
    deTurckRicciRHS (I := I) g_bg g x
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x) =
      (-2 : ℝ) * ricciTensor (I := I)
          (smoothRiemannianMetricToInfty (I := I) g) x
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x)
        + DifferentialGeometry.Geometry.Metric.LieDerivative.lieDerivMetric (I := I) (smoothRiemannianMetricToInfty (I := I) g)
            (deTurckVF (I := I) (smoothRiemannianMetricToInfty (I := I) g)
              (smoothRiemannianMetricToInfty (I := I) g_bg)) x
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x) := by
  change ((-2 : ℝ) • ricciTensor (I := I)
          (smoothRiemannianMetricToInfty (I := I) g) x +
        lieDerivMetricClm (I := I) g
          (deTurckVF (I := I) (smoothRiemannianMetricToInfty (I := I) g)
            (smoothRiemannianMetricToInfty (I := I) g_bg)) x)
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x) = _
  rw [add_apply, add_apply,
    smul_apply, smul_apply, smul_eq_mul]
  rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem abstractRHSFrameComponent_diff_eq
    (g_bg g₁ g₂ : SmoothRiemannianMetric I M) (α x : M)
    (i j : Fin (Module.finrank ℝ E)) :
    (deTurckRicciRHS (I := I) g_bg g₁ x - deTurckRicciRHS (I := I) g_bg g₂ x)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x) =
      (-2 : ℝ) * (ricciTensor (I := I)
            (smoothRiemannianMetricToInfty (I := I) g₁) x
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x)
          - ricciTensor (I := I)
            (smoothRiemannianMetricToInfty (I := I) g₂) x
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x))
        + (DifferentialGeometry.Geometry.Metric.LieDerivative.lieDerivMetric (I := I) (smoothRiemannianMetricToInfty (I := I) g₁)
              (deTurckVF (I := I) (smoothRiemannianMetricToInfty (I := I) g₁)
                (smoothRiemannianMetricToInfty (I := I) g_bg)) x
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x)
            - DifferentialGeometry.Geometry.Metric.LieDerivative.lieDerivMetric (I := I) (smoothRiemannianMetricToInfty (I := I) g₂)
              (deTurckVF (I := I) (smoothRiemannianMetricToInfty (I := I) g₂)
                (smoothRiemannianMetricToInfty (I := I) g_bg)) x
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x)) := by
  rw [_root_.sub_apply, _root_.sub_apply,
    abstractRHSFrameComponent_eq_ricci_add_lie (I := I) g_bg g₁ α x i j,
    abstractRHSFrameComponent_eq_ricci_add_lie (I := I) g_bg g₂ α x i j]
  ring

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem abstractLieFrameComponent_eq_chartMatrix
    (g_bg g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) :
    ∀ x ∈ chartLeviCivitaGoodSet (I := I) α,
      DifferentialGeometry.Geometry.Metric.LieDerivative.lieDerivMetric (I := I) (smoothRiemannianMetricToInfty (I := I) g)
          (deTurckVF (I := I) (smoothRiemannianMetricToInfty (I := I) g)
            (smoothRiemannianMetricToInfty (I := I) g_bg)) x
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x) =
        DifferentialGeometry.Geometry.Metric.LieDerivative.chartLieDerivMetricMatrix (I := I)
          (smoothRiemannianMetricToInfty (I := I) g)
          (deTurckVF (I := I) (smoothRiemannianMetricToInfty (I := I) g)
            (smoothRiemannianMetricToInfty (I := I) g_bg)) α i j x := by
  intro x hx
  exact (DeTurckLinearization.LieDerivative.chartLieDerivMetricMatrix_eq_lieDerivMetric_chartBasis (I := I)
    (smoothRiemannianMetricToInfty (I := I) g)
    (deTurckVF (I := I) (smoothRiemannianMetricToInfty (I := I) g)
      (smoothRiemannianMetricToInfty (I := I) g_bg)) α i j x hx).symm

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem abstractRicciFrameComponent_eq_chartRicciSwap_of_basisIdentity
    (g : SmoothRiemannianMetric I M) (α x : M)
    (i j : Fin (Module.finrank ℝ E))
    (h : chartRiemannBasisIdentity (I := I) (smoothRiemannianMetricToInfty (I := I) g) x) :
    ricciTensor (I := I) (smoothRiemannianMetricToInfty (I := I) g) x
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x) =
      ∑ p : Fin (Module.finrank ℝ E), ∑ q : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x)) q *
          ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x)) p *
          chartRicciTensor (I := I) (smoothRiemannianMetricToInfty (I := I) g) x p q
            (extChartAt I x x) :=
  ricciTensor_eq_chartRicciSwap_of_basis_identity (I := I)
    (smoothRiemannianMetricToInfty (I := I) g) x h
    (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem riemann_op_eq_chart_riemann_clm_apply_of_smooth_metric
    (g : SmoothRiemannianMetric I M) (x : M) (v w u : TangentSpace I x) :
    riemannOp (cov := leviCivitaConnection (I := I) (smoothRiemannianMetricToInfty (I := I) g))
        (hcov := by
          exact
            (leviCivitaConnection_contMDiffCovariantDerivative (I := I) (smoothRiemannianMetricToInfty (I := I) g))) x v w u =
      chartRiemannCLM (I := I) (smoothRiemannianMetricToInfty (I := I) g) x v w u :=
  riemannOp_eq_chartRiemannCLM_apply (I := I)
    (smoothRiemannianMetricToInfty (I := I) g) x v w u

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricciTensor_eq_chartRicciSwap
    (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    ricciTensor (I := I) (smoothRiemannianMetricToInfty (I := I) g) x v w =
      ∑ p : Fin (Module.finrank ℝ E),
        ∑ q : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v) q *
            ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w) p *
            chartRicciTensor (I := I) (smoothRiemannianMetricToInfty (I := I) g) x p q
              (extChartAt I x x) :=
  ricciTensor_eq_chartRicciSwap_of_basis_identity (I := I)
    (smoothRiemannianMetricToInfty (I := I) g) x
    (DifferentialGeometry.Geometry.Connection.chartRiemannBasisIdentity_LeviCivita (I := I)
      (smoothRiemannianMetricToInfty (I := I) g) x) v w

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricciFun_eq_ricciTensor_swap
    (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    ricciFun (I := I) (smoothRiemannianMetricToInfty (I := I) g) x v w =
      ricciTensor (I := I) (smoothRiemannianMetricToInfty (I := I) g) x w v :=
  ricciFun_eq_ricciTensor_swap_of_basis_identity (I := I)
    (smoothRiemannianMetricToInfty (I := I) g) x
    (DifferentialGeometry.Geometry.Connection.chartRiemannBasisIdentity_LeviCivita (I := I)
      (smoothRiemannianMetricToInfty (I := I) g) x) v w

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricciFun_eq_ricciTensor
    (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    ricciFun (I := I) (smoothRiemannianMetricToInfty (I := I) g) x v w =
      ricciTensor (I := I) (smoothRiemannianMetricToInfty (I := I) g) x v w :=
  ricciFun_eq_ricciTensor_of_basis_identity (I := I)
    (smoothRiemannianMetricToInfty (I := I) g) x
    (DifferentialGeometry.Geometry.Connection.chartRiemannBasisIdentity_LeviCivita (I := I)
      (smoothRiemannianMetricToInfty (I := I) g) x) v w

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem abstractRicciFrameComponent_eq_chartRicciSwap
    (g : SmoothRiemannianMetric I M) (α x : M)
    (i j : Fin (Module.finrank ℝ E)) :
    ricciTensor (I := I) (smoothRiemannianMetricToInfty (I := I) g) x
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x) =
      ∑ p : Fin (Module.finrank ℝ E), ∑ q : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x)) q *
          ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x)) p *
          chartRicciTensor (I := I) (smoothRiemannianMetricToInfty (I := I) g) x p q
            (extChartAt I x x) :=
  abstractRicciFrameComponent_eq_chartRicciSwap_of_basisIdentity (I := I) g α x i j
    (DifferentialGeometry.Geometry.Connection.chartRiemannBasisIdentity_LeviCivita (I := I)
      (smoothRiemannianMetricToInfty (I := I) g) x)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem abstractRicciFrameComponent_eq_chartRicciAlpha
    (g : SmoothRiemannianMetric I M) (α : M)
    (p q : Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    ricciTensor (I := I) (smoothRiemannianMetricToInfty (I := I) g) x
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α p x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α q x) =
      chartRicciTensor (I := I) (smoothRiemannianMetricToInfty (I := I) g) α p q
        (extChartAt I α x) := by
  exact ricciTensor_chartBasisVec_alpha_eq (I := I)
    (smoothRiemannianMetricToInfty (I := I) g) α p q hx

omit [CompactSpace M] in
omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem chartCarrierRHSComp_diff_abs_le_jet2
    (g_bg g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K, ∀ i j : Fin (Module.finrank ℝ E),
      |chartDeTurckRHSComp (I := I) g_bg g₁ α i j y -
          chartDeTurckRHSComp (I := I) g_bg g₂ α i j y| ≤
        C * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y :=
  exists_chartDeTurckRHSComp_lipschitz_on_compact (I := I) g_bg g₁ g₂ α hK hKsub

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem abstractRHSFrameComponent_eq_chartCarrier
    (g_bg g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    deTurckRicciRHS (I := I) g_bg g x
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x) =
      chartDeTurckRHSComp (I := I) g_bg g α i j (extChartAt I α x) := by
  rw [abstractRHSFrameComponent_eq_ricci_add_lie (I := I) g_bg g α x i j]
  rw [abstractRicciFrameComponent_eq_chartRicciAlpha (I := I) g α i j hx]
  rw [abstractLieFrameComponent_eq_chartMatrix (I := I) g_bg g α i j x hx]
  rw [Intrinsic.DeTurckCoefficients.LieCorrection.chartLieDerivMetricMatrix_deTurckVF_eq_chartLieDeTurckComp
    (I := I) (smoothRiemannianMetricToInfty (I := I) g)
    (smoothRiemannianMetricToInfty (I := I) g_bg) α i j hx]
  rw [chartDeTurckRHSComp_def]
  rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem abstractRHSFrameComponent_diff_eq_chartCarrier_diff
    (g_bg g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    (deTurckRicciRHS (I := I) g_bg g₁ x - deTurckRicciRHS (I := I) g_bg g₂ x)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x) =
      chartDeTurckRHSComp (I := I) g_bg g₁ α i j (extChartAt I α x) -
        chartDeTurckRHSComp (I := I) g_bg g₂ α i j (extChartAt I α x) := by
  rw [sub_apply, sub_apply,
    abstractRHSFrameComponent_eq_chartCarrier (I := I) g_bg g₁ α i j hx,
    abstractRHSFrameComponent_eq_chartCarrier (I := I) g_bg g₂ α i j hx]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma symm_mem_chartLeviCivitaGoodSet_of_interior
    (α : M) {y : E} (hy : y ∈ interior ((extChartAt I α).target : Set E)) :
    (extChartAt I α).symm y ∈ chartLeviCivitaGoodSet (I := I) α ∧
      extChartAt I α ((extChartAt I α).symm y) = y := by
  have hy_target : y ∈ (extChartAt I α).target := interior_subset hy
  have hsrc : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
    (extChartAt I α).map_target hy_target
  have hround : extChartAt I α ((extChartAt I α).symm y) = y :=
    (extChartAt I α).right_inv hy_target
  refine ⟨mem_chartLeviCivitaGoodSet_iff.mpr ⟨hsrc, ?_, ?_⟩, hround⟩
  · rw [TangentBundle.trivializationAt_baseSet]
    rw [extChartAt_source] at hsrc; exact hsrc
  · rw [hround]; exact hy

omit [CompactSpace M] in
omit [SigmaCompactSpace M] in
theorem abstractRHSFrameComponent_diff_abs_le_jet2
    (g_bg g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K, ∀ i j : Fin (Module.finrank ℝ E),
      |(deTurckRicciRHS (I := I) g_bg g₁ ((extChartAt I α).symm y) -
            deTurckRicciRHS (I := I) g_bg g₂ ((extChartAt I α).symm y))
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i ((extChartAt I α).symm y))
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j ((extChartAt I α).symm y))| ≤
        C * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y := by
  obtain ⟨C, hC_pos, hC⟩ :=
    chartCarrierRHSComp_diff_abs_le_jet2 (I := I) g_bg g₁ g₂ α hK hKsub
  refine ⟨C, hC_pos, ?_⟩
  intro y hy i j
  obtain ⟨hx_good, hround⟩ :=
    symm_mem_chartLeviCivitaGoodSet_of_interior (I := I) α (hKsub hy)
  rw [abstractRHSFrameComponent_diff_eq_chartCarrier_diff (I := I) g_bg g₁ g₂ α i j hx_good,
    hround]
  exact hC y hy i j

end Spectral
end Analysis
end DifferentialGeometry

end

noncomputable section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral


open DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [T2Space M] [SigmaCompactSpace M] in
theorem extChartAt_self_mem_interior_target (α : M) :
    extChartAt I α α ∈ interior ((extChartAt I α).target : Set E) := by
  rw [(isOpen_extChartAt_target (I := I) α).interior_eq]
  exact mem_extChartAt_target (I := I) α

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [T2Space M] [SigmaCompactSpace M] in
theorem singleton_chartCenter_subset_interior_target (α : M) :
    ({extChartAt I α α} : Set E) ⊆ interior ((extChartAt I α).target : Set E) :=
  Set.singleton_subset_iff.mpr (extChartAt_self_mem_interior_target (I := I) α)

omit [CompactSpace M] in
omit [SigmaCompactSpace M] in
theorem abstractRHSFrameComponent_diff_abs_le_jet2_chartCenter
    (g_bg g₁ g₂ : SmoothRiemannianMetric I M) (α : M) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j : Fin (Module.finrank ℝ E),
      |(deTurckRicciRHS (I := I) g_bg g₁ ((extChartAt I α).symm (extChartAt I α α)) -
            deTurckRicciRHS (I := I) g_bg g₂ ((extChartAt I α).symm (extChartAt I α α)))
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i ((extChartAt I α).symm (extChartAt I α α)))
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j ((extChartAt I α).symm (extChartAt I α α)))| ≤
        C * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α (extChartAt I α α) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    abstractRHSFrameComponent_diff_abs_le_jet2 (I := I) g_bg g₁ g₂ α
      (K := {extChartAt I α α}) isCompact_singleton
      (singleton_chartCenter_subset_interior_target (I := I) α)
  exact ⟨C, hC_pos, fun i j => hC (extChartAt I α α) (Set.mem_singleton _) i j⟩

omit [CompactSpace M] in
omit [SigmaCompactSpace M] in
theorem exists_uniform_const_RHSFrameComponent_diff_jet2_on_finset
    (g_bg g₁ g₂ : SmoothRiemannianMetric I M)
    {ι : Type*} (t : Finset ι) (α : ι → M) (K : ι → Set E)
    (hK : ∀ c ∈ t, IsCompact (K c))
    (hKsub : ∀ c ∈ t, K c ⊆ interior ((extChartAt I (α c)).target : Set E)) :
    ∃ C : ℝ, 0 < C ∧ ∀ c ∈ t, ∀ y ∈ K c, ∀ i j : Fin (Module.finrank ℝ E),
      |(deTurckRicciRHS (I := I) g_bg g₁ ((extChartAt I (α c)).symm y) -
            deTurckRicciRHS (I := I) g_bg g₂ ((extChartAt I (α c)).symm y))
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) (α c) i ((extChartAt I (α c)).symm y))
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) (α c) j ((extChartAt I (α c)).symm y))| ≤
        C * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ (α c) y := by
  classical
  choose C hC_pos hC using fun (c : ι) (hc : c ∈ t) =>
    abstractRHSFrameComponent_diff_abs_le_jet2 (I := I) g_bg g₁ g₂ (α c)
      (hK c hc) (hKsub c hc)
  refine ⟨1 + ∑ c ∈ t.attach, C c.1 c.2, ?_, ?_⟩
  · have hsum_nn : 0 ≤ ∑ c ∈ t.attach, C c.1 c.2 :=
      Finset.sum_nonneg (fun c _ => (hC_pos c.1 c.2).le)
    linarith
  intro c hc y hy i j
  have hbound := hC c hc y hy i j
  have hjet2_nn : 0 ≤ DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ (α c) y :=
    DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet2DiffSum_nonneg _ _ _ _
  have hCc_le : C c hc ≤ 1 + ∑ d ∈ t.attach, C d.1 d.2 := by
    have hmem : (⟨c, hc⟩ : {x // x ∈ t}) ∈ t.attach := Finset.mem_attach _ _
    have hsingle : C c hc ≤ ∑ d ∈ t.attach, C d.1 d.2 :=
      Finset.single_le_sum (f := fun d : {x // x ∈ t} => C d.1 d.2)
        (fun d _ => (hC_pos d.1 d.2).le) hmem
    linarith
  calc
    |(deTurckRicciRHS (I := I) g_bg g₁ ((extChartAt I (α c)).symm y) -
          deTurckRicciRHS (I := I) g_bg g₂ ((extChartAt I (α c)).symm y))
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) (α c) i ((extChartAt I (α c)).symm y))
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) (α c) j ((extChartAt I (α c)).symm y))|
      ≤ C c hc * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ (α c) y := hbound
    _ ≤ (1 + ∑ d ∈ t.attach, C d.1 d.2) *
          DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ (α c) y :=
        mul_le_mul_of_nonneg_right hCc_le hjet2_nn

end Spectral
end Analysis
end DifferentialGeometry

end

end
