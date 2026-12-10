module

public import DifferentialGeometry.Geometry.Curvature.RiemannRicciNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Equation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceEstimates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardClosedReferenceBounds

@[expose] public section

noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow

abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardClosedLimitCurvature.E3 := EuclideanSpace ℝ (Fin 3)

private theorem standard_closed_source_ricci_bound (s : StandardSolution)
    (t : ℝ) (y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardClosedLimitCurvature.E3) (K : ℝ)
    (hcurv : normSq0S (s.val.metric t) y 4 (metricRm04 (s.val.metric t) y) ≤ K ^ 2) :
    DifferentialGeometry.Geometry.Metric.Family.ricciNorm s.val.toSolutionOn t y ≤ (9 * K) ^ 2 := by
  have h := DifferentialGeometry.Geometry.Metric.Family.ricTower_normSq_le s.val.toSolutionOn t 0 y
  change DifferentialGeometry.Geometry.Metric.Family.ricciNorm s.val.toSolutionOn t y ≤ (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardClosedLimitCurvature.E3 : ℝ) ^ 4 *
    normSq0S (s.val.metric t) y 4 (metricRm04 (s.val.metric t) y) at h
  norm_num only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat] at h
  have hscaled := mul_le_mul_of_nonneg_left hcurv (by norm_num : (0 : ℝ) ≤ 81)
  calc
    _ ≤ 81 * K ^ 2 := h.trans hscaled
    _ = (9 * K) ^ 2 := by ring

section Maps

variable {τ : ℝ} {hτ : 0 < τ} {hlt : ENNReal.ofReal τ < uniformStandardLifetime}
  {S : ℕ → StandardSolution} {x : ℕ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardClosedLimitCurvature.E3}
  {P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (𝓡 3)} {φ : ℕ → ℕ}
  (Φ : PointedCGHMaps (standardClosedPointedFlowSequence τ hτ hlt S x) P φ)

local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardClosedLimitCurvature.instTopologicalSpaceMEuclideanSpaceRealFinOfNatNat : TopologicalSpace P.M := P.topology
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardClosedLimitCurvature.instChartedSpaceE3MEuclideanSpaceRealFinOfNatNat : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardClosedLimitCurvature.E3 P.M := P.charted
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardClosedLimitCurvature.instT2SpaceMEuclideanSpaceRealFinOfNatNat : T2Space P.M := P.t2
local instance instIsManifoldStandardClosedLimitCurvature : IsManifold (𝓡 3) ∞ P.M := P.smooth
private local instance : SigmaCompactSpace P.M := P.sigmaCompact

variable (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Φ) (htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Φ)

private local instance (j : ℕ) : TopologicalSpace (SourceDomain Φ j) := sourceDomTop Φ j
private local instance (j : ℕ) : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardClosedLimitCurvature.E3 (SourceDomain Φ j) := sourceDomCharted Φ j
private local instance (j : ℕ) : T2Space (SourceDomain Φ j) := sourceDomT2 Φ j
private local instance (j : ℕ) : IsManifold (𝓡 3) ∞ (SourceDomain Φ j) := sourceDomSmooth Φ j
private local instance (j : ℕ) : SigmaCompactSpace (SourceDomain Φ j) :=
  sourceDomSigmaOf Φ j (standardClosedPointedMaps_sourceSigma Φ j)

include htgt in
theorem standard_closed_limit_curvature_bound
    (hinit : ∀ j, DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j 0 = DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ P.metric j)
    (bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Φ) (co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData Φ P.metric bf hsrc 0 τ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 τ, ∀ q : P.M,
      normSq0S (co.gInf t) q 4 (metricRm04 (co.gInf t) q) ≤ B := by
  obtain ⟨Λ, hΛ, _C, _L, _hC, _hL, hb⟩ := standard_closed_reference_bounds τ hτ hlt
  have hbounds := hb S x P φ Φ hsrc hinit
  have hcLow : 0 < Λ⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hΛ)
  have hbound : ∀ j t, t ∈ Icc 0 τ → ∀ (y : SourceDomain Φ j)
      (v : TangentSpace (𝓡 3) y),
      Λ⁻¹ * P.metric.inner y.val v v ≤ (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ j t).inner y v v :=
    fun j t ht y v => (((hbounds.1 j).1 t ht).2 y (mem_univ y) v).1
  have hcovTail := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.covTail_of_bounds Φ P.metric bf hsrc 0 τ (by
    intro a
    obtain ⟨Ca, hCa, hcov⟩ := hbounds.2.cov a
    exact ⟨Ca, hCa, fun j t ht y _ => hcov j t ht y⟩)
  obtain ⟨hlife, K, hK, hRm⟩ := uniformStandardLifetime_slab τ hτ.le hlt
  refine ⟨(567 * K) ^ 2, sq_nonneg _, ?_⟩
  intro t ht q
  have hRicSource : ∀ k : ℕ,
      DifferentialGeometry.Geometry.Metric.Family.ricciNorm (S ((φ ∘ co.φ) k)).val.toSolutionOn t (Φ.map (co.φ k) q) ≤
        (9 * K) ^ 2 := by
    intro k
    exact standard_closed_source_ricci_bound (S ((φ ∘ co.φ) k)) t
      (Φ.map (co.φ k) q) K
      (Real.sqrt_le_iff.mp (hRm (S ((φ ∘ co.φ) k)) t ht (Φ.map (co.φ k) q))).2
  have hconv : Tendsto
      (fun k : ℕ =>
        DifferentialGeometry.Geometry.Metric.Family.ricciNorm (S ((φ ∘ co.φ) k)).val.toSolutionOn t (Φ.map (co.φ k) q))
      atTop (𝓝 (normSq0S (co.gInf t) q 2 (metricRicci (co.gInf t) q))) :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData.ricNorm_convergence_at Φ P.metric bf hsrc htgt
      0 τ Λ⁻¹ hcLow hbound hcovTail co ht q
  have hRic : normSq0S (co.gInf t) q 2 (metricRicci (co.gInf t) q) ≤ (9 * K) ^ 2 := by
    exact le_of_tendsto hconv (Filter.Eventually.of_forall hRicSource)
  have hRicRoot : Real.sqrt (normSq0S (co.gInf t) q 2 (metricRicci (co.gInf t) q)) ≤ 9 * K :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hRic⟩
  have hR := sqrt_normSq_metricRm04_le_ricci_three (co.gInf t) q (by
    change Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardClosedLimitCurvature.E3 = 3
    simp)
  have hRRoot : Real.sqrt (normSq0S (co.gInf t) q 4 (metricRm04 (co.gInf t) q)) ≤ 567 * K := by
    calc
      _ ≤ 63 * (9 * K) :=
        hR.trans (mul_le_mul_of_nonneg_left hRicRoot (by norm_num))
      _ = 567 * K := by ring
  exact (Real.sqrt_le_iff.mp hRRoot).2

end Maps
end DifferentialGeometry.RicciFlow
