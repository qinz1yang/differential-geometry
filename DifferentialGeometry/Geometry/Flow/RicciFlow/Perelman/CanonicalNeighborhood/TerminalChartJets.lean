module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.TerminalJetLimits
public import DifferentialGeometry.Analysis.Calculus.UniformCauchy
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.TerminalTimeLipschitz
public import DifferentialGeometry.Geometry.Metric.Convergence.Compactness.Precompactness
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.DenselyOrdered
import all Mathlib.Topology.Order.OrderClosed

public section

noncomputable section
open Filter
open scoped Topology Manifold ContDiff BigOperators NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Metric.Convergence.Compactness
open DifferentialGeometry.Geometry.Coordinates.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

theorem solution_chartGram_jets_tendsto_terminal
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular) (p : M) :
    ∃ W : Set E, IsOpen W ∧ extChartAt I p p ∈ W ∧ W ⊆ (extChartAt I p).target ∧
      ∀ r : ℕ, ∀ i j : Fin (Module.finrank ℝ E),
        TendstoUniformlyOn (fun t => iteratedFDeriv ℝ r
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric t) p i j))
          (iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric b) p i j)) (𝓝[<] b) W := by
  classical
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨V, c, L, hV, hpV, _hVc, _hac, hcb, hL, hlip⟩ :=
    Compactness.Metric.exists_local_metric_time_lipschitz_before_terminal S hS hab hslab hreg p
  obtain ⟨K, hK, hpK, hKV⟩ := exists_compact_between isCompact_singleton
    (hV.inter (chartAt H p).open_source)
    (Set.singleton_subset_iff.mpr ⟨hpV, mem_chart_source H p⟩)
  have hKchart : K ⊆ (chartAt H p).source := fun x hx => (hKV hx).2
  let W : Set E := (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' interior K
  have hW : IsOpen W := (continuousOn_extChartAt_symm (I := I) p).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := I) p) isOpen_interior
  have hpW : extChartAt I p p ∈ W := by
    refine ⟨(extChartAt I p).map_source (mem_extChartAt_source p), ?_⟩
    change (extChartAt I p).symm (extChartAt I p p) ∈ interior K
    rw [(extChartAt I p).left_inv (mem_extChartAt_source p)]
    exact hpK (Set.mem_singleton p)
  refine ⟨W, hW, hpW, fun _ hx => hx.1, ?_⟩
  intro r i j
  have hcauchy (q : ℕ) : UniformCauchySeqOn (fun t => iteratedFDeriv ℝ q
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric t) p i j)) (𝓝[<] b) W := by
    obtain ⟨C, hC, hchart⟩ := chartJet_sub_le (I := I) (S.metric c) p hK hKchart q
    let B : ℝ≥0 := ⟨C * ∑ k ∈ Finset.range (q + 1), L k,
      mul_nonneg hC (Finset.sum_nonneg fun k _ => hL k)⟩
    apply DifferentialGeometry.Analysis.uniformCauchySeqOn_nhdsLT_of_lipschitzOnWith hcb _ W B
    intro y hy
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    let x := (extChartAt I p).symm y
    have hxK : x ∈ K := interior_subset hy.2
    have hxy : extChartAt I p x = y := (extChartAt I p).right_inv hy.1
    rw [dist_eq_norm, Real.dist_eq]
    have hsum : (∑ k ∈ Finset.range (q + 1),
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) k (S.metric s) (S.metric t) (S.metric c) x)
        ≤ (∑ k ∈ Finset.range (q + 1), L k) * |s - t| := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => hlip k s ⟨hs.1.le, hs.2⟩
        t ⟨ht.1.le, ht.2⟩ x (subset_closure (hKV hxK).1)
    have hh := (hchart (S.metric s) (S.metric t) x hxK i j).trans
      (mul_le_mul_of_nonneg_left hsum hC)
    change _ ≤ (C * ∑ k ∈ Finset.range (q + 1), L k) * |s - t|
    simpa only [hxy, mul_assoc] using hh
  apply DifferentialGeometry.Analysis.tendstoUniformlyOn_iteratedFDeriv_of_uniformCauchySeqOn hW
    (fun t => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric t) p i j)
    (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric b) p i j) r
    (fun t => (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) (S.metric t) p i j).mono
      (fun _ hy => hy.1)) (fun q _ => hcauchy q) ?_ r le_rfl
  intro y _hy
  have hnear : ∀ᶠ t in 𝓝[<] b, t ∈ Set.Ioo a b := Ioo_mem_nhdsLT hab
  have htime : Tendsto (fun t : ℝ => t) (𝓝[<] b) (𝓝[D.carrier] b) :=
    tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds,
      hnear.mono fun t ht => hslab ⟨ht.1.le, ht.2.le⟩⟩
  simpa only [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply, Function.comp_def, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using
    (hS.smoothMetric.coeff_cont ((extChartAt I p).symm y)
      (chartBasisVecFiber (I := I) p i ((extChartAt I p).symm y))
      (chartBasisVecFiber (I := I) p j ((extChartAt I p).symm y))
      b
      (hslab ⟨hab.le, le_rfl⟩)).tendsto.comp htime

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
