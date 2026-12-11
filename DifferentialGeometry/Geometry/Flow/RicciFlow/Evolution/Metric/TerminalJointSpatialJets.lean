module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.TerminalJetLimits
public import DifferentialGeometry.Analysis.Calculus.UniformCauchy
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.TerminalTimeLipschitz
public import DifferentialGeometry.Analysis.Calculus.UniformConvergence
public import DifferentialGeometry.Geometry.Metric.Convergence.Compactness.Precompactness
public import DifferentialGeometry.Topology.LocalHomeomorph.LocalHomeomorphism
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.DenselyOrdered
import all Mathlib.Topology.Order.OrderClosed

public section

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff BigOperators NNReal

namespace DifferentialGeometry.RicciFlow.Evolution.Metric

open DifferentialGeometry.Geometry.Coordinates.Frame

open DifferentialGeometry.Geometry.Metric.Convergence.Compactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

private theorem chartGram_jets_tendsto_terminal_near_chart_point
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hab : a < b) (hslab : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular) (p x : M) (hxchart : x ∈ (chartAt H p).source) :
    ∃ W : Set E, IsOpen W ∧ extChartAt I p x ∈ W ∧ W ⊆ (extChartAt I p).target ∧
      ∀ r : ℕ, ∀ i j : Fin (Module.finrank ℝ E),
        TendstoUniformlyOn (fun t => iteratedFDeriv ℝ r
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric t) p i j))
          (iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric b) p i j)) (𝓝[<] b) W := by
  classical
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨V, c, L, hV, hxV, _, _, hcb, hL, hlip⟩ :=
    Compactness.Metric.exists_local_metric_time_lipschitz_before_terminal S hS hab hslab hreg x
  obtain ⟨K, hK, hxK, hKV⟩ := exists_compact_between isCompact_singleton
    (hV.inter (chartAt H p).open_source) (singleton_subset_iff.mpr ⟨hxV, hxchart⟩)
  have hKchart : K ⊆ (chartAt H p).source := fun z hz => (hKV hz).2
  let W : Set E := (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' interior K
  have hW : IsOpen W := (continuousOn_extChartAt_symm (I := I) p).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := I) p) isOpen_interior
  have hxsource : x ∈ (extChartAt I p).source := by simpa only [extChartAt_source] using hxchart
  have hxW : extChartAt I p x ∈ W := by
    refine ⟨(extChartAt I p).map_source hxsource, ?_⟩
    change (extChartAt I p).symm (extChartAt I p x) ∈ interior K
    rw [(extChartAt I p).left_inv hxsource]
    exact hxK (mem_singleton x)
  refine ⟨W, hW, hxW, fun _ hz => hz.1, ?_⟩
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
    let z := (extChartAt I p).symm y
    have hzK : z ∈ K := interior_subset hy.2
    have hzy : extChartAt I p z = y := (extChartAt I p).right_inv hy.1
    rw [dist_eq_norm, Real.dist_eq]
    have hsum : (∑ k ∈ Finset.range (q + 1),
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) k (S.metric s) (S.metric t) (S.metric c) z)
        ≤ (∑ k ∈ Finset.range (q + 1), L k) * |s - t| := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => hlip k s ⟨hs.1.le, hs.2⟩
        t ⟨ht.1.le, ht.2⟩ z (subset_closure (hKV hzK).1)
    have hh := (hchart (S.metric s) (S.metric t) z hzK i j).trans
      (mul_le_mul_of_nonneg_left hsum hC)
    change _ ≤ (C * ∑ k ∈ Finset.range (q + 1), L k) * |s - t|
    simpa only [hzy, mul_assoc] using hh
  apply DifferentialGeometry.Analysis.tendstoUniformlyOn_iteratedFDeriv_of_uniformCauchySeqOn hW
    (fun t => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric t) p i j)
    (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric b) p i j) r
    (fun t => (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) (S.metric t) p i j).mono
      (fun _ hy => hy.1)) (fun q _ => hcauchy q) ?_ r le_rfl
  intro y _
  have hnear : ∀ᶠ t in 𝓝[<] b, t ∈ Ioo a b := Ioo_mem_nhdsLT hab
  have htime : Tendsto (fun t : ℝ => t) (𝓝[<] b) (𝓝[D.carrier] b) :=
    tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds,
      hnear.mono fun t ht => hslab ⟨ht.1.le, ht.2.le⟩⟩
  simpa only [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply, Function.comp_def, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using
    (hS.smoothMetric.coeff_cont ((extChartAt I p).symm y)
      (chartBasisVecFiber (I := I) p i ((extChartAt I p).symm y))
      (chartBasisVecFiber (I := I) p j ((extChartAt I p).symm y))
      b (hslab ⟨hab.le, le_rfl⟩)).tendsto.comp htime

theorem solution_chartGram_jets_continuousOn_closed
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular) (p : M) :
    ∀ r : ℕ, ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ r
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric q.1) p i j) q.2)
        (Icc c b ×ˢ (extChartAt I p).target) := by
  intro r i j
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  by_cases htb : t = b
  · subst t
    have hxchart : (extChartAt I p).symm y ∈ (chartAt H p).source := by
      simpa only [extChartAt_source] using (extChartAt I p).map_target hy
    obtain ⟨W, hW, hyW, _, hlim⟩ := chartGram_jets_tendsto_terminal_near_chart_point
      S hS (hac.trans hcb) hslab hreg p ((extChartAt I p).symm y) hxchart
    rw [(extChartAt I p).right_inv hy] at hyW
    have hspatial : ContinuousAt
        (iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric b) p i j)) y :=
      ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) (S.metric b) p i j).contDiffAt
        ((isOpen_extChartAt_target (I := I) p).mem_nhds hy)).continuousAt_iteratedFDeriv
        (by exact_mod_cast le_top)
    have hlocal := DifferentialGeometry.Analysis.continuousWithinAt_prod_of_tendstoUniformlyOn (hlim r i j)
      hspatial.continuousWithinAt
    have hfull : ContinuousWithinAt (fun q : ℝ × E => iteratedFDeriv ℝ r
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric q.1) p i j) q.2)
        (Iic b ×ˢ (univ : Set E)) (b, y) := by
      simpa only [ContinuousWithinAt, nhdsWithin_prod_eq, nhdsWithin_univ,
        nhdsWithin_eq_nhds.mpr (hW.mem_nhds hyW)] using hlocal
    exact hfull.mono (fun q hq => ⟨hq.1.2, mem_univ _⟩)
  · have htreg : t ∈ D.regular := hreg ⟨hac.trans_le ht.1, lt_of_le_of_ne ht.2 htb⟩
    have hyint : y ∈ interior (extChartAt I p).target :=
      (isOpen_extChartAt_target (I := I) p).interior_eq.symm ▸ hy
    have hsmooth : ContDiffAt ℝ ∞
        (fun q : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric q.1) p i j q.2) (t, y) :=
      (DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn.chartGramOnE_contDiffOn (I := I) (g_fam := S.metric)
        hS.smoothMetric (J := D.regular) (fun _ h => h) p i j).contDiffAt
          ((D.regular_isOpen.prod isOpen_interior).mem_nhds ⟨htreg, hyint⟩)
    exact (DifferentialGeometry.Analysis.spaceJet_contAt hsmooth r
      (by exact_mod_cast le_top)).continuousWithinAt

end DifferentialGeometry.RicciFlow.Evolution.Metric
