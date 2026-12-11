module

public import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition
public import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Parameter
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.TerminalJetLimits
public import DifferentialGeometry.Analysis.Calculus.UniformCauchy
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.TerminalTimeLipschitz
public import DifferentialGeometry.Geometry.Metric.Convergence.Compactness.Precompactness
public import DifferentialGeometry.Topology.LocalHomeomorph.LocalHomeomorphism
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.DenselyOrdered
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.RicciFlow.Compactness.Metric
open DifferentialGeometry.Geometry.Coordinates.Frame
open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators NNReal
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Calculus.MapConvergence
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow.Compactness.Metric

export DifferentialGeometry.Analysis (spatial_iteratedFDeriv_contDiffOn)

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance spatialTimeC2 : IsManifold I 2 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

omit [SigmaCompactSpace M] in
theorem solution_chartGram_jets_tendsto_regular {D : TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {t : ℝ} (ht : t ∈ D.regular) (p : M) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I p).target) (r : ℕ) (i j : Fin (Module.finrank ℝ E)) :
    TendstoUniformlyOn (fun s => iteratedFDeriv ℝ r
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric s) p i j))
      (iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric t) p i j)) (𝓝 t) K := by
  have hG := DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn.chartGramOnE_contDiffOn (I := I)
    hS.smoothMetric (J := D.regular) (fun _ h => h) p i j
  have h := hG.tendstoUniformlyOn_iteratedFDeriv_snd
    (G := fun s y => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric s) p i j y) isOpen_interior hK
    (fun y hy => (isOpen_extChartAt_target (I := I) p).interior_eq.symm ▸ hKt hy) r
    (by exact_mod_cast le_top) ht
  simpa only [nhdsWithin_eq_nhds.mpr (D.regular_isOpen.mem_nhds ht)] using h

variable [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]

theorem solution_chartGram_jets_tendsto_terminal_at_chart_point
    {D : TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular) (p x : M)
    (hx : x ∈ (extChartAt I p).source) :
    ∃ W : Set E, IsOpen W ∧ extChartAt I p x ∈ W ∧ W ⊆ (extChartAt I p).target ∧
      ∀ r : ℕ, ∀ i j : Fin (Module.finrank ℝ E),
        TendstoUniformlyOn (fun t => iteratedFDeriv ℝ r
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric t) p i j))
          (iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric b) p i j)) (𝓝[<] b) W := by
  classical
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨V, c, L, hV, hpV, _hVc, _hac, hcb, hL, hlip⟩ :=
    exists_local_metric_time_lipschitz_before_terminal S hS hab hslab hreg x
  obtain ⟨K, hK, hpK, hKV⟩ := exists_compact_between isCompact_singleton
    (hV.inter (chartAt H p).open_source)
    (Set.singleton_subset_iff.mpr ⟨hpV, by
      simpa only [extChartAt_source_eq_chartAt_source (I := I)] using hx⟩)
  have hKchart : K ⊆ (chartAt H p).source := fun x hx => (hKV hx).2
  let W : Set E := (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' interior K
  have hW : IsOpen W := (continuousOn_extChartAt_symm (I := I) p).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := I) p) isOpen_interior
  have hpW : extChartAt I p x ∈ W := by
    refine ⟨(extChartAt I p).map_source hx, ?_⟩
    change (extChartAt I p).symm (extChartAt I p x) ∈ interior K
    rw [(extChartAt I p).left_inv hx]
    exact hpK (Set.mem_singleton x)
  refine ⟨W, hW, hpW, fun _ hx => hx.1, ?_⟩
  intro r i j
  have hcauchy (q : ℕ) : UniformCauchySeqOn (fun t => iteratedFDeriv ℝ q
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric t) p i j)) (𝓝[<] b) W := by
    obtain ⟨C, hC, hchart⟩ := DifferentialGeometry.Geometry.Metric.Convergence.Compactness.chartJet_sub_le (I := I) (S.metric c) p hK hKchart q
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

theorem solution_chartGram_jets_tendsto_on_ancient_carrier {D : TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {b t : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (ht : t ≤ b) (p x : M) (hx : x ∈ (extChartAt I p).source) :
    ∃ W : Set E, IsOpen W ∧ extChartAt I p x ∈ W ∧ W ⊆ (extChartAt I p).target ∧
      ∀ r : ℕ, ∀ i j : Fin (Module.finrank ℝ E), ∀ K : Set E, IsCompact K → K ⊆ W →
        TendstoUniformlyOn (fun s => iteratedFDeriv ℝ r
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric s) p i j))
          (iteratedFDeriv ℝ r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric t) p i j)) (𝓝[Iic b] t) K := by
  rcases ht.lt_or_eq with htb | htb
  · refine ⟨(extChartAt I p).target, isOpen_extChartAt_target p,
      (extChartAt I p).map_source hx, subset_rfl, ?_⟩
    intro r i j K hK hKt V hV
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
      ((solution_chartGram_jets_tendsto_regular S hS (by rwa [hregular]) p hK hKt r i j) V hV)
  · subst t
    obtain ⟨W, hW, hpW, hWt, htime⟩ := solution_chartGram_jets_tendsto_terminal_at_chart_point S hS
      (by linarith : b - 1 < b)
      (fun s hs => by rw [hcarrier]; exact hs.2)
      (fun s hs => by rw [hregular]; exact hs.2) p x hx
    refine ⟨W, hW, hpW, hWt, ?_⟩
    intro r i j K _hK hKW
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rw [← insert_Iio, nhdsWithin_insert, eventually_sup, eventually_pure]
    constructor
    · exact fun y _hy => by simpa only [dist_self] using hε
    · exact (Metric.tendstoUniformlyOn_iff.mp ((htime r i j).mono hKW)) ε hε

theorem solution_chartGram_mapCInf_of_time_tendsto {D : TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {b t : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (ht : t ≤ b) (p x : M) (hx : x ∈ (extChartAt I p).source) :
    ∃ W : Set E, IsOpen W ∧ extChartAt I p x ∈ W ∧ W ⊆ (extChartAt I p).target ∧
      ∀ τ : ℕ → ℝ, (∀ n, τ n ≤ b) → Tendsto τ atTop (𝓝 t) →
      ∀ i j : Fin (Module.finrank ℝ E), MapCInfConvergenceOnCompacts W
        (fun n => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric (τ n)) p i j)
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric t) p i j) := by
  obtain ⟨W, hW, hpW, hWt, htime⟩ :=
    solution_chartGram_jets_tendsto_on_ancient_carrier S hS hcarrier hregular ht p x hx
  refine ⟨W, hW, hpW, hWt, ?_⟩
  intro τ hτ hτt i j K hK hKW m
  apply mapCPConvergenceOn_of_tendstoUniformlyOn hW hKW
    (fun n => ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) (S.metric (τ n)) p i j).mono hWt).of_le
      (by exact_mod_cast le_top))
    (((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) (S.metric t) p i j).mono hWt).of_le
      (by exact_mod_cast le_top))
  intro r _hr
  exact (htime r i j K hK hKW).seq_tendstoUniformlyOn τ
    (tendsto_nhdsWithin_iff.mpr ⟨hτt, Filter.Eventually.of_forall hτ⟩)

end Geometry
end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
