module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.UniformSpace.UniformEmbedding
public import DifferentialGeometry.Analysis.Integration.Measure.Family.Decomposition
public import DifferentialGeometry.Analysis.Integration.Measure.Family.TimeDerivative
public import DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.Banach
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Completeness.IteratedSobolevBanach
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.SupportAndDomain.IteratedSobolevHalfSpace

public section

section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace WithBoundary.Chart

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem _root_.DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkpHalfSpace.exists_limit_of_wkpNormHalfSpace_cauchy
    {Ω : Set E} (hΩ : Sobolev.Euclidean.IsHalfSpaceRelOpen (d := d) Ω)
    (k : ℕ) (p : ℝ≥0∞) (hp_one : 1 ≤ p)
    {u : ℕ → E → ℝ}
    (hu_mem : ∀ n, Sobolev.Euclidean.MemWkpHalfSpace (d := d) k p (u n) Ω)
    (hu_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      Sobolev.Euclidean.wkpNormHalfSpace (d := d) k p (fun x => u m x - u n x) Ω ≤
        ENNReal.ofReal ε) :
    ∃ u_lim : E → ℝ,
      Sobolev.Euclidean.MemWkpHalfSpace (d := d) k p u_lim Ω ∧
      Filter.Tendsto
        (fun n => Sobolev.Euclidean.wkpNormHalfSpace (d := d) k p (fun x => u n x - u_lim x) Ω)
        Filter.atTop (𝓝 0) := by
  exact Sobolev.Euclidean.MemWkp.exists_limit_of_wkpNorm_cauchy (Sobolev.Euclidean.interiorHalfSpace_isOpen hΩ) k p hp_one
    hu_mem hu_cauchy

end WithBoundary.Chart
end Sobolev
end Analysis
end DifferentialGeometry

end

end

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace WithBoundary

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

theorem tendsto_wkpNormChart_zero
    [CompactSpace M] [T2Space M]
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ι : Type*} {l : Filter ι} {f : ι → M → ℝ}
    (h : ∀ α : M, Tendsto
      (fun j => DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
        (d := n) k p
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M) α (f j))
        (chartTargetEuclid (n := n) (M := M) α)) l (𝓝 0)) :
    Tendsto (fun j => wkpNormChart (n := n) (M := M) k p (f j)) l (𝓝 0) := by
  classical
  let S := DifferentialGeometry.Analysis.Integration.Measure.Family.chartAtlasPOUFinset
    (I := modelWithCornersEuclideanHalfSpace n) (M := M)
  have heq : ∀ j, wkpNormChart (n := n) (M := M) k p (f j) =
      ∑ α ∈ S, DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
        (d := n) k p
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M) α (f j))
        (chartTargetEuclid (n := n) (M := M) α) := by
    intro j
    apply tsum_eq_sum
    intro α hα
    have hzero : chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M) α (f j) = fun _ => 0 := by
      funext y
      simp only [chartPushed,
        DifferentialGeometry.Analysis.Integration.Measure.Family.chartAtlasPOU_weight_zero_of_notMem hα,
        zero_mul]
    rw [hzero]
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace_zero_fun_zero hp
      (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)
  simp_rw [heq]
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum S (fun α _ => h α)

theorem wkpNormChart_cauchy_of_seminormCauchySeq
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} {p : ℝ≥0∞} {hp : 1 ≤ p}
    {f : ℕ → WkpChart (n := n) (M := M) k p hp}
    (hf : CauchySeq f) :
    ∀ ε > 0, ∃ N, ∀ i j, N ≤ i → N ≤ j →
      wkpNormChart (n := n) (M := M) k p
        (fun x => wkpChartFun (f i) x - wkpChartFun (f j) x) ≤
        ENNReal.ofReal ε := by
  intro ε hε_pos
  rw [Metric.cauchySeq_iff] at hf
  obtain ⟨N, hN⟩ := hf ε hε_pos
  refine ⟨N, ?_⟩
  intro i j hi hj
  have hdist := hN i hi j hj
  rw [dist_eq_norm] at hdist
  have h_norm_eq : ‖f i - f j‖ =
      (wkpNormChart (n := n) (M := M) k p (wkpChartFun (f i - f j))).toReal :=
    rfl
  rw [h_norm_eq] at hdist
  have h_sub_val :
      wkpChartFun (f i - f j) =
        fun x => wkpChartFun (f i) x - wkpChartFun (f j) x := by
    ext x; rfl
  rw [h_sub_val] at hdist
  have h_lt_top : wkpNormChart (n := n) (M := M) k p
      (fun x => wkpChartFun (f i) x - wkpChartFun (f j) x) < ⊤ :=
    wkpNormChart_lt_top_of_memWkpChart (n := n) (M := M) hp
      (MemWkpChart_sub (n := n) (M := M) hp
        (wkpChartFun_memWkpChart (f i)) (wkpChartFun_memWkpChart (f j)))
  have h_ne_top : wkpNormChart (n := n) (M := M) k p
      (fun x => wkpChartFun (f i) x - wkpChartFun (f j) x) ≠ ⊤ := h_lt_top.ne
  rw [← ENNReal.ofReal_toReal h_ne_top]
  exact ENNReal.ofReal_le_ofReal hdist.le

theorem chartPushed_cauchy_of_wkpNormChart_cauchy
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} {p : ℝ≥0∞} {hp : 1 ≤ p}
    {f : ℕ → WkpChart (n := n) (M := M) k p hp}
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ i j, N ≤ i → N ≤ j →
      wkpNormChart (n := n) (M := M) k p
        (fun x => wkpChartFun (f i) x - wkpChartFun (f j) x) ≤
        ENNReal.ofReal ε)
    (α : M) :
    ∀ ε > 0, ∃ N, ∀ i j, N ≤ i → N ≤ j →
      DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
        (d := n) k p
        (fun y => chartPushed (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M) α
          (wkpChartFun (f i)) y -
          chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α
            (wkpChartFun (f j)) y)
        (chartTargetEuclid (n := n) (M := M) α) ≤ ENNReal.ofReal ε := by
  intro ε hε_pos
  obtain ⟨N, hN⟩ := h_cauchy ε hε_pos
  refine ⟨N, ?_⟩
  intro i j hi hj
  have h_le := hN i j hi hj
  have h_chartPushed_eq : (fun y => chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M) α
        (wkpChartFun (f i)) y -
        chartPushed (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M) α
          (wkpChartFun (f j)) y) =
      chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M) α
        (fun x => wkpChartFun (f i) x - wkpChartFun (f j) x) := by
    funext y
    unfold chartPushed
    ring
  rw [h_chartPushed_eq]
  unfold wkpNormChart at h_le
  exact le_trans
    (le_tsum (f := fun α' : M =>
      Euclidean.wkpNormHalfSpace (d := n) k p
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M) α'
          (fun x => wkpChartFun (f i) x - wkpChartFun (f j) x))
        (chartTargetEuclid (n := n) (M := M) α')) α)
    h_le

theorem exists_chart_limit
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    {hp : 1 ≤ p}
    {f : ℕ → WkpChart (n := n) (M := M) k p hp}
    (h_cauchy : ∀ ε > 0, ∃ N, ∀ i j, N ≤ i → N ≤ j →
      wkpNormChart (n := n) (M := M) k p
        (fun x => wkpChartFun (f i) x - wkpChartFun (f j) x) ≤
        ENNReal.ofReal ε)
    (α : M) :
    ∃ v_α : EuclideanSpace ℝ (Fin n) → ℝ,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkpHalfSpace
        (d := n) k p v_α
        (chartTargetEuclid (n := n) (M := M) α) ∧
      Tendsto
        (fun N =>
          DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
            (d := n) k p
            (fun y => chartPushed (n := n) (M := M)
              (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
                (modelWithCornersEuclideanHalfSpace n) M) α
              (wkpChartFun (f N)) y - v_α y)
            (chartTargetEuclid (n := n) (M := M) α))
        atTop (𝓝 0) := by
  have h_chart_cauchy := chartPushed_cauchy_of_wkpNormChart_cauchy
    (n := n) (M := M) (hp := hp) h_cauchy α
  exact
    Analysis.Sobolev.Euclidean.MemWkpHalfSpace.exists_limit_of_wkpNormHalfSpace_cauchy
    (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)
    k p hp_one (fun N => (wkpChartFun_memWkpChart (f N)) α) h_chart_cauchy

theorem chartPushed_tendstoInMeasure
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {hp : 1 ≤ p}
    {f : ℕ → WkpChart (n := n) (M := M) k p hp}
    (α : M)
    {v_α : EuclideanSpace ℝ (Fin n) → ℝ}
    (h_v : Tendsto
      (fun N =>
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) k p
          (fun y => chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α
            (wkpChartFun (f N)) y - v_α y)
          (chartTargetEuclid (n := n) (M := M) α))
      atTop (𝓝 0)) :
    TendstoInMeasure
      (volume.restrict
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α)))
      (fun N => chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M) α
        (wkpChartFun (f N)))
      atTop v_α := by
  have h_eLp : Tendsto
      (fun N => eLpNorm
        (fun y => chartPushed (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M) α
          (wkpChartFun (f N)) y - v_α y)
        p (volume.restrict
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
              (chartTargetEuclid (n := n) (M := M) α))))
      atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε_pos
    rw [ENNReal.tendsto_atTop_zero] at h_v
    obtain ⟨N, hN⟩ := h_v ε hε_pos
    refine ⟨N, ?_⟩
    intro N' hN'
    have h_eLp_le_wkp :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.eLpNorm_iterWeakPartial_le_wkpNorm
        (d := n) (k := k) p
        (fun y => chartPushed (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M) α
          (wkpChartFun (f N')) y - v_α y)
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α)) 0 (Nat.zero_le _) ![]
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial_zero]
      at h_eLp_le_wkp
    change eLpNorm _ p _ ≤ ε
    exact le_trans h_eLp_le_wkp (hN N' hN')
  have hp_zero : p ≠ 0 := by
    intro h
    rw [h] at hp_one
    exact absurd hp_one (by norm_num : ¬ ((1 : ℝ≥0∞) ≤ 0))
  exact tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top hp_zero hp_top
    h_eLp

theorem exists_subseq_chartPushed_ae_tendsto
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {hp : 1 ≤ p}
    {f : ℕ → WkpChart (n := n) (M := M) k p hp}
    (α : M)
    {v_α : EuclideanSpace ℝ (Fin n) → ℝ}
    (h_v : Tendsto
      (fun N =>
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) k p
          (fun y => chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α
            (wkpChartFun (f N)) y - v_α y)
          (chartTargetEuclid (n := n) (M := M) α))
      atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ y ∂(volume.restrict
              (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
                (chartTargetEuclid (n := n) (M := M) α))),
        Tendsto
          (fun i => chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α
            (wkpChartFun (f (ns i))) y)
          atTop (𝓝 (v_α y)) := by
  have h_meas := chartPushed_tendstoInMeasure (n := n) (M := M)
    (hp := hp) hp_one hp_top α h_v
  exact h_meas.exists_seq_tendsto_ae

end WithBoundary
end Sobolev
end Analysis
end DifferentialGeometry
