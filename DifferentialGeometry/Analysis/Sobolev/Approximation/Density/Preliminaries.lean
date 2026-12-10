module

public import DifferentialGeometry.Analysis.Sobolev.Chart.ChartTransition.ChartPullbackSmooth

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.Approximation.Density




variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem contMDiff_finsetSum_chartPullback
    [T2Space M]
    {ι : Type*} (S : Finset ι) (α : ι → M)
    (ψ : ι → EuclN → ℝ)
    (hψ_smooth : ∀ i ∈ S, ContDiff ℝ (⊤ : ℕ∞) (ψ i))
    (hψ_compact : ∀ i ∈ S, HasCompactSupport (ψ i))
    (hψ_support : ∀ i ∈ S,
      tsupport (ψ i) ⊆ Chart.chartTargetEuclid (I := I) (M := M) (α i)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x : M => ∑ i ∈ S, Chart.chartPullback I (α i) (ψ i) x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact contMDiff_const
  | insert i S hiS ih =>
      have h_smooth_i : ContMDiff I 𝓘(ℝ, ℝ) ∞ (Chart.chartPullback I (α i) (ψ i)) :=
        Chart.chartPullback_contMDiff (I := I) (M := M) (α i)
          (hψ_smooth i (Finset.mem_insert_self i S))
          (hψ_compact i (Finset.mem_insert_self i S))
          (hψ_support i (Finset.mem_insert_self i S))
      have ih' : ContMDiff I 𝓘(ℝ, ℝ) ∞
          (fun x : M => ∑ j ∈ S, Chart.chartPullback I (α j) (ψ j) x) := by
        refine ih ?_ ?_ ?_
        · intro j hj
          exact hψ_smooth j (Finset.mem_insert.mpr (Or.inr hj))
        · intro j hj
          exact hψ_compact j (Finset.mem_insert.mpr (Or.inr hj))
        · intro j hj
          exact hψ_support j (Finset.mem_insert.mpr (Or.inr hj))
      have h_eq : (fun x : M => ∑ j ∈ insert i S, Chart.chartPullback I (α j) (ψ j) x) =
          (fun x : M => Chart.chartPullback I (α i) (ψ i) x +
            ∑ j ∈ S, Chart.chartPullback I (α j) (ψ j) x) := by
        funext x
        rw [Finset.sum_insert hiS]
      rw [h_eq]
      exact h_smooth_i.add ih'

omit [IsManifold I ∞ M] in
lemma chartPushed_finset_sum
    (ρ : SmoothPartitionOfUnity M I M Set.univ) (α : M)
    {ι : Type*} (S : Finset ι) (f : ι → M → ℝ) :
    Chart.chartPushed (I := I) (M := M) ρ α (fun x => ∑ i ∈ S, f i x) =
      (fun y => ∑ i ∈ S,
        Chart.chartPushed (I := I) (M := M) ρ α (f i) y) := by
  classical
  funext y
  unfold Chart.chartPushed
  rw [Finset.mul_sum]

omit [IsManifold I ∞ M] in
lemma chartPushed_sub
    (ρ : SmoothPartitionOfUnity M I M Set.univ) (α : M)
    (u v : M → ℝ) :
    Chart.chartPushed (I := I) (M := M) ρ α (fun x => u x - v x) =
      (fun y =>
        Chart.chartPushed (I := I) (M := M) ρ α u y -
          Chart.chartPushed (I := I) (M := M) ρ α v y) := by
  funext y
  unfold Chart.chartPushed
  ring

theorem MemWkpChart_finset_sum
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ι : Type*} (S : Finset ι) (f : ι → M → ℝ)
    (hf : ∀ i ∈ S, Chart.MemWkpChart (I := I) (M := M) k p (f i)) :
    Chart.MemWkpChart (I := I) (M := M) k p (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact Chart.MemWkpChart_zero_fun (I := I) (M := M) hp
  | insert i S hiS ih =>
      have hi : Chart.MemWkpChart (I := I) (M := M) k p (f i) :=
        hf i (Finset.mem_insert_self i S)
      have ih' : Chart.MemWkpChart (I := I) (M := M) k p
          (fun x : M => ∑ j ∈ S, f j x) :=
        ih (fun j hj => hf j (Finset.mem_insert.mpr (Or.inr hj)))
      have h_eq : (fun x : M => ∑ j ∈ insert i S, f j x) =
          (fun x : M => f i x + ∑ j ∈ S, f j x) := by
        funext x
        rw [Finset.sum_insert hiS]
      rw [h_eq]
      exact Chart.MemWkpChart_add (I := I) (M := M) hp hi ih'

theorem wkpNormChart_finset_sum_le
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ι : Type*} (S : Finset ι) (f : ι → M → ℝ)
    (hf : ∀ i ∈ S, Chart.MemWkpChart (I := I) (M := M) k p (f i)) :
    Chart.wkpNormChart (I := I) (M := M) k p (fun x => ∑ i ∈ S, f i x) ≤
      ∑ i ∈ S, Chart.wkpNormChart (I := I) (M := M) k p (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      rw [Chart.wkpNormChart_zero_fun (I := I) (M := M) hp]
  | insert i S hiS ih =>
      have hi : Chart.MemWkpChart (I := I) (M := M) k p (f i) :=
        hf i (Finset.mem_insert_self i S)
      have hS_mem : ∀ j ∈ S, Chart.MemWkpChart (I := I) (M := M) k p (f j) :=
        fun j hj => hf j (Finset.mem_insert.mpr (Or.inr hj))
      have hS_sum_mem : Chart.MemWkpChart (I := I) (M := M) k p
          (fun x : M => ∑ j ∈ S, f j x) :=
        MemWkpChart_finset_sum (I := I) (M := M) hp S f hS_mem
      have h_eq : (fun x : M => ∑ j ∈ insert i S, f j x) =
          (fun x : M => f i x + ∑ j ∈ S, f j x) := by
        funext x
        rw [Finset.sum_insert hiS]
      rw [h_eq, Finset.sum_insert hiS]
      have h_tri := Chart.wkpNormChart_add_le (I := I) (M := M) hp hi hS_sum_mem
      refine h_tri.trans ?_
      gcongr
      exact ih hS_mem

theorem wkpNormChart_eq_finset_sum
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (u : M → ℝ) :
    Chart.wkpNormChart (I := I) (M := M) k p u =
      ∑ α ∈ DifferentialGeometry.Analysis.Integration.Measure.Family.chartAtlasPOUFinset
              (I := I) (M := M),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) k p
          (Chart.chartPushed (I := I) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
          (Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold Chart.wkpNormChart
  set f : M → ℝ≥0∞ := fun α =>
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) k p
      (Chart.chartPushed (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
      (Chart.chartTargetEuclid (I := I) (M := M) α) with hf_def
  have hf_zero_off : ∀ α : M, α ∉
      DifferentialGeometry.Analysis.Integration.Measure.Family.chartAtlasPOUFinset
        (I := I) (M := M) → f α = 0 := by
    intro α hα
    have hρ_zero : ∀ x : M, (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
        I M α : M → ℝ) x = 0 := by
      intro x
      exact DifferentialGeometry.Analysis.Integration.Measure.Family.chartAtlasPOU_weight_zero_of_notMem
        (I := I) (M := M) hα x
    have hChartPushed_zero : Chart.chartPushed (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u =
        (fun _ => (0 : ℝ)) := by
      funext y
      unfold Chart.chartPushed
      rw [hρ_zero]
      ring
    change DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := Module.finrank ℝ E) k p
      (Chart.chartPushed (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
      (Chart.chartTargetEuclid (I := I) (M := M) α) = 0
    rw [hChartPushed_zero]
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_zero_fun_zero
      (d := Module.finrank ℝ E) hp
      (Chart.chartTargetEuclid_isOpen (I := I) (M := M) α)
  rw [tsum_eq_sum hf_zero_off]




end DifferentialGeometry.Analysis.Sobolev.Approximation.Density
