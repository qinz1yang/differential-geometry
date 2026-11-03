module

public import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.NirenbergInterior.ThirdMixedPartial
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.MixedPartials

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace IteratedMixedPartials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.ChartPushedWeakPartialOnVolume
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientH1LipschitzBound
open DifferentialGeometry.Analysis.Laplacian.H1ComplWeakPartialLimit
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainChartData
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.DiffChartChosenFirstPartial
open DifferentialGeometry.Analysis.Laplacian.ChosenThirdMixedPartialChartPushed
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def chosenMthMixedPartialChartPushedU
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) :
    ∀ (m : ℕ), (Fin m → Fin (Module.finrank ℝ E)) → EuclN → ℝ
  | 0, _ =>
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ)
  | m + 1, idx =>
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 (idx (Fin.last m))
        (chosenMthMixedPartialChartPushedU g α u_h m (Fin.init idx))
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem chosenMthMixedPartialChartPushedU_zero
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (idx : Fin 0 → Fin (Module.finrank ℝ E)) :
    chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h 0 idx =
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ) := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem chosenMthMixedPartialChartPushedU_succ
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (m : ℕ) (idx : Fin (m + 1) → Fin (Module.finrank ℝ E)) :
    chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h (m + 1) idx =
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 (idx (Fin.last m))
        (chosenMthMixedPartialChartPushedU (I := I) (M := M)
          g α u_h m (Fin.init idx))
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α) := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem chosenMthMixedPartialChartPushedU_one_eq_chosenFirstPartial
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (idx : Fin 1 → Fin (Module.finrank ℝ E)) :
    chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h 1 idx =
      chartPushedChosenFirstPartial (I := I) (M := M) g α u_h (idx 0) := by
  rw [chosenMthMixedPartialChartPushedU_succ]
  rw [chosenMthMixedPartialChartPushedU_zero]
  unfold chartPushedChosenFirstPartial
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem chosenMthMixedPartialChartPushedU_two_eq_chosenSecondPartialChartPushedU
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (i l : Fin (Module.finrank ℝ E))
    (idx : Fin 2 → Fin (Module.finrank ℝ E))
    (h_idx_0 : idx 0 = i) (h_idx_1 : idx 1 = l) :
    chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h 2 idx =
      chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l := by
  rw [chosenMthMixedPartialChartPushedU_succ]
  rw [chosenMthMixedPartialChartPushedU_succ]
  rw [chosenMthMixedPartialChartPushedU_zero]
  have h_last_1 : idx (Fin.last 1) = l := by
    have : (Fin.last 1 : Fin 2) = 1 := rfl
    rw [this, h_idx_1]
  have h_inner_last : (Fin.init idx) (Fin.last 0) = i := by
    have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [h0]
    simp [Fin.init, h_idx_0]
  rw [h_last_1, h_inner_last]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem chosenMthMixedPartialChartPushedU_three_eq_chosenThirdMixedPartialChartPushedU
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (i l j : Fin (Module.finrank ℝ E))
    (idx : Fin 3 → Fin (Module.finrank ℝ E))
    (h_idx_0 : idx 0 = i) (h_idx_1 : idx 1 = l) (h_idx_2 : idx 2 = j) :
    chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h 3 idx =
      chosenThirdMixedPartialChartPushedU (I := I) (M := M) g α u_h i l j := by
  rw [chosenMthMixedPartialChartPushedU_succ]
  have h_last_2 : idx (Fin.last 2) = j := by
    have : (Fin.last 2 : Fin 3) = 2 := rfl
    rw [this, h_idx_2]
  rw [h_last_2]
  have h_initial_0 : (Fin.init idx) 0 = i := by
    simp [Fin.init, h_idx_0]
  have h_initial_1 : (Fin.init idx) 1 = l := by
    simp [Fin.init, h_idx_1]
  have h_inner_eq := chosenMthMixedPartialChartPushedU_two_eq_chosenSecondPartialChartPushedU
    (I := I) (M := M) g α u_h i l (Fin.init idx) h_initial_0 h_initial_1
  rw [h_inner_eq]
  unfold chosenThirdMixedPartialChartPushedU
  rfl

omit [NeZero (Module.finrank ℝ E)] in
private theorem chosenMthMixedPartialChartPushedU_eq_iteratedWeakPartial
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m : ℕ)
    (idx : Fin m → Fin (Module.finrank ℝ E)) :
    chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m idx =
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakPartial 2 m idx
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [chosenMthMixedPartialChartPushedU_succ,
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakPartial_succ, ih]

omit [NeZero (Module.finrank ℝ E)] in
theorem chosenMthMixedPartialChartPushedU_memWkp_of_chartPushed_memWkp
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (m : ℕ) :
    ∀ (k : ℕ),
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (k + m) 2
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α) →
      ∀ (idx : Fin m → Fin (Module.finrank ℝ E)),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) k 2
          (chosenMthMixedPartialChartPushedU
            (I := I) (M := M) g α u_h m idx)
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α) := by
  intro k h_parent idx
  have h := iteratedWeakPartial_memWkp_of_memWkp h_parent idx
  rw [← chosenMthMixedPartialChartPushedU_eq_iteratedWeakPartial] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] in
theorem chosenMthMixedPartialChartPushedU_memLp_two
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (m : ℕ)
    (h_parent : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) m 2
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α))
    (idx : Fin m → Fin (Module.finrank ℝ E)) :
    MemLp
      (chosenMthMixedPartialChartPushedU
        (I := I) (M := M) g α u_h m idx) 2
      ((volume : Measure EuclN).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α)) := by
  have h_parent' : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) (0 + m) 2
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) := by
    simpa only [Nat.zero_add] using h_parent
  have h := iteratedWeakPartial_memWkp_of_memWkp (k := 0) (m := m) h_parent' idx
  rw [MemWkp_zero] at h
  rw [← chosenMthMixedPartialChartPushedU_eq_iteratedWeakPartial] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] in
theorem chosenMthMixedPartialChartPushedU_memW1p_two
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (m : ℕ)
    (h_parent : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) (m + 1) 2
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α))
    (idx : Fin m → Fin (Module.finrank ℝ E)) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (chosenMthMixedPartialChartPushedU
        (I := I) (M := M) g α u_h m idx)
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) := by
  have h_parent' : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) (1 + m) 2
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) := by
    simpa only [Nat.add_comm] using h_parent
  have h := iteratedWeakPartial_memWkp_of_memWkp (k := 1) (m := m) h_parent' idx
  rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p] at h
  rw [← chosenMthMixedPartialChartPushedU_eq_iteratedWeakPartial] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] in
theorem chosenMthMixedPartialChartPushedU_locally_memLp
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (m : ℕ)
    (h_parent : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) m 2
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α))
    (idx : Fin m → Fin (Module.finrank ℝ E))
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_in : K ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α) :
    MemLp
      (chosenMthMixedPartialChartPushedU
        (I := I) (M := M) g α u_h m idx) 2
      ((volume : Measure EuclN).restrict K) := by
  have h_global := chosenMthMixedPartialChartPushedU_memLp_two
    (I := I) (M := M) g α u_h m h_parent idx
  have hK_meas : MeasurableSet K := hK_compact.isClosed.measurableSet
  have h_chart_open :
      IsOpen (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α
  have h_eq : ((volume : Measure EuclN).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α)).restrict K =
        (volume : Measure EuclN).restrict K := by
    rw [Measure.restrict_restrict hK_meas]
    congr 1
    exact Set.inter_eq_self_of_subset_left hK_in
  rw [← h_eq]
  exact h_global.restrict K

end IteratedMixedPartials
end Laplacian
end Analysis
end DifferentialGeometry

end
