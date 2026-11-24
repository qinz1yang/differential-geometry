module

public import DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.TwiceDifferentiated.BilinearH1Compl
public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace IteratedLeibnizCoefficients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.DiffTwiceChartBilinearH1Compl

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private noncomputable def recD {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) :
    ∀ (m : ℕ), (Fin m → E) → E → F
  | 0, _, y => f y
  | m + 1, idx, y =>
      (fderiv ℝ (recD f m (Fin.init idx)) y) (idx (Fin.last m))

private theorem recD_eq_iterated_on {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f U) :
    ∀ (m : ℕ) (idx : Fin m → E) (y : E), y ∈ U →
      recD f m idx y = iteratedFDeriv ℝ m f y (fun k => idx (Fin.rev k)) := by
  intro m
  induction m with
  | zero =>
      intro idx y hy
      simp only [recD, iteratedFDeriv_zero_apply]
  | succ m ih =>
      intro idx y hy
      rw [recD]
      have hrec : recD f m (Fin.init idx) =ᶠ[𝓝 y]
          fun z => iteratedFDeriv ℝ m f z (fun k => (Fin.init idx) (Fin.rev k)) := by
        filter_upwards [hU.mem_nhds hy] with z hz
        exact ih (Fin.init idx) z hz
      rw [hrec.fderiv_eq]
      have hD : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) y :=
        ((hf.contDiffAt (hU.mem_nhds hy)).iteratedFDeriv_right (m := ∞) (by simp)).differentiableAt
          (by simp)
      rw [fderiv_continuousMultilinear_apply_const hD]
      rw [ContinuousLinearMap.flipMultilinear_apply_apply]
      rw [show idx (Fin.last m) = idx ((0 : Fin (m + 1)).rev) by rw [Fin.rev_zero]]
      rw [show (fun k : Fin m => (Fin.init idx) (Fin.rev k)) =
          Fin.tail (fun k : Fin (m + 1) => idx (Fin.rev k)) by
        funext k
        simp only [Fin.tail, Fin.rev_succ, Fin.init]]
      rw [← iteratedFDeriv_succ_apply_left (f := f) (x := y)
        (m := fun k => idx (Fin.rev k))]

noncomputable def weightedInvGramMthDerivOnEuclid
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) :
    ∀ (m : ℕ), (Fin m → Fin (Module.finrank ℝ E)) → EuclN → ℝ
  | 0, _, y => weightedInvGramOnEuclid (I := I) g α i j y
  | m + 1, idx, y =>
      (fderiv ℝ
          (weightedInvGramMthDerivOnEuclid g α i j m (Fin.init idx)) y)
        (EuclideanSpace.single (idx (Fin.last m)) 1)

noncomputable def densityMthDerivOnEuclid
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∀ (m : ℕ), (Fin m → Fin (Module.finrank ℝ E)) → EuclN → ℝ
  | 0, _, y => densityOnEuclid (I := I) g α y
  | m + 1, idx, y =>
      (fderiv ℝ
          (densityMthDerivOnEuclid g α m (Fin.init idx)) y)
        (EuclideanSpace.single (idx (Fin.last m)) 1)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] theorem weightedInvGramMthDerivOnEuclid_zero
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E))
    (idx : Fin 0 → Fin (Module.finrank ℝ E)) (y : EuclN) :
    weightedInvGramMthDerivOnEuclid (I := I) (M := M) g α i j 0 idx y =
      weightedInvGramOnEuclid (I := I) g α i j y := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem weightedInvGramMthDerivOnEuclid_succ
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (m : ℕ)
    (idx : Fin (m + 1) → Fin (Module.finrank ℝ E)) (y : EuclN) :
    weightedInvGramMthDerivOnEuclid (I := I) (M := M) g α i j (m + 1) idx y =
      (fderiv ℝ
          (weightedInvGramMthDerivOnEuclid (I := I) (M := M)
            g α i j m (Fin.init idx)) y)
        (EuclideanSpace.single (idx (Fin.last m)) 1) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] theorem densityMthDerivOnEuclid_zero
    (g : SmoothRiemannianMetric I M) (α : M)
    (idx : Fin 0 → Fin (Module.finrank ℝ E)) (y : EuclN) :
    densityMthDerivOnEuclid (I := I) (M := M) g α 0 idx y =
      densityOnEuclid (I := I) g α y := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem densityMthDerivOnEuclid_succ
    (g : SmoothRiemannianMetric I M) (α : M) (m : ℕ)
    (idx : Fin (m + 1) → Fin (Module.finrank ℝ E)) (y : EuclN) :
    densityMthDerivOnEuclid (I := I) (M := M) g α (m + 1) idx y =
      (fderiv ℝ
          (densityMthDerivOnEuclid (I := I) (M := M)
            g α m (Fin.init idx)) y)
        (EuclideanSpace.single (idx (Fin.last m)) 1) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem weightedInvGramMthDerivOnEuclid_one_eq_weightedInvGramDerivOnEuclid
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E))
    (idx : Fin 1 → Fin (Module.finrank ℝ E)) :
    weightedInvGramMthDerivOnEuclid (I := I) (M := M) g α i j 1 idx =
      weightedInvGramDerivOnEuclid (I := I) g α i j (idx 0) := by
  funext y
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem densityMthDerivOnEuclid_one_eq_densityDerivOnEuclid
    (g : SmoothRiemannianMetric I M) (α : M)
    (idx : Fin 1 → Fin (Module.finrank ℝ E)) :
    densityMthDerivOnEuclid (I := I) (M := M) g α 1 idx =
      densityDerivOnEuclid (I := I) g α (idx 0) := by
  funext y
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem weightedInvGramMthDerivOnEuclid_two_eq_weightedInvGramSecondDerivOnEuclid
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E))
    (idx : Fin 2 → Fin (Module.finrank ℝ E)) :
    weightedInvGramMthDerivOnEuclid (I := I) (M := M) g α i j 2 idx =
      weightedInvGramSecondDerivOnEuclid (I := I) g α i j (idx 0) (idx 1) := by
  funext y
  rw [weightedInvGramMthDerivOnEuclid_succ]
  have h_last_1 : (Fin.last 1 : Fin 2) = 1 := rfl
  rw [h_last_1]
  rw [weightedInvGramMthDerivOnEuclid_one_eq_weightedInvGramDerivOnEuclid]
  have h_initial_0 : (Fin.init idx) 0 = idx 0 := by
    simp [Fin.init]
  rw [h_initial_0]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem densityMthDerivOnEuclid_two_eq_densitySecondDerivOnEuclid
    (g : SmoothRiemannianMetric I M) (α : M)
    (idx : Fin 2 → Fin (Module.finrank ℝ E)) :
    densityMthDerivOnEuclid (I := I) (M := M) g α 2 idx =
      densitySecondDerivOnEuclid (I := I) g α (idx 0) (idx 1) := by
  funext y
  rw [densityMthDerivOnEuclid_succ]
  have h_last_1 : (Fin.last 1 : Fin 2) = 1 := rfl
  rw [h_last_1]
  rw [densityMthDerivOnEuclid_one_eq_densityDerivOnEuclid]
  have h_initial_0 : (Fin.init idx) 0 = idx 0 := by
    simp [Fin.init]
  rw [h_initial_0]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem weightedInvGramMthDerivOnEuclid_eq_recD
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) :
    ∀ (m : ℕ) (idx : Fin m → Fin (Module.finrank ℝ E)) (y : EuclN),
    weightedInvGramMthDerivOnEuclid g α i j m idx y =
      recD (weightedInvGramOnEuclid (I := I) g α i j) m
        (fun k => EuclideanSpace.single (idx k) 1) y := by
  intro m
  induction m with
  | zero =>
      intro idx y
      simp only [weightedInvGramMthDerivOnEuclid_zero, recD]
  | succ m ih =>
      intro idx y
      rw [weightedInvGramMthDerivOnEuclid_succ, recD]
      have hfun : weightedInvGramMthDerivOnEuclid g α i j m (Fin.init idx) =
          recD (weightedInvGramOnEuclid (I := I) g α i j) m
            (Fin.init (fun k => EuclideanSpace.single (idx k) 1)) := by
        funext z
        exact ih (Fin.init idx) z
      rw [hfun]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem densityMthDerivOnEuclid_eq_recD
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∀ (m : ℕ) (idx : Fin m → Fin (Module.finrank ℝ E)) (y : EuclN),
    densityMthDerivOnEuclid g α m idx y =
      recD (densityOnEuclid (I := I) g α) m
        (fun k => EuclideanSpace.single (idx k) 1) y := by
  intro m
  induction m with
  | zero =>
      intro idx y
      simp only [densityMthDerivOnEuclid_zero, recD]
  | succ m ih =>
      intro idx y
      rw [densityMthDerivOnEuclid_succ, recD]
      have hfun : densityMthDerivOnEuclid g α m (Fin.init idx) =
          recD (densityOnEuclid (I := I) g α) m
            (Fin.init (fun k => EuclideanSpace.single (idx k) 1)) := by
        funext z
        exact ih (Fin.init idx) z
      rw [hfun]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
private theorem weightedInvGramMthDerivOnEuclid_eq_iteratedFDeriv
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (m : ℕ)
    (idx : Fin m → Fin (Module.finrank ℝ E)) {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    weightedInvGramMthDerivOnEuclid g α i j m idx y =
      iteratedFDeriv ℝ m (weightedInvGramOnEuclid (I := I) g α i j) y
        (fun k => EuclideanSpace.single (idx (Fin.rev k)) 1) := by
  rw [weightedInvGramMthDerivOnEuclid_eq_recD]
  exact recD_eq_iterated_on (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (weightedInvGramOnEuclid_contDiffOn (I := I) g α i j) m _ y hy

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
private theorem densityMthDerivOnEuclid_eq_iteratedFDeriv
    (g : SmoothRiemannianMetric I M) (α : M) (m : ℕ)
    (idx : Fin m → Fin (Module.finrank ℝ E)) {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    densityMthDerivOnEuclid g α m idx y =
      iteratedFDeriv ℝ m (densityOnEuclid (I := I) g α) y
        (fun k => EuclideanSpace.single (idx (Fin.rev k)) 1) := by
  rw [densityMthDerivOnEuclid_eq_recD]
  exact recD_eq_iterated_on (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (densityOnEuclid_contDiffOn (I := I) g α) m _ y hy

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
lemma weightedInvGramMthDerivOnEuclid_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (m : ℕ)
    (idx : Fin m → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (weightedInvGramMthDerivOnEuclid (I := I) (M := M)
      g α i j m idx)
      (chartTargetEuclid (I := I) (M := M) α) := by
  have hU : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hmain : ContDiffOn ℝ ∞ (fun y =>
      iteratedFDeriv ℝ m (weightedInvGramOnEuclid (I := I) g α i j) y
        (fun k => EuclideanSpace.single (idx (Fin.rev k)) 1))
      (chartTargetEuclid (I := I) (M := M) α) := by
    rw [hU.contDiffOn_iff]
    intro y hy
    have hfd : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ m (weightedInvGramOnEuclid (I := I) g α i j)) y :=
      (weightedInvGramOnEuclid_contDiffOn (I := I) g α i j).contDiffAt (hU.mem_nhds hy) |>.iteratedFDeriv_right (m := ∞) (by simp)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ (fun k => EuclideanSpace.single (idx (Fin.rev k)) 1)).contDiff.contDiffAt.comp y hfd
  rw [hU.contDiffOn_iff]
  intro y hy
  exact ContDiffAt.congr_of_eventuallyEq (hmain.contDiffAt (hU.mem_nhds hy))
    (by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact weightedInvGramMthDerivOnEuclid_eq_iteratedFDeriv g α i j m idx hz)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
lemma densityMthDerivOnEuclid_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (m : ℕ) (idx : Fin m → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (densityMthDerivOnEuclid (I := I) (M := M) g α m idx)
      (chartTargetEuclid (I := I) (M := M) α) := by
  have hU : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hmain : ContDiffOn ℝ ∞ (fun y =>
      iteratedFDeriv ℝ m (densityOnEuclid (I := I) g α) y
        (fun k => EuclideanSpace.single (idx (Fin.rev k)) 1))
      (chartTargetEuclid (I := I) (M := M) α) := by
    rw [hU.contDiffOn_iff]
    intro y hy
    have hfd : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ m (densityOnEuclid (I := I) g α)) y :=
      (densityOnEuclid_contDiffOn (I := I) g α).contDiffAt (hU.mem_nhds hy) |>.iteratedFDeriv_right (m := ∞) (by simp)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ (fun k => EuclideanSpace.single (idx (Fin.rev k)) 1)).contDiff.contDiffAt.comp y hfd
  rw [hU.contDiffOn_iff]
  intro y hy
  exact ContDiffAt.congr_of_eventuallyEq (hmain.contDiffAt (hU.mem_nhds hy))
    (by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact densityMthDerivOnEuclid_eq_iteratedFDeriv g α m idx hz)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
lemma weightedInvGramMthDerivOnEuclid_continuousOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (m : ℕ)
    (idx : Fin m → Fin (Module.finrank ℝ E)) :
    ContinuousOn (weightedInvGramMthDerivOnEuclid (I := I) (M := M)
      g α i j m idx)
      (chartTargetEuclid (I := I) (M := M) α) :=
  (weightedInvGramMthDerivOnEuclid_contDiffOn
    (I := I) (M := M) g α i j m idx).continuousOn

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
lemma densityMthDerivOnEuclid_continuousOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (m : ℕ) (idx : Fin m → Fin (Module.finrank ℝ E)) :
    ContinuousOn (densityMthDerivOnEuclid (I := I) (M := M) g α m idx)
      (chartTargetEuclid (I := I) (M := M) α) :=
  (densityMthDerivOnEuclid_contDiffOn
    (I := I) (M := M) g α m idx).continuousOn

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
lemma weightedInvGramMthDerivOnEuclid_bounded_on_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (m : ℕ)
    (idx : Fin m → Fin (Module.finrank ℝ E))
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, ∀ y ∈ K,
      |weightedInvGramMthDerivOnEuclid (I := I) (M := M)
        g α i j m idx y| ≤ C := by
  classical
  by_cases hK_empty : K = ∅
  · refine ⟨0, ?_⟩
    intro y hy
    rw [hK_empty] at hy
    exact absurd hy (Set.notMem_empty y)
  have h_K_ne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
  have h_cont_K : ContinuousOn
      (weightedInvGramMthDerivOnEuclid (I := I) (M := M) g α i j m idx) K :=
    (weightedInvGramMthDerivOnEuclid_continuousOn
      (I := I) (M := M) g α i j m idx).mono hK_in
  have h_abs_K : ContinuousOn
      (fun y => |weightedInvGramMthDerivOnEuclid (I := I) (M := M)
        g α i j m idx y|) K :=
    continuous_abs.comp_continuousOn h_cont_K
  obtain ⟨y_max, hy_max, h_max⟩ :=
    hK_compact.exists_isMaxOn h_K_ne h_abs_K
  refine ⟨|weightedInvGramMthDerivOnEuclid (I := I) (M := M)
    g α i j m idx y_max|, ?_⟩
  intro y hy
  exact h_max hy

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
lemma densityMthDerivOnEuclid_bounded_on_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    (m : ℕ) (idx : Fin m → Fin (Module.finrank ℝ E))
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, ∀ y ∈ K,
      |densityMthDerivOnEuclid (I := I) (M := M) g α m idx y| ≤ C := by
  classical
  by_cases hK_empty : K = ∅
  · refine ⟨0, ?_⟩
    intro y hy
    rw [hK_empty] at hy
    exact absurd hy (Set.notMem_empty y)
  have h_K_ne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
  have h_cont_K : ContinuousOn
      (densityMthDerivOnEuclid (I := I) (M := M) g α m idx) K :=
    (densityMthDerivOnEuclid_continuousOn
      (I := I) (M := M) g α m idx).mono hK_in
  have h_abs_K : ContinuousOn
      (fun y => |densityMthDerivOnEuclid (I := I) (M := M)
        g α m idx y|) K :=
    continuous_abs.comp_continuousOn h_cont_K
  obtain ⟨y_max, hy_max, h_max⟩ :=
    hK_compact.exists_isMaxOn h_K_ne h_abs_K
  refine ⟨|densityMthDerivOnEuclid (I := I) (M := M)
    g α m idx y_max|, ?_⟩
  intro y hy
  exact h_max hy

end IteratedLeibnizCoefficients
end Laplacian
end Analysis
end DifferentialGeometry

end
