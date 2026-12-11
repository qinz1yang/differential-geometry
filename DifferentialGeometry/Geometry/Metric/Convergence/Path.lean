module

public import DifferentialGeometry.Analysis.Calculus.Holder.Path
public import DifferentialGeometry.Analysis.Calculus.MetricPerturbation.MetricDifference
public import DifferentialGeometry.Geometry.Metric.Distance.Basic

@[expose] public section

open DifferentialGeometry.Analysis.Calculus

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff NNReal ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Metric.Convergence

open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Integration.Measure.Family

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

def metricChartIdx :
    Finset (M × (Fin 2 → Fin (Module.finrank ℝ E))) := by
  classical
  exact (chartAtlasPOUFinset (I := I) (M := M)).product Finset.univ

def metricCompPath
    (gBase : SmoothRiemannianMetric I M)
    (gPath : ℝ → SmoothRiemannianMetric I M)
    (a : M × (Fin 2 → Fin (Module.finrank ℝ E)))
    (t : ℝ) (y : EuclN) : ℝ :=
  tensorChartComp (I := I) (M := M) gBase 0 2
    (metricDifferenceCcTensor (I := I) (M := M) gBase (gPath t))
    a.1 (![] : Fin 0 → Fin (Module.finrank ℝ E)) a.2 y

def metricParGauge
    (gBase : SmoothRiemannianMetric I M) (τ : ℝ)
    (gPath : ℝ → SmoothRiemannianMetric I M) : ℝ≥0∞ :=
  Holder.eFinParC2Half (metricChartIdx (I := I) (M := M)) τ
    (metricCompPath (I := I) (M := M) gBase gPath)

def MetricInHolderBall
    (gBase : SmoothRiemannianMetric I M) (τ : ℝ) (C : ℝ≥0∞)
    (gPath : ℝ → SmoothRiemannianMetric I M) : Prop :=
  Holder.InHolderBall (metricChartIdx (I := I) (M := M)) τ C
    (metricCompPath (I := I) (M := M) gBase gPath)

omit [BoundarylessManifold I M] in
theorem metricConst_ball
    {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (B : ℝ)
    (hbdd : ∀ k : ι, ∀ q : ℕ, q ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ q (gSeq k) gBase B) :
    ∃ C : ℝ≥0, ∀ (k : ι) (τ : ℝ),
      MetricInHolderBall (I := I) (M := M) gBase τ C (fun _ => gSeq k) := by
  classical
  obtain ⟨C₀, hC₀, Cα, hdata⟩ :=
    metricDifference_c2_holder_half_uniform_bound (I := I) (M := M) gBase gSeq B hbdd
  let C₀n : ℝ≥0 := ⟨C₀, hC₀⟩
  let Ce : ℝ≥0 := 3 * C₀n + Cα
  let A := metricChartIdx (I := I) (M := M)
  let C : ℝ≥0 := (A.card : ℝ≥0) * Ce
  refine ⟨C, ?_⟩
  intro k τ
  have hentry : ∀ a ∈ A,
      Holder.eParC2Half τ
        (metricCompPath (I := I) (M := M) gBase (fun _ => gSeq k) a) ≤
        (Ce : ℝ≥0∞) := by
    intro a _ha
    obtain ⟨hjet, hhalf⟩ := hdata a.1 k a.2
    let u : EuclN → ℝ :=
      tensorChartComp (I := I) (M := M) gBase 0 2
        (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq k))
        a.1 (![] : Fin 0 → Fin (Module.finrank ℝ E)) a.2
    have hsup : ∀ j ∈ Finset.range 3,
        Holder.eSupNorm (iteratedFDeriv ℝ j u) ≤ (C₀n : ℝ≥0∞) := by
      intro j hj
      rw [Holder.eSupNorm_le]
      intro x
      rw [ENNReal.ofReal_le_coe]
      have hj' := Finset.mem_range.mp hj
      exact hjet j (by omega) x
    have hsum :
        (∑ j ∈ Finset.range 3, Holder.eSupNorm (iteratedFDeriv ℝ j u)) ≤
          (3 : ℝ≥0∞) * C₀n := by
      calc
        (∑ j ∈ Finset.range 3, Holder.eSupNorm (iteratedFDeriv ℝ j u))
            ≤ ∑ j ∈ Finset.range 3, (C₀n : ℝ≥0∞) := by
          exact Finset.sum_le_sum fun j hj => hsup j hj
        _ = (3 : ℝ≥0∞) * C₀n := by simp
    have hholder : eHolderNorm (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ 2 u) ≤
        (Cα : ℝ≥0∞) := by
      exact hhalf.eHolderNorm_le
    have hspace : Holder.eC2Half u ≤ (Ce : ℝ≥0∞) := by
      unfold Holder.eC2Half
      calc
        (∑ j ∈ Finset.range 3, Holder.eSupNorm (iteratedFDeriv ℝ j u)) +
              eHolderNorm (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ 2 u)
            ≤ (3 : ℝ≥0∞) * C₀n + Cα := add_le_add hsum hholder
        _ = (Ce : ℝ≥0∞) := by
          simp only [ENNReal.coe_add, ne_eq, ENNReal.coe_ne_top, not_false_eq_true,
            add_left_inj_of_ne_top, C₀n, Ce]
          with_unfolding_all rfl
    change Holder.eParC2Half τ (fun _ : ℝ => u) ≤ (Ce : ℝ≥0∞)
    have htime :
        (⨆ x : EuclN, eHolderNorm (1 / 4 : ℝ≥0)
          (Function.const (Set.Icc (0 : ℝ) τ)
            (iteratedFDeriv ℝ 2 u x))) = 0 := by
      apply le_antisymm
      · refine iSup_le fun x => ?_
        rw [eHolderNorm_const]
      · exact bot_le
    unfold Holder.eParC2Half
    change
      (⨆ _ : Set.Icc (0 : ℝ) τ, Holder.eC2Half u) +
          (⨆ x : EuclN, eHolderNorm (1 / 4 : ℝ≥0)
            (Function.const (Set.Icc (0 : ℝ) τ)
              (iteratedFDeriv ℝ 2 u x))) ≤
        (Ce : ℝ≥0∞)
    rw [htime, add_zero]
    exact iSup_le fun _ => hspace
  have hreg : ∀ a ∈ A,
      Holder.IsParC2Half τ
        (metricCompPath (I := I) (M := M) gBase (fun _ => gSeq k) a) := by
    intro a ha
    constructor
    · intro t _ht
      change ContDiff ℝ 2
        (tensorChartComp (I := I) (M := M) gBase 0 2
          (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq k))
          a.1 (![] : Fin 0 → Fin (Module.finrank ℝ E)) a.2)
      exact (tensorChartComp_contDiff (I := I) (M := M) gBase 0 2
        (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq k))
        a.1 (![] : Fin 0 → Fin (Module.finrank ℝ E)) a.2).of_le
          (WithTop.coe_le_coe.mpr (show (2 : ENat) ≤ ⊤ from le_top))
    · intro j hj x
      have hconst : Continuous
          (fun _ : ℝ => iteratedFDeriv ℝ j
            (tensorChartComp (I := I) (M := M) gBase 0 2
              (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq k))
              a.1 (![] : Fin 0 → Fin (Module.finrank ℝ E)) a.2) x) :=
        continuous_const
      change ContinuousOn
        (fun _ : ℝ => iteratedFDeriv ℝ j
          (tensorChartComp (I := I) (M := M) gBase 0 2
            (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq k))
            a.1 (![] : Fin 0 → Fin (Module.finrank ℝ E)) a.2) x)
        (Set.Icc 0 τ)
      exact hconst.continuousOn
  refine ⟨hreg, ?_⟩
  unfold Holder.eFinParC2Half
  change (∑ a ∈ A, Holder.eParC2Half τ
      (metricCompPath (I := I) (M := M) gBase (fun _ => gSeq k) a)) ≤
    (C : ℝ≥0∞)
  calc
    (∑ a ∈ A, Holder.eParC2Half τ
        (metricCompPath (I := I) (M := M) gBase (fun _ => gSeq k) a))
        ≤ ∑ a ∈ A, (Ce : ℝ≥0∞) := by
      exact Finset.sum_le_sum fun a ha => hentry a ha
    _ = (C : ℝ≥0∞) := by simp [C]

end DifferentialGeometry.Geometry.Metric.Convergence

local notation "ThreeSpace" => EuclideanSpace ℝ (Fin 3)
local notation "ThreeModel" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

namespace DifferentialGeometry.Geometry

open Filter

universe u

variable {N : ℕ → Type u} [∀ k, TopologicalSpace (N k)] [∀ k, ChartedSpace ThreeSpace (N k)]
  [∀ k, IsManifold ThreeModel ∞ (N k)]
  {LM : Type u} [TopologicalSpace LM] [ChartedSpace ThreeSpace LM] [IsManifold ThreeModel ∞ LM]

theorem path_data (g : ∀ k, SmoothRiemannianMetric ThreeModel (N k)) (y : ∀ k, N k)
    (hy : Tendsto (fun k => metricScalarAt (g k) (y k)) atTop atTop)
    (gL : SmoothRiemannianMetric ThreeModel LM) (x₀ : LM) (φ : ∀ k, LM → N k)
    (src : ℕ → Set LM) (hsrc : ∀ K : Set LM, IsCompact K → ∀ᶠ k in atTop, K ⊆ src k)
    (hφ : ∀ k, ContinuousOn (φ k) (src k))
    (hconv : ∀ K : Set LM, IsCompact K → ∀ e : ℝ, 0 < e → ∀ᶠ k in atTop, ∀ x ∈ K,
      |metricScalarAt (g k) (φ k x) / metricScalarAt (g k) (y k) - metricScalarAt gL x| < e ∧
      |Real.sqrt (metricScalarAt (g k) (y k)) *
          (riemannianEDistOf (g k) (y k) (φ k x)).toReal -
        (riemannianEDistOf gL x₀ x).toReal| < e)
    {γ : ℝ → LM} {t' : ℝ} (hx₀ : γ 0 = x₀) (hγc : ContinuousOn γ (Icc (0 : ℝ) t'))
    (hγd : ∀ s ∈ Icc (0 : ℝ) t', ∀ s' ∈ Icc (0 : ℝ) t',
      riemannianEDistOf gL (γ s) (γ s') = ENNReal.ofReal |s - s'|)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ k in atTop, 0 < metricScalarAt (g k) (y k) ∧
      ContinuousOn (fun s => φ k (γ s)) (Icc (0 : ℝ) t') ∧
      (∀ s ∈ Icc (0 : ℝ) t', |metricScalarAt (g k) (φ k (γ s)) / metricScalarAt (g k) (y k) -
        metricScalarAt gL (γ s)| < e) ∧
      ∀ s ∈ Icc (0 : ℝ) t',
        |(Real.sqrt (metricScalarAt (g k) (y k)) *
          (riemannianEDistOf (g k) (y k) (φ k (γ s))).toReal) - s| < e := by
  have hK : IsCompact (γ '' Icc (0 : ℝ) t') := isCompact_Icc.image_of_continuousOn hγc
  filter_upwards [hconv _ hK e he, hy.eventually_gt_atTop 0, hsrc _ hK] with k hk hpos hks
  refine ⟨hpos, ((hφ k).mono hks).comp hγc (fun s hs => ⟨s, hs, rfl⟩),
    fun s hs => (hk (γ s) ⟨s, hs, rfl⟩).1, fun s hs => ?_⟩
  have h := (hk (γ s) ⟨s, hs, rfl⟩).2
  rwa [← hx₀, hγd 0 ⟨le_rfl, hs.1.trans hs.2⟩ s hs, zero_sub, abs_neg,
    abs_of_nonneg hs.1, ENNReal.toReal_ofReal hs.1] at h

end DifferentialGeometry.Geometry
