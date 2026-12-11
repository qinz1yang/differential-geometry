module

public import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormCompatibility
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Topology.Compactness.EventualBounds
public import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff

public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter DifferentialGeometry
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite

universe u
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

variable {X : ℕ → Type u} [∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, IsManifold I ∞ (X i)] [∀ i, T2Space (TangentBundle I (X i))]
  [∀ i, SigmaCompactSpace (X i)] [∀ i, CompleteSpace (X i)]

omit [∀ i, T2Space (TangentBundle I (X i))] in
theorem exists_uniform_curvature_bound_of_eventual (K : ℕ)
    (g : ∀ i, SmoothRiemannianMetric I (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (p : ∀ i, X i) (A : ℝ → ℝ)
    (hev : ∀ R > 0, ∀ᶠ i in atTop, ∀ j ≤ K,
      ∀ y ∈ riemannianBallOf (g i) (p i) R, curvDerivNorm j (g i) y ≤ A R) :
    ∃ A' : ℝ → ℝ, (∀ R, 0 < A' R) ∧ (∀ R, A R ≤ A' R) ∧ ∀ R > 0, ∀ i, ∀ j ≤ K,
      ∀ y ∈ riemannianBallOf (g i) (p i) R, curvDerivNorm j (g i) y ≤ A' R := by
  classical
  have hg : ∀ i, RiemannianMetricComplete (g i) :=
    fun i => (riemannianMetricComplete_iff_completeSpace (hmetric i)).mpr inferInstance
  let F : (i : ℕ) → X i → ℝ := fun i y =>
    ∑ j ∈ Finset.range (K + 1), curvDerivNorm j (g i) y
  let B : ℝ → ℝ := fun R =>
    max (A R) 0 + (K + 1 : ℝ) * max (A (R + 1)) 0
  have hcont : ∀ i, Continuous (F i) := by
    intro i
    exact continuous_finsetSum (Finset.range (K + 1)) fun j _ => by
      have hfun : (fun y => curvDerivNorm j (g i) y) =
          curvatureDerivativeNorm (g i) j := by
        funext y
        exact (curvatureDerivativeNorm_eq_curvDerivNorm (g i) j y).symm
      simpa only [hfun] using continuous_curvatureDerivativeNorm (g i) j
  have hcompact : ∀ i R,
      IsCompact (riemannianClosedBallOf (g i) (p i) R) :=
    fun i R => (hg i).closedEBall_isCompact (p i) R
  have hevF : ∀ R > 0, ∀ᶠ i in atTop,
      ∀ y ∈ riemannianClosedBallOf (g i) (p i) R, |F i y| ≤ B R := by
    intro R hR
    filter_upwards [hev (R + 1) (by linarith)] with i hi
    intro y hy
    have hyopen : y ∈ riemannianBallOf (g i) (p i) (R + 1) :=
      lt_of_le_of_lt hy
        ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
    have hnonneg : 0 ≤ F i y :=
      Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    rw [abs_of_nonneg hnonneg]
    have hsum : F i y ≤ (K + 1 : ℝ) * max (A (R + 1)) 0 := by
      change (∑ j ∈ Finset.range (K + 1), curvDerivNorm j (g i) y) ≤
        (K + 1 : ℝ) * max (A (R + 1)) 0
      calc
        (∑ j ∈ Finset.range (K + 1), curvDerivNorm j (g i) y) ≤
            ∑ j ∈ Finset.range (K + 1), max (A (R + 1)) 0 := by
          apply Finset.sum_le_sum
          intro j hj
          exact (hi j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) y hyopen).trans
            (le_max_left _ _)
        _ = (K + 1 : ℝ) * max (A (R + 1)) 0 := by
          simp [Finset.card_range, nsmul_eq_mul]
    dsimp [B]
    linarith [hsum, le_max_right (A R) 0]
  obtain ⟨A', hA'pos, hA'ge, hA'bound⟩ :=
    DifferentialGeometry.Topology.exists_uniform_bound_of_eventually_bounded
      (K := fun i R => riemannianClosedBallOf (g i) (p i) R)
      (f := F) hcompact hcont (A := B) hevF
  refine ⟨A', hA'pos, fun R => ?_, ?_⟩
  · have hterm : 0 ≤ (K + 1 : ℝ) * max (A (R + 1)) 0 :=
      mul_nonneg (by positivity) (le_max_right _ _)
    exact (show A R ≤ B R by dsimp [B]; linarith [le_max_left (A R) 0, hterm]).trans
      (hA'ge R)
  intro R hR i j hj y hy
  have hyR : y ∈ riemannianClosedBallOf (g i) (p i) R := by
    change riemannianEDistOf (g i) (p i) y < ENNReal.ofReal R at hy
    exact le_of_lt hy
  have hsingle : curvDerivNorm j (g i) y ≤ F i y := by
    dsimp [F]
    exact Finset.single_le_sum (f := fun j => curvDerivNorm j (g i) y)
      (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hnonneg : 0 ≤ F i y := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hbound := hA'bound R hR i y hyR
  rw [abs_of_nonneg hnonneg] at hbound
  exact hsingle.trans hbound

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite
