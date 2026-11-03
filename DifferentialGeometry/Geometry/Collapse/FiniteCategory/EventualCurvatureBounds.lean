module

public import DifferentialGeometry.Geometry.Collapse.InducedVolumeComparison
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormCompatibility
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianExtraction.FiniteCurvature
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Topology.Compactness.EventualBounds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter DifferentialGeometry
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.MetricGeometry

universe u
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_curvDerivNorm_bound_on_riemannianBallOf {M : Type*} [MetricSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) (p : M) (j : ℕ)
    (R : ℝ) : ∃ C : ℝ, ∀ y ∈ riemannianBallOf g p R, curvDerivNorm j g y ≤ C := by
  have hg : RiemannianMetricComplete (I := I) g :=
    (riemannianMetricComplete_iff_completeSpace hmetric).mpr inferInstance
  have hfun : (fun y => curvDerivNorm j g y) = curvatureDerivativeNorm g j :=
    funext fun y => (curvatureDerivativeNorm_eq_curvDerivNorm g j y).symm
  have hcont : Continuous (fun y => curvDerivNorm j g y) := by
    rw [hfun]
    exact continuous_curvatureDerivativeNorm g j
  obtain ⟨C, hC⟩ := (isCompact_riemannianClosedBallOf hg p R).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨C, fun y hy => ?_⟩
  have hy' : y ∈ riemannianClosedBallOf g p R := by
    change riemannianEDistOf g p y < ENNReal.ofReal R at hy
    exact le_of_lt hy
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC y hy')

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
    fun i R => isCompact_riemannianClosedBallOf (hg i) (p i) R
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

theorem exists_pointed_limit_of_eventual_finite_curvature_bounds (K : ℕ)
    (g : ∀ i, SmoothRiemannianMetric I (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (p : ∀ i, X i) (A : ℝ → ℝ)
    (hev : ∀ R > 0, ∀ᶠ i in atTop, ∀ j ≤ K,
      ∀ y ∈ riemannianBallOf (g i) (p i) R, curvDerivNorm j (g i) y ≤ A R) :
    ∃ (Y : Type) (m : MetricSpace Y),
      letI := m
      ∃ (q : Y) (φ : ℕ → ℕ), StrictMono φ ∧ ProperSpace Y ∧
        PointedGHConverges (fun i => p (φ i)) q ∧
        (∀ a b : Y, Metric.intrinsicEDist a b = edist a b) ∧
        ∀ a b : Y, ∃ f : Icc (0 : ℝ) 1 → Y, Continuous f ∧
          f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
          ∀ s t, dist (f s) (f t) = dist a b * dist s t := by
  obtain ⟨A', -, -, hA'⟩ := exists_uniform_curvature_bound_of_eventual K g hmetric p A hev
  exact exists_pointed_limit_of_original_finite_curvature_bounds K g hmetric p A' hA'

end DifferentialGeometry.MetricGeometry
