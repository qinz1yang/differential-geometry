module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.EventualBounds
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.QuasiInverse
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceCarrierNoncompact
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Collapse

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

universe u w

theorem exists_coordinate_subsequence_of_comparison_maps {N : Type} [MetricSpace N]
    [ProperSpace N] {Y : ℕ → Type u} [∀ i, MetricSpace (Y i)] (q : N) (p : ∀ i, Y i)
    (j : ∀ i, N → Y i) (hpt : ∀ i, j i q = p i)
    (hinj : ∀ b : ℝ, ∀ᶠ i in atTop, InjOn (j i) (ball q b))
    (hdist : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball q R, ∀ y ∈ ball q R,
      |dist (j i x) (j i y) - dist x y| < ε)
    (hcov : ∀ a b : ℝ, 0 < a → a < b → ∀ᶠ i in atTop, ball (p i) a ⊆ j i '' ball q b)
    {a : ℝ} {Z : ℕ → Type w} [∀ i, MetricSpace (Z i)] {b : ∀ i, Z i} {δ : ℕ → ℝ}
    (Φ : ∀ i, KleinerLottApprox (p i) (WithLp.toLp 2 (a, b i)) (δ i))
    (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ (W : Type) (m : MetricSpace W), letI := m
        ∃ (w : W), ProperSpace W ∧ CompleteSpace W ∧
          ∃ e : N ≃ᵢ WithLp 2 (ℝ × W), e q = WithLp.toLp 2 (a, w) ∧
            ∀ C : Set N, Bornology.IsBounded C →
              TendstoUniformlyOn (fun i x => ((Φ (ψ i)).toFun (j (ψ i) x)).fst)
                (fun x => (e x).fst) atTop C := by
  obtain ⟨T, R, ε, hR, hε, h, hdom, hinv⟩ :=
    exists_quasiInverse_of_comparison_maps q p j hpt hinj hdist hcov
  have hround : ∀ C : Set N, Bornology.IsBounded C →
      TendstoUniformlyOn (fun i x => (h i).extendToWholeSpace (j (i + T) x)) id atTop C := by
    intro C hC
    refine Metric.tendstoUniformlyOn_iff.mpr fun η hη => ?_
    filter_upwards [hinv C hC] with i hi x hx
    rw [hi x hx, id_eq, dist_self]
    exact hη
  obtain ⟨W, m, w, χ, hχ, hWp, hWc, -, -, e, he, hcoord, -⟩ :=
    DifferentialGeometry.Geometry.Metric.Approximation.exists_product_limit_with_coordinate_pullback h hR hε (fun i => Φ (i + T))
      (hδ.comp (tendsto_add_atTop_nat T)) (fun i => j (i + T)) hdom hround
  exact ⟨fun i => χ i + T, hχ.add_const T, W, m, w, hWp, hWc, e, he, hcoord⟩

theorem exists_lcons_merge_noncompact
    (K : ℕ) (hK : 4 ≤ K) {r v : ℝ} (hr : 0 < r) (hv : 0 < v) (A : ℝ → ℝ)
    {X : ℕ → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (X i)]
    [∀ i, IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (X i)]
    [∀ i, SigmaCompactSpace (X i)]
    [∀ i, T2Space (TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X i))]
    [∀ i, CompleteSpace (X i)] [∀ i, ConnectedSpace (X i)]
    (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (p : ∀ i, X i)
    (hvol : ∀ᶠ i in atTop, ENNReal.ofReal v ≤ riemannianVolumeMeasure
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X i) (g i) (riemannianBallOf (g i) (p i) r))
    (hcurv : ∀ R > 0, ∀ᶠ i in atTop, ∀ k ≤ K, ∀ y ∈ riemannianBallOf (g i) (p i) R,
      Curvature.CurvatureOperator.Derivatives.curvDerivNorm k (g i) y ≤ A R)
    {η L : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) (hL : Tendsto L atTop atTop)
    (hsec : ∀ᶠ i in atTop, ∀ y ∈ riemannianBallOf (g i) (p i) (L i),
      SectionalBoundedBelowAt (g i) y (-η i))
    {a : ℝ} {Z : ℕ → Type w} [∀ i, MetricSpace (Z i)] {b : ∀ i, Z i} {δ : ℕ → ℝ}
    (Φ : ∀ i, KleinerLottApprox (p i) (WithLp.toLp 2 (a, b i)) (δ i))
    (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ (N : Type) (mN : MetricSpace N) (cN : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N),
      letI := mN
      letI := cN
      ∃ (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ N)
        (G : ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((K - 1 : ℕ) : ℕ∞ω)
          (EuclideanSpace ℝ (Fin 3))
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) : N → Type _))
        (q : N)
        (j : ∀ i, PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N (X (φ i)) K),
        ProperSpace N ∧ ConnectedSpace N ∧
        (letI : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
          ⟨G.toRiemannianMetric⟩
         IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N) ∧
        DifferentialGeometry.Geometry.Metric.Approximation.PointedGHConverges (fun i => p (φ i)) q ∧
        (∀ i, q ∈ (j i).source ∧ j i q = p (φ i)) ∧
        (∀ C : Set N, IsCompact C → ∀ᶠ i in atTop, C ⊆ (j i).source) ∧
        (∀ (x : N) (L' : Set (EuclideanSpace ℝ (Fin 3))), IsCompact L' →
          L' ⊆ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).target →
          Analysis.Calculus.MapConvergence.MapCPConvergenceOn L' (K - 1)
            (fun i => pullbackMetricCoefficients (g (φ i))
              ((j i : N → X (φ i)) ∘ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).symm))
            (chartCoeff G x)) ∧
        (∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball q R, ∀ y ∈ ball q R,
          |dist (j i x) (j i y) - dist x y| < ε) ∧
        (∀ a b : ℝ, 0 < a → a < b → ∀ᶠ i in atTop,
          ball (p (φ i)) a ⊆ (j i : N → X (φ i)) '' ball q b) ∧
        (∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ y ∈ ball (p (φ i)) R,
          ∃ x ∈ ball q (R + 1), dist (j i x) y < ε) ∧
        (∀ (x : N) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x),
          0 ≤ G.sectionalCurvature x v w) ∧
        ∃ (W : Type) (m : MetricSpace W), letI := m
          ∃ (w : W), ProperSpace W ∧ CompleteSpace W ∧
            ∃ e : N ≃ᵢ WithLp 2 (ℝ × W), e q = WithLp.toLp 2 (a, w) ∧
              ∀ C : Set N, Bornology.IsBounded C →
                TendstoUniformlyOn (fun i x => ((Φ (φ i)).toFun (j i x)).fst)
                  (fun x => (e x).fst) atTop C := by
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  obtain ⟨φ, hφ, N, mN, cN, hMN, G, q, j, hprop, hconn, hRiem, hGH, hpt, hexh, hconv, hdist,
      hcov, hsecG⟩ :=
    exists_finite_cheeger_gromov_limit_with_nonneg_sectional_of_eventual_bounds 3 K
      (by norm_num) (by omega) hr hv A g hmetric p hvol hcurv hη hL hsec
  let := mN
  let := cN
  have := hMN
  have := hprop
  have hinj : ∀ b : ℝ, ∀ᶠ i in atTop, InjOn (j i : N → X (φ i)) (ball q b) := fun b =>
    (hexh _ (isCompact_closedBall q b)).mono fun i hi =>
      (j i).toPartialEquiv.injOn.mono (ball_subset_closedBall.trans hi)
  obtain ⟨ψ, hψ, W, m, w, hWp, hWc, e, he, hcoord⟩ :=
    exists_coordinate_subsequence_of_comparison_maps q (fun i => p (φ i))
      (fun i => (j i : N → X (φ i))) (fun i => (hpt i).2) hinj hdist hcov (fun i => Φ (φ i))
      (hδ.comp hφ.tendsto_atTop)
  have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  refine ⟨fun i => φ (ψ i), hφ.comp hψ, N, mN, cN, hMN, G, q, fun i => j (ψ i), hprop,
    hconn, hRiem, hGH.subsequence hψ, fun i => hpt (ψ i), fun C hC => hψt.eventually (hexh C hC),
    fun x L' hL hLt => (hconv x L' hL hLt).comp_tendsto_atTop hψt,
    fun R ε hε => hψt.eventually (hdist R ε hε),
    fun a' b' ha hab => hψt.eventually (hcov a' b' ha hab), ?_, hsecG, W, m, w, hWp, hWc, e, he,
    hcoord⟩
  intro R ε hε
  rcases le_or_gt R 0 with hR0 | hR0
  · refine Eventually.of_forall fun i y hy => ?_
    exact absurd (mem_ball.mp hy) (not_lt.mpr (hR0.trans dist_nonneg))
  · filter_upwards [hψt.eventually (hcov R (R + 1) hR0 (by linarith))] with i hi y hy
    obtain ⟨x, hx, hxy⟩ := hi hy
    exact ⟨x, hx, by rw [hxy, dist_self]; exact hε⟩

theorem exists_lcons_merge_noncompact_oriented
    (K : ℕ) (hK : 4 ≤ K) {r v : ℝ} (hr : 0 < r) (hv : 0 < v) (A : ℝ → ℝ)
    {X : ℕ → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (X i)]
    [∀ i, IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (X i)]
    [∀ i, SigmaCompactSpace (X i)]
    [∀ i, T2Space (TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X i))]
    [∀ i, CompleteSpace (X i)] [∀ i, ConnectedSpace (X i)]
    (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (p : ∀ i, X i)
    (o : ∀ i, ManifoldOrientation (𝓡 3) (X i) 3)
    (hvol : ∀ᶠ i in atTop, ENNReal.ofReal v ≤ riemannianVolumeMeasure
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X i) (g i) (riemannianBallOf (g i) (p i) r))
    (hcurv : ∀ R > 0, ∀ᶠ i in atTop, ∀ k ≤ K, ∀ y ∈ riemannianBallOf (g i) (p i) R,
      Curvature.CurvatureOperator.Derivatives.curvDerivNorm k (g i) y ≤ A R)
    {η L : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) (hL : Tendsto L atTop atTop)
    (hsec : ∀ᶠ i in atTop, ∀ y ∈ riemannianBallOf (g i) (p i) (L i),
      SectionalBoundedBelowAt (g i) y (-η i))
    {a : ℝ} {Z : ℕ → Type w} [∀ i, MetricSpace (Z i)] {b : ∀ i, Z i} {δ : ℕ → ℝ}
    (Φ : ∀ i, KleinerLottApprox (p i) (WithLp.toLp 2 (a, b i)) (δ i))
    (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ (N : Type) (mN : MetricSpace N) (cN : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N),
      letI := mN
      letI := cN
      ∃ (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ N)
        (G : ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((K - 1 : ℕ) : ℕ∞ω)
          (EuclideanSpace ℝ (Fin 3))
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) : N → Type _))
        (q : N)
        (j : ∀ i, PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N (X (φ i)) K)
        (oN : ManifoldOrientation (𝓡 3) N 3),
        ProperSpace N ∧ ConnectedSpace N ∧
        (letI : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
          ⟨G.toRiemannianMetric⟩
         IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N) ∧
        DifferentialGeometry.Geometry.Metric.Approximation.PointedGHConverges (fun i => p (φ i)) q ∧
        (∀ i, q ∈ (j i).source ∧ j i q = p (φ i)) ∧
        (∀ C : Set N, IsCompact C → ∀ᶠ i in atTop, C ⊆ (j i).source) ∧
        (∀ (x : N) (L' : Set (EuclideanSpace ℝ (Fin 3))), IsCompact L' →
          L' ⊆ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).target →
          Analysis.Calculus.MapConvergence.MapCPConvergenceOn L' (K - 1)
            (fun i => pullbackMetricCoefficients (g (φ i))
              ((j i : N → X (φ i)) ∘ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).symm))
            (chartCoeff G x)) ∧
        (∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball q R, ∀ y ∈ ball q R,
          |dist (j i x) (j i y) - dist x y| < ε) ∧
        (∀ a b : ℝ, 0 < a → a < b → ∀ᶠ i in atTop,
          ball (p (φ i)) a ⊆ (j i : N → X (φ i)) '' ball q b) ∧
        (∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ y ∈ ball (p (φ i)) R,
          ∃ x ∈ ball q (R + 1), dist (j i x) y < ε) ∧
        (∀ᶠ i in atTop, ∀ (x : N) (hx : x ∈ (j i).source),
          Orientation.map (Fin 3)
            (((j i).isLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
                𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (K : ℕ∞ω) hx).mfderivToContinuousLinearEquiv
              (by exact_mod_cast (show K ≠ 0 by omega))).toLinearEquiv (oN.orientation x) =
            (o (φ i)).orientation (j i x)) ∧
        (∀ (x : N) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x),
          0 ≤ G.sectionalCurvature x v w) ∧
        ∃ (W : Type) (m : MetricSpace W), letI := m
          ∃ (w : W), ProperSpace W ∧ CompleteSpace W ∧
            ∃ e : N ≃ᵢ WithLp 2 (ℝ × W), e q = WithLp.toLp 2 (a, w) ∧
              ∀ C : Set N, Bornology.IsBounded C →
                TendstoUniformlyOn (fun i x => ((Φ (φ i)).toFun (j i x)).fst)
                  (fun x => (e x).fst) atTop C := by
  obtain ⟨φ, hφ, N, mN, cN, hMN, G, q, j, oN, hprop, hconn, hRiem, hGH, hpt, hexh, hconv, hdist,
      hcov, hor, hsecG⟩ :=
    exists_finite_cheeger_gromov_limit_oriented_with_nonneg_sectional_of_eventual_bounds 3 K
      (by norm_num) (by omega) hr hv A g hmetric p o hvol hcurv hη hL hsec
  let := mN
  let := cN
  have := hprop
  have hinj : ∀ b : ℝ, ∀ᶠ i in atTop, InjOn (j i : N → X (φ i)) (ball q b) := fun b =>
    (hexh _ (isCompact_closedBall q b)).mono fun i hi =>
      (j i).toPartialEquiv.injOn.mono (ball_subset_closedBall.trans hi)
  obtain ⟨ψ, hψ, W, m, w, hWp, hWc, e, he, hcoord⟩ :=
    exists_coordinate_subsequence_of_comparison_maps q (fun i => p (φ i))
      (fun i => (j i : N → X (φ i))) (fun i => (hpt i).2) hinj hdist hcov (fun i => Φ (φ i))
      (hδ.comp hφ.tendsto_atTop)
  have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  refine ⟨fun i => φ (ψ i), hφ.comp hψ, N, mN, cN, hMN, G, q, fun i => j (ψ i), oN, hprop,
    hconn, hRiem, hGH.subsequence hψ, fun i => hpt (ψ i), fun C hC => hψt.eventually (hexh C hC),
    fun x L' hL hLt => (hconv x L' hL hLt).comp_tendsto_atTop hψt,
    fun R ε hε => hψt.eventually (hdist R ε hε),
    fun a' b' ha hab => hψt.eventually (hcov a' b' ha hab), ?_, hψt.eventually hor, hsecG, W, m, w, hWp,
    hWc, e, he, hcoord⟩
  intro R ε hε
  rcases le_or_gt R 0 with hR0 | hR0
  · refine Eventually.of_forall fun i y hy => ?_
    exact absurd (mem_ball.mp hy) (not_lt.mpr (hR0.trans dist_nonneg))
  · filter_upwards [hψt.eventually (hcov R (R + 1) hR0 (by linarith))] with i hi y hy
    obtain ⟨x, hx, hxy⟩ := hi hy
    exact ⟨x, hx, by rw [hxy, dist_self]; exact hε⟩

theorem exists_lcons_merge_noncompact_of_forall_bounds
    (K : ℕ) (hK : 4 ≤ K) {r v : ℝ} (hr : 0 < r) (hv : 0 < v) (A : ℝ → ℝ)
    {X : ℕ → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (X i)]
    [∀ i, IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (X i)]
    [∀ i, SigmaCompactSpace (X i)]
    [∀ i, T2Space (TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X i))]
    [∀ i, CompleteSpace (X i)] [∀ i, ConnectedSpace (X i)]
    (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (p : ∀ i, X i)
    (hvol : ∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X i) (g i) (riemannianBallOf (g i) (p i) r))
    (hcurv : ∀ R > 0, ∀ᶠ i in atTop, ∀ k ≤ K, ∀ y ∈ riemannianBallOf (g i) (p i) R,
      Curvature.CurvatureOperator.Derivatives.curvDerivNorm k (g i) y ≤ A R)
    {η L : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) (hL : Tendsto L atTop atTop)
    (hsec : ∀ i, ∀ y ∈ riemannianBallOf (g i) (p i) (L i),
      SectionalBoundedBelowAt (g i) y (-η i))
    {a : ℝ} {Z : ℕ → Type w} [∀ i, MetricSpace (Z i)] {b : ∀ i, Z i} {δ : ℕ → ℝ}
    (Φ : ∀ i, KleinerLottApprox (p i) (WithLp.toLp 2 (a, b i)) (δ i))
    (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ (N : Type) (mN : MetricSpace N) (cN : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N),
      letI := mN
      letI := cN
      ∃ (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ N)
        (G : ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((K - 1 : ℕ) : ℕ∞ω)
          (EuclideanSpace ℝ (Fin 3))
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) : N → Type _))
        (q : N)
        (j : ∀ i, PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N (X (φ i)) K),
        ProperSpace N ∧ ConnectedSpace N ∧
        (letI : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
          ⟨G.toRiemannianMetric⟩
         IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N) ∧
        DifferentialGeometry.Geometry.Metric.Approximation.PointedGHConverges (fun i => p (φ i)) q ∧
        (∀ i, q ∈ (j i).source ∧ j i q = p (φ i)) ∧
        (∀ C : Set N, IsCompact C → ∀ᶠ i in atTop, C ⊆ (j i).source) ∧
        (∀ (x : N) (L' : Set (EuclideanSpace ℝ (Fin 3))), IsCompact L' →
          L' ⊆ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).target →
          Analysis.Calculus.MapConvergence.MapCPConvergenceOn L' (K - 1)
            (fun i => pullbackMetricCoefficients (g (φ i))
              ((j i : N → X (φ i)) ∘ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).symm))
            (chartCoeff G x)) ∧
        (∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball q R, ∀ y ∈ ball q R,
          |dist (j i x) (j i y) - dist x y| < ε) ∧
        (∀ a b : ℝ, 0 < a → a < b → ∀ᶠ i in atTop,
          ball (p (φ i)) a ⊆ (j i : N → X (φ i)) '' ball q b) ∧
        (∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ y ∈ ball (p (φ i)) R,
          ∃ x ∈ ball q (R + 1), dist (j i x) y < ε) ∧
        (∀ (x : N) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x),
          0 ≤ G.sectionalCurvature x v w) ∧
        ∃ (W : Type) (m : MetricSpace W), letI := m
          ∃ (w : W), ProperSpace W ∧ CompleteSpace W ∧
            ∃ e : N ≃ᵢ WithLp 2 (ℝ × W), e q = WithLp.toLp 2 (a, w) ∧
              ∀ C : Set N, Bornology.IsBounded C →
                TendstoUniformlyOn (fun i x => ((Φ (φ i)).toFun (j i x)).fst)
                  (fun x => (e x).fst) atTop C := by
  exact exists_lcons_merge_noncompact K hK hr hv A g hmetric p (Eventually.of_forall hvol)
    hcurv hη hL (Eventually.of_forall hsec) Φ hδ

theorem exists_lcons_merge_oriented_surfaceCarrier
    (K : ℕ) (hK : 4 ≤ K) {r v : ℝ} (hr : 0 < r) (hv : 0 < v) (A : ℝ → ℝ)
    {X : ℕ → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (X i)]
    [∀ i, IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (X i)]
    [∀ i, SigmaCompactSpace (X i)]
    [∀ i, T2Space (TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X i))]
    [∀ i, CompleteSpace (X i)] [∀ i, ConnectedSpace (X i)]
    (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (p : ∀ i, X i)
    (o : ∀ i, ManifoldOrientation (𝓡 3) (X i) 3)
    (hvol : ∀ᶠ i in atTop, ENNReal.ofReal v ≤ riemannianVolumeMeasure
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X i) (g i) (riemannianBallOf (g i) (p i) r))
    (hcurv : ∀ R > 0, ∀ᶠ i in atTop, ∀ k ≤ K, ∀ y ∈ riemannianBallOf (g i) (p i) R,
      Curvature.CurvatureOperator.Derivatives.curvDerivNorm k (g i) y ≤ A R)
    {η L : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) (hL : Tendsto L atTop atTop)
    (hsec : ∀ᶠ i in atTop, ∀ y ∈ riemannianBallOf (g i) (p i) (L i),
      SectionalBoundedBelowAt (g i) y (-η i))
    {a : ℝ} {Z : ℕ → Type w} [∀ i, MetricSpace (Z i)] {b : ∀ i, Z i} {δ : ℕ → ℝ}
    (Φ : ∀ i, KleinerLottApprox (p i) (WithLp.toLp 2 (a, b i)) (δ i))
    (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ (N : Type) (mN : MetricSpace N) (cN : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N),
      letI := mN
      letI := cN
      ∃ (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ N) (q : N)
        (j : ∀ i, PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N (X (φ i)) K),
        ProperSpace N ∧ (∀ i, j i q = p (φ i)) ∧
        (∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball q R, ∀ y ∈ ball q R,
          |dist (j i x) (j i y) - dist x y| < ε) ∧
        (∀ a b : ℝ, 0 < a → a < b → ∀ᶠ i in atTop,
          ball (p (φ i)) a ⊆ (j i : N → X (φ i)) '' ball q b) ∧
        ∃ (W : Type) (m : MetricSpace W), letI := m
          ∃ e : N ≃ᵢ WithLp 2 (ℝ × W),
            (∀ C : Set N, Bornology.IsBounded C →
              TendstoUniformlyOn (fun i x => ((Φ (φ i)).toFun (j i x)).fst)
                (fun x => (e x).fst) atTop C) ∧
            ∃ (S : Type) (_ : MetricSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S)
              (_ : IsManifold (𝓡 2) ∞ S),
              CompleteSpace S ∧ ConnectedSpace S ∧ Nonempty (ManifoldOrientation (𝓡 2) S 2) ∧
              Nonempty (S ≃ᵢ W) ∧
              ∃ κ : ContMDiffRiemannianMetric (𝓡 2) ((K - 2 + 1 : ℕ) : ℕ∞ω)
                  (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2) : S → Type _),
                (∀ (x : S) (v w : TangentSpace (𝓡 2) x), 0 ≤ κ.sectionalCurvature x v w) ∧
                (letI : RiemannianBundle (fun x : S => TangentSpace (𝓡 2) x) :=
                  ⟨κ.toRiemannianMetric⟩
                 IsRiemannianManifold (𝓡 2) S) := by
  obtain ⟨φ, hφ, N, mN, cN, hrest1⟩ :=
    exists_lcons_merge_noncompact_oriented K hK hr hv A g hmetric p o hvol hcurv hη hL hsec Φ hδ
  obtain ⟨hMN, G, q, j, oN, hrest2⟩ := hrest1
  obtain ⟨hprop, hconn, _hRiem, -, hpt, hrest3⟩ := hrest2
  obtain ⟨-, -, hdist, hcov, -, hrest4⟩ := hrest3
  obtain ⟨-, hsecG, W, m, w, hrest5⟩ := hrest4
  obtain ⟨-, -, e, -, hcoord⟩ := hrest5
  let := mN
  let := cN
  let := m
  let _ : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
    ⟨G.toRiemannianMetric⟩
  have hsec' : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x),
      0 ≤ (finiteMetricReindex K hK G).sectionalCurvature x v w := hsecG
  obtain ⟨S, mS, cS, iS, hc, hrest6⟩ :=
    surfaceFactor_smoothCarrier_oriented_noncompact (finiteMetricReindex K hK G)
      (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteMetricReindex_enorm K hK G) hsec' oN e
  obtain ⟨hconnS, ho, φS, -, -, hrest7⟩ := hrest6
  obtain ⟨-, ⟨ψ, -⟩, κ, -, hrest8⟩ := hrest7
  obtain ⟨hsecS, hR, -⟩ := hrest8
  refine ⟨φ, hφ, N, mN, cN, hMN, q, j, hprop, fun i => (hpt i).2, hdist, hcov, W, m, e, hcoord,
    ?_⟩
  exact ⟨S, mS, cS, iS, hc, hconnS, ho, ⟨ψ⟩, κ, hsecS, hR⟩

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite
