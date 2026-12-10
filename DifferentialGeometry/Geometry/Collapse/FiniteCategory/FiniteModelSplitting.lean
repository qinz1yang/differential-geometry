module

public import DifferentialGeometry.Geometry.Collapse.FiniteCategory.ExactSplitting.FiniteLimitSplitting
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.SplittingLimitMerge
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.Taylor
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

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Metric WithLp Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse.FiniteCategory

open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives DifferentialGeometry.Geometry.Collapse.FiniteCategory.ExactSplitting
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry.Geometry.Comparison

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

universe u v w

theorem exists_finite_model_exact_splitting
    (n K : ℕ) (hn : 2 ≤ n) (hK : 4 ≤ K) {r v : ℝ} (hr : 0 < r) (hv : 0 < v)
    (A : ℝ → ℝ) (hA : ∀ R > 0, 0 < A R)
    {X : ℕ → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (X i)]
    [∀ i, IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (X i)]
    [∀ i, SigmaCompactSpace (X i)]
    [∀ i, T2Space (TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (X i))]
    [∀ i, CompleteSpace (X i)] [∀ i, ConnectedSpace (X i)]
    (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (p : ∀ i, X i)
    (hvol : ∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (X i) (g i) (riemannianBallOf (g i) (p i) r))
    (hcurv : ∀ R > 0, ∀ i, ∀ k ≤ K, ∀ y ∈ riemannianBallOf (g i) (p i) R,
      curvDerivNorm k (g i) y ≤ A R)
    {η L : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) (hL : Tendsto L atTop atTop)
    (hsec : ∀ i, ∀ y ∈ riemannianBallOf (g i) (p i) (L i),
      SectionalBoundedBelowAt (g i) y (-η i))
    {F : Type v} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {a : F} {Z : ℕ → Type w} [∀ i, MetricSpace (Z i)] {b : ∀ i, Z i} {δ : ℕ → ℝ}
    (Φ : ∀ i, KleinerLottApprox (p i) (WithLp.toLp 2 (a, b i)) (δ i))
    (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ (N : Type) (mN : MetricSpace N) (cN : ChartedSpace (EuclideanSpace ℝ (Fin n)) N),
      letI := mN
      letI := cN
      ∃ (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ N)
        (G : ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ((K - 1 : ℕ) : ℕ∞ω)
          (EuclideanSpace ℝ (Fin n))
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) : N → Type _))
        (q : N)
        (j : ∀ i, PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N (X (φ i)) K)
        (_ : ProperSpace N)
        (hRiem : letI : RiemannianBundle (fun x : N =>
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) := ⟨G.toRiemannianMetric⟩
          IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N),
        ConnectedSpace N ∧
        DifferentialGeometry.Geometry.Metric.Approximation.PointedGHConverges (fun i => p (φ i)) q ∧
        (∀ i, q ∈ (j i).source ∧ j i q = p (φ i)) ∧
        (∀ C : Set N, IsCompact C → ∀ᶠ i in atTop, C ⊆ (j i).source) ∧
        (∀ (x : N) (L' : Set (EuclideanSpace ℝ (Fin n))), IsCompact L' →
          L' ⊆ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x).target →
          Analysis.Calculus.MapConvergence.MapCPConvergenceOn L' (K - 1)
            (fun i => pullbackMetricCoefficients (g (φ i))
              ((j i : N → X (φ i)) ∘ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x).symm))
            (chartCoeff G x)) ∧
        (∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball q R, ∀ y ∈ ball q R,
          |dist (j i x) (j i y) - dist x y| < ε) ∧
        (∀ a b : ℝ, 0 < a → a < b → ∀ᶠ i in atTop,
          ball (p (φ i)) a ⊆ (j i : N → X (φ i)) '' ball q b) ∧
        (∀ (x : N) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x),
          0 ≤ G.sectionalCurvature x v w) ∧
        ∃ (W : Type) (m : MetricSpace W), letI := m
          ∃ (w : W), ProperSpace W ∧ CompleteSpace W ∧
            DifferentialGeometry.Geometry.Metric.Approximation.PointedGHConverges (fun i => b (φ i)) w ∧
            ∃ e : N ≃ᵢ WithLp 2 (F × W), e q = WithLp.toLp 2 (a, w) ∧
              (∀ C : Set N, Bornology.IsBounded C →
                TendstoUniformlyOn (fun i x => ((Φ (φ i)).toFun (j i x)).fst)
                  (fun x => (e x).fst) atTop C) ∧
              (letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
                 ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
               letI : RiemannianBundle (fun x : N =>
                   TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) := ⟨G.toRiemannianMetric⟩
               letI : IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N := hRiem
               letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace (finiteOrderMetricReindex K hK G)
                 (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e
               letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one (finiteOrderMetricReindex K hK G)
                 (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e
               ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, F)
                 ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 2) (fun x => (e x).fst) ∧
               IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) -
                   Module.finrank ℝ F) → ℝ)
                 ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 2) {x : N // (e x).fst = 0} ∧
               (letI : RiemannianBundle (TangentSpace 𝓘(ℝ, Fin (Module.finrank ℝ
                     (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ F) → ℝ) :
                   {x : N // (e x).fst = 0} → Type _) :=
                 ⟨(DifferentialGeometry.Geometry.Metric.Splitting.inducedMetric (finiteOrderMetricReindex K hK G) (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK)
                   (finiteOrderMetricReindex_enorm K hK G) e).toRiemannianMetric⟩
                IsRiemannianManifold 𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) -
                   Module.finrank ℝ F) → ℝ) {x : N // (e x).fst = 0}) ∧
               CompleteSpace {x : N // (e x).fst = 0} ∧
               (∀ (z : {x : N // (e x).fst = 0})
                 (v w : TangentSpace 𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) -
                   Module.finrank ℝ F) → ℝ) z),
                 0 ≤ (DifferentialGeometry.Geometry.Metric.Splitting.inducedMetric (finiteOrderMetricReindex K hK G)
                   (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G)
                   e).sectionalCurvature z v w) ∧
               ContMDiff ((𝓘(ℝ, F)).prod 𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) -
                   Module.finrank ℝ F) → ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
                 ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 2)
                 (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
                   (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e) ∧
               ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
                 ((𝓘(ℝ, F)).prod 𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) -
                   Module.finrank ℝ F) → ℝ))
                 ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 2)
                 (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
                   (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e).symm ∧
               (∀ p : F × {x : N // (e x).fst = 0},
                 DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
                   (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e p =
                   e.symm (toLp 2 (p.1, (e p.2.val).snd))) ∧
               (∀ (p : F × {x : N // (e x).fst = 0})
                 (v w : TangentSpace ((𝓘(ℝ, F)).prod 𝓘(ℝ, Fin (Module.finrank ℝ
                   (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ F) → ℝ)) p),
                 G.inner (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
                     (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e p)
                   (mfderiv ((𝓘(ℝ, F)).prod 𝓘(ℝ, Fin (Module.finrank ℝ
                       (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ F) → ℝ))
                     𝓘(ℝ, EuclideanSpace ℝ (Fin n))
                     (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
                       (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e)
                     p v)
                   (mfderiv ((𝓘(ℝ, F)).prod 𝓘(ℝ, Fin (Module.finrank ℝ
                       (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ F) → ℝ))
                     𝓘(ℝ, EuclideanSpace ℝ (Fin n))
                     (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
                       (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e)
                     p w) =
                 inner ℝ v.1 w.1 + (DifferentialGeometry.Geometry.Metric.Splitting.inducedMetric (finiteOrderMetricReindex K hK G)
                   (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G)
                   e).inner p.2 v.2 w.2)) := by
  have hne : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  obtain ⟨φ, hφ, N, mN, cN, hMN, G, q, j, hprop, hconn, hRiem, hGH, hpt, hexh, hconv, hdist,
      hcov, hsecG, W, m, w, hWp, hWc, hzW, e, he, hcoord⟩ :=
    exists_finite_cheeger_gromov_limit_with_nonneg_splitting n K hn (by omega) hr hv A hA g
      hmetric p hvol hcurv hη hL hsec Φ hδ
  let := mN
  let := cN
  let := m
  refine ⟨φ, hφ, N, mN, cN, hMN, G, q, j, hprop, hRiem, hconn, hGH, hpt, hexh, hconv, hdist,
    hcov, hsecG, W, m, w, hWp, hWc, hzW, e, he, hcoord, ?_⟩
  obtain ⟨hT, hZ, hRZ, hcZ, hsecZ, hproduct⟩ :=
    exactSplitting_of_finite_limit K hK G hRiem e
  exact ⟨hT, hZ, hRZ, hcZ, hsecZ hsecG, hproduct⟩

theorem finite_cheeger_gromov_merge (K : ℕ) (hK : 4 ≤ K) {r v : ℝ} (hr : 0 < r) (hv : 0 < v)
    (A : ℝ → ℝ)
    {X : ℕ → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (X i)]
    [∀ i, IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (X i)]
    [∀ i, SigmaCompactSpace (X i)]
    [∀ i, T2Space (TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X i))]
    [∀ i, CompleteSpace (X i)] [∀ i, ConnectedSpace (X i)]
    (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (p : ∀ i, X i)
    (hvol : ∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (X i) (g i) (riemannianBallOf (g i) (p i) r))
    (hcurv : ∀ R > 0, ∀ᶠ i in atTop, ∀ k ≤ K, ∀ y ∈ riemannianBallOf (g i) (p i) R,
      curvDerivNorm k (g i) y ≤ A R)
    {η L : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) (hL : Tendsto L atTop atTop)
    (hsec : ∀ i, ∀ y ∈ riemannianBallOf (g i) (p i) (L i), SectionalBoundedBelowAt (g i) y (-η i))
    {a : ℝ} {Z : ℕ → Type w} [∀ i, MetricSpace (Z i)] {b : ∀ i, Z i} {δ : ℕ → ℝ}
    (Φ : ∀ i, KleinerLottApprox (p i) (WithLp.toLp 2 (a, b i)) (δ i))
    (hδ : Tendsto δ atTop (𝓝 0)) {D : ℝ} (hD : ∀ i, ∀ x y : Z i, dist x y ≤ D) :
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
        (∀ (x : N) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x),
          0 ≤ G.sectionalCurvature x v w) ∧
        ∃ (W : Type) (m : MetricSpace W), letI := m
          ∃ (w : W), CompactSpace W ∧ (∀ x y : W, dist x y ≤ D) ∧
            ∃ e : N ≃ᵢ WithLp 2 (ℝ × W), e q = WithLp.toLp 2 (a, w) ∧
              ∀ C : Set N, Bornology.IsBounded C →
                TendstoUniformlyOn (fun i x => ((Φ (φ i)).toFun (j i x)).fst)
                  (fun x => (e x).fst) atTop C := by
  obtain ⟨φ, hφ, N, mN, cN, hMN, G, q, j, hlimit⟩ :=
    exists_finite_cheeger_gromov_limit_with_compact_splitting 3 K (by norm_num) (by omega) hr hv
      A g hmetric p hvol hcurv hη hL hsec Φ hδ hD
  refine ⟨φ, hφ, N, mN, cN, hMN, G, q, j, ?_⟩
  obtain ⟨hprop, hconn, hRiem, hGH, hpt, hexh, hconv, hdist, -, hsecG, hsplit⟩ := hlimit
  refine ⟨hprop, hconn, hRiem, hGH, hpt, hexh, hconv, hdist, hsecG, ?_⟩
  obtain ⟨W, m, w, -, hcpt, hdiam, -, e, he, hcoord⟩ := hsplit
  exact ⟨W, m, w, hcpt, hdiam, e, he, hcoord⟩

theorem exists_finite_model_line_splitting_factor
    (n K : ℕ) (hn : 2 ≤ n) (hK : 4 ≤ K) {r v : ℝ} (hr : 0 < r) (hv : 0 < v)
    (A : ℝ → ℝ) (hA : ∀ R > 0, 0 < A R)
    {X : ℕ → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (X i)]
    [∀ i, IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (X i)]
    [∀ i, SigmaCompactSpace (X i)]
    [∀ i, T2Space (TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (X i))]
    [∀ i, CompleteSpace (X i)] [∀ i, ConnectedSpace (X i)]
    (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (p : ∀ i, X i)
    (hvol : ∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (X i) (g i) (riemannianBallOf (g i) (p i) r))
    (hcurv : ∀ R > 0, ∀ i, ∀ k ≤ K, ∀ y ∈ riemannianBallOf (g i) (p i) R,
      curvDerivNorm k (g i) y ≤ A R)
    {η L : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) (hL : Tendsto L atTop atTop)
    (hsec : ∀ i, ∀ y ∈ riemannianBallOf (g i) (p i) (L i), SectionalBoundedBelowAt (g i) y (-η i))
    {a : ℝ} {Z : ℕ → Type w} [∀ i, MetricSpace (Z i)] {b : ∀ i, Z i} {δ : ℕ → ℝ}
    (Φ : ∀ i, KleinerLottApprox (p i) (WithLp.toLp 2 (a, b i)) (δ i))
    (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ (N : Type) (mN : MetricSpace N) (cN : ChartedSpace (EuclideanSpace ℝ (Fin n)) N),
      letI := mN
      letI := cN
      ∃ (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ N)
        (G : ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ((K - 1 : ℕ) : ℕ∞ω)
          (EuclideanSpace ℝ (Fin n))
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) : N → Type _))
        (_ : ProperSpace N)
        (hRiem : letI : RiemannianBundle (fun x : N =>
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) := ⟨G.toRiemannianMetric⟩
          IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N)
        (W : Type) (m : MetricSpace W) (e : N ≃ᵢ WithLp 2 (ℝ × W)),
        letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
          ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
        letI : RiemannianBundle (fun x : N =>
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) := ⟨G.toRiemannianMetric⟩
        letI : IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N := hRiem
        letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace (finiteOrderMetricReindex K hK G)
          (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e
        letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one (finiteOrderMetricReindex K hK G)
          (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e
        CompleteSpace {x : N // (e x).fst = 0} ∧
        (∀ (z : {x : N // (e x).fst = 0})
          (v w : TangentSpace 𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) -
            Module.finrank ℝ ℝ) → ℝ) z),
          0 ≤ (DifferentialGeometry.Geometry.Metric.Splitting.inducedMetric (finiteOrderMetricReindex K hK G) (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK)
            (finiteOrderMetricReindex_enorm K hK G) e).sectionalCurvature z v w) ∧
        ContMDiff ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) -
            Module.finrank ℝ ℝ) → ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 2)
          (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
            (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e) := by
  obtain ⟨-, -, N, mN, cN, hMN, G, -, -, hprop, hRiem, -, -, -, -, -, -, -, -, W, m, -, -, -, -,
      e, -, -, -, -, -, hcZ, hsecZ, hΨ, -, -, -⟩ :=
    exists_finite_model_exact_splitting n K hn hK hr hv A hA g hmetric p hvol hcurv hη hL hsec Φ hδ
  exact ⟨N, mN, cN, hMN, G, hprop, hRiem, W, m, e, hcZ, hsecZ, hΨ⟩

end DifferentialGeometry.Geometry.Collapse.FiniteCategory
