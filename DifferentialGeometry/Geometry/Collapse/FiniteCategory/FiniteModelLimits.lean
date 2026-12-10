module

public import DifferentialGeometry.Geometry.Collapse.FiniteCategory.ExactSplitting.FiniteLimitProductMetric
public import DifferentialGeometry.Geometry.Collapse.FiniteCategory.FiniteModelSplitting
public import DifferentialGeometry.Geometry.Collapse.InducedVolumeComparison
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.EventualCurvatureBounds
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormCompatibility
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianExtraction.FiniteCurvature
public import DifferentialGeometry.Topology.Compactness.EventualBounds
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

public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter DifferentialGeometry
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives

namespace DifferentialGeometry.Geometry.Collapse.FiniteCategory

universe u
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

variable {X : ℕ → Type u} [∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, IsManifold I ∞ (X i)] [∀ i, T2Space (TangentBundle I (X i))]
  [∀ i, SigmaCompactSpace (X i)] [∀ i, CompleteSpace (X i)]

theorem exists_pointed_limit_of_eventual_finite_curvature_bounds (K : ℕ)
    (g : ∀ i, SmoothRiemannianMetric I (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (p : ∀ i, X i) (A : ℝ → ℝ)
    (hev : ∀ R > 0, ∀ᶠ i in atTop, ∀ j ≤ K,
      ∀ y ∈ riemannianBallOf (g i) (p i) R, curvDerivNorm j (g i) y ≤ A R) :
    ∃ (Y : Type) (m : MetricSpace Y),
      letI := m
      ∃ (q : Y) (φ : ℕ → ℕ), StrictMono φ ∧ ProperSpace Y ∧
        DifferentialGeometry.Geometry.Metric.Approximation.PointedGHConverges (fun i => p (φ i)) q ∧
        (∀ a b : Y, Metric.intrinsicEDist a b = edist a b) ∧
        ∀ a b : Y, ∃ f : Icc (0 : ℝ) 1 → Y, Continuous f ∧
          f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
          ∀ s t, dist (f s) (f t) = dist a b * dist s t := by
  obtain ⟨A', -, -, hA'⟩ := Compactness.CheegerGromov.Finite.exists_uniform_curvature_bound_of_eventual K g hmetric p A hev
  exact DifferentialGeometry.Geometry.Metric.Approximation.RiemannianExtraction.exists_pointed_limit_of_original_finite_curvature_bounds K g hmetric p A' hA'

end DifferentialGeometry.Geometry.Collapse.FiniteCategory

end

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Metric WithLp Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse.FiniteCategory

open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives DifferentialGeometry.Geometry.Collapse.FiniteCategory.ExactSplitting
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Geometry.Metric.Approximation
open DifferentialGeometry.Geometry.Comparison

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

universe u v w

theorem exists_finite_model_product_metric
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
    (Φ : ∀ i, KleinerLottApproximation.KleinerLottApprox (p i) (WithLp.toLp 2 (a, b i)) (δ i))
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
        PointedGHConverges (fun i => p (φ i)) q ∧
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
            PointedGHConverges (fun i => b (φ i)) w ∧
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
               IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) -
                   Module.finrank ℝ F) → ℝ)
                 ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 2) {x : N // (e x).fst = 0} ∧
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
               (letI : RiemannianBundle (TangentSpace ((𝓘(ℝ, F)).prod 𝓘(ℝ, Fin (Module.finrank ℝ
                     (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ F) → ℝ)) :
                   F × {x : N // (e x).fst = 0} → Type _) :=
                 ⟨(DifferentialGeometry.Geometry.Metric.Splitting.splittingProductMetric (finiteOrderMetricReindex K hK G)
                   (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e).toRiemannianMetric⟩
                (∀ (p : F × {x : N // (e x).fst = 0})
                  (v w : TangentSpace ((𝓘(ℝ, F)).prod 𝓘(ℝ, Fin (Module.finrank ℝ
                    (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ F) → ℝ)) p),
                  (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductMetric (finiteOrderMetricReindex K hK G)
                   (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e).inner p v w =
                    inner ℝ v.1 w.1 + (DifferentialGeometry.Geometry.Metric.Splitting.inducedMetric (finiteOrderMetricReindex K hK G)
                   (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e).inner p.2 v.2 w.2) ∧
                (∀ (p : F × {x : N // (e x).fst = 0})
                  (v w : TangentSpace ((𝓘(ℝ, F)).prod 𝓘(ℝ, Fin (Module.finrank ℝ
                    (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ F) → ℝ)) p),
                  G.inner (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
                   (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e p)
                    (mfderiv ((𝓘(ℝ, F)).prod 𝓘(ℝ, Fin (Module.finrank ℝ
                        (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ F) → ℝ))
                      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
                   (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e) p v)
                    (mfderiv ((𝓘(ℝ, F)).prod 𝓘(ℝ, Fin (Module.finrank ℝ
                        (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ F) → ℝ))
                      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
                   (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e) p w) =
                    (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductMetric (finiteOrderMetricReindex K hK G)
                   (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e).inner p v w) ∧
                (∀ p q : F × {x : N // (e x).fst = 0},
                  riemannianEDist ((𝓘(ℝ, F)).prod 𝓘(ℝ, Fin (Module.finrank ℝ
                    (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ F) → ℝ)) p q =
                    edist (toLp 2 p) (toLp 2 q)) ∧
                (∀ p q : F × {x : N // (e x).fst = 0},
                  dist (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
                   (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e p)
                    (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
                   (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e q) =
                    dist (toLp 2 p) (toLp 2 q)))) := by
  have hne : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  obtain ⟨φ, hφ, N, mN, cN, hMN, G, q, j, hprop, hRiem, hlimit⟩ :=
    exists_finite_model_exact_splitting n K hn hK hr hv A hA g hmetric p hvol hcurv hη hL hsec Φ hδ
  let := mN
  let := cN
  obtain ⟨hconn, hGH, hpoint, hcompact, hcoeff, hdist, hcover, hsecN, hsplit⟩ := hlimit
  obtain ⟨W, m, w, hWp, hWc, hzW, e, he, hcoord, hregular⟩ := hsplit
  let := m
  obtain ⟨-, hZ, -, -, -, hΨ, hΨs, -, -⟩ := hregular
  exact ⟨φ, hφ, N, mN, cN, hMN, G, q, j, hprop, hRiem,
    hconn, hGH, hpoint, hcompact, hcoeff, hdist, hcover, hsecN,
    W, m, w, hWp, hWc, hzW, e, he, hcoord, hZ, hΨ, hΨs,
    finiteLimit_productMetric K hK G hRiem e⟩

end DifferentialGeometry.Geometry.Collapse.FiniteCategory

end
