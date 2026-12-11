module

public import DifferentialGeometry.Geometry.Metric.Splitting.SplittingRegularity
public import DifferentialGeometry.Geometry.Metric.Splitting.SplittingOrientation
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.OrientedSplittingLimitMerge
public import DifferentialGeometry.Topology.Manifold.Orientation.Cast
public import DifferentialGeometry.Analysis.Order.ENatWithTop
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter WithLp Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse.FiniteCategory.ExactSplitting

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

section Reindex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]

def finiteOrderMetricReindex (K : ℕ) (hK : 4 ≤ K)
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ((K - 1 : ℕ) : ℕ∞ω) E
      (TangentSpace 𝓘(ℝ, E) : N → Type _)) :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 1) E
      (TangentSpace 𝓘(ℝ, E) : N → Type _) :=
  { G with
    contMDiff := by
      have h : ((K - 1 : ℕ) : ℕ∞ω) = (((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 1 := by
        have hk : K - 1 = (K - 2) + 1 := by omega
        rw [hk]
        push_cast
        rfl
      exact h ▸ G.contMDiff }

omit [FiniteDimensional ℝ E] in
theorem finiteOrderMetricReindex_inner (K : ℕ) (hK : 4 ≤ K)
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ((K - 1 : ℕ) : ℕ∞ω) E
      (TangentSpace 𝓘(ℝ, E) : N → Type _)) (x : N) :
    (finiteOrderMetricReindex K hK G).inner x = G.inner x := rfl

omit [FiniteDimensional ℝ E] in
theorem finiteOrderMetricReindex_enorm (K : ℕ) (hK : 4 ≤ K)
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ((K - 1 : ℕ) : ℕ∞ω) E
      (TangentSpace 𝓘(ℝ, E) : N → Type _)) :
    letI : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E) x) := ⟨G.toRiemannianMetric⟩
    ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E) x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((finiteOrderMetricReindex K hK G).inner x v v)) := by
  let _ : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E) x) := ⟨G.toRiemannianMetric⟩
  intro x v
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl

end Reindex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {N W : Type*} [MetricSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [CompleteSpace N]
  [MetricSpace W]

local notation "P" => Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ
local notation "IZ" => 𝓘(ℝ, P)
local notation "IP" => ModelWithCorners.prod (𝓘(ℝ, F)) IZ

theorem exactSplitting_of_finite_limit (K : ℕ) (hK : 4 ≤ K)
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ((K - 1 : ℕ) : ℕ∞ω) E
      (TangentSpace 𝓘(ℝ, E) : N → Type _))
    (hRiem : letI : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E) x) :=
        ⟨G.toRiemannianMetric⟩
      IsRiemannianManifold 𝓘(ℝ, E) N)
    (e : N ≃ᵢ WithLp 2 (F × W)) :
    letI : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E) x) := ⟨G.toRiemannianMetric⟩
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace (finiteOrderMetricReindex K hK G)
      (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one (finiteOrderMetricReindex K hK G)
      (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 2) (fun x => (e x).fst) ∧
    IsManifold IZ ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 2) {x : N // (e x).fst = 0} ∧
    (letI : RiemannianBundle (TangentSpace IZ : {x : N // (e x).fst = 0} → Type _) :=
      ⟨(DifferentialGeometry.Geometry.Metric.Splitting.inducedMetric (finiteOrderMetricReindex K hK G) (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK)
        (finiteOrderMetricReindex_enorm K hK G) e).toRiemannianMetric⟩
     IsRiemannianManifold IZ {x : N // (e x).fst = 0}) ∧
    CompleteSpace {x : N // (e x).fst = 0} ∧
    ((∀ (x : N) (v w : TangentSpace 𝓘(ℝ, E) x), 0 ≤ G.sectionalCurvature x v w) →
      ∀ (z : {x : N // (e x).fst = 0}) (v w : TangentSpace IZ z),
        0 ≤ (DifferentialGeometry.Geometry.Metric.Splitting.inducedMetric (finiteOrderMetricReindex K hK G) (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK)
          (finiteOrderMetricReindex_enorm K hK G) e).sectionalCurvature z v w) ∧
    ContMDiff IP 𝓘(ℝ, E) ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 2)
      (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
        (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e) ∧
    ContMDiff 𝓘(ℝ, E) IP ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 2)
      (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
        (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e).symm ∧
    (∀ p : F × {x : N // (e x).fst = 0},
      DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
        (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e p =
        e.symm (toLp 2 (p.1, (e p.2.val).snd))) ∧
    (∀ (p : F × {x : N // (e x).fst = 0}) (v w : TangentSpace IP p),
      G.inner (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
          (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e p)
        (mfderiv IP 𝓘(ℝ, E) (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
          (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e) p v)
        (mfderiv IP 𝓘(ℝ, E) (DifferentialGeometry.Geometry.Metric.Splitting.splittingProductDiffeomorph (finiteOrderMetricReindex K hK G)
          (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e) p w) =
      inner ℝ v.1 w.1 + (DifferentialGeometry.Geometry.Metric.Splitting.inducedMetric (finiteOrderMetricReindex K hK G)
        (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (finiteOrderMetricReindex_enorm K hK G) e).inner
          p.2 v.2 w.2) := by
  let _ : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E) x) := ⟨G.toRiemannianMetric⟩
  let _ : IsRiemannianManifold 𝓘(ℝ, E) N := hRiem
  let G' := finiteOrderMetricReindex K hK G
  let hK' := DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK
  let hG' := finiteOrderMetricReindex_enorm K hK G
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace G' hK' hG' e
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one G' hK' hG' e
  have h := DifferentialGeometry.Geometry.Metric.Splitting.exactSplitting_regularity G' hK' hG' e
  have hRZ := h.2.2.2.2.2.2
  have hΨ := hRZ.2.2.2.2
  exact ⟨h.1, h.2.1, hRZ.1, hRZ.2.1, fun hsec => hΨ.2.2.2.2.2 hsec,
    hΨ.1, hΨ.2.1, hΨ.2.2.1, hΨ.2.2.2.1⟩

end DifferentialGeometry.Geometry.Collapse.FiniteCategory.ExactSplitting

noncomputable section

open Bundle Set Filter Metric WithLp Manifold Module
open scoped Manifold ContDiff Topology ENNReal

open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives DifferentialGeometry.Geometry.Metric.Splitting
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Geometry.Metric.Approximation
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Topology.Manifold

universe u v w

namespace DifferentialGeometry.Geometry.Collapse.FiniteCategory

theorem exists_finite_model_exact_splitting_oriented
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
    (o : ∀ i, ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (X i) n)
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
    (hδ : Tendsto δ atTop (𝓝 0)) {ιF : Type*} (bF : Basis ιF ℝ F)
    (σ : ιF ⊕ Fin (Module.finrank ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) -
      Module.finrank ℝ F) → ℝ)) ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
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
        (oN : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N n)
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
        (∀ᶠ i in atTop, ∀ (x : N) (hx : x ∈ (j i).source),
          Orientation.map (Fin n)
            (((j i).isLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
                𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (K : ℕ∞ω) hx).mfderivToContinuousLinearEquiv
              (by exact_mod_cast (show K ≠ 0 by omega))).toLinearEquiv (oN.orientation x) =
            (o (φ i)).orientation (j i x)) ∧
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
               letI := splittingFactorChartedSpace (ExactSplitting.finiteOrderMetricReindex K hK G)
                 (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (ExactSplitting.finiteOrderMetricReindex_enorm K hK G) e
               letI := splittingFactor_isManifold_one (ExactSplitting.finiteOrderMetricReindex K hK G)
                 (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (ExactSplitting.finiteOrderMetricReindex_enorm K hK G) e
               ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, F)
                 ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 2) (fun x => (e x).fst) ∧
               IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) -
                   Module.finrank ℝ F) → ℝ)
                 ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 2) {x : N // (e x).fst = 0} ∧
               (letI : RiemannianBundle (TangentSpace 𝓘(ℝ, Fin (Module.finrank ℝ
                     (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ F) → ℝ) :
                   {x : N // (e x).fst = 0} → Type _) :=
                 ⟨(inducedMetric (ExactSplitting.finiteOrderMetricReindex K hK G) (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK)
                   (ExactSplitting.finiteOrderMetricReindex_enorm K hK G) e).toRiemannianMetric⟩
                IsRiemannianManifold 𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) -
                   Module.finrank ℝ F) → ℝ) {x : N // (e x).fst = 0}) ∧
               CompleteSpace {x : N // (e x).fst = 0} ∧
               (∀ (z : {x : N // (e x).fst = 0})
                 (v w : TangentSpace 𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) -
                   Module.finrank ℝ F) → ℝ) z),
                 0 ≤ (inducedMetric (ExactSplitting.finiteOrderMetricReindex K hK G)
                   (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (ExactSplitting.finiteOrderMetricReindex_enorm K hK G)
                   e).sectionalCurvature z v w) ∧
               ContMDiff ((𝓘(ℝ, F)).prod 𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) -
                   Module.finrank ℝ F) → ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
                 ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 2)
                 (splittingProductDiffeomorph (ExactSplitting.finiteOrderMetricReindex K hK G)
                   (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (ExactSplitting.finiteOrderMetricReindex_enorm K hK G) e) ∧
               ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
                 ((𝓘(ℝ, F)).prod 𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) -
                   Module.finrank ℝ F) → ℝ))
                 ((((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 2)
                 (splittingProductDiffeomorph (ExactSplitting.finiteOrderMetricReindex K hK G)
                   (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (ExactSplitting.finiteOrderMetricReindex_enorm K hK G) e).symm ∧
               (∀ p : F × {x : N // (e x).fst = 0},
                 splittingProductDiffeomorph (ExactSplitting.finiteOrderMetricReindex K hK G)
                   (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (ExactSplitting.finiteOrderMetricReindex_enorm K hK G) e p =
                   e.symm (toLp 2 (p.1, (e p.2.val).snd))) ∧
               (∀ (p : F × {x : N // (e x).fst = 0})
                 (v w : TangentSpace ((𝓘(ℝ, F)).prod 𝓘(ℝ, Fin (Module.finrank ℝ
                   (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ F) → ℝ)) p),
                 G.inner (splittingProductDiffeomorph (ExactSplitting.finiteOrderMetricReindex K hK G)
                     (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (ExactSplitting.finiteOrderMetricReindex_enorm K hK G) e p)
                   (mfderiv ((𝓘(ℝ, F)).prod 𝓘(ℝ, Fin (Module.finrank ℝ
                       (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ F) → ℝ))
                     𝓘(ℝ, EuclideanSpace ℝ (Fin n))
                     (splittingProductDiffeomorph (ExactSplitting.finiteOrderMetricReindex K hK G)
                       (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (ExactSplitting.finiteOrderMetricReindex_enorm K hK G) e)
                     p v)
                   (mfderiv ((𝓘(ℝ, F)).prod 𝓘(ℝ, Fin (Module.finrank ℝ
                       (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ F) → ℝ))
                     𝓘(ℝ, EuclideanSpace ℝ (Fin n))
                     (splittingProductDiffeomorph (ExactSplitting.finiteOrderMetricReindex K hK G)
                       (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (ExactSplitting.finiteOrderMetricReindex_enorm K hK G) e)
                     p w) =
                 inner ℝ v.1 w.1 + (inducedMetric (ExactSplitting.finiteOrderMetricReindex K hK G)
                   (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (ExactSplitting.finiteOrderMetricReindex_enorm K hK G)
                   e).inner p.2 v.2 w.2) ∧
               ∃ (S : Type) (_ : MetricSpace S)
                 (_ : ChartedSpace (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) -
                   Module.finrank ℝ F) → ℝ) S)
                 (_ : IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) -
                   Module.finrank ℝ F) → ℝ) ∞ S)
                 (ψ : S ≃ₜ {x : N // (e x).fst = 0}),
                 ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) -
                     Module.finrank ℝ F) → ℝ)
                   𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) -
                     Module.finrank ℝ F) → ℝ) ((K - 2 + 2 : ℕ) : ℕ∞ω) ψ ∧
                 ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) -
                     Module.finrank ℝ F) → ℝ)
                   𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) -
                     Module.finrank ℝ F) → ℝ) ((K - 2 + 2 : ℕ) : ℕ∞ω) ψ.symm ∧
                 ∃ (hbij : ∀ s, Function.Bijective (ambientSplitFrame
                     𝓘(ℝ, EuclideanSpace ℝ (Fin n))
                     𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) -
                       Module.finrank ℝ F) → ℝ) (Subtype.val ∘ ψ)
                     (fun s => splittingFrame (ExactSplitting.finiteOrderMetricReindex K hK G) e (ψ s).val) s))
                   (oS : SmoothOrientation 𝓘(ℝ, Fin (Module.finrank ℝ
                     (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ F) → ℝ) S),
                   ∀ (s : S) (b' : Basis (Fin (Module.finrank ℝ (Fin (Module.finrank ℝ
                       (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ F) → ℝ))) ℝ
                       (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) -
                         Module.finrank ℝ F) → ℝ)),
                     b'.orientation = oS.val s ↔
                       (splitFrameBasis bF b' σ (ambientSplitFrameEquiv
                         𝓘(ℝ, EuclideanSpace ℝ (Fin n))
                         𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) -
                           Module.finrank ℝ F) → ℝ) (Subtype.val ∘ ψ)
                         (fun s => splittingFrame (ExactSplitting.finiteOrderMetricReindex K hK G) e (ψ s).val)
                         hbij s).toLinearEquiv).orientation =
                       (smoothOrientationOfManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
                         (DifferentialGeometry.ManifoldOrientation.cast (finrank_euclideanSpace_fin).symm oN)).val
                         (ψ s).val) := by
  have hne : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  obtain ⟨φ, hφ, N, mN, cN, hMN, G, q, j, oN, hprop, hconn, hRiem, hlimit⟩ :=
    exists_finite_cheeger_gromov_limit_oriented_with_nonneg_splitting n K hn (by omega) hr hv A
      hA g hmetric p o hvol hcurv hη hL hsec Φ hδ
  obtain ⟨W, m, w, hWp, hWc, hzW, e, he, hcoord⟩ := hlimit.2.2.2.2.2.2.2.2
  have hsecG := hlimit.2.2.2.2.2.2.2.1
  let := mN
  let := cN
  let := m
  have hsplit :=
    ExactSplitting.exactSplitting_of_finite_limit K hK G hRiem e
  let _ : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
    ⟨G.toRiemannianMetric⟩
  let _ : IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N := hRiem
  let _ := splittingFactorChartedSpace (ExactSplitting.finiteOrderMetricReindex K hK G)
    (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (ExactSplitting.finiteOrderMetricReindex_enorm K hK G) e
  let _ := splittingFactor_isManifold_one (ExactSplitting.finiteOrderMetricReindex K hK G)
    (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (ExactSplitting.finiteOrderMetricReindex_enorm K hK G) e
  have hcar :=
    exists_oriented_smoothCarrier_splittingFactor (k := K - 2)
      (V := Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ F) → ℝ)
      (ExactSplitting.finiteOrderMetricReindex K hK G)
      (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK) (ExactSplitting.finiteOrderMetricReindex_enorm K hK G) e
      (ContinuousLinearEquiv.refl ℝ
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ F) → ℝ)) bF σ
      (smoothOrientationOfManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (DifferentialGeometry.ManifoldOrientation.cast (finrank_euclideanSpace_fin).symm oN))
  exact ⟨φ, hφ, N, mN, cN, hMN, G, q, j, oN, hprop, hRiem, hconn,
    hlimit.1, hlimit.2.1, hlimit.2.2.1, hlimit.2.2.2.1, hlimit.2.2.2.2.1,
    hlimit.2.2.2.2.2.1, hlimit.2.2.2.2.2.2.1, hsecG,
    W, m, w, hWp, hWc, hzW, e, he, hcoord,
    hsplit.1, hsplit.2.1, hsplit.2.2.1, hsplit.2.2.2.1, hsplit.2.2.2.2.1 hsecG,
    hsplit.2.2.2.2.2.1, hsplit.2.2.2.2.2.2.1, hsplit.2.2.2.2.2.2.2.1,
    hsplit.2.2.2.2.2.2.2.2, hcar⟩

end DifferentialGeometry.Geometry.Collapse.FiniteCategory
