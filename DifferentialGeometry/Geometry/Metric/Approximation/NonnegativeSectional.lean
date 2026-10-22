import DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Curvature
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.AlmostNonnegativeSectionalApplications
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.PositiveTimeSlice
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.PositiveTimeNoncollapsing
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.SectionalLimitReturn
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.MetricSmoothing

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

theorem exists_smooth_sectional_nonneg_of_finite_metric [ConnectedSpace M]
    (hdim : Module.finrank ℝ E = 3) {n : ℕ∞ω} (hn : (2 : ℕ∞ω) ≤ n)
    (g : Bundle.ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (hsec : ∀ x (v w : TangentSpace I x), 0 ≤ g.sectionalCurvature x v w) :
    ∃ h : SmoothRiemannianMetric I M, SectionalBoundedBelow h 0 := by
  obtain ⟨gSeq, B, ε, gRef, Λ, hRm, hε, hεlim, hsecε, hΛ, hbil, -⟩ :=
    exists_smooth_approximants_of_sectional_nonneg g hn hsec
  obtain ⟨d₀, v₀, hv₀, huni⟩ := exists_uniform_diam_volume_of_bilipschitz (I := I) gRef hΛ
  have hdiam : ∀ k (x y : M), riemannianEDistOf (gSeq k) x y ≤ ENNReal.ofReal d₀ :=
    fun k => (huni (gSeq k) (hbil k)).1
  have p : M := Classical.arbitrary M
  obtain ⟨T, hT, hflow⟩ :=
    exists_common_flows_sectional_exp_lower_bound (I := I) hdim B gSeq ε hε hRm hsecε
  choose τ hτ F hF using hflow
  set Bs : ℝ := Real.sqrt (2 * B ^ 2 + 1) with hBs
  have hBpos : 0 < Bs := Real.sqrt_pos.mpr (by positivity)
  have hcurv : ∀ k t, t ∈ Icc 0 T → ∀ x : M,
      Real.sqrt (Tensor0SBundle.normSq0S ((F k).S.base.metric t) x 4
        (metricRm04 ((F k).S.base.metric t) x)) ≤ Bs := fun k t ht => (hF k t ht).1
  have hhalf : T / 2 ∈ Icc 0 T := ⟨by linarith, by linarith⟩
  obtain ⟨hcomplete, -, ⟨hgeom⟩, ⟨hinj⟩⟩ :=
    positiveTimeSlice_canonical_compactness_hypotheses_of_bilipschitz (I := I) gSeq T Bs hT hBpos
      τ hτ F hcurv gRef hΛ hbil p
  refine exists_sectional_nonneg_of_bounded_geometry_limit p
    (fun k => (F k).S.base.metric (T / 2)) hcomplete hgeom hinj
    (Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * Bs * (T / 2)) * (max d₀ 0 + 1))
    (fun k x y => riemannianEDistOf_le_of_flowTo (F k) (hτ k) hBpos (hcurv k) (hdiam k) hhalf
      x y)
    (fun k => ε k * Real.exp (6 * Bs * (T / 2))) ?_ (fun k => ?_)
  · simpa using hεlim.mul_const (Real.exp (6 * Bs * (T / 2)))
  · simpa [neg_mul] using (hF k (T / 2) hhalf).2

theorem exists_smooth_sectional_nonneg_of_metric2 [ConnectedSpace M]
    (hdim : Module.finrank ℝ E = 3)
    (g : Bundle.ContMDiffRiemannianMetric I (2 : ℕ∞ω) E (TangentSpace I : M → Type _))
    (hsec : ∀ x (v w : TangentSpace I x), 0 ≤ g.sectionalCurvature x v w) :
    ∃ h : SmoothRiemannianMetric I M, SectionalBoundedBelow h 0 :=
  exists_smooth_sectional_nonneg_of_finite_metric hdim le_rfl g hsec

theorem exists_smooth_sectional_nonneg_of_chart_numerator_nonneg [ConnectedSpace M]
    (hdim : Module.finrank ℝ E = 3) {n : ℕ∞ω} (hn : (2 : ℕ∞ω) ≤ n)
    (g : Bundle.ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (hnum : ∀ q x : M, x ∈ (extChartAt I q).source → ∀ V W : E,
      0 ≤ DifferentialGeometry.Analysis.coefficientRm04 (chartCoeff g q) (extChartAt I q x)
        V W W V) :
    ∃ h : SmoothRiemannianMetric I M, SectionalBoundedBelow h 0 :=
  exists_smooth_sectional_nonneg_of_finite_metric hdim hn g
    ((sectionalCurvature_nonneg_iff_chart_numerator_nonneg (g := g) hn).2 hnum)

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [SigmaCompactSpace M] [CompactSpace M]
  [BoundarylessManifold I M] in
theorem sectionalCurvature_nonneg_of_sectionalBoundedBelow_zero
    (g : SmoothRiemannianMetric I M) (hg : SectionalBoundedBelow g 0) (x : M)
    (v w : TangentSpace I x) : 0 ≤ g.sectionalCurvature x v w := by
  rw [Bundle.ContMDiffRiemannianMetric.sectionalCurvature_eq_smooth,
    DifferentialGeometry.Geometry.Riemannian.sectionalCurvature_def,
    DifferentialGeometry.Geometry.Riemannian.sectionalCurvatureNumerator_eq_metricRm04StandardAt,
    DifferentialGeometry.Geometry.Riemannian.sectionalCurvatureDenominator_def]
  have hnum := hg x v w
  rw [zero_mul] at hnum
  refine div_nonneg hnum ?_
  exact DifferentialGeometry.Analysis.bilin_gram_nonneg (B := (g.inner x : E →L[ℝ] E →L[ℝ] ℝ))
    (fun a b => g.symm x a b) (fun u => by
      by_cases hu : u = 0
      · simp [hu]
      · exact (g.pos x u hu).le) v w

theorem exists_smooth_sectional_nonneg_of_smooth [ConnectedSpace M]
    (hdim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M)
    (hg : SectionalBoundedBelow g 0) :
    ∃ h : SmoothRiemannianMetric I M, SectionalBoundedBelow h 0 :=
  exists_smooth_sectional_nonneg_of_finite_metric hdim (by simp) g
    (sectionalCurvature_nonneg_of_sectionalBoundedBelow_zero g hg)

def SmoothRiemannianMetric.toMetric2 (g : SmoothRiemannianMetric I M) :
    Bundle.ContMDiffRiemannianMetric I (2 : ℕ∞ω) E (TangentSpace I : M → Type _) where
  inner := g.inner
  symm := g.symm
  pos := g.pos
  isVonNBounded := g.isVonNBounded
  contMDiff := g.contMDiff.of_le (by simp)

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [I.Boundaryless] [SigmaCompactSpace M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M] in
theorem sectionalCurvature_toMetric2 (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    (SmoothRiemannianMetric.toMetric2 g).sectionalCurvature x v w = g.sectionalCurvature x v w :=
  rfl

theorem exists_smooth_sectional_nonneg_of_smooth_via_metric2 [ConnectedSpace M]
    (hdim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M)
    (hg : SectionalBoundedBelow g 0) :
    ∃ h : SmoothRiemannianMetric I M, SectionalBoundedBelow h 0 :=
  exists_smooth_sectional_nonneg_of_metric2 hdim (SmoothRiemannianMetric.toMetric2 g)
    fun x v w => (sectionalCurvature_toMetric2 g x v w).symm ▸
      sectionalCurvature_nonneg_of_sectionalBoundedBelow_zero g hg x v w

end DifferentialGeometry.Geometry.MetricSmoothing

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Geometry.MetricSmoothing

universe v

theorem CompactCarrier.exists_smooth_sectional_nonneg_of_metric2 (W : CompactCarrier.{v})
    [W.model.Boundaryless] [ConnectedSpace W.Carrier]
    (g : Bundle.ContMDiffRiemannianMetric W.model (2 : ℕ∞ω) (EuclideanSpace ℝ (Fin 3))
      (TangentSpace W.model : W.Carrier → Type _))
    (hsec : ∀ x (v w : TangentSpace W.model x), 0 ≤ g.sectionalCurvature x v w) :
    ∃ h : SmoothRiemannianMetric W.model W.Carrier, SectionalBoundedBelow h 0 :=
  DifferentialGeometry.Geometry.MetricSmoothing.exists_smooth_sectional_nonneg_of_metric2
    finrank_euclideanSpace_fin g hsec

theorem CompactCarrier.exists_smooth_sectional_nonneg_of_metric2_of_kind_closed
    (W : CompactCarrier.{v}) (hkind : W.kind = .closed) [ConnectedSpace W.Carrier]
    (g : Bundle.ContMDiffRiemannianMetric W.model (2 : ℕ∞ω) (EuclideanSpace ℝ (Fin 3))
      (TangentSpace W.model : W.Carrier → Type _))
    (hsec : ∀ x (v w : TangentSpace W.model x), 0 ≤ g.sectionalCurvature x v w) :
    ∃ h : SmoothRiemannianMetric W.model W.Carrier, SectionalBoundedBelow h 0 := by
  have : W.model.Boundaryless := by
    unfold CompactCarrier.model
    rw [hkind]
    infer_instance
  exact W.exists_smooth_sectional_nonneg_of_metric2 g hsec

end DifferentialGeometry.Topology.ThreeManifold
