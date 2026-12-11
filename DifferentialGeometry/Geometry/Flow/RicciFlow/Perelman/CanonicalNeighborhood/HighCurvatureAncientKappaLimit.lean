module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Nonnegative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.HighCurvatureModelFrontier
public import DifferentialGeometry.Geometry.Metric.Convergence.Noncollapsing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Invariance
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.OpenPullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.HighCurvatureSequence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.HighCurvatureSequenceEstimates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.ScalarBlowup
public import DifferentialGeometry.Analysis.Pinching.Admissible

public section

public section

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Metric.Convergence

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem highCurvatureFlowSequence_noncollapsed_of_pointed_convergence
    {T theta kappa : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (htheta : 0 < theta) (htlower : ∀ᶠ i in atTop, theta ≤ t i)
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop)
    (hkappa : 0 < kappa) (hbelow : SpatiallyKappaNoncollapsedBelowScale S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT) kappa 1)
    (s : ℝ) (hs : s ≤ 0) (f : ℕ → ℕ) (hf : Tendsto f atTop atTop)
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    (Psi : PointedRiemannianConvergenceMaps
      ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime s) P f)
    (C : MetricConvergenceData Psi)
    (hcanonical : ∀ i, C.domain i = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData Psi i)
    (hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete P) :
    MetricNoncollapsed P kappa univ := by
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hscales : Tendsto (fun i => Real.sqrt (S.scalar (t (f i)) (x (f i))))
      atTop atTop := Real.tendsto_sqrt_atTop.comp (hscalar.comp hf)
  have htime : ∀ᶠ i in atTop, s ∈ (highCurvatureInterval S x t htpos hpos (f i)).carrier := by
    have hw := high_curvature_interval_eventually_contains_closed_window
      S x t htpos hpos htheta htlower hscalar (-s)
    filter_upwards [hf.eventually hw] with i hi
    exact hi.1 ⟨by simp, hs⟩
  have hn := DifferentialGeometry.Geometry.Comparison.Noncollapse.tensor_noncollapsed_of_eventually_pointed_canonical_convergence
    C hcanonical hcomplete kappa (by
      intro r hr
      filter_upwards [htime, hscales.eventually_gt_atTop r] with i hi hir
      intro p hcurv
      let B : Noncollapsing.FlowMetricBall
          (parabolicSolution S (t (f i)) (S.scalar (t (f i)) (x (f i))) (hpos (f i)))
          ⟨s, highCurvatureInterval_carrier_subset hT S x t htpos hpos htmem (f i) hi⟩ := ⟨p, r, hr⟩
      have hn := parabolic_spatial_noncollapse S (t (f i))
        (S.scalar (t (f i)) (x (f i))) (hpos (f i)) (htmem (f i)) kappa 1 hbelow
      exact (hn.2 _ B (by simpa only [mul_one] using hir.le) hcurv).2)
  intro y r _ hr hcurv
  simpa only [hdim, ENNReal.ofReal_mul hkappa.le, ENNReal.ofReal_pow hr.le] using
    hn y r hr hcurv

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end

section HighCurvatureLimitGeometry

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M]

theorem highCurvatureFlowSequence_sectional_nonnegative_of_metric_convergence
    {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop)
    (s : ℝ) (f : ℕ → ℕ) (hf : Tendsto f atTop atTop)
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel))
    (Psi : PointedRiemannianConvergenceMaps
      ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime s) L f)
    (C : MetricConvergenceData Psi)
    (hcanonical : ∀ i, C.domain i = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData Psi i)
    (htime : ∀ᶠ i in atTop, s ∈
      ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).interval (f i)).carrier) :
    ∀ (y : L.M) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y),
      0 ≤ metricRm04StandardAt L.metric y v w w v := by
  let X := highCurvatureFlowSequence hT S hS x t htmem htpos hpos
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  obtain ⟨Phi, hPhi, hpinching⟩ :=
    exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen hT S hS hdim
  have hpin : ∀ᶠ i in atTop, ∀ y : (X.term (f i)).M,
      curvatureOperatorLowerBoundAt ((X.term (f i)).S.metric s) y
        (metricAlgebraicCurvatureTensorAt ((X.term (f i)).S.metric s) y)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (S.scalar (t (f i)) (x (f i))) Phi
          (metricScalarAt ((X.term (f i)).S.metric s) y)) := by
    filter_upwards [htime] with i hi
    intro y
    exact phiAlmostNonnegative_paraSolution S (hpos (f i)) hpinching s
      (highCurvatureInterval_carrier_subset hT S x t htpos hpos htmem (f i) hi) y
  exact DifferentialGeometry.Geometry.Compactness.CheegerGromov.sectional_nonnegative_of_pointed_admissible_pinching_eventually
    C hcanonical hPhi (fun i => S.scalar (t i) (x i)) hpos (hscalar.comp hf) hpin

theorem highCurvatureFlowSequence_pullback_limit_curvature
    {T theta : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hmax : ∀ i s, s ∈ Icc 0 (t i) → ∀ y : M,
      S.scalar s y ≤ S.scalar (t i) (x i))
    (htheta : 0 < theta) (htlower : ∀ᶠ i in atTop, theta ≤ t i)
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop)
    (P : MetricCompactLimit
      ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0))
    (U : TopologicalSpace.Opens P.limit.M) (hpU : P.limit.basepoint ∈ U)
    (N : ℕ) (rho : ℕ → ℕ) (hrho : StrictMono rho)
    (s : ℝ) (hs : s ≤ 0)
    (G : ℕ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U) (g r : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U)
    (hsource : ∀ j, (U : Set P.limit.M) ⊆
      (P.maps.partialDiffeomorph (j + N)).source)
    (hmetric : ∀ j (y : U) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y),
      (G j).inner y v w =
        (((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term
          (P.subseq (j + N))).S.metric s).inner
          (P.maps.partialDiffeomorph (j + N) y)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (j + N)) y v)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (j + N)) y w))
    (hconv : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts (fun i => G (rho i - N)) g r) :
    (∀ (y : U) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y), 0 ≤ metricRm04StandardAt g y v w w v) ∧
      ∀ y : U, metricScalarAt g y ∈ Icc (0 : ℝ) 1 := by
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let X := highCurvatureFlowSequence hT S hS x t htmem htpos hpos
  let f : ℕ → ℕ := fun i => P.subseq (rho i - N + N)
  let F (i : ℕ) := P.maps.partialDiffeomorph (rho i - N + N)
  obtain ⟨Psi, _hPsi, C, hcanonical⟩ :=
    exists_pointed_metric_convergence_of_pullback_on_open
      (X.atTime s) P.limit f F U hpU
      (fun i => hsource (rho i - N)) (fun i => P.maps.basepoint_map (rho i - N + N))
      (fun i => G (rho i - N)) g r (fun i => hmetric (rho i - N)) hconv
  have hf : Tendsto f atTop atTop := by
    have heq : f =ᶠ[atTop] fun i => P.subseq (rho i) := by
      filter_upwards [eventually_ge_atTop N] with i hi
      dsimp only [f]
      rw [Nat.sub_add_cancel (hi.trans (hrho.id_le i))]
    exact (P.strictMono.tendsto_atTop.comp hrho.tendsto_atTop).congr' heq.symm
  have htime : ∀ᶠ i in atTop, s ∈ (X.interval (f i)).carrier := by
    have hw := high_curvature_interval_eventually_contains_closed_window
      S x t htpos hpos htheta htlower hscalar (-s)
    filter_upwards [hf.eventually hw] with i hi
    exact hi.1 ⟨by simp, hs⟩
  have hsec := highCurvatureFlowSequence_sectional_nonnegative_of_metric_convergence
    hT S hS x t htmem htpos hpos hscalar s f hf _ Psi C hcanonical htime
  refine ⟨hsec, fun y => ⟨?_, ?_⟩⟩
  · classical
    obtain ⟨b, hb⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis g y
    rw [Geometry.Metric.metricScalarAt_eq_sum_sum_metricRm04At_of_orthonormal g b hb]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hsec y (b j) (b i)
  · apply le_of_tendsto (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedScalar_tendsto_of_metricCG_canonical_domains
      C hcanonical y)
    filter_upwards [htime] with i hi
    exact highCurvatureFlowSequence_scalar_le_one_of_pastMaximum
      hT S hS x t htmem htpos hpos hmax (f i) s hi (Psi.map i y)

private theorem ancient_metric_complete_of_sectional_nonnegative
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel))
    (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.M)
    (hGsol : IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.M)) (Analysis.TimeInterval.RealTimeInterval.infiniteClosed 0 0 le_rfl))
    (hcomplete : RiemannianMetricComplete (G 0))
    (hsec : ∀ s ≤ 0, ∀ (y : L.M) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y),
      0 ≤ metricRm04StandardAt (G s) y v w w v) :
    ∀ s ≤ 0, RiemannianMetricComplete (G s) := by
  intro s hs
  apply complete_at_earlier_time_of_ricci_nonnegative
    ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.M)) hGsol
    (a := s) (b := 0) (fun _ ht => ht.2) (fun _ ht => ht.2)
  · intro r hr y v
    change 0 ≤ metricRicciAt (G r) y (vec2 v v)
    rw [metricRicciAt_apply_eq_ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (G r) y v v]
    exact DifferentialGeometry.Geometry.Comparison.BonnetMyers.ricci_nonneg_of_sec
      (G r) y ((metricRm04At_mem_tensor04SectionalNonnegativeCone_iff (G r) y).mpr
        (hsec r hr.2.le y)) v
  · exact hcomplete
  · exact ⟨le_rfl, hs⟩

theorem highCurvatureFlowSequence_ancient_limit_nonnegative_complete
    {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop)
    (P : MetricCompactLimit
      ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0))
    (N : ℕ → ℕ)
    (F : ∀ n, ℕ → ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (metricSourceOpenSubset P.maps n))
    (hsource : ∀ n i, (metricSourceOpenSubset P.maps n : Set P.limit.M) ⊆
      (P.maps.partialDiffeomorph (i + N n)).source)
    (hmetric : ∀ n i s (y : metricSourceOpenSubset P.maps n) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y),
      (F n i s).inner y v w =
        (((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term
          (P.subseq (i + N n))).S.metric s).inner
          (P.maps.partialDiffeomorph (i + N n) y)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) y v)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) y w))
    (rho : ℕ → ℕ) (hrho : StrictMono rho)
    (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.limit.M)
    (hG0 : G 0 = P.limit.metric)
    (hGsol : IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.limit.M)) (Analysis.TimeInterval.RealTimeInterval.infiniteClosed 0 0 le_rfl))
    (hconv : ∀ n, ∀ K : Set (metricSourceOpenSubset P.maps n), IsCompact K →
      ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ j : ℕ, ∀ i ≥ j,
        ∀ s ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p (F n (rho i - N n) s)
            ((G s).restrictOpen (metricSourceOpenSubset P.maps n))
            (P.limit.metric.restrictOpen (metricSourceOpenSubset P.maps n)) < epsilon) :
    ∀ s ≤ 0,
      (∀ (y : P.limit.M) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y),
        0 ≤ metricRm04StandardAt (G s) y v w w v) ∧
      RiemannianMetricComplete (G s) := by
  let X := highCurvatureFlowSequence hT S hS x t htmem htpos hpos
  have htlower : ∀ᶠ i in atTop, T / 2 ≤ t i :=
    (hS.eventually_lt_time_of_scalar_tendsto_atTop
      (Eventually.of_forall htmem) hscalar (half_lt_self hT)).mono fun _ hi => hi.le
  have hf : Tendsto (P.subseq ∘ rho) atTop atTop :=
    P.strictMono.tendsto_atTop.comp hrho.tendsto_atTop
  have hsec : ∀ s ≤ 0, ∀ (y : P.limit.M) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y),
      0 ≤ metricRm04StandardAt (G s) y v w w v := by
    intro s hs
    obtain ⟨Psi, _hPsi, C, hcanonical⟩ :=
      highCurvatureFlowSequence_ancient_limit_pointed_convergence
        hT S hS x t htmem htpos hpos P N F hsource hmetric rho hrho G hconv s hs
    have hw := high_curvature_interval_eventually_contains_closed_window
      S x t htpos hpos (half_pos hT) htlower hscalar (-s)
    have htime : ∀ᶠ i in atTop, s ∈ (X.interval ((P.subseq ∘ rho) i)).carrier := by
      filter_upwards [hf.eventually hw] with i hi
      exact hi.1 ⟨by simp, hs⟩
    exact highCurvatureFlowSequence_sectional_nonnegative_of_metric_convergence
      hT S hS x t htmem htpos hpos hscalar s (P.subseq ∘ rho) hf
      { P.limit with metric := G s } Psi C hcanonical htime
  intro s hs
  refine ⟨hsec s hs, ?_⟩
  apply ancient_metric_complete_of_sectional_nonnegative P.limit G hGsol _ hsec s hs
  rw [hG0]
  exact ⟨P.limit_complete.complete⟩

theorem highCurvatureFlowSequence_ancient_limit_geometry
    {T theta : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hmax : ∀ i s, s ∈ Icc 0 (t i) → ∀ y : M,
      S.scalar s y ≤ S.scalar (t i) (x i))
    (htheta : 0 < theta) (htlower : ∀ᶠ i in atTop, theta ≤ t i)
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop)
    (P : MetricCompactLimit
      ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0))
    (N : ℕ → ℕ)
    (F : ∀ n, ℕ → ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (metricSourceOpenSubset P.maps n))
    (hsource : ∀ n i, (metricSourceOpenSubset P.maps n : Set P.limit.M) ⊆
      (P.maps.partialDiffeomorph (i + N n)).source)
    (hmetric : ∀ n i s (y : metricSourceOpenSubset P.maps n) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y),
      (F n i s).inner y v w =
        (((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term
          (P.subseq (i + N n))).S.metric s).inner
          (P.maps.partialDiffeomorph (i + N n) y)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) y v)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) y w))
    (rho : ℕ → ℕ) (hrho : StrictMono rho)
    (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.limit.M)
    (hG0 : G 0 = P.limit.metric)
    (hGsol : IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.limit.M)) (Analysis.TimeInterval.RealTimeInterval.infiniteClosed 0 0 le_rfl))
    (hconv : ∀ n, ∀ K : Set (metricSourceOpenSubset P.maps n), IsCompact K →
      ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ j : ℕ, ∀ i ≥ j,
        ∀ s ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p (F n (rho i - N n) s)
            ((G s).restrictOpen (metricSourceOpenSubset P.maps n))
            (P.limit.metric.restrictOpen (metricSourceOpenSubset P.maps n)) < epsilon) :
    ∀ s ≤ 0,
      (∀ (y : P.limit.M) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y),
        0 ≤ metricRm04StandardAt (G s) y v w w v) ∧
      (∀ y : P.limit.M, metricScalarAt (G s) y ∈ Icc (0 : ℝ) 1) ∧
      RiemannianMetricComplete (G s) := by
  let U := metricSourceOpenSubset P.maps
  have hscalarLimit : ∀ s ≤ 0, ∀ y : P.limit.M,
      metricScalarAt (G s) y ∈ Icc (0 : ℝ) 1 := by
    intro s hs y
    obtain ⟨ny, hny⟩ := P.maps.source_exhausts.subset {y} isCompact_singleton
    obtain ⟨nt, hnt⟩ := exists_nat_ge (-s)
    let n := max ny nt
    have hyn : y ∈ U n := hny n (le_max_left _ _) (mem_singleton y)
    have hsn : s ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0 := by
      have hntn : (nt : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      rw [Nat.cast_add, Nat.cast_one]
      exact ⟨by linarith, hs⟩
    have hc := highCurvatureFlowSequence_pullback_limit_curvature
      hT S hS x t htmem htpos hpos hmax htheta htlower hscalar P (U n) (P.maps.base_mem n)
      (N n) rho hrho s hs (fun i => F n i s) ((G s).restrictOpen (U n))
      (P.limit.metric.restrictOpen (U n)) (hsource n) (fun i => hmetric n i s) (by
        intro K hK p epsilon hepsilon
        obtain ⟨j, hj⟩ := hconv n K hK p epsilon hepsilon
        exact ⟨j, fun i hi => hj i hi s hsn⟩)
    simpa only [RicciRestriction.metricScalarAt_restrictOpen] using hc.2 (⟨y, hyn⟩ : U n)
  have hgeometry := highCurvatureFlowSequence_ancient_limit_nonnegative_complete
    hT S hS x t htmem htpos hpos hscalar P N F hsource hmetric
    rho hrho G hG0 hGsol hconv
  exact fun s hs => ⟨(hgeometry s hs).1, hscalarLimit s hs, (hgeometry s hs).2⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
end HighCurvatureLimitGeometry

section HighCurvatureAncientKappaLimit

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff BigOperators

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M]

theorem highCurvatureFlowSequence_ancient_kappa_limit_of_scalar_bounded
    {T kappa B : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop)
    (P : MetricCompactLimit
      ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0))
    (hcanonical : ∀ i, P.convergence.metrics.domain i =
      DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData P.maps i)
    (hconnected : ConnectedSpace P.limit.M)
    (hkappa : 0 < kappa) (hbelow : SpatiallyKappaNoncollapsedBelowScale S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT) kappa 1)
    (N : ℕ → ℕ)
    (F : ∀ n, ℕ → ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (metricSourceOpenSubset P.maps n))
    (hsource : ∀ n i, (metricSourceOpenSubset P.maps n : Set P.limit.M) ⊆
      (P.maps.partialDiffeomorph (i + N n)).source)
    (hmetric : ∀ n i s (y : metricSourceOpenSubset P.maps n) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y),
      (F n i s).inner y v w =
        (((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term
          (P.subseq (i + N n))).S.metric s).inner
          (P.maps.partialDiffeomorph (i + N n) y)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) y v)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) y w))
    (rho : ℕ → ℕ) (hrho : StrictMono rho)
    (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.limit.M)
    (hG0 : G 0 = P.limit.metric)
    (hGsol : IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.limit.M)) (Analysis.TimeInterval.RealTimeInterval.infiniteClosed 0 0 le_rfl))
    (hconv : ∀ n, ∀ K : Set (metricSourceOpenSubset P.maps n), IsCompact K →
      ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ j : ℕ, ∀ i ≥ j,
        ∀ s ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p (F n (rho i - N n) s)
            ((G s).restrictOpen (metricSourceOpenSubset P.maps n))
            (P.limit.metric.restrictOpen (metricSourceOpenSubset P.maps n)) < epsilon)
    (hbound : ∀ s ≤ 0, ∀ y : P.limit.M, metricScalarAt (G s) y ≤ B) :
    let L : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval := {
      M := P.limit.M
      basepoint := P.limit.basepoint
      S := { metric := G }
      isSolution := hGsol }
    IsAncientKappaSolution kappa L ∧ PointedFlowScalarAtBase L 1 := by
  let L : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval := {
    M := P.limit.M
    basepoint := P.limit.basepoint
    S := { metric := G }
    isSolution := hGsol }
  have hgeom := highCurvatureFlowSequence_ancient_limit_nonnegative_complete
    hT S hS x t htmem htpos hpos hscalar P N F hsource hmetric
    rho hrho G hG0 hGsol hconv
  have hpointed := highCurvatureFlowSequence_ancient_limit_pointed_convergence
    hT S hS x t htmem htpos hpos P N F hsource hmetric rho hrho G hconv
  have hbase : PointedFlowScalarAtBase L 1 := by
    change metricScalarAt (G 0) P.limit.basepoint = 1
    rw [hG0]
    apply DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.metricScalar_base_eq_one_of_canonical_metricConvergence P.maps
    · intro K hK
      have hc := P.convergence.metrics.converges K hK 2
      rwa [show P.convergence.metrics.domain =
        DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData P.maps from funext hcanonical] at hc
    · exact fun i => highCurvatureFlowSequence_scalar_at_base
        hT S hS x t htmem htpos hpos (P.subseq i)
  have hbounded : PointedFlowScalarBounded L B := by
    intro s hs y
    refine ⟨?_, hbound s hs y⟩
    exact metricScalarAt_nonnegative_of_curvatureOperator_nonnegative (G s) y
      ((metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff_sectional
        (G s) y (by simp [ThreeSpace])).mpr ((hgeom s hs).1 y))
  have htlower : ∀ᶠ i in atTop, T / 2 ≤ t i :=
    (hS.eventually_lt_time_of_scalar_tendsto_atTop
      (Eventually.of_forall htmem) hscalar (half_lt_self hT)).mono fun _ hi => hi.le
  refine ⟨⟨hkappa, rfl, rfl, hconnected, ?_, ?_, ⟨B, hbounded⟩, ?_, ?_⟩, hbase⟩
  · intro s hs
    exact (hgeom s hs).2.complete
  · intro s hs y n c v w
    have hop := (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff_sectional
      (G s) y (by simp [ThreeSpace])).mpr ((hgeom s hs).1 y)
    have hq := mem_algebraicCurvatureOperatorNonnegativeCone.mp hop n c v w
    change 0 ≤ ∑ i, ∑ j, c i * c j * metricRm04 (G s) y (vec4 (v i) (w i) (w j) (v j))
    simpa only [algebraicCurvatureOperatorQuadraticEval, metricAlgebraicCurvatureTensorAt_coe,
      tensor04StandardAt, metricRm04_apply] using hq
  · intro time B hcurv
    obtain ⟨Psi, _hPsi, C, hC⟩ := hpointed time time.property
    have hnc := highCurvatureFlowSequence_noncollapsed_of_pointed_convergence
      hT S hS x t htmem htpos hpos (half_pos hT) htlower hscalar hkappa hbelow time time.property
      (P.subseq ∘ rho) (P.strictMono.tendsto_atTop.comp hrho.tendsto_atTop)
      { P.limit with metric := G time } Psi C hC (hgeom time time.property).2.complete
    refine ⟨hkappa, ?_⟩
    rw [Noncollapsing.FlowMetricBall.volume_eq_riemannianVolumeMeasure, Noncollapsing.FlowMetricBall.set_eq_riemannianBallOf]
    have hvol := hnc B.center B.radius (mem_univ _) B.radius_pos hcurv
    have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
    simpa only [hdim, ENNReal.ofReal_mul hkappa.le, ENNReal.ofReal_pow B.radius_pos.le] using hvol
  · apply pointedFlowNotFlat_of_scalar_ne_zero L (t := 0) (by simp) L.basepoint
    change L.S.scalar 0 L.basepoint ≠ 0
    rw [show L.S.scalar 0 L.basepoint = 1 from hbase]
    exact one_ne_zero

theorem highCurvatureFlowSequence_ancient_kappa_limit
    {T theta kappa : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hmax : ∀ i s, s ∈ Icc 0 (t i) → ∀ y : M,
      S.scalar s y ≤ S.scalar (t i) (x i))
    (htheta : 0 < theta) (htlower : ∀ᶠ i in atTop, theta ≤ t i)
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop)
    (P : MetricCompactLimit
      ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).atTime 0))
    (hcanonical : ∀ i, P.convergence.metrics.domain i =
      DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData P.maps i)
    (hconnected : ConnectedSpace P.limit.M)
    (hkappa : 0 < kappa) (hbelow : SpatiallyKappaNoncollapsedBelowScale S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT) kappa 1)
    (N : ℕ → ℕ)
    (F : ∀ n, ℕ → ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (metricSourceOpenSubset P.maps n))
    (hsource : ∀ n i, (metricSourceOpenSubset P.maps n : Set P.limit.M) ⊆
      (P.maps.partialDiffeomorph (i + N n)).source)
    (hmetric : ∀ n i s (y : metricSourceOpenSubset P.maps n) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y),
      (F n i s).inner y v w =
        (((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term
          (P.subseq (i + N n))).S.metric s).inner
          (P.maps.partialDiffeomorph (i + N n) y)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) y v)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) y w))
    (rho : ℕ → ℕ) (hrho : StrictMono rho)
    (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.limit.M)
    (hG0 : G 0 = P.limit.metric)
    (hGsol : IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.limit.M)) (Analysis.TimeInterval.RealTimeInterval.infiniteClosed 0 0 le_rfl))
    (hconv : ∀ n, ∀ K : Set (metricSourceOpenSubset P.maps n), IsCompact K →
      ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ j : ℕ, ∀ i ≥ j,
        ∀ s ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p (F n (rho i - N n) s)
            ((G s).restrictOpen (metricSourceOpenSubset P.maps n))
            (P.limit.metric.restrictOpen (metricSourceOpenSubset P.maps n)) < epsilon) :
    let L : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval := {
      M := P.limit.M
      basepoint := P.limit.basepoint
      S := { metric := G }
      isSolution := hGsol }
    IsAncientKappaSolution kappa L ∧ PointedFlowScalarAtBase L 1 ∧
      PointedFlowScalarBounded L 1 := by
  let L : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval := {
    M := P.limit.M
    basepoint := P.limit.basepoint
    S := { metric := G }
    isSolution := hGsol }
  have hgeom := highCurvatureFlowSequence_ancient_limit_geometry
    hT S hS x t htmem htpos hpos hmax htheta htlower hscalar P N F hsource hmetric
    rho hrho G hG0 hGsol hconv
  have hbound : PointedFlowScalarBounded L 1 := fun s hs y => (hgeom s hs).2.1 y
  obtain ⟨hancient, hbase⟩ := highCurvatureFlowSequence_ancient_kappa_limit_of_scalar_bounded
    hT S hS x t htmem htpos hpos hscalar P hcanonical hconnected hkappa hbelow
    N F hsource hmetric rho hrho G hG0 hGsol hconv
    (fun s hs y => (hbound s hs y).2)
  exact ⟨hancient, hbase, hbound⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
end HighCurvatureAncientKappaLimit
