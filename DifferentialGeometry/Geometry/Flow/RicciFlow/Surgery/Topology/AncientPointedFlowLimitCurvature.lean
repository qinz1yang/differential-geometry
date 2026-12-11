module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Restriction
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CurvatureOperatorStability
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.MetricPinchingLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.ParabolicOfSpatialAncient
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.Pinching.Admissible

public section

set_option autoImplicit false

noncomputable section
open Set Filter TopologicalSpace
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

theorem riemannianMetricComplete_of_ancient_curvatureOperator_nonnegative
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {G : ℝ → SmoothRiemannianMetric I M}
    (hG : IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (Analysis.TimeInterval.RealTimeInterval.infiniteClosed 0 0 le_rfl))
    (hcone : ∀ t ≤ 0, ∀ x : M,
      metricAlgebraicCurvatureTensorAt (G t) x ∈ algebraicCurvatureOperatorNonnegativeCone)
    (h0 : RiemannianMetricComplete (G 0)) :
    ∀ t ≤ 0, RiemannianMetricComplete (G t) := by
  intro t ht
  exact complete_at_earlier_time_of_ricci_nonnegative
    ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) hG
    (a := t) (b := 0) (fun _ hs => hs.2) (fun _ hs => hs.2)
    (fun r hr x v => metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
      (G r) x (hcone r hr.2.le x) v) h0 ⟨le_rfl, ht⟩

end DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow

universe w wE wH
variable {E : Type wE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type wH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem ancient_pointed_flow_limit_curvatureOperator_nonnegative_and_complete
    {X : PointedRiemannianSeq.{w, wE, wH} I} {P : PointedRiemannianManifold.{w, wE, wH} I}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M} {h : ∀ k n, ℝ → SmoothRiemannianMetric I (W k n)}
    {f : ℕ → ℕ} (hf : StrictMono f) (hcomplete : MetricComplete P) (hconn : ConnectedSpace P.M)
    {V : ℕ → Opens P.M}
    (hV : ∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2))
    {N : ℕ → ℕ} {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
    {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph I I ∞ (φ k j hj)}
    {G : ℝ → SmoothRiemannianMetric I P.M} (hG0 : G 0 = P.metric)
    (hGsol : IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := P.M)) (Analysis.TimeInterval.RealTimeInterval.infiniteClosed 0 0 le_rfl))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    {Q : ℕ → ℝ} (hQ : Tendsto Q atTop atTop) {Phi : ℝ → ℝ}
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ x : W k n,
      curvatureOperatorLowerBoundAt (h k n t) x (metricAlgebraicCurvatureTensorAt (h k n t) x)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Q n) Phi (metricScalarAt (h k n t) x))) :
    (∀ t ≤ 0, ∀ x : P.M,
      metricAlgebraicCurvatureTensorAt (G t) x ∈ algebraicCurvatureOperatorNonnegativeCone) ∧
    ∀ t ≤ 0, RiemannianMetricComplete (G t) := by
  have hmono : Monotone V := by
    intro k l hkl z hz
    change z ∈ (V l : Set P.M)
    have hz' : z ∈ (V k : Set P.M) := hz
    rw [hV] at hz' ⊢
    refine riemannianBallOf_mono _ _ ?_ hz'
    have : ((k + 1 : ℕ) : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hkl 1
    linarith
  have hcover : ∀ x : P.M, ∃ k, x ∈ V k := by
    intro x
    have hne := riemannianEDistOf_ne_top P.metric P.basepoint x
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * (riemannianEDistOf P.metric P.basepoint x).toReal)
    refine ⟨k, ?_⟩
    change x ∈ (V k : Set P.M)
    rw [hV]
    refine (ENNReal.lt_ofReal_iff_toReal_lt hne).mpr ?_
    push_cast
    linarith
  have hcone := DifferentialGeometry.Geometry.Compactness.CheegerGromov.curvatureOperator_nonnegative_of_local_pinching_limit hf hmono hcover hψ hconv
    hQ hPhi hpinch
  refine ⟨hcone, riemannianMetricComplete_of_ancient_curvatureOperator_nonnegative hGsol hcone ?_⟩
  rw [hG0]
  exact ⟨hcomplete⟩

end DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe v

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact

theorem isAncientKappaSolution_flowOfMetric_of_curvatureOperator_nonnegative
    (P : PointedRiemannianManifold.{v, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) {G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M}
    (hsol : IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (hG0 : G 0 = P.metric) (hconn : ConnectedSpace P.M)
    (hcomplete : ∀ t ≤ 0, RiemannianMetricComplete (G t))
    (hcone : ∀ t ≤ 0, ∀ x : P.M,
      metricAlgebraicCurvatureTensorAt (G t) x ∈ algebraicCurvatureOperatorNonnegativeCone)
    {C : ℝ} (hbound : ∀ t ≤ 0, ∀ x : P.M, metricScalarAt (G t) x ≤ C)
    {kappa : ℝ} (hkappa0 : 0 < kappa)
    (hkappa : ∀ rho : ℝ, 0 < rho → ParabolicallyKappaNoncollapsedBelowScale
      ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) DifferentialGeometry.Geometry.Neck.ancientTimeInterval kappa rho)
    (hbase : metricScalarAt P.metric P.basepoint = 1) :
    CanonicalNeighborhood.IsAncientKappaSolution (kappa / 30 ^ 3) (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.flowOfMetric DifferentialGeometry.Geometry.Neck.ancientTimeInterval P G hsol) ∧
      CanonicalNeighborhood.PointedFlowScalarAtBase (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.flowOfMetric DifferentialGeometry.Geometry.Neck.ancientTimeInterval P G hsol) 1 := by
  let F := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.flowOfMetric DifferentialGeometry.Geometry.Neck.ancientTimeInterval P G hsol
  have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  have hzero : (0 : ℝ) ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := by
    rw [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier]
    exact Set.mem_Iic.mpr le_rfl
  have hcompl : ∀ t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier, MetricComplete (F.atTime t) :=
    fun t ht => (hcomplete t ht).complete
  have hnonneg :
      ∀ t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier, CanonicalNeighborhood.PointedFlowNonnegativeCurvatureOperator F t := by
    intro t ht x n c v w
    have hh := (mem_algebraicCurvatureOperatorNonnegativeCone.mp (hcone t ht x)) n c v w
    simp only [algebraicCurvatureOperatorQuadraticEval, metricAlgebraicCurvatureTensorAt,
      tensor04StandardAt, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply] at hh ⊢
    exact hh
  have hscalar : CanonicalNeighborhood.PointedFlowScalarBounded F C := by
    intro t ht x
    exact ⟨metricScalarAt_nonnegative_of_curvatureOperator_nonnegative (G t) x (hcone t ht x),
      hbound t ht x⟩
  have hbase' : CanonicalNeighborhood.PointedFlowScalarAtBase F 1 := by
    change metricScalarAt (G 0) P.basepoint = 1
    rw [hG0]
    exact hbase
  refine ⟨{ kappa_pos := by positivity
            carrier_eq := rfl
            regular_eq := rfl
            connected := hconn
            complete := hcompl
            nonnegativeCurvatureOperator := hnonneg
            globalScalarBound := ⟨C, hscalar⟩
            noncollapsed :=
              Noncollapsing.pointedFlowNoncollapsedAllScales_of_parabolic_of_curvatureOperator_nonnegative F hdim
                rfl rfl hcompl hnonneg ⟨C, hscalar⟩ hkappa
            notFlat := CanonicalNeighborhood.pointedFlowNotFlat_of_scalar_ne_zero F hzero P.basepoint (by
              have h1 : F.S.scalar 0 P.basepoint = 1 := hbase'
              rw [h1]
              norm_num) }, hbase'⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
