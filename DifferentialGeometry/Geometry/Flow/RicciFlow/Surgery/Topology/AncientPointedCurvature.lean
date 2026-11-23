module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Restriction
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CurvatureOperatorStability
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.MetricPinchingLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.ParabolicOfSpatialAncient
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimit
public import DifferentialGeometry.Geometry.Metric.Pullback.Isometry
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.ScalarDerivative
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimit

@[expose] public section

section AncientPointedFlowLimitCurvatureSource


set_option autoImplicit false

noncomputable section
open Set Filter TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

theorem riemannianMetricComplete_of_ancient_curvatureOperator_nonnegative
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {G : ℝ → SmoothRiemannianMetric I M}
    (hG : IsSolutionOn ({ base.metric := G } : SolutionOn (I := I) (M := M)
      (RealTimeInterval.infiniteClosed 0 0 le_rfl)))
    (hcone : ∀ t ≤ 0, ∀ x : M,
      metricAlgebraicCurvatureTensorAt (G t) x ∈ algebraicCurvatureOperatorNonnegativeCone)
    (h0 : RiemannianMetricComplete (G 0)) :
    ∀ t ≤ 0, RiemannianMetricComplete (G t) := by
  intro t ht
  exact complete_at_earlier_time_of_ricci_nonnegative
    ({ base.metric := G } : SolutionOn (I := I) (M := M)
      (RealTimeInterval.infiniteClosed 0 0 le_rfl)) hG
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
    (hGsol : IsSolutionOn ({ base.metric := G } : SolutionOn (I := I) (M := P.M)
      (RealTimeInterval.infiniteClosed 0 0 le_rfl)))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
        metricDerivNormSupOn K p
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
  have hcone := curvatureOperator_nonnegative_of_local_pinching_limit hf hmono hcover hψ hconv
    hQ hPhi hpinch
  refine ⟨hcone, riemannianMetricComplete_of_ancient_curvatureOperator_nonnegative hGsol hcone ?_⟩
  rw [hG0]
  exact ⟨hcomplete⟩

end DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe v

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth PointedFlowData.t2
  PointedFlowData.sigmaCompact

theorem isAncientKappaSolution_flowOfMetric_of_curvatureOperator_nonnegative
    (P : PointedRiemannianManifold.{v, 0, 0} Topology.Manifold.ThreeSpaceModel) {G : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P.M}
    (hsol : IsSolutionOn ({ base.metric := G } : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M)
      ancientTimeInterval))
    (hG0 : G 0 = P.metric) (hconn : ConnectedSpace P.M)
    (hcomplete : ∀ t ≤ 0, RiemannianMetricComplete (G t))
    (hcone : ∀ t ≤ 0, ∀ x : P.M,
      metricAlgebraicCurvatureTensorAt (G t) x ∈ algebraicCurvatureOperatorNonnegativeCone)
    {C : ℝ} (hbound : ∀ t ≤ 0, ∀ x : P.M, metricScalarAt (G t) x ≤ C)
    {kappa : ℝ} (hkappa0 : 0 < kappa)
    (hkappa : ∀ rho : ℝ, 0 < rho → ParabolicallyKappaNoncollapsedBelowScale
      ({ base.metric := G } : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M) ancientTimeInterval) kappa rho)
    (hbase : metricScalarAt P.metric P.basepoint = 1) :
    IsAncientKappaSolution (kappa / 30 ^ 3) (flowOfMetric ancientTimeInterval P G hsol) ∧
      PointedFlowScalarAtBase (flowOfMetric ancientTimeInterval P G hsol) 1 := by
  let F := flowOfMetric ancientTimeInterval P G hsol
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hzero : (0 : ℝ) ∈ ancientTimeInterval.carrier := by
    rw [ancientTimeInterval_carrier]
    exact Set.mem_Iic.mpr le_rfl
  have hcompl : ∀ t ∈ ancientTimeInterval.carrier, MetricComplete (F.atTime t) :=
    fun t ht => (hcomplete t ht).complete
  have hnonneg :
      ∀ t ∈ ancientTimeInterval.carrier, PointedFlowNonnegativeCurvatureOperator F t := by
    intro t ht x n c v w
    have hh := (mem_algebraicCurvatureOperatorNonnegativeCone.mp (hcone t ht x)) n c v w
    simp only [algebraicCurvatureOperatorQuadraticEval, metricAlgebraicCurvatureTensorAt,
      tensor04StandardAt, SolutionFamily.rm04, metricRm04_apply] at hh ⊢
    exact hh
  have hscalar : PointedFlowScalarBounded F C := by
    intro t ht x
    exact ⟨metricScalarAt_nonnegative_of_curvatureOperator_nonnegative (G t) x (hcone t ht x),
      hbound t ht x⟩
  have hbase' : PointedFlowScalarAtBase F 1 := by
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
              pointedFlowNoncollapsedAllScales_of_parabolic_of_curvatureOperator_nonnegative F hdim
                rfl rfl hcompl hnonneg ⟨C, hscalar⟩ hkappa
            notFlat := pointedFlowNotFlat_of_scalar_ne_zero F hzero P.basepoint (by
              have h1 : F.S.scalar 0 P.basepoint = 1 := hbase'
              rw [h1]
              norm_num) }, hbase'⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end AncientPointedFlowLimitCurvatureSource

section TracedRegionAncientLimitWitnessesSource


set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology (ThreeSpace)

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold

open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Topology.ThreeManifold

universe u

variable {M N : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold ThreeSpaceModel ∞ N] [T2Space N]
  [SigmaCompactSpace N]

def SpatialCanonicalWitness.localPullOfInjective {g : SmoothRiemannianMetric ThreeSpaceModel M}
    {eps C1 C2 : ℝ} {f : N → M} (hf : IsLocalDiffeomorph ThreeSpaceModel ThreeSpaceModel ∞ f) (hinj : Injective f)
    {w : N} (W : SpatialCanonicalWitness g eps C1 C2 (f w)) {R : ℝ} (hR : 2 * W.radius < R)
    (hcpt : IsCompact (riemannianClosedBallOf g (f w) R))
    (hsrc : riemannianClosedBallOf g (f w) R ⊆ range f)
    (hneck : ∀ n, W.alternative = SpatialCanonicalAlternative.neck n →
      ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, n.neck.map z ∈ range f)
    (hcap : ∀ c d, W.alternative = SpatialCanonicalAlternative.cap c d →
      ∀ i, ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, (c.chain.necks i).map z ∈ range f) :
    SpatialCanonicalWitness (localPullMetric g f hf) eps C1 C2 w :=
  let e := Classical.choose (DifferentialGeometry.Geometry.exists_isometric_inverse_of_injective g hf hinj w)
  have hspec := Classical.choose_spec (DifferentialGeometry.Geometry.exists_isometric_inverse_of_injective g hf hinj w)
  hspec.2.1 w ▸ W.pushforward e hspec.2.2 hR hcpt (hspec.1 ▸ hsrc)
    (fun n hn z hz => hspec.1 ▸ hneck n hn z hz)
    (fun c d hc i z hz => hspec.1 ▸ hcap c d hc i z hz)

theorem SpatialCanonicalWitness.capTubeHasNeckChart.localPullOfInjective
    {g : SmoothRiemannianMetric ThreeSpaceModel M} {eps C1 C2 alpha : ℝ} {f : N → M}
    (hf : IsLocalDiffeomorph ThreeSpaceModel ThreeSpaceModel ∞ f) (hinj : Injective f)
    {w : N} {W : SpatialCanonicalWitness g eps C1 C2 (f w)} (hW : W.capTubeHasNeckChart alpha)
    {R : ℝ} (hR : 2 * W.radius < R) (hcpt : IsCompact (riemannianClosedBallOf g (f w) R))
    (hsrc : riemannianClosedBallOf g (f w) R ⊆ range f)
    (hneck : ∀ n, W.alternative = SpatialCanonicalAlternative.neck n →
      ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, n.neck.map z ∈ range f)
    (hcap : ∀ c d, W.alternative = SpatialCanonicalAlternative.cap c d →
      ∀ i, ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, (c.chain.necks i).map z ∈ range f)
    (hchart : ∀ c d, W.alternative = SpatialCanonicalAlternative.cap c d → ∀ (v : M) (nk : SpatialNeck g alpha v),
      (∀ z, c.tubeMap z = nk.map z) →
        ∀ z ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹, nk.map z ∈ range f) :
    (Geometry.Neck.SpatialCanonicalWitness.localPullOfInjective hf hinj W hR hcpt hsrc hneck hcap).capTubeHasNeckChart alpha := by
  have hspec := Classical.choose_spec (DifferentialGeometry.Geometry.exists_isometric_inverse_of_injective g hf hinj w)
  set e := Classical.choose (DifferentialGeometry.Geometry.exists_isometric_inverse_of_injective g hf hinj w)
  have hsrc' : riemannianClosedBallOf g (f w) R ⊆ e.source := by rw [hspec.1]; exact hsrc
  exact SpatialCanonicalWitness.capTubeHasNeckChart_cast _
    (hW.pushforward e hspec.2.2 hR hcpt hsrc' _ _
      fun c d hc v nk hnk z hz => by rw [hspec.1]; exact hchart c d hc v nk hnk z hz)

theorem exists_spatialCanonicalWitness_scaleMetric_localPullMetric
    {g : SmoothRiemannianMetric ThreeSpaceModel M} {eps C1 C2 alpha : ℝ} {f : N → M}
    (hf : IsLocalDiffeomorph ThreeSpaceModel ThreeSpaceModel ∞ f) (hinj : Injective f) {c : ℝ} (hc : 0 < c)
    {w : N} (W : SpatialCanonicalWitness g eps C1 C2 (f w)) (hW : W.capTubeHasNeckChart alpha)
    {R : ℝ} (hR : 2 * W.radius < R) (hcpt : IsCompact (riemannianClosedBallOf g (f w) R))
    (hsrc : riemannianClosedBallOf g (f w) R ⊆ range f)
    (hneck : ∀ n, W.alternative = SpatialCanonicalAlternative.neck n →
      ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, n.neck.map z ∈ range f)
    (hcap : ∀ c d, W.alternative = SpatialCanonicalAlternative.cap c d →
      ∀ i, ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, (c.chain.necks i).map z ∈ range f)
    (hchart : ∀ c d, W.alternative = SpatialCanonicalAlternative.cap c d → ∀ (v : M) (nk : SpatialNeck g alpha v),
      (∀ z, c.tubeMap z = nk.map z) →
        ∀ z ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹, nk.map z ∈ range f) :
    ∃ W' : SpatialCanonicalWitness (scaleMetric c hc (localPullMetric g f hf)) eps C1 C2 w,
      W'.capTubeHasNeckChart alpha :=
  ⟨((Geometry.Neck.SpatialCanonicalWitness.localPullOfInjective hf hinj W hR hcpt hsrc hneck hcap).scaleMetric c hc),
    (Geometry.Neck.SpatialCanonicalWitness.capTubeHasNeckChart.localPullOfInjective hf hinj hW hR hcpt hsrc hneck hcap hchart).scaleMetric c hc⟩

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory (mem_Icc_of_mem_window)

universe u

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace ObservedHistory

theorem mem_stageDomain_activeStage_of_le (H : ObservedHistory.{u}) (v : Icc (0 : ℝ) H.horizon)
    {v' : ℝ} (h1 : H.time (H.activeStage v) ≤ v') (h2 : v' ≤ v) :
    v' ∈ H.stageDomain (H.activeStage v) := by
  have hmem := H.activeStage_mem v
  generalize H.activeStage v = k at h1 hmem ⊢
  cases k using Fin.lastCases with
  | last =>
    simp only [stageDomain, Fin.lastCases_last] at hmem ⊢
    exact ⟨h1, h2.trans hmem.2⟩
  | cast i =>
    simp only [stageDomain, Fin.lastCases_castSucc] at hmem ⊢
    exact ⟨h1, h2.trans_lt hmem.2⟩

theorem abs_derivWithin_scalar_le_of_survivor_maps (H : ObservedHistory.{u})
    (t : Icc (0 : ℝ) H.horizon) {R θ q qD C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (hqD : q ≤ R * qD)
    {W : TopologicalSpace.Opens (H.stageAt t).Carrier}
    {h : ℝ → SmoothRiemannianMetric ThreeModel W}
    (a : Icc (0 : ℝ) H.horizon) (ha : (a : ℝ) = t - θ / R)
    (f : (j : H.StageInterval (H.activeStage a) (H.activeStage t)) → W →
      (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (hp : ∀ s ∈ Icc (-θ) 0, ∀ j : H.StageInterval (H.activeStage a) (H.activeStage t),
      (t : ℝ) + s / R ∈ H.stageDomain j.val →
        h s = scaleMetric R hR
          (localPullMetric (H.stageMetric j.val ((t : ℝ) + s / R)) (f j) (hf j)))
    (hstage : ∀ v : Icc (0 : ℝ) H.horizon, (v : ℝ) < t → H.time (H.activeStage v) < v →
      ∀ p : (H.stageAt v).Carrier, q < metricScalarAt (H.stageMetric (H.activeStage v) v) p →
        |derivWithin (fun v' => metricScalarAt (H.stageMetric (H.activeStage v) v') p)
          (Iic (v : ℝ)) v| ≤ C * metricScalarAt (H.stageMetric (H.activeStage v) v) p ^ 2)
    {s : ℝ} (hs : s ∈ Ioo (-θ) 0)
    (hreg : ∀ hv : (t : ℝ) + s / R ∈ Icc (0 : ℝ) H.horizon,
      H.time (H.activeStage ⟨_, hv⟩) < (t : ℝ) + s / R)
    (z : W) (hz : qD < metricScalarAt (h s) z) :
    |derivWithin (fun s' => metricScalarAt (h s') z) (Iic s) s| ≤
      C * metricScalarAt (h s) z ^ 2 := by
  have hvI := ObservedHistory.mem_Icc_of_mem_window hR ha
    (⟨hs.1.le, hs.2.le⟩ : s ∈ Icc (-θ) 0)
  let v : Icc (0 : ℝ) H.horizon := ⟨(t : ℝ) + s / R, a.2.1.trans hvI.1, hvI.2.trans t.2.2⟩
  have hav : a ≤ v := hvI.1
  have hvt : v ≤ t := hvI.2
  have hvt' : (v : ℝ) < t := by
    change (t : ℝ) + s / R < t
    calc (t : ℝ) + s / R < t + 0 :=
        add_lt_add_of_le_of_lt (le_refl (t : ℝ)) (div_neg_of_neg_of_pos hs.2 hR)
      _ = t := add_zero _
  have hreg' := hreg v.2
  let j : H.StageInterval (H.activeStage a) (H.activeStage t) :=
    ⟨H.activeStage v, H.activeStage_mono hav, H.activeStage_mono hvt⟩
  have hlow : H.time (H.activeStage v) - t < s / R := by
    change H.time (H.activeStage v) < (t : ℝ) + s / R at hreg'
    exact sub_lt_iff_lt_add.mpr (hreg'.trans_eq (add_comm _ _))
  have hlowR : (H.time (H.activeStage v) - t) * R < s := by
    rwa [lt_div_iff₀ hR] at hlow
  have hev : ∀ᶠ s' in 𝓝[Iic s] s, h s' = scaleMetric R hR
      (localPullMetric (H.stageMetric j.val ((t : ℝ) + s' / R)) (f j) (hf j)) := by
    filter_upwards [Ioc_mem_nhdsLE (max_lt hs.1 hlowR)] with s' hs'
    have h1 : -θ < s' := (le_max_left _ _).trans_lt hs'.1
    have h2 : (H.time (H.activeStage v) - t) * R < s' := (le_max_right _ _).trans_lt hs'.1
    refine hp s' ⟨h1.le, hs'.2.trans hs.2.le⟩ j
      (H.mem_stageDomain_activeStage_of_le v ?_ ?_)
    · have : H.time (H.activeStage v) - t < s' / R := by rwa [lt_div_iff₀ hR]
      calc H.time (H.activeStage v) ≤ s' / R + t := (sub_lt_iff_lt_add.mp this).le
        _ = (t : ℝ) + s' / R := add_comm _ _
    · change (t : ℝ) + s' / R ≤ (t : ℝ) + s / R
      exact add_le_add (le_refl (t : ℝ)) (div_le_div_of_nonneg_right hs'.2 hR.le)
  have hs0 := hp s ⟨hs.1.le, hs.2.le⟩ j (H.activeStage_mem v)
  have hRz : metricScalarAt (h s) z =
      R⁻¹ * metricScalarAt (H.stageMetric j.val ((t : ℝ) + s / R)) (f j z) := by
    rw [hs0, metricScalarAt_scaleMetric, metricScalarAt_localPull]
  have hqz : q < metricScalarAt (H.stageMetric (H.activeStage v) v) (f j z) := by
    have h1 : R * qD < R * metricScalarAt (h s) z := mul_lt_mul_of_pos_left hz hR
    rw [hRz, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at h1
    exact hqD.trans_lt h1
  exact DifferentialGeometry.Geometry.Curvature.abs_derivWithin_scalar_le_of_scaleMetric_localPullMetric (hf j) hR hC hev hs0 z
    (hstage v hvt' hreg' (f j z) hqz)

end ObservedHistory

namespace RetainedCoreHistory

variable (H : RetainedCoreHistory.{u})

theorem abs_derivWithin_stageMetric_scalar_le_of_derivative_bounds {Ctime : NNReal}
    {qcan : ℝ} {t : Icc (0 : ℝ) H.toHistory.horizon}
    (hslabs : H.EventSlabsDerivative Ctime qcan (H.toHistory.activeStage t))
    (hcurrent : ∀ j : Fin H.eventCount, j.castSucc = H.toHistory.activeStage t →
      (H.toHistory.event j).incoming.DerivativeBoundBefore Ctime qcan t)
    (hfinal : ∀ h : H.time (Fin.last H.eventCount) < H.horizon,
      H.toHistory.activeStage t = Fin.last H.eventCount →
      ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore Ctime qcan t)
    (v : Icc (0 : ℝ) H.toHistory.horizon) (hvt : (v : ℝ) < t)
    (hv : H.toHistory.time (H.toHistory.activeStage v) < v)
    (p : (H.toHistory.stageAt v).Carrier)
    (hq : qcan < metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage v) v) p) :
    |derivWithin (fun v' => metricScalarAt
        (H.toHistory.stageMetric (H.toHistory.activeStage v) v') p) (Iic (v : ℝ)) v| ≤
      Ctime * metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage v) v) p ^ 2 := by
  have hmono : H.toHistory.activeStage v ≤ H.toHistory.activeStage t :=
    H.toHistory.activeStage_mono (show (v : ℝ) ≤ t from hvt.le)
  have hmem := H.toHistory.activeStage_mem v
  change (H.toHistory.stage (H.toHistory.activeStage v)).Carrier at p
  generalize H.toHistory.activeStage v = k at hmono hv hmem p hq ⊢
  cases k using Fin.lastCases with
  | last =>
    have hlt : H.time (Fin.last H.eventCount) < H.horizon := hv.trans_le v.2.2
    have hkt : H.toHistory.activeStage t = Fin.last H.eventCount :=
      le_antisymm (Fin.le_last _) hmono
    have hval : ∀ v' : ℝ, metricScalarAt (H.toHistory.stageMetric (Fin.last H.eventCount) v') p =
        ((H.finalSlab hlt).restrictIncoming le_rfl hlt le_rfl).flow.scalar v' p := by
      intro v'
      rw [ObservedHistory.stageMetric_last_of_lt (h := hlt)]
      rfl
    simp only [hval] at hq ⊢
    exact hfinal hlt hkt p v ⟨hv, hvt⟩ hq
  | cast i =>
    have hnext : (v : ℝ) < H.time i.succ := by
      simp only [ObservedHistory.stageDomain, Fin.lastCases_castSucc] at hmem
      exact hmem.2
    have hval : ∀ v' : ℝ, metricScalarAt (H.toHistory.stageMetric i.castSucc v') p =
        (H.toHistory.event i).incoming.flow.scalar v' p := by
      intro v'
      rw [ObservedHistory.stageMetric_castSucc_apply]
      rfl
    simp only [hval] at hq ⊢
    rcases hmono.lt_or_eq with hlt | heq
    · exact hslabs i hlt p v ⟨hv, hnext⟩ hq
    · exact hcurrent i heq p v ⟨hv, hvt⟩ hq

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

end TracedRegionAncientLimitWitnessesSource
