module

public import DifferentialGeometry.Geometry.Comparison.Toponogov.RemoteTriangleDistortion
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MinimizingArms
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointArmBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.InverseSpatialNeckTransfer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NormalizedSourceRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RecenteredScalarBoundReduction
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.SectionalLowerBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SlabRicciCoefficientLimit

public section

section

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Topology.Homotopy.LoopModel
open KappaSolutions

universe u
attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_spatialNeck_of_backwardExtension_comparisonAngle
    (kappa : ℝ) {alpha : ℝ} (ha : 0 < alpha) (hsmall : alpha < 1 / 32) :
    ∃ epsStar R : ℝ, 0 < epsStar ∧ 0 < R ∧
      ∀ {eps sigma : ℝ} {Phi : ℝ → ℝ}, eps ≤ epsStar →
        ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
          (J : Analysis.TimeInterval.RealTimeInterval) (B : BackwardExtension L J),
          ∀ s ∈ J.carrier, ∀ y p z : L.space.M,
            4 < B.solution.scalar s y →
            R < Real.sqrt (B.solution.scalar s y) * Neck.metricDistance (B.solution.metric s) y p →
            R < Real.sqrt (B.solution.scalar s y) * Neck.metricDistance (B.solution.metric s) y z →
            Real.pi / 3 ≤ comparisonAngle (Neck.metricDistance (B.solution.metric s) y p)
              (Neck.metricDistance (B.solution.metric s) y z)
              (Neck.metricDistance (B.solution.metric s) p z) →
            Nonempty (Neck.SpatialNeck (B.solution.metric s) (2 * alpha) y) := by
  let beta := Neck.neckModelTolerance alpha / 2
  have hb : 0 < beta := half_pos (Neck.neckModelTolerance_pos ha)
  have hbsmall : beta < 1 / 44 := by
    have htol := Neck.neckModelTolerance_le alpha
    dsimp only [beta]
    linarith
  obtain ⟨Lmin, Lmax, epsStar, C, hLmin, hLmax, hepsStar, _hepsSmall, _hC, hneck⟩ :=
    exists_good_point_neck_arm_bounds.{u} kappa hb hbsmall
      (by positivity : 0 < Real.pi / 6)
  refine ⟨epsStar, Lmax, hepsStar, hLmin.trans hLmax, ?_⟩
  intro eps sigma pinching heps X L J B s hs y p z hq hlongp hlongz hang
  let _ : ConnectedSpace L.space.M := L.connected
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel :=
    { L.space with metric := B.solution.metric s }
  let f := L.subseq ∘ B.subseq
  let F := X.toFlowSequence.sliceMaps (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps L.maps B.subseq B.strictMono)
    B.solution.metric s
  obtain ⟨Ct, hcanonical⟩ := B.convergence.exists_canonical_metric_convergence hs
  have hcomplete : MetricComplete P := B.complete s hs
  have href : ∀ i, (Ct.domain i).referenceMetric = (Ct.domain i).limitMetric := by
    intro i
    rw [hcanonical i]
    exact canonicalSourceData_referenceMetric_eq_limitMetric F i
  have hsec : HasNonnegativeSectionalCurvature P.metric :=
    DifferentialGeometry.Geometry.Curvature.DimensionThree.sectionalCurvature_nonneg_of_secLower_zero P.metric (B.nonnegative s hs)
  let q := B.solution.scalar s y
  have hqpos : 0 < q := by dsimp [q]; linarith
  let m := (Lmin + Lmax) / 2
  have hmlo : Lmin < m := by dsimp [m]; linarith
  have hmhi : m < Lmax := by dsimp [m]; linarith
  have hmpos : 0 < m := hLmin.trans hmlo
  let r := m / Real.sqrt q
  have hr : 0 < r := div_pos hmpos (Real.sqrt_pos.mpr hqpos)
  have hrp : r < Neck.metricDistance P.metric y p := by
    apply (div_lt_iff₀ (Real.sqrt_pos.mpr hqpos)).mpr
    rw [mul_comm]
    exact hmhi.trans hlongp
  have hrz : r < Neck.metricDistance P.metric y z := by
    apply (div_lt_iff₀ (Real.sqrt_pos.mpr hqpos)).mpr
    rw [mul_comm]
    exact hmhi.trans hlongz
  have hangle : Real.pi / 6 < comparisonAngle (Neck.metricDistance P.metric y p)
      (Neck.metricDistance P.metric y z) (Neck.metricDistance P.metric p z) :=
    (by nlinarith [Real.pi_pos] : Real.pi / 6 < Real.pi / 3).trans_le hang
  have htime := eventually_mem_backwardWindow B hs
  have hsource : ∀ᶠ i in atTop,
      MetricComplete ((X.toFlowSequence.atTime s).obj (f i)) := by
    filter_upwards [htime] with i hi
    apply X.complete (f i) s
    rw [X.carrier_eq]
    exact ⟨by have hleft : -(X.depth (f i) / 2) ≤ s := hi.1
              linarith [hleft, X.depth_pos (f i)], hi.2⟩
  have harms := Convergence.eventually_exists_minimizingArms_comparisonAngle_lt Ct href hcomplete
    hsec hsource (fun i => X.connected (f i)) y p z hr hrp hrz hangle
  have hscalar : Tendsto (fun i => (X.term (f i)).S.scalar s (F.map i y)) atTop (𝓝 q) :=
    Convergence.pointedScalar_tendsto_of_metricCG_canonical_domains Ct hcanonical y
  have hhigh : ∀ᶠ i in atTop, 2 < (X.term (f i)).S.scalar s (F.map i y) :=
    hscalar.eventually (Ioi_mem_nhds (by dsimp [q]; linarith))
  have hnormalize : Real.sqrt q * r = m := by
    dsimp only [r]
    rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hqpos).ne']
  have hnormalized : Tendsto (fun i => Real.sqrt ((X.term (f i)).S.scalar s (F.map i y)) * r)
      atTop (𝓝 m) := by
    rw [← hnormalize]
    exact hscalar.sqrt.mul_const r
  have hsamples : ∀ᶠ i in atTop,
      Real.sqrt ((X.term (f i)).S.scalar s (F.map i y)) * r ∈ Icc Lmin Lmax :=
    (hnormalized.eventually (Ioo_mem_nhds hmlo hmhi)).mono fun _ hi => ⟨hi.1.le, hi.2.le⟩
  obtain ⟨rho, hrho, hcapture⟩ := F.exists_eventually_image_compact_subset_ball Ct href
    hcomplete (K := {y}) isCompact_singleton
  have hinverse := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.eventually_spatialNeck_inverse_transport_of_mem_closedBall Ct hcanonical
    hcomplete ha hsmall rho hrho.le
  obtain ⟨i, htimei, hhighi, hsamplei, harmi, hcapturei, hinversei⟩ :=
    (htime.and (hhigh.and (hsamples.and (harms.and (hcapture.and hinverse))))).exists
  have htimegood : s ∈ Icc (-X.depth (f i)) 0 :=
    ⟨by have hleft : -(X.depth (f i) / 2) ≤ s := htimei.1
        linarith [hleft, X.depth_pos (f i)], htimei.2⟩
  obtain ⟨W, _orient, _horient⟩ := X.higher_good (f i) s htimegood (F.map i y) hhighi.le
  have hregular := X.regular_window_of_higher_good (f i) htimegood hhighi.le W
  obtain ⟨a, b, _ha, _hb, _hap, _hbz, hra, hrb, hab⟩ := harmi
  obtain ⟨neck, _path, _intersection, _tailA, _tailB, _diam⟩ :=
    hneck (X.interval (f i)) (X.term (f i)) (X.orientation (f i)) eps (F.map i y) s W
      heps hregular a b r r ⟨hr, hra.le⟩ ⟨hr, hrb.le⟩ hsamplei hsamplei hab.le
  have htol : 2 * beta = Neck.neckModelTolerance alpha := by dsimp only [beta]; ring
  have nk : Neck.SpatialNeck ((X.term (f i)).S.metric s) (Neck.neckModelTolerance alpha)
      (F.map i y) := htol ▸ neck.toSpatialNeck
  obtain ⟨result, _hmap⟩ := hinversei y (hcapturei.1 (mem_singleton y))
    (hcapturei.2 ⟨y, mem_singleton y, rfl⟩) (by change 2 ≤ B.solution.scalar s y; linarith) nk
  exact ⟨result⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end

open DifferentialGeometry.Topology.Homotopy.LoopModel

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Comparison.Toponogov

universe u
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_far_spatialNeck_of_backwardExtension
    (kappa : ℝ) {alpha : ℝ} (ha : 0 < alpha) (hsmall : alpha < 1 / 32) :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ {eps sigma : ℝ} {Phi : ℝ → ℝ}, eps ≤ epsStar →
        ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X),
          ¬ CompactSpace L.space.M → ∀ (D : ℝ), 0 ≤ D → ∀ p : L.space.M,
          ∃ D0 : ℝ, 0 < D0 ∧ ∀ (J : Analysis.TimeInterval.RealTimeInterval) (B : BackwardExtension L J),
            ∀ s ∈ J.carrier,
              (∀ x z : L.space.M, |Neck.metricDistance (B.solution.metric s) x z -
                Neck.metricDistance L.space.metric x z| ≤ D) →
              ∀ y : L.space.M, D0 < Neck.metricDistance L.space.metric p y →
                4 < B.solution.scalar s y →
                Nonempty (Neck.SpatialNeck (B.solution.metric s) (2 * alpha) y) := by
  obtain ⟨epsStar, R, hepsStar, hR, hneck⟩ :=
    exists_spatialNeck_of_backwardExtension_comparisonAngle.{u} kappa ha hsmall
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps sigma pinching heps X L hnoncompact D hD p
  let _ : ConnectedSpace L.space.M := L.connected
  have hcomplete0 : RiemannianMetricComplete L.space.metric := ⟨L.complete.complete⟩
  have hsec0 : SectionalBoundedBelow L.space.metric 0 := by
    intro x v w
    have hvec : (fun i => ![v, w, w, v] i) = vec4 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) v w w v := by
      funext i
      fin_cases i <;> simp [vec4]
    simpa only [metricRm04StandardAt_apply, hvec] using L.nonnegative x (mem_univ x) v w
  obtain ⟨R0, hR0, htri⟩ := exists_remote_triangle_of_additive_distortion
    L.space.metric hnoncompact hcomplete0 hsec0 p hD
  refine ⟨max R0 (2 * R) + 1, by positivity, ?_⟩
  intro J B s hs hdist y hy hq
  have hyR0 : R0 < Neck.metricDistance L.space.metric p y := by
    have hh := le_max_left R0 (2 * R)
    linarith
  have hyR : 2 * R < Neck.metricDistance L.space.metric p y := by
    have hh := le_max_right R0 (2 * R)
    linarith
  obtain ⟨z, _hfar, hpy, hyz, hangle⟩ := htri (B.solution.metric s) hdist y hyR0
  have hroot : 1 ≤ Real.sqrt (B.solution.scalar s y) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hpnonneg : 0 ≤ Neck.metricDistance (B.solution.metric s) y p := ENNReal.toReal_nonneg
  have hznonneg : 0 ≤ Neck.metricDistance (B.solution.metric s) y z := ENNReal.toReal_nonneg
  have hlongp : R < Real.sqrt (B.solution.scalar s y) *
      Neck.metricDistance (B.solution.metric s) y p := by
    have hmul := mul_le_mul_of_nonneg_right hroot hpnonneg
    change Neck.metricDistance L.space.metric p y / 2 < Neck.metricDistance (B.solution.metric s) y p at hpy
    nlinarith
  have hlongz : R < Real.sqrt (B.solution.scalar s y) *
      Neck.metricDistance (B.solution.metric s) y z := by
    have hmul := mul_le_mul_of_nonneg_right hroot hznonneg
    change Neck.metricDistance L.space.metric p y / 2 < Neck.metricDistance (B.solution.metric s) y z at hyz
    nlinarith
  exact hneck heps X L J B s hs y p z hq hlongp hlongz hangle

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
