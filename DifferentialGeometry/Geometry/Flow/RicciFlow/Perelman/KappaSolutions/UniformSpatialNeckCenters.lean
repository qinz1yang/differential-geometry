module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.CompactScalarBounds
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.OrientedCylinderExclusion
public import DifferentialGeometry.Geometry.Comparison.Soul.PositiveEuclidean
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialNeckLocalTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialNeckWitnessConversion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientKappaFixedCompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AscrFlowCompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AscrLimitGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ShrinkingCylinderNecks
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalNormalizedNeck
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

section x_descaf_design_111_16

set_option autoImplicit false
noncomputable section
open Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem ancient_kappa_three_exists_escaping_spatial_neck_centers_of_diffeomorph_euclidean
    (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F)
    (he : Nonempty (F.M ≃ₘ⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, 𝓡 3⟯ ThreeSpace)) (p : F.M)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ (mark : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere) (centers : ℕ → F.M),
      (∀ i, Nonempty (Neck.SpatialNeck.SpatialNeckWitness (F.S.metric 0) mark (centers i) epsilon)) ∧
      Tendsto (fun i => (riemannianEDistOf (F.S.metric 0) p (centers i)).toReal)
        atTop atTop ∧
      Tendsto (fun i => Real.sqrt (F.S.scalar 0 (centers i)) *
        (riemannianEDistOf (F.S.metric 0) p (centers i)).toReal) atTop atTop := by
  have hnoncompact : NoncompactSpace F.M := by
    obtain ⟨e⟩ := he
    exact e.symm.toHomeomorph.isClosedEmbedding.noncompactSpace
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  let hK := ancientKappaThree_toKLim F hF hdim
  obtain ⟨x, r, eps, hQ, hr, heps, hanti, hepsLimit, hdisjoint,
      hescape, hQr, hratio, hexpand, hscaled, hlarge, hlocal,
      hterms, hbase, hcurvature, L, phi, hphi, Phi, hconnected, hcomplete, hconv⟩ :=
    ancientKappaThree_exists_ascr_ancient_limit F hF hdim hnoncompact p
  have hlocal4 (i : ℕ) (z : F.M)
      (hz : (riemannianEDistOf (F.S.metric 0) z (x i)).toReal < r i) :
      F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i) :=
    (hlocal i z hz).trans
      (mul_le_mul_of_nonneg_right (by linarith [(heps i).2]) (hQ i).le)
  have hcanonical : ∀ t ≤ (0 : ℝ),
      ∃ C : Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData
          (Phi.atTime (X := terminalCurvatureNormalizedFlowSeq F hK x hQ)
            (L := L) (phi := phi) t),
        ∀ k, C.domain k = Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
          (Phi.atTime (X := terminalCurvatureNormalizedFlowSeq F hK x hQ)
            (L := L) (phi := phi) t) k := by
    intro t ht
    obtain ⟨C, hC, hreference⟩ := hconv t ht
    exact ⟨C, hC⟩
  obtain ⟨hL, hLbase, hLscalar, hLrm⟩ :=
    terminalCurvatureNormalizedFlowSeq_ancient_limit_geometry F hF hK hdim
      x r hQ hlocal4 hexpand L phi hphi Phi hconnected hcomplete hcanonical
  obtain ⟨C0, hC0⟩ := hcanonical 0 le_rfl
  obtain ⟨mark, cylinder, hmarked, hmetric, hnecks⟩ :=
    terminalCurvatureNormalizedFlowSeq_limit_eventually_spatialNeckWitness
      F L hK hL hdim p x hQ hescape hscaled hphi
      (Phi.atTime (X := terminalCurvatureNormalizedFlowSeq F hK x hQ)
        (L := L) (phi := phi) 0) C0 hC0 he
  obtain ⟨N, hN⟩ := hnecks epsilon hepsilon
  let tail : ℕ → ℕ := fun i => N + i
  have htail : StrictMono tail := fun i j hij => Nat.add_lt_add_left hij N
  refine ⟨mark, fun i => x (phi (tail i)), ?_,
    hescape.comp (hphi.tendsto_atTop.comp htail.tendsto_atTop),
    hscaled.comp (hphi.tendsto_atTop.comp htail.tendsto_atTop)⟩
  intro i
  obtain ⟨W, hW⟩ := hN (tail i) (Nat.le_add_right N i)
  exact ⟨W⟩

attribute [local instance] PointedFlowData.t2TangentBundle

open scoped _root_.Bundle

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem ancient_kappa_three_exists_escaping_spatial_neck_centers_of_positive_sectional
    (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (hnoncompact : NoncompactSpace F.M)
    (hsec : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (F.S.metric 0))
    (p : F.M) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ (mark : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere) (centers : ℕ → F.M),
      (∀ i, Nonempty (Neck.SpatialNeck.SpatialNeckWitness (F.S.metric 0) mark (centers i) epsilon)) ∧
      Tendsto (fun i => (riemannianEDistOf (F.S.metric 0) p (centers i)).toReal)
        atTop atTop ∧
      Tendsto (fun i => Real.sqrt (F.S.scalar 0 (centers i)) *
        (riemannianEDistOf (F.S.metric 0) p (centers i)).toReal) atTop atTop := by
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let _ : ConnectedSpace F.M := hF.connected
  let _ : NoncompactSpace F.M := hnoncompact
  let g := F.S.metric 0
  have hcomplete : RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g := ⟨hF.complete 0 (by simp)⟩
  let _ : TopologicalSpace.MetrizableSpace F.M := Manifold.metrizableSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F.M
  let _ : T3Space F.M := inferInstance
  let _ : Bundle.RiemannianBundle (fun z : F.M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle ThreeSpace (fun z : F.M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro z v w; rfl⟩⟩
  let _ : EMetricSpace F.M := EMetricSpace.ofRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F.M
  let _ : CompleteSpace F.M := hcomplete.complete
  have hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g :=
    fun z v => DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g z v
  let _ : MetricSpace F.M := DifferentialGeometry.Geometry.Comparison.HopfRinow.riemMetricSpace
    (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := F.M)
  let _ : IsRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F.M := ⟨fun z w => by
    rw [edist_dist, DifferentialGeometry.Geometry.Comparison.HopfRinow.riemMetric_dist_eq
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)]
    exact ENNReal.ofReal_toReal
      (DifferentialGeometry.Geometry.Exponential.riemannianEDist_ne_top
        (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) z w)⟩
  obtain ⟨soul, e, hsoul⟩ :=
    DifferentialGeometry.Geometry.Comparison.Soul.exists_diffeomorph_euclidean_three_of_positiveSectionalCurvature
      g hEnorm hsec (by simp [ThreeSpace])
  exact ancient_kappa_three_exists_escaping_spatial_neck_centers_of_diffeomorph_euclidean
    F hF ⟨e⟩ p hepsilon

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end
end x_descaf_design_111_16

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem exists_spatial_neck_of_noncompact_ancient_oriented_pointed_limit
    {X : Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
    (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (hbase : PointedFlowScalarAtBase F 1)
    (hnoncompact : NoncompactSpace F.M) {subseq : ℕ → ℕ}
    (Phi : Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps X (F.atTime 0) subseq)
    (orient : ∀ i, DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection (X.obj i).M)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hsmall : epsilon < 1 / 11) :
    ∃ p : F.M, Nonempty (Neck.SpatialNeck (F.S.metric 0) epsilon p) := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  rcases (xor_iff_or_and_not_and _ _).mp
      (ancientKappa_three_dimensional_split_branch F hF hdim) with ⟨hbranch, _⟩
  rcases hbranch with hpositive | ⟨C, hmodel⟩
  · have hsec : HasPositiveSectionalCurvature (F.S.metric 0) :=
      (Compactness.hasPositiveSectionalCurvature_iff_forall_curvatureOperatorPositiveAt
        (F.S.metric 0) hdim).mpr (hpositive 0 le_rfl)
    obtain ⟨mark, centers, necks, _, _⟩ :=
      ancient_kappa_three_exists_escaping_spatial_neck_centers_of_positive_sectional
        F hF hnoncompact hsec F.basepoint hepsilon
    obtain ⟨W⟩ := necks 0
    obtain ⟨nk, _⟩ := W.exists_spatialNeck hepsilon hsmall le_rfl
    exact ⟨centers 0, ⟨nk⟩⟩
  · rcases hmodel with htrivial | hantipodal | hdiagonal
    · obtain ⟨mark, d, hmarked, hmetric, hnecks⟩ :=
        exists_strongNeck_of_shrinkingCylinderCover_trivialModel F C htrivial hbase
      obtain ⟨nk, _, _⟩ := hnecks epsilon hepsilon hsmall
      exact ⟨F.basepoint, ⟨nk.toSpatialNeck⟩⟩
    · obtain ⟨d, hd⟩ := hantipodal.1
      exact (Compactness.CheegerGromov.Pointed.pointedLimit_not_antipodalProduct_diffeomorph Phi orient ⟨d⟩).elim
    · exact exists_spatialNeck_of_shrinkingCylinderCover_diagonalModel
        F C hdiagonal hbase hepsilon hsmall

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem exists_comparable_spatial_neck_centers_of_noncompact_ancient_oriented_pointed_limit
    {X : Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
    (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (hbase : PointedFlowScalarAtBase F 1)
    (hnoncompact : NoncompactSpace F.M)
    {subseq : ℕ → ℕ}
    (Phi : Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps X (F.atTime 0) subseq)
    (C : Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData Phi)
    (hcanonical : ∀ i, C.domain i = Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData Phi i)
    (orient : ∀ i, DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection (X.obj i).M)
    {alpha : ℝ} (ha : 0 < alpha) (hsmall : alpha < 1 / 32) :
    ∃ (p : F.M) (r c B : ℝ), 0 < r ∧ 0 < c ∧ 0 < B ∧
      ∀ᶠ i in atTop,
        Phi.map i p ∈ riemannianClosedBallOf (X.obj (subseq i)).metric
          (X.obj (subseq i)).basepoint r ∧
        c ≤ metricScalarAt (X.obj (subseq i)).metric (Phi.map i p) ∧
        metricScalarAt (X.obj (subseq i)).metric (Phi.map i p) ≤ B ∧
        Nonempty (Neck.SpatialNeck (X.obj (subseq i)).metric (2 * alpha) (Phi.map i p)) := by
  have htol : Neck.neckModelTolerance alpha < 1 / 11 :=
    (Neck.neckModelTolerance_le alpha).trans_lt (by linarith)
  obtain ⟨p, ⟨nk⟩⟩ := exists_spatial_neck_of_noncompact_ancient_oriented_pointed_limit
    F hF hbase hnoncompact Phi orient (Neck.neckModelTolerance_pos ha) htol
  let _ : PreconnectedSpace (F.atTime 0).M := hF.connected.toPreconnectedSpace
  have hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete (F.atTime 0) := hF.complete 0 (by simp)
  have href : ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric := by
    intro i
    rw [hcanonical i]
    exact Compactness.CheegerGromov.Pointed.canonicalSourceData_referenceMetric_eq_limitMetric Phi i
  obtain ⟨r, hr, hcapture⟩ := Phi.exists_eventually_image_compact_subset_ball
    C href hcomplete (K := {p}) isCompact_singleton
  let q := metricScalarAt (F.S.metric 0) p
  have hq : 0 < q := nk.Q_pos
  have hscalar := Compactness.CheegerGromov.Pointed.Convergence.pointedScalar_tendsto_of_metricCG_canonical_domains C hcanonical p
  have hlow : ∀ᶠ i in atTop, q / 2 < metricScalarAt (X.obj (subseq i)).metric (Phi.map i p) :=
    hscalar.eventually (Ioi_mem_nhds (by change q / 2 < q; linarith))
  have hhigh : ∀ᶠ i in atTop, metricScalarAt (X.obj (subseq i)).metric (Phi.map i p) < 2 * q :=
    hscalar.eventually (Iio_mem_nhds (by change q < 2 * q; linarith))
  refine ⟨p, r, q / 2, 2 * q, hr, by positivity, by positivity, ?_⟩
  filter_upwards [hcapture, hlow, hhigh,
    nk.eventually_transport_of_metric_convergence C hcanonical ha hsmall]
    with i hc hl hh hn
  exact ⟨hc.2 ⟨p, mem_singleton p, rfl⟩, hl.le, hh.le, ⟨hn.choose⟩⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem exists_uniform_compact_or_spatial_neck_of_oriented_ancient_kappa
    (kappa : ℝ) {alpha : ℝ} (ha : 0 < alpha) (hsmall : alpha < 1 / 32) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval,
        IsAncientKappaSolution kappa F → PointedFlowScalarAtBase F 1 →
        DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection F.M →
        (CompactSpace F.M ∧ ∀ p : F.M,
          p ∈ riemannianClosedBallOf (F.S.metric 0) F.basepoint r ∧
          C⁻¹ ≤ F.S.scalar 0 p ∧ F.S.scalar 0 p ≤ C) ∨
        ∃ p : F.M,
          p ∈ riemannianClosedBallOf (F.S.metric 0) F.basepoint r ∧
          C⁻¹ ≤ F.S.scalar 0 p ∧ F.S.scalar 0 p ≤ C ∧
          Nonempty (Neck.SpatialNeck (F.S.metric 0) (2 * alpha) p) := by
  let Good (r C : ℝ) (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval) : Prop :=
    (CompactSpace F.M ∧ ∀ p : F.M,
      p ∈ riemannianClosedBallOf (F.S.metric 0) F.basepoint r ∧
      C⁻¹ ≤ F.S.scalar 0 p ∧ F.S.scalar 0 p ≤ C) ∨
    ∃ p : F.M,
      p ∈ riemannianClosedBallOf (F.S.metric 0) F.basepoint r ∧
      C⁻¹ ≤ F.S.scalar 0 p ∧ F.S.scalar 0 p ≤ C ∧
      Nonempty (Neck.SpatialNeck (F.S.metric 0) (2 * alpha) p)
  change ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∀ F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval,
      IsAncientKappaSolution kappa F → PointedFlowScalarAtBase F 1 →
      DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection F.M → Good r C F
  classical
  by_contra hnone
  have hbad (n : ℕ) : ∃ F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval,
      ∃ o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection F.M,
      IsAncientKappaSolution kappa F ∧ PointedFlowScalarAtBase F 1 ∧
      ¬ Good ((n : ℝ) + 1) ((n : ℝ) + 1) F := by
    by_contra hno
    apply hnone
    refine ⟨(n : ℝ) + 1, (n : ℝ) + 1, by positivity, by positivity, ?_⟩
    intro F hF hbase o
    by_contra hfailure
    exact hno ⟨F, o, hF, hbase, hfailure⟩
  choose X orient hX hbase hbad using hbad
  obtain ⟨L, phi, hphi, Phi, hL, hLbase, hKL, hconv, hcmp⟩ :=
    exists_ancientKappa_fixed_kappa_compactness X hX hbase
  let F := Phi.atTime (X := ancientPointedFlowSeq X) (L := L) 0
  obtain ⟨C0, hC0⟩ := hconv 0 le_rfl
  have hthreshold : Tendsto (fun i => (phi i : ℝ) + 1) atTop atTop :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).comp hphi.tendsto_atTop
  by_cases hcompact : CompactSpace L.M
  · let _ : PreconnectedSpace (L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0).M := hL.connected.toPreconnectedSpace
    have hcompact0 : CompactSpace (L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0).M := hcompact
    let _ : CompactSpace (L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0).M := hcompact0
    obtain ⟨r, c, B, hr, hc, hB, hmodels⟩ :=
      Compactness.CheegerGromov.Pointed.Convergence.exists_eventually_scalar_bounds_and_bounded_radius_of_compact_positive_limit
        (L := L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0) F C0 hC0
        (fun i => (hX (phi i)).connected.toPreconnectedSpace)
        (fun p => ancientKappa_scalar_pos L hL le_rfl p)
    have hlarge : ∀ᶠ i in atTop, max r (max B c⁻¹) ≤ (phi i : ℝ) + 1 :=
      hthreshold.eventually (eventually_ge_atTop _)
    obtain ⟨i, hi, hlargei⟩ := (hmodels.and hlarge).exists
    have hinv : ((phi i : ℝ) + 1)⁻¹ ≤ c := by
      have hle : c⁻¹ ≤ (phi i : ℝ) + 1 := (le_max_right B c⁻¹).trans
        ((le_max_right r (max B c⁻¹)).trans hlargei)
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hc) hle
    apply hbad (phi i)
    refine Or.inl ⟨hi.1, ?_⟩
    intro p
    exact ⟨riemannianClosedBallOf_mono _ _ ((le_max_left _ _).trans hlargei) (hi.2 p).1,
      hinv.trans (hi.2 p).2.1, (hi.2 p).2.2.trans ((le_max_left B c⁻¹).trans
        ((le_max_right r (max B c⁻¹)).trans hlargei))⟩
  · have hnoncompact : NoncompactSpace L.M := ⟨fun h => hcompact ⟨h⟩⟩
    obtain ⟨p, r, c, B, hr, hc, hB, hcenters⟩ :=
      exists_comparable_spatial_neck_centers_of_noncompact_ancient_oriented_pointed_limit
        L hL hLbase hnoncompact F C0 hC0 orient ha hsmall
    have hlarge : ∀ᶠ i in atTop, max r (max B c⁻¹) ≤ (phi i : ℝ) + 1 :=
      hthreshold.eventually (eventually_ge_atTop _)
    obtain ⟨i, hi, hlargei⟩ := (hcenters.and hlarge).exists
    have hinv : ((phi i : ℝ) + 1)⁻¹ ≤ c := by
      have hle : c⁻¹ ≤ (phi i : ℝ) + 1 := (le_max_right B c⁻¹).trans
        ((le_max_right r (max B c⁻¹)).trans hlargei)
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hc) hle
    apply hbad (phi i)
    refine Or.inr ⟨F.map i p, ?_, hinv.trans hi.2.1, ?_, hi.2.2.2⟩
    · exact riemannianClosedBallOf_mono _ _ ((le_max_left _ _).trans hlargei) hi.1
    · exact hi.2.2.1.trans ((le_max_left B c⁻¹).trans
        ((le_max_right r (max B c⁻¹)).trans hlargei))

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
