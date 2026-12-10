module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Scalar
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.OrientedCylinderExclusion
public import DifferentialGeometry.Geometry.Curvature.Sections.IntrinsicLineNullPlane
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.StrongNeckModel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientCylinderBranch
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylinderScalarNormalization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KLimThreeDimensionalBounded.FixedKappaCompactness
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.DomainEmbedding
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ComparisonTimeJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedFlowSlices
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.StrongNeck
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.CrossTensorPullback
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.OpenTensorJets
public import DifferentialGeometry.Geometry.Neck.ModelWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.StrongNeckRecognition
public import DifferentialGeometry.Geometry.Metric.Cylinder.Line
public import DifferentialGeometry.Geometry.Metric.Cylinder.ShrinkingCylinderMetric
public import DifferentialGeometry.Geometry.Neck.SpatialNeckDetection

public section

section

set_option autoImplicit false
noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Manifold.Background
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "Cylinder" => SphereTwo × ℝ
local notation "CI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "gS" => roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)

universe u uE uH

section General
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) Neck.ancientTimeInterval)

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

private theorem ShrinkingCylinderCover.not_diagonalModel_of_intrinsic_line
    (C : ShrinkingCylinderCover F) {t : ℝ} (ht : t ≤ 0) (γ : ℝ → F.M)
    (hline : ∀ s u : ℝ, riemannianEDistOf (F.S.metric t) (γ s) (γ u) =
      ENNReal.ofReal |s - u|) : ¬ C.DiagonalModel := by
  intro hdiag
  have hdeck := (hdiag.2 DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalDiffeomorph.toHomeomorph).mpr (Or.inr rfl)
  have hscale : 0 < 2 * (C.extinctionTime - t) := by linarith [C.extinctionTime_pos]
  apply not_intrinsic_line_of_compact_cylinder_cover_reflection
    (scaleMetric (2 * (C.extinctionTime - t)) hscale gS) (F.S.metric t)
    C.projection C.projection_local C.projection_covering C.surjective ?_
    (fun x : SphereTwo => -x) ?_ γ hline
  · rintro ⟨x, s⟩ v w
    change TangentSpace (𝓡 2) x × ℝ at v w
    rcases v with ⟨v, a⟩
    rcases w with ⟨w, b⟩
    exact C.projection_metric t ht x s v w a b
  · intro p
    exact congrFun hdeck p

private theorem ancientKappa_cylinder_branch_of_intrinsic_line {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    {t₀ : ℝ} (ht₀ : t₀ ≤ 0) (γ : ℝ → F.M)
    (hline : ∀ s t : ℝ, riemannianEDistOf (F.S.metric t₀) (γ s) (γ t) =
      ENNReal.ofReal |s - t|) :
    ∃ C : ShrinkingCylinderCover F, C.TrivialModel ∨ C.AntipodalProductModel := by
  have hsec (x : F.M) : metricRm04At (F.S.metric t₀) x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := F.M) := by
    apply (metricRm04At_mem_tensor04SectionalNonnegativeCone_iff _ x).mpr
    intro v w
    have hh := hF.nonnegativeCurvatureOperator t₀ ht₀ x 1 (fun _ => 1) (fun _ => v) (fun _ => w)
    simpa only [Fin.sum_univ_one, one_mul, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04,
      metricRm04_apply, metricRm04StandardAt_apply, vec4] using hh
  let _ : ConnectedSpace F.M := hF.connected
  obtain ⟨v, w, hplane, hnull⟩ := exists_null_plane_of_nonnegative_sectional_intrinsic_line
    (F.S.metric t₀)
    ⟨Compactness.CheegerGromov.Pointed.MetricComplete.complete (F.atTime t₀) (hF.complete t₀ ht₀)⟩
    (by omega) hsec hline F.basepoint
  obtain ⟨C, htrivial | hantipodal | hdiag⟩ :=
    ancientKappa_null_plane_cylinder_branch F hF hdim t₀ ht₀ F.basepoint v w hplane hnull
  · exact ⟨C, Or.inl htrivial⟩
  · exact ⟨C, Or.inr hantipodal⟩
  · exact (C.not_diagonalModel_of_intrinsic_line F ht₀ γ hline hdiag).elim

end General

section Three

variable (F : PointedFlowData.{u, 0, 0} (I := ThreeModel) Neck.ancientTimeInterval)

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

private theorem ancientKappa_cylinder_of_intrinsic_line {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F)
    (horientable : Nonempty (TangentOrientationSection F.M))
    {t₀ : ℝ} (ht₀ : t₀ ≤ 0) (γ : ℝ → F.M)
    (hline : ∀ s t : ℝ, riemannianEDistOf (F.S.metric t₀) (γ s) (γ t) =
      ENNReal.ofReal |s - t|) :
    ∃ T : ℝ, 0 < T ∧ ∃ d : Cylinder ≃ₘ⟮CI, ThreeModel⟯ F.M,
      ∀ t : ℝ, t ≤ 0 → ∀ (y : SphereTwo) (s : ℝ)
        (v w : TangentSpace (𝓡 2) y) (a b : ℝ),
        (F.S.metric t).inner (d (y, s))
          (mfderiv CI ThreeModel d (y, s) (v, a))
          (mfderiv CI ThreeModel d (y, s) (w, b)) =
          (2 * (T - t)) * (gS).inner y v w + a * b := by
  obtain ⟨o⟩ := horientable
  obtain ⟨C, htrivial | hantipodal⟩ :=
    ancientKappa_cylinder_branch_of_intrinsic_line F hF (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]) ht₀ γ hline
  · obtain ⟨d, hd⟩ := htrivial.1
    refine ⟨C.extinctionTime, C.extinctionTime_pos, d, ?_⟩
    have heq : (d : Cylinder → F.M) = C.projection := funext hd
    rw [heq]
    exact C.projection_metric
  · exact (C.not_antipodalProductModel F o hantipodal).elim

end Three
end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end

end

section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Manifold.Background
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

variable {X : Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, 0, 0} (I := ThreeModel)}
  {F : PointedFlowData.{u, 0, 0} (I := ThreeModel) Neck.ancientTimeInterval}
  {subseq : ℕ → ℕ}

private theorem pointedAncientKappaLimit_normalized_cylinder_of_intrinsic_line
    (Phi : Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps X (F.atTime 0) subseq)
    (C : Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData Phi)
    (hcanonical : ∀ k, C.domain k = Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData Phi k)
    (horient : ∀ k, TangentOrientationSection (X.obj k).M)
    (hscalar : ∀ k, metricScalarAt (X.obj k).metric (X.obj k).basepoint = 1)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {t₀ : ℝ} (ht₀ : t₀ ≤ 0) (γ : ℝ → F.M)
    (hline : ∀ s t : ℝ, riemannianEDistOf (F.S.metric t₀) (γ s) (γ t) =
      ENNReal.ofReal |s - t|)
    : ∃ (yStar : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere)
      (e : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, ThreeModel⟯ F.M),
      e (yStar, 0) = F.basepoint ∧
      ∀ t : ℝ, ∀ ht : t ≤ 0,
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (F.S.metric t) e =
          Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num)) := by
  obtain ⟨A, htrivial | hantipodal⟩ :=
    ancientKappa_cylinder_branch_of_intrinsic_line F hF (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]) ht₀ γ hline
  · obtain ⟨d, hd⟩ := htrivial.1
    have hmetric : ∀ t : ℝ, t ≤ 0 → ∀ (y : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere) (s : ℝ)
        (v w : TangentSpace (𝓡 2) y) (a b : ℝ),
        (F.S.metric t).inner (d (y, s))
          (mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel ThreeModel d (y, s) (v, a))
          (mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel ThreeModel d (y, s) (w, b)) =
          (2 * (A.extinctionTime - t)) *
            (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y v w + a * b := by
      have heq : (d : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder → F.M) = A.projection := funext hd
      exact heq.symm ▸ A.projection_metric
    have hbase : metricScalarAt (F.S.metric 0) F.basepoint = 1 :=
      Compactness.CheegerGromov.Pointed.Convergence.pointedScalar_base_eq_of_metricCG_canonical_domains C hcanonical
        (fun k => hscalar (subseq k))
    obtain ⟨yStar, e, hmarked, _, hinner⟩ :=
      exists_marked_normalized_cylinder F.S.metric A.extinctionTime
        A.extinctionTime_pos d hmetric F.basepoint hbase
    refine ⟨yStar, e, hmarked, ?_⟩
    intro t ht
    apply SmoothRiemannianMetric.ext_inner
    rintro ⟨y, s⟩ v w
    change TangentSpace (𝓡 2) y × ℝ at v w
    rcases v with ⟨v, a⟩
    rcases w with ⟨w, b⟩
    exact (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner (F.S.metric t) e
      (y, s) (v, a) (w, b)).trans ((hinner t ht y s v w a b).trans
        (Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner t (ht.trans_lt (by norm_num)) y s v w a b).symm)
  · obtain ⟨d, _⟩ := hantipodal.1
    exact (Compactness.CheegerGromov.Pointed.pointedLimit_not_antipodalProduct_diffeomorph Phi horient ⟨d⟩).elim

theorem pointedAncientKappaLimit_eventually_spatialNeckWitness_of_intrinsic_line
    (Phi : Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps X (F.atTime 0) subseq)
    (C : Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData Phi)
    (hcanonical : ∀ k, C.domain k = Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData Phi k)
    (hcomplete : ∀ k, Compactness.CheegerGromov.Pointed.MetricComplete (X.obj k))
    (horient : ∀ k, TangentOrientationSection (X.obj k).M)
    (hscalar : ∀ k, metricScalarAt (X.obj k).metric (X.obj k).basepoint = 1)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {t₀ : ℝ} (ht₀ : t₀ ≤ 0) (γ : ℝ → F.M)
    (hline : ∀ s t : ℝ, riemannianEDistOf (F.S.metric t₀) (γ s) (γ t) =
      ENNReal.ofReal |s - t|)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ (yStar : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere)
      (e : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, ThreeModel⟯ F.M),
      e (yStar, 0) = F.basepoint ∧
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (F.S.metric 0) e = Metric.Cylinder.doubleSphereCylinderMetric ∧
      ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
        ∃ W : Neck.SpatialNeck.SpatialNeckWitness (X.obj (subseq k)).metric yStar
            (X.obj (subseq k)).basepoint epsilon,
          ∀ x : Neck.SpatialNeck.spatialNeckBuffer epsilon,
            W.embedding x = Phi.map k
              (e (Metric.Cylinder.cylinderAxialScale (Real.sqrt 2) (by positivity)
                (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder))) := by
  obtain ⟨yStar, e, hmarked, hmetric⟩ :=
    pointedAncientKappaLimit_normalized_cylinder_of_intrinsic_line Phi C hcanonical
      horient hscalar hF ht₀ γ hline
  have hpull := (hmetric 0 le_rfl).trans Metric.Cylinder.scalarOneShrinkingCylinderMetric_zero
  exact ⟨yStar, e, hmarked, hpull,
    DifferentialGeometry.Geometry.Neck.pointedCylinderLimit_eventually_spatialNeckWitness Phi C hcanonical
      (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]) hcomplete hscalar yStar e hmarked hpull epsilon hepsilon⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end

end

section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Manifold.Background
open CanonicalNeighborhood CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem exists_strongNeck_radius_near_almost_isometric_segment (kappa B : ℝ)
    (hB : 0 ≤ B)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hsmall : epsilon < 1 / 11) :
    ∃ A delta : ℝ, 0 < A ∧ 0 < delta ∧ delta < 1 ∧
      ∀ F : PointedFlowData.{u, 0, 0} (I := ThreeModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval,
        IsAncientKappaSolution kappa F → PointedFlowScalarAtBase F 1 →
        Nonempty (TangentOrientationSection F.M) →
        ∀ γ : ℝ → F.M,
          riemannianEDistOf (F.S.metric 0) F.basepoint (γ 0) ≤ ENNReal.ofReal B →
          (∀ s ∈ Icc (-A) A, ∀ t ∈ Icc (-A) A,
            ENNReal.ofReal ((1 - delta) * |s - t|) ≤
              riemannianEDistOf (F.S.metric 0) (γ s) (γ t) ∧
            riemannianEDistOf (F.S.metric 0) (γ s) (γ t) ≤
              ENNReal.ofReal ((1 + delta) * |s - t|)) →
          Nonempty (StrongNeck F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval epsilon F.basepoint 0) := by
  classical
  by_contra hnot
  push Not at hnot
  have hcounter (i : ℕ) := hnot ((i : ℝ) + 1) (1 / ((i : ℝ) + 2))
    (by positivity) (by positivity) (by
      apply (div_lt_one (by positivity : (0 : ℝ) < (i : ℝ) + 2)).mpr
      linarith [Nat.cast_nonneg (α := ℝ) i])
  choose F hF hbase horient γ hcenter hsegment hnone using hcounter
  let X : PointedFlowSeq.{u, 0, 0} (I := ThreeModel) :=
    { D := DifferentialGeometry.Geometry.Neck.ancientTimeInterval, term := F }
  obtain ⟨L, phi, hphi, Phi, hKL, hbaseL, hconv, hcmp, hL⟩ :=
    exists_fixed_kappa_compactness X rfl
      (fun i => ancientKappaThree_toKLim (F i) (hF i) (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])) hbase
  obtain ⟨C, hcanonical⟩ := hconv 0 le_rfl
  have hreference (k : ℕ) : (C.domain k).referenceMetric = (C.domain k).limitMetric := by
    rw [hcanonical]
    rfl
  have hr : Tendsto (fun k => (phi k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1
      (tendsto_natCast_atTop_atTop.comp hphi.tendsto_atTop)
  have hdelta : Tendsto (fun k => 1 / ((phi k : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (2 : ℝ)
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hphi.tendsto_atTop))
  obtain ⟨gamma, _, hline⟩ :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.exists_pointed_line_of_growing_almost_isometric_segments_with_bounded_centers C hreference
    (hL.complete 0 (by change (0 : ℝ) ≤ 0; exact le_rfl)) hL.connected (fun k => γ (phi k)) hB (fun k => hcenter (phi k))
    (fun k => (phi k : ℝ) + 1) hr (fun k => 1 / ((phi k : ℝ) + 2)) hdelta
    (fun k => hsegment (phi k))
  obtain ⟨yStar, e, hmarked, hmetric⟩ :=
    pointedAncientKappaLimit_normalized_cylinder_of_intrinsic_line
      (Phi.atTime (L := L) 0) C hcanonical
      (fun k => Classical.choice (horient k)) hbase hL le_rfl gamma hline
  have hnecks := pointedCylinderFlowLimit_eventually_strongNeckWitness Phi rfl hbase
    (hcmp (-1) 0 (by norm_num) le_rfl) yStar e hmarked hmetric epsilon hepsilon
    (by linarith)
  obtain ⟨k, W, _⟩ := hnecks.exists
  exact (hnone (phi k)).false (W.exists_strongNeck hsmall).choose

private theorem exists_strongNeck_radius_of_almost_isometric_segment (kappa : ℝ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hsmall : epsilon < 1 / 11) :
    ∃ A delta : ℝ, 0 < A ∧ 0 < delta ∧ delta < 1 ∧
      ∀ F : PointedFlowData.{u, 0, 0} (I := ThreeModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval,
        IsAncientKappaSolution kappa F → PointedFlowScalarAtBase F 1 →
        Nonempty (TangentOrientationSection F.M) →
        ∀ γ : ℝ → F.M, γ 0 = F.basepoint →
          (∀ s ∈ Icc (-A) A, ∀ t ∈ Icc (-A) A,
            ENNReal.ofReal ((1 - delta) * |s - t|) ≤
              riemannianEDistOf (F.S.metric 0) (γ s) (γ t) ∧
            riemannianEDistOf (F.S.metric 0) (γ s) (γ t) ≤
              ENNReal.ofReal ((1 + delta) * |s - t|)) →
          Nonempty (StrongNeck F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval epsilon F.basepoint 0) := by
  obtain ⟨A, delta, hA, hdelta, hdelta_one, hneck⟩ :=
    exists_strongNeck_radius_near_almost_isometric_segment.{u}
      kappa 0 le_rfl hepsilon hsmall
  refine ⟨A, delta, hA, hdelta, hdelta_one, ?_⟩
  intro F hF hbase horient γ hcenter hsegment
  apply hneck F hF hbase horient γ _ hsegment
  rw [hcenter, riemannianEDistOf_self]
  exact bot_le

private theorem exists_strongNeck_radius_of_minimizing_segment (kappa : ℝ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hsmall : epsilon < 1 / 11) :
    ∃ A : ℝ, 0 < A ∧
      ∀ F : PointedFlowData.{u, 0, 0} (I := ThreeModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval,
        IsAncientKappaSolution kappa F → PointedFlowScalarAtBase F 1 →
        Nonempty (TangentOrientationSection F.M) →
        ∀ γ : ℝ → F.M, γ 0 = F.basepoint →
          (∀ s ∈ Icc (-A) A, ∀ t ∈ Icc (-A) A,
            riemannianEDistOf (F.S.metric 0) (γ s) (γ t) = ENNReal.ofReal |s - t|) →
          Nonempty (StrongNeck F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval epsilon F.basepoint 0) := by
  obtain ⟨A, delta, hA, hdelta, _, hneck⟩ :=
    exists_strongNeck_radius_of_almost_isometric_segment.{u} kappa hepsilon hsmall
  refine ⟨A, hA, ?_⟩
  intro F hF hbase horient γ hcenter hsegment
  apply hneck F hF hbase horient γ hcenter
  intro s hs t ht
  rw [hsegment s hs t ht]
  constructor
  · apply ENNReal.ofReal_le_ofReal
    nlinarith [abs_nonneg (s - t)]
  · apply ENNReal.ofReal_le_ofReal
    nlinarith [abs_nonneg (s - t)]

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end

end
