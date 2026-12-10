module

public import DifferentialGeometry.Geometry.Metric.Cylinder.CylinderModelEvolution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ShrinkerMassClassification
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.CylinderQuotientDiffeomorph
public import DifferentialGeometry.Geometry.Comparison.Volume.Cylinder
public import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.NoncompactLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardSliceSequence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.NoncompactShrinkerCover

@[expose] public section

open scoped EuclideanSpace

section
set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (L : PointedRiemannianManifold.{u, uE, uH} I)

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

private theorem cylinder_antipodal_scalar_one (x : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderAntipodalQuotient) :
    metricScalarAt cylinderAntipodalQuotientMetric x = 1 := by
  obtain ⟨y, rfl⟩ := DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_surjective x
  rw [← metricScalarAt_localPull cylinderAntipodalQuotientMetric
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalQuotientMap DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_isLocalDiffeomorph,
    localPullMetric_cylinderAntipodalQuotientMetric]
  exact roundThreeCylinderShrinkerMetric_scalarCurvature y

private theorem cylinder_diagonal_scalar_one (x : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient) :
    metricScalarAt cylinderDiagonalQuotientMetric x = 1 := by
  obtain ⟨y, rfl⟩ := DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_surjective x
  rw [← metricScalarAt_localPull cylinderDiagonalQuotientMetric
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph,
    localPullMetric_cylinderDiagonalQuotientMetric]
  exact roundThreeCylinderShrinkerMetric_scalarCurvature y

theorem NoncompactShrinkerIsometryModels.scalar_eq_one
    {g : SmoothRiemannianMetric I L.M} {f : C^∞⟮I, L.M; ℝ⟯}
    (h : NoncompactShrinkerIsometryModels L g f) (x : L.M) : metricScalarAt g x = 1 := by
  rcases h with ⟨e, he, _hf⟩ | ⟨e, he, _hf⟩ | ⟨e, he, _hf⟩
  · have hh := DifferentialGeometry.Geometry.Metric.Convergence.Naturality.metricScalar_cross g e (e.symm x)
    rw [e.apply_symm_apply, he] at hh
    exact hh.symm.trans (roundThreeCylinderShrinkerMetric_scalarCurvature _)
  · let d := cylinderAntipodalQuotientDiffeomorph.trans e
    have hd : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g d = cylinderAntipodalQuotientMetric := by
      rw [← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans, he,
        cylinderAntipodalQuotientDiffeomorph_pullbackMetric]
    have hh := DifferentialGeometry.Geometry.Metric.Convergence.Naturality.metricScalar_cross g d (d.symm x)
    rw [d.apply_symm_apply, hd] at hh
    exact hh.symm.trans (cylinder_antipodal_scalar_one _)
  · have hh := DifferentialGeometry.Geometry.Metric.Convergence.Naturality.metricScalar_cross g e (e.symm x)
    rw [e.apply_symm_apply, he] at hh
    exact hh.symm.trans (cylinder_diagonal_scalar_one _)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

section
set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (L : PointedRiemannianManifold.{u, uE, uH} I)

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

omit [CompleteSpace E] in
theorem NoncompactShrinkerIsometryModels.exists_shrinking_quotient_models
    {g : ℝ → SmoothRiemannianMetric I L.M} {f : C^∞⟮I, L.M; ℝ⟯}
    (h : NoncompactShrinkerIsometryModels L (g 0) f)
    (hflow : ∀ t : ℝ, t ≤ 0 → ∀ x : L.M, ∀ v w : TangentSpace I x,
      (g t).inner x v w = (g 0).inner x v w - 2 * t * ricciTensor (g 0) x v w) :
    (∃ d : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, I⟯ L.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g t) d =
        Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      ∀ x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder, f (d x) = 1 + x.2 ^ 2 / 4) ∨
    (∃ d : (DifferentialGeometry.RealProjectivePlane × ℝ) ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, I⟯ L.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0,
        localPullMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g t)
          (cylinderAntipodalQuotientDiffeomorph.trans d)) DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalQuotientMap
          DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_isLocalDiffeomorph =
            Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      ∀ x : DifferentialGeometry.RealProjectivePlane × ℝ, f (d x) = 1 + x.2 ^ 2 / 4) ∨
    (∃ d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, I⟯ L.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0,
        localPullMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g t) d) DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
          DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph =
            Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      ∀ x : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient,
        f (d x) = cylinderDiagonalQuotientPotential x) := by
  rcases h with ⟨d, hd, hf⟩ | ⟨d, hd, hf⟩ | ⟨d, hd, hf⟩
  · exact Or.inl ⟨d, fun t ht =>
      DifferentialGeometry.Geometry.Metric.Cylinder.pullbackMetric_eq_shrinkingCylinderMetric_of_affine_ricci g hflow d hd t ht, hf⟩
  · have hzero : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g 0)
        (cylinderAntipodalQuotientDiffeomorph.trans d) = cylinderAntipodalQuotientMetric :=
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans ..).symm.trans
        ((congrArg
          (fun metric => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross metric cylinderAntipodalQuotientDiffeomorph)
          hd).trans cylinderAntipodalQuotientDiffeomorph_pullbackMetric)
    exact Or.inr (Or.inl ⟨d, fun t ht =>
      DifferentialGeometry.Geometry.Metric.Cylinder.pullback_antipodalQuotient_metric_eq_shrinkingCylinderMetric_of_affine_ricci
        g hflow (cylinderAntipodalQuotientDiffeomorph.trans d) hzero t ht, hf⟩)
  · exact Or.inr (Or.inr ⟨d, fun t ht =>
      DifferentialGeometry.Geometry.Metric.Cylinder.pullback_diagonalQuotient_metric_eq_shrinkingCylinderMetric_of_affine_ricci g hflow d hd t ht, hf⟩)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

section x_descaf_design_111_23

set_option autoImplicit false

noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

local notation "S" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "Cylinder" => S × ℝ
local notation "CI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "gS" => roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (L : PointedRiemannianManifold.{u, uE, uH} (I := I))

local instance classifiedShrinkerTopology : TopologicalSpace L.M := L.topology
local instance classifiedShrinkerCharted : ChartedSpace H L.M := L.charted
local instance classifiedShrinkerSmooth : IsManifold I ∞ L.M := L.smooth
local instance classifiedShrinkerT2 : T2Space L.M := L.t2
local instance classifiedShrinkerSigma : SigmaCompactSpace L.M := L.sigmaCompact
local instance classifiedShrinkerInhabited : Inhabited L.M := ⟨L.basepoint⟩
local instance classifiedShrinkerLocallyPathConnected : LocallyPathConnectedSpace L.M := by
  let _ : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H L.M
local instance classifiedShrinkerSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace L.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := L.M)

theorem noncompact_backward_three_shrinker_classification
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (hdim : Module.finrank ℝ E = 3)
    (hnoncompact : @NoncompactSpace F.M F.topology)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M) {phi : ℕ → ℕ}
    (Phi : Convergence.PointedRiemannianConvergenceMaps (I := I) (backwardSliceSequence F tau htau q) L phi)
    (hcomplete : MetricComplete (I := I) L) (hconnected : ConnectedSpace L.M)
    (f : C^∞⟮I, L.M; ℝ⟯) (hsoliton : gradientRicciSoliton (I := I) L.metric f 1)
    (hnonflat : ∃ x : L.M, metricScalarAt (I := I) L.metric x ≠ 0) :
    NoncompactSpace L.M ∧
      ∃ Psi : Cylinder ≃ₘ⟮CI, I⟯ UniversalCover L.M,
        (∀ (y : S) (s : ℝ) (v w : TangentSpace (𝓡 2) y) (a b : ℝ),
          (UniversalCover.liftedMetric (I := I) L.metric).inner (Psi (y, s))
              (mfderiv CI I Psi (y, s) (v, a)) (mfderiv CI I Psi (y, s) (w, b)) =
            2 * (gS).inner y v w + a * b) ∧
        DifferentialGeometry.Topology.Covering.CylinderQuotientModels (I := I)
          (fun p : Cylinder => UniversalCover.proj (Psi p)) ∧
        ∀ p : L.M, DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (I := I) L.metric p = 0 := by
  let _ : ConnectedSpace L.M := hconnected
  have hlimitNoncompact := Convergence.pointedLimit_noncompact_of_connected_noncompact_sources Phi
    (fun _ => hF.connected) (fun _ => hnoncompact)
  let _ : NoncompactSpace L.M := hlimitNoncompact
  have hmetricComplete : RiemannianMetricComplete (I := I) L.metric := ⟨hcomplete⟩
  obtain ⟨Psi, hproduct, hfibres⟩ :=
    complete_noncompact_three_shrinker_universal_cover_fibres
      L.metric f (by norm_num : (0 : ℝ) < 1) hdim hmetricComplete hsoliton hnonflat
  have hproduct' : ∀ (y : S) (s : ℝ) (v w : TangentSpace (𝓡 2) y) (a b : ℝ),
      (UniversalCover.liftedMetric (I := I) L.metric).inner (Psi (y, s))
          (mfderiv CI I Psi (y, s) (v, a)) (mfderiv CI I Psi (y, s) (w, b)) =
        2 * (gS).inner y v w + a * b := by
    simpa only [div_one] using hproduct
  have hlocal : IsLocalDiffeomorph CI I ∞
      (fun p : Cylinder => UniversalCover.proj (Psi p)) :=
    isLocalDiffeomorph_comp (UniversalCover.proj_localDiffeo (I := I) (M := L.M))
      Psi.isLocalDiffeomorph
  have hcover : IsCoveringMap (fun p : Cylinder => UniversalCover.proj (Psi p)) :=
    (UniversalCover.proj_isCoveringMap (X := L.M)).comp_homeomorph Psi.toHomeomorph
  have hsurj : Function.Surjective (fun p : Cylinder => UniversalCover.proj (Psi p)) := by
    let _ : PathConnectedSpace L.M := PathConnectedSpace.of_locallyPathConnectedSpace
    intro x
    let u : UniversalCover L.M :=
      ⟨x, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (default : L.M) x)⟩
    exact ⟨Psi.symm u, congrArg (UniversalCover.proj : UniversalCover L.M → L.M)
      (Psi.apply_symm_apply u)⟩
  refine ⟨hlimitNoncompact, Psi, hproduct',
    DifferentialGeometry.Topology.Covering.cylinderQuotientModels_of_fibres _ hlocal hcover hsurj hfibres, ?_⟩
  let h : SmoothRiemannianMetric (𝓡 2) S := scaleMetric 2 (by norm_num) gS
  have hprod : ∀ (y : S) (s : ℝ) (v w : TangentSpace (𝓡 2) y) (a b : ℝ),
      (UniversalCover.liftedMetric (I := I) L.metric).inner (Psi (y, s))
          (mfderiv CI I Psi (y, s) (v, a)) (mfderiv CI I Psi (y, s) (w, b)) =
        h.inner y v w + a * b := by
    intro y s v w a b
    simpa only [h, scaleMetric_inner] using hproduct' y s v w a b
  intro p
  exact DifferentialGeometry.Geometry.Comparison.Volume.cylinderCover_asymptoticVolumeRatio_eq_zero L.metric hdim h Psi hprod p

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
end x_descaf_design_111_23
