module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientCylinderBranch
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylinderCoverScalarNormalization
public import DifferentialGeometry.Geometry.Neck.CylinderReferenceModel
public import DifferentialGeometry.Geometry.Neck.Spatial
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

section

noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Neck (ancientTimeInterval)
open scoped _root_.Manifold ContDiff

local notation "S" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "Cylinder" => S × ℝ
local notation "CI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "gS" => roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval}

local instance translatedChartTopology : TopologicalSpace F.M := F.topology
local instance translatedChartCharted : ChartedSpace H F.M := F.charted
local instance translatedChartSmooth : IsManifold I ∞ F.M := F.smooth
private local instance translatedChartInhabited : Inhabited F.M := ⟨F.basepoint⟩
private local instance translatedChartT2 : T2Space F.M := F.t2
private local instance translatedChartLocallyPathConnected : LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
private local instance translatedChartSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

namespace ShrinkingCylinderCover

variable (C : ShrinkingCylinderCover F)

private theorem exists_partialDiffeomorph_projection_translate_of_diagonalModel
    (hmodel : C.DiagonalModel) (R : ℝ) :
    ∃ Phi : PartialDiffeomorph CI I Cylinder F.M ∞,
      Phi.toPartialEquiv.source = Set.univ ×ˢ Set.Ioi (-R) ∧
      Phi.toPartialEquiv.target =
        (C.projection ∘ Metric.Cylinder.cylinderLineTranslation R) '' (Set.univ ×ˢ Set.Ioi (-R)) ∧
      Phi.toFun = C.projection ∘ Metric.Cylinder.cylinderLineTranslation R := by
  obtain ⟨d, hd⟩ := hmodel.1
  have hlocal : IsLocalDiffeomorph CI I ∞
      (C.projection ∘ Metric.Cylinder.cylinderLineTranslation R) :=
    isLocalDiffeomorph_comp C.projection_local
      (Metric.Cylinder.cylinderLineTranslation R).isLocalDiffeomorph
  have hinj : Set.InjOn (C.projection ∘ Metric.Cylinder.cylinderLineTranslation R)
      (Set.univ ×ˢ Set.Ioi (-R)) := by
    intro p hp q hq heq
    have hquot :
        DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalQuotient.proj (Metric.Cylinder.cylinderLineTranslation R p) =
          DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalQuotient.proj (Metric.Cylinder.cylinderLineTranslation R q) := by
      apply d.injective
      exact (hd _).trans (heq.trans (hd _).symm)
    rcases (DifferentialGeometry.Topology.ProjectiveSpace.CylinderDiagonalQuotient.proj_eq_iff
      (Metric.Cylinder.cylinderLineTranslation R p) (Metric.Cylinder.cylinderLineTranslation R q)).mp hquot with h | h
    · exact (Metric.Cylinder.cylinderLineTranslation R).injective h.symm
    · have hps : -R < p.2 := hp.2
      have hqs : -R < q.2 := hq.2
      have hs := congrArg Prod.snd h
      change q.2 + R = -(p.2 + R) at hs
      linarith
  apply DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
    (hlocal.isLocalDiffeomorphOn _) (isOpen_univ.prod isOpen_Ioi) _ hinj
  exact ⟨(ProjectiveSpace.sphereEquator 0, -R + 1), Set.mem_univ _, by
    change -R < -R + 1
    linarith⟩

private theorem mfderiv_projection_comp_lineTranslation
    (R : ℝ) (y : S) (s : ℝ) (v : TangentSpace (𝓡 2) y) (a : ℝ) :
    mfderiv CI I (C.projection ∘ Metric.Cylinder.cylinderLineTranslation R) (y, s) (v, a) =
      mfderiv CI I C.projection (y, s + R) (v, a) := by
  rw [mfderiv_comp_apply (y, s)
    (C.projection_local.contMDiff.mdifferentiable (by decide)
      (Metric.Cylinder.cylinderLineTranslation R (y, s)))
    ((Metric.Cylinder.cylinderLineTranslation R).mdifferentiable (by decide) (y, s)) (v, a),
    Metric.Cylinder.mfderiv_cylinderLineTranslation, Metric.Cylinder.cylinderLineTranslation_apply]
  rfl

private theorem projection_translate_metric
    (R t : ℝ) (ht : t ≤ 0) (y : S) (s : ℝ)
    (v w : TangentSpace (𝓡 2) y) (a b : ℝ) :
    (F.S.metric t).inner ((C.projection ∘ Metric.Cylinder.cylinderLineTranslation R) (y, s))
        (mfderiv CI I (C.projection ∘ Metric.Cylinder.cylinderLineTranslation R) (y, s) (v, a))
        (mfderiv CI I (C.projection ∘ Metric.Cylinder.cylinderLineTranslation R) (y, s) (w, b)) =
      (2 * (C.extinctionTime - t)) * (gS).inner y v w + a * b := by
  rw [C.mfderiv_projection_comp_lineTranslation, C.mfderiv_projection_comp_lineTranslation]
  exact C.projection_metric t ht y (s + R) v w a b

end ShrinkingCylinderCover

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

private def strongNeckOfNormalizedCylinder
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (e : Neck.Cylinder ≃ₘ⟮Neck.CylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ M) (p : Sphere 2)
    (hscalar : S.scalar 0 (e (p, 0)) = 1)
    (hmetric : ∀ s : ℝ, s ≤ 0 → ∀ y : Neck.Cylinder, ∀ v w : TangentSpace Neck.CylinderModel y,
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric s) e).inner y v w =
        (Neck.cylinderReferenceMetric s).inner y v w)
    {eps : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11) :
    CanonicalNeighborhood.StrongNeck S Neck.ancientTimeInterval eps (e (p, 0)) 0 := by
  let C : Neck.CylinderReference := {
    metric := fun s => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric s) e
    inner_eq := fun s hs y v w => (hmetric s hs y v w).trans
      (Neck.cylinderReferenceMetric_inner s hs y v w) }
  have hQ : 0 < S.scalar 0 (e (p, 0)) := by rw [hscalar]; norm_num
  have hg : CanonicalNeighborhood.rescaledMetric S 0 (S.scalar 0 (e (p, 0))) hQ = S.metric := by
    funext s
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    simp only [CanonicalNeighborhood.rescaledMetric, hscalar, parabolicTime, zero_add, div_one, scaleMetric_inner, one_mul]
  refine {
    eps_pos := heps
    eps_small := hsmall
    Q_pos := hQ
    cylinder := C
    map := e.toPartialDiffeomorph
    center := p
    center_eq := rfl
    domain := Set.subset_univ _
    time_domain := fun _ hs => hs.2
    comparison := {
      pullback := fun s => metricTensorField (C.metric s)
      pullback_eq := ?_
      jet := fun _ _ => 0
      jet_zero := ?_
      jet_succ := ?_
      equivalence := ?_
      close := ?_ } }
  · intro s y _ v
    rw [metricTensorField_apply, hg]
    exact DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner (S.metric s) e y (v 0) (v 1)
  · intro s y v
    simp [metricTensorField_apply]
  · intro b s hs y hy v
    simp
  · intro s hs y hy v
    have hnn := Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg (C.metric s) y v
    simp only [metricTensorField_apply]
    constructor <;> nlinarith
  · intro a b hab s hs y hy
    have hz : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := Neck.CylinderModel) a 0 (C.metric s) (C.metric s) y = 0 := by
      rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField_zero_tensor]
      simp only [ContMDiffSection.coe_zero, Pi.zero_apply, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S,
        DifferentialGeometry.Geometry.Metric.MetricFiberData.inner, map_zero, Real.sqrt_zero]
    exact hz.le.trans heps.le

theorem exists_strongNeck_of_shrinkingCylinderCover_trivialModel
    (P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval)
    (C : ShrinkingCylinderCover P) (htrivial : C.TrivialModel)
    (hbase : CanonicalNeighborhood.PointedFlowScalarAtBase P 1) :
    ∃ (p : Sphere 2) (e : Neck.Cylinder ≃ₘ⟮Neck.CylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ P.M), e (p, 0) = P.basepoint ∧
      (∀ s : ℝ, s ≤ 0 → DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (P.S.metric s) e =
        Neck.cylinderReferenceMetric s) ∧ ∀ eps : ℝ, 0 < eps → eps < 1 / 11 →
        ∃ N : CanonicalNeighborhood.StrongNeck P.S Neck.ancientTimeInterval eps P.basepoint 0,
          N.map = e.toPartialDiffeomorph ∧ N.center = p := by
  obtain ⟨d, hd⟩ := htrivial.1
  have hproduct : ∀ t : ℝ, t ≤ 0 → ∀ (y : Sphere 2) (s : ℝ)
      (v w : TangentSpace Neck.SphereModel y) (a b : ℝ),
      (P.S.metric t).inner (d (y, s))
        (mfderiv Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel d (y, s) (v, a)) (mfderiv Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel d (y, s) (w, b)) =
          2 * (C.extinctionTime - t) *
            (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y v w + a * b := by
    have heq : (d : Neck.Cylinder → P.M) = C.projection := funext hd
    exact heq.symm ▸ C.projection_metric
  obtain ⟨p, e, hmarked, _, hmetric⟩ := exists_marked_normalized_cylinder
    P.S.metric C.extinctionTime C.extinctionTime_pos d hproduct P.basepoint hbase
  have hscalar : P.S.scalar 0 (e (p, 0)) = 1 :=
    (congrArg (P.S.scalar 0) hmarked).trans hbase
  have hinner : ∀ s : ℝ, s ≤ 0 → ∀ y : Neck.Cylinder, ∀ v w : TangentSpace Neck.CylinderModel y,
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (P.S.metric s) e).inner y v w =
        (Neck.cylinderReferenceMetric s).inner y v w := by
    intro s hs y v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, Neck.cylinderReferenceMetric_inner s hs]
    exact hmetric s hs y.1 y.2 v.1 w.1 v.2 w.2
  refine ⟨p, e, hmarked, ?_, fun eps heps hsmall => ?_⟩
  · intro s hs
    exact SmoothRiemannianMetric.ext_inner (hinner s hs)
  · have hN : ∃ N : CanonicalNeighborhood.StrongNeck P.S Neck.ancientTimeInterval eps (e (p, 0)) 0,
        N.map = e.toPartialDiffeomorph ∧ N.center = p :=
      ⟨strongNeckOfNormalizedCylinder P.S e p hscalar hinner heps hsmall, rfl, rfl⟩
    exact hmarked ▸ hN

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

noncomputable section

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

private theorem localPullMetric_shrinkingCylinderCover_projection_translate
    (P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval)
    (C : ShrinkingCylinderCover P) (hbase : CanonicalNeighborhood.PointedFlowScalarAtBase P 1)
    (R t : ℝ) (ht : t ≤ 0) :
    localPullMetric (P.S.metric t) (C.projection ∘ Metric.Cylinder.cylinderLineTranslation R)
      (isLocalDiffeomorph_comp C.projection_local
        (Metric.Cylinder.cylinderLineTranslation R).isLocalDiffeomorph) = Neck.cylinderReferenceMetric t := by
  have hT : C.extinctionTime = 1 := C.extinctionTime_eq_one_of_scalar_at_base_one hbase
  refine SmoothRiemannianMetric.ext_inner ?_
  rintro ⟨x, s⟩ ⟨v, a⟩ ⟨w, b⟩
  have hnormalized := congrArg
    (fun T : ℝ => 2 * (T - t) *
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x v w + a * b) hT
  exact (localPullMetric_inner (P.S.metric t)
    (C.projection ∘ Metric.Cylinder.cylinderLineTranslation R) _ (x, s) (v, a) (w, b)).trans
    ((C.projection_translate_metric R t ht x s v w a b).trans
      (hnormalized.trans (Neck.cylinderReferenceMetric_inner t ht (x, s) (v, a) (w, b)).symm))

private def spatialNeckOfNormalizedCylinderProjection
    (P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval)
    (C : ShrinkingCylinderCover P) (hT : C.extinctionTime = 1)
    (p : Sphere 2) (R : ℝ)
    (Phi : PartialDiffeomorph Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.Cylinder P.M ∞)
    (hPhi : (Phi : Neck.Cylinder → P.M) = C.projection ∘ Metric.Cylinder.cylinderLineTranslation R)
    (hsource : Phi.source = Set.univ ×ˢ Set.Ioi (-R))
    (hscalar : metricScalarAt (P.S.metric 0) (C.projection (p, R)) = 1)
    {eps : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11) (hR : eps⁻¹ ≤ R) :
    Neck.SpatialNeck (P.S.metric 0) eps (C.projection (p, R)) := by
  have hcenter : Phi (p, 0) = C.projection (p, R) := by
    rw [hPhi]
    change C.projection (p, 0 + R) = C.projection (p, R)
    rw [zero_add]
  have hderiv (x : Sphere 2) (s : ℝ) (v : TangentSpace Neck.SphereModel x) (a : ℝ) :
      mfderiv Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi (x, s) (v, a) =
        mfderiv Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel C.projection (x, s + R) (v, a) := by
    rw [hPhi]
    have h := mfderiv_comp_apply (x, s)
      (C.projection_local.mdifferentiable (by decide) (Metric.Cylinder.cylinderLineTranslation R (x, s)))
      ((Metric.Cylinder.cylinderLineTranslation R).mdifferentiable (by decide) (x, s)) (v, a)
    rw [Metric.Cylinder.mfderiv_cylinderLineTranslation, Metric.Cylinder.cylinderLineTranslation_apply] at h
    exact h
  have hmetric (y : Neck.Cylinder) (v w : TangentSpace Neck.CylinderModel y) :
      (P.S.metric 0).inner (Phi y)
        (mfderiv Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi y v) (mfderiv Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi y w) =
          (Neck.cylinderReferenceMetric 0).inner y v w := by
    rcases y with ⟨x, s⟩
    rcases v with ⟨v, a⟩
    rcases w with ⟨w, b⟩
    rw [hderiv x s v a, hderiv x s w b, hPhi]
    change (P.S.metric 0).inner (C.projection (x, s + R))
      (mfderiv Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel C.projection (x, s + R) (v, a))
      (mfderiv Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel C.projection (x, s + R) (w, b)) = _
    apply (C.projection_metric 0 le_rfl x (s + R) v w a b).trans
    rw [hT]
    change 2 * (1 - 0) * inner ℝ
      (show ThreeSpace from mfderiv Neck.SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun z : Sphere 2 => (z : ThreeSpace)) x v)
      (show ThreeSpace from mfderiv Neck.SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun z : Sphere 2 => (z : ThreeSpace)) x w) + a * b = _
    simpa only [sub_zero, mul_one] using
      (Neck.cylinderReferenceMetric_zero_inner (x, s) (v, a) (w, b)).symm
  have hQ : 0 < metricScalarAt (P.S.metric 0) (C.projection (p, R)) := by
    rw [hscalar]
    norm_num
  have hg : scaleMetric (metricScalarAt (P.S.metric 0) (C.projection (p, R)))
      hQ (P.S.metric 0) = P.S.metric 0 := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [scaleMetric_inner, hscalar, one_mul]
  refine {
    eps_pos := heps
    eps_small := hsmall
    Q_pos := hQ
    cylinder := Neck.cylinderReference
    map := Phi
    center := p
    center_eq := hcenter
    domain := ?_
    comparison := {
      pullback := fun _ => metricTensorField (Neck.cylinderReferenceMetric 0)
      pullback_eq := ?_
      jet := fun _ _ => 0
      jet_zero := ?_
      jet_succ := ?_
      equivalence := ?_
      close := ?_ } }
  · intro y hy
    rw [hsource]
    exact ⟨Set.mem_univ _, lt_of_le_of_lt (neg_le_neg hR) hy.2.1⟩
  · intro s y hy v
    rw [metricTensorField_apply, hg]
    exact (hmetric y (v 0) (v 1)).symm
  · intro s y v
    simp [metricTensorField_apply, Neck.cylinderReference]
  · intro b s hs y hy v
    simp
  · intro s hs y hy v
    have hnn := Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg (Neck.cylinderReferenceMetric 0) y v
    simp only [metricTensorField_apply, Neck.cylinderReference]
    constructor <;> nlinarith
  · intro a b hab s hs y hy
    have hz : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := Neck.CylinderModel) a 0
        (Neck.cylinderReferenceMetric 0) (Neck.cylinderReferenceMetric 0) y = 0 := by
      rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField_zero_tensor]
      simp only [ContMDiffSection.coe_zero, Pi.zero_apply, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S,
        DifferentialGeometry.Geometry.Metric.MetricFiberData.inner, map_zero, Real.sqrt_zero]
    exact hz.le.trans heps.le

private theorem exists_spatialNeck_of_shrinkingCylinderCover_diagonalModel_at
    (P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval)
    (C : ShrinkingCylinderCover P) (hmodel : C.DiagonalModel)
    (hbase : CanonicalNeighborhood.PointedFlowScalarAtBase P 1)
    {eps : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11)
    (p : Sphere 2) (R : ℝ) (hR : eps⁻¹ ≤ R) :
    ∃ N : Neck.SpatialNeck (P.S.metric 0) eps (C.projection (p, R)),
      N.center = p ∧ N.map.source = Set.univ ×ˢ Set.Ioi (-R) ∧
      (N.map : Neck.Cylinder → P.M) = C.projection ∘ Metric.Cylinder.cylinderLineTranslation R := by
  obtain ⟨Phi, hsource, _, hPhi⟩ :=
    C.exists_partialDiffeomorph_projection_translate_of_diagonalModel hmodel R
  exact ⟨spatialNeckOfNormalizedCylinderProjection P C
    (C.extinctionTime_eq_one_of_scalar_at_base_one hbase) p R Phi hPhi hsource
    (C.metricScalarAt_zero_eq_one_of_scalar_at_base_one hbase _) heps hsmall hR,
    rfl, hsource, hPhi⟩

theorem exists_spatialNeck_of_shrinkingCylinderCover_diagonalModel
    (P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval)
    (C : ShrinkingCylinderCover P) (hmodel : C.DiagonalModel)
    (hbase : CanonicalNeighborhood.PointedFlowScalarAtBase P 1)
    {eps : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11) :
    ∃ p : P.M, Nonempty (Neck.SpatialNeck (P.S.metric 0) eps p) := by
  obtain ⟨N, _⟩ := exists_spatialNeck_of_shrinkingCylinderCover_diagonalModel_at
    P C hmodel hbase heps hsmall (ProjectiveSpace.sphereEquator 0) (eps⁻¹ + 1)
      (le_add_of_nonneg_right zero_le_one)
  exact ⟨_, ⟨N⟩⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
end

end
