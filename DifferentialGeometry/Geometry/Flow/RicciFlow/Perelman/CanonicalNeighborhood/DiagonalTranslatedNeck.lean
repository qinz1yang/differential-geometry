module

public import DifferentialGeometry.Geometry.Metric.Cylinder.CenteredCylinderMetric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry.Defs
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.BoundedGeometry
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.CovariantTwoTensor
public import DifferentialGeometry.Geometry.Metric.Cylinder.CylinderAxialNormalization
public import DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
public import DifferentialGeometry.Topology.ProjectiveSpace.SphereHalfTurnFrame
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow.Surgery.Topology
open KappaSolutions

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Neck.exists_partialDiffeomorph_diagonal_projection_translate
    (d : Geometry.CylinderDiagonalQuotient ≃ₘ⟮Neck.CylinderModel, Topology.Manifold.ThreeSpaceModel⟯ M) (a : ℝ) :
    ∃ e : PartialDiffeomorph Neck.CylinderModel Topology.Manifold.ThreeSpaceModel Neck.Cylinder M ∞,
      e.source = univ ×ˢ Ioi (-a) ∧
      e.target = (fun z : Neck.Cylinder => d (cylinderDiagonalQuotientMap (z.1, z.2 + a))) ''
        (univ ×ˢ Ioi (-a)) ∧
      ∀ z : Neck.Cylinder, e z = d (cylinderDiagonalQuotientMap (z.1, z.2 + a)) := by
  let j : Neck.Cylinder → M := (d ∘ cylinderDiagonalQuotientMap) ∘ Metric.Cylinder.cylinderLineTranslation a
  have hj : IsLocalDiffeomorph Neck.CylinderModel Topology.Manifold.ThreeSpaceModel ∞ j :=
    isLocalDiffeomorph_comp
      (isLocalDiffeomorph_comp d.isLocalDiffeomorph cylinderDiagonalQuotientMap_isLocalDiffeomorph)
      (Metric.Cylinder.cylinderLineTranslation a).isLocalDiffeomorph
  have hinj : InjOn j (univ ×ˢ Ioi (-a)) := by
    intro z hz w hw heq
    have hq : cylinderDiagonalQuotientMap (z.1, z.2 + a) =
        cylinderDiagonalQuotientMap (w.1, w.2 + a) := d.injective heq
    rcases cylinderDiagonalQuotientMap_eq_iff.mp hq with h | h
    · exact (Metric.Cylinder.cylinderLineTranslation a).injective h
    · have hh := congrArg Prod.snd h
      change z.2 + a = -(w.2 + a) at hh
      have hz' : -a < z.2 := hz.2
      have hw' : -a < w.2 := hw.2
      linarith
  obtain ⟨e, hs, ht, he⟩ := IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
    (hj.isLocalDiffeomorphOn _) (isOpen_univ.prod isOpen_Ioi)
    ⟨(ProjectiveSpace.sphereEquator 0, -a + 1), mem_univ _, by change -a < -a + 1; linarith⟩ hinj
  exact ⟨e, hs, ht, congrFun he⟩

omit [T2Space M] [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Neck.localPullMetric_diagonal_projection_translate
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M)
    (d : Geometry.CylinderDiagonalQuotient ≃ₘ⟮Neck.CylinderModel, Topology.Manifold.ThreeSpaceModel⟯ M)
    (a t : ℝ) (ht : t < 1)
    (hmetric : localPullMetric (Diffeomorph.pullbackMetricCross g d) cylinderDiagonalQuotientMap
      cylinderDiagonalQuotientMap_isLocalDiffeomorph = Metric.Cylinder.scalarOneShrinkingCylinderMetric t ht) :
    let j : Neck.Cylinder → M := (d ∘ cylinderDiagonalQuotientMap) ∘ Metric.Cylinder.cylinderLineTranslation a
    let hj := isLocalDiffeomorph_comp
      (isLocalDiffeomorph_comp d.isLocalDiffeomorph cylinderDiagonalQuotientMap_isLocalDiffeomorph)
      (Metric.Cylinder.cylinderLineTranslation a).isLocalDiffeomorph
    localPullMetric g j hj = Metric.Cylinder.scalarOneShrinkingCylinderMetric t ht := by
  dsimp only
  have hfun : localPullMetric g ((d ∘ cylinderDiagonalQuotientMap) ∘ Metric.Cylinder.cylinderLineTranslation a)
      (isLocalDiffeomorph_comp
        (isLocalDiffeomorph_comp d.isLocalDiffeomorph cylinderDiagonalQuotientMap_isLocalDiffeomorph)
        (Metric.Cylinder.cylinderLineTranslation a).isLocalDiffeomorph) =
      Diffeomorph.pullbackMetricCross
        (localPullMetric (Diffeomorph.pullbackMetricCross g d) cylinderDiagonalQuotientMap
          cylinderDiagonalQuotientMap_isLocalDiffeomorph) (Metric.Cylinder.cylinderLineTranslation a) := by
    rw [Diffeomorph.pullbackMetricCross_eq_localPullMetric,
      Diffeomorph.pullbackMetricCross_eq_localPullMetric]
    rw [localPullMetric_comp g d cylinderDiagonalQuotientMap d.isLocalDiffeomorph
      cylinderDiagonalQuotientMap_isLocalDiffeomorph
        (isLocalDiffeomorph_comp d.isLocalDiffeomorph cylinderDiagonalQuotientMap_isLocalDiffeomorph)]
    rw [localPullMetric_comp]
  rw [hfun, hmetric, Metric.Cylinder.scalarOneShrinkingCylinderMetric_pullback_lineTranslation]

omit [SigmaCompactSpace M] in
theorem exists_strongNeck_diagonal_projection_translate
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) ancientTimeInterval)
    (d : Geometry.CylinderDiagonalQuotient ≃ₘ⟮Neck.CylinderModel, Topology.Manifold.ThreeSpaceModel⟯ M)
    (hmetric : ∀ t : ℝ, ∀ ht : t ≤ 0,
      localPullMetric (Diffeomorph.pullbackMetricCross (S.base.metric t) d) cylinderDiagonalQuotientMap
        cylinderDiagonalQuotientMap_isLocalDiffeomorph =
          Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num)))
    {eps : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11)
    (p : Sphere 2) (a : ℝ) (ha : eps⁻¹ ≤ a) :
    ∃ nk : StrongNeck S eps (d (cylinderDiagonalQuotientMap (p, a))) 0,
      nk.center = p ∧ nk.map.source = univ ×ˢ Ioi (-a) ∧
      ∀ z : Neck.Cylinder, nk.map z = d (cylinderDiagonalQuotientMap (z.1, z.2 + a)) := by
  let j : Neck.Cylinder → M := (d ∘ cylinderDiagonalQuotientMap) ∘ Metric.Cylinder.cylinderLineTranslation a
  let hj := isLocalDiffeomorph_comp
    (isLocalDiffeomorph_comp d.isLocalDiffeomorph cylinderDiagonalQuotientMap_isLocalDiffeomorph)
    (Metric.Cylinder.cylinderLineTranslation a).isLocalDiffeomorph
  have hlocal (t : ℝ) (ht : t ≤ 0) : localPullMetric (S.base.metric t) j hj =
      Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num)) :=
    DifferentialGeometry.Geometry.Neck.localPullMetric_diagonal_projection_translate (S.base.metric t) d a t _ (hmetric t ht)
  have hscalar : S.scalar 0 (d (cylinderDiagonalQuotientMap (p, a))) = 1 := by
    have hh := metricScalarAt_localPull (S.base.metric 0) j hj (p, 0)
    rw [hlocal 0 le_rfl, Metric.Cylinder.scalarOneShrinkingCylinderMetric_zero,
      DifferentialGeometry.Geometry.Metric.Cylinder.doubleSphereCylinderMetric_scalar] at hh
    change metricScalarAt (S.base.metric 0) (d (cylinderDiagonalQuotientMap (p, a))) = 1
    simpa only [j, Function.comp_apply, Metric.Cylinder.cylinderLineTranslation_apply, zero_add] using hh.symm
  have hQ : 0 < S.scalar 0 (d (cylinderDiagonalQuotientMap (p, a))) := by rw [hscalar]; norm_num
  obtain ⟨e, he_source, _he_target, he⟩ := DifferentialGeometry.Geometry.Neck.exists_partialDiffeomorph_diagonal_projection_translate d a
  have hmap : (e : Neck.Cylinder → M) = j := funext he
  let C : Neck.CylinderReference := {
    metric := fun t => localPullMetric (S.base.metric t) j hj
    inner_eq := fun t ht y v w => by
      rw [hlocal t ht]
      exact Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner t _ y.1 y.2 v.1 w.1 v.2 w.2 }
  have hscale : rescaledMetric S 0 (S.scalar 0 (d (cylinderDiagonalQuotientMap (p, a)))) hQ =
      S.base.metric := by
    funext s
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp only [rescaledMetric, hscalar, parabolicTime, zero_add, div_one, scaleMetric_inner, one_mul]
  let nk : StrongNeck S eps (d (cylinderDiagonalQuotientMap (p, a))) 0 := {
    eps_pos := heps
    eps_small := hsmall
    Q_pos := hQ
    cylinder := C
    map := e
    center := p
    center_eq := by simpa only [zero_add] using he (p, 0)
    domain := fun y hy => by
      rw [he_source]
      exact ⟨mem_univ _, lt_of_le_of_lt (neg_le_neg ha) hy.2.1⟩
    time_domain := fun _ hs => hs.2
    comparison := {
      pullback := fun s => metricTensorField (C.metric s)
      pullback_eq := by
        intro s y _hy v
        rw [metricTensorField_apply, hscale, hmap]
        exact localPullMetric_inner (S.base.metric s) j hj y (v 0) (v 1)
      jet := fun _ _ => 0
      jet_zero := by intro s y v; simp [metricTensorField_apply]
      jet_succ := by intro b s hs y hy v; simp
      equivalence := by
        intro s hs y hy v
        have hnn := HasCurvDerivBound.inner_self_nonneg (C.metric s) y v
        simp only [metricTensorField_apply]
        have hmul : 0 ≤ eps * (C.metric s).inner y v v := mul_nonneg heps.le hnn
        constructor
        · simpa only [sub_mul, one_mul] using
            (sub_le_self ((C.metric s).inner y v v) hmul)
        · simpa only [add_mul, one_mul] using
            (le_add_of_nonneg_right hmul :
              (C.metric s).inner y v v ≤
                (C.metric s).inner y v v + eps * (C.metric s).inner y v v)
      close := by
        intro b c hbc s hs y hy
        have hz : tensor02CovDerivNormWith b 0 (C.metric s) (C.metric s) y = 0 := by
          rw [tensor02CovDerivNormWith, tensor02_cov_deriv_eq_cov_deriv_of_field, covDerivOfField_zero_tensor]
          simp only [ContMDiffSection.coe_zero, Pi.zero_apply, normSq0S, inner0S,
            MetricFiberData.inner, map_zero, Real.sqrt_zero]
        exact hz.le.trans heps.le } }
  exact ⟨nk, rfl, he_source, he⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
