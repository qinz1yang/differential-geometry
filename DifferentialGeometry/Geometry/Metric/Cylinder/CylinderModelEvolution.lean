module

public import DifferentialGeometry.Geometry.Metric.Cylinder.ShrinkingCylinderMetric
public import DifferentialGeometry.Geometry.Curvature.AffinePullback
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.CylinderQuotients
public import DifferentialGeometry.Geometry.Metric.RoundCylinder

public section

open scoped EuclideanSpace

section
set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.Cylinder

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature

universe u

theorem doubleSphereCylinderMetric_eq_roundThreeCylinderShrinkerMetric :
    Metric.Cylinder.doubleSphereCylinderMetric = roundThreeCylinderShrinkerMetric := by
  have hsphere : roundTwoSphereShrinkerMetric =
      scaleMetric 2 (by norm_num) (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp only [roundTwoSphereShrinkerMetric, roundSphereShrinkerMetric, scaleMetric_inner,
      roundSphereShrinkerRadius_sq (by decide : 2 ≤ 2)]
    norm_num
  apply SmoothRiemannianMetric.ext_inner
  rintro ⟨y, s⟩ ⟨v, a⟩ ⟨w, b⟩
  erw [DifferentialGeometry.Geometry.Metric.Cylinder.doubleSphereCylinderMetric_inner, roundThreeCylinderShrinkerMetric, hsphere,
    SmoothRiemannianMetric.prod_inner, scaleMetric_inner]
  change _ = _ + inner ℝ a b
  rw [Real.inner_apply]

theorem doubleSphereCylinderMetric_eq_roundCylinderMetric :
    Metric.Cylinder.doubleSphereCylinderMetric =
      Geometry.Metric.roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2) := by
  apply SmoothRiemannianMetric.ext_inner
  rintro ⟨y, s⟩ ⟨v, a⟩ ⟨w, b⟩
  erw [DifferentialGeometry.Geometry.Metric.Cylinder.doubleSphereCylinderMetric_inner, Geometry.Metric.roundCylinderMetric_inner,
    roundMetric_inner]

private theorem roundThreeCylinderShrinkerMetric_inner_evolution
    {t : ℝ} (ht : t < 1) (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder)
    (v w : TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x) :
    roundThreeCylinderShrinkerMetric.inner x v w -
        2 * t * ricciTensor roundThreeCylinderShrinkerMetric x v w =
      (Metric.Cylinder.scalarOneShrinkingCylinderMetric t ht).inner x v w := by
  rcases x with ⟨y, s⟩
  rcases v with ⟨v, a⟩
  rcases w with ⟨w, b⟩
  erw [roundThreeCylinderShrinkerMetric, SmoothRiemannianMetric.prod_inner,
    ricciTensor_productMetric, roundTwoSphereShrinkerMetric,
    roundSphereShrinkerMetric_ricciTensor (by decide : 2 ≤ 2),
    euclideanMetric_ricciTensor, roundSphereShrinkerMetric, scaleMetric_inner,
    roundSphereShrinkerRadius_sq (by decide : 2 ≤ 2),
    Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner]
  change 2 * ((2 : ℝ) - 1) *
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y v w +
      inner ℝ a b - 2 * t *
        ((1 / 2 : ℝ) * (2 * ((2 : ℝ) - 1) *
          (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y v w) + 0) = _
  rw [Real.inner_apply]
  ring

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]

theorem localPullMetric_eq_shrinkingCylinderMetric_of_inner_eq_sub_two_mul_ricci
    (g g₀ : SmoothRiemannianMetric J M) {t : ℝ}
    (hflow : ∀ x : M, ∀ v w : TangentSpace J x,
      g.inner x v w = g₀.inner x v w - 2 * t * ricciTensor g₀ x v w)
    (j : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder → M) (hj : IsLocalDiffeomorph DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel J ∞ j)
    (hzero : localPullMetric g₀ j hj = roundThreeCylinderShrinkerMetric)
    (ht : t < 1) :
    localPullMetric g j hj = Metric.Cylinder.scalarOneShrinkingCylinderMetric t ht := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  erw [localPullMetric_inner, hflow]
  erw [← localPullMetric_inner g₀ j hj,
    ← ricciTensor_localPull g₀ j hj, hzero]
  exact roundThreeCylinderShrinkerMetric_inner_evolution ht x v w

theorem localPullMetric_eq_shrinkingCylinderMetric_of_affine_ricci
    (g : ℝ → SmoothRiemannianMetric J M)
    (hflow : ∀ t : ℝ, t ≤ 0 → ∀ x : M, ∀ v w : TangentSpace J x,
      (g t).inner x v w = (g 0).inner x v w - 2 * t * ricciTensor (g 0) x v w)
    (j : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder → M) (hj : IsLocalDiffeomorph DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel J ∞ j)
    (hzero : localPullMetric (g 0) j hj = roundThreeCylinderShrinkerMetric)
    (t : ℝ) (ht : t ≤ 0) :
    localPullMetric (g t) j hj = Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num)) := by
  exact localPullMetric_eq_shrinkingCylinderMetric_of_inner_eq_sub_two_mul_ricci
    (g t) (g 0) (hflow t ht) j hj hzero (ht.trans_lt (by norm_num))

theorem eq_shrinkingCylinderMetric_of_inner_eq_sub_two_mul_ricci
    (g g₀ : SmoothRiemannianMetric DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) {t : ℝ}
    (hflow : ∀ x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder, ∀ v w : TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x,
      g.inner x v w = g₀.inner x v w - 2 * t * ricciTensor g₀ x v w)
    (hzero : g₀ = Metric.Cylinder.doubleSphereCylinderMetric) (ht : t < 1) :
    g = Metric.Cylinder.scalarOneShrinkingCylinderMetric t ht := by
  have hs := localPullMetric_eq_shrinkingCylinderMetric_of_inner_eq_sub_two_mul_ricci
    g g₀ hflow (Diffeomorph.refl DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder ∞)
    (Diffeomorph.refl DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder ∞).isLocalDiffeomorph
    (by
      rw [← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_localPullMetric,
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_refl, hzero,
        doubleSphereCylinderMetric_eq_roundThreeCylinderShrinkerMetric]) ht
  rw [← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_localPullMetric,
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_refl] at hs
  exact hs

theorem eq_shrinkingCylinderMetric_of_inner_eq_sub_two_mul_ricci_of_roundCylinderMetric
    (g : SmoothRiemannianMetric DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) {t : ℝ}
    (hflow : ∀ x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder, ∀ v w : TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x,
      g.inner x v w =
        (Geometry.Metric.roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x v w -
          2 * t * ricciTensor
            (Geometry.Metric.roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) x v w)
    (ht : t < 1) :
    g = Metric.Cylinder.scalarOneShrinkingCylinderMetric t ht :=
  eq_shrinkingCylinderMetric_of_inner_eq_sub_two_mul_ricci g _ hflow
    doubleSphereCylinderMetric_eq_roundCylinderMetric.symm ht

theorem pullbackMetric_eq_shrinkingCylinderMetric_of_affine_ricci
    (g : ℝ → SmoothRiemannianMetric J M)
    (hflow : ∀ t : ℝ, t ≤ 0 → ∀ x : M, ∀ v w : TangentSpace J x,
      (g t).inner x v w = (g 0).inner x v w - 2 * t * ricciTensor (g 0) x v w)
    (d : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, J⟯ M)
    (hzero : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g 0) d = roundThreeCylinderShrinkerMetric)
    (t : ℝ) (ht : t ≤ 0) :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g t) d =
      Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num)) := by
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_localPullMetric] at hzero ⊢
  exact localPullMetric_eq_shrinkingCylinderMetric_of_affine_ricci g hflow d
    d.isLocalDiffeomorph hzero t ht

theorem pullback_diagonalQuotient_metric_eq_shrinkingCylinderMetric_of_affine_ricci
    (g : ℝ → SmoothRiemannianMetric J M)
    (hflow : ∀ t : ℝ, t ≤ 0 → ∀ x : M, ∀ v w : TangentSpace J x,
      (g t).inner x v w = (g 0).inner x v w - 2 * t * ricciTensor (g 0) x v w)
    (d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, J⟯ M)
    (hzero : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g 0) d = cylinderDiagonalQuotientMetric)
    (t : ℝ) (ht : t ≤ 0) :
    localPullMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g t) d) DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
      DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph =
        Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num)) := by
  let h := fun s => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g s) d
  have hflow' : ∀ s : ℝ, s ≤ 0 → ∀ x, ∀ v w : TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x,
      (h s).inner x v w = (h 0).inner x v w - 2 * s * ricciTensor (h 0) x v w := by
    intro s hs x v w
    exact pullback_metric_inner_eq_sub_two_mul_ricci g hflow d (h 0) rfl s hs x v w
  have hzero' : localPullMetric (h 0) DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
      DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph = roundThreeCylinderShrinkerMetric := by
    change localPullMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g 0) d) _ _ = _
    rw [hzero, localPullMetric_cylinderDiagonalQuotientMetric]
  exact localPullMetric_eq_shrinkingCylinderMetric_of_affine_ricci h hflow'
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph hzero' t ht

theorem pullback_antipodalQuotient_metric_eq_shrinkingCylinderMetric_of_affine_ricci
    (g : ℝ → SmoothRiemannianMetric J M)
    (hflow : ∀ t : ℝ, t ≤ 0 → ∀ x : M, ∀ v w : TangentSpace J x,
      (g t).inner x v w = (g 0).inner x v w - 2 * t * ricciTensor (g 0) x v w)
    (d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderAntipodalQuotient ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, J⟯ M)
    (hzero : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g 0) d = cylinderAntipodalQuotientMetric)
    (t : ℝ) (ht : t ≤ 0) :
    localPullMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g t) d) DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalQuotientMap
      DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_isLocalDiffeomorph =
        Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num)) := by
  let h := fun s => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g s) d
  have hflow' : ∀ s : ℝ, s ≤ 0 → ∀ x, ∀ v w : TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x,
      (h s).inner x v w = (h 0).inner x v w - 2 * s * ricciTensor (h 0) x v w := by
    intro s hs x v w
    exact pullback_metric_inner_eq_sub_two_mul_ricci g hflow d (h 0) rfl s hs x v w
  have hzero' : localPullMetric (h 0) DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalQuotientMap
      DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_isLocalDiffeomorph = roundThreeCylinderShrinkerMetric := by
    change localPullMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g 0) d) _ _ = _
    rw [hzero, localPullMetric_cylinderAntipodalQuotientMetric]
  exact localPullMetric_eq_shrinkingCylinderMetric_of_affine_ricci h hflow'
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalQuotientMap DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_isLocalDiffeomorph hzero' t ht

end DifferentialGeometry.Geometry.Metric.Cylinder

end

end
