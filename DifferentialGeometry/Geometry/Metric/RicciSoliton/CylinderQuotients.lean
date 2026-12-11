module

public import DifferentialGeometry.Geometry.Metric.Quotient
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.CylinderIsometry
public import DifferentialGeometry.Geometry.Metric.Sphere.FreeOrthogonalAction
public import DifferentialGeometry.Geometry.Metric.Sphere.Isometry.Representation
public import DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient
public import DifferentialGeometry.Topology.ProjectiveSpace.PuncturedThree
public import DifferentialGeometry.Topology.GroupAction.ProperlyDiscontinuousAction
public import DifferentialGeometry.Topology.GroupAction.Quotient
import all DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient (roundTwoSphereAntipodalDiffeomorph cylinderAntipodalDiffeomorph_toEquiv_ne_one cylinderDiagonalDiffeomorph_toEquiv_ne_one)

theorem cylinderAntipodal_potential (x :
    Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    roundThreeCylinderShrinkerPotential (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodal x) =
      roundThreeCylinderShrinkerPotential x := by
  simp [DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodal, roundThreeCylinderShrinkerPotential_apply]

theorem cylinderDiagonal_potential (x :
    Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    roundThreeCylinderShrinkerPotential (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonal x) =
      roundThreeCylinderShrinkerPotential x := by
  simp [DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonal, roundThreeCylinderShrinkerPotential_apply]

theorem gaussianPotential_affine_preserving_shift_eq_zero
    (epsilon shift : Real)
    (hpreserve : ∀ s : Real,
      gaussianPotential (E := Real) (epsilon * s + shift) =
        gaussianPotential (E := Real) s) :
    shift = 0 := by
  have hzero := hpreserve 0
  simp only [gaussianPotential_apply, Real.norm_eq_abs] at hzero
  have hsq : shift ^ 2 = 0 := by
    simpa using hzero
  nlinarith

theorem roundThreeCylinderShrinkerPotential_affine_line_preserving_shift_eq_zero
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1)
    (epsilon shift : Real)
    (hpreserve : ∀ s : Real,
      roundThreeCylinderShrinkerPotential (y, epsilon * s + shift) =
        roundThreeCylinderShrinkerPotential (y, s)) :
    shift = 0 := by
  have hzero := hpreserve 0
  simp only [mul_zero, zero_add, roundThreeCylinderShrinkerPotential_apply] at hzero
  nlinarith

theorem roundThreeCylinderShrinkerPotential_affine_line_preserving_iff
    (y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1)
    (epsilon shift : Real) :
    (∀ s : Real,
      roundThreeCylinderShrinkerPotential (y, epsilon * s + shift) =
        roundThreeCylinderShrinkerPotential (y, s)) ↔
      (epsilon = 1 ∨ epsilon = -1) ∧ shift = 0 := by
  constructor
  · intro hpreserve
    have hshift :=
      roundThreeCylinderShrinkerPotential_affine_line_preserving_shift_eq_zero
        y epsilon shift hpreserve
    subst shift
    have hone := hpreserve 1
    simp only [mul_one, add_zero, roundThreeCylinderShrinkerPotential_apply,
      one_pow] at hone
    refine ⟨sq_eq_one_iff.mp ?_, rfl⟩
    nlinarith
  · rintro ⟨hepsilon, rfl⟩ s
    rcases hepsilon with rfl | rfl <;>
      simp [roundThreeCylinderShrinkerPotential_apply]

variable {Γ : Type*}

theorem finite_of_properlyDiscontinuousSMul_of_roundThreeCylinderShrinkerPotential_invariant
    [SMul Γ (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)]
    [ProperlyDiscontinuousSMul Γ
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)]
    (hpotential : ∀ (γ : Γ) x,
      roundThreeCylinderShrinkerPotential (γ • x) =
        roundThreeCylinderShrinkerPotential x) :
    Finite Γ := by
  apply ProperlyDiscontinuousSMul.finite_of_isCompact_mapsTo
    (Γ := Γ)
    (T := Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)
    (K := roundThreeCylinderCentralSlice)
    isCompact_roundThreeCylinderCentralSlice
  · refine ⟨(⟨EuclideanSpace.single 0 1, ?_⟩, (0 : Real)), rfl⟩
    simp [PiLp.norm_single]
  · intro γ x hx
    rw [← roundThreeCylinderShrinkerPotential_eq_one_iff] at hx ⊢
    rw [hpotential γ x]
    exact hx

private theorem roundTwoSphereAntipodalDiffeomorph_pullbackMetric :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric roundTwoSphereShrinkerMetric
        roundTwoSphereAntipodalDiffeomorph =
      roundTwoSphereShrinkerMetric := by
  let : Fact (Module.finrank Real (EuclideanSpace Real (Fin 3)) = 2 + 1) :=
    ⟨by simp⟩
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner]
  change (roundSphereShrinkerMetric
        (A := EuclideanSpace Real (Fin 3)) (n := 2) (by decide)).inner
      (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (LinearIsometryEquiv.neg Real) x)
        (mfderiv (𝓡 2) (𝓡 2)
          (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (LinearIsometryEquiv.neg Real)) x v)
        (mfderiv (𝓡 2) (𝓡 2)
          (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (LinearIsometryEquiv.neg Real)) x w) =
      (roundSphereShrinkerMetric
        (A := EuclideanSpace Real (Fin 3)) (n := 2) (by decide)).inner x v w
  rw [roundSphereShrinkerMetric, scaleMetric_inner, scaleMetric_inner]
  exact congrArg
    (fun z : Real => roundSphereShrinkerRadius 2 ^ 2 * z)
    (roundInner_sphereDiffeo (n := 2)
      (LinearIsometryEquiv.neg Real) x v w)

theorem cylinderAntipodalDiffeomorph_pullbackMetric :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric roundThreeCylinderShrinkerMetric
        DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalDiffeomorph =
      roundThreeCylinderShrinkerMetric := by
  rw [roundThreeCylinderShrinkerMetric,
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalDiffeomorph,
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_prodCongr,
    roundTwoSphereAntipodalDiffeomorph_pullbackMetric,
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_refl]

theorem cylinderDiagonalDiffeomorph_pullbackMetric :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric roundThreeCylinderShrinkerMetric
        DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph =
      roundThreeCylinderShrinkerMetric := by
  have hneg :
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (euclideanMetric (E := Real))
          (ContinuousLinearEquiv.neg Real).toDiffeomorph =
        euclideanMetric := by
    have hdiffeo :
        (ContinuousLinearEquiv.neg Real).toDiffeomorph =
          (LinearIsometryEquiv.neg Real :
            Real ≃ₗᵢ[Real] Real).toContinuousLinearEquiv.toDiffeomorph := by
      apply Diffeomorph.ext
      intro x
      rfl
    rw [hdiffeo]
    exact
      DifferentialGeometry.Geometry.Metric.Pullback.pullbackMetric_euclidean
        (E := Real) (LinearIsometryEquiv.neg Real)
  rw [roundThreeCylinderShrinkerMetric,
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph,
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_prodCongr,
    roundTwoSphereAntipodalDiffeomorph_pullbackMetric,
    hneg]

theorem cylinderAntipodalDiffeomorph_potential :
    roundThreeCylinderShrinkerPotential.comp
        DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalDiffeomorph.toContMDiffMap =
      roundThreeCylinderShrinkerPotential := by
  apply ContMDiffMap.ext
  intro x
  change roundThreeCylinderShrinkerPotential
      (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalDiffeomorph x) =
    roundThreeCylinderShrinkerPotential x
  rw [DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalDiffeomorph_apply]
  exact cylinderAntipodal_potential x

theorem cylinderDiagonalDiffeomorph_potential :
    roundThreeCylinderShrinkerPotential.comp
        DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph.toContMDiffMap =
      roundThreeCylinderShrinkerPotential := by
  apply ContMDiffMap.ext
  intro x
  change roundThreeCylinderShrinkerPotential
      (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph x) =
    roundThreeCylinderShrinkerPotential x
  rw [DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph_apply]
  exact cylinderDiagonal_potential x

theorem cylinderAntipodalGroupDiffeomorph_pullbackMetric
    (psi : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroup) :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric roundThreeCylinderShrinkerMetric
        (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroupDiffeomorph psi) =
      roundThreeCylinderShrinkerMetric := by
  rcases DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroup_eq_one_or_generator psi with h | h
  · simp [DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroupDiffeomorph, h,
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_refl]
  · simpa [DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroupDiffeomorph, h,
      cylinderAntipodalDiffeomorph_toEquiv_ne_one] using
        cylinderAntipodalDiffeomorph_pullbackMetric

theorem cylinderDiagonalGroupDiffeomorph_pullbackMetric
    (psi : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroup) :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric roundThreeCylinderShrinkerMetric
        (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroupDiffeomorph psi) =
      roundThreeCylinderShrinkerMetric := by
  rcases DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroup_eq_one_or_generator psi with h | h
  · simp [DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroupDiffeomorph, h,
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_refl]
  · simpa [DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroupDiffeomorph, h,
      cylinderDiagonalDiffeomorph_toEquiv_ne_one] using
        cylinderDiagonalDiffeomorph_pullbackMetric

theorem cylinderAntipodalGroupDiffeomorph_potential
    (psi : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroup) :
    roundThreeCylinderShrinkerPotential.comp
        (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroupDiffeomorph psi).toContMDiffMap =
      roundThreeCylinderShrinkerPotential := by
  rcases DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroup_eq_one_or_generator psi with h | h
  · rw [show DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroupDiffeomorph psi =
        Diffeomorph.refl ((𝓡 2).prod 𝓘(Real, Real))
          (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) ∞ by
      simp [DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroupDiffeomorph, h]]
    apply ContMDiffMap.ext
    intro x
    rfl
  · simpa [DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroupDiffeomorph, h,
      cylinderAntipodalDiffeomorph_toEquiv_ne_one] using
        cylinderAntipodalDiffeomorph_potential

theorem cylinderDiagonalGroupDiffeomorph_potential
    (psi : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroup) :
    roundThreeCylinderShrinkerPotential.comp
        (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroupDiffeomorph psi).toContMDiffMap =
      roundThreeCylinderShrinkerPotential := by
  rcases DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroup_eq_one_or_generator psi with h | h
  · rw [show DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroupDiffeomorph psi =
        Diffeomorph.refl ((𝓡 2).prod 𝓘(Real, Real))
          (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) ∞ by
      simp [DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroupDiffeomorph, h]]
    apply ContMDiffMap.ext
    intro x
    rfl
  · simpa [DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroupDiffeomorph, h,
      cylinderDiagonalDiffeomorph_toEquiv_ne_one] using
        cylinderDiagonalDiffeomorph_potential

theorem cylinderAntipodalQuotientMap_metricFiberCompatible :
    metricFiberCompatible roundThreeCylinderShrinkerMetric
      DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalQuotientMap
      DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_isLocalDiffeomorph := by
  intro x y hxy
  rcases DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_eq_iff.mp hxy with h | h
  · subst x
    cases hxy
    rfl
  · subst x
    let Phi := DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalDiffeomorph
    have hcomp : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalQuotientMap ∘
        (Phi : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real → _) =
      DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalQuotientMap := by
      funext z
      exact DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_eq_iff.mpr (Or.inr rfl)
    exact localPushInner_eq_of_fiber_preserving_isometry
      roundThreeCylinderShrinkerMetric DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalQuotientMap
      DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_isLocalDiffeomorph Phi hcomp
      cylinderAntipodalDiffeomorph_pullbackMetric y

theorem cylinderDiagonalQuotientMap_metricFiberCompatible :
    metricFiberCompatible roundThreeCylinderShrinkerMetric
      DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
      DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph := by
  intro x y hxy
  rcases DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_eq_iff.mp hxy with h | h
  · subst x
    cases hxy
    rfl
  · subst x
    let Phi := DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph
    have hcomp : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap ∘
        (Phi : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real → _) =
      DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap := by
      funext z
      exact DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_eq_iff.mpr (Or.inr rfl)
    exact localPushInner_eq_of_fiber_preserving_isometry
      roundThreeCylinderShrinkerMetric DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
      DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph Phi hcomp
      cylinderDiagonalDiffeomorph_pullbackMetric y

noncomputable def cylinderAntipodalQuotientMetric :
    SmoothRiemannianMetric ((𝓡 2).prod 𝓘(Real, Real))
      DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderAntipodalQuotient :=
  descendedMetric roundThreeCylinderShrinkerMetric
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalQuotientMap
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_isLocalDiffeomorph
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_surjective
    cylinderAntipodalQuotientMap_metricFiberCompatible

noncomputable def cylinderDiagonalQuotientMetric :
    SmoothRiemannianMetric ((𝓡 2).prod 𝓘(Real, Real))
      DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient :=
  descendedMetric roundThreeCylinderShrinkerMetric
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_surjective
    cylinderDiagonalQuotientMap_metricFiberCompatible

theorem localPullMetric_cylinderAntipodalQuotientMetric :
    localPullMetric cylinderAntipodalQuotientMetric
        DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalQuotientMap
        DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_isLocalDiffeomorph =
      roundThreeCylinderShrinkerMetric :=
  localPullMetric_descendedMetric roundThreeCylinderShrinkerMetric
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalQuotientMap
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_isLocalDiffeomorph
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_surjective
    cylinderAntipodalQuotientMap_metricFiberCompatible

theorem localPullMetric_cylinderDiagonalQuotientMetric :
    localPullMetric cylinderDiagonalQuotientMetric
        DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
        DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph =
      roundThreeCylinderShrinkerMetric :=
  localPullMetric_descendedMetric roundThreeCylinderShrinkerMetric
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_surjective
    cylinderDiagonalQuotientMap_metricFiberCompatible

theorem cylinderAntipodalQuotientMetric_complete :
    RiemannianMetricComplete cylinderAntipodalQuotientMetric :=
  RiemannianMetricComplete.of_coveringMap_localPullMetric
    roundThreeCylinderShrinkerMetric cylinderAntipodalQuotientMetric
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_isLocalDiffeomorph
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_isCoveringMap
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_surjective
    localPullMetric_cylinderAntipodalQuotientMetric
    roundThreeCylinderShrinkerMetric_complete

theorem cylinderDiagonalQuotientMetric_complete :
    RiemannianMetricComplete cylinderDiagonalQuotientMetric :=
  RiemannianMetricComplete.of_coveringMap_localPullMetric
    roundThreeCylinderShrinkerMetric cylinderDiagonalQuotientMetric
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isCoveringMap
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_surjective
    localPullMetric_cylinderDiagonalQuotientMetric
    roundThreeCylinderShrinkerMetric_complete

theorem cylinderDiagonalOrbitRel_iff_threeSphereAwayFromRealProjectivePunctureOrbitRel
    (x y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    MulAction.orbitRel DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroup _ x y ↔
      MulAction.orbitRel
        (realProjectiveSpaceAntipodalGroup
          (EuclideanSpace Real (Fin 4)))
        threeSphereAwayFromRealProjectivePuncture
        (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture x)
        (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture y) := by
  have hsource : MulAction.orbitRel DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroup _ x y ↔
      DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap x = DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap y :=
    ⟨Quotient.sound, Quotient.exact⟩
  have htarget :
      MulAction.orbitRel
          (realProjectiveSpaceAntipodalGroup
            (EuclideanSpace Real (Fin 4)))
          threeSphereAwayFromRealProjectivePuncture
          (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture x)
          (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture y) ↔
        realProjectiveSpaceQuotientMap
            ((twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture x :
              threeSphereAwayFromRealProjectivePuncture) :
                Metric.sphere (0 : EuclideanSpace Real (Fin 4)) 1) =
          realProjectiveSpaceQuotientMap
            ((twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture y :
              threeSphereAwayFromRealProjectivePuncture) :
                Metric.sphere (0 : EuclideanSpace Real (Fin 4)) 1) := by
    rw [SubMulAction.orbitRel_of_subMul]
    change MulAction.orbitRel
        (realProjectiveSpaceAntipodalGroup
          (EuclideanSpace Real (Fin 4)))
        (Metric.sphere (0 : EuclideanSpace Real (Fin 4)) 1)
        ((twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture x :
          threeSphereAwayFromRealProjectivePuncture) :
            Metric.sphere (0 : EuclideanSpace Real (Fin 4)) 1)
        ((twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture y :
          threeSphereAwayFromRealProjectivePuncture) :
            Metric.sphere (0 : EuclideanSpace Real (Fin 4)) 1) ↔ _
    exact ⟨Quotient.sound, Quotient.exact⟩
  rw [hsource, htarget, DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_eq_iff,
    realProjectiveSpaceQuotientMap_eq_iff]
  constructor
  · rintro (rfl | hxy)
    · exact Or.inl rfl
    · right
      rw [hxy, DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph_apply]
      exact congrArg Subtype.val
        (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture_diagonal y)
  · rintro (hxy | hxy)
    · left
      apply twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture.injective
      exact Subtype.ext hxy
    · right
      apply twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture.injective
      apply Subtype.ext
      apply Subtype.ext
      rw [DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph_apply, DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonal_apply,
        twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture_diagonal]
      exact hxy

noncomputable def
    cylinderDiagonalQuotientHomeomorphThreeSphereAwayFromRealProjectivePunctureQuotient :
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₜ
      ThreeSphereAwayFromRealProjectivePunctureQuotient :=
  Homeomorph.Quotient.congr
    twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture
    cylinderDiagonalOrbitRel_iff_threeSphereAwayFromRealProjectivePunctureOrbitRel

noncomputable def cylinderDiagonalQuotientHomeomorph :
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₜ PuncturedRealProjectiveThreeSpace :=
  cylinderDiagonalQuotientHomeomorphThreeSphereAwayFromRealProjectivePunctureQuotient.trans
    threeSphereAwayFromRealProjectivePunctureQuotientHomeomorph

theorem cylinderDiagonalQuotientHomeomorph_apply
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    cylinderDiagonalQuotientHomeomorph (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap x) =
      ⟨realProjectiveSpaceQuotientMap
          ((twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture x :
            threeSphereAwayFromRealProjectivePuncture) :
              Metric.sphere (0 : EuclideanSpace Real (Fin 4)) 1),
        (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture x).2⟩ :=
  rfl

theorem cylinderDiagonalQuotientHomeomorph_symm_apply
    (z : threeSphereAwayFromRealProjectivePuncture) :
    cylinderDiagonalQuotientHomeomorph.symm
        ⟨realProjectiveSpaceQuotientMap z.1, z.2⟩ =
      DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
        (twoSphereProdRealHomeomorphThreeSphereAwayFromRealProjectivePuncture.symm z) := by
  apply cylinderDiagonalQuotientHomeomorph.injective
  rw [Homeomorph.apply_symm_apply,
    cylinderDiagonalQuotientHomeomorph_apply,
    Homeomorph.apply_symm_apply]

theorem cylinderAntipodalPotential_respects
    {x y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real}
    (hxy : MulAction.orbitRel DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroup _ x y) :
    roundThreeCylinderShrinkerPotential x =
      roundThreeCylinderShrinkerPotential y := by
  rcases hxy with ⟨psi, rfl⟩
  rcases DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroup_eq_one_or_generator psi with h | h
  · change roundThreeCylinderShrinkerPotential (psi.1 y) = _
    rw [h]
    rfl
  · change roundThreeCylinderShrinkerPotential (psi.1 y) = _
    rw [h]
    exact cylinderAntipodal_potential y

theorem cylinderDiagonalPotential_respects
    {x y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real}
    (hxy : MulAction.orbitRel DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroup _ x y) :
    roundThreeCylinderShrinkerPotential x =
      roundThreeCylinderShrinkerPotential y := by
  rcases hxy with ⟨psi, rfl⟩
  rcases DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroup_eq_one_or_generator psi with h | h
  · change roundThreeCylinderShrinkerPotential (psi.1 y) = _
    rw [h]
    rfl
  · change roundThreeCylinderShrinkerPotential (psi.1 y) = _
    rw [h]
    exact cylinderDiagonal_potential y

noncomputable def cylinderAntipodalQuotientPotentialFn :
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderAntipodalQuotient → Real :=
  Quotient.lift roundThreeCylinderShrinkerPotential
    (fun _ _ h => cylinderAntipodalPotential_respects h)

noncomputable def cylinderDiagonalQuotientPotentialFn :
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient → Real :=
  Quotient.lift roundThreeCylinderShrinkerPotential
    (fun _ _ h => cylinderDiagonalPotential_respects h)

noncomputable def cylinderAntipodalQuotientPotential :
    C^∞⟮(𝓡 2).prod 𝓘(Real, Real), DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderAntipodalQuotient; Real⟯ :=
  ⟨cylinderAntipodalQuotientPotentialFn,
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_isLocalDiffeomorph.contMDiff_of_comp_of_surjective
      DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_surjective (by
        have heq : cylinderAntipodalQuotientPotentialFn ∘
            DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalQuotientMap = roundThreeCylinderShrinkerPotential := by
          funext x
          rfl
        rw [heq]
        exact roundThreeCylinderShrinkerPotential.contMDiff)⟩

noncomputable def cylinderDiagonalQuotientPotential :
    C^∞⟮(𝓡 2).prod 𝓘(Real, Real), DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient; Real⟯ :=
  ⟨cylinderDiagonalQuotientPotentialFn,
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph.contMDiff_of_comp_of_surjective
      DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_surjective (by
        have heq : cylinderDiagonalQuotientPotentialFn ∘
            DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap = roundThreeCylinderShrinkerPotential := by
          funext x
          rfl
        rw [heq]
        exact roundThreeCylinderShrinkerPotential.contMDiff)⟩

theorem cylinderAntipodalQuotientPotential_apply
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    cylinderAntipodalQuotientPotential (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalQuotientMap x) =
      roundThreeCylinderShrinkerPotential x :=
  rfl

theorem cylinderDiagonalQuotientPotential_apply
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    cylinderDiagonalQuotientPotential (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap x) =
      roundThreeCylinderShrinkerPotential x :=
  rfl

theorem cylinderDiagonalQuotientPotential_continuous :
    Continuous cylinderDiagonalQuotientPotential := by
  exact cylinderDiagonalQuotientPotential.contMDiff.continuous

theorem normalizedGradientRicciSoliton_cylinderAntipodalQuotient :
    normalizedGradientRicciSoliton cylinderAntipodalQuotientMetric
      cylinderAntipodalQuotientPotential :=
  normalizedGradientRicciSoliton_of_surjective_localPullMetric
    normalizedGradientRicciSoliton_roundThreeCylinder
    cylinderAntipodalQuotientMetric_complete
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_isLocalDiffeomorph
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_surjective
    localPullMetric_cylinderAntipodalQuotientMetric
    (fun x ↦ (cylinderAntipodalQuotientPotential_apply x).symm)

theorem normalizedGradientRicciSoliton_cylinderDiagonalQuotient :
    normalizedGradientRicciSoliton cylinderDiagonalQuotientMetric
      cylinderDiagonalQuotientPotential :=
  normalizedGradientRicciSoliton_of_surjective_localPullMetric
    normalizedGradientRicciSoliton_roundThreeCylinder
    cylinderDiagonalQuotientMetric_complete
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_surjective
    localPullMetric_cylinderDiagonalQuotientMetric
    (fun x ↦ (cylinderDiagonalQuotientPotential_apply x).symm)

theorem cylinderAntipodalToRealProjectivePlaneProduct_respects
    {x y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real}
    (hxy : MulAction.orbitRel DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroup _ x y) :
    (realProjectivePlaneQuotientMap x.1, x.2) =
      (realProjectivePlaneQuotientMap y.1, y.2) := by
  rcases hxy with ⟨psi, rfl⟩
  rcases DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroup_eq_one_or_generator psi with hpsi | hpsi
  · change (realProjectivePlaneQuotientMap (psi.1 y).1, (psi.1 y).2) = _
    rw [hpsi]
    rfl
  · change (realProjectivePlaneQuotientMap (psi.1 y).1, (psi.1 y).2) = _
    rw [hpsi]
    rw [Diffeomorph.coe_toEquiv, DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalDiffeomorph_apply]
    apply Prod.ext
    · rw [realProjectivePlaneQuotientMap_eq_iff]
      right
      exact realProjectivePlaneAntipodalHomeomorph_coe y.1
    · rfl

def cylinderAntipodalToRealProjectivePlaneProduct :
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderAntipodalQuotient → RealProjectivePlane × Real :=
  Quotient.lift
    (fun x => (realProjectivePlaneQuotientMap x.1, x.2))
    (fun _ _ hxy =>
      cylinderAntipodalToRealProjectivePlaneProduct_respects hxy)

theorem realProjectivePlaneProductToCylinderAntipodal_respects
    (s : Real) {x y : Metric.sphere
      (0 : EuclideanSpace Real (Fin 3)) 1}
    (hxy : MulAction.orbitRel realProjectivePlaneAntipodalGroup _ x y) :
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalQuotientMap (x, s) =
      DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalQuotientMap (y, s) := by
  have hquotient : realProjectivePlaneQuotientMap x =
      realProjectivePlaneQuotientMap y :=
    Quotient.sound hxy
  rw [realProjectivePlaneQuotientMap_eq_iff] at hquotient
  rcases hquotient with rfl | hxy
  · rfl
  · rw [DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_eq_iff]
    right
    rw [DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalDiffeomorph_apply]
    apply Prod.ext
    · exact Subtype.ext hxy
    · rfl

def realProjectivePlaneProductToCylinderAntipodal :
    RealProjectivePlane × Real → DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderAntipodalQuotient :=
  fun q => Quotient.lift
    (fun x => DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalQuotientMap (x, q.2))
    (fun _ _ hxy =>
      realProjectivePlaneProductToCylinderAntipodal_respects q.2 hxy) q.1

noncomputable def cylinderAntipodalQuotientEquivRealProjectivePlaneProd :
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderAntipodalQuotient ≃ RealProjectivePlane × Real where
  toFun := cylinderAntipodalToRealProjectivePlaneProduct
  invFun := realProjectivePlaneProductToCylinderAntipodal
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ x => rfl
  right_inv q := by
    rcases q with ⟨q, s⟩
    induction q using Quotient.inductionOn with
    | _ x => rfl

theorem cylinderAntipodalToRealProjectivePlaneProduct_continuous :
    Continuous cylinderAntipodalToRealProjectivePlaneProduct := by
  exact ((continuous_quotient_mk'.comp continuous_fst).prodMk
    continuous_snd).quotient_lift
      (fun x y hxy =>
        cylinderAntipodalToRealProjectivePlaneProduct_respects hxy)

theorem realProjectivePlaneProductToCylinderAntipodal_continuous :
    Continuous realProjectivePlaneProductToCylinderAntipodal := by
  let qmap : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real →
      RealProjectivePlane × Real :=
    Prod.map realProjectivePlaneQuotientMap id
  have hqmap : IsOpenQuotientMap qmap :=
    realProjectivePlaneQuotientMap_isOpenQuotientMap.prodMap
      IsOpenQuotientMap.id
  rw [hqmap.isQuotientMap.continuous_iff]
  convert continuous_quotient_mk' using 1
  ext x
  rfl

noncomputable def cylinderAntipodalQuotientHomeomorph :
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderAntipodalQuotient ≃ₜ RealProjectivePlane × Real where
  toEquiv := cylinderAntipodalQuotientEquivRealProjectivePlaneProd
  continuous_toFun :=
    cylinderAntipodalToRealProjectivePlaneProduct_continuous
  continuous_invFun :=
    realProjectivePlaneProductToCylinderAntipodal_continuous

theorem cylinderAntipodalQuotientHomeomorph_apply
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
    cylinderAntipodalQuotientHomeomorph
        (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalQuotientMap x) =
      (realProjectivePlaneQuotientMap x.1, x.2) :=
  rfl

theorem cylinderAntipodalQuotientHomeomorph_symm_apply
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) (s : Real) :
    cylinderAntipodalQuotientHomeomorph.symm
        (realProjectivePlaneQuotientMap x, s) =
      DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalQuotientMap (x, s) :=
  rfl

theorem noncompactSpace_orbitRelQuotient_of_roundThreeCylinderShrinkerPotential_invariant
    {Gamma : Type*} [Group Gamma]
    [MulAction Gamma
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)]
    (hpotential : ∀ (gamma : Gamma) x,
      roundThreeCylinderShrinkerPotential (gamma • x) =
        roundThreeCylinderShrinkerPotential x) :
    NoncompactSpace (MulAction.orbitRel.Quotient Gamma
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)) := by
  apply DifferentialGeometry.noncompactSpace_orbitQuotient_of_unbounded_invariant
    (f := roundThreeCylinderShrinkerPotential)
    roundThreeCylinderShrinkerPotential.contMDiff.continuous hpotential
  intro C
  let y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩
  refine ⟨(y, 2 * (|C| + 1)), ?_⟩
  rw [roundThreeCylinderShrinkerPotential_apply]
  nlinarith [abs_nonneg C, le_abs_self C]

def roundThreeCylinderSolitonAutomorphism
    (psi : Equiv.Perm
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)) : Prop :=
  ∃ Phi :
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)
        ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
          Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real,
    Phi.toEquiv = psi ∧
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric roundThreeCylinderShrinkerMetric Phi =
        roundThreeCylinderShrinkerMetric ∧
      ∀ x, roundThreeCylinderShrinkerPotential (Phi x) =
        roundThreeCylinderShrinkerPotential x

theorem noncompactSpace_orbitRelQuotient_of_roundThreeCylinderSolitonAutomorphism
    (Gamma : Subgroup (Equiv.Perm
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)))
    (hsoliton : ∀ gamma : Gamma,
      roundThreeCylinderSolitonAutomorphism gamma.1) :
    NoncompactSpace (MulAction.orbitRel.Quotient Gamma
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)) := by
  apply noncompactSpace_orbitRelQuotient_of_roundThreeCylinderShrinkerPotential_invariant
  intro gamma x
  obtain ⟨Phi, hPhi, _, hpotential⟩ := hsoliton gamma
  change roundThreeCylinderShrinkerPotential (gamma.1 x) = _
  rw [← hPhi]
  exact hpotential x

private theorem roundTwoSphereDiffeomorph_action_apply_cases
    (G : Type*) [Group G]
    (phi : G → (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1
      ≃ₘ⟮𝓡 2, 𝓡 2⟯ Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1))
    (hmetric : ∀ g, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric roundTwoSphereShrinkerMetric (phi g) =
      roundTwoSphereShrinkerMetric)
    (hone : ∀ x, phi 1 x = x)
    (hmul : ∀ g d x, phi (g * d) x = phi g (phi d x))
    (hfree : ∀ g x, phi g x = x → g = 1)
    (g : G) :
    (∀ x, phi g x = x) ∨ (∀ x, phi g x = -x) := by
  classical
  let : Fact
      (Module.finrank Real (EuclideanSpace Real (Fin 3)) = 2 + 1) :=
    ⟨by simp⟩
  obtain ⟨rho, hrho⟩ := orth_rep_of_iso
    (E := EuclideanSpace Real (Fin 3)) (n := 2)
    phi (by norm_num) hone hmul (by
      intro g x v w
      have h := DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner
        roundTwoSphereShrinkerMetric (phi g) x v w
      rw [hmetric g] at h
      simp only [roundTwoSphereShrinkerMetric, roundSphereShrinkerMetric,
        scaleMetric_inner] at h
      exact mul_left_cancel₀
        (ne_of_gt (sq_pos_of_pos (roundSphereShrinkerRadius_pos (n := 2) (by decide))))
        h)
  have hfree' : ∀ (g : G)
      (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1),
      DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (rho g) x = x → g = 1 := by
    intro g x hx
    apply hfree g x
    rw [← hrho g]
    exact hx
  rcases orth_rep_apply_eq_one_or_neg_of_free_sphere_action rho hfree' g with hρ | hρ
  · left
    intro x
    rw [← hrho g, hρ]
    apply Subtype.ext
    rfl
  · right
    intro x
    rw [← hrho g, hρ]
    apply Subtype.ext
    rfl

private theorem roundThreeCylinderDiffeomorph_apply_cases
    (Phi : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)
    (hpotential : ∀ x, roundThreeCylinderShrinkerPotential (Phi x) =
      roundThreeCylinderShrinkerPotential x)
    (hmetric : DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric roundThreeCylinderShrinkerMetric Phi =
      roundThreeCylinderShrinkerMetric) :
    (∀ x, Phi x = (roundThreeCylinderCentralSliceDiffeomorph Phi hpotential x.1, x.2)) ∨
      (∀ x, Phi x = (roundThreeCylinderCentralSliceDiffeomorph Phi hpotential x.1, -x.2)) := by
  rcases roundThreeCylinderDiffeomorph_eq_prodCongr_refl_or_neg
    Phi hpotential hmetric with hnormal | hnormal
  · left
    intro x
    exact congrArg (fun f : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real => f x) hnormal
  · right
    intro x
    exact congrArg (fun f : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)
      ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), (𝓡 2).prod 𝓘(Real, Real)⟯
        Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real => f x) hnormal

private theorem roundThreeCylinderSolitonAutomorphism_mem_cases
    (Gamma : Subgroup (Equiv.Perm
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)))
    (hsoliton : ∀ gamma : Gamma,
      roundThreeCylinderSolitonAutomorphism gamma.1)
    (hfree : ∀ (gamma : Gamma)
      (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real),
      gamma.1 x = x → gamma = 1)
    (gamma : Gamma) :
    gamma.1 = 1 ∨
      gamma.1 = DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalDiffeomorph.toEquiv ∨
      gamma.1 = DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph.toEquiv := by
  classical
  choose Phi hPhiEquiv hPhiMetric hPhiPotential using hsoliton
  have hPhiApply (g : Gamma) (x : Metric.sphere
      (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :
      Phi g x = g.1 x :=
    congrArg (fun e : Equiv.Perm
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) => e x)
      (hPhiEquiv g)
  let phi (g : Gamma) :=
    roundThreeCylinderCentralSliceDiffeomorph (Phi g) (hPhiPotential g)
  have hcentral (g : Gamma)
      (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) :
      g.1 (x, 0) = (phi g x, 0) :=
    (hPhiApply g (x, 0)).symm.trans
      (roundThreeCylinderCentralSliceDiffeomorph_apply
        (Phi g) (hPhiPotential g) x)
  have hphiOne (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) :
      phi 1 x = x :=
    (congrArg Prod.fst (hcentral 1 x)).symm
  have hphiMul (g d : Gamma)
      (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1) :
      phi (g * d) x = phi g (phi d x) := by
    have h := hcentral (g * d) x
    change g.1 (d.1 (x, 0)) = _ at h
    rw [hcentral d x, hcentral g (phi d x)] at h
    exact (congrArg Prod.fst h).symm
  have hphiFree (g : Gamma)
      (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1)
      (hx : phi g x = x) : g = 1 :=
    hfree g (x, 0) ((hcentral g x).trans (Prod.ext hx rfl))
  have hcase := roundTwoSphereDiffeomorph_action_apply_cases
    Gamma phi
    (fun g => roundThreeCylinderCentralSliceDiffeomorph_pullbackMetric
      (Phi g) (hPhiPotential g) (hPhiMetric g))
    hphiOne hphiMul hphiFree gamma
  rcases hcase with hidentity | hantipodal
  · let y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩
    have hg := hphiFree gamma y (hidentity y)
    subst gamma
    exact Or.inl rfl
  · rcases roundThreeCylinderDiffeomorph_apply_cases
      (Phi gamma) (hPhiPotential gamma) (hPhiMetric gamma) with hnormal | hnormal
    · right; left
      apply Equiv.ext
      intro x
      change gamma.1 x = DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalDiffeomorph x
      rw [← hPhiApply gamma x, hnormal x, DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalDiffeomorph_apply]
      exact Prod.ext (hantipodal x.1) rfl
    · right; right
      apply Equiv.ext
      intro x
      change gamma.1 x = DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph x
      rw [← hPhiApply gamma x, hnormal x, DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph_apply]
      exact Prod.ext (hantipodal x.1) rfl

theorem roundThreeCylinderSolitonAutomorphism_subgroup_eq_bot_or_antipodal_or_diagonal
    (Gamma : Subgroup (Equiv.Perm
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)))
    (hsoliton : ∀ gamma : Gamma,
      roundThreeCylinderSolitonAutomorphism gamma.1)
    (hfree : ∀ (gamma : Gamma)
      (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real),
      gamma.1 x = x → gamma = 1) :
    Gamma = ⊥ ∨ Gamma = DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroup ∨
      Gamma = DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroup := by
  classical
  have hnotBoth : ∀ (ha : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalDiffeomorph.toEquiv ∈ Gamma)
      (hd : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph.toEquiv ∈ Gamma), False := by
    intro ha hd
    let ga : Gamma := ⟨DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalDiffeomorph.toEquiv, ha⟩
    let gd : Gamma := ⟨DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph.toEquiv, hd⟩
    let y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩
    have hfix : (ga * gd).1 (y, 0) = (y, 0) := by
      change ga.1 (gd.1 (y, 0)) = (y, 0)
      change DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalDiffeomorph.toEquiv
          (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph.toEquiv (y, 0)) = (y, 0)
      rw [Diffeomorph.coe_toEquiv, Diffeomorph.coe_toEquiv,
        DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph_apply, DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalDiffeomorph_apply]
      simp [DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodal, DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonal]
    have hprod : ga * gd = 1 := hfree (ga * gd) (y, 0) hfix
    have hact := congrArg (fun gamma : Gamma => gamma.1 (y, 1)) hprod
    change ga.1 (gd.1 (y, 1)) = (y, 1) at hact
    change DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalDiffeomorph.toEquiv
        (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph.toEquiv (y, 1)) = (y, 1) at hact
    rw [Diffeomorph.coe_toEquiv, Diffeomorph.coe_toEquiv,
      DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph_apply, DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalDiffeomorph_apply] at hact
    have hsnd := congrArg Prod.snd hact
    simp [DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodal, DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonal] at hsnd
    norm_num at hsnd
  by_cases ha : ∃ gamma : Gamma,
      gamma.1 = DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalDiffeomorph.toEquiv
  · obtain ⟨gammaA, hgammaA⟩ := ha
    have ha_mem : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalDiffeomorph.toEquiv ∈ Gamma := by
      simpa [hgammaA] using gammaA.property
    have hnotD : ∀ gamma : Gamma,
        gamma.1 ≠ DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph.toEquiv := by
      intro gamma hgamma
      apply hnotBoth ha_mem
      simpa [hgamma] using gamma.property
    right; left
    apply le_antisymm
    · intro gamma hgamma
      change gamma ∈ Subgroup.zpowers DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalDiffeomorph.toEquiv
      rcases roundThreeCylinderSolitonAutomorphism_mem_cases
        Gamma hsoliton hfree ⟨gamma, hgamma⟩ with h1 | ha' | hd'
      · change gamma = 1 at h1
        rw [h1]
        exact Subgroup.one_mem _
      · change gamma = DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalDiffeomorph.toEquiv at ha'
        rw [ha']
        exact Subgroup.mem_zpowers _
      · exact (hnotD ⟨gamma, hgamma⟩ hd').elim
    · change Subgroup.zpowers DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalDiffeomorph.toEquiv ≤ Gamma
      exact Subgroup.zpowers_le.mpr ha_mem
  · by_cases hd : ∃ gamma : Gamma,
        gamma.1 = DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph.toEquiv
    · obtain ⟨gammaD, hgammaD⟩ := hd
      have hd_mem : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph.toEquiv ∈ Gamma := by
        simpa [hgammaD] using gammaD.property
      have hnotA : ∀ gamma : Gamma,
          gamma.1 ≠ DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalDiffeomorph.toEquiv := by
        intro gamma hgamma
        exact ha ⟨gamma, hgamma⟩
      right; right
      apply le_antisymm
      · intro gamma hgamma
        change gamma ∈ Subgroup.zpowers DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph.toEquiv
        rcases roundThreeCylinderSolitonAutomorphism_mem_cases
          Gamma hsoliton hfree ⟨gamma, hgamma⟩ with h1 | ha' | hd'
        · change gamma = 1 at h1
          rw [h1]
          exact Subgroup.one_mem _
        · exact (hnotA ⟨gamma, hgamma⟩ ha').elim
        · change gamma = DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph.toEquiv at hd'
          rw [hd']
          exact Subgroup.mem_zpowers _
      · change Subgroup.zpowers DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph.toEquiv ≤ Gamma
        exact Subgroup.zpowers_le.mpr hd_mem
    · left
      apply (Subgroup.eq_bot_iff_forall Gamma).mpr
      intro gamma hgamma
      rcases roundThreeCylinderSolitonAutomorphism_mem_cases
        Gamma hsoliton hfree ⟨gamma, hgamma⟩ with h1 | ha' | hd'
      · change gamma = 1 at h1
        exact h1
      · exact (ha ⟨⟨gamma, hgamma⟩, ha'⟩).elim
      · exact (hd ⟨⟨gamma, hgamma⟩, hd'⟩).elim

theorem roundThreeCylinderSolitonAutomorphism_subgroup_eq_trichotomy
    (Gamma : Subgroup (Equiv.Perm
      (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)))
    (hsoliton : ∀ gamma : Gamma,
      roundThreeCylinderSolitonAutomorphism gamma.1)
    (hfree : ∀ (gamma : Gamma)
      (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real),
      gamma.1 x = x → gamma = 1) :
    (Gamma = ⊥ ∧ Gamma ≠ DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroup ∧
      Gamma ≠ DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroup) ∨
    (Gamma = DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroup ∧ Gamma ≠ ⊥ ∧
      Gamma ≠ DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroup) ∨
    (Gamma = DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroup ∧ Gamma ≠ ⊥ ∧
      Gamma ≠ DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroup) := by
  rcases
      roundThreeCylinderSolitonAutomorphism_subgroup_eq_bot_or_antipodal_or_diagonal
        Gamma hsoliton hfree with hGamma | hGamma | hGamma
  · subst Gamma
    exact Or.inl ⟨rfl, DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroup_ne_bot.symm,
      DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroup_ne_bot.symm⟩
  · subst Gamma
    exact Or.inr (Or.inl ⟨rfl, DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroup_ne_bot,
      DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroup_ne_cylinderDiagonalGroup⟩)
  · subst Gamma
    exact Or.inr (Or.inr ⟨rfl, DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalGroup_ne_bot,
      DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalGroup_ne_cylinderDiagonalGroup.symm⟩)

end DifferentialGeometry.Geometry
