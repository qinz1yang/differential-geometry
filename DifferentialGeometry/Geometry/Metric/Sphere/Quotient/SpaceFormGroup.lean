module

public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.Descent
public import DifferentialGeometry.Topology.Manifold.SphereIsometryOrientation
public import DifferentialGeometry.Topology.ThreeManifold.StandardFactors
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Notation.Defs
import all Mathlib.Algebra.Ring.Commute
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

@[expose] public section

noncomputable section

open Bundle Manifold Metric Module
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry

universe u

abbrev SpaceFormGroup.RoundSphereE4 := EuclideanSpace ℝ (Fin 4)
abbrev SpaceFormGroup.RoundSphereS3 := sphere (0 : SpaceFormGroup.RoundSphereE4) 1

namespace Geometry

theorem linearIsometryEquiv_det_eq_one_of_fixed_point_free
    (e : SpaceFormGroup.RoundSphereE4 ≃ₗᵢ[ℝ] SpaceFormGroup.RoundSphereE4)
    (hfree : ∀ x : SpaceFormGroup.RoundSphereS3, DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) e x ≠ x) :
    LinearMap.det (e.toLinearEquiv : SpaceFormGroup.RoundSphereE4 →ₗ[ℝ] SpaceFormGroup.RoundSphereE4) = 1 := by
  classical
  let b := stdOrthonormalBasis ℝ SpaceFormGroup.RoundSphereE4
  let f : Module.End ℝ SpaceFormGroup.RoundSphereE4 := e.toLinearEquiv.toLinearMap
  let A : Matrix (Fin (finrank ℝ SpaceFormGroup.RoundSphereE4)) (Fin (finrank ℝ SpaceFormGroup.RoundSphereE4)) ℝ :=
    LinearMap.toMatrix b.toBasis b.toBasis f
  have horth : A ∈ Matrix.orthogonalGroup (Fin (finrank ℝ SpaceFormGroup.RoundSphereE4)) ℝ :=
    e.toMatrix_mem_unitaryGroup b b
  have hAtA : A.transpose * A = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin (finrank ℝ SpaceFormGroup.RoundSphereE4)) ℝ).mp horth
  have hcard : Fintype.card (Fin (finrank ℝ SpaceFormGroup.RoundSphereE4)) = 4 := by
    simp [SpaceFormGroup.RoundSphereE4]
  have hdet : A.det = 1 ∨ A.det = -1 := by
    rw [← sq_eq_one_iff]
    simpa [unitary, sq] using! Matrix.det_of_mem_unitary horth
  have hne : A.det ≠ -1 := by
    intro hdetneg
    have hdet_sub : (A - 1).det = 0 := by
      have hident : (A - 1).transpose * A = -(A - 1) := by
        rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul, hAtA]
        ext i j
        simp
      have hneg : (-(A - 1)).det = (A - 1).det := by
        rw [Matrix.det_neg]
        have hpow : ((-1 : ℝ) ^ Fintype.card (Fin (finrank ℝ SpaceFormGroup.RoundSphereE4))) = 1 := by
          rw [hcard]
          norm_num
        rw [hpow, one_mul]
      have h := congrArg Matrix.det hident
      rw [Matrix.det_mul, hneg, Matrix.det_transpose, hdetneg] at h
      linarith
    have hfdet : LinearMap.det (f - 1) = 0 := by
      rw [← LinearMap.det_toMatrix b.toBasis]
      have hmap : LinearMap.toMatrix b.toBasis b.toBasis (f - 1) = A - 1 := by
        simpa only [A, LinearEquiv.coe_coe, LinearMap.toMatrix_one] using
          (LinearMap.toMatrix b.toBasis b.toBasis).toLinearMap.map_sub f 1
      rw [hmap]
      exact hdet_sub
    obtain ⟨v, hv, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hfdet)
    have hv' : f v - v = 0 := hv
    have hev : e v = v := by
      change e.toLinearEquiv v - v = 0 at hv'
      exact sub_eq_zero.mp hv'
    let x : SpaceFormGroup.RoundSphereS3 :=
      ⟨‖v‖⁻¹ • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul]
        simp [hv_ne]⟩
    apply hfree x
    apply Subtype.ext
    change e (‖v‖⁻¹ • v) = ‖v‖⁻¹ • v
    rw [map_smul, hev]
  have hA1 : A.det = 1 := by
    rcases hdet with h | h
    · exact h
    · exact absurd h hne
  have : LinearMap.det f = A.det := by simp only [A, LinearMap.det_toMatrix]
  change LinearMap.det f = 1
  rw [this, hA1]

theorem sphereDiffeo_preservesOrientation_of_fixed_point_free
    (e : SpaceFormGroup.RoundSphereE4 ≃ₗᵢ[ℝ] SpaceFormGroup.RoundSphereE4)
    (hfree : ∀ x : SpaceFormGroup.RoundSphereS3, DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) e x ≠ x) :
    (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) e).preservesOrientation
      (sphereOrientation 3 (by decide)) (sphereOrientation 3 (by decide)) :=
  DifferentialGeometry.Topology.Manifold.sphereDiffeo_preservesOrientation_of_det_eq_one e
    (linearIsometryEquiv_det_eq_one_of_fixed_point_free e hfree)

theorem roundSphereQuotient_subgroup_finite
    (D : RoundSphereQuotient (SpaceFormGroup.RoundSphereE4) 3) :
    Finite ↥(D.ρ.range) :=
  Finite.of_surjective (fun γ : D.Γ => (⟨D.ρ γ, ⟨γ, rfl⟩⟩ : ↥(D.ρ.range)))
    (fun g => by
      obtain ⟨γ, hγ⟩ := g.2
      exact ⟨γ, Subtype.ext hγ⟩)

noncomputable def sphericalSpaceFormGroupOfRoundSphereQuotient
    (D : RoundSphereQuotient (SpaceFormGroup.RoundSphereE4) 3) :
    Topology.SphericalSpaceFormGroup where
  group := D.ρ.range
  finite := roundSphereQuotient_subgroup_finite D
  positive := by
    intro γ
    obtain ⟨γ₀, hγ₀⟩ := γ.2
    rw [← hγ₀]
    by_cases h1 : γ₀ = 1
    · subst h1
      rw [map_one]
      exact DifferentialGeometry.Topology.Manifold.sphereDiffeo_preservesOrientation_of_det_eq_one _ (by
        change LinearMap.det (1 : SpaceFormGroup.RoundSphereE4 →ₗ[ℝ] SpaceFormGroup.RoundSphereE4) = 1
        exact LinearMap.det_id)
    · exact sphereDiffeo_preservesOrientation_of_fixed_point_free _
        (fun x hx => h1 (D.action_free γ₀ x hx))
  free := by
    intro γ x hγx
    obtain ⟨γ₀, hγ₀⟩ := γ.2
    have hx : DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) (D.ρ γ₀) x = x := by
      rw [hγ₀]
      exact hγx
    have h1 : γ₀ = 1 := D.action_free γ₀ x hx
    exact Subtype.ext (by rw [← hγ₀, h1, map_one]; rfl)

variable (D : RoundSphereQuotient (SpaceFormGroup.RoundSphereE4) 3)

theorem orbitMk_eq_iff (x y : SpaceFormGroup.RoundSphereS3) :
    (sphericalSpaceFormGroupOfRoundSphereQuotient D).projection x =
        (sphericalSpaceFormGroupOfRoundSphereQuotient D).projection y ↔
      ∃ γ : D.Γ, DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 3) (D.ρ γ) x = y := by
  rw [Topology.SphericalSpaceFormGroup.projection_eq_iff]
  constructor
  · rintro ⟨γ, hγ⟩
    obtain ⟨γ₀, hγ₀⟩ := γ.2
    exact ⟨γ₀, by rw [← hγ₀] at hγ; exact hγ⟩
  · rintro ⟨γ₀, hγ₀⟩
    exact ⟨⟨D.ρ γ₀, ⟨γ₀, rfl⟩⟩, hγ₀⟩

noncomputable def orbitToQuotient :
    (sphericalSpaceFormGroupOfRoundSphereQuotient D).Orbit → D.Q :=
  Quotient.lift D.proj (fun a b hab => by
    obtain ⟨γ₀, hγ₀⟩ := (orbitMk_eq_iff D a b).mp (Quotient.sound hab)
    rw [← hγ₀]
    exact (D.proj_smul γ₀ a).symm)

theorem orbitToQuotient_projection (x : SpaceFormGroup.RoundSphereS3) :
    orbitToQuotient D
      ((sphericalSpaceFormGroupOfRoundSphereQuotient D).projection x) = D.proj x :=
  rfl

theorem orbitToQuotient_contMDiff :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (orbitToQuotient D) :=
  IsLocalDiffeomorph.contMDiff_of_comp_of_surjective
    (Topology.SphericalSpaceFormGroup.projection_isLocalDiffeomorph
      (sphericalSpaceFormGroupOfRoundSphereQuotient D))
    (Topology.SphericalSpaceFormGroup.projection_surjective
      (sphericalSpaceFormGroupOfRoundSphereQuotient D))
    (by
      have h : (orbitToQuotient D) ∘
          (sphericalSpaceFormGroupOfRoundSphereQuotient D).projection = D.proj := by
        funext x
        exact orbitToQuotient_projection D x
      rw [h]
      exact D.proj_smooth)

theorem orbitToQuotient_surjective : Function.Surjective (orbitToQuotient D) := by
  intro q
  obtain ⟨x, hx⟩ := D.proj_surjective q
  exact ⟨(sphericalSpaceFormGroupOfRoundSphereQuotient D).projection x,
    by rw [orbitToQuotient_projection, hx]⟩

theorem orbitToQuotient_injective : Function.Injective (orbitToQuotient D) := by
  intro a b hab
  obtain ⟨x, rfl⟩ :=
    (Topology.SphericalSpaceFormGroup.projection_surjective
      (sphericalSpaceFormGroupOfRoundSphereQuotient D)) a
  obtain ⟨y, rfl⟩ :=
    (Topology.SphericalSpaceFormGroup.projection_surjective
      (sphericalSpaceFormGroupOfRoundSphereQuotient D)) b
  rw [orbitToQuotient_projection, orbitToQuotient_projection] at hab
  obtain ⟨γ₀, hγ₀⟩ := D.proj_eq_imp x y hab
  exact (orbitMk_eq_iff D x y).mpr ⟨γ₀, hγ₀⟩

theorem orbitToQuotient_isLocalDiffeomorph :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (orbitToQuotient D) := by
  classical
  intro q
  obtain ⟨x, rfl⟩ :=
    (Topology.SphericalSpaceFormGroup.projection_surjective
      (sphericalSpaceFormGroupOfRoundSphereQuotient D)) q
  let S := D.sectionAt (D.proj x)
  let ψ : D.Q → (sphericalSpaceFormGroupOfRoundSphereQuotient D).Orbit := fun r =>
    if hr : r ∈ S.baseNeighborhood then
      (sphericalSpaceFormGroupOfRoundSphereQuotient D).projection
        (S.toSphere ⟨r, hr⟩ : SpaceFormGroup.RoundSphereS3)
    else
      (sphericalSpaceFormGroupOfRoundSphereQuotient D).projection x
  have hψsmooth : ContMDiff (𝓡 3) (𝓡 3) ∞
      (fun r : S.baseNeighborhood =>
        (sphericalSpaceFormGroupOfRoundSphereQuotient D).projection
          (S.toSphere r : SpaceFormGroup.RoundSphereS3)) :=
    ((Topology.SphericalSpaceFormGroup.projection_isLocalDiffeomorph
        (sphericalSpaceFormGroupOfRoundSphereQuotient D)).contMDiff).comp
      S.toSphere_contMDiff
  have hψtarget : ∀ r ∈ (S.baseNeighborhood : Set D.Q),
      orbitToQuotient D (ψ r) = r := by
    intro r hr
    dsimp only [ψ]
    split_ifs with h
    · exact (orbitToQuotient_projection D _).trans (S.toSphere_proj _)
    · exact absurd hr h
  refine ⟨{
    toFun := orbitToQuotient D
    invFun := ψ
    source := (orbitToQuotient D) ⁻¹' (S.baseNeighborhood : Set D.Q)
    target := (S.baseNeighborhood : Set D.Q)
    map_source' := fun y hy => hy
    map_target' := fun r hr => by
      change orbitToQuotient D (ψ r) ∈ (S.baseNeighborhood : Set D.Q)
      rw [hψtarget r hr]
      exact hr
    left_inv' := fun y hy => orbitToQuotient_injective D (hψtarget _ hy)
    right_inv' := fun r hr => hψtarget r hr
    open_source := S.baseNeighborhood.isOpen.preimage
      (orbitToQuotient_contMDiff D).continuous
    open_target := S.baseNeighborhood.isOpen
    contMDiffOn_toFun := (orbitToQuotient_contMDiff D).contMDiffOn
    contMDiffOn_invFun := by
      intro r hr
      apply ContMDiffAt.contMDiffWithinAt
      rw [← contMDiffAt_subtype_iff (U := S.baseNeighborhood) (x := ⟨r, hr⟩)]
      refine hψsmooth.contMDiffAt.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq ?_)
      funext z
      dsimp only [ψ]
      split_ifs with h
      · exact congrArg (fun z : S.baseNeighborhood =>
          (sphericalSpaceFormGroupOfRoundSphereQuotient D).projection
            (S.toSphere z : SpaceFormGroup.RoundSphereS3)) (Subtype.ext rfl)
      · exact absurd z.2 h }, ?_, ?_⟩
  · change orbitToQuotient D
      ((sphericalSpaceFormGroupOfRoundSphereQuotient D).projection x) ∈
        (S.baseNeighborhood : Set D.Q)
    rw [orbitToQuotient_projection]
    exact S.mem_baseNeighborhood
  · intro y hy
    rfl

theorem orbitToQuotient_bijective : Function.Bijective (orbitToQuotient D) :=
  ⟨orbitToQuotient_injective D, orbitToQuotient_surjective D⟩

noncomputable def sphericalSpaceFormOrbitDiffeomorph :
    Diffeomorph (𝓡 3) (𝓡 3)
      (sphericalSpaceFormGroupOfRoundSphereQuotient D).Orbit D.Q ∞ :=
  (orbitToQuotient_isLocalDiffeomorph D).diffeomorphOfBijective
    (orbitToQuotient_bijective D)

theorem sphericalSpaceFormOrbitDiffeomorph_apply
    (x : (sphericalSpaceFormGroupOfRoundSphereQuotient D).Orbit) :
    sphericalSpaceFormOrbitDiffeomorph D x = orbitToQuotient D x := by
  change (orbitToQuotient_isLocalDiffeomorph D).diffeomorphOfBijective
    (orbitToQuotient_bijective D) x = orbitToQuotient D x
  rw [IsLocalDiffeomorph.diffeomorphOfBijective.eq_1]
  rfl

theorem exists_diffeomorph_sphericalSpaceFormOrbit_of_roundSphereQuotient
    {M : Topology.ClosedOrientedManifold.{u} 3}
    (e : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ D.Q) :
    ∃ G : Topology.SphericalSpaceFormGroup,
      Nonempty (Diffeomorph (𝓡 3) (𝓡 3) M.Carrier G.Orbit ∞) :=
  ⟨sphericalSpaceFormGroupOfRoundSphereQuotient D,
    ⟨e.trans (sphericalSpaceFormOrbitDiffeomorph D).symm⟩⟩

end Geometry

end DifferentialGeometry
