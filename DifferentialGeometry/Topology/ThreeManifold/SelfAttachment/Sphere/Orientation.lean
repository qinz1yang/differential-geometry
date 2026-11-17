module

public import DifferentialGeometry.Topology.Manifold.SmoothOrientationComparison
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationComposition
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Sphere.Interior
public import DifferentialGeometry.Topology.ThreeManifold.SphereTwoTimesCircleLift
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Nat
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Module.Connected
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.LinearAlgebra.Ray
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Order.IntermediateValue
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

abbrev Orientation.E3 := EuclideanSpace ℝ (Fin 3)
abbrev Orientation.E4 := EuclideanSpace ℝ (Fin 4)
abbrev Orientation.S2 := Metric.sphere (0 : Orientation.E3) 1
abbrev Orientation.S3 := Metric.sphere (0 : Orientation.E4) 1
abbrev Orientation.CollarModel := (𝓡 2).prod 𝓘(ℝ, ℝ)

variable (P : Orientation.S3) (a : Orientation.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Orientation.S2)
  (D : ℝ ≃ₘ[ℝ] ℝ) (hI : D '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1)
  (h0 : D 0 = 0) (h1 : D 1 = 1)
  (J : SphereMappingTorusIsotopy) (hJtarget : J.target = sphereSelfAttachmentMonodromy a)

theorem connectedSpace_sphereDoublePuncturedInteriorImage :
    ConnectedSpace (sphereDoublePuncturedInteriorImage P D hI) := by
  let _ : ConnectedSpace Orientation.S2 := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) (0 : Orientation.E3) (by norm_num))
  have hc : IsConnected (univ ×ˢ Ioo (0 : ℝ) 1 : Set (Orientation.S2 × ℝ)) :=
    isConnected_univ.prod (isConnected_Ioo zero_lt_one)
  let _ : ConnectedSpace DoubleCylinder.Interior := isConnected_iff_connectedSpace.mp hc
  exact (sphereDoublePuncturedInteriorDiffeomorph P D hI).toHomeomorph.connectedSpace_iff.mp inferInstance

theorem exists_sphereSelfAttachment_orientation_extending_core
    (hJ : ContMDiff Orientation.CollarModel (𝓡 2) ∞ (fun p : SphereTwo × ℝ => J.isotopy p.2 p.1))
    (hJi : ContMDiff Orientation.CollarModel (𝓡 2) ∞ (fun p : SphereTwo × ℝ => (J.isotopy p.2).symm p.1))
    (o : SmoothOrientation (𝓡 3) Orientation.S3) :
    let _ := sphereSelfAttachmentChartedSpace P a D hI h0 h1 J hJtarget
    let _ := sphereSelfAttachment_isManifold P a D hI h0 h1 J hJtarget
    let hc : IsLocalDiffeomorph (𝓡 3) Orientation.CollarModel ∞ (sphereSelfAttachmentCoreMap P a D hI) :=
      sphereSelfAttachmentCoreMap_isLocalDiffeomorph P a D hI h0 h1 J hJtarget hJ hJi
    ∃ O : SmoothOrientation Orientation.CollarModel (SphereSelfAttachment P a),
      ∀ x : sphereDoublePuncturedInteriorImage P D hI,
        tangentOrientationEquiv
          (hc.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (o.val x.val) =
          O.val (sphereSelfAttachmentCoreMap P a D hI x) := by
  let _ := sphereSelfAttachmentChartedSpace P a D hI h0 h1 J hJtarget
  let _ := sphereSelfAttachment_isManifold P a D hI h0 h1 J hJtarget
  let _ := connectedSpace_sphereDoublePuncturedInteriorImage P D hI
  let F : Diffeomorph Orientation.CollarModel ((𝓡 2).prod (𝓡 1)) (SphereSelfAttachment P a) SphereTwoTimesCircle ∞ :=
    sphereSelfAttachmentDiffeomorphSphereTwoTimesCircle P a D hI h0 h1 J hJtarget
  let OF := pullbackSmoothOrientation Orientation.CollarModel ((𝓡 2).prod (𝓡 1)) F F.contMDiff
    (fun x => (F.mfderivToContinuousLinearEquiv (by simp) x).bijective) sphereTwoTimesCircleSmoothOrientation
  let hc : IsLocalDiffeomorph (𝓡 3) Orientation.CollarModel ∞ (sphereSelfAttachmentCoreMap P a D hI) :=
    sphereSelfAttachmentCoreMap_isLocalDiffeomorph P a D hI h0 h1 J hJtarget hJ hJi
  let hbij : ∀ x, Bijective (mfderiv (𝓡 3) Orientation.CollarModel (sphereSelfAttachmentCoreMap P a D hI) x) := by
    intro x
    exact (hc.mfderivToContinuousLinearEquiv (by simp) x).bijective
  let Oc := pullbackSmoothOrientation (𝓡 3) Orientation.CollarModel (sphereSelfAttachmentCoreMap P a D hI)
    hc.contMDiff hbij OF
  let oU := restrictSmoothOrientation (𝓡 3) (sphereDoublePuncturedInteriorImage P D hI) o
  have heq (x : sphereDoublePuncturedInteriorImage P D hI) :
      (differentialEquivOfBijective (𝓡 3) Orientation.CollarModel (sphereSelfAttachmentCoreMap P a D hI) hbij x).toLinearEquiv =
        (hc.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv := by
    apply LinearEquiv.ext
    intro v
    change differentialEquivOfBijective (𝓡 3) Orientation.CollarModel (sphereSelfAttachmentCoreMap P a D hI) hbij x v =
      (hc.mfderivToContinuousLinearEquiv (by simp) x) v
    exact (differentialEquivOfBijective_apply (𝓡 3) Orientation.CollarModel
      (sphereSelfAttachmentCoreMap P a D hI) hbij x v).trans rfl
  obtain ⟨x₀⟩ : Nonempty (sphereDoublePuncturedInteriorImage P D hI) := inferInstance
  rcases smoothOrientation_eq_or_eq_neg (𝓡 3) Oc oU x₀ with hpos | hneg
  · refine ⟨OF, ?_⟩
    intro x
    have h := pullbackSmoothOrientation_eq_iff (𝓡 3) Orientation.CollarModel
      (sphereSelfAttachmentCoreMap P a D hI) hc.contMDiff hbij OF oU x |>.mp (hpos x)
    rw [heq] at h
    exact h
  · refine ⟨negSmoothOrientation Orientation.CollarModel OF, ?_⟩
    intro x
    have h := pullbackSmoothOrientation_pushforward (𝓡 3) Orientation.CollarModel
      (sphereSelfAttachmentCoreMap P a D hI) hc.contMDiff hbij OF x
    change tangentOrientationEquiv
      (differentialEquivOfBijective (𝓡 3) Orientation.CollarModel (sphereSelfAttachmentCoreMap P a D hI) hbij x).toLinearEquiv
      (Oc.val x) = OF.val (sphereSelfAttachmentCoreMap P a D hI x) at h
    rw [heq, hneg x] at h
    have he := tangentOrientationEquiv_neg
      (hc.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (oU.val x)
    have h' := he.symm.trans h
    have hn := congrArg Neg.neg h'
    have hn' := (neg_neg _).symm.trans hn
    exact hn'

end DifferentialGeometry.Topology.Manifold
