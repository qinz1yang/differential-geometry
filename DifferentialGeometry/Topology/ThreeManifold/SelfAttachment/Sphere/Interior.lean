module

public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.DoubleCylinderInterior
public import Mathlib.Geometry.Manifold.Instances.Icc
public import DifferentialGeometry.Analysis.Calculus.Inverse.LocalDiffeomorphStraightening
public import DifferentialGeometry.Topology.Manifold.IntervalDiffeomorphism
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Data.Nat.Nth
public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.Separation.Connected
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.DoubleCylinderMappingTorus
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Sphere.DoublePunctured
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Collar
public import DifferentialGeometry.Topology.ThreeManifold.SphereMappingTorusTrivialization
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.BallSphere
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Quotient
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section
section

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

theorem exists_stereographic_cylinder_reparametrization :
    ∃ D : ℝ ≃ₘ[ℝ] ℝ, StrictMono D ∧ D '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 ∧
      (D : ℝ → ℝ) =ᶠ[𝓝 0] (fun t => t / 15) ∧
      (D : ℝ → ℝ) =ᶠ[𝓝 1] (fun t => (16 / (2 - t) - 1) / 15) := by
  have h₀ : ContDiffOn ℝ ∞ (fun t : ℝ => t / 15) univ := by fun_prop
  have h₁ : ContDiffOn ℝ ∞ (fun t : ℝ => (16 / (2 - t) - 1) / 15) (Iio 2) := by
    exact ((contDiffOn_const.div (contDiffOn_const.sub contDiffOn_id)
      (fun t ht => by change t < 2 at ht; exact (sub_pos.mpr ht).ne')).sub contDiffOn_const).div_const 15
  have hd₀ : deriv (fun t : ℝ => t / 15) 0 = 1 / 15 := by
    exact ((hasDerivAt_id (0 : ℝ)).div_const 15).deriv
  have hd₁ : deriv (fun t : ℝ => (16 / (2 - t) - 1) / 15) 1 = 16 / 15 := by
    have h := (((hasDerivAt_const (1 : ℝ) 16).div
      ((hasDerivAt_const (1 : ℝ) 2).sub (hasDerivAt_id 1)) (by norm_num)).sub_const 1).div_const 15
    convert h.deriv using 1 <;> norm_num
  obtain ⟨D, hm, hlow, hupp, himg⟩ :=
    DifferentialGeometry.Analysis.exists_diffeomorph_eq_endpoint_germs (a := 0) (b := 1)
      (by norm_num) isOpen_univ (mem_univ _) h₀ isOpen_Iio (by norm_num) h₁
      (by norm_num) (by norm_num) (by rw [hd₀]; norm_num) (by rw [hd₁]; norm_num)
  exact ⟨D, hm, himg, hlow, hupp⟩

def unitIntervalRestriction (D : ℝ ≃ₘ[ℝ] ℝ) (hI : D '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1) :
    Diffeomorph (𝓡∂ 1) (𝓡∂ 1) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) ∞ :=
  Diffeomorph.ofImageIcc D hI

theorem unitIntervalRestriction_apply (D : ℝ ≃ₘ[ℝ] ℝ)
    (hI : D '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1) (t : Icc (0 : ℝ) 1) :
    (unitIntervalRestriction D hI t).val = D t.val :=
  Diffeomorph.ofImageIcc_apply D hI t

end DifferentialGeometry.Topology.Manifold
end
end
section

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

abbrev SphereGluing.E3 := EuclideanSpace ℝ (Fin 3)
abbrev SphereGluing.E4 := EuclideanSpace ℝ (Fin 4)
abbrev SphereGluing.S2 := Metric.sphere (0 : SphereGluing.E3) 1
abbrev SphereGluing.S3 := Metric.sphere (0 : SphereGluing.E4) 1

def sphereSelfAttachmentMonodromy (a : SphereGluing.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereGluing.S2) : SphereGluing.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereGluing.S2 :=
  (sphereAntipodalDiffeomorph (E := SphereGluing.E3) (n := 2)).trans a.symm

abbrev SphereSelfAttachment (P : SphereGluing.S3) (a : SphereGluing.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereGluing.S2) :=
  SelfAttachment.Quotient (stereographicSmallBallChart P) (oppositeStereographicSmallBallChart P)
    (stereographicSmallBallChart_disjoint P) a.toHomeomorph

def doubleCylinderSphereSelfAttachmentHomeomorph (P : SphereGluing.S3) (a : SphereGluing.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereGluing.S2) :
    DoubleCylinder.Space (sphereSelfAttachmentMonodromy a) ≃ₜ SphereSelfAttachment P a := by
  apply adjunctionSpaceHomeomorphOfHomeomorph
    SelfAttachment.boundaryInclusion (DoubleCylinder.attachingMap (sphereSelfAttachmentMonodromy a))
    SelfAttachment.boundaryInclusion
    (SelfAttachment.attachingMap (stereographicSmallBallChart P) (oppositeStereographicSmallBallChart P)
      (stereographicSmallBallChart_disjoint P) a.toHomeomorph)
    (Homeomorph.refl _) (Homeomorph.refl _) (sphereDoublePuncturedHomeomorph P)
  · intro q
    rfl
  · rintro ⟨b, z⟩
    cases b
    · apply Subtype.ext
      exact sphereDoublePuncturedHomeomorph_lower P z
    · apply Subtype.ext
      change (sphereDoublePuncturedHomeomorph P
        ((sphereSelfAttachmentMonodromy a).symm z, ⟨1, by norm_num⟩)).val =
          (oppositeStereographicSmallBallChart P).chart (a z).val
      rw [sphereDoublePuncturedHomeomorph_upper]
      change (oppositeStereographicSmallBallChart P).chart (-(-(a z))).val = _
      rw [neg_neg]

theorem doubleCylinderSphereSelfAttachmentHomeomorph_core
    (P : SphereGluing.S3) (a : SphereGluing.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereGluing.S2) (p : DoubleCylinder.Cylinder) :
    doubleCylinderSphereSelfAttachmentHomeomorph P a
      (DoubleCylinder.core (sphereSelfAttachmentMonodromy a) p) =
        SelfAttachment.coreInclusion (stereographicSmallBallChart P)
          (oppositeStereographicSmallBallChart P) (stereographicSmallBallChart_disjoint P)
          a.toHomeomorph (sphereDoublePuncturedHomeomorph P p) := rfl

theorem doubleCylinderSphereSelfAttachmentHomeomorph_band
    (P : SphereGluing.S3) (a : SphereGluing.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereGluing.S2) (p : DoubleCylinder.Cylinder) :
    doubleCylinderSphereSelfAttachmentHomeomorph P a
      (DoubleCylinder.band (sphereSelfAttachmentMonodromy a) p) =
        SelfAttachment.bandInclusion (stereographicSmallBallChart P)
          (oppositeStereographicSmallBallChart P) (stereographicSmallBallChart_disjoint P)
          a.toHomeomorph p := rfl

def sphereSelfAttachmentMappingTorusHomeomorph (P : SphereGluing.S3) (a : SphereGluing.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereGluing.S2) :
    SphereSelfAttachment P a ≃ₜ SphereMappingTorus (sphereSelfAttachmentMonodromy a) :=
  (doubleCylinderSphereSelfAttachmentHomeomorph P a).symm.trans
    (DoubleCylinder.mappingTorusHomeomorph (sphereSelfAttachmentMonodromy a))

theorem sphereSelfAttachmentMappingTorusHomeomorph_core
    (P : SphereGluing.S3) (a : SphereGluing.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereGluing.S2) (p : DoubleCylinder.Cylinder) :
    sphereSelfAttachmentMappingTorusHomeomorph P a
      (SelfAttachment.coreInclusion (stereographicSmallBallChart P)
        (oppositeStereographicSmallBallChart P) (stereographicSmallBallChart_disjoint P)
        a.toHomeomorph (sphereDoublePuncturedHomeomorph P p)) =
      DoubleCylinder.coreToMappingTorus (sphereSelfAttachmentMonodromy a) p := by
  rw [← doubleCylinderSphereSelfAttachmentHomeomorph_core]
  rw [sphereSelfAttachmentMappingTorusHomeomorph, Homeomorph.trans_apply,
    Homeomorph.symm_apply_apply]
  rfl

theorem sphereSelfAttachmentMappingTorusHomeomorph_band
    (P : SphereGluing.S3) (a : SphereGluing.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereGluing.S2) (p : DoubleCylinder.Cylinder) :
    sphereSelfAttachmentMappingTorusHomeomorph P a
      (SelfAttachment.bandInclusion (stereographicSmallBallChart P)
        (oppositeStereographicSmallBallChart P) (stereographicSmallBallChart_disjoint P)
        a.toHomeomorph p) =
      DoubleCylinder.bandToMappingTorus (sphereSelfAttachmentMonodromy a) p := by
  rw [← doubleCylinderSphereSelfAttachmentHomeomorph_band]
  rw [sphereSelfAttachmentMappingTorusHomeomorph, Homeomorph.trans_apply,
    Homeomorph.symm_apply_apply]
  rfl

end DifferentialGeometry.Topology.Manifold
end
end
section

set_option autoImplicit false
noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

namespace DoubleCylinder

variable (f : SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo)
  (D : ℝ ≃ₘ[ℝ] ℝ) (hI : D '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1)
  (h0 : D 0 = 0) (h1 : D 1 = 1)

def reparametrizationHomeomorph : Space f ≃ₜ Space f := by
  apply adjunctionSpaceHomeomorphOfHomeomorph
    SelfAttachment.boundaryInclusion (attachingMap f)
    SelfAttachment.boundaryInclusion (attachingMap f)
    (Homeomorph.refl _) (Homeomorph.refl _)
    ((Homeomorph.refl SphereTwo).prodCongr (Diffeomorph.ofImageIcc D hI).toHomeomorph)
  · intro q
    rfl
  · rintro ⟨b, z⟩
    cases b
    · refine Prod.ext (by rfl) (Subtype.ext ?_)
      exact h0
    · refine Prod.ext (by rfl) (Subtype.ext ?_)
      exact h1

theorem reparametrizationHomeomorph_core (p : Cylinder) :
    reparametrizationHomeomorph f D hI h0 h1 (core f p) =
      core f (p.1, Manifold.unitIntervalRestriction D hI p.2) := rfl

theorem reparametrizationHomeomorph_band (p : Cylinder) :
    reparametrizationHomeomorph f D hI h0 h1 (band f p) = band f p := rfl

end DoubleCylinder

namespace Manifold

abbrev Collar.E3 := EuclideanSpace ℝ (Fin 3)
abbrev Collar.E4 := EuclideanSpace ℝ (Fin 4)
abbrev Collar.S2 := Metric.sphere (0 : Collar.E3) 1
abbrev Collar.S3 := Metric.sphere (0 : Collar.E4) 1

variable (P : Collar.S3) (a : Collar.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Collar.S2)
  (D : ℝ ≃ₘ[ℝ] ℝ) (hI : D '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1)
  (h0 : D 0 = 0) (h1 : D 1 = 1)

def sphereSelfAttachmentReparametrizedHomeomorph :
    DoubleCylinder.Space (sphereSelfAttachmentMonodromy a) ≃ₜ SphereSelfAttachment P a :=
  (DoubleCylinder.reparametrizationHomeomorph (sphereSelfAttachmentMonodromy a) D hI h0 h1).trans
    (doubleCylinderSphereSelfAttachmentHomeomorph P a)

theorem sphereSelfAttachmentReparametrizedHomeomorph_core (p : DoubleCylinder.Cylinder) :
    sphereSelfAttachmentReparametrizedHomeomorph P a D hI h0 h1
      (DoubleCylinder.core (sphereSelfAttachmentMonodromy a) p) =
      SelfAttachment.coreInclusion (stereographicSmallBallChart P)
        (oppositeStereographicSmallBallChart P) (stereographicSmallBallChart_disjoint P) a.toHomeomorph
        (sphereDoublePuncturedHomeomorph P (p.1, unitIntervalRestriction D hI p.2)) := by
  rw [sphereSelfAttachmentReparametrizedHomeomorph, Homeomorph.trans_apply,
    DoubleCylinder.reparametrizationHomeomorph_core, doubleCylinderSphereSelfAttachmentHomeomorph_core]

theorem sphereSelfAttachmentReparametrizedHomeomorph_band (p : DoubleCylinder.Cylinder) :
    sphereSelfAttachmentReparametrizedHomeomorph P a D hI h0 h1
      (DoubleCylinder.band (sphereSelfAttachmentMonodromy a) p) =
      SelfAttachment.bandInclusion (stereographicSmallBallChart P)
        (oppositeStereographicSmallBallChart P) (stereographicSmallBallChart_disjoint P) a.toHomeomorph p := by
  rw [sphereSelfAttachmentReparametrizedHomeomorph, Homeomorph.trans_apply,
    DoubleCylinder.reparametrizationHomeomorph_band, doubleCylinderSphereSelfAttachmentHomeomorph_band]

def reversedCollarParameter (p : Topology.sphereMappingTorusSeamDomain) : SelfAttachment.CollarDomain :=
  (p.val.1, ⟨-p.val.2, by constructor <;> linarith [p.property.2.1, p.property.2.2]⟩)

def sphereSelfAttachmentLowerCollar (p : Topology.sphereMappingTorusSeamDomain) : SphereSelfAttachment P a :=
  SelfAttachment.lowerCollar (stereographicSmallBallChart P) (oppositeStereographicSmallBallChart P)
    (stereographicSmallBallChart_disjoint P) a.toHomeomorph (reversedCollarParameter p)

theorem sphereSelfAttachmentReparametrizedHomeomorph_lowerSeam
    (p : Topology.sphereMappingTorusSeamDomain) (hgerm : D p.val.2 = p.val.2 / 15) :
    sphereSelfAttachmentReparametrizedHomeomorph P a D hI h0 h1
      (DoubleCylinder.lowerSeam (sphereSelfAttachmentMonodromy a) p) =
      sphereSelfAttachmentLowerCollar P a p := by
  unfold DoubleCylinder.lowerSeam
  split_ifs with ht
  · rw [sphereSelfAttachmentReparametrizedHomeomorph_core]
    rw [sphereSelfAttachmentLowerCollar, SelfAttachment.lowerCollar_of_nonpos _ _ _ _ _
      (by change -p.val.2 ≤ 0; linarith)]
    apply congrArg (SelfAttachment.coreInclusion _ _ _ _)
    apply Subtype.ext
    change (stereographic' 3 P).symm
      (((1 / 2 : ℝ) + (8 - 1 / 2) * D p.val.2) • -p.val.1.val) =
      (stereographicSmallBallChart P).chart ((1 - -p.val.2) • p.val.1.val)
    rw [stereographicSmallBallChart_apply, hgerm]
    congr 1
    module
  · rw [sphereSelfAttachmentReparametrizedHomeomorph_band]
    rw [sphereSelfAttachmentLowerCollar, SelfAttachment.lowerCollar_of_pos _ _ _ _ _
      (by change 0 < -p.val.2; linarith)]
    rfl

theorem sphereSelfAttachmentReparametrizedHomeomorph_lowerSeam_eventually
    (hgerm : (D : ℝ → ℝ) =ᶠ[𝓝 0] (fun t => t / 15)) (z : Collar.S2) :
    (fun p : Topology.sphereMappingTorusSeamDomain =>
      sphereSelfAttachmentReparametrizedHomeomorph P a D hI h0 h1
        (DoubleCylinder.lowerSeam (sphereSelfAttachmentMonodromy a) p)) =ᶠ[
          𝓝 (⟨(z, 0), mem_univ _, by norm_num⟩ : Topology.sphereMappingTorusSeamDomain)]
      sphereSelfAttachmentLowerCollar P a := by
  have ht : Continuous (fun p : Topology.sphereMappingTorusSeamDomain => p.val.2) :=
    continuous_snd.comp continuous_subtype_val
  filter_upwards [hgerm.comp_tendsto (ht.tendsto
    (⟨(z, 0), mem_univ _, by norm_num⟩ : Topology.sphereMappingTorusSeamDomain))] with p hp
  exact sphereSelfAttachmentReparametrizedHomeomorph_lowerSeam P a D hI h0 h1 p hp

theorem oppositeStereographicSmallBallChart_radial (z : Collar.S2) {r : ℝ} (hr : 0 < r) :
    (oppositeStereographicSmallBallChart P).chart (r • (-z).val) =
      (stereographic' 3 P).symm ((-8 / r) • z.val) := by
  rw [oppositeStereographicSmallBallChart_apply, stereographicSmallBallChart_apply]
  have hv : (-(1 / 2 : ℝ)) • (r • (-z).val) = (r / 2) • z.val := by
    change (-(1 / 2 : ℝ)) • (r • -z.val) = _
    module
  rw [hv]
  have hn : ‖(r / 2) • z.val‖ = r / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_eq_of_mem_sphere, mul_one]
  rw [← stereographicInverse_antipodal (n := 3) P ((r / 2) • z.val)
    (by intro h; rw [h, norm_zero] at hn; linarith), hn, smul_smul]
  congr 2
  field_simp
  ring

def reversedUpperCollarParameter (p : Topology.sphereMappingTorusSeamDomain) : SelfAttachment.CollarDomain :=
  ((sphereSelfAttachmentMonodromy a) p.val.1,
    ⟨-p.val.2, by constructor <;> linarith [p.property.2.1, p.property.2.2]⟩)

def sphereSelfAttachmentUpperCollar (p : Topology.sphereMappingTorusSeamDomain) : SphereSelfAttachment P a :=
  SelfAttachment.upperCollar (stereographicSmallBallChart P) (oppositeStereographicSmallBallChart P)
    (stereographicSmallBallChart_disjoint P) a.toHomeomorph (reversedUpperCollarParameter a p)

theorem sphereSelfAttachmentReparametrizedHomeomorph_upperSeam
    (p : Topology.sphereMappingTorusSeamDomain)
    (hgerm : D (1 + p.val.2) = (16 / (2 - (1 + p.val.2)) - 1) / 15) :
    sphereSelfAttachmentReparametrizedHomeomorph P a D hI h0 h1
      (DoubleCylinder.upperSeam (sphereSelfAttachmentMonodromy a) p) =
      sphereSelfAttachmentUpperCollar P a p := by
  unfold DoubleCylinder.upperSeam
  split_ifs with ht
  · rw [sphereSelfAttachmentReparametrizedHomeomorph_band]
    by_cases hz : p.val.2 = 0
    · have hseam := SelfAttachment.seam_eq (stereographicSmallBallChart P)
        (oppositeStereographicSmallBallChart P) (stereographicSmallBallChart_disjoint P) a.toHomeomorph
        (true, sphereSelfAttachmentMonodromy a p.val.1)
      rw [sphereSelfAttachmentUpperCollar, SelfAttachment.upperCollar_of_nonneg _ _ _ _ _
        (by change 0 ≤ -p.val.2; rw [hz]; norm_num)]
      convert hseam using 1
      · congr 1
        exact Prod.ext rfl (Subtype.ext (by change 1 - p.val.2 = 1; rw [hz]; ring))
      · congr 1
        apply Subtype.ext
        change (oppositeStereographicSmallBallChart P).chart
          ((1 + -p.val.2) • (a ((sphereSelfAttachmentMonodromy a) p.val.1)).val) = _
        rw [hz]
        norm_num [SelfAttachment.attachingMap]
    · rw [sphereSelfAttachmentUpperCollar, SelfAttachment.upperCollar_of_neg _ _ _ _ _
        (by change -p.val.2 < 0; have := lt_of_le_of_ne ht (Ne.symm hz); linarith)]
      congr 1
  · rw [sphereSelfAttachmentReparametrizedHomeomorph_core]
    rw [sphereSelfAttachmentUpperCollar, SelfAttachment.upperCollar_of_nonneg _ _ _ _ _
      (by change 0 ≤ -p.val.2; linarith)]
    apply congrArg (SelfAttachment.coreInclusion _ _ _ _)
    apply Subtype.ext
    change (stereographic' 3 P).symm
      (((1 / 2 : ℝ) + (8 - 1 / 2) * D (1 + p.val.2)) • -p.val.1.val) =
      (oppositeStereographicSmallBallChart P).chart
        ((1 + -p.val.2) • (a ((sphereSelfAttachmentMonodromy a) p.val.1)).val)
    have haf : a (sphereSelfAttachmentMonodromy a p.val.1) = -p.val.1 :=
      a.apply_symm_apply _
    rw [haf, oppositeStereographicSmallBallChart_radial P _ (by linarith), hgerm]
    congr 1
    have hs : 2 - (1 + p.val.2) = 1 + -p.val.2 := by ring
    rw [hs]
    module

theorem sphereSelfAttachmentReparametrizedHomeomorph_upperSeam_eventually
    (hgerm : (D : ℝ → ℝ) =ᶠ[𝓝 1] (fun t => (16 / (2 - t) - 1) / 15)) (z : Collar.S2) :
    (fun p : Topology.sphereMappingTorusSeamDomain =>
      sphereSelfAttachmentReparametrizedHomeomorph P a D hI h0 h1
        (DoubleCylinder.upperSeam (sphereSelfAttachmentMonodromy a) p)) =ᶠ[
          𝓝 (⟨(z, 0), mem_univ _, by norm_num⟩ : Topology.sphereMappingTorusSeamDomain)]
      sphereSelfAttachmentUpperCollar P a := by
  have ht : Continuous (fun p : Topology.sphereMappingTorusSeamDomain => 1 + p.val.2) :=
    continuous_const.add (continuous_snd.comp continuous_subtype_val)
  have htend : Tendsto (fun p : Topology.sphereMappingTorusSeamDomain => 1 + p.val.2)
      (𝓝 (⟨(z, 0), mem_univ _, by norm_num⟩ : Topology.sphereMappingTorusSeamDomain)) (𝓝 1) := by
    simpa only [zero_add, add_zero] using ht.tendsto
      (⟨(z, 0), mem_univ _, by norm_num⟩ : Topology.sphereMappingTorusSeamDomain)
  filter_upwards [hgerm.comp_tendsto htend] with p hp
  exact sphereSelfAttachmentReparametrizedHomeomorph_upperSeam P a D hI h0 h1 p hp

end Manifold
end DifferentialGeometry.Topology
end
end
section

set_option autoImplicit false
noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

abbrev Smooth.E3 := EuclideanSpace ℝ (Fin 3)
abbrev Smooth.E4 := EuclideanSpace ℝ (Fin 4)
abbrev Smooth.S2 := Metric.sphere (0 : Smooth.E3) 1
abbrev Smooth.S3 := Metric.sphere (0 : Smooth.E4) 1
abbrev Smooth.CollarModel := (𝓡 2).prod 𝓘(ℝ, ℝ)

variable (P : Smooth.S3) (a : Smooth.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Smooth.S2)
  (D : ℝ ≃ₘ[ℝ] ℝ) (hI : D '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1)
  (h0 : D 0 = 0) (h1 : D 1 = 1)
  (J : SphereMappingTorusIsotopy) (hJtarget : J.target = sphereSelfAttachmentMonodromy a)

abbrev monodromyIsotopy : SphereMappingTorusIsotopy where
  target := sphereSelfAttachmentMonodromy a
  isotopy := J.isotopy
  continuous_apply := J.continuous_apply
  isotopy_zero := J.isotopy_zero
  isotopy_one := J.isotopy_one.trans hJtarget

@[instance_reducible]
def sphereSelfAttachmentChartedSpace :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (SphereSelfAttachment P a) := by
  let J' := monodromyIsotopy a J hJtarget
  let _ := sphereMappingTorusChartedSpace J'.flatten
  let _ := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace
    (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ)
    (DoubleCylinder.mappingTorusHomeomorph (sphereSelfAttachmentMonodromy a))
  exact DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace
    (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ)
    (sphereSelfAttachmentReparametrizedHomeomorph P a D hI h0 h1).symm

theorem sphereSelfAttachmentLowerCollar_isLocalDiffeomorphAt
    (hlow : (D : ℝ → ℝ) =ᶠ[𝓝 0] (fun t => t / 15)) (z : Smooth.S2) :
    let _ := sphereSelfAttachmentChartedSpace P a D hI h0 h1 J hJtarget
    IsLocalDiffeomorphAt Smooth.CollarModel Smooth.CollarModel ∞ (sphereSelfAttachmentLowerCollar P a)
      (⟨(z, 0), mem_univ _, by norm_num⟩ : Topology.sphereMappingTorusSeamDomain) := by
  let J' := monodromyIsotopy a J hJtarget
  let _ := sphereMappingTorusChartedSpace J'.flatten
  let _ := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace
    (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (DoubleCylinder.mappingTorusHomeomorph J'.target)
  let _ := sphereSelfAttachmentChartedSpace P a D hI h0 h1 J hJtarget
  have hbase := DoubleCylinder.lowerSeam_isLocalDiffeomorph J'
  have hH := (DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph
    (I := Smooth.CollarModel) (n := ∞) (sphereSelfAttachmentReparametrizedHomeomorph P a D hI h0 h1).symm).symm.isLocalDiffeomorph
  have hcomp := DifferentialGeometry.isLocalDiffeomorph_comp hH hbase
  have heq := sphereSelfAttachmentReparametrizedHomeomorph_lowerSeam_eventually P a D hI h0 h1 hlow z
  exact IsLocalDiffeomorphAt.of_eventuallyEq heq.symm
    (hcomp (⟨(z, 0), mem_univ _, by norm_num⟩ : Topology.sphereMappingTorusSeamDomain))

theorem sphereSelfAttachmentUpperCollar_isLocalDiffeomorphAt
    (hJ : ContMDiff Smooth.CollarModel (𝓡 2) ∞ (fun p : SphereTwo × ℝ => J.isotopy p.2 p.1))
    (hJi : ContMDiff Smooth.CollarModel (𝓡 2) ∞ (fun p : SphereTwo × ℝ => (J.isotopy p.2).symm p.1))
    (hupp : (D : ℝ → ℝ) =ᶠ[𝓝 1] (fun t => (16 / (2 - t) - 1) / 15)) (z : Smooth.S2) :
    let _ := sphereSelfAttachmentChartedSpace P a D hI h0 h1 J hJtarget
    IsLocalDiffeomorphAt Smooth.CollarModel Smooth.CollarModel ∞ (sphereSelfAttachmentUpperCollar P a)
      (⟨(z, 0), mem_univ _, by norm_num⟩ : Topology.sphereMappingTorusSeamDomain) := by
  let J' := monodromyIsotopy a J hJtarget
  let _ := sphereMappingTorusChartedSpace J'.flatten
  let _ := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace
    (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (DoubleCylinder.mappingTorusHomeomorph J'.target)
  let _ := sphereSelfAttachmentChartedSpace P a D hI h0 h1 J hJtarget
  have hbase := DoubleCylinder.upperSeam_isLocalDiffeomorph J' hJ hJi
  have hH := (DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph
    (I := Smooth.CollarModel) (n := ∞) (sphereSelfAttachmentReparametrizedHomeomorph P a D hI h0 h1).symm).symm.isLocalDiffeomorph
  have hcomp := DifferentialGeometry.isLocalDiffeomorph_comp hH hbase
  have heq := sphereSelfAttachmentReparametrizedHomeomorph_upperSeam_eventually P a D hI h0 h1 hupp z
  exact IsLocalDiffeomorphAt.of_eventuallyEq heq.symm
    (hcomp (⟨(z, 0), mem_univ _, by norm_num⟩ : Topology.sphereMappingTorusSeamDomain))

theorem sphereSelfAttachment_isManifold :
    let _ := sphereSelfAttachmentChartedSpace P a D hI h0 h1 J hJtarget
    IsManifold Smooth.CollarModel ∞ (SphereSelfAttachment P a) := by
  let J' := monodromyIsotopy a J hJtarget
  let _ := sphereMappingTorusChartedSpace J'.flatten
  let _ : IsManifold Smooth.CollarModel ∞ (SphereMappingTorus J'.target) :=
    DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback
      (I := Smooth.CollarModel) (n := ∞) (sphereMappingTorusHomeomorph J'.flatten)
  let _ := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace
    (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (DoubleCylinder.mappingTorusHomeomorph J'.target)
  let _ : IsManifold Smooth.CollarModel ∞ (DoubleCylinder.Space J'.target) :=
    DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback
      (I := Smooth.CollarModel) (n := ∞) (DoubleCylinder.mappingTorusHomeomorph J'.target)
  exact DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback
    (I := Smooth.CollarModel) (n := ∞) (sphereSelfAttachmentReparametrizedHomeomorph P a D hI h0 h1).symm

def SphereSelfAttachmentDiffeomorph : Type :=
  let _ := sphereSelfAttachmentChartedSpace P a D hI h0 h1 J hJtarget
  Diffeomorph Smooth.CollarModel ((𝓡 2).prod (𝓡 1)) (SphereSelfAttachment P a) SphereTwoTimesCircle ∞

def sphereSelfAttachmentDiffeomorphSphereTwoTimesCircle :
    SphereSelfAttachmentDiffeomorph P a D hI h0 h1 J hJtarget := by
  let J' := monodromyIsotopy a J hJtarget
  let _ := sphereMappingTorusChartedSpace J'.flatten
  let _ : IsManifold Smooth.CollarModel ∞ (SphereMappingTorus J'.target) :=
    DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback
      (I := Smooth.CollarModel) (n := ∞) (sphereMappingTorusHomeomorph J'.flatten)
  let _ := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace
    (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (DoubleCylinder.mappingTorusHomeomorph J'.target)
  let _ : IsManifold Smooth.CollarModel ∞ (DoubleCylinder.Space J'.target) :=
    DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback
      (I := Smooth.CollarModel) (n := ∞) (DoubleCylinder.mappingTorusHomeomorph J'.target)
  let _ := sphereSelfAttachmentChartedSpace P a D hI h0 h1 J hJtarget
  let F := DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph
    (I := Smooth.CollarModel) (n := ∞) (sphereSelfAttachmentReparametrizedHomeomorph P a D hI h0 h1).symm
  let G := DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph
    (I := Smooth.CollarModel) (n := ∞) (DoubleCylinder.mappingTorusHomeomorph J'.target)
  exact (F.trans G).trans (sphereMappingTorusDiffeomorphSphereTwoTimesCircle J'.flatten)

end DifferentialGeometry.Topology.Manifold
end
end

set_option autoImplicit false
noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

abbrev Interior.E3 := EuclideanSpace ℝ (Fin 3)
abbrev Interior.E4 := EuclideanSpace ℝ (Fin 4)
abbrev Interior.S2 := Metric.sphere (0 : Interior.E3) 1
abbrev Interior.S3 := Metric.sphere (0 : Interior.E4) 1
abbrev Interior.CollarModel := (𝓡 2).prod 𝓘(ℝ, ℝ)

variable (P : Interior.S3) (a : Interior.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Interior.S2)
  (D : ℝ ≃ₘ[ℝ] ℝ) (hI : D '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1)
  (h0 : D 0 = 0) (h1 : D 1 = 1)
  (J : SphereMappingTorusIsotopy) (hJtarget : J.target = sphereSelfAttachmentMonodromy a)

def sphereSelfAttachmentCoreInterior (p : DoubleCylinder.Interior) : SphereSelfAttachment P a :=
  SelfAttachment.coreInclusion (stereographicSmallBallChart P)
    (oppositeStereographicSmallBallChart P) (stereographicSmallBallChart_disjoint P) a.toHomeomorph
    (sphereDoublePuncturedHomeomorph P
      (p.val.1, unitIntervalRestriction D hI ⟨p.val.2, p.property.2.1.le, p.property.2.2.le⟩))

def sphereSelfAttachmentBandInterior (p : DoubleCylinder.Interior) : SphereSelfAttachment P a :=
  SelfAttachment.bandInclusion (stereographicSmallBallChart P)
    (oppositeStereographicSmallBallChart P) (stereographicSmallBallChart_disjoint P) a.toHomeomorph
    (p.val.1, ⟨p.val.2, p.property.2.1.le, p.property.2.2.le⟩)

theorem sphereSelfAttachmentCoreInterior_isLocalDiffeomorph
    (hJ : ContMDiff Interior.CollarModel (𝓡 2) ∞ (fun p : SphereTwo × ℝ => J.isotopy p.2 p.1))
    (hJi : ContMDiff Interior.CollarModel (𝓡 2) ∞ (fun p : SphereTwo × ℝ => (J.isotopy p.2).symm p.1)) :
    let _ := sphereSelfAttachmentChartedSpace P a D hI h0 h1 J hJtarget
    IsLocalDiffeomorph Interior.CollarModel Interior.CollarModel ∞ (sphereSelfAttachmentCoreInterior P a D hI) := by
  let J' := monodromyIsotopy a J hJtarget
  let _ := sphereMappingTorusChartedSpace J'.flatten
  let _ := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace
    (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (DoubleCylinder.mappingTorusHomeomorph J'.target)
  let _ := sphereSelfAttachmentChartedSpace P a D hI h0 h1 J hJtarget
  have hbase := DoubleCylinder.interiorCore_isLocalDiffeomorph J' hJ hJi
  have hH := (DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph
    (I := Interior.CollarModel) (n := ∞) (sphereSelfAttachmentReparametrizedHomeomorph P a D hI h0 h1).symm).symm.isLocalDiffeomorph
  have hcomp := DifferentialGeometry.isLocalDiffeomorph_comp hH hbase
  have heq : (sphereSelfAttachmentReparametrizedHomeomorph P a D hI h0 h1) ∘
      DoubleCylinder.interiorCore (sphereSelfAttachmentMonodromy a) =
        sphereSelfAttachmentCoreInterior P a D hI := by
    funext p
    exact sphereSelfAttachmentReparametrizedHomeomorph_core P a D hI h0 h1
      (p.val.1, ⟨p.val.2, p.property.2.1.le, p.property.2.2.le⟩)
  change IsLocalDiffeomorph Interior.CollarModel Interior.CollarModel ∞ ((sphereSelfAttachmentReparametrizedHomeomorph P a D hI h0 h1) ∘
    DoubleCylinder.interiorCore (sphereSelfAttachmentMonodromy a)) at hcomp
  rwa [heq] at hcomp

theorem sphereSelfAttachmentBandInterior_isLocalDiffeomorph
    (hJ : ContMDiff Interior.CollarModel (𝓡 2) ∞ (fun p : SphereTwo × ℝ => J.isotopy p.2 p.1))
    (hJi : ContMDiff Interior.CollarModel (𝓡 2) ∞ (fun p : SphereTwo × ℝ => (J.isotopy p.2).symm p.1)) :
    let _ := sphereSelfAttachmentChartedSpace P a D hI h0 h1 J hJtarget
    IsLocalDiffeomorph Interior.CollarModel Interior.CollarModel ∞ (sphereSelfAttachmentBandInterior P a) := by
  let J' := monodromyIsotopy a J hJtarget
  let _ := sphereMappingTorusChartedSpace J'.flatten
  let _ := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace
    (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (DoubleCylinder.mappingTorusHomeomorph J'.target)
  let _ := sphereSelfAttachmentChartedSpace P a D hI h0 h1 J hJtarget
  have hbase := DoubleCylinder.interiorBand_isLocalDiffeomorph J' hJ hJi
  have hH := (DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph
    (I := Interior.CollarModel) (n := ∞) (sphereSelfAttachmentReparametrizedHomeomorph P a D hI h0 h1).symm).symm.isLocalDiffeomorph
  have hcomp := DifferentialGeometry.isLocalDiffeomorph_comp hH hbase
  have heq : (sphereSelfAttachmentReparametrizedHomeomorph P a D hI h0 h1) ∘
      DoubleCylinder.interiorBand (sphereSelfAttachmentMonodromy a) =
        sphereSelfAttachmentBandInterior P a := by
    funext p
    exact sphereSelfAttachmentReparametrizedHomeomorph_band P a D hI h0 h1
      (p.val.1, ⟨p.val.2, p.property.2.1.le, p.property.2.2.le⟩)
  change IsLocalDiffeomorph Interior.CollarModel Interior.CollarModel ∞ ((sphereSelfAttachmentReparametrizedHomeomorph P a D hI h0 h1) ∘
    DoubleCylinder.interiorBand (sphereSelfAttachmentMonodromy a)) at hcomp
  rwa [heq] at hcomp

private def cylinderReparametrization : Diffeomorph Interior.CollarModel Interior.CollarModel (Interior.S2 × ℝ) (Interior.S2 × ℝ) ∞ where
  toFun p := (-p.1, D p.2)
  invFun p := (-p.1, D.symm p.2)
  left_inv p := Prod.ext (neg_neg p.1) (D.symm_apply_apply p.2)
  right_inv p := Prod.ext (neg_neg p.1) (D.apply_symm_apply p.2)
  contMDiff_toFun :=
    ((sphereAntipodalDiffeomorph (E := Interior.E3) (n := 2)).contMDiff.comp contMDiff_fst).prodMk
      (D.contMDiff.comp contMDiff_snd)
  contMDiff_invFun :=
    ((sphereAntipodalDiffeomorph (E := Interior.E3) (n := 2)).contMDiff.comp contMDiff_fst).prodMk
      (D.symm.contMDiff.comp contMDiff_snd)

def sphereDoublePuncturedInterior (p : DoubleCylinder.Interior) : Interior.S3 :=
  (sphereDoublePuncturedHomeomorph P
    (p.val.1, unitIntervalRestriction D hI ⟨p.val.2, p.property.2.1.le, p.property.2.2.le⟩)).val

theorem sphereDoublePuncturedInterior_isLocalDiffeomorph :
    IsLocalDiffeomorph Interior.CollarModel (𝓡 3) ∞ (sphereDoublePuncturedInterior P D hI) := by
  have hres := DifferentialGeometry.isLocalDiffeomorph_restrict_open DoubleCylinder.Interior
    ((cylinderReparametrization D).isLocalDiffeomorph.isLocalDiffeomorphOn DoubleCylinder.Interior)
  intro p
  have hmem : D p.val.2 ∈ Icc (0 : ℝ) 1 := by
    rw [← hI]
    exact ⟨p.val.2, ⟨p.property.2.1.le, p.property.2.2.le⟩, rfl⟩
  have hrad := stereographic_radial_isLocalDiffeomorphAt P (1 / 2) 8 (by norm_num)
    ((cylinderReparametrization D) p.val) (by change 0 < 1 / 2 + (8 - 1 / 2) * D p.val.2; nlinarith [hmem.1])
  have hcomp := (hres p).comp (K := 𝓡 3) (P := Interior.S3) hrad
  exact hcomp

theorem sphereDoublePuncturedInterior_injective : Injective (sphereDoublePuncturedInterior P D hI) := by
  intro p q h
  have hq := (sphereDoublePuncturedHomeomorph P).injective (Subtype.ext h)
  apply Subtype.ext
  refine Prod.ext (congrArg (fun x : Interior.S2 × Icc (0 : ℝ) 1 => x.1) hq) ?_
  have ht := congrArg (fun x : Interior.S2 × Icc (0 : ℝ) 1 => x.2.val) hq
  exact D.injective ht

def sphereDoublePuncturedInteriorImage : TopologicalSpace.Opens Interior.S3 :=
  ⟨range (sphereDoublePuncturedInterior P D hI),
    (sphereDoublePuncturedInterior_isLocalDiffeomorph P D hI).isOpenMap.isOpen_range⟩

def sphereDoublePuncturedInteriorDiffeomorph :
    Diffeomorph Interior.CollarModel (𝓡 3) DoubleCylinder.Interior (sphereDoublePuncturedInteriorImage P D hI) ∞ := by
  have hloc : IsLocalDiffeomorph Interior.CollarModel (𝓡 3) ∞
      (fun p : DoubleCylinder.Interior =>
        (⟨sphereDoublePuncturedInterior P D hI p, ⟨p, rfl⟩⟩ : sphereDoublePuncturedInteriorImage P D hI)) := by
    intro p
    exact DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict
      (fun q : DoubleCylinder.Interior => show sphereDoublePuncturedInterior P D hI q ∈
        sphereDoublePuncturedInteriorImage P D hI from ⟨q, rfl⟩)
      (sphereDoublePuncturedInterior_isLocalDiffeomorph P D hI p)
  exact hloc.diffeomorphOfBijective ⟨fun p q hpq =>
    sphereDoublePuncturedInterior_injective P D hI (congrArg (fun x : sphereDoublePuncturedInteriorImage P D hI => x.val) hpq), by
      rintro ⟨q, p, hp⟩
      exact ⟨p, Subtype.ext hp⟩⟩

theorem sphereDoublePuncturedInteriorDiffeomorph_apply (p : DoubleCylinder.Interior) :
    (sphereDoublePuncturedInteriorDiffeomorph P D hI p).val = sphereDoublePuncturedInterior P D hI p := by
  have hloc : IsLocalDiffeomorph Interior.CollarModel (𝓡 3) ∞
      (fun p : DoubleCylinder.Interior =>
        (⟨sphereDoublePuncturedInterior P D hI p, ⟨p, rfl⟩⟩ : sphereDoublePuncturedInteriorImage P D hI)) := by
    intro p
    exact DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict
      (fun q : DoubleCylinder.Interior => show sphereDoublePuncturedInterior P D hI q ∈
        sphereDoublePuncturedInteriorImage P D hI from ⟨q, rfl⟩)
      (sphereDoublePuncturedInterior_isLocalDiffeomorph P D hI p)
  have hbij : Function.Bijective (fun p : DoubleCylinder.Interior =>
      (⟨sphereDoublePuncturedInterior P D hI p, ⟨p, rfl⟩⟩ : sphereDoublePuncturedInteriorImage P D hI)) :=
    ⟨fun p q hpq => sphereDoublePuncturedInterior_injective P D hI
      (congrArg (fun x : sphereDoublePuncturedInteriorImage P D hI => x.val) hpq), by
      rintro ⟨q, p, hp⟩
      exact ⟨p, Subtype.ext hp⟩⟩
  change (hloc.diffeomorphOfBijective hbij p).val = sphereDoublePuncturedInterior P D hI p
  rw [IsLocalDiffeomorph.diffeomorphOfBijective.eq_1]
  rfl

def sphereSelfAttachmentCoreMap (p : sphereDoublePuncturedInteriorImage P D hI) : SphereSelfAttachment P a :=
  sphereSelfAttachmentCoreInterior P a D hI ((sphereDoublePuncturedInteriorDiffeomorph P D hI).symm p)

theorem sphereSelfAttachmentCoreMap_isLocalDiffeomorph
    (hJ : ContMDiff Interior.CollarModel (𝓡 2) ∞ (fun p : SphereTwo × ℝ => J.isotopy p.2 p.1))
    (hJi : ContMDiff Interior.CollarModel (𝓡 2) ∞ (fun p : SphereTwo × ℝ => (J.isotopy p.2).symm p.1)) :
    let _ := sphereSelfAttachmentChartedSpace P a D hI h0 h1 J hJtarget
    IsLocalDiffeomorph (𝓡 3) Interior.CollarModel ∞ (sphereSelfAttachmentCoreMap P a D hI) := by
  let _ := sphereSelfAttachmentChartedSpace P a D hI h0 h1 J hJtarget
  exact DifferentialGeometry.isLocalDiffeomorph_comp
    (sphereSelfAttachmentCoreInterior_isLocalDiffeomorph P a D hI h0 h1 J hJtarget hJ hJi)
    (sphereDoublePuncturedInteriorDiffeomorph P D hI).symm.isLocalDiffeomorph

theorem sphereSelfAttachmentCoreMap_eq (p : sphereDoublePuncturedInteriorImage P D hI) :
    ∃ hp, sphereSelfAttachmentCoreMap P a D hI p =
      SelfAttachment.coreInclusion (stereographicSmallBallChart P)
        (oppositeStereographicSmallBallChart P) (stereographicSmallBallChart_disjoint P)
        a.toHomeomorph ⟨p.val, hp⟩ := by
  let x := (sphereDoublePuncturedInteriorDiffeomorph P D hI).symm p
  let q := sphereDoublePuncturedHomeomorph P
    (x.val.1, unitIntervalRestriction D hI ⟨x.val.2, x.property.2.1.le, x.property.2.2.le⟩)
  have hval : q.val = p.val := by
    have h := congrArg Subtype.val
      ((sphereDoublePuncturedInteriorDiffeomorph P D hI).apply_symm_apply p)
    rw [sphereDoublePuncturedInteriorDiffeomorph_apply] at h
    exact h
  refine ⟨hval ▸ q.property, ?_⟩
  exact congrArg (SelfAttachment.coreInclusion _ _ _ _) (Subtype.ext hval)

end DifferentialGeometry.Topology.Manifold
