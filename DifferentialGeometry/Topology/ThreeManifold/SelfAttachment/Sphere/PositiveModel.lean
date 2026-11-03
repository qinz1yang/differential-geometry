module

public import DifferentialGeometry.Topology.Manifold.ClosedOrientedPullback
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.StereographicBallChartOrientation
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.AngularTransport
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Sphere.Antipodal
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

open DifferentialGeometry.Topology.Manifold

abbrev PositiveModel.E3 := EuclideanSpace ℝ (Fin 3)
abbrev PositiveModel.E4 := EuclideanSpace ℝ (Fin 4)
abbrev PositiveModel.S2 := Metric.sphere (0 : PositiveModel.E3) 1
abbrev PositiveModel.S3 := Metric.sphere (0 : PositiveModel.E4) 1
local instance instFactPositiveModel : Fact (Module.finrank ℝ PositiveModel.E3 = 2 + 1) := ⟨by simp⟩
private local instance : Fact (Module.finrank ℝ PositiveModel.E4 = 3 + 1) := ⟨by simp⟩

theorem chart_closedBall_image_of_common_isometry
    (B : PositiveModel.E3 ≃ₗᵢ[ℝ] PositiveModel.E3) (c c' : BallChart 3 (𝓡 3) PositiveModel.S3)
    (h : ∀ x, c'.chart x = c.chart (B x)) :
    c'.chart '' Metric.closedBall 0 1 = c.chart '' Metric.closedBall 0 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨B x, by simpa only [Metric.mem_closedBall, dist_zero_right, B.norm_map] using hx, (h x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨B.symm x, by simpa only [Metric.mem_closedBall, dist_zero_right, B.symm.norm_map] using hx, ?_⟩
    rw [h, B.apply_symm_apply]

theorem sphereIsometry_comm_antipodal (B : PositiveModel.E3 ≃ₗᵢ[ℝ] PositiveModel.E3) (z : PositiveModel.S2) :
    Geometry.sphereDiffeo (n := 2) B (antipodalAttachment z) =
      antipodalAttachment (Geometry.sphereDiffeo (n := 2) B z) := by
  apply Subtype.ext
  exact map_neg B z.val

def positiveSphereAttachmentHomeomorph (P : PositiveModel.S3)
    (c d : OrientedBallChart standardThreeSphere.toClosedOrientedManifold)
    (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
    (B : PositiveModel.E3 ≃ₗᵢ[ℝ] PositiveModel.E3)
    (hc : ∀ x, c.chart x = (stereographicSmallBallChart P).chart (B x))
    (hd : ∀ x, d.chart x = (oppositeStereographicSmallBallChart P).chart (B x)) :
    SelfAttachment.Quotient c.toBallChart d.toBallChart hcd antipodalAttachment.toHomeomorph ≃ₜ
      SphereSelfAttachment P antipodalAttachment :=
  SelfAttachment.homeomorphOfAngularTransport (stereographicSmallBallChart P)
    (oppositeStereographicSmallBallChart P) c.toBallChart d.toBallChart
    (stereographicSmallBallChart_disjoint P) hcd B (fun x _ => hc x) (fun x _ => hd x)
    antipodalAttachment.toHomeomorph (sphereIsometry_comm_antipodal B)

theorem exists_positive_sphere_selfAttachment_model (P : PositiveModel.S3) :
    ∃ (c d : OrientedBallChart standardThreeSphere.toClosedOrientedManifold)
      (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2)),
      ∃ (D : ℝ ≃ₘ[ℝ] ℝ) (hI : D '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1)
        (h0 : D 0 = 0) (h1 : D 1 = 1),
      ∃ B : PositiveModel.E3 ≃ₗᵢ[ℝ] PositiveModel.E3,
      ∃ hc : ∀ x, c.chart x = (stereographicSmallBallChart P).chart (B x),
      ∃ hd : ∀ x, d.chart x = (oppositeStereographicSmallBallChart P).chart (B x),
      let _ := sphereSelfAttachmentStandardCharts P antipodalAttachment D hI h0 h1
        sphereMappingTorusIsotopyRefl sphereMappingTorusIsotopyRefl_target
      ∃ O : ManifoldOrientation (𝓡 3) (SphereSelfAttachment P antipodalAttachment) 3,
      let Q := sphereSelfAttachmentManifold P antipodalAttachment D hI h0 h1 sphereMappingTorusIsotopyRefl
        sphereMappingTorusIsotopyRefl_target O
      let H := positiveSphereAttachmentHomeomorph P c d hcd B hc hd
      ∃ F : ClosedOrientedManifold.OrientedDiffeomorph (Q.pullback H).toClosedOrientedManifold
        sphereTwoTimesCircleLift.toClosedOrientedManifold,
        ∀ e : OrientedBallChart standardThreeSphere.toClosedOrientedManifold,
          (∀ x ∈ Metric.closedBall (0 : PositiveModel.E3) 2,
            e.chart x ∉ c.chart '' Metric.closedBall 0 1 ∪ d.chart '' Metric.closedBall 0 1) →
          ∃ e' : OrientedBallChart sphereTwoTimesCircleLift.toClosedOrientedManifold,
            ∀ x ∈ Metric.closedBall (0 : PositiveModel.E3) 2,
              ∃ hx : e.chart x ∈ (c.chart '' Metric.ball 0 1 ∪ d.chart '' Metric.ball 0 1)ᶜ,
                e'.chart x = F.val (SelfAttachment.coreInclusion c.toBallChart d.toBallChart hcd
                  antipodalAttachment.toHomeomorph ⟨e.chart x, hx⟩) := by
  obtain ⟨B, _, c, d, hc, hd, _, hcd⟩ := exists_oriented_stereographic_small_ballCharts P
  obtain ⟨D, hI, h0, h1, _, _, O, _, F₀, hmark⟩ := exists_antipodalSelfAttachment_oriented_model P
  refine ⟨c, d, hcd, D, hI, h0, h1, B, hc, hd, O, ?_⟩
  let Q := sphereSelfAttachmentManifold P antipodalAttachment D hI h0 h1 sphereMappingTorusIsotopyRefl
    sphereMappingTorusIsotopyRefl_target O
  let H := positiveSphereAttachmentHomeomorph P c d hcd B hc hd
  let F := (Q.pullbackOrientedDiffeomorph H).trans F₀
  refine ⟨F, ?_⟩
  intro e he
  have heRaw : ∀ x ∈ Metric.closedBall (0 : PositiveModel.E3) 2,
      e.chart x ∉ (stereographicSmallBallChart P).chart '' Metric.closedBall 0 1 ∪
        (oppositeStereographicSmallBallChart P).chart '' Metric.closedBall 0 1 := by
    intro x hx
    rw [← chart_closedBall_image_of_common_isometry B (stereographicSmallBallChart P) c.toBallChart hc,
      ← chart_closedBall_image_of_common_isometry B (oppositeStereographicSmallBallChart P) d.toBallChart hd]
    exact he x hx
  obtain ⟨e', he'⟩ := hmark e heRaw
  refine ⟨e', ?_⟩
  intro x hx
  obtain ⟨hcore, hval⟩ := he' x hx
  have hxK : e.chart x ∈ (c.chart '' Metric.ball 0 1 ∪ d.chart '' Metric.ball 0 1)ᶜ := by
    rintro (h | h)
    · exact he x hx (Or.inl (Set.image_mono Metric.ball_subset_closedBall h))
    · exact he x hx (Or.inr (Set.image_mono Metric.ball_subset_closedBall h))
  refine ⟨hxK, hval.trans ?_⟩
  change F₀.val (sphereSelfAttachmentCoreMap P antipodalAttachment D hI ⟨e.chart x, hcore⟩) =
    F₀.val (H (SelfAttachment.coreInclusion c.toBallChart d.toBallChart hcd
      antipodalAttachment.toHomeomorph ⟨e.chart x, hxK⟩))
  apply congrArg F₀.val
  obtain ⟨hraw, hmap⟩ := sphereSelfAttachmentCoreMap_eq P antipodalAttachment D hI ⟨e.chart x, hcore⟩
  rw [hmap]
  rfl

end DifferentialGeometry.Topology
