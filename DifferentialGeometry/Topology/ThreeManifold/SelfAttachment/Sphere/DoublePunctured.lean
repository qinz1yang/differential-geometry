module

public import DifferentialGeometry.Topology.Manifold.BallChartScale
public import DifferentialGeometry.Topology.Manifold.StereographicDoubleCap
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Defs
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.BallSphere
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Module
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

open DifferentialGeometry.Topology.Manifold

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Sphere

abbrev DoublePunctured.E3 := EuclideanSpace ℝ (Fin 3)
abbrev DoublePunctured.E4 := EuclideanSpace ℝ (Fin 4)
abbrev DoublePunctured.S2 := Metric.sphere (0 : DoublePunctured.E3) 1
abbrev DoublePunctured.S3 := Metric.sphere (0 : DoublePunctured.E4) 1

def stereographicSmallBallChart (P : DoublePunctured.S3) : BallChart 3 (𝓡 3) DoublePunctured.S3 :=
  (ConnectedSum.SphereUnitFilling.sphereBallChart P).scale (1 / 4) (by norm_num) (by norm_num)

def oppositeStereographicSmallBallChart (P : DoublePunctured.S3) : BallChart 3 (𝓡 3) DoublePunctured.S3 where
  chart := (stereographicSmallBallChart P).chart.trans
    (sphereAntipodalDiffeomorph (E := DoublePunctured.E4) (n := 3)).toPartialDiffeomorph
  closedBall_subset_source := fun _ hx =>
    ⟨(stereographicSmallBallChart P).closedBall_subset_source hx, by
      rw [Diffeomorph.toPartialDiffeomorph.eq_1]
      exact mem_univ _⟩

theorem stereographicSmallBallChart_apply (P : DoublePunctured.S3) (x : DoublePunctured.E3) :
    (stereographicSmallBallChart P).chart x = (stereographic' 3 P).symm ((-(1 / 2 : ℝ)) • x) := by
  change (stereographic' 3 P).symm (-((2 : ℝ) • ((1 / 4 : ℝ) • x))) = _
  congr 1
  module

theorem oppositeStereographicSmallBallChart_apply (P : DoublePunctured.S3) (x : DoublePunctured.E3) :
    (oppositeStereographicSmallBallChart P).chart x = -(stereographicSmallBallChart P).chart x := by
  change ((stereographicSmallBallChart P).chart.trans
    (sphereAntipodalDiffeomorph (E := DoublePunctured.E4) (n := 3)).toPartialDiffeomorph) x = _
  rw [Diffeomorph.toPartialDiffeomorph.eq_1]
  rfl

theorem stereographicSmallBallChart_image_ball (P : DoublePunctured.S3) :
    (stereographicSmallBallChart P).chart '' Metric.ball 0 1 =
      (stereographic' 3 P).symm '' Metric.ball 0 (1 / 2) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(-(1 / 2 : ℝ)) • x, ?_, (stereographicSmallBallChart_apply P x).symm⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul]
    have hx' : ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    norm_num
    linarith
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(-2 : ℝ) • x, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul]
      have hx' : ‖x‖ < 1 / 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
      norm_num
      linarith
    · rw [stereographicSmallBallChart_apply, smul_smul]
      norm_num

theorem stereographicSmallBallChart_image_closedBall (P : DoublePunctured.S3) :
    (stereographicSmallBallChart P).chart '' Metric.closedBall 0 2 =
      (stereographic' 3 P).symm '' Metric.closedBall 0 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(-(1 / 2 : ℝ)) • x, ?_, (stereographicSmallBallChart_apply P x).symm⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
    have hx' : ‖x‖ ≤ 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    norm_num
    linarith
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(-2 : ℝ) • x, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
      have hx' : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
      norm_num
      linarith
    · rw [stereographicSmallBallChart_apply, smul_smul]
      norm_num

theorem stereographicSmallBallChart_disjoint (P : DoublePunctured.S3) :
    Disjoint ((stereographicSmallBallChart P).chart '' Metric.closedBall 0 2)
      ((oppositeStereographicSmallBallChart P).chart '' Metric.closedBall 0 2) := by
  rw [show (oppositeStereographicSmallBallChart P).chart '' Metric.closedBall 0 2 =
        Neg.neg '' ((stereographicSmallBallChart P).chart '' Metric.closedBall 0 2) from
      Set.image_comp Neg.neg (stereographicSmallBallChart P).chart (Metric.closedBall 0 2),
    stereographicSmallBallChart_image_closedBall]
  apply Set.disjoint_left.mpr
  rintro x ⟨y, hy, rfl⟩ ⟨z, hz, heq⟩
  have hmem : -(stereographic' 3 P).symm y ∈
      (stereographic' 3 P).symm '' Metric.closedBall 0 1 := by
    have hyz : -(stereographic' 3 P).symm y = z := by rw [← heq, neg_neg]
    rwa [hyz]
  have h := (mem_antipodal_stereographic_symm_closedBall (n := 3) P (by norm_num : (0 : ℝ) < 4) y).mp
    (by simpa using hmem)
  have hy' : ‖y‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  linarith

theorem stereographicSmallBallChart_doublePunctured (P : DoublePunctured.S3) :
    (((stereographicSmallBallChart P).chart '' Metric.ball 0 1) ∪
      (oppositeStereographicSmallBallChart P).chart '' Metric.ball 0 1)ᶜ =
      (((stereographic' 3 P).symm '' Metric.ball 0 (1 / 2)) ∪
        Neg.neg '' ((stereographic' 3 P).symm '' Metric.ball 0 (4 / 8)))ᶜ := by
  rw [show (oppositeStereographicSmallBallChart P).chart '' Metric.ball 0 1 =
        Neg.neg '' ((stereographicSmallBallChart P).chart '' Metric.ball 0 1) from
      Set.image_comp Neg.neg (stereographicSmallBallChart P).chart (Metric.ball 0 1),
    stereographicSmallBallChart_image_ball]
  norm_num

def sphereDoublePuncturedHomeomorph (P : DoublePunctured.S3) :
    DoublePunctured.S2 × Icc (0 : ℝ) 1 ≃ₜ
      (stereographicSmallBallChart P).DoublePunctured (oppositeStereographicSmallBallChart P) :=
  (((sphereAntipodalDiffeomorph (E := DoublePunctured.E3) (n := 2)).toHomeomorph.prodCongr
    (Homeomorph.refl (Icc (0 : ℝ) 1))).trans
      (closedStereographicCylinderHomeomorph P (a := 1 / 2) (b := 8) (by norm_num) (by norm_num))).trans
    (Homeomorph.setCongr (stereographicSmallBallChart_doublePunctured P).symm)

theorem sphereDoublePuncturedHomeomorph_apply (P : DoublePunctured.S3) (p : DoublePunctured.S2 × Icc (0 : ℝ) 1) :
    (sphereDoublePuncturedHomeomorph P p).val =
      (stereographic' 3 P).symm (((1 / 2 : ℝ) + (8 - 1 / 2) * p.2.val) • (-p.1).val) := rfl

theorem sphereDoublePuncturedHomeomorph_lower (P : DoublePunctured.S3) (z : DoublePunctured.S2) :
    (sphereDoublePuncturedHomeomorph P (z, ⟨0, by norm_num⟩)).val =
      (stereographicSmallBallChart P).chart z.val := by
  rw [sphereDoublePuncturedHomeomorph_apply, stereographicSmallBallChart_apply]
  congr 1
  change ((1 / 2 : ℝ) + (8 - 1 / 2) * 0) • -z.val = (-(1 / 2 : ℝ)) • z.val
  module

theorem sphereDoublePuncturedHomeomorph_upper (P : DoublePunctured.S3) (z : DoublePunctured.S2) :
    (sphereDoublePuncturedHomeomorph P (z, ⟨1, by norm_num⟩)).val =
      (oppositeStereographicSmallBallChart P).chart (-z).val := by
  rw [sphereDoublePuncturedHomeomorph_apply, oppositeStereographicSmallBallChart_apply,
    stereographicSmallBallChart_apply]
  have hz : ‖z.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.property
  have hn : ‖(-(1 / 2 : ℝ)) • (-z).val‖ = 1 / 2 := by
    change ‖(-(1 / 2 : ℝ)) • -z.val‖ = 1 / 2
    simp only [norm_smul, norm_neg, hz]
    norm_num
  rw [← stereographicInverse_antipodal (n := 3) P ((-(1 / 2 : ℝ)) • (-z).val)
    (by intro h; rw [h, norm_zero] at hn; norm_num at hn), hn]
  congr 1
  change ((1 / 2 : ℝ) + (8 - 1 / 2) * 1) • -z.val =
    (-4 / (1 / 2) ^ 2) • ((-(1 / 2 : ℝ)) • -z.val)
  module

end DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Sphere
