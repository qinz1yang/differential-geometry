module

public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingDiffeomorph
public import DifferentialGeometry.Topology.Manifold.SpherePolarCoordinates
public import DifferentialGeometry.Topology.Manifold.ClosedBall.BallChart
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.Defs
public import DifferentialGeometry.Topology.ThreeManifold.CutCap
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Action.Units
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Action.Pi
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Algebra.Ring.Units
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.LinearAlgebra.Ray
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Abs
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

section CapBallChartDonor

noncomputable section

open Manifold Module
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

local instance : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2
local instance : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) := Handle.closedCellIsManifold 2

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

private theorem cap_mfderiv_orientation (b : T.Boundary) (x : ClosedCell 3) (hx : ‖x.val‖ < 1) :
    ∃ hj : Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) (C.cap b) x),
      Orientation.map (Fin 3)
        (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3) (C.cap b) x).toLinearMap hj)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation =
          (if b.2 then (1 : ℝˣ) else -1) • N.orientation.orientation (C.cap b x) := by
  have hint : (𝓡∂ 3).IsInteriorPoint x := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    change x ∉ (𝓡∂ 3).boundary (ClosedCell 3)
    rw [Manifold.closedCell_boundary_eq_sphere 2]
    exact ne_of_lt hx
  obtain ⟨hi, hj, h⟩ := C.cap_positive b x hint
  refine ⟨hj, ?_⟩
  have heq : (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3)
      (Subtype.val : ClosedCell 3 → E3) x).toLinearMap hi).symm.trans
      (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3) (C.cap b) x).toLinearMap hj) =
      LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3) (C.cap b) x).toLinearMap hj := by
    have hinc : LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3)
        (Subtype.val : ClosedCell 3 → E3) x).toLinearMap hi = LinearEquiv.refl ℝ E3 := by
      ext v
      exact congrArg (fun L : E3 →L[ℝ] E3 => L v)
        (Manifold.mfderiv_closedCell_inclusion_of_norm_lt_one hx)
    rw [hinc]
    rfl
  rwa [heq] at h

private theorem cap_mfderiv_signed_scale_orientation (b : T.Boundary)
    (x : ClosedCell 3) (hx : ‖x.val‖ < 1) (r : ℝ) (hr : 0 < r) :
    ∃ hj : Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) (C.cap b) x),
      Orientation.map (Fin 3)
        ((LinearEquiv.smulOfNeZero ℝ E3 (if b.2 then r else -r)
          (by cases b.2 <;> simp [ne_of_gt hr])).trans
          (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3) (C.cap b) x).toLinearMap hj))
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation =
          N.orientation.orientation (C.cap b x) := by
  obtain ⟨hj, h⟩ := C.cap_mfderiv_orientation b x hx
  refine ⟨hj, ?_⟩
  erw [Topology.orientation_map_trans]
  cases hb : b.2 with
  | true =>
    simp only [hb, ite_true, one_smul] at h ⊢
    rw [Topology.orientation_map_smulOfNeZero_pos r hr]
    exact h
  | false =>
    simp only [hb, Bool.false_eq_true, ite_false] at h ⊢
    erw [Module.Ray.neg_units_smul, one_smul] at h
    have hs : Orientation.map (Fin 3)
        (LinearEquiv.smulOfNeZero ℝ E3 (-r) (neg_ne_zero.mpr (ne_of_gt hr)))
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation =
        -(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation := by
      apply (Orientation.map_eq_neg_iff_det_neg _ _ (by simp)).mpr
      change LinearMap.det ((-r) • (LinearMap.id : E3 →ₗ[ℝ] E3)) < 0
      rw [LinearMap.det_smul, LinearMap.det_id]
      norm_num
      rw [show (-r : ℝ) ^ 3 = -(r ^ 3) by ring]
      exact neg_lt_zero.mpr (pow_pos hr 3)
    rw [hs]
    erw [Orientation.map_neg, h, neg_neg]

theorem exists_orientedBallChart_cap (b : T.Boundary) :
    ∃ c : OrientedBallChart N,
      c.chart.source = Metric.ball 0 4 ∧
      c.chart.target = C.cap b '' {x : ClosedCell 3 | ‖x.val‖ < 1} ∧
      ∀ (x : E3) (hx : ‖(if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • x‖ < 1),
        c.chart x = C.cap b ⟨(if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • x, hx.le⟩ := by
  obtain ⟨φ, hsource, htarget, hφ⟩ :=
    Manifold.exists_partialDiffeomorph_of_closedCell_embedding (C.cap b) (C.cap_embedding b)
  let r : ℝ := if b.2 then 1 / 4 else -(1 / 4)
  have hr : r ≠ 0 := by dsimp only [r]; cases b.2 <;> norm_num
  let A : E3 ≃L[ℝ] E3 := (LinearEquiv.smulOfNeZero ℝ E3 r hr).toContinuousLinearEquiv
  let ψ := A.toDiffeomorph.toPartialDiffeomorph.trans φ
  have hs : ψ.source = Metric.ball 0 4 := by
    change Set.univ ∩ A ⁻¹' φ.source = _
    rw [hsource, Set.univ_inter]
    ext x
    change r • x ∈ Metric.ball (0 : E3) 1 ↔ x ∈ Metric.ball 0 4
    simp only [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
    have habs : |r| = 1 / 4 := by dsimp only [r]; cases b.2 <;> norm_num
    rw [habs]
    constructor <;> intro h <;> linarith
  have ht : ψ.target = C.cap b '' {x : ClosedCell 3 | ‖x.val‖ < 1} := by
    change φ.target ∩ φ.symm ⁻¹' Set.univ = _
    rw [Set.preimage_univ, Set.inter_univ, htarget]
  have hψ (x : E3) (hx : ‖r • x‖ < 1) : ψ x = C.cap b ⟨r • x, hx.le⟩ :=
    hφ (r • x) hx
  let c : BallChart 3 (𝓡 3) N.Carrier :=
    ⟨ψ, by rw [hs]; exact Metric.closedBall_subset_ball (by norm_num)⟩
  have hor : ∀ x, ∀ hx : x ∈ ψ.source,
      Orientation.map (Fin 3)
        (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
          (PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ hx) (by simp)).toLinearEquiv
        (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
          (NormedSpace.fromTangentSpace x).symm.toLinearEquiv).orientation) =
        N.orientation.orientation (ψ x) := by
    intro x hx
    have hx' : ‖r • x‖ < 1 := by
      have hnorm : ‖x‖ < 4 := by rwa [hs, mem_ball_zero_iff] at hx
      rw [norm_smul, Real.norm_eq_abs]
      have habs : |r| = 1 / 4 := by dsimp only [r]; cases b.2 <;> norm_num
      rw [habs]
      linarith
    let y : ClosedCell 3 := ⟨r • x, hx'.le⟩
    obtain ⟨hj, hp⟩ := C.cap_mfderiv_signed_scale_orientation b y hx' (1 / 4) (by norm_num)
    have hder (v : E3) : mfderiv (𝓡 3) (𝓡 3) ψ x v =
        mfderiv (𝓡∂ 3) (𝓡 3) (C.cap b) y (r • v) :=
      Manifold.mfderiv_eq_of_eq_closedCell_smul hx'
        ((C.cap_embedding b).contMDiff.mdifferentiableAt (by simp)) hψ v
    have heq : (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
        (PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ hx) (by simp)).toLinearEquiv =
        (LinearEquiv.smulOfNeZero ℝ E3 r hr).trans
          (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3) (C.cap b) y).toLinearMap hj) := by
      ext v
      exact hder v
    change Orientation.map (Fin 3) _ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation = _
    erw [heq]
    rw [hψ x hx']
    exact hp
  exact ⟨⟨c, hor⟩, hs, ht, hψ⟩

def capBallChart (b : T.Boundary) : OrientedBallChart N :=
  (C.exists_orientedBallChart_cap b).choose

@[simp] theorem capBallChart_source (b : T.Boundary) :
    (C.capBallChart b).chart.source = Metric.ball 0 4 :=
  (C.exists_orientedBallChart_cap b).choose_spec.1

@[simp] theorem capBallChart_target (b : T.Boundary) :
    (C.capBallChart b).chart.target = C.cap b '' {x : ClosedCell 3 | ‖x.val‖ < 1} :=
  (C.exists_orientedBallChart_cap b).choose_spec.2.1

theorem capBallChart_apply (b : T.Boundary) (x : E3)
    (hx : ‖(if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • x‖ < 1) :
    (C.capBallChart b).chart x =
      C.cap b ⟨(if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • x, hx.le⟩ :=
  (C.exists_orientedBallChart_cap b).choose_spec.2.2 x hx

private theorem norm_cap_scale_lt_one (b : T.Boundary) (x : E3)
    (hx : x ∈ Metric.closedBall (0 : E3) 2) :
    ‖(if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • x‖ < 1 := by
  have hn : ‖x‖ ≤ 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  rw [norm_smul, Real.norm_eq_abs]
  have ha : |if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)| = 1 / 4 := by
    cases b.2 <;> norm_num
  rw [ha]
  linarith

theorem capBallChart_closedBall_subset_range_cap (b : T.Boundary) :
    (C.capBallChart b).chart '' Metric.closedBall (0 : E3) 2 ⊆ Set.range (C.cap b) := by
  rintro y ⟨x, hx, rfl⟩
  exact ⟨⟨(if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • x,
    (norm_cap_scale_lt_one b x hx).le⟩, (C.capBallChart_apply b x (norm_cap_scale_lt_one b x hx)).symm⟩

theorem pairwise_disjoint_capBallChart_closedBall :
    Pairwise fun b b' : T.Boundary => Disjoint
      ((C.capBallChart b).chart '' Metric.closedBall (0 : E3) 2)
      ((C.capBallChart b').chart '' Metric.closedBall (0 : E3) 2) :=
  fun _ _ hne => (C.cap_disjoint hne).mono
    (C.capBallChart_closedBall_subset_range_cap _) (C.capBallChart_closedBall_subset_range_cap _)

theorem disjoint_capBallChart_closedBall_core (b : T.Boundary) :
    Disjoint ((C.capBallChart b).chart '' Metric.closedBall (0 : E3) 2)
      (Set.range C.coreInclusion) := by
  apply Set.disjoint_left.mpr
  rintro y ⟨x, hx, rfl⟩ hy
  let p : ClosedCell 3 := ⟨(if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • x,
    (norm_cap_scale_lt_one b x hx).le⟩
  have hp : (C.capBallChart b).chart x = C.cap b p :=
    C.capBallChart_apply b x (norm_cap_scale_lt_one b x hx)
  rw [hp] at hy
  have hboth : C.cap b p ∈ Set.range C.coreInclusion ∩ Set.range (C.cap b) :=
    ⟨hy, ⟨p, rfl⟩⟩
  rw [C.core_cap_intersection b] at hboth
  obtain ⟨z, hz⟩ := hboth
  have hcap : C.cap b (sphereToClosedCell ((C.attaching b).symm z)) = C.cap b p := by
    rw [C.boundary_eq b ((C.attaching b).symm z), Diffeomorph.apply_symm_apply]
    exact hz
  have heq := congrArg (fun q : ClosedCell 3 => ‖q.val‖) ((C.cap_embedding b).isEmbedding.injective hcap)
  have hz1 : ‖(sphereToClosedCell ((C.attaching b).symm z)).val‖ = 1 := by
    exact mem_sphere_zero_iff_norm.mp ((C.attaching b).symm z).property
  rw [hz1] at heq
  have hlt : ‖p.val‖ < 1 := norm_cap_scale_lt_one b x hx
  linarith

end DifferentialGeometry.Topology.SphericalCapping
end
end CapBallChartDonor

set_option autoImplicit false
noncomputable section

open Set Metric Manifold Function
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.Topology.SphericalCapping

universe u
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Sphere" => Metric.sphere (0 : E3) 1
local notation "PI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local instance cellCharts : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2
private local instance cellSmooth : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) := Handle.closedCellIsManifold 2

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

theorem exists_capInteriorChart (b : T.Boundary)
    (B : ClosedCell 3 ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3) :
    ∃ φ : _root_.PartialDiffeomorph (𝓡 3) (𝓡 3) E3 N.Carrier ∞,
      φ.source = ball 0 1 ∧
      φ.target = (C.cap b ∘ B) '' {x : ClosedCell 3 | ‖x.val‖ < 1} ∧
      ∀ (x : E3) (hx : ‖x‖ < 1), φ x = C.cap b (B ⟨x, hx.le⟩) :=
  Manifold.exists_partialDiffeomorph_of_closedCell_embedding (C.cap b ∘ B)
    (Manifold.isSmoothEmbedding_diffeomorph_precomp (C.cap b) (C.cap_embedding b) B)

def capInteriorChart (b : T.Boundary)
    (B : ClosedCell 3 ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3) :
    _root_.PartialDiffeomorph (𝓡 3) (𝓡 3) E3 N.Carrier ∞ :=
  (C.exists_capInteriorChart b B).choose

@[simp] theorem capInteriorChart_source (b : T.Boundary)
    (B : ClosedCell 3 ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3) :
    (C.capInteriorChart b B).source = ball 0 1 :=
  (C.exists_capInteriorChart b B).choose_spec.1

@[simp] theorem capInteriorChart_target (b : T.Boundary)
    (B : ClosedCell 3 ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3) :
    (C.capInteriorChart b B).target = (C.cap b ∘ B) '' {x : ClosedCell 3 | ‖x.val‖ < 1} :=
  (C.exists_capInteriorChart b B).choose_spec.2.1

theorem capInteriorChart_apply (b : T.Boundary)
    (B : ClosedCell 3 ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3) {x : E3} (hx : ‖x‖ < 1) :
    C.capInteriorChart b B x = C.cap b (B ⟨x, hx.le⟩) :=
  (C.exists_capInteriorChart b B).choose_spec.2.2 x hx

theorem norm_smul_sphere_of_pos (q : Sphere × ℝ) (hq : 0 < q.2) :
    ‖q.2 • q.1.val‖ = q.2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hq, norm_eq_of_mem_sphere, mul_one]

def capAnnulusInteriorChart (b : T.Boundary)
    (B : ClosedCell 3 ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3) (v : Sphere) :
    _root_.PartialDiffeomorph PI (𝓡 3) (Sphere × ℝ) N.Carrier ∞ :=
  (Manifold.spherePolarChart (n := 2) v).trans (C.capInteriorChart b B)

@[simp] theorem capAnnulusInteriorChart_source (b : T.Boundary)
    (B : ClosedCell 3 ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3) (v : Sphere) :
    (C.capAnnulusInteriorChart b B v).source = {q | q.2 ∈ Ioo (0 : ℝ) 1} := by
  change {q : Sphere × ℝ | 0 < q.2} ∩ (Manifold.spherePolarChart (n := 2) v) ⁻¹'
    (C.capInteriorChart b B).source = _
  rw [C.capInteriorChart_source]
  ext q
  constructor
  · rintro ⟨h0,h1⟩
    exact ⟨h0, by simpa only [mem_preimage, Manifold.spherePolarChart_apply,
      mem_ball_zero_iff, norm_smul_sphere_of_pos q h0] using h1⟩
  · rintro ⟨h0,h1⟩
    refine ⟨h0, ?_⟩
    change q.2 • q.1.val ∈ ball (0 : E3) 1
    rwa [mem_ball_zero_iff, norm_smul_sphere_of_pos q h0]

theorem capAnnulusInteriorChart_apply (b : T.Boundary)
    (B : ClosedCell 3 ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3) (v : Sphere)
    (q : Sphere × ℝ) (hq : q.2 ∈ Ioo (0 : ℝ) 1) :
    C.capAnnulusInteriorChart b B v q = C.cap b (B ⟨q.2 • q.1.val, by
      rw [norm_smul_sphere_of_pos q hq.1]
      exact hq.2.le⟩) :=
  by
    change C.capInteriorChart b B (q.2 • q.1.val) = _
    exact C.capInteriorChart_apply b B (by rw [norm_smul_sphere_of_pos q hq.1]; exact hq.2)

theorem isLocalDiffeomorphAt_capAnnulusInteriorChart (b : T.Boundary)
    (B : ClosedCell 3 ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3) (v : Sphere)
    {q : Sphere × ℝ} (hq : q.2 ∈ Ioo (0 : ℝ) 1) :
    IsLocalDiffeomorphAt PI (𝓡 3) ∞ (C.capAnnulusInteriorChart b B v) q :=
  (C.capAnnulusInteriorChart b B v).isLocalDiffeomorphAt _ _ ∞ (by
    rw [C.capAnnulusInteriorChart_source]
    exact hq)

theorem cap_comp_homeomorph_notMem_iUnion_capBallChart_closedBall
    (b : T.Boundary) (B : ClosedCell 3 ≃ₜ ClosedCell 3)
    (hsmall : ∀ x : ClosedCell 3, ‖x.val‖ ≤ 1 / 4 → B x = x)
    (x : ClosedCell 3) (hx : 1 / 4 < ‖x.val‖) :
    C.cap b (B x) ∉ ⋃ b', (C.capBallChart b').chart '' closedBall (0 : E3) 1 := by
  intro h
  obtain ⟨b', y, hy, heq⟩ := mem_iUnion.mp h
  let r : ℝ := if b'.2 then 1 / 4 else -(1 / 4)
  have habs : |r| = 1 / 4 := by dsimp only [r]; cases b'.2 <;> norm_num
  have hyn : ‖r • y‖ ≤ 1 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, habs]
    have hy' : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
    linarith
  let z : ClosedCell 3 := ⟨r • y, by linarith⟩
  have hz : ‖z.val‖ ≤ 1 / 4 := hyn
  have hc : (C.capBallChart b').chart y = C.cap b' z :=
    C.capBallChart_apply b' y (by change ‖r • y‖ < 1; linarith)
  have hcaps : C.cap b' z = C.cap b (B x) := hc.symm.trans heq
  by_cases hb : b' = b
  · subst b'
    have hzx : z = B x := (C.cap_embedding b).isEmbedding.injective hcaps
    have hxz : x = z := B.injective (hzx.symm.trans (hsmall z hz).symm)
    rw [hxz] at hx
    exact not_lt_of_ge hz hx
  · exact Set.disjoint_left.mp (C.cap_disjoint hb) ⟨z,hcaps⟩ ⟨B x,rfl⟩

theorem capAnnulusInteriorChart_notMem_iUnion_capBallChart_closedBall
    (b : T.Boundary) (B : ClosedCell 3 ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3)
    (hsmall : ∀ x : ClosedCell 3, ‖x.val‖ ≤ 1 / 4 → B x = x) (v : Sphere)
    (q : Sphere × ℝ) (hq : q.2 ∈ Ioo (1 / 4 : ℝ) 1) :
    C.capAnnulusInteriorChart b B v q ∉
      ⋃ b', (C.capBallChart b').chart '' closedBall (0 : E3) 1 := by
  have hq0 : 0 < q.2 := lt_trans (by norm_num) hq.1
  rw [C.capAnnulusInteriorChart_apply b B v q ⟨hq0,hq.2⟩]
  apply C.cap_comp_homeomorph_notMem_iUnion_capBallChart_closedBall b B.toHomeomorph hsmall
  change 1 / 4 < ‖q.2 • q.1.val‖
  rw [norm_smul_sphere_of_pos q hq0]
  exact hq.1

end DifferentialGeometry.Topology.SphericalCapping
