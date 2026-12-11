module

public import DifferentialGeometry.Geometry.Collapse.ZeroModel.ProjectiveBand
public import DifferentialGeometry.Topology.ProjectiveSpace.AffineChart
public import DifferentialGeometry.Topology.Manifold.BallChartOrientation
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.OppositeSum
public import DifferentialGeometry.Topology.VectorBundle.CircleBase.SolidTorusZeroModel
public import DifferentialGeometry.Topology.VectorBundle.DiscCoreClosedCell
public import DifferentialGeometry.Topology.VectorBundle.CircleBase.OrthonormalFrameApplications
public import DifferentialGeometry.Topology.VectorBundle.TrivialProdDiffeomorph
public import DifferentialGeometry.Geometry.Collapse.SelectedZeroStratumCover
public import DifferentialGeometry.Geometry.Collapse.RescaledLimits.UniformMetricModel
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Action.Pi
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.BallSphere
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

noncomputable section

section MoveProjectiveBallChart

open Set Function Module Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse.ZeroModel

open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ProjectiveSpace

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

attribute [local instance] EuclideanSpace.instFactEqNatFinrankFin

theorem chartSphere_mem (v : E3) : (√(1 + ‖v‖ ^ 2))⁻¹ • e4Join v 1 ∈ S3 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have h := norm_sq_e4Join v 1
  rw [one_pow, add_comm] at h
  rw [← Real.sqrt_sq (norm_nonneg (e4Join v 1)), h]
  have hp : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr hp).ne'

def chartSphere (v : E3) : S3 := ⟨_, chartSphere_mem v⟩

def bandChartMap (v : E3) : projectiveThreeSpaceLift.{u}.Carrier :=
  rpUp (rpGroup.projection (chartSphere v))

def rpOrbitToRealProjective (q : rpGroup.Orbit) :
    DifferentialGeometry.RealProjectiveSpace E4 :=
  Quotient.lift (fun x : S3 => DifferentialGeometry.realProjectiveSpaceQuotientMap x) (by
    intro x y hxy
    have hq : rpGroup.projection x = rpGroup.projection y := Quotient.sound hxy
    rcases eq_or_eq_neg_of_rp_projection_eq hq with h | h
    · rw [h]
    · rw [h]
      exact (DifferentialGeometry.realProjectiveSpaceQuotientMap_eq_iff
        (x := x) (y := -x)).mpr (Or.inr (by simp))) q

def realProjectiveToRpOrbit (q : DifferentialGeometry.RealProjectiveSpace E4) :
    rpGroup.Orbit :=
  Quotient.lift (fun x : S3 => rpGroup.projection x) (by
    intro x y hxy
    have hq : DifferentialGeometry.realProjectiveSpaceQuotientMap x =
        DifferentialGeometry.realProjectiveSpaceQuotientMap y := Quotient.sound hxy
    rcases DifferentialGeometry.realProjectiveSpaceQuotientMap_eq_iff.mp hq with h | h
    · rw [h]
    · have hxy' : x = -y := Subtype.ext h
      rw [hxy']
      exact rp_projection_neg y) q

def rpOrbitEquivRealProjective : rpGroup.Orbit ≃
    DifferentialGeometry.RealProjectiveSpace E4 where
  toFun := rpOrbitToRealProjective
  invFun := realProjectiveToRpOrbit
  left_inv q := by
    refine Quotient.inductionOn q ?_
    intro x
    rfl
  right_inv q := by
    refine Quotient.inductionOn q ?_
    intro x
    rfl

def realProjectiveToProjectiveThreeSpace
    (y : DifferentialGeometry.RealProjectiveSpace E4) : projectiveThreeSpaceLift.{u}.Carrier :=
  rpUp (rpOrbitEquivRealProjective.symm y)

theorem projectiveLift_eq_e4Join (v : E3) : projectiveLift v = e4Join v 1 := by
  ext i
  fin_cases i <;> rfl

theorem chartSphere_eq_normalize_projectiveLift (v : E3) :
    chartSphere v = ⟨NormedSpace.normalize (projectiveLift v), by
      rw [mem_sphere_zero_iff_norm, NormedSpace.norm_normalize]
      exact DifferentialGeometry.Topology.ProjectiveSpace.projectiveLift_ne_zero v⟩ := by
  apply Subtype.ext
  change (√(1 + ‖v‖ ^ 2))⁻¹ • e4Join v 1 = NormedSpace.normalize (projectiveLift v)
  rw [projectiveLift_eq_e4Join, NormedSpace.normalize]
  have hnorm : ‖e4Join v 1‖ = √(1 + ‖v‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (e4Join v 1)), norm_sq_e4Join]
    congr 1
    ring
  rw [hnorm]

theorem bandFn_realProjectiveToProjectiveThreeSpace
    (y : DifferentialGeometry.RealProjectiveSpace E4) :
    bandFn (realProjectiveToProjectiveThreeSpace y) =
      DifferentialGeometry.Topology.ProjectiveSpace.bandFunction y := by
  obtain ⟨x, rfl⟩ := DifferentialGeometry.realProjectiveSpaceQuotientMap_surjective y
  change bandFn (rpUp (rpOrbitEquivRealProjective.symm
    (DifferentialGeometry.realProjectiveSpaceQuotientMap x))) = _
  change bandFn (rpUp (rpGroup.projection x)) = _
  rw [bandFn_rpUp]
  rfl

theorem bandChartMap_eq_realProjectiveToProjectiveThreeSpace_projectiveChart (v : E3) :
    bandChartMap v = realProjectiveToProjectiveThreeSpace
      (DifferentialGeometry.Topology.ProjectiveSpace.projectiveChart v) := by
  rw [bandChartMap, realProjectiveToProjectiveThreeSpace]
  have hchart : DifferentialGeometry.Topology.ProjectiveSpace.projectiveChart v =
      DifferentialGeometry.realProjectiveSpaceQuotientMap (chartSphere v) := by
    change DifferentialGeometry.realProjectiveSpaceQuotientMap
      ⟨NormedSpace.normalize (projectiveLift v), _⟩ =
      DifferentialGeometry.realProjectiveSpaceQuotientMap (chartSphere v)
    congr 1
    apply Subtype.ext
    exact (congrArg Subtype.val (chartSphere_eq_normalize_projectiveLift v)).symm
  have h : rpOrbitEquivRealProjective.symm
      (DifferentialGeometry.Topology.ProjectiveSpace.projectiveChart v) =
      rpGroup.projection (chartSphere v) := by
    rw [hchart]
    rfl
  rw [h]

def chartInvSphere (x : S3) : E3 := ((x : E4) 3)⁻¹ • e4Head (x : E4)

theorem chartInvSphere_invariant (x y : S3) (h : rpGroup.projection x = rpGroup.projection y) :
    chartInvSphere x = chartInvSphere y := by
  rcases eq_or_eq_neg_of_rp_projection_eq h with rfl | rfl
  · rfl
  · simp only [chartInvSphere, coe_neg_sphere, e4Head_neg, PiLp.neg_apply, inv_neg, neg_smul,
      smul_neg, neg_neg]

def bandChartInv (y : projectiveThreeSpaceLift.{u}.Carrier) : E3 :=
  SphericalSpaceFormGroup.orbitLift rpGroup chartInvSphere chartInvSphere_invariant (rpDown y)

theorem bandChartInv_rpUp (x : S3) :
    bandChartInv.{u} (rpUp (rpGroup.projection x)) = chartInvSphere x := by
  rw [bandChartInv, rpDown_rpUp]
  rfl

theorem bandFn_bandChartMap (v : E3) : bandFn.{u} (bandChartMap v) = (1 + ‖v‖ ^ 2)⁻¹ := by
  rw [bandChartMap_eq_realProjectiveToProjectiveThreeSpace_projectiveChart,
    bandFn_realProjectiveToProjectiveThreeSpace]
  exact DifferentialGeometry.Topology.ProjectiveSpace.bandFunction_projectiveChart v

theorem bandChartInv_bandChartMap (v : E3) : bandChartInv.{u} (bandChartMap v) = v := by
  rw [bandChartMap, bandChartInv_rpUp]
  have hc : 0 < (√(1 + ‖v‖ ^ 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  change (((√(1 + ‖v‖ ^ 2))⁻¹ • e4Join v 1) 3)⁻¹ •
    e4Head ((√(1 + ‖v‖ ^ 2))⁻¹ • e4Join v 1) = v
  rw [PiLp.smul_apply, e4Join_last, smul_eq_mul, mul_one, e4Head_smul, e4Head_e4Join, smul_smul,
    inv_mul_cancel₀ hc.ne', one_smul]

theorem bandChartMap_bandChartInv {y : projectiveThreeSpaceLift.{u}.Carrier}
    (hy : 0 < bandFn y) : bandChartMap (bandChartInv y) = y := by
  obtain ⟨x, rfl⟩ := exists_rpUp y
  rw [bandFn_rpUp] at hy
  rw [bandChartInv_rpUp, bandChartMap]
  congr 1
  obtain ⟨w₃, hw₃⟩ : ∃ w₃ : ℝ, (x : E4) 3 = w₃ := ⟨_, rfl⟩
  rw [hw₃] at hy
  have hw : w₃ ≠ 0 := by
    intro h0
    rw [h0] at hy
    norm_num at hy
  have hh := norm_sq_e4Head_sphere x
  rw [hw₃] at hh
  have hci : chartInvSphere x = w₃⁻¹ • e4Head (x : E4) := by rw [chartInvSphere, hw₃]
  have hnorm : ‖chartInvSphere x‖ ^ 2 = (1 - w₃ ^ 2) / w₃ ^ 2 := by
    rw [hci, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs, hh]
    field_simp
  have hsq : √(1 + ‖chartInvSphere x‖ ^ 2) = |w₃|⁻¹ := by
    rw [hnorm, show 1 + (1 - w₃ ^ 2) / w₃ ^ 2 = (|w₃|⁻¹) ^ 2 by
      rw [inv_pow, sq_abs]
      field_simp
      ring]
    exact Real.sqrt_sq (inv_nonneg.mpr (abs_nonneg _))
  have hjoin : e4Join (chartInvSphere x) 1 = w₃⁻¹ • (x : E4) := by
    conv_rhs => rw [← e4Join_head_last (x : E4)]
    rw [smul_e4Join, hci, hw₃, inv_mul_cancel₀ hw]
  have hpt : (chartSphere (chartInvSphere x) : E4) = (|w₃| / w₃) • (x : E4) := by
    change (√(1 + ‖chartInvSphere x‖ ^ 2))⁻¹ • e4Join (chartInvSphere x) 1 = _
    rw [hsq, inv_inv, hjoin, smul_smul, div_eq_mul_inv]
  rcases abs_choice w₃ with ha | ha
  · have : chartSphere (chartInvSphere x) = x := by
      apply Subtype.ext
      rw [hpt, ha, div_self hw, one_smul]
    rw [this]
  · have : chartSphere (chartInvSphere x) = -x := by
      apply Subtype.ext
      rw [hpt, ha, neg_div, div_self hw, neg_one_smul, coe_neg_sphere]
    rw [this, rp_projection_neg]

theorem norm_sq_bandChartInv {y : projectiveThreeSpaceLift.{u}.Carrier} (hy : 0 < bandFn y) :
    ‖bandChartInv y‖ ^ 2 = (1 - bandFn y) / bandFn y := by
  obtain ⟨x, rfl⟩ := exists_rpUp y
  rw [bandFn_rpUp] at hy ⊢
  rw [bandChartInv_rpUp, chartInvSphere, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow,
    sq_abs, norm_sq_e4Head_sphere x]
  field_simp

theorem contMDiff_bandChartMap : ContMDiff 𝓘(ℝ, E3) (𝓡 3) ∞ bandChartMap.{u} := by
  have hg : ContDiff ℝ ∞ (fun v : E3 => (√(1 + ‖v‖ ^ 2))⁻¹ • e4Join v 1) := by
    have hs : ContDiff ℝ ∞ (fun v : E3 => (√(1 + ‖v‖ ^ 2))⁻¹) := by
      refine ContDiff.inv ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun v => ?_) fun v => ?_
      · positivity
      · exact (Real.sqrt_pos.mpr (by positivity)).ne'
    exact hs.smul (contDiff_e4Join.comp (contDiff_id.prodMk contDiff_const))
  exact contMDiff_rpUp_projection.comp (hg.contMDiff.codRestrict_sphere chartSphere_mem)

theorem contMDiffAt_bandChartInv {y : projectiveThreeSpaceLift.{u}.Carrier} (hy : 0 < bandFn y) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, E3) ∞ bandChartInv y := by
  obtain ⟨x, rfl⟩ := exists_rpUp y
  rw [bandFn_rpUp] at hy
  have hw : (x : E4) 3 ≠ 0 := by
    intro h0
    rw [h0] at hy
    norm_num at hy
  have h1 : ContDiffAt ℝ ∞ (fun w : E4 => (w 3)⁻¹ • e4Head w) (x : E4) :=
    ((EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).contDiff.contDiffAt.inv hw).smul
      contDiff_e4Head.contDiffAt
  exact contMDiffAt_orbitLift_rpDown chartInvSphere chartInvSphere_invariant x
    (h1.contMDiffAt.comp x (contMDiff_coe_sphere x))

def bandChart : PartialDiffeomorph 𝓘(ℝ, E3) (𝓡 3) E3 projectiveThreeSpaceLift.{u}.Carrier ∞ where
  toFun := bandChartMap
  invFun := bandChartInv
  source := univ
  target := {y | 0 < bandFn y}
  map_source' := fun v _ => by
    change 0 < bandFn (bandChartMap v)
    rw [bandFn_bandChartMap]
    positivity
  map_target' := fun _ _ => trivial
  left_inv' := fun v _ => bandChartInv_bandChartMap v
  right_inv' := fun _ hy => bandChartMap_bandChartInv hy
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const continuous_bandFn
  contMDiffOn_toFun := contMDiff_bandChartMap.contMDiffOn
  contMDiffOn_invFun := fun _ hy => (contMDiffAt_bandChartInv hy).contMDiffWithinAt

def bandBallChart : BallChart 3 (𝓡 3) projectiveThreeSpaceLift.{u}.Carrier where
  chart := bandChart
  closedBall_subset_source := fun _ _ => trivial

def projectiveThreeSpaceToRealProjective
    (y : projectiveThreeSpaceLift.{u}.Carrier) : DifferentialGeometry.RealProjectiveSpace E4 :=
  rpOrbitEquivRealProjective (rpDown y)

theorem projectiveThreeSpaceToRealProjective_lift
    (y : projectiveThreeSpaceLift.{u}.Carrier) :
    realProjectiveToProjectiveThreeSpace (projectiveThreeSpaceToRealProjective y) = y := by
  rw [realProjectiveToProjectiveThreeSpace, projectiveThreeSpaceToRealProjective]
  rw [rpOrbitEquivRealProjective.symm_apply_apply, rpUp_rpDown]

theorem bandChart_image_ball :
    (bandChart.{u} : E3 → projectiveThreeSpaceLift.{u}.Carrier) '' ball 0 1 =
      {y | 1 / 2 < bandFn y} := by
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    change 1 / 2 < bandFn (bandChartMap v)
    rw [bandFn_bandChartMap]
    rw [mem_ball_zero_iff] at hv
    have h1 : ‖v‖ ^ 2 < 1 := by nlinarith [norm_nonneg v]
    rw [lt_inv_comm₀ (by norm_num) (by positivity)]
    linarith
  · intro hy
    let z := projectiveThreeSpaceToRealProjective y
    have hz : realProjectiveToProjectiveThreeSpace z = y :=
      projectiveThreeSpaceToRealProjective_lift y
    have hzband : 1 / 2 <
        DifferentialGeometry.Topology.ProjectiveSpace.bandFunction z := by
      rw [← bandFn_realProjectiveToProjectiveThreeSpace z, hz]
      exact hy
    have hmem : z ∈ DifferentialGeometry.Topology.ProjectiveSpace.projectiveChart
        '' Metric.ball (0 : E3) 1 := by
      rw [DifferentialGeometry.Topology.ProjectiveSpace.projectiveChart_image_ball (n := 3)]
      exact hzband
    obtain ⟨v, hv, hvy⟩ := hmem
    refine ⟨v, hv, ?_⟩
    change bandChartMap v = y
    rw [← hz, ← hvy, bandChartMap_eq_realProjectiveToProjectiveThreeSpace_projectiveChart]

theorem bandChart_image_sphere :
    (bandChart.{u} : E3 → projectiveThreeSpaceLift.{u}.Carrier) '' sphere 0 1 =
      {y | bandFn y = 1 / 2} := by
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    change bandFn (bandChartMap v) = 1 / 2
    rw [bandFn_bandChartMap, mem_sphere_zero_iff_norm.mp hv]
    norm_num
  · intro hy
    let z := projectiveThreeSpaceToRealProjective y
    have hz : realProjectiveToProjectiveThreeSpace z = y :=
      projectiveThreeSpaceToRealProjective_lift y
    have hzband : DifferentialGeometry.Topology.ProjectiveSpace.bandFunction z = 1 / 2 := by
      rw [← bandFn_realProjectiveToProjectiveThreeSpace z, hz]
      exact hy
    have hmem : z ∈ DifferentialGeometry.Topology.ProjectiveSpace.projectiveChart
        '' Metric.sphere (0 : E3) 1 := by
      rw [DifferentialGeometry.Topology.ProjectiveSpace.projectiveChart_image_sphere (n := 3)]
      exact hzband
    obtain ⟨v, hv, hvy⟩ := hmem
    refine ⟨v, hv, ?_⟩
    change bandChartMap v = y
    rw [← hz, ← hvy, bandChartMap_eq_realProjectiveToProjectiveThreeSpace_projectiveChart]

theorem exists_orientedBallChart_bandChartMap :
    ∃ c : OrientedBallChart projectiveThreeSpaceLift.{u}.toClosedOrientedManifold,
      (∀ x, c.chart x = bandChartMap x) ∨ (∀ x, c.chart x = bandChartMap (-x)) := by
  rcases BallChart.exists_oriented
      (M := projectiveThreeSpaceLift.{u}.toClosedOrientedManifold) bandBallChart with
    ⟨c, hc⟩ | ⟨c, hc⟩
  · exact ⟨c, Or.inl hc⟩
  · let M := projectiveThreeSpaceLift.{u}.toClosedOrientedManifold
    let d : OrientedBallChart M :=
      { toBallChart := c.reflect.toBallChart
        preserves_orientation := by
          intro x hx
          have h := c.reflect.preserves_orientation x hx
          have ho : M.opposite.opposite.orientation = M.orientation :=
            ManifoldOrientation.opposite_opposite _
          rw [ho] at h
          exact h }
    exact ⟨d, Or.inr fun x => hc (-x)⟩

theorem image_comp_neg_of_symm {α : Type*} (g : E3 → α) {S : Set E3}
    (hS : ∀ x, -x ∈ S ↔ x ∈ S) : (fun x => g (-x)) '' S = g '' S := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨-x, (hS x).mpr hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨-x, (hS x).mpr hx, ?_⟩
    change g (-(-x)) = g x
    rw [neg_neg]

theorem orientedBallChart_image_eq_of_bandChartMap
    (c : OrientedBallChart projectiveThreeSpaceLift.{u}.toClosedOrientedManifold)
    (hc : (∀ x, c.chart x = bandChartMap x) ∨ (∀ x, c.chart x = bandChartMap (-x)))
    {S : Set E3} (hS : ∀ x, -x ∈ S ↔ x ∈ S) :
    c.chart '' S = (bandChart.{u} : E3 → projectiveThreeSpaceLift.{u}.Carrier) '' S := by
  rcases hc with hc | hc
  · exact image_congr fun x _ => hc x
  · rw [image_congr fun x _ => hc x]
    exact image_comp_neg_of_symm _ hS

theorem exists_orientedBallChart_image_ball_eq :
    ∃ c : OrientedBallChart projectiveThreeSpaceLift.{u}.toClosedOrientedManifold,
      c.chart '' ball (0 : E3) 1 = {y | 1 / 2 < bandFn.{u} y} ∧
        c.chart '' sphere (0 : E3) 1 = {y | bandFn.{u} y = 1 / 2} := by
  obtain ⟨c, hc⟩ := exists_orientedBallChart_bandChartMap.{u}
  refine ⟨c, ?_, ?_⟩
  · rw [orientedBallChart_image_eq_of_bandChartMap c hc fun x => by
      rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_neg]]
    exact bandChart_image_ball
  · rw [orientedBallChart_image_eq_of_bandChartMap c hc fun x => by
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, norm_neg]]
    exact bandChart_image_sphere

end DifferentialGeometry.Geometry.Collapse.ZeroModel
end MoveProjectiveBallChart

section MoveZeroModelRow

open Bundle Manifold Set Function Module
open scoped ContDiff Topology Manifold
open DifferentialGeometry.Topology.Morse

namespace DifferentialGeometry.Geometry.Collapse.ZeroModel

open DifferentialGeometry.Topology DifferentialGeometry.Topology.VectorBundle
open DifferentialGeometry.Topology.VectorBundle.RankOneQuotient
open DifferentialGeometry.Topology.Manifold

universe u uEB uHB uB uF uV

local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "T2" => AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

local instance ballCharts : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance ballSmooth : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 2

section Point

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V IB]
  [IsContMDiffRiemannianBundle IB ∞ F V]

theorem exists_point_soul_bundle_type [Subsingleton B] [Nonempty B]
    (hd : finrank ℝ (EB × F) = 2 + 1) (h0 : finrank ℝ EB = 0) :
    (∃ Φ : Diffeomorph (IB.prod 𝓘(ℝ, F)) (𝓡 3) (TotalSpace F V) E3 ∞,
      ∀ z, ‖Φ z‖ = ‖z.2‖) ∧
    letI := normClosedDiscBundleChartedSpace (IB := IB) (V := V) hd 1 one_pos
    ∃ Ψ : Diffeomorph (morseModelWithCornersHalfSpace 2) (𝓡∂ 3)
        {z : TotalSpace F V // ‖z.2‖ ≤ 1} (ClosedCell 3) ∞,
      (∀ z, ‖(Ψ z).val‖ = ‖z.val.2‖) ∧ ∀ z, ‖z.val.2‖ = 1 ↔ ‖(Ψ z).val‖ = 1 := by
  have hk : finrank ℝ F = 3 := by
    rw [finrank_prod, h0, zero_add] at hd
    exact hd
  refine ⟨exists_euclidean_diffeomorph_totalSpace_of_subsingleton (IB := IB) (V := V) hk, ?_⟩
  obtain ⟨Ψ, hΨ, hbd⟩ :=
    exists_closedCell_diffeomorph_normClosedDisc_of_subsingleton (IB := IB) (V := V) hd h0 1 one_pos
  exact ⟨Ψ, fun z => by simpa only [one_mul] using hΨ z, hbd⟩

end Point

section Circle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : AddCircle (1 : ℝ) → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℝ)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ) ∞ F V]

theorem exists_circle_soul_bundle_type (hF : finrank ℝ F = 2)
    (oV : SmoothOrientation (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) (TotalSpace F V)) :
    (∃ Φ : Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F))
        (AddCircle (1 : ℝ) × E2) (TotalSpace F V) ∞,
      (∀ p, (Φ p).proj = p.1) ∧ ∀ p, ‖(Φ p).2‖ = ‖p.2‖) ∧
    letI := normClosedDiscBundleChartedSpace (IB := 𝓘(ℝ, ℝ)) (V := V)
      (finrank_real_prod_eq_three hF) 1 one_pos
    ∃ Ψ : Diffeomorph DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCarrier.{u}.model
        (morseModelWithCornersHalfSpace 2) DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCarrier.{u}.Carrier
        {z : TotalSpace F V // ‖z.2‖ ≤ 1} ∞,
      ∀ x : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCarrier.{u}.Carrier,
        ThreeManifold.cliffordHeight (x : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusSet.{u}).val = 0 ↔
          ‖(Ψ x).val.2‖ = 1 := by
  obtain ⟨Φ₀, hproj, hnorm⟩ := exists_normPreserving_trivialization_of_orientable_totalSpace_circle hF oV
  refine ⟨⟨(trivialProdDiffeomorph 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) E2).trans Φ₀,
    fun p => hproj _, fun p => hnorm _⟩, ?_⟩
  have hd := finrank_real_prod_eq_three hF
  let csNorm_LFR54ROW := normClosedDiscBundleChartedSpace (IB := 𝓘(ℝ, ℝ)) (V := V) hd 1 one_pos
  obtain ⟨Ψ⟩ := nonempty_solidTorusCarrier_diffeomorph_closedDisc_of_orientable.{u} hF oV
  refine ⟨Ψ, fun x => ?_⟩
  have h1 := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorus_isBoundaryPoint_iff.{u} x
  have h2 : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCarrier.{u}.model.IsBoundaryPoint x ↔
      (morseModelWithCornersHalfSpace 2).IsBoundaryPoint (Ψ x) :=
    (Ψ.isLocalDiffeomorph x).isBoundaryPoint_iff (by simp)
  have h3 := normClosedDiscBundle_boundary_iff (IB := 𝓘(ℝ, ℝ)) (V := V) hd 1 one_pos (Ψ x)
  exact h1.symm.trans (h2.trans h3)

end Circle

end DifferentialGeometry.Geometry.Collapse.ZeroModel
end MoveZeroModelRow

section MoveSelectedZeroModelBallsApplications

open Bundle Manifold Set Real Filter Metric
open scoped Topology ContDiff Manifold NNReal ENNReal
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Comparison.Toponogov

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Metric.Convergence

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_selected_zero_stratum_cover_with_model_balls (hE : Module.finrank ℝ E = 3)
    {β : ℕ → ℝ} (hβ : 0 < β 1) (hβone : β 1 < 1) {ζ : ℝ} (hβζ : β 1 < ζ) (hζone : ζ < 1)
    {M : ℕ → Type} [∀ α, TopologicalSpace (M α)] [∀ α, ChartedSpace H (M α)]
    [∀ α, IsManifold I ∞ (M α)] [∀ α, T3Space (M α)] [∀ α, SigmaCompactSpace (M α)]
    [∀ α, ConnectedSpace (M α)] [∀ α, CompactSpace (M α)]
    (g : ∀ α, SmoothRiemannianMetric I (M α))
    (ρ : ∀ α, M α → ℝ) (hρc : ∀ α, Continuous (ρ α)) (hρ : ∀ α x, 0 < ρ α x)
    {ι : Type} {N C : ι → Type} [mN : ∀ b, MetricSpace (N b)] [∀ b, ChartedSpace H (N b)]
    [∀ b, IsManifold I ∞ (N b)] [∀ b, SigmaCompactSpace (N b)] [∀ b, ConnectedSpace (N b)]
    [∀ b, RiemannianBundle (fun x : N b => TangentSpace I x)] [∀ b, IsRiemannianManifold I (N b)]
    [∀ b, CompleteSpace (N b)]
    [∀ b, IsContinuousRiemannianBundle E (fun x : N b => TangentSpace I x)]
    [∀ b, T2Space (TangentBundle I (N b))] [mC : ∀ b, MetricSpace (C b)]
    [∀ b, ProperSpace (C b)]
    (gN : ∀ b, SmoothRiemannianMetric I (N b)) (hgN : ∀ b, IsMetricNorm (I := I) (gN b))
    (hsecN : ∀ b x, Comparison.SectionalBoundedBelowAt (gN b) x 0)
    (n : ∀ b, N b) (o : ∀ b, C b) (Hc : ∀ b, DifferentialGeometry.Geometry.Metric.RadialConeData (o b))
    (hcone : ∀ b : ι, ∀ τ : ℝ, 0 < τ → τ < 1 → ∃ R₀ : ℝ, ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
      Nonempty (@KleinerLottApprox (N b) (C b) ((mN b).rescale R⁻¹ (inv_pos.mpr hR)) (mC b)
        (n b) (o b) τ))
    (hmodel : ∀ a : ℕ → ℕ, Tendsto a atTop atTop → ∀ z : ∀ j, M (a j),
      ∃ b : ι, ∃ k : ℕ → ℕ, StrictMono k ∧
        @DifferentialGeometry.Geometry.Metric.Approximation.PointedGHConverges (fun j => M (a (k j)))
          (fun j => (inducedMetricSpace (g (a (k j)))).rescale (ρ (a (k j)) (z (k j)))⁻¹
            (inv_pos.mpr (hρ _ _)))
          (N b) (mN b) (fun j => z (k j)) (n b) ∧
        (∃ jm : ∀ j, PartialDiffeomorph I I (N b) (M (a (k j))) ∞, (∀ j, jm j (n b) = z (k j)) ∧
          ∀ r : ℝ, 0 < r → ∃ i₀ : ℕ, ∃ hsub : ∀ l,
            ((⟨Metric.ball (n b) r, Metric.isOpen_ball⟩ : TopologicalSpace.Opens (N b)) :
              Set (N b)) ⊆ (jm (l + i₀)).source,
            ∀ K : Set (⟨Metric.ball (n b) r, Metric.isOpen_ball⟩ : TopologicalSpace.Opens (N b)),
              IsCompact K → MetricCPConvergenceOn K 1
                (fun l => DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn (jm (l + i₀)) _ (hsub l)
                  (scaleMetric ((ρ (a (k (l + i₀))) (z (k (l + i₀))))⁻¹ ^ 2)
                    (pow_pos (inv_pos.mpr (hρ _ _)) 2) (g (a (k (l + i₀))))))
                ((gN b).restrictOpen _) ((gN b).restrictOpen _)) ∧
        ∃ Hb : ℕ → ℝ, Tendsto Hb atTop atTop ∧ ∀ j,
          ∀ y ∈ @Metric.ball (M (a (k j)))
            ((inducedMetricSpace (g (a (k j)))).rescale (ρ (a (k j)) (z (k j)))⁻¹
              (inv_pos.mpr (hρ _ _))).toPseudoMetricSpace (z (k j)) (Hb j),
            Comparison.SectionalBoundedBelowAt (scaleMetric ((ρ (a (k j)) (z (k j)))⁻¹ ^ 2)
              (pow_pos (inv_pos.mpr (hρ _ _)) 2) (g (a (k j)))) y (-((Hb j)⁻¹ ^ 2)))
    {e : ℝ} (he : 0 < e) (he1 : e < 1 / 40) :
    ∃ ε δ Λ' T V : ℝ, 0 < ε ∧ ε < 1 / 4 ∧ 0 < δ ∧ 0 < Λ' ∧ 0 < T ∧ 20 * Λ' ≤ T ∧ T ≤ V ∧
      ∃ α₀ : ℕ, ∀ α : ℕ, α₀ < α →
      letI m := inducedMetricSpace (g α)
      ∃ (r : M α → ℝ) (hr : ∀ p, 0 < r p) (b : M α → ι) (η : M α → M α → ℝ),
        (∀ p, T * ρ α p ≤ r p ∧ r p ≤ V * ρ α p) ∧
        ∃ J : Set (M α), J.Finite ∧ J.PairwiseDisjoint (fun i => ball i (r i)) ∧
          (∀ i ∈ J, (ball i (r i) ∩
            {q | @DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank.splittingRank.{0, 0} (M α) (m.rescale (ρ α q)⁻¹ (inv_pos.mpr (hρ α q))) q β 3 = 0}
            ).Nonempty) ∧
          (∀ i ∈ J, ∀ q, dist i q ≤ 10 * r i → r q ≤ 20 * r i ∧ T / 20 ≤ r i / ρ α q) ∧
          (∀ i ∈ J, ∀ q, r i / 10 ≤ dist i q → dist i q ≤ 10 * r i →
            @DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank.HasEuclideanSplitting.{0, 0} (M α) (m.rescale (ρ α q)⁻¹ (inv_pos.mpr (hρ α q))) q 1
              (β 1) ∧
            @DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank.splittingRank.{0, 0} (M α) (m.rescale (ρ α q)⁻¹ (inv_pos.mpr (hρ α q))) q β 3 ≠ 0) ∧
          {q | @DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank.splittingRank.{0, 0} (M α) (m.rescale (ρ α q)⁻¹ (inv_pos.mpr (hρ α q))) q β 3 = 0} ⊆
            ⋃ i ∈ J, ball i (r i / 10) ∧
          (∀ i ∈ J, ∀ q, r i / 10 ≤ dist i q → dist i q ≤ 10 * r i →
            ∃ (Z : Type) (mZ : MetricSpace Z), letI := mZ
              ∃ (z : Z) (F : @KleinerLottApprox (M α)
                (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Z))
                (m.rescale (ρ α q)⁻¹ (inv_pos.mpr (hρ α q))) inferInstance
                q (WithLp.toLp 2 (0, z)) (β 1)),
                ∀ x : M α, (@KleinerLottApprox.toFun (M α)
                  (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Z))
                  (m.rescale (ρ α q)⁻¹ (inv_pos.mpr (hρ α q))) inferInstance
                  q (WithLp.toLp 2 (0, z)) (β 1) F x).fst = WithLp.toLp 2
                  (Function.const (Fin 1) ((ρ α q)⁻¹ * (dist i x - dist i q)))) ∧
          (∀ i ∈ J, ∀ q, r i / 10 ≤ dist i q → dist i q ≤ 10 * r i →
            ∀ (lam : ℝ) (hlam : 0 < lam), Λ' ≤ lam →
            let hri := hr i
            let mr := m.rescale (r i)⁻¹ (inv_pos.mpr hri)
            let gr := scaleMetric ((r i)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hri) 2) (g α)
            let hmr := DifferentialGeometry.Geometry.Metric.Approximation.riemannianEDistOf_scaleMetric_inv_sq_eq_rescale (m := m) (g α)
              (inducedMetricSpace_hmetric (g α)) hri
            let := mr.rescale lam hlam
            letI := (mr.rescale_completeSpace_iff lam hlam).mpr
              ((m.rescale_completeSpace_iff (r i)⁻¹ (inv_pos.mpr hri)).mpr
                (by let := inducedMetricSpace (g α); exact complete_of_compact))
            letI := radialScaledBundle gr lam hlam
            letI  : IsContinuousRiemannianBundle E (fun x : M α => TangentSpace I x) := Bundle.instIsContinuousRiemannianBundle ((scaleMetric (lam ^ 2) (pow_pos hlam 2) gr).toContinuousRiemannianMetric)
            letI := radialScaledManifold (m := mr) gr hmr lam hlam
            let h := scaleMetric (lam ^ 2) (pow_pos hlam 2) gr
            let ψ := fun x => lam * (η i x - η i q)
            ∃ hEnorm : IsMetricNorm h,
              ∃ (Z : Type) (mZ : MetricSpace Z), letI := mZ
                ∃ (z : Z) (κ : KleinerLottApprox q (WithLp.toLp 2 ((0 : ℝ), z)) (β 1)),
                (∀ x, (κ.toFun x).fst = lam *
                  (@dist (M α) mr.toDist i x - @dist (M α) mr.toDist i q)) ∧
                ContMDiffOn I 𝓘(ℝ, ℝ) ∞ ψ (ball q 1) ∧ ψ q = 0 ∧
                (∀ x ∈ ball q 1, ∀ y ∈ ball q 1, |ψ x - ψ y| ≤ (1 + ζ) * dist x y) ∧
                (∀ x ∈ ball q 1, infDist (ψ x) (Ioo (-1 : ℝ) 1) ≤ ζ) ∧
                (∀ t ∈ Ioo (-1 : ℝ) 1, infDist t (ψ '' ball q 1) ≤ ζ) ∧
                ∀ x ∈ ball q 1, ∀ y ∈ ball q ζ⁻¹, 1 < dist x y →
                  ∀ w : TangentSpace I x, h.inner x w w = 1 →
                  intrinsicGeodesic h hEnorm x w (dist x y) = y →
                  |mvfderiv (I := I) ψ x w -
                    ((κ.toFun y).fst - (κ.toFun x).fst) / dist x y| < ζ) ∧
          (∀ i ∈ J, ∀ K : Set (N (b i)), IsCompact K → ∀ a₁ a₂ : N (b i),
            ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a₁) →
            ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a₂) →
            connectedComponentIn Kᶜ a₁ = connectedComponentIn Kᶜ a₂) ∧
          ∀ i ∈ J,
            Nonempty (@KleinerLottApprox (M α) (C (b i))
              (m.rescale (r i)⁻¹ (inv_pos.mpr (hr i))) (mC (b i)) i (o (b i)) δ) ∧
            (letI := m.rescale (r i)⁻¹ (inv_pos.mpr (hr i))
            let gR := scaleMetric ((r i)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hr i)) 2) (g α)
            LipschitzWith (Real.toNNReal (1 + ε)) (η i) ∧
              (∃ O : Set (M α), IsOpen O ∧ {x : M α | 3 / 40 ≤ dist x i ∧ dist x i ≤ 11} ⊆ O ∧
                ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (η i) O) ∧
              (∀ x, |η i x - Metric.infDist x {i}| < e) ∧
              (∀ x, x ∉ {x : M α | 1 / 20 < dist x i ∧ dist x i < 20} →
                η i x = Metric.infDist x {i}) ∧
              (∀ x y, |(η i x - Metric.infDist x {i}) - (η i y - Metric.infDist y {i})| ≤
                ε * dist x y) ∧
              (∀ x, 0 ≤ η i x) ∧ η i i = 0 ∧
              (∀ q ∈ {x : M α | 1 / 10 ≤ dist x i ∧ dist x i ≤ 10},
                1 - ε ≤ Real.sqrt (gR.inner q (gradFun gR (η i) q) (gradFun gR (η i) q)) ∧
                  Real.sqrt (gR.inner q (gradFun gR (η i) q) (gradFun gR (η i) q)) ≤ 1 + ε) ∧
              (∀ x, η i x ∈ Icc (1 / 5 : ℝ) 2 → 1 / 5 - e < dist x i ∧ dist x i < 2 + e) ∧
              η i ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ {x : M α | 1 / 10 ≤ dist x i ∧ dist x i ≤ 10} ∧
              (∃ O' : Set (M α), IsOpen O' ∧ η i ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ O' ∧
                ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (η i) O' ∧ ∀ q ∈ O', gradFun gR (η i) q ≠ 0) ∧
              ∃ L : ℝ, 0 ≤ L ∧ (∀ t, |deriv (annularCutoff cutoffProfile) t| ≤ L) ∧
                ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => annularCutoff cutoffProfile (η i x)) ∧
                (∀ x, annularCutoff cutoffProfile (η i x) ∈ Icc (0 : ℝ) 1) ∧
                (∀ x, η i x ∈ Icc (3 / 10 : ℝ) (4 / 5) → annularCutoff cutoffProfile (η i x) = 1) ∧
                tsupport (fun x => annularCutoff cutoffProfile (η i x)) ⊆
                  {x : M α | 1 / 5 - e < dist x i ∧ dist x i < 9 / 10 + e} ∧
                ∀ q, Real.sqrt (gR.inner q
                  (gradFun gR (fun x => annularCutoff cutoffProfile (η i x)) q)
                  (gradFun gR (fun x => annularCutoff cutoffProfile (η i x)) q)) ≤ L * (1 + ε)) ∧
            ∀ ρ' ∈ Icc (1 / 5 : ℝ) 2, ∃ Ψ : PartialDiffeomorph I I (M α) (N (b i)) ∞,
              Ψ.source = Metric.ball i (ρ' * r i) ∧ Ψ.target = univ := by
  obtain ⟨ε, δ', Λ', hε, hεq, hδ', hΛ', hLCP⟩ :=
    exists_selected_zero_stratum_cover (E := E) (H := H) (I := I) hE hβ hβone hβζ
      hζone
  have hmdim : Module.finrank ℝ E = 2 + 1 := by rw [hE]
  obtain ⟨V, hTV, δ, hδ0, hδδ', α₀, hdata⟩ := exists_uniform_scale_zero_model_data hmdim
    (M := M) (mM := fun α => inducedMetricSpace (g α))
    (hMc := fun α => by let := inducedMetricSpace (g α); exact complete_of_compact) g
    (fun α => inducedMetricSpace_hmetric (g α)) ρ hρ gN hgN hsecN n o Hc hcone hmodel
    (T := 20 * Λ') hε (by linarith) hδ' he he1
  have hmodelN := fun b => model_clauses_of_sectional_nonneg (gN b) (hgN b) (hsecN b)
  have : ∀ b, ProperSpace (N b) := fun b => (hmodelN b).1
  have hT : (0 : ℝ) < 20 * Λ' := by positivity
  refine ⟨ε, δ, Λ', 20 * Λ', V, hε, hεq, hδ0, hΛ', hT, le_rfl, hTV, α₀, fun α hα => ?_⟩
  choose s hsI hs b hbuf hKL hη h3 using hdata α hα
  let η : M α → M α → ℝ := fun p => (hη p).choose
  have hηs : ∀ p, _ := fun p => (hη p).choose_spec
  have hr : ∀ p, 0 < s p * ρ α p := fun p => mul_pos (hs p) (hρ α p)
  have hlower : ∀ p, 20 * Λ' * ρ α p ≤ s p * ρ α p :=
    fun p => mul_le_mul_of_nonneg_right (hsI p).1 (hρ α p).le
  have hupper : ∀ p, s p * ρ α p ≤ V * ρ α p :=
    fun p => mul_le_mul_of_nonneg_right (hsI p).2 (hρ α p).le
  obtain ⟨J, hfin, hdisj, hmeet, hloc, hcond⟩ := hLCP (M α) (g α) (fun i => N (b i))
    (fun i => C (b i)) (fun i => n (b i)) (fun i => o (b i)) (fun i => Hc (b i)) (fun _ => δ) η
    (fun p => s p * ρ α p) (ρ α) (hρc α) (hρ α) hT le_rfl hTV hlower hupper
  obtain ⟨hshell, hcover, hcoord, hadapt, hend⟩ := hcond fun i _ => by
    obtain ⟨-, hFO, -, -, hdiff, -⟩ := hηs i
    obtain ⟨hsmooth, hlip⟩ := radial_original_clauses_of_rescaled (I := I)
      (m := inducedMetricSpace (g α)) (hr i) hFO hdiff
    refine ⟨fun y hy => hbuf i y ?_, (hmodelN (b i)).2.1, (hmodelN (b i)).2.2,
      fun δ₁ hδ₁ hδ₁1 => ?_, hδδ', hKL i, hsmooth, hlip⟩
    · rw [inducedMetricSpace_ball]
      exact hy
    · obtain ⟨R₀, hR₀⟩ := hcone (b i) δ₁ hδ₁ hδ₁1
      exact ⟨R₀, fun R hR hRpos => hR₀ R hRpos hR⟩
  exact ⟨fun p => s p * ρ α p, hr, b, η, fun p => ⟨hlower p, hupper p⟩, J, hfin, hdisj, hmeet,
    hloc, hshell, hcover, hcoord, hadapt, hend, fun i _ => ⟨hKL i, hηs i, h3 i⟩⟩

end DifferentialGeometry.Geometry.Collapse
end MoveSelectedZeroModelBallsApplications

end
