module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.FundamentalGroup.Sphere
public import DifferentialGeometry.Topology.ThreeManifold.StandardSphere.CliffordCoordinates
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedCharts

@[expose] public section

noncomputable section

open Set Function Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology BigOperators EuclideanSpace

namespace DifferentialGeometry.Geometry


def sphereOfPlaneHeight (z : ℂ) (h : ℝ) (he : ‖z‖ ^ 2 + h ^ 2 = 1) : SphereTwo :=
  ⟨DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedCharts.splitCoords.symm (z, h), by
    rw [mem_sphere_zero_iff_norm]
    have hs : ‖DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedCharts.splitCoords.symm (z, h)‖ ^ 2 = 1 := by
      rw [DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedCharts.norm_sq_eq_splitCoords,
        ContinuousLinearEquiv.apply_symm_apply]
      exact he
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hs⟩

def spherePlane (x : SphereTwo) : ℂ := (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedCharts.splitCoords x.val).1

def sphereHeight (x : SphereTwo) : ℝ := (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedCharts.splitCoords x.val).2

theorem sphere_coordinates (x : SphereTwo) :
    ‖spherePlane x‖ ^ 2 + sphereHeight x ^ 2 = 1 := by
  rw [spherePlane, sphereHeight,
    ← DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedCharts.norm_sq_eq_splitCoords,
    mem_sphere_zero_iff_norm.mp x.property, one_pow]

theorem sphere_ext {x y : SphereTwo} (hz : spherePlane x = spherePlane y)
    (hh : sphereHeight x = sphereHeight y) : x = y := by
  apply Subtype.ext
  apply DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedCharts.splitCoords.injective
  exact Prod.ext hz hh

theorem spherePlane_ofPlaneHeight (z : ℂ) (h : ℝ) (he : ‖z‖ ^ 2 + h ^ 2 = 1) :
    spherePlane (sphereOfPlaneHeight z h he) = z :=
  congrArg Prod.fst (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedCharts.splitCoords.apply_symm_apply (z, h))

theorem sphereHeight_ofPlaneHeight (z : ℂ) (h : ℝ) (he : ‖z‖ ^ 2 + h ^ 2 = 1) :
    sphereHeight (sphereOfPlaneHeight z h he) = h :=
  congrArg Prod.snd (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedCharts.splitCoords.apply_symm_apply (z, h))

theorem sphereHeight_bounds (x : SphereTwo) :
    -1 ≤ sphereHeight x ∧ sphereHeight x ≤ 1 := by
  have he := sphere_coordinates x
  have hp := sq_nonneg ‖spherePlane x‖
  constructor <;> nlinarith

theorem spherePlane_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ spherePlane := by
  let c := (ContinuousLinearMap.fst ℝ ℂ ℝ).comp
    DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedCharts.splitCoords.toContinuousLinearMap
  exact c.contDiff.contMDiff.comp contMDiff_coe_sphere

theorem sphereHeight_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ sphereHeight := by
  let c := (ContinuousLinearMap.snd ℝ ℂ ℝ).comp
    DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedCharts.splitCoords.toContinuousLinearMap
  exact c.contDiff.contMDiff.comp contMDiff_coe_sphere

def sphereEquatorRadius (s : ℝ) : ℝ := √(1 - ThreeManifold.seamClamp s ^ 2)

theorem sphereEquatorRadius_sq (s : ℝ) :
    sphereEquatorRadius s ^ 2 = 1 - ThreeManifold.seamClamp s ^ 2 := by
  apply Real.sq_sqrt
  have hl := ThreeManifold.neg_one_le_seamClamp s
  have hr := ThreeManifold.seamClamp_le_one s
  nlinarith

theorem sphereEquatorRadius_pos {s : ℝ} (hs : s ∈ Ioo (-1) 1) :
    0 < sphereEquatorRadius s := by
  rw [sphereEquatorRadius, ThreeManifold.seamClamp_of_mem hs.1.le hs.2.le]
  apply Real.sqrt_pos.mpr
  nlinarith [hs.1, hs.2]

def sphereEquatorMap (y : Circle × ℝ) : SphereTwo :=
  sphereOfPlaneHeight (sphereEquatorRadius y.2 • (y.1 : ℂ)) (ThreeManifold.seamClamp y.2) (by
    have hr : 0 ≤ sphereEquatorRadius y.2 := Real.sqrt_nonneg _
    rw [norm_smul, Real.norm_of_nonneg hr, Circle.norm_coe, mul_one,
      sphereEquatorRadius_sq]
    ring)

def sphereEquatorInverse (x : SphereTwo) : Circle × ℝ :=
  (ThreeManifold.unitOf (spherePlane x), sphereHeight x)

theorem sphereEquatorMap_plane (y : Circle × ℝ) :
    spherePlane (sphereEquatorMap y) = sphereEquatorRadius y.2 • (y.1 : ℂ) :=
  spherePlane_ofPlaneHeight _ _ _

theorem sphereEquatorMap_height (y : Circle × ℝ) :
    sphereHeight (sphereEquatorMap y) = ThreeManifold.seamClamp y.2 :=
  sphereHeight_ofPlaneHeight _ _ _

theorem sphereEquator_height_mem {x : SphereTwo} (hx : spherePlane x ≠ 0) :
    sphereHeight x ∈ Ioo (-1) 1 := by
  have hp := norm_pos_iff.mpr hx
  have he := sphere_coordinates x
  have hb := sphereHeight_bounds x
  constructor <;> nlinarith

theorem sphereEquatorRadius_height (x : SphereTwo) :
    sphereEquatorRadius (sphereHeight x) = ‖spherePlane x‖ := by
  have hb := sphereHeight_bounds x
  rw [sphereEquatorRadius, ThreeManifold.seamClamp_of_mem hb.1 hb.2]
  have he : 1 - sphereHeight x ^ 2 = ‖spherePlane x‖ ^ 2 := by
    linarith [sphere_coordinates x]
  rw [he, Real.sqrt_sq (norm_nonneg _)]

theorem sphereEquatorRadius_smooth :
    ContDiffOn ℝ ∞ sphereEquatorRadius (Ioo (-1) 1) := by
  intro s hs
  have hn : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
  have hd : ContDiffAt ℝ ∞ (fun t : ℝ => √(1 - t ^ 2)) s :=
    (Real.contDiffAt_sqrt hn).comp s (contDiff_const.sub (contDiff_id.pow 2)).contDiffAt
  apply hd.contDiffWithinAt.congr
  · intro t ht
    rw [sphereEquatorRadius, ThreeManifold.seamClamp_of_mem ht.1.le ht.2.le]
  · rw [sphereEquatorRadius, ThreeManifold.seamClamp_of_mem hs.1.le hs.2.le]

def sphereEquatorCoordinates :
    PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) (Circle × ℝ) SphereTwo ∞ where
  toFun := sphereEquatorMap
  invFun := sphereEquatorInverse
  source := {y | -1 < y.2 ∧ y.2 < 1}
  target := {x | spherePlane x ≠ 0}
  map_source' := by
    intro y hy
    change spherePlane (sphereEquatorMap y) ≠ 0
    rw [sphereEquatorMap_plane]
    exact smul_ne_zero (sphereEquatorRadius_pos hy).ne' (Circle.coe_ne_zero _)
  map_target' := fun x hx => sphereEquator_height_mem hx
  left_inv' := by
    intro y hy
    apply Prod.ext
    · change ThreeManifold.unitOf (spherePlane (sphereEquatorMap y)) = y.1
      rw [sphereEquatorMap_plane]
      exact ThreeManifold.unitOf_smul (sphereEquatorRadius_pos hy) y.1
    · exact (sphereEquatorMap_height y).trans (ThreeManifold.seamClamp_of_mem hy.1.le hy.2.le)
  right_inv' := by
    intro x hx
    apply sphere_ext
    · rw [sphereEquatorMap_plane]
      change sphereEquatorRadius (sphereHeight x) •
        (ThreeManifold.unitOf (spherePlane x) : ℂ) = spherePlane x
      rw [sphereEquatorRadius_height, ThreeManifold.norm_smul_unitOf]
    · rw [sphereEquatorMap_height]
      exact ThreeManifold.seamClamp_of_mem (sphereHeight_bounds x).1 (sphereHeight_bounds x).2
  open_source :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  open_target := isOpen_ne.preimage spherePlane_smooth.continuous
  contMDiffOn_toFun := by
    have ho : IsOpen {y : Circle × ℝ | -1 < y.2 ∧ y.2 < 1} :=
      (isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)
    apply ThreeManifold.contMDiffOn_sphere_of_val ho
    have hs : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun y : Circle × ℝ => y.2) {y | -1 < y.2 ∧ y.2 < 1} :=
      contMDiff_snd.contMDiffOn
    have hr := sphereEquatorRadius_smooth.contMDiffOn.comp hs (fun y hy => hy)
    have hp := ThreeManifold.contMDiffOn_smul_of_real hr
      (ThreeManifold.contMDiff_circle_coe.comp contMDiff_fst).contMDiffOn
    have hh : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun y : Circle × ℝ => ThreeManifold.seamClamp y.2) {y | -1 < y.2 ∧ y.2 < 1} := by
      apply hs.congr
      intro y hy
      exact ThreeManifold.seamClamp_of_mem hy.1.le hy.2.le
    exact DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedCharts.splitCoords.symm.contDiff.contMDiff.comp_contMDiffOn
      (hp.prodMk_space hh)
  contMDiffOn_invFun :=
    (ThreeManifold.contMDiffOn_unitOf.comp spherePlane_smooth.contMDiffOn (fun x hx => hx)).prodMk
      sphereHeight_smooth.contMDiffOn

theorem sphereEquatorCoordinates_source :
    sphereEquatorCoordinates.source = {y | -1 < y.2 ∧ y.2 < 1} := rfl

theorem sphereEquatorCoordinates_apply (y : Circle × ℝ) :
    sphereEquatorCoordinates y = sphereEquatorMap y := rfl

def sphereEquator (t : Circle) : SphereTwo :=
  sphereOfPlaneHeight (t : ℂ) 0 (by rw [Circle.norm_coe]; norm_num)

theorem sphereEquator_plane (t : Circle) : spherePlane (sphereEquator t) = (t : ℂ) :=
  spherePlane_ofPlaneHeight _ _ _

theorem sphereEquator_height (t : Circle) : sphereHeight (sphereEquator t) = 0 :=
  sphereHeight_ofPlaneHeight _ _ _

theorem sphere_eq_sphereEquator_of_height_zero (x : SphereTwo)
    (hx : sphereHeight x = 0) :
    x = sphereEquator (ThreeManifold.unitOf (spherePlane x)) := by
  have hn : ‖spherePlane x‖ = 1 := by
    have hc := sphere_coordinates x
    rw [hx] at hc
    nlinarith [norm_nonneg (spherePlane x)]
  apply sphere_ext
  · rw [sphereEquator_plane]
    have hu := ThreeManifold.norm_smul_unitOf (spherePlane x)
    rw [hn, one_smul] at hu
    exact hu.symm
  · rw [sphereEquator_height, hx]

end DifferentialGeometry.Geometry
