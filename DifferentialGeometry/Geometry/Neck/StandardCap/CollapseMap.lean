module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.MetricSpace.Lipschitz
public import DifferentialGeometry.Geometry.Neck.StandardCap.CollapseProfile
public import DifferentialGeometry.Geometry.Neck.InsertionMetric
public import DifferentialGeometry.Geometry.Metric.ChartLipschitz.DistanceComparison
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.SMul
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Separation.CompletelyRegular
import all Mathlib.Topology.Separation.Regular
import all Mathlib.Topology.UniformSpace.Uniformizable
import all Mathlib.Topology.VectorBundle.Constructions
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

open DifferentialGeometry.Geometry.Coordinates

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.RicciFlow.StandardCap
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.Geometry.Neck.StandardCap

abbrev CollapseMap.E3 := EuclideanSpace ℝ (Fin 3)
abbrev CollapseMap.S2 := Metric.sphere (0 : CollapseMap.E3) 1
abbrev CollapseMap.EuclideanSpaceTimesLine := EuclideanSpace ℝ (Fin 2) × ℝ
abbrev CollapseMap.CylinderModel := (𝓡 2).prod 𝓘(ℝ)

def collapseMapAmbient (A : ℝ) (q : CollapseMap.S2 × ℝ) : CollapseMap.E3 :=
  max 0 (collapseRadius A q.2) • (q.1 : CollapseMap.E3)

theorem collapseMapAmbient_norm (A : ℝ) (q : CollapseMap.S2 × ℝ) :
    ‖collapseMapAmbient A q‖ = max 0 (collapseRadius A q.2) := by
  simp only [collapseMapAmbient, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere,
    mul_one, abs_of_nonneg (le_max_left (0 : ℝ) (collapseRadius A q.2))]

private theorem continuous_collapseMapAmbient (A : ℝ) : Continuous (collapseMapAmbient A) :=
  (continuous_const.max ((contDiff_collapseRadius A).continuous.comp continuous_snd)).smul
    (continuous_subtype_val.comp continuous_fst)

theorem collapseMapAmbient_mem {A B : ℝ} (hA : 0 < A) (hAB : 2 * A < B)
    (q : DifferentialGeometry.Geometry.Neck.openCylinder B) : collapseMapAmbient A q.val ∈ Geometry.Neck.insertionBall B := by
  change ‖collapseMapAmbient A q.val‖ < transitionEnd + B
  rw [collapseMapAmbient_norm]
  have hB : 0 < B := by linarith
  apply max_lt
  · linarith [transitionEnd_pos]
  · by_cases hz : q.val.2 ≤ 0
    · have h := monotone_collapseRadius A hz
      rw [collapseRadius_zero hA] at h
      linarith
    · rw [collapseRadius_eq_conformalRadius (by linarith),
        conformalRadius_cylindrical (not_le.mp hz).le]
      linarith [q.property.2]

def collapseMap {A B : ℝ} (hA : 0 < A) (hAB : 2 * A < B) :
    DifferentialGeometry.Geometry.Neck.openCylinder B → Geometry.Neck.insertionBall B :=
  fun q => ⟨collapseMapAmbient A q.val, collapseMapAmbient_mem hA hAB q⟩

theorem collapseMap_apply {A B : ℝ} (hA : 0 < A) (hAB : 2 * A < B)
    (q : DifferentialGeometry.Geometry.Neck.openCylinder B) :
    (collapseMap hA hAB q : CollapseMap.E3) = max 0 (collapseRadius A q.val.2) • (q.val.1 : CollapseMap.E3) := rfl

theorem continuous_collapseMap {A B : ℝ} (hA : 0 < A) (hAB : 2 * A < B) :
    Continuous (collapseMap hA hAB) :=
  ((continuous_collapseMapAmbient A).comp continuous_subtype_val).subtype_mk _

theorem collapseMap_collapsed {A B : ℝ} (hA : 0 < A) (hAB : 2 * A < B)
    (q : DifferentialGeometry.Geometry.Neck.openCylinder B) (hq : q.val.2 ≤ collapseTip A) :
    (collapseMap hA hAB q : CollapseMap.E3) = 0 := by
  have hr := monotone_collapseRadius A hq
  rw [collapseRadius_tip] at hr
  rw [collapseMap_apply, max_eq_left hr, zero_smul]

theorem collapseMap_ne_zero_of_tip_lt {A B : ℝ} (hA : 0 < A) (hAB : 2 * A < B)
    (q : DifferentialGeometry.Geometry.Neck.openCylinder B) (hq : collapseTip A < q.val.2) :
    (collapseMap hA hAB q : CollapseMap.E3) ≠ 0 := by
  intro heq
  have hn := congrArg norm heq
  change ‖collapseMapAmbient A q.val‖ = ‖(0 : CollapseMap.E3)‖ at hn
  rw [collapseMapAmbient_norm, max_eq_right (collapseRadius_pos_iff.mpr hq).le,
    norm_zero] at hn
  exact (collapseRadius_pos_iff.mpr hq).ne' hn

theorem collapseMap_radial {A B : ℝ} (hA : 0 < A) (hAB : 2 * A < B)
    (q : DifferentialGeometry.Geometry.Neck.openCylinder B) (hq : collapseTip A ≤ q.val.2) :
    (collapseMap hA hAB q : CollapseMap.E3) = collapseRadius A q.val.2 • (q.val.1 : CollapseMap.E3) := by
  have hr := monotone_collapseRadius A hq
  rw [collapseRadius_tip] at hr
  rw [collapseMap_apply, max_eq_right hr]

theorem collapseMap_retained {A B : ℝ} (hA : 0 < A) (hAB : 2 * A < B)
    (q : DifferentialGeometry.Geometry.Neck.openCylinder B) (hq : 0 ≤ q.val.2) :
    (collapseMap hA hAB q : CollapseMap.E3) = (transitionEnd + q.val.2) • (q.val.1 : CollapseMap.E3) := by
  rw [collapseMap_apply, collapseRadius_eq_conformalRadius (by linarith),
    max_eq_right (conformalRadius_pos _).le, conformalRadius_cylindrical hq]

theorem collapseMap_insertionMap {A B : ℝ} (hA : 0 < A) (hAB : 2 * A < B)
    (q : Geometry.Neck.insertionCylinder A B) :
    collapseMap hA hAB (Opens.inclusion (Geometry.Neck.insertionCylinder_le_original hAB) q) =
      Geometry.Neck.insertionMap hA hAB q := by
  apply Subtype.ext
  rw [collapseMap_apply, Geometry.Neck.insertionMap_apply]
  change max 0 (collapseRadius A q.val.2) • (q.val.1 : CollapseMap.E3) = conformalMap q.val
  rw [collapseRadius_eq_conformalRadius q.property.1.le,
    max_eq_right (conformalRadius_pos _).le]
  rfl

theorem contMDiffAt_collapseMap_of_height_ne {A B : ℝ} (hA : 0 < A)
    (hAB : 2 * A < B) (q : DifferentialGeometry.Geometry.Neck.openCylinder B)
    (hq : q.val.2 ≠ collapseTip A) :
    ContMDiffAt CollapseMap.CylinderModel (𝓡 3) ∞ (collapseMap hA hAB) q := by
  apply codRestr_contMDiffAt (fun u => collapseMapAmbient_mem hA hAB u)
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · have heq : (fun u : DifferentialGeometry.Geometry.Neck.openCylinder B => collapseMapAmbient A u.val)
        =ᶠ[𝓝 q] (fun _ => (0 : CollapseMap.E3)) := by
      filter_upwards [((continuous_snd.comp continuous_subtype_val).continuousAt
        (Iio_mem_nhds hlt))] with u hu
      exact collapseMap_collapsed hA hAB u hu.le
    exact heq.contMDiffAt_iff.mpr contMDiffAt_const
  · have hs : ContMDiff CollapseMap.CylinderModel (𝓡 3) ∞
        (fun u : DifferentialGeometry.Geometry.Neck.openCylinder B =>
          collapseRadius A u.val.2 • (u.val.1 : CollapseMap.E3)) :=
      ((contDiff_collapseRadius A).contMDiff.comp
        (contMDiff_snd.comp (contMDiff_subtype_val (U := DifferentialGeometry.Geometry.Neck.openCylinder B)))).smul
        ((contMDiff_coe_sphere (n := 2)).comp
          (contMDiff_fst.comp (contMDiff_subtype_val (U := DifferentialGeometry.Geometry.Neck.openCylinder B))))
    have heq : (fun u : DifferentialGeometry.Geometry.Neck.openCylinder B => collapseMapAmbient A u.val)
        =ᶠ[𝓝 q] (fun u => collapseRadius A u.val.2 • (u.val.1 : CollapseMap.E3)) := by
      filter_upwards [((continuous_snd.comp continuous_subtype_val).continuousAt
        (Ioi_mem_nhds hgt))] with u hu
      exact collapseMap_radial hA hAB u hu.le
    exact heq.contMDiffAt_iff.mpr hs.contMDiffAt

theorem collapseMap_mfderiv_of_height_lt {A B : ℝ} (hA : 0 < A)
    (hAB : 2 * A < B) (q : DifferentialGeometry.Geometry.Neck.openCylinder B)
    (hq : q.val.2 < collapseTip A) :
    mfderiv CollapseMap.CylinderModel (𝓡 3) (collapseMap hA hAB) q = 0 := by
  have heq : collapseMap hA hAB =ᶠ[𝓝 q] (fun _ => collapseMap hA hAB q) := by
    filter_upwards [((continuous_snd.comp continuous_subtype_val).continuousAt
      (Iio_mem_nhds hq))] with u hu
    apply Subtype.ext
    rw [collapseMap_collapsed hA hAB u hu.le, collapseMap_collapsed hA hAB q hq.le]
  rw [heq.mfderiv_eq (I := CollapseMap.CylinderModel) (I' := 𝓡 3), mfderiv_const,
    ContinuousLinearMap.comp_zero]

private def smoothRadialMap (A : ℝ) (q : CollapseMap.S2 × ℝ) : CollapseMap.E3 :=
  collapseRadius A q.2 • (q.1 : CollapseMap.E3)

private theorem smooth_smoothRadialMap (A : ℝ) : ContMDiff CollapseMap.CylinderModel (𝓡 3) ∞ (smoothRadialMap A) :=
  ((contDiff_collapseRadius A).contMDiff.comp contMDiff_snd).smul
    ((contMDiff_coe_sphere (n := 2)).comp contMDiff_fst)

private theorem profile_mfderiv (A z t : ℝ) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (collapseRadius A) z t = deriv (collapseRadius A) z * t := by
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (collapseRadius A) z t = _
  rw [((contDiff_collapseRadius A).differentiable (by simp) z).hasDerivAt.hasFDerivAt.fderiv]
  change t * deriv (collapseRadius A) z = deriv (collapseRadius A) z * t
  exact mul_comm _ _

private theorem radial_product_mfderiv (A : ℝ) (q : CollapseMap.S2 × ℝ) (v : TangentSpace CollapseMap.CylinderModel q) :
    mfderiv CollapseMap.CylinderModel CollapseMap.CylinderModel (Prod.map (id : CollapseMap.S2 → CollapseMap.S2) (collapseRadius A)) q v =
      (v.1, deriv (collapseRadius A) q.2 * v.2) := by
  have h := congrArg (fun D => D v) (mfderiv_prodMap (I := 𝓡 2) (I' := 𝓘(ℝ))
    (J := 𝓡 2) (J' := 𝓘(ℝ)) (f := id) (g := collapseRadius A)
    mdifferentiableAt_id
    ((contDiff_collapseRadius A).contMDiff.mdifferentiable (by decide) q.2))
  rw [mfderiv_id] at h
  change mfderiv CollapseMap.CylinderModel CollapseMap.CylinderModel (Prod.map (id : CollapseMap.S2 → CollapseMap.S2) (collapseRadius A)) q v =
    (v.1, mfderiv 𝓘(ℝ) 𝓘(ℝ) (collapseRadius A) q.2 v.2) at h
  exact h.trans (congrArg (fun t : ℝ => (v.1, t)) (profile_mfderiv A q.2 v.2))

private theorem smoothRadialMap_mfderiv (A : ℝ) (q : CollapseMap.S2 × ℝ) (v : TangentSpace CollapseMap.CylinderModel q) :
    mfderiv CollapseMap.CylinderModel (𝓡 3) (smoothRadialMap A) q v =
      (deriv (collapseRadius A) q.2 * v.2) • (q.1 : CollapseMap.E3) +
        collapseRadius A q.2 • DifferentialGeometry.Geometry.dIncl (n := 2) q.1 v.1 := by
  have hprod : MDifferentiableAt CollapseMap.CylinderModel CollapseMap.CylinderModel (Prod.map (id : CollapseMap.S2 → CollapseMap.S2) (collapseRadius A)) q :=
    mdifferentiableAt_id.prodMap
      ((contDiff_collapseRadius A).contMDiff.mdifferentiable (by decide) q.2)
  have h := congrArg (fun D => D v) (mfderiv_comp (I := CollapseMap.CylinderModel) (I' := CollapseMap.CylinderModel) (I'' := 𝓡 3) q
    ((DifferentialGeometry.Geometry.Riemannian.euclideanPolarMap_smooth (E := CollapseMap.E3) (n := 2)).mdifferentiable
      (by decide) _) hprod)
  change mfderiv CollapseMap.CylinderModel (𝓡 3) (smoothRadialMap A) q v =
    mfderiv CollapseMap.CylinderModel (𝓡 3) DifferentialGeometry.Geometry.Riemannian.euclideanPolarMap
      (q.1, collapseRadius A q.2)
      (mfderiv CollapseMap.CylinderModel CollapseMap.CylinderModel (Prod.map (id : CollapseMap.S2 → CollapseMap.S2) (collapseRadius A)) q v) at h
  rw [radial_product_mfderiv] at h
  exact h.trans (DifferentialGeometry.Geometry.Riemannian.euclideanPolarMap_mfderiv
    (n := 2) (q.1, collapseRadius A q.2) (v.1, deriv (collapseRadius A) q.2 * v.2))

theorem collapseMap_mfderiv_of_tip_lt {A B : ℝ} (hA : 0 < A) (hAB : 2 * A < B)
    (q : DifferentialGeometry.Geometry.Neck.openCylinder B) (hq : collapseTip A < q.val.2)
    (v : TangentSpace CollapseMap.CylinderModel q) :
    mfderiv CollapseMap.CylinderModel (𝓡 3) (collapseMap hA hAB) q v =
      (deriv (collapseRadius A) q.val.2 * v.2) • (q.val.1 : CollapseMap.E3) +
        collapseRadius A q.val.2 • DifferentialGeometry.Geometry.dIncl (n := 2) q.val.1 v.1 := by
  have heq : (fun u : DifferentialGeometry.Geometry.Neck.openCylinder B => collapseMapAmbient A u.val)
      =ᶠ[𝓝 q] (fun u => smoothRadialMap A u.val) := by
    filter_upwards [((continuous_snd.comp continuous_subtype_val).continuousAt
      (Ioi_mem_nhds hq))] with u hu
    exact collapseMap_radial hA hAB u hu.le
  have hinc := congrArg (fun D => D v) (mfderiv_comp q
    ((contMDiff_subtype_val (I := 𝓡 3) (U := Geometry.Neck.insertionBall B) (n := ∞)).mdifferentiable (by decide)
      (collapseMap hA hAB q))
    ((contMDiffAt_collapseMap_of_height_ne hA hAB q hq.ne').mdifferentiableAt (by decide)))
  change mfderiv CollapseMap.CylinderModel (𝓡 3) (fun u : DifferentialGeometry.Geometry.Neck.openCylinder B =>
      collapseMapAmbient A u.val) q v =
    mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Geometry.Neck.insertionBall B → CollapseMap.E3) (collapseMap hA hAB q)
      (mfderiv CollapseMap.CylinderModel (𝓡 3) (collapseMap hA hAB) q v) at hinc
  rw [mfderiv_subtype_val_apply] at hinc
  have hlocal := congrArg (fun D => D v) (heq.mfderiv_eq (I := CollapseMap.CylinderModel) (I' := 𝓡 3))
  have hres := congrArg (fun D => D v) (mfderiv_comp q
    ((smooth_smoothRadialMap A).mdifferentiable (by decide) q.val)
    ((contMDiff_subtype_val (I := CollapseMap.CylinderModel) (U := DifferentialGeometry.Geometry.Neck.openCylinder B) (n := ∞)).mdifferentiable
      (by decide) q))
  change mfderiv CollapseMap.CylinderModel (𝓡 3) (fun u : DifferentialGeometry.Geometry.Neck.openCylinder B =>
      smoothRadialMap A u.val) q v =
    mfderiv CollapseMap.CylinderModel (𝓡 3) (smoothRadialMap A) q.val
      (mfderiv CollapseMap.CylinderModel CollapseMap.CylinderModel (Subtype.val : DifferentialGeometry.Geometry.Neck.openCylinder B → CollapseMap.S2 × ℝ) q v) at hres
  rw [mfderiv_subtype_val_apply] at hres
  exact hinc.symm.trans (hlocal.trans (hres.trans (smoothRadialMap_mfderiv A q.val v)))

section ReverseChart
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [RegularSpace M]
  {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [RegularSpace N]

end ReverseChart

private def ambientClamp (A : ℝ) (q : CollapseMap.E3 × ℝ) : CollapseMap.E3 :=
  max 0 (collapseRadius A q.2) • q.1

private theorem lipschitz_ambientScalar (A : ℝ) :
    LipschitzWith 1 (fun q : CollapseMap.E3 × ℝ => max 0 (collapseRadius A q.2)) := by
  intro x y
  have h := (((lipschitzWith_collapseRadius A).const_max 0).comp
    (LipschitzWith.prod_snd : LipschitzWith 1 (Prod.snd : CollapseMap.E3 × ℝ → ℝ))) x y
  simpa only [one_mul, Function.comp_apply] using h

private theorem smooth_scalarMultiplication : ContDiff ℝ 1 (fun q : ℝ × CollapseMap.E3 => q.1 • q.2) :=
  contDiff_fst.smul contDiff_snd

private theorem locallyLipschitz_scalarMultiplication :
    LocallyLipschitz (fun q : ℝ × CollapseMap.E3 => q.1 • q.2) :=
  smooth_scalarMultiplication.locallyLipschitz

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem locallyLipschitz_ambientClamp (A : ℝ) : LocallyLipschitz (ambientClamp A) := by
  have hpair : LocallyLipschitz (fun q : CollapseMap.E3 × ℝ => (max 0 (collapseRadius A q.2), q.1)) :=
    (lipschitz_ambientScalar A).locallyLipschitz.prodMk
      (LipschitzWith.prod_fst : LipschitzWith 1 (Prod.fst : CollapseMap.E3 × ℝ → CollapseMap.E3)).locallyLipschitz
  change LocallyLipschitz ((fun q : ℝ × CollapseMap.E3 => q.1 • q.2) ∘
    fun q : CollapseMap.E3 × ℝ => (max 0 (collapseRadius A q.2), q.1))
  exact locallyLipschitz_scalarMultiplication.comp hpair

private def cylinderAmbientInclusion {B : ℝ}
    (q : DifferentialGeometry.Geometry.Neck.openCylinder B) : CollapseMap.E3 × ℝ := ((q.val.1 : CollapseMap.E3), q.val.2)

private theorem cylinderAmbientInclusion_smooth (B : ℝ) :
    ContMDiff CollapseMap.CylinderModel 𝓘(ℝ, CollapseMap.E3 × ℝ) ∞ (cylinderAmbientInclusion (B := B)) :=
  (((contMDiff_coe_sphere (n := 2)).comp contMDiff_fst).prodMk_space contMDiff_snd).comp
    (contMDiff_subtype_val (U := DifferentialGeometry.Geometry.Neck.openCylinder B))

private theorem euclidean_open_chart (B : ℝ) (p x : Geometry.Neck.insertionBall B) :
    extChartAt (𝓡 3) p x = (x : CollapseMap.E3) := by
  simp [extChartAt, TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq]

private theorem collapseMap_coordinate_lipschitz {A B : ℝ} (hA : 0 < A) (hAB : 2 * A < B)
    (g : SmoothRiemannianMetric CollapseMap.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (k : SmoothRiemannianMetric (𝓡 3) (Geometry.Neck.insertionBall B))
    (p : DifferentialGeometry.Geometry.Neck.openCylinder B) :
    ∃ C : ℝ≥0, ∃ s ∈ 𝓝 (metricChartEuclideanEquiv g p (extChartAt CollapseMap.CylinderModel p p)),
      LipschitzOnWith C (euclideanChartExpression g k (collapseMap hA hAB) p
        (collapseMap hA hAB p)) s := by
  let A0 := metricChartEuclideanEquiv g p
  let D := metricChartEuclideanEquiv k (collapseMap hA hAB p)
  let φ := extChartAt CollapseMap.CylinderModel p
  let center := A0 (φ p)
  let χ := φ.symm ∘ A0.symm
  let e := cylinderAmbientInclusion ∘ χ
  have hφi : ContMDiffAt 𝓘(ℝ, CollapseMap.EuclideanSpaceTimesLine) CollapseMap.CylinderModel ∞ φ.symm (φ p) := by
    simpa only [CollapseMap.CylinderModel.range_eq_univ, contMDiffWithinAt_univ] using
      (contMDiffWithinAt_extChartAt_symm_range_self (I := CollapseMap.CylinderModel) (n := ∞) p)
  have hφi' : ContMDiffAt 𝓘(ℝ, CollapseMap.EuclideanSpaceTimesLine) CollapseMap.CylinderModel ∞ φ.symm (A0.symm center) := by
    simpa only [center, ContinuousLinearEquiv.symm_apply_apply] using hφi
  have hχ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ CollapseMap.EuclideanSpaceTimesLine))) CollapseMap.CylinderModel ∞ χ center :=
    hφi'.comp center A0.symm.contDiff.contMDiff.contMDiffAt
  have he : ContDiffAt ℝ ∞ e center :=
    ((cylinderAmbientInclusion_smooth B).contMDiffAt.comp center hχ).contDiffAt
  obtain ⟨Ce, te, hte, hLe⟩ := (he.of_le (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).exists_lipschitzOnWith
  obtain ⟨CG, tG, htG, hLG⟩ := locallyLipschitz_ambientClamp A (e center)
  let s := te ∩ e ⁻¹' tG
  have hs : s ∈ 𝓝 center := inter_mem hte (he.continuousAt.preimage_mem_nhds htG)
  have hcomp : LipschitzOnWith (CG * Ce) (ambientClamp A ∘ e) s :=
    hLG.comp (hLe.mono inter_subset_left)
      ((mapsTo_preimage e tG).mono_left inter_subset_right)
  have hD := D.toContinuousLinearMap.lipschitzWith.comp_lipschitzOnWith hcomp
  refine ⟨‖D.toContinuousLinearMap‖₊ * (CG * Ce), s, hs, ?_⟩
  have heq : euclideanChartExpression g k (collapseMap hA hAB) p
      (collapseMap hA hAB p) = D ∘ ambientClamp A ∘ e := by
    funext z
    change D (extChartAt (𝓡 3) (collapseMap hA hAB p)
      (collapseMap hA hAB (χ z))) = D (ambientClamp A (e z))
    rw [euclidean_open_chart]
    rfl
  rw [heq]
  exact hD

theorem collapseMap_local_intrinsic_bound {A B : ℝ} (hA : 0 < A) (hAB : 2 * A < B)
    (g : SmoothRiemannianMetric CollapseMap.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (k : SmoothRiemannianMetric (𝓡 3) (Geometry.Neck.insertionBall B))
    (p : DifferentialGeometry.Geometry.Neck.openCylinder B) :
    ∃ L : ℝ≥0, ∃ t ∈ 𝓝 p, ∀ x ∈ t, ∀ y ∈ t,
      riemannianEDistOf k (collapseMap hA hAB x) (collapseMap hA hAB y) ≤
        L * riemannianEDistOf g x y :=
  DifferentialGeometry.Geometry.Metric.locallyLipschitz_of_lipschitzOn_chartExpression
    g k (collapseMap hA hAB) p (continuous_collapseMap hA hAB).continuousAt
    (collapseMap_coordinate_lipschitz hA hAB g k p)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem locallyLipschitz_collapseMap {A B η : ℝ} (hA : 0 < A) (hAB : 2 * A < B)
    (hη : 0 < η) (g : SmoothRiemannianMetric CollapseMap.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B)) :
    (let cg := g.toContinuousRiemannianMetric
     letI : RiemannianBundle (TangentSpace CollapseMap.CylinderModel : DifferentialGeometry.Geometry.Neck.openCylinder B → Type _) :=
       ⟨cg.toRiemannianMetric⟩
     letI : IsContinuousRiemannianBundle CollapseMap.EuclideanSpaceTimesLine
       (TangentSpace CollapseMap.CylinderModel : DifferentialGeometry.Geometry.Neck.openCylinder B → Type _) :=
       inferInstance
     letI : PseudoEMetricSpace (DifferentialGeometry.Geometry.Neck.openCylinder B) :=
       .ofRiemannianMetric CollapseMap.CylinderModel (DifferentialGeometry.Geometry.Neck.openCylinder B)
     let k := Geometry.Neck.insertedMetric hA hAB hη g
     let ck := k.toContinuousRiemannianMetric
     letI : RiemannianBundle (TangentSpace (𝓡 3) : Geometry.Neck.insertionBall B → Type _) :=
       ⟨ck.toRiemannianMetric⟩
     letI : IsContinuousRiemannianBundle CollapseMap.E3 (TangentSpace (𝓡 3) : Geometry.Neck.insertionBall B → Type _) :=
       inferInstance
     letI : PseudoEMetricSpace (Geometry.Neck.insertionBall B) := .ofRiemannianMetric (𝓡 3) (Geometry.Neck.insertionBall B)
     LocallyLipschitz (collapseMap hA hAB)) :=
  (locallyLipschitz_iff_local_riemannianEDistOf_le g (Geometry.Neck.insertedMetric hA hAB hη g)
    (collapseMap hA hAB)).mpr (collapseMap_local_intrinsic_bound hA hAB g _)

end DifferentialGeometry.Geometry.Neck.StandardCap
