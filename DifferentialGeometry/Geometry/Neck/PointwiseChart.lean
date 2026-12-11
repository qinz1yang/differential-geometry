module

public import DifferentialGeometry.Geometry.Metric.CylinderRotation
public import DifferentialGeometry.Geometry.Neck.NormalizedDatum.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Order.OrderClosed
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Neck.NormalizedDatum

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Neck

abbrev PointwiseChart.E3 := EuclideanSpace ℝ (Fin 3)
abbrev PointwiseChart.S2 := Metric.sphere (0 : PointwiseChart.E3) 1

def openCylinder (L : ℝ) : Opens (PointwiseChart.S2 × ℝ) :=
  ⟨{q | q.2 ∈ Ioo (-L) L}, isOpen_Ioo.preimage continuous_snd⟩

theorem roundCylinderImage_bufferedCylinder_le (e : PointwiseChart.E3 ≃ₗᵢ[ℝ] PointwiseChart.E3) (z₀ : ℝ)
    {d B L : ℝ} (hfit : |z₀| + d⁻¹ + 1 ≤ B) (hBL : B < L) :
    roundCylinderImage (n := 2) e z₀ (bufferedCylinder d) ≤ openCylinder L := by
  rintro q ⟨z, hz, rfl⟩
  rw [roundCylinderDiffeomorph_apply]
  change -L < z₀ + z.2 ∧ z₀ + z.2 < L
  change -d⁻¹ - 1 < z.2 ∧ z.2 < d⁻¹ + 1 at hz
  constructor <;> linarith [hz.1, hz.2, neg_abs_le z₀, le_abs_self z₀]

def pointwiseCylinderMap (e : PointwiseChart.E3 ≃ₗᵢ[ℝ] PointwiseChart.E3) (z₀ : ℝ) {d B L : ℝ}
    (hfit : |z₀| + d⁻¹ + 1 ≤ B) (hBL : B < L) : bufferedCylinder d → openCylinder L :=
  Opens.inclusion (roundCylinderImage_bufferedCylinder_le e z₀ hfit hBL) ∘
    roundCylinderRestrict (n := 2) e z₀ (bufferedCylinder d)

theorem pointwiseCylinderMap_val (e : PointwiseChart.E3 ≃ₗᵢ[ℝ] PointwiseChart.E3) (z₀ : ℝ) {d B L : ℝ}
    (hfit : |z₀| + d⁻¹ + 1 ≤ B) (hBL : B < L) (q : bufferedCylinder d) :
    (pointwiseCylinderMap e z₀ hfit hBL q : PointwiseChart.S2 × ℝ) =
      (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) e q.val.1, z₀ + q.val.2) :=
  roundCylinderRestrict_apply e z₀ (bufferedCylinder d) q

theorem pointwiseCylinderMap_height_mem_Ioo (e : PointwiseChart.E3 ≃ₗᵢ[ℝ] PointwiseChart.E3) (z₀ : ℝ)
    {d B L : ℝ} (hfit : |z₀| + d⁻¹ + 1 ≤ B) (hBL : B < L)
    (q : bufferedCylinder d) :
    (pointwiseCylinderMap e z₀ hfit hBL q).val.2 ∈ Ioo (-B) B := by
  rw [pointwiseCylinderMap_val]
  have hq := q.property
  change -d⁻¹ - 1 < q.val.2 ∧ q.val.2 < d⁻¹ + 1 at hq
  change -B < z₀ + q.val.2 ∧ z₀ + q.val.2 < B
  constructor <;> linarith [hq.1, hq.2, neg_abs_le z₀, le_abs_self z₀]

theorem contMDiff_pointwiseCylinderMap (e : PointwiseChart.E3 ≃ₗᵢ[ℝ] PointwiseChart.E3) (z₀ : ℝ) {d B L : ℝ}
    (hfit : |z₀| + d⁻¹ + 1 ≤ B) (hBL : B < L) :
    ContMDiff DifferentialGeometry.Geometry.Neck.CylinderModel DifferentialGeometry.Geometry.Neck.CylinderModel ∞ (pointwiseCylinderMap e z₀ hfit hBL) :=
  (contMDiff_inclusion (roundCylinderImage_bufferedCylinder_le e z₀ hfit hBL)).comp
    (roundCylinderRestrict (n := 2) e z₀ (bufferedCylinder d)).contMDiff

theorem injective_pointwiseCylinderMap (e : PointwiseChart.E3 ≃ₗᵢ[ℝ] PointwiseChart.E3) (z₀ : ℝ) {d B L : ℝ}
    (hfit : |z₀| + d⁻¹ + 1 ≤ B) (hBL : B < L) :
    Injective (pointwiseCylinderMap e z₀ hfit hBL) := by
  intro x y hxy
  apply (roundCylinderRestrict (n := 2) e z₀ (bufferedCylinder d)).injective
  apply Subtype.ext
  exact congrArg (fun q : openCylinder L => q.val) hxy

theorem range_pointwiseCylinderMap (e : PointwiseChart.E3 ≃ₗᵢ[ℝ] PointwiseChart.E3) (z₀ : ℝ) {d B L : ℝ}
    (hfit : |z₀| + d⁻¹ + 1 ≤ B) (hBL : B < L) :
    range (pointwiseCylinderMap e z₀ hfit hBL) =
      {q : openCylinder L | q.val ∈ roundCylinderImage (n := 2) e z₀ (bufferedCylinder d)} := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact (roundCylinderRestrict (n := 2) e z₀ (bufferedCylinder d) x).property
  · intro hq
    let a := roundCylinderRestrict (n := 2) e z₀ (bufferedCylinder d)
    refine ⟨a.symm ⟨q.val, hq⟩, ?_⟩
    apply Subtype.ext
    change (a (a.symm ⟨q.val, hq⟩)).val = q.val
    rw [a.apply_symm_apply]

theorem pointwiseCylinderMap_mfderiv (e : PointwiseChart.E3 ≃ₗᵢ[ℝ] PointwiseChart.E3) (z₀ : ℝ) {d B L : ℝ}
    (hfit : |z₀| + d⁻¹ + 1 ≤ B) (hBL : B < L) (q : bufferedCylinder d)
    (v : TangentSpace DifferentialGeometry.Geometry.Neck.CylinderModel q) :
    mfderiv DifferentialGeometry.Geometry.Neck.CylinderModel DifferentialGeometry.Geometry.Neck.CylinderModel (pointwiseCylinderMap e z₀ hfit hBL) q v =
      (mfderiv (𝓡 2) (𝓡 2) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) e) q.val.1 v.1, v.2) := by
  have hinc := (contMDiff_inclusion (I := DifferentialGeometry.Geometry.Neck.CylinderModel) (n := ∞)
    (roundCylinderImage_bufferedCylinder_le e z₀ hfit hBL)).mdifferentiable (by simp)
  have hax := (roundCylinderRestrict (n := 2) e z₀ (bufferedCylinder d)).contMDiff
    |>.mdifferentiable (by simp)
  rw [pointwiseCylinderMap, mfderiv_comp q (hinc _) (hax _), mfderiv_opens_incl]
  change mfderiv DifferentialGeometry.Geometry.Neck.CylinderModel DifferentialGeometry.Geometry.Neck.CylinderModel (roundCylinderRestrict (n := 2) e z₀ (bufferedCylinder d)) q v = _
  exact roundCylinderRestrict_mfderiv e z₀ (bufferedCylinder d) q v

theorem image_pointwiseCylinderMap_controlledCylinder_subset (e : PointwiseChart.E3 ≃ₗᵢ[ℝ] PointwiseChart.E3)
    (z₀ : ℝ) {d B L : ℝ} (hfit : |z₀| + d⁻¹ + 1 ≤ B) (hBL : B < L) :
    pointwiseCylinderMap e z₀ hfit hBL '' controlledCylinder d ⊆
      {q : openCylinder L | q.val.2 ∈ Icc (-B) B} := by
  rintro q ⟨z, hz, rfl⟩
  change -B ≤ (pointwiseCylinderMap e z₀ hfit hBL z).val.2 ∧
    (pointwiseCylinderMap e z₀ hfit hBL z).val.2 ≤ B
  rw [pointwiseCylinderMap_val]
  change -d⁻¹ ≤ z.val.2 ∧ z.val.2 ≤ d⁻¹ at hz
  constructor <;> linarith [hz.1, hz.2, neg_abs_le z₀, le_abs_self z₀]

theorem point_mem_openCylinder_of_fit (y : PointwiseChart.S2) (z₀ : ℝ) {d B L : ℝ}
    (hd : 0 < d) (hfit : |z₀| + d⁻¹ + 1 ≤ B) (hBL : B < L) :
    (y, z₀) ∈ openCylinder L := by
  change -L < z₀ ∧ z₀ < L
  have hi := inv_pos.mpr hd
  constructor <;> linarith [neg_abs_le z₀, le_abs_self z₀]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

def pointwiseChart {L : ℝ} (Φ : openCylinder L → M) (e : PointwiseChart.E3 ≃ₗᵢ[ℝ] PointwiseChart.E3)
    (z₀ : ℝ) {d B : ℝ} (hfit : |z₀| + d⁻¹ + 1 ≤ B) (hBL : B < L) :
    bufferedCylinder d → M := Φ ∘ pointwiseCylinderMap e z₀ hfit hBL

omit [TopologicalSpace M] in
theorem pointwiseChart_apply {L : ℝ} (Φ : openCylinder L → M) (e : PointwiseChart.E3 ≃ₗᵢ[ℝ] PointwiseChart.E3)
    (z₀ : ℝ) {d B : ℝ} (hfit : |z₀| + d⁻¹ + 1 ≤ B) (hBL : B < L)
    (q : bufferedCylinder d) :
    pointwiseChart Φ e z₀ hfit hBL q = Φ
      ⟨(DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) e q.val.1, z₀ + q.val.2), by
        rw [← pointwiseCylinderMap_val e z₀ hfit hBL q]
        exact (pointwiseCylinderMap e z₀ hfit hBL q).property⟩ := by
  apply congrArg Φ
  apply Subtype.ext
  exact pointwiseCylinderMap_val e z₀ hfit hBL q

theorem contMDiff_pointwiseChart {L : ℝ} (Φ : openCylinder L → M)
    (hΦ : ContMDiff DifferentialGeometry.Geometry.Neck.CylinderModel I ∞ Φ) (e : PointwiseChart.E3 ≃ₗᵢ[ℝ] PointwiseChart.E3) (z₀ : ℝ) {d B : ℝ}
    (hfit : |z₀| + d⁻¹ + 1 ≤ B) (hBL : B < L) :
    ContMDiff DifferentialGeometry.Geometry.Neck.CylinderModel I ∞ (pointwiseChart Φ e z₀ hfit hBL) :=
  hΦ.comp (contMDiff_pointwiseCylinderMap e z₀ hfit hBL)

omit [TopologicalSpace M] in
theorem injective_pointwiseChart {L : ℝ} (Φ : openCylinder L → M)
    (hΦ : Injective Φ) (e : PointwiseChart.E3 ≃ₗᵢ[ℝ] PointwiseChart.E3) (z₀ : ℝ) {d B : ℝ}
    (hfit : |z₀| + d⁻¹ + 1 ≤ B) (hBL : B < L) :
    Injective (pointwiseChart Φ e z₀ hfit hBL) :=
  hΦ.comp (injective_pointwiseCylinderMap e z₀ hfit hBL)

theorem immersion_pointwiseChart {L : ℝ} (Φ : openCylinder L → M)
    (hΦ : ContMDiff DifferentialGeometry.Geometry.Neck.CylinderModel I ∞ Φ) (hm : ∀ q, Injective (mfderiv DifferentialGeometry.Geometry.Neck.CylinderModel I Φ q))
    (e : PointwiseChart.E3 ≃ₗᵢ[ℝ] PointwiseChart.E3) (z₀ : ℝ) {d B : ℝ}
    (hfit : |z₀| + d⁻¹ + 1 ≤ B) (hBL : B < L) (q : bufferedCylinder d) :
    Injective (mfderiv DifferentialGeometry.Geometry.Neck.CylinderModel I (pointwiseChart Φ e z₀ hfit hBL) q) := by
  have hd := hΦ.mdifferentiable (by simp)
  have hc := (contMDiff_pointwiseCylinderMap e z₀ hfit hBL).mdifferentiable (by simp)
  rw [pointwiseChart, mfderiv_comp q (hd _) (hc _)]
  apply (hm _).comp
  intro v w hvw
  have hslots := (pointwiseCylinderMap_mfderiv e z₀ hfit hBL q v).symm.trans
    (hvw.trans (pointwiseCylinderMap_mfderiv e z₀ hfit hBL q w))
  have hfst := congrArg (fun u : EuclideanSpace ℝ (Fin 2) × ℝ => u.1) hslots
  have hsnd := congrArg (fun u : EuclideanSpace ℝ (Fin 2) × ℝ => u.2) hslots
  have hinj := ((DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) e).toOpenPartialHomeomorph_mdifferentiable
    (by simp)).mfderiv_injective (x := q.val.1) (mem_univ _)
  exact Prod.ext (hinj hfst) hsnd

omit [TopologicalSpace M] in
theorem pointwiseChart_center {L : ℝ} (Φ : openCylinder L → M)
    (e : PointwiseChart.E3 ≃ₗᵢ[ℝ] PointwiseChart.E3) (yₚ : PointwiseChart.S2) (he : DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) e spherePoint = yₚ)
    (z₀ : ℝ) {d B : ℝ} (hd : 0 < d)
    (hfit : |z₀| + d⁻¹ + 1 ≤ B) (hBL : B < L) :
    pointwiseChart Φ e z₀ hfit hBL (cylinderCenter d hd) =
      Φ ⟨(yₚ, z₀), point_mem_openCylinder_of_fit yₚ z₀ hd hfit hBL⟩ := by
  apply congrArg Φ
  apply Subtype.ext
  rw [pointwiseCylinderMap_val]
  simp only [cylinderCenter, he, add_zero]

end DifferentialGeometry.Geometry.Neck
