module

public import DifferentialGeometry.Geometry.Metric.Convergence.StaticRescalingComparison
public import DifferentialGeometry.Geometry.Metric.Convergence.ComparisonComposition
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.CrossTensorPullback
public import DifferentialGeometry.Geometry.Metric.CylinderAxial
public import DifferentialGeometry.Geometry.Neck.CylinderReference
public import DifferentialGeometry.Geometry.Metric.Convergence.MetricComparisonTower
public import DifferentialGeometry.Geometry.Neck.Spatial
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Defs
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
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.RingTheory.TotallySplit
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Bundle
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Neck


open Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel (Sphere ThreeSpace)
open DifferentialGeometry.Geometry.Metric (cylinderAxialDiffeomorph cylinderAxialDiffeomorph_mfderiv)
open DifferentialGeometry.Geometry.Metric.Convergence (pullbackTensor02FieldCross pullbackTensor02FieldCross_apply
  tensor02CovDerivNormWith_pullbackTensor02FieldCross)

private theorem cylinder_reference_pullback_translation
    (C : Geometry.Neck.CylinderReference) (a : ℝ) :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (C.metric 0)
      (cylinderAxialDiffeomorph (I := SphereModel) (M := Sphere 2) a 1 (by norm_num)) = C.metric 0 := by
  let : T2Space (Sphere 2) := inferInstance
  let : T2Space Cylinder := inferInstance
  let : IsManifold SphereModel ∞ (Sphere 2) := inferInstance
  let : IsManifold Geometry.Neck.CylinderModel ∞ Cylinder := inferInstance
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner,
    cylinderAxialDiffeomorph_mfderiv, cylinderAxialDiffeomorph_mfderiv]
  have hleft := C.inner_eq 0 le_rfl
    (cylinderAxialDiffeomorph (I := SphereModel) (M := Sphere 2) a 1 (by norm_num) x)
    (v.1, 1 * v.2) (w.1, 1 * w.2)
  have hright := C.inner_eq 0 le_rfl x v w
  exact hleft.trans (by simpa +instances only [Geometry.Metric.cylinderAxialDiffeomorph_apply, one_mul] using hright.symm)

private def comparisonPrecompCylinderTranslation
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
    (C : Geometry.Neck.CylinderReference) (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
    (F : PartialDiffeomorph Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Cylinder M ∞)
    {U V : Set Cylinder} {order : ℕ} {eps : ℝ}
    (cmp : DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => C.metric 0) (fun _ => g) F U {0} order eps)
    (a : ℝ) (hV : ∀ y ∈ V,
      cylinderAxialDiffeomorph (I := SphereModel) (M := Sphere 2) a 1 (by norm_num) y ∈ U)
    (hU : U ⊆ F.source) :
    DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => C.metric 0) (fun _ => g)
      (Metric.partialDiffeomorphTransMixed
        (cylinderAxialDiffeomorph (I := SphereModel) (M := Sphere 2) a 1 (by norm_num)).toPartialDiffeomorph F)
      V {0} order eps := by
  let T := cylinderAxialDiffeomorph (I := SphereModel) (M := Sphere 2) a 1 (by norm_num)
  have hback : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (C.metric 0) T = C.metric 0 :=
    cylinder_reference_pullback_translation C a
  have hinner (y : Cylinder) (v w : TangentSpace Geometry.Neck.CylinderModel y) :
      (C.metric 0).inner (T y) (mfderiv Geometry.Neck.CylinderModel Geometry.Neck.CylinderModel T y v) (mfderiv Geometry.Neck.CylinderModel Geometry.Neck.CylinderModel T y w) =
        (C.metric 0).inner y v w := by
    rw [← DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
    exact congrArg (fun g => g.inner y v w) hback
  have hder (y : Cylinder) (hy : y ∈ V) (v : TangentSpace Geometry.Neck.CylinderModel y) :
      mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Metric.partialDiffeomorphTransMixed T.toPartialDiffeomorph F) y v =
        mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (T y) (mfderiv Geometry.Neck.CylinderModel Geometry.Neck.CylinderModel T y v) := by
    change mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F ∘ T) y v = _
    exact mfderiv_comp_apply y (F.mdifferentiableAt (by simp) (hU (hV y hy)))
      (T.mdifferentiable (by simp) y) v
  refine {
    pullback := fun s => Geometry.Metric.Convergence.pullbackTensor02FieldCross T (cmp.pullback s)
    pullback_eq := ?_
    jet := fun b s => Geometry.Metric.Convergence.pullbackTensor02FieldCross T (cmp.jet b s)
    jet_zero := ?_
    jet_succ := ?_
    equivalence := ?_
    close := ?_ }
  · intro s y hy v
    rw [Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply, cmp.pullback_eq s (T y) (hV y hy)]
    rw [hder y hy (v 0), hder y hy (v 1)]
    rfl
  · intro s y v
    rw [Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply, cmp.jet_zero, Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply,
      hinner]
  · intro b s hs y hy v
    rw [Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply]
    have hh := cmp.jet_succ b s hs (T y) (hV y hy) (fun j => mfderiv Geometry.Neck.CylinderModel Geometry.Neck.CylinderModel T y (v j))
    simpa only [Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply] using hh
  · intro s hs y hy v
    have hh := cmp.equivalence s hs (T y) (hV y hy) (mfderiv Geometry.Neck.CylinderModel Geometry.Neck.CylinderModel T y v)
    simpa only [Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply, hinner] using hh
  · intro j b hj s hs y hy
    have hh := Geometry.Metric.Convergence.tensor02CovDerivNormWith_pullbackTensor02FieldCross
      (C.metric 0) (C.metric 0) T (cmp.jet b s) j y
    rw [hback] at hh
    exact hh.trans_le (cmp.close j b hj s hs (T y) (hV y hy))

universe u

theorem SpatialNeck.exists_at_coordinate_of_scalar_close
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {p : M} {alpha beta eta a : ℝ}
    (nk : SpatialNeck g beta p) (hsmall : alpha < 1 / 11)
    (hbudget : (1 + eta) * beta + eta * Real.sqrt 3 ≤ alpha)
    (u : Sphere 2) (hfit : |a| + alpha⁻¹ ≤ beta⁻¹)
    (hratio : |metricScalarAt g (nk.map (u, a)) / metricScalarAt g p - 1| ≤ eta) :
    ∃ out : SpatialNeck g alpha (nk.map (u, a)), out.center = u ∧
      out.map = Metric.partialDiffeomorphTransMixed
        (cylinderAxialDiffeomorph (I := SphereModel) (M := Sphere 2) a 1 (by norm_num)).toPartialDiffeomorph
        nk.map := by
  let : T2Space (Sphere 2) := inferInstance
  let : T2Space Cylinder := inferInstance
  let : IsManifold SphereModel ∞ (Sphere 2) := inferInstance
  let : IsManifold Geometry.Neck.CylinderModel ∞ Cylinder := inferInstance
  let q := nk.map (u, a)
  let ratio := metricScalarAt g q / metricScalarAt g p
  have heta_nonneg : 0 ≤ eta := (abs_nonneg _).trans hratio
  have hba : beta ≤ alpha := by
    have hnonneg := mul_nonneg heta_nonneg nk.eps_pos.le
    have hcorr := mul_nonneg heta_nonneg (Real.sqrt_nonneg 3)
    linarith only [hbudget, hnonneg, hcorr]
  have halpha : 0 < alpha := nk.eps_pos.trans_le hba
  have heta : eta < 1 := by
    have hroot : (1 : ℝ) ≤ Real.sqrt 3 := by norm_num
    have he := mul_le_mul_of_nonneg_left hroot heta_nonneg
    have hb : 0 ≤ (1 + eta) * beta := mul_nonneg (by linarith) nk.eps_pos.le
    linarith only [hbudget, he, hb, hsmall]
  have hratio_pos : 0 < ratio := by
    have hh := (abs_le.mp hratio).1
    change -eta ≤ ratio - 1 at hh
    linarith only [hh, heta]
  have hQq : 0 < metricScalarAt g q := (div_pos_iff_of_pos_right nk.Q_pos).mp hratio_pos
  let T := cylinderAxialDiffeomorph (I := SphereModel) (M := Sphere 2) a 1 (by norm_num)
  have hdomain : ∀ y ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹,
      T y ∈ univ ×ˢ Ioo (-beta⁻¹) beta⁻¹ := by
    intro y hy
    refine ⟨mem_univ _, ?_⟩
    change -beta⁻¹ < a + 1 * y.2 ∧ a + 1 * y.2 < beta⁻¹
    constructor <;> linarith only [hfit, neg_abs_le a, le_abs_self a, hy.2.1, hy.2.2]
  have horder : ⌈alpha⁻¹⌉₊ ≤ ⌈beta⁻¹⌉₊ := Nat.ceil_le_ceil (inv_anti₀ nk.eps_pos hba)
  have hratio_le : ratio ≤ 1 + eta := by
    have hh := (abs_le.mp hratio).2
    change ratio - 1 ≤ eta at hh
    linarith only [hh]
  have herror : ratio * beta + |ratio - 1| * Real.sqrt 3 ≤ alpha :=
    ((add_le_add (mul_le_mul_of_nonneg_right hratio_le nk.eps_pos.le)
      (mul_le_mul_of_nonneg_right hratio (Real.sqrt_nonneg 3))).trans hbudget)
  let scaled := nk.comparison.staticRescale (by simp : (0 : ℝ) ∈ ({0} : Set ℝ))
    1 ratio zero_lt_one hratio_pos halpha.le (by
      intro order _horder
      norm_num only [inv_one, one_pow, Real.sqrt_one, one_mul, div_one,
        Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace,
        Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      exact herror)
  have href : DifferentialGeometry.scaleMetric 1 zero_lt_one (nk.cylinder.metric 0) = nk.cylinder.metric 0 := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [scaleMetric_inner, one_mul]
  have htgt : DifferentialGeometry.scaleMetric ratio hratio_pos (DifferentialGeometry.scaleMetric (metricScalarAt g p) nk.Q_pos g) =
      DifferentialGeometry.scaleMetric (metricScalarAt g q) hQq g := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [scaleMetric_inner, scaleMetric_inner, scaleMetric_inner, ← mul_assoc]
    dsimp only [ratio]
    rw [div_mul_cancel₀ _ nk.Q_pos.ne']
  have cmp0 : DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => nk.cylinder.metric 0)
      (fun _ => DifferentialGeometry.scaleMetric (metricScalarAt g q) hQq g) nk.map
      (univ ×ˢ Ioo (-beta⁻¹) beta⁻¹) {0} ⌈beta⁻¹⌉₊ alpha := by
    simpa only [href, htgt] using scaled
  let shifted := comparisonPrecompCylinderTranslation nk.cylinder
    (DifferentialGeometry.scaleMetric (metricScalarAt g q) hQq g) nk.map cmp0 a hdomain nk.domain
  let map := Metric.partialDiffeomorphTransMixed T.toPartialDiffeomorph nk.map
  let out : SpatialNeck g alpha q := {
    eps_pos := halpha
    eps_small := hsmall
    Q_pos := hQq
    cylinder := nk.cylinder
    map := map
    center := u
    center_eq := by
      change nk.map (u, a + 1 * (0 : ℝ)) = q
      simp only [mul_zero, add_zero, q]
    domain := by
      intro y hy
      exact ⟨mem_univ _, nk.domain (hdomain y hy)⟩
    comparison := DifferentialGeometry.Geometry.Neck.MetricComparisonOn.mono shifted (subset_refl _) horder le_rfl }
  exact ⟨out, rfl, rfl⟩

end DifferentialGeometry.Geometry.Neck

end
