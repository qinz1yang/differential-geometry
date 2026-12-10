module

public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.OpenTensorJets
public import DifferentialGeometry.Geometry.Neck.OverlapOrientation
public import DifferentialGeometry.Geometry.Neck.ScaleComparison
public import DifferentialGeometry.Geometry.Neck.Spatial
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.TensorError
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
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
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section

open Set Bundle
open scoped Manifold ContDiff EuclideanSpace

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Metric.Convergence DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {p : M}

def SpatialNeck.cylindricalChart (nk : SpatialNeck g eps p) :
    Geometry.Neck.cylindricalChart DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (M := M) :=
  let U : TopologicalSpace.Opens Cylinder :=
    ⟨univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, isOpen_univ.prod isOpen_Ioo⟩
  { domain := U
    target := ⟨nk.map '' (U : Set Cylinder), image_opens_isOpen nk.map nk.domain⟩
    chart := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo nk.map nk.domain
    scale := metricScalarAt g p
    scale_pos := nk.Q_pos }

@[simp] theorem SpatialNeck.cylindricalChart_domain (nk : SpatialNeck g eps p) :
    ((SpatialNeck.cylindricalChart nk).domain : Set Cylinder) = univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ := rfl

@[simp] theorem SpatialNeck.cylindricalChart_target (nk : SpatialNeck g eps p) :
    ((SpatialNeck.cylindricalChart nk).target : Set M) = nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) := rfl

@[simp] theorem SpatialNeck.cylindricalChart_scale (nk : SpatialNeck g eps p) :
    (SpatialNeck.cylindricalChart nk).scale = metricScalarAt g p := rfl

@[simp] theorem SpatialNeck.cylindricalChart_apply (nk : SpatialNeck g eps p)
    (z : (SpatialNeck.cylindricalChart nk).domain) :
    ((SpatialNeck.cylindricalChart nk).chart z : M) = nk.map z := rfl

@[simp] theorem SpatialNeck.cylindricalChart_symm_apply (nk : SpatialNeck g eps p)
    (z : (SpatialNeck.cylindricalChart nk).target) :
    ((SpatialNeck.cylindricalChart nk).chart.symm z : Cylinder) = nk.map.symm z := rfl

private theorem cylinderReference_zero_eq_round (C : Geometry.Neck.CylinderReference) :
    C.metric 0 = Geometry.Metric.roundCylinderMetric := by
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  have hC := C.inner_eq 0 le_rfl z v w
  apply hC.trans
  rw [Geometry.Metric.roundCylinderMetric_inner]
  simp only [sub_zero, mul_one]
  rfl

variable [T2Space M]

theorem SpatialNeck.cylindricalChart_metricCloseOn (nk : SpatialNeck g eps p) :
    (SpatialNeck.cylindricalChart nk).metricCloseOn g eps univ := by
  let C := (SpatialNeck.cylindricalChart nk)
  let G := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
    (DifferentialGeometry.scaleMetric C.scale C.scale_pos (g.restrictOpen C.target)) C.chart
  let h := nk.cylinder.metric 0
  have herror : metricTensorField (I := Geometry.Neck.CylinderModel) G - metricTensorField (I := Geometry.Neck.CylinderModel) (h.restrictOpen C.domain) =
      restrictOpen0S 2 (I := Geometry.Neck.CylinderModel) (V := C.domain) (nk.comparison.jet 0 0) := by
    apply DFunLike.ext
    intro z
    apply DFunLike.ext
    intro v
    change (metricTensorField (I := Geometry.Neck.CylinderModel) G - metricTensorField (I := Geometry.Neck.CylinderModel) (h.restrictOpen C.domain)) z v =
      nk.comparison.jet 0 0 z.val v
    erw [nk.comparison.jet_zero, nk.comparison.pullback_eq 0 z.val z.property]
    simp only [ContMDiffSection.coe_sub, Pi.sub_apply, TensorField.Tensor0SSpace.sub_apply,
      metricTensorField_apply, G, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, scaleMetric_inner,
      SmoothRiemannianMetric.restrictOpen_inner]
    dsimp only [C, SpatialNeck.cylindricalChart]
    erw [DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo, DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo]
    rfl
  intro z _ a ha
  have href : Geometry.Metric.roundCylinderMetric = h :=
    (cylinderReference_zero_eq_round nk.cylinder).symm
  change metricDerivNorm a G _ _ z ≤ eps
  rw [href, ← tensor02CovDerivNormWith_metricTensorField_sub_eq_metricDerivNorm,
    herror, Geometry.Metric.Convergence.tensor02CovDerivNormWith_restrictOpen0S]
  apply nk.comparison.close a 0 _ 0 (by simp) z.val z.property
  have hinv : (2 : ℝ) ≤ eps⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ nk.eps_pos).2
    linarith only [nk.eps_small]
  have hceil : 2 ≤ Nat.ceil eps⁻¹ := by exact_mod_cast hinv.trans (Nat.le_ceil eps⁻¹)
  simpa only [add_zero, mul_zero] using ha.trans hceil

omit [T2Space M] in
@[simp] theorem SpatialNeck.cylindricalChart_region_univ (nk : SpatialNeck g eps p) :
    (SpatialNeck.cylindricalChart nk).region univ = nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) := by
  ext x
  constructor
  · rintro ⟨y, ⟨z, _, rfl⟩, rfl⟩
    exact ⟨z.val, z.property, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(SpatialNeck.cylindricalChart nk).chart ⟨z, hz⟩, ⟨⟨z, hz⟩, mem_univ _, rfl⟩, rfl⟩

end DifferentialGeometry.Geometry.Neck

end

noncomputable section
open Set Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.Homotopy.LoopModel
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {p : M}

theorem SpatialNeck.exists_sign_axial_gradient_bound_on_preconnected
    {eps₀ eps₁ : ℝ} {p₀ p₁ : M}
    (nk₀ : SpatialNeck g eps₀ p₀) (nk₁ : SpatialNeck g eps₁ p₁)
    (hε₀ : eps₀ < 1 / 200000) (hε₁ : eps₁ < 1 / 200000)
    {S : Set M} (hS : IsPreconnected S)
    (hS₀ : S ⊆ nk₀.map '' (univ ×ˢ Ioo (-eps₀⁻¹) eps₀⁻¹))
    (hS₁ : S ⊆ nk₁.map '' (univ ×ˢ Ioo (-eps₁⁻¹) eps₁⁻¹)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ S,
      Real.sqrt (g.inner x
        (Geometry.Operator.gradFun g (SpatialNeck.cylindricalChart nk₀).axial x -
          σ • Geometry.Operator.gradFun g (SpatialNeck.cylindricalChart nk₁).axial x)
        (Geometry.Operator.gradFun g (SpatialNeck.cylindricalChart nk₀).axial x -
          σ • Geometry.Operator.gradFun g (SpatialNeck.cylindricalChart nk₁).axial x)) ≤
        184712 * (eps₀ + eps₁) := by
  apply (SpatialNeck.cylindricalChart nk₀).exists_sign_axial_gradient_bound_on_preconnected
    (SpatialNeck.cylindricalChart nk₁) g isOpen_univ isOpen_univ eps₀ eps₁ hε₀ hε₁
    (SpatialNeck.cylindricalChart_metricCloseOn nk₀) (SpatialNeck.cylindricalChart_metricCloseOn nk₁) hS
  · simpa only [SpatialNeck.cylindricalChart_region_univ nk₀] using hS₀
  · simpa only [SpatialNeck.cylindricalChart_region_univ nk₁] using hS₁

theorem SpatialNeck.scalar_ratio_of_common_point {p₀ p₁ : M}
    (nk₀ : SpatialNeck g eps p₀) (nk₁ : SpatialNeck g eps p₁)
    (hε : eps < 1 / 200000) {x : M}
    (hx₀ : x ∈ nk₀.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹))
    (hx₁ : x ∈ nk₁.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) :
    |metricScalarAt g p₀ / metricScalarAt g p₁ - 1| ≤ 17292 * eps := by
  apply (SpatialNeck.cylindricalChart nk₀).scale_ratio_of_metricCloseOn (SpatialNeck.cylindricalChart nk₁) g eps hε
    (SpatialNeck.cylindricalChart_metricCloseOn nk₀) (SpatialNeck.cylindricalChart_metricCloseOn nk₁) x
  · simpa only [SpatialNeck.cylindricalChart_region_univ nk₀] using hx₀
  · simpa only [SpatialNeck.cylindricalChart_region_univ nk₁] using hx₁

end DifferentialGeometry.Geometry.Neck

end

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {x : M}

theorem SpatialNeck.cylindricalChart_region (nk : SpatialNeck g eps x)
    (A : Set (SpatialNeck.cylindricalChart nk).domain) :
    (SpatialNeck.cylindricalChart nk).region A = nk.map '' (Subtype.val '' A) := by
  ext y
  constructor
  · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, ⟨w, hw, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨(SpatialNeck.cylindricalChart nk).chart w, ⟨w, hw, rfl⟩, rfl⟩

variable [T2Space M]

theorem SpatialNeck.abs_scalar_ratio_sub_one_le (nk : SpatialNeck g eps x)
    {y : Cylinder} (hy : y ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) :
    |metricScalarAt g (nk.map y) / metricScalarAt g x - 1| ≤ 4323 * eps := by
  apply (SpatialNeck.cylindricalChart nk).scalar_comparison_of_metricCloseOn g eps
    (by linarith [nk.eps_small]) (SpatialNeck.cylindricalChart_metricCloseOn nk)
  rw [SpatialNeck.cylindricalChart_region nk]
  exact ⟨y, ⟨⟨y, hy⟩, mem_univ _, rfl⟩, rfl⟩

theorem SpatialNeck.scalar_bounds_on_image_window (nk : SpatialNeck g eps x)
    {y : M} (hy : y ∈ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) :
    (1 - 4323 * eps) * metricScalarAt g x ≤ metricScalarAt g y ∧
      metricScalarAt g y ≤ (1 + 4323 * eps) * metricScalarAt g x := by
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨hl, hu⟩ := abs_le.mp (SpatialNeck.abs_scalar_ratio_sub_one_le nk hz)
  constructor
  · apply (le_div_iff₀ nk.Q_pos).mp
    linarith
  · apply (div_le_iff₀ nk.Q_pos).mp
    linarith

variable {p : M}

theorem SpatialNeck.not_mem_image_window_of_ricci_lower_bound
    (nk : SpatialNeck g eps p) {x : M} {κ : ℝ}
    (hRic : ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x, κ * g.inner x v v ≤ ricciTensor g x v v)
    (hκ : 5772 * metricScalarAt g p * eps < κ) :
    x ∉ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) := by
  rw [← SpatialNeck.cylindricalChart_region_univ nk]
  exact (SpatialNeck.cylindricalChart nk).not_mem_region_of_ricci_lower_bound g (nk.eps_small.le.trans (by norm_num))
    (SpatialNeck.cylindricalChart_metricCloseOn nk) hRic hκ

end DifferentialGeometry.Geometry.Neck

end
