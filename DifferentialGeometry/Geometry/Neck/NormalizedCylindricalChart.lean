module

public import DifferentialGeometry.Geometry.Neck.RecenteringBounds
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Embedding
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorphImmersion
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.BallSphere
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Module.Ball.Action
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.Immersion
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
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
public import DifferentialGeometry.Geometry.Neck.Chart

@[expose] public section

noncomputable section


open Set Bundle Manifold Function
open DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology ENNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Neck

universe u

section

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold Background.ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {h : SmoothRiemannianMetric Background.ThreeModel M} {δ : ℝ} {k : ℕ}

omit [T2Space M] [SigmaCompactSpace M] in
theorem StaticCap.NormalizedNeck.isLocalDiffeomorph_chart (N : NormalizedNeck h δ k) :
    IsLocalDiffeomorph NeckCylinderModel Background.ThreeModel ∞ (N.chart : neckBuffer δ → M) :=
  isLocalDiffeomorph_of_injective_mfderiv (N.chart : neckBuffer δ → M)
    N.chart_smooth.contMDiff
    (fun y => injective_mfderiv_of_isImmersionAt NeckCylinderModel Background.ThreeModel
      (N.chart : neckBuffer δ → M) y (N.chart_smooth.isImmersion.isImmersionAt y))
    (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])

omit [T2Space M] [SigmaCompactSpace M] in
theorem StaticCap.NormalizedNeck.exists_cylindricalChart (N : NormalizedNeck h δ k) :
    ∃ (V : TopologicalSpace.Opens M)
      (Φ : neckBuffer δ ≃ₘ⟮NeckCylinderModel, Background.ThreeModel⟯ V),
      (V : Set M) = Set.range (N.chart : neckBuffer δ → M) ∧
      (∀ x, (Φ x : M) = N.chart x) ∧
      (∀ y : V, N.chart (Φ.symm y) = (y : M)) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) =
      Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := by
    simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  have hinj : ∀ y : neckBuffer δ,
      Injective (mfderiv NeckCylinderModel Background.ThreeModel (N.chart : neckBuffer δ → M) y) :=
    fun y => injective_mfderiv_of_isImmersionAt NeckCylinderModel Background.ThreeModel
      (N.chart : neckBuffer δ → M) y (N.chart_smooth.isImmersion.isImmersionAt y)
  exact exists_diffeomorph_onto_range_of_injective_immersion (I := NeckCylinderModel)
    (J := Background.ThreeModel) (N.chart : neckBuffer δ → M) N.chart_smooth.contMDiff
    N.chart_smooth.isEmbedding.injective hinj hdim

noncomputable def StaticCap.NormalizedNeck.cylindricalChart (N : NormalizedNeck h δ k) :
    DifferentialGeometry.Geometry.Neck.cylindricalChart Background.ThreeModel (M := M) :=
  let V : TopologicalSpace.Opens M := Classical.choose N.exists_cylindricalChart
  let Φ : neckBuffer δ ≃ₘ⟮NeckCylinderModel, Background.ThreeModel⟯ V :=
    Classical.choose (Classical.choose_spec N.exists_cylindricalChart)
  { domain := neckBuffer δ
    target := V
    chart := Φ
    scale := N.scale
    scale_pos := N.scale_pos }

omit [T2Space M] [SigmaCompactSpace M] in
@[simp] theorem StaticCap.NormalizedNeck.cylindricalChart_domain (N : NormalizedNeck h δ k) :
    N.cylindricalChart.domain = neckBuffer δ := rfl

omit [T2Space M] [SigmaCompactSpace M] in
@[simp] theorem StaticCap.NormalizedNeck.cylindricalChart_scale (N : NormalizedNeck h δ k) :
    N.cylindricalChart.scale = N.scale := rfl

omit [T2Space M] [SigmaCompactSpace M] in
theorem StaticCap.NormalizedNeck.cylindricalChart_target (N : NormalizedNeck h δ k) :
    (N.cylindricalChart.target : Set M) = Set.range (N.chart : neckBuffer δ → M) := by
  simp only [NormalizedNeck.cylindricalChart]
  exact (Classical.choose_spec (Classical.choose_spec N.exists_cylindricalChart)).1

omit [T2Space M] [SigmaCompactSpace M] in
theorem StaticCap.NormalizedNeck.cylindricalChart_chart_apply (N : NormalizedNeck h δ k)
    (x : neckBuffer δ) :
    ((N.cylindricalChart.chart x : N.cylindricalChart.target) : M) = N.chart x := by
  simp only [NormalizedNeck.cylindricalChart]
  exact (Classical.choose_spec (Classical.choose_spec N.exists_cylindricalChart)).2.1 x

omit [T2Space M] [SigmaCompactSpace M] in
theorem StaticCap.NormalizedNeck.cylindricalChart_center (N : NormalizedNeck h δ k) :
    ((N.cylindricalChart.chart ⟨(N.sphereMark, 0), by
        have := inv_pos.mpr N.delta_pos
        constructor <;> linarith⟩ : N.cylindricalChart.target) : M) = N.center :=
  (N.cylindricalChart_chart_apply _).trans N.marked

omit [T2Space M] [SigmaCompactSpace M] in
theorem StaticCap.NormalizedNeck.cylindricalChart_chart_symm_apply (N : NormalizedNeck h δ k)
    (y : N.cylindricalChart.target) :
    N.chart (N.cylindricalChart.chart.symm y) = (y : M) := by
  simp only [NormalizedNeck.cylindricalChart]
  exact (Classical.choose_spec (Classical.choose_spec N.exists_cylindricalChart)).2.2 y

omit [SigmaCompactSpace M] in
theorem StaticCap.NormalizedNeck.cylindricalChart_pullbackMetricCross (N : NormalizedNeck h δ k) :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
        (scaleMetric N.cylindricalChart.scale N.cylindricalChart.scale_pos
          (h.restrictOpen N.cylindricalChart.target))
        N.cylindricalChart.chart = N.normalizedMetric := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) =
      Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := by
    simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  have hinj : ∀ y : neckBuffer δ,
      Injective (mfderiv NeckCylinderModel Background.ThreeModel (N.chart : neckBuffer δ → M) y) :=
    fun y => injective_mfderiv_of_isImmersionAt NeckCylinderModel Background.ThreeModel
      (N.chart : neckBuffer δ → M) y (N.chart_smooth.isImmersion.isImmersionAt y)
  have hlocal : IsLocalDiffeomorph NeckCylinderModel Background.ThreeModel ∞
      (N.chart : neckBuffer δ → M) :=
    isLocalDiffeomorph_of_injective_mfderiv (N.chart : neckBuffer δ → M)
      N.chart_smooth.contMDiff hinj hdim
  have hEq : N.normalizedMetric =
      pullbackMetricOfInjectiveLocalDiffeomorph (scaleMetric N.scale N.scale_pos h)
        (N.chart : neckBuffer δ → M) hlocal N.chart_smooth.isEmbedding.injective := by
    apply SmoothRiemannianMetric.ext_inner
    intro y V W
    rw [pullbackMetricOfInjectiveLocalDiffeomorph_inner, scaleMetric_inner, N.normalized_inner]
  rw [hEq]
  exact (pullbackMetricOfInjectiveLocalDiffeomorph_scale_eq_chart h (N.chart : neckBuffer δ → M)
    hlocal N.chart_smooth.isEmbedding.injective N.scale N.scale_pos
    N.cylindricalChart.target N.cylindricalChart.chart
    (fun x => N.cylindricalChart_chart_apply x)).symm

omit [SigmaCompactSpace M] in
theorem StaticCap.NormalizedNeck.cylindricalChart_metricCloseOn (N : NormalizedNeck h δ k)
    (hk : 2 ≤ k) : N.cylindricalChart.metricCloseOn h δ (neckClosedTest δ) := by
  intro x hx j hj
  have hcl := N.closeness
  rw [roundCylinderMetric_eq_geometry] at hcl
  rw [N.cylindricalChart_pullbackMetricCross]
  exact (metricDerivNorm_lt_of_sup_lt (isCompact_neckClosedTest δ) (hj.trans hk)
    N.normalizedMetric _ _ hcl hx).le

omit [T2Space M] [SigmaCompactSpace M] in
theorem isOpen_neckCentralDomain (δ : ℝ) : IsOpen (StaticCap.neckCentralDomain δ) := by
  change IsOpen {x : StaticCap.neckBuffer δ | -δ⁻¹ < x.1.2 ∧ x.1.2 < δ⁻¹}
  have hc : Continuous fun x : StaticCap.neckBuffer δ => x.1.2 := continuous_subtype_val.snd
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

omit [T2Space M] [SigmaCompactSpace M] in
theorem neckCentralDomain_subset_neckClosedTest (δ : ℝ) :
    StaticCap.neckCentralDomain δ ⊆ StaticCap.neckClosedTest δ :=
  fun _ hx => ⟨hx.1.le, hx.2.le⟩

omit [SigmaCompactSpace M] in
theorem StaticCap.NormalizedNeck.cylindricalChart_metricCloseOn_neckCentralDomain
    (N : NormalizedNeck h δ k) (hk : 2 ≤ k) :
    N.cylindricalChart.metricCloseOn h δ (neckCentralDomain δ) :=
  fun x hx j hj =>
    N.cylindricalChart_metricCloseOn hk x (neckCentralDomain_subset_neckClosedTest δ hx) j hj

omit [SigmaCompactSpace M] in
theorem StaticCap.NormalizedNeck.exists_least_ricci_field (N : NormalizedNeck h δ k) (hk : 2 ≤ k)
    (hδ : δ < 1 / 200000) :
    ∃ (ν : M → ℝ) (Y : ∀ y : M, TangentSpace Background.ThreeModel y),
      ContMDiffOn Background.ThreeModel 𝓘(ℝ) ∞ N.cylindricalChart.axial N.cylindricalChart.target ∧
      ContMDiffOn Background.ThreeModel 𝓘(ℝ) ∞ ν
        (N.cylindricalChart.region (neckCentralDomain δ)) ∧
      ContMDiffOn Background.ThreeModel Background.ThreeModel.tangent ∞
        (fun y ↦ (⟨y, Y y⟩ : TangentBundle Background.ThreeModel M))
        (N.cylindricalChart.region (neckCentralDomain δ)) ∧
      ∀ y ∈ N.cylindricalChart.region (neckCentralDomain δ),
        h.inner y (Y y) (Y y) = 1 ∧
        ricciSharp h y (Y y) = ν y • Y y ∧
        (∀ z : TangentSpace Background.ThreeModel y, h.inner y z z = 1 → ν y ≤ ricciTensor h y z z) ∧
        |ν y| ≤ 5772 * N.cylindricalChart.scale * δ ∧
        Module.End.eigenspace (ricciSharp h y).toLinearMap (ν y) = Submodule.span ℝ {Y y} ∧
        0 < mvfderiv Background.ThreeModel N.cylindricalChart.axial y (Y y) ∧
        |mvfderiv Background.ThreeModel N.cylindricalChart.axial y (Y y) - 1| ≤ 92354 * δ :=
  N.cylindricalChart.exists_least_ricci_field h (isOpen_neckCentralDomain δ) δ hδ
    (N.cylindricalChart_metricCloseOn_neckCentralDomain hk)

end

end DifferentialGeometry.Geometry.Neck
