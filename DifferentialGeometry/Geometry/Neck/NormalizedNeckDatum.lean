module

public import DifferentialGeometry.Geometry.Neck.RetainedNeckSide
public import DifferentialGeometry.Geometry.Neck.BufferedRotation
public import DifferentialGeometry.Geometry.Neck.Recentering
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
import all Mathlib.Algebra.Ring.Commute
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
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
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
public import DifferentialGeometry.Geometry.Neck.NormalizedDatum

@[expose] public section

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff ENNReal
open scoped EuclideanSpace
namespace DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck
universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold Background.ThreeModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric Background.ThreeModel M} {δ : ℝ} {k : ℕ}



def rotatedDatum (N : NormalizedNeck g δ k) (e : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
    (he : SphereOrthogonalAction.sphereDiffeo (n := 2) e spherePoint = N.sphereMark) (side : Bool) :
    normalizedDatum g N.center δ k := by
  haveI : IsManifold ((𝓡 2).prod 𝓘(ℝ)) ∞ (bufferedCylinder δ) := inferInstance
  haveI : T2Space (bufferedCylinder δ) := inferInstance
  haveI : IsManifold NeckCylinderModel ∞ (neckBuffer δ) := inferInstance
  haveI : T2Space (neckBuffer δ) := inferInstance
  let ρ := bufferedCylinderRotation δ e
  let H : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ)) (bufferedCylinder δ) := N.normalizedMetric
  have hH (q : bufferedCylinder δ) (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) q) :
      H.inner q v w = N.scale * g.inner (N.chart q)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ)) Background.ThreeModel N.chart q v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ)) Background.ThreeModel N.chart q w) := N.normalized_inner q v w
  let φ : bufferedCylinder δ → M := N.chart ∘ ρ
  have hφ : ContMDiff NeckCylinderModel Background.ThreeModel ∞ φ := N.chart_smooth.contMDiff.comp ρ.contMDiff
  have hi : Injective φ := N.chart_smooth.isEmbedding.injective.comp ρ.injective
  have himm : ∀ q, Injective (mfderiv NeckCylinderModel Background.ThreeModel φ q) := by
    intro q
    rw [show φ = N.chart ∘ ρ from rfl, mfderiv_comp q
      (N.chart_smooth.contMDiff.mdifferentiable (by simp) _) (ρ.contMDiff.mdifferentiable (by simp) _)]
    exact (injective_mfderiv_of_isImmersionAt NeckCylinderModel Background.ThreeModel N.chart _
      (N.chart_smooth.isImmersion.isImmersionAt _)).comp
      (by
        let L := ρ.mfderivToContinuousLinearEquiv (by simp) q
        let Lm : TangentSpace DifferentialGeometry.Geometry.Neck.CylinderModel q →L[ℝ]
            TangentSpace DifferentialGeometry.Geometry.Neck.CylinderModel (ρ q) := L
        have h : Injective ⇑Lm := L.injective
        have hL : Lm = mfderiv DifferentialGeometry.Geometry.Neck.CylinderModel DifferentialGeometry.Geometry.Neck.CylinderModel ρ q :=
          Diffeomorph.mfderivToContinuousLinearEquiv_coe ρ (by simp)
        rw [hL] at h
        exact h)
  have hpos : 0 < metricScalarAt g N.center := N.scale_scalar ▸ N.scale_pos
  have hloc := isLocalDiffeomorph_of_injective_mfderiv φ hφ himm (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])
  have hmetric : pullbackMetricOfInjectiveLocalDiffeomorph (scaleMetric _ hpos g) φ hloc hi =
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric H ρ := by
    apply SmoothRiemannianMetric.ext_inner
    intro q v w
    rw [pullbackMetricOfInjectiveLocalDiffeomorph_inner, scaleMetric_inner,
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner, hH, N.scale_scalar]
    rw [show φ = N.chart ∘ ρ from rfl, mfderiv_comp q
      (N.chart_smooth.contMDiff.mdifferentiable (by simp) _) (ρ.contMDiff.mdifferentiable (by simp) _)]
    rfl
  refine { precision_pos := N.delta_pos
           precision_lt_one := N.delta_lt_one
           map := φ
           smooth := hφ
           injective := hi
           immersion := himm
           center_eq := ?_
           scalar_pos := hpos
           retainedSide := side
           error_lt := ?_ }
  · change N.chart (ρ (cylinderCenter δ N.delta_pos)) = N.center
    convert N.marked using 1
    congr 1
    apply Subtype.ext
    change (bufferedCylinderRotation δ e (cylinderCenter δ N.delta_pos)).val = _
    rw [bufferedCylinderRotation_apply]
    exact Prod.ext he rfl
  · change metricDerivENormSupOn (controlledCylinder δ) k
      (pullbackMetricOfInjectiveLocalDiffeomorph (scaleMetric _ hpos g) φ hloc hi)
      (referenceMetric δ) (referenceMetric δ) < _
    rw [hmetric]
    have hrot := metricDerivENormSupOn_bufferedCylinderRotation δ e H (referenceMetric δ) k
    rw [pullback_referenceMetric_bufferedCylinderRotation] at hrot
    change metricDerivENormSupOn (controlledCylinder δ) k
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric H (bufferedCylinderRotation δ e))
      (referenceMetric δ) (referenceMetric δ) < _
    rw [hrot, metricDerivENormSupOn_eq_ofReal_of_isCompact (isCompact_controlledCylinder δ)]
    apply (ENNReal.ofReal_lt_ofReal_iff N.delta_pos).mpr
    have hset : controlledCylinder δ = neckClosedTest δ := by ext q; rfl
    rw [hset, referenceMetric_eq_roundCylinderMetric_neckBuffer]
    exact N.closeness

@[simp] theorem rotatedDatum_map (N : NormalizedNeck g δ k)
    (e : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (he : SphereOrthogonalAction.sphereDiffeo (n := 2) e spherePoint = N.sphereMark)
    (side : Bool) : (N.rotatedDatum e he side).map = N.chart ∘ bufferedCylinderRotation δ e := rfl

@[simp] theorem rotatedDatum_retainedSide (N : NormalizedNeck g δ k)
    (e : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (he : SphereOrthogonalAction.sphereDiffeo (n := 2) e spherePoint = N.sphereMark)
    (side : Bool) : (N.rotatedDatum e he side).retainedSide = side := rfl

theorem exists_rotatedDatum (N : NormalizedNeck g δ k) (side : Bool) :
    ∃ e : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, LinearMap.det e.toLinearMap = 1 ∧
      SphereOrthogonalAction.sphereDiffeo (n := 2) e spherePoint = N.sphereMark ∧
      ∃ d : normalizedDatum g N.center δ k,
        d.map = N.chart ∘ bufferedCylinderRotation δ e ∧ d.retainedSide = side := by
  obtain ⟨e, hdet, he⟩ := exists_sphereDiffeo_det_one (n := 2) (by decide) spherePoint N.sphereMark
  exact ⟨e, hdet, he, N.rotatedDatum e he side, rotatedDatum_map N e he side,
    rotatedDatum_retainedSide N e he side⟩

theorem rotatedDatum_range (N : NormalizedNeck g δ k)
    (e : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (he : SphereOrthogonalAction.sphereDiffeo (n := 2) e spherePoint = N.sphereMark)
    (side : Bool) : range (N.rotatedDatum e he side).map = range N.chart := by
  rw [rotatedDatum_map]
  exact (bufferedCylinderRotation δ e).surjective.range_comp N.chart

theorem rotatedDatum_image_height (N : NormalizedNeck g δ k)
    (e : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (he : SphereOrthogonalAction.sphereDiffeo (n := 2) e spherePoint = N.sphereMark)
    (side : Bool) (S : Set ℝ) :
    (N.rotatedDatum e he side).map '' {q : bufferedCylinder δ | q.val.2 ∈ S} =
      N.chart '' {q : neckBuffer δ | q.val.2 ∈ S} := by
  let F : bufferedCylinder δ → M := N.chart
  change (N.rotatedDatum e he side).map '' _ = F '' {q : bufferedCylinder δ | q.val.2 ∈ S}
  have hmap : (N.rotatedDatum e he side).map = F ∘ bufferedCylinderRotation δ e :=
    rotatedDatum_map N e he side
  rw [hmap, image_comp, image_bufferedCylinderRotation_height]

theorem rotatedDatum_normalizedMetric (N : NormalizedNeck g δ k)
    (e : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (he : SphereOrthogonalAction.sphereDiffeo (n := 2) e spherePoint = N.sphereMark)
    (side : Bool) :
    let H : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ)) (bufferedCylinder δ) := N.normalizedMetric
    (N.rotatedDatum e he side).normalizedMetric = DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric H (bufferedCylinderRotation δ e) := by
  have : IsManifold ((𝓡 2).prod 𝓘(ℝ)) ∞ (bufferedCylinder δ) := inferInstance
  have : T2Space (bufferedCylinder δ) := inferInstance
  have : IsManifold NeckCylinderModel ∞ (neckBuffer δ) := inferInstance
  have : T2Space (neckBuffer δ) := inferInstance
  let H : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ)) (bufferedCylinder δ) := N.normalizedMetric
  have hH (q : bufferedCylinder δ) (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) q) :
      H.inner q v w = N.scale * g.inner (N.chart q)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ)) Background.ThreeModel N.chart q v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ)) Background.ThreeModel N.chart q w) := N.normalized_inner q v w
  let F : bufferedCylinder δ → M := N.chart
  have hF : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) Background.ThreeModel ∞ F := N.chart_smooth.contMDiff
  have hmetric (d : normalizedDatum g N.center δ k)
      (hd : d.map = F ∘ bufferedCylinderRotation δ e) :
      d.normalizedMetric = DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric H (bufferedCylinderRotation δ e) := by
    apply SmoothRiemannianMetric.ext_inner
    intro q v w
    rw [normalizedDatum.normalizedMetric_inner, hd, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner, hH,
      N.scale_scalar]
    rw [mfderiv_comp q (hF.mdifferentiable (by simp) _)
      ((bufferedCylinderRotation δ e).contMDiff.mdifferentiable (by simp) _)]
    rfl
  exact hmetric (N.rotatedDatum e he side) (rotatedDatum_map N e he side)

theorem rotatedDatum_offsetPoint (N : NormalizedNeck g δ k)
    (e : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (he : SphereOrthogonalAction.sphereDiffeo (n := 2) e spherePoint = N.sphereMark)
    (side : Bool) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    (N.rotatedDatum e he side).offsetPoint hσ =
      N.chart ⟨(N.sphereMark, σ), offset_mem_bufferedCylinder N.delta_pos hσ N.sphereMark⟩ := by
  change (N.rotatedDatum e he side).map
    ⟨(spherePoint, σ), offset_mem_bufferedCylinder N.delta_pos hσ spherePoint⟩ = _
  rw [rotatedDatum_map]
  apply congrArg N.chart
  apply Subtype.ext
  rw [bufferedCylinderRotation_apply]
  exact Prod.ext he rfl

theorem rotatedDatum_offset_scalar_bounds (N : NormalizedNeck g δ k)
    (e : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (he : SphereOrthogonalAction.sphereDiffeo (n := 2) e spherePoint = N.sphereMark)
    (side : Bool) (hk : 2 ≤ k) (hδ : δ ≤ 1 / 8646) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    N.scale / 2 ≤ metricScalarAt g ((N.rotatedDatum e he side).offsetPoint hσ) ∧
      metricScalarAt g ((N.rotatedDatum e he side).offsetPoint hσ) ≤ (3 / 2 : ℝ) * N.scale := by
  rw [rotatedDatum_offsetPoint]
  have hfit : (⟨(N.sphereMark, σ), offset_mem_bufferedCylinder N.delta_pos hσ N.sphereMark⟩ : neckBuffer δ) ∈
      neckClosedTest δ := by
    change -δ⁻¹ ≤ σ ∧ σ ≤ δ⁻¹
    have hi := (one_le_inv₀ N.delta_pos).mpr N.delta_lt_one.le
    rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> constructor <;> linarith only [hi]
  have hr := N.abs_scalar_ratio_sub_one_le hk (by linarith only [hδ]) _ hfit
  have hlo : (1 / 2 : ℝ) ≤ metricScalarAt g (N.chart
      ⟨(N.sphereMark, σ), offset_mem_bufferedCylinder N.delta_pos hσ N.sphereMark⟩) / N.scale := by
    have h := (abs_le.mp hr).1
    linarith only [h, hδ]
  have hhi : metricScalarAt g (N.chart
      ⟨(N.sphereMark, σ), offset_mem_bufferedCylinder N.delta_pos hσ N.sphereMark⟩) / N.scale ≤ (3 / 2 : ℝ) := by
    have h := (abs_le.mp hr).2
    linarith only [h, hδ]
  exact ⟨by linarith only [(le_div_iff₀ N.scale_pos).mp hlo],
    (div_le_iff₀ N.scale_pos).mp hhi⟩


end DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck
