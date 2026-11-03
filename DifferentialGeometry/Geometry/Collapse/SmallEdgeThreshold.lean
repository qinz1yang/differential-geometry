module

public import DifferentialGeometry.Geometry.Collapse.EdgeRowSequence
public import DifferentialGeometry.Topology.Manifold.SmallTransport
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Manifold Set Bundle Metric Function WithLp
open DifferentialGeometry.Manifold.RegularLevel
open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.MetricGeometry
open scoped Manifold ContDiff NNReal ENNReal Topology

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓡 3

section CanonicalBundles

variable {M : Type u} [mM : MetricSpace M] [cM : ChartedSpace E3 M]
  [sM : IsManifold I3 ∞ M] (S : SmallManifoldModel (I := I3) M)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

@[instance_reducible] def smallModel_edgeBundle (g : SmoothRiemannianMetric I3 M) :
    RiemannianBundle (fun x : S.Carrier => TangentSpace I3 x) :=
  ⟨(S.metric g).toRiemannianMetric⟩

theorem smallModel_edgeContinuous (g : SmoothRiemannianMetric I3 M) :
    letI _smallBundle := smallModel_edgeBundle S g
    IsContinuousRiemannianBundle E3 (fun x : S.Carrier => TangentSpace I3 x) := by
  let smallBundle := smallModel_edgeBundle S g
  exact ⟨⟨(S.metric g).inner, (S.metric g).contMDiff.continuous,
    fun x v w => rfl⟩⟩

theorem smallModel_edgeManifold (g : SmoothRiemannianMetric I3 M)
    (hmetric : ∀ a b : M, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) :
    letI _smallMetric := S.metricSpace
    letI _smallBundle := smallModel_edgeBundle S g
    IsRiemannianManifold I3 S.Carrier := by
  let smallMetric := S.metricSpace
  let smallBundle := smallModel_edgeBundle S g
  let smallContinuous := smallModel_edgeContinuous S g
  have hnorm : IsMetricNorm (S.metric g) := isMetricNorm_of_riemannianBundle (S.metric g)
  refine ⟨fun x y => ?_⟩
  rw [← riemannianEDistOf_eq_riemannianEDist (S.metric g) hnorm,
    S.metric_aligned g hmetric, edist_dist]

theorem smallModel_gradient_all (g : SmoothRiemannianMetric I3 M)
    (F : M → ℝ) (x : S.Carrier) :
    gradFun (S.metric g) (F ∘ S.diffeo) x =
      (S.diffeo.mfderivToContinuousLinearEquiv (by simp) x).symm
        (gradFun g F (S.diffeo x)) := by
  by_cases hF : MDifferentiableAt I3 𝓘(ℝ, ℝ) F (S.diffeo x)
  · exact gradientFun_pullbackCross g S.diffeo F x hF
  · have hFS : ¬ MDifferentiableAt I3 𝓘(ℝ, ℝ) (F ∘ S.diffeo) x := by
      intro hFS
      have hback : MDifferentiableAt I3 𝓘(ℝ, ℝ) (F ∘ S.diffeo)
          (S.diffeo.symm (S.diffeo x)) := by
        simpa only [Diffeomorph.symm_apply_apply] using hFS
      have hcomp := hback.comp (S.diffeo x)
        (S.diffeo.symm.contMDiff.mdifferentiableAt (by simp))
      apply hF
      simpa only [Function.comp_def, Diffeomorph.apply_symm_apply] using hcomp
    have hzeroS : gradFun (S.metric g) (F ∘ S.diffeo) x = 0 :=
      gradientFun_eq_zero_of_mfderiv_eq_zero (S.metric g) (F ∘ S.diffeo)
        (mfderiv_zero_of_not_mdifferentiableAt hFS)
    have hzeroM : gradFun g F (S.diffeo x) = 0 :=
      gradientFun_eq_zero_of_mfderiv_eq_zero g F
        (mfderiv_zero_of_not_mdifferentiableAt hF)
    rw [hzeroS, hzeroM, map_zero]

theorem smallModel_gradient_difference_inner (g : SmoothRiemannianMetric I3 M)
    (F G : M → ℝ) (x : S.Carrier) :
    (S.metric g).inner x
      (gradFun (S.metric g) (F ∘ S.diffeo) x - gradFun (S.metric g) (G ∘ S.diffeo) x)
      (gradFun (S.metric g) (F ∘ S.diffeo) x - gradFun (S.metric g) (G ∘ S.diffeo) x) =
      g.inner (S.diffeo x)
        (gradFun g F (S.diffeo x) - gradFun g G (S.diffeo x))
        (gradFun g F (S.diffeo x) - gradFun g G (S.diffeo x)) := by
  let d := S.diffeo.mfderivToContinuousLinearEquiv (by simp) x
  have hF : d (gradFun (S.metric g) (F ∘ S.diffeo) x) =
      gradFun g F (S.diffeo x) := by
    rw [smallModel_gradient_all]
    exact d.apply_symm_apply _
  have hG : d (gradFun (S.metric g) (G ∘ S.diffeo) x) =
      gradFun g G (S.diffeo x) := by
    rw [smallModel_gradient_all]
    exact d.apply_symm_apply _
  rw [S.metric_inner]
  rw [← S.diffeo.mfderivToContinuousLinearEquiv_coe (by simp)]
  change g.inner (S.diffeo x) (d (_ - _)) (d (_ - _)) = _
  rw [map_sub, hF, hG]

omit sM in
def smallModel_edgeFibreHomeomorph (O : TopologicalSpace.Opens S.Carrier)
    (Δ : ℝ) (F f ρ : M → ℝ) :
    {y : O // (f ∘ S.diffeo) y = 0 ∧
      0 ≤ 4 * Δ - edgeRowHeight Δ (F ∘ S.diffeo) (ρ ∘ S.diffeo) y} ≃ₜ
    {y : S.diffeo '' (O : Set S.Carrier) // f y = 0 ∧
      0 ≤ 4 * Δ - edgeRowHeight Δ F ρ y} :=
  (S.diffeo.toHomeomorph.image (O : Set S.Carrier)).subtype (fun _y => Iff.rfl)

end CanonicalBundles

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

end DifferentialGeometry.Geometry.Collapse
