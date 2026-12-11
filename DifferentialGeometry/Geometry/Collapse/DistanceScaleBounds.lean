module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspFirstExit
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspProductLowerApplications
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspCollarBounds
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.RadialFunctionAtScale
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

public section

set_option autoImplicit false

noncomputable section

section MoveCuspCollarOneEndLowerDistance
open Set Filter Function Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem CuspEmbedding.exists_preimage_frozen_le_riemannianEDistOf {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ} {X : Set W.Carrier}
    (e : CuspEmbedding W g K δ X) {p : CuspHalfSpace} {y : W.Carrier} {z₀ a : ℝ}
    (hup : z₀ + a < cuspDepth) (hp : |p.2.val 0 - z₀| ≤ a / 2)
    (hd : riemannianEDistOf g (e.toFun p) y < ENNReal.ofReal (Real.sqrt (1 - δ) * (a / 2))) :
    ∃ p' ∈ cuspDomain, |p'.2.val 0 - z₀| < a ∧ e.toFun p' = y ∧
      ENNReal.ofReal (Real.sqrt (1 - δ) * (Real.exp (-a / 2) *
          Real.sqrt ((p'.2.val 0 - p.2.val 0) ^ 2 +
            Real.exp (-z₀) * (riemannianEDistOf e.cusp.torusMetric p.1 p'.1).toReal ^ 2))) ≤
        riemannianEDistOf g (e.toFun p) y := by
  let : RiemannianBundle (fun x : W.Carrier => TangentSpace W.model x) := ⟨g.toRiemannianMetric⟩
  have hpd : p ∈ cuspDomain := lt_of_le_of_lt (by have := abs_le.mp hp; linarith) hup
  have hd' : Manifold.riemannianEDist W.model (e.toFun p) y <
      ENNReal.ofReal (Real.sqrt (1 - δ) * (a / 2)) := hd
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hd'
  obtain ⟨c, -, hcd, hce⟩ := e.exists_slab_lift_of_pathELength_lt hγ hup hp hγ0 hlen
  have hc1 := hcd 1 ⟨zero_le_one, le_rfl⟩
  have hc1y : e.toFun (c 1) = y := (hce 1 ⟨zero_le_one, le_rfl⟩).trans hγ1
  refine ⟨c 1, hc1.1, hc1.2, hc1y, ?_⟩
  refine le_of_forall_gt fun r hr => ?_
  have hr' : riemannianEDistOf g (e.toFun p) y <
      min r (ENNReal.ofReal (Real.sqrt (1 - δ) * (a / 2))) := lt_min hr hd
  change Manifold.riemannianEDist W.model (e.toFun p) y < _ at hr'
  obtain ⟨σ, hσ0, hσ1, hσ, hσlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hr'
  obtain ⟨c', hc', hc'd, hc'e⟩ := e.exists_slab_lift_of_pathELength_lt hσ hup hp hσ0
    (hσlen.trans_le (min_le_right _ _))
  have hc'0 : c' 0 = p := e.injOn_cuspDomain (hc'd 0 ⟨le_rfl, zero_le_one⟩).1 hpd
    ((hc'e 0 ⟨le_rfl, zero_le_one⟩).trans hσ0)
  have hc'1 : c' 1 = c 1 := e.injOn_cuspDomain (hc'd 1 ⟨zero_le_one, le_rfl⟩).1 hc1.1
    ((hc'e 1 ⟨zero_le_one, le_rfl⟩).trans (hσ1.trans hc1y.symm))
  have hlow := e.frozen_le_pathELength_comp hc' (fun t ht => (hc'd t ht).1)
    (fun t ht => (hc'd t ht).2.le)
  rw [hc'0, hc'1] at hlow
  calc _ ≤ pathELength W.model (e.toFun ∘ c') 0 1 := hlow
    _ = pathELength W.model σ 0 1 := pathELength_congr fun t ht => hc'e t ht
    _ < min r _ := hσlen
    _ ≤ r := min_le_left _ _

end DifferentialGeometry.Geometry.Collapse
end MoveCuspCollarOneEndLowerDistance

section MoveRadialFunctionAtScaleApplications
open Bundle Manifold Set Real
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry.Geometry.Comparison.DistanceSmoothing

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [CompleteSpace M]

theorem exists_point_distance_core_function_at_scale (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    {p : M} {R : ℝ} (hR : 0 < R) {C : Type*} [MetricSpace C] {o : C} {δ : ℝ}
    (φ : @KleinerLottApprox M C (m.rescale R⁻¹ (inv_pos.mpr hR)) _ p o δ)
    (H : DifferentialGeometry.Geometry.Metric.RadialConeData o)
    (hsec : ∀ y ∈ Metric.ball p (400 * R),
      SectionalBoundedBelowAt g y (-((1 / 60) ^ 2 * R⁻¹ ^ 2)))
    (hδ : δ < radialSmoothingConeError ((1 / 64) / 4)) :
    letI := m.rescale R⁻¹ (inv_pos.mpr hR)
    ∃ ζ : M → ℝ, (∀ x, |ζ x - dist p x| < 1 / 80) ∧
      LipschitzWith (Real.toNNReal (1 / 64)) (fun x => ζ x - dist p x) ∧
      ∃ W : Set M, IsOpen W ∧ (∀ x, 3 / 4 < dist p x → dist p x < 5 / 4 → x ∈ W) ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ ζ W := by
  obtain ⟨F, -, ⟨O, hO, hshell, hFO⟩, hclose, -, hlip, -⟩ :=
    DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.exists_radialFunction_of_kleinerLottApprox_at_scale g hmetric hR φ H hsec
      (by norm_num : (0 : ℝ) < 1 / 64) (by norm_num) hδ (by norm_num : (0 : ℝ) < 1 / 80)
      (by norm_num)
  let := m.rescale R⁻¹ (inv_pos.mpr hR)
  refine ⟨F, fun x => ?_, ?_, O, hO, fun x h1 h2 => hshell ⟨?_, ?_⟩, hFO⟩
  · have h := hclose x
    rwa [Metric.infDist_singleton, dist_comm] at h
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hlip x y
    rw [Metric.infDist_singleton, Metric.infDist_singleton] at h
    rw [Real.dist_eq, Real.coe_toNNReal _ (by norm_num), dist_comm p x, dist_comm p y]
    exact h
  · rw [dist_comm]; linarith
  · rw [dist_comm]; linarith

end DifferentialGeometry.Geometry.Collapse
end MoveRadialFunctionAtScaleApplications

end
