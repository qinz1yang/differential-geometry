module

public import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Metric

public section

set_option autoImplicit false
noncomputable section

open Bundle Set Filter DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Connection.TensorNabla
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem metricCovariantDerivative_eq_zero_of_eq_zero_on_open
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (T : (p : M) → Tensor0SSpace s I p)
    {U : Set M} (hU : IsOpen U) (hT : ∀ p ∈ U, T p = 0)
    {p : M} (hp : p ∈ U) : metricCovariantDerivative g s T p = 0 := by
  let tensorTopology := tensor0SBundleTopology (𝕜 := ℝ) (I := I)
    (M := M) (s + 1)
  have he : tensor0SModelInChart (I := I) s p T =ᶠ[
      𝓝 (extChartAt I p p)] (fun y => 0) := by
    have hu : ∀ᶠ y in 𝓝 (extChartAt I p p),
        (extChartAt I p).symm y ∈ U := by
      apply (continuousAt_extChartAt_symm p).eventually
      change U ∈ 𝓝 ((extChartAt I p).symm (extChartAt I p p))
      rw [extChartAt_to_inv]
      exact hU.mem_nhds hp
    filter_upwards [hu] with y hy
    ext slots
    rw [FixedChart.tensor0SModelInChart_apply, hT _ hy]
    rfl
  have hd : fderivWithin ℝ (tensor0SModelInChart (I := I) s p T)
      (range I) (extChartAt I p p) = 0 := by
    rw [he.fderivWithin_eq_of_nhds]
    erw [fderivWithin_const]
    rfl
  have h0 : tensor0SModelAt (I := I) s p p (T p) = 0 := by
    ext slots
    rw [FixedChart.tensor0SModelAt_apply, hT p hp]
    rfl
  have hz : ∀ Γ, Iterated.totalCovDerivTensor0SModelAt (𝕜 := ℝ) (E := E) s 0 Γ 0 = 0 := by
    intro Γ
    ext slots
    have hslot : slots = Fin.cons (slots 0) (fun j => slots j.succ) := by
      exact (Fin.cons_self_tail slots).symm
    rw [hslot, Iterated.totalCovDeriv_tensor0SModelAt_apply_cons]
    simp only [covariantDerivTensor0SModelAt, zero_apply, LieDerivative.lieDerivCorrection, LieDerivative.substituteArg,
      zero_sub, neg_apply, sum_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      Finset.sum_const_zero, neg_zero]
  unfold metricCovariantDerivative
  rw [hd, h0, hz]
  let e := trivializationAt (Tensor0SModel (s + 1) ℝ E)
    (fun q : M => Tensor0SSpace (s + 1) I q) p
  change e.symm p 0 = 0
  have hb : p ∈ e.baseSet := mem_baseSet_trivializationAt
    (Tensor0SModel (s + 1) ℝ E)
    (fun q : M => Tensor0SSpace (s + 1) I q) p
  rw [← e.symmL_apply (R := ℝ) hb]
  exact map_zero (e.symmL ℝ p)

theorem iteratedMetricCovariantDerivative_eq_zero_of_eq_zero_on_open
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (T : (p : M) → Tensor0SSpace s I p)
    {U : Set M} (hU : IsOpen U) (hT : ∀ p ∈ U, T p = 0) (k : ℕ) :
    ∀ p ∈ U, iteratedMetricCovariantDerivative g s T k p = 0 := by
  induction k with
  | zero => exact hT
  | succ k hk =>
    intro p hp
    exact metricCovariantDerivative_eq_zero_of_eq_zero_on_open g (s + k)
      (iteratedMetricCovariantDerivative g s T k) hU hk hp

end Connection
end Geometry
end DifferentialGeometry
