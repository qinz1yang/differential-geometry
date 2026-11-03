module

public import DifferentialGeometry.External.TauCeti.Geometry.Manifold.IntegralCurve.Maximal

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.ODE

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

def maximalFlowExitDomain (v : (x : M) → TangentSpace I x) (x : M) (a : ℝ) : Set ℝ :=
  {t | 0 < t ∧ (t < a ∨ t - a ∈ maximalIntegralCurveInterval v x)}

noncomputable def maximalFlowExitTime (v : (x : M) → TangentSpace I x) (x : M) (a : ℝ) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' maximalFlowExitDomain v x a)

theorem maximalFlowExitDomain_down (v : (x : M) → TangentSpace I x) (x : M) (a : ℝ)
    (hzero : (0 : ℝ) ∈ maximalIntegralCurveInterval v x) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (ht : t ∈ maximalFlowExitDomain v x a) : s ∈ maximalFlowExitDomain v x a := by
  rcases ht with ⟨htpos, hbefore | hflow⟩
  · exact ⟨hs, Or.inl (hst.trans_lt hbefore)⟩
  · refine ⟨hs, ?_⟩
    by_cases hsa : s < a
    · exact Or.inl hsa
    · apply Or.inr
      exact ordConnected_maximalIntegralCurveInterval.out hzero hflow
        ⟨by linarith [le_of_not_gt hsa], by linarith⟩

theorem maximalFlowExitDomain_isOpen (v : (x : M) → TangentSpace I x) (x : M) (a : ℝ) :
    IsOpen (maximalFlowExitDomain v x a) := by
  change IsOpen (Ioi (0 : ℝ) ∩
    (Iio a ∪ (fun t : ℝ => t - a) ⁻¹' maximalIntegralCurveInterval v x))
  exact isOpen_Ioi.inter (isOpen_Iio.union
    (isOpen_maximalIntegralCurveInterval.preimage (continuous_id.sub continuous_const)))

theorem maximalFlowExitTime_mem_iff {v : (x : M) → TangentSpace I x} {x : M} {a : ℝ}
    (hzero : (0 : ℝ) ∈ maximalIntegralCurveInterval v x) {t : ℝ} (ht : 0 < t) :
    t ∈ maximalFlowExitDomain v x a ↔ ENNReal.ofReal t < maximalFlowExitTime v x a := by
  constructor
  · intro htD
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      ((maximalFlowExitDomain_isOpen v x a).mem_nhds htD)
    have hr : t + δ / 2 ∈ maximalFlowExitDomain v x a := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, show t + δ / 2 - t = δ / 2 by ring,
        abs_of_pos (by positivity : 0 < δ / 2)]
      linarith
    have hlt : ENNReal.ofReal t < ENNReal.ofReal (t + δ / 2) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < t + δ / 2)).mpr (by linarith)
    exact hlt.trans_le (le_sSup ⟨t + δ / 2, hr, rfl⟩)
  · intro hlt
    obtain ⟨r, hr, htr⟩ := lt_sSup_iff.mp hlt
    obtain ⟨s, hs, hsr⟩ := hr
    rw [← hsr] at htr
    exact maximalFlowExitDomain_down v x a hzero ht
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mp htr).le hs

theorem maximalFlowExitTime_pos (v : (x : M) → TangentSpace I x) (x : M) {a : ℝ}
    (hzero : (0 : ℝ) ∈ maximalIntegralCurveInterval v x) (ha : 0 < a) :
    0 < maximalFlowExitTime v x a := by
  have hhalf : 0 < a / 2 := by positivity
  have hmem : a / 2 ∈ maximalFlowExitDomain v x a := ⟨hhalf, Or.inl (by linarith)⟩
  exact (ENNReal.ofReal_pos.mpr hhalf).trans
    ((maximalFlowExitTime_mem_iff hzero hhalf).mp hmem)

end DifferentialGeometry.Analysis.ODE
