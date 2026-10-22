import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6J10ScaleSepCXJ10

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem not_hJ10_neckThreshold_CXJ10 (q : CutoffParameters) (hρa : AntitoneOn q.neckRadius (Ici 0))
    {c Tn R T' : ℝ} (hc : 0 < c) (hTn : 0 ≤ Tn) (hT' : c * Tn ≤ T')
    (hQρ : R ≤ ((q.rescale_P6N c hc).neckRadius Tn ^ 2)⁻¹) :
    ¬ c * (q.neckRadius T' ^ 2)⁻¹ < R := by
  intro hlt
  have h0 : 0 ≤ c * Tn := mul_nonneg hc.le hTn
  have hρ0 : 0 < q.neckRadius (c * Tn) := q.neckRadius_pos _ h0
  have hρ1 : 0 < q.neckRadius T' := q.neckRadius_pos _ (h0.trans hT')
  have hanti : q.neckRadius T' ≤ q.neckRadius (c * Tn) :=
    hρa (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr (h0.trans hT')) hT'
  change R ≤ ((q.neckRadius (c * Tn) / Real.sqrt c) ^ 2)⁻¹ at hQρ
  rw [div_pow, Real.sq_sqrt hc.le, inv_div] at hQρ
  have hsq : q.neckRadius T' ^ 2 ≤ q.neckRadius (c * Tn) ^ 2 :=
    pow_le_pow_left₀ hρ1.le hanti 2
  have hinv : (q.neckRadius (c * Tn) ^ 2)⁻¹ ≤ (q.neckRadius T' ^ 2)⁻¹ :=
    inv_anti₀ (pow_pos hρ1 2) hsq
  have h1 : c / q.neckRadius (c * Tn) ^ 2 ≤ c * (q.neckRadius T' ^ 2)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv hc.le
  linarith

theorem not_hJ10_horizonNeck_CXJ10 (q : CutoffParameters) (hρa : AntitoneOn q.neckRadius (Ici 0))
    (Ho : RetainedCoreHistory.{u}) {c : ℝ} (hc : 0 < c) (Tno : Icc (0 : ℝ) Ho.toHistory.horizon)
    {R : ℝ} (hQρ : R ≤ ((q.rescale_P6N c hc).neckRadius (Ho.rescaleTime_P6X hc Tno) ^ 2)⁻¹) :
    ¬ c * (q.neckRadius Ho.horizon ^ 2)⁻¹ < R := by
  refine not_hJ10_neckThreshold_CXJ10 q hρa hc (div_nonneg Tno.2.1 hc.le) ?_ hQρ
  rw [mul_div_cancel₀ _ hc.ne']
  exact Tno.2.2

end DifferentialGeometry.RicciFlow.Surgery.Topology
