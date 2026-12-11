module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedNormalization
public import DifferentialGeometry.Analysis.Calculus.MonotoneInverse

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem not_scaled_inv_sq_lt_of_antitone (q : Surgery.Topology.CutoffParameters) (hρa : AntitoneOn q.neckRadius (Ici 0))
    {c Tn R T' : ℝ} (hc : 0 < c) (hTn : 0 ≤ Tn) (hT' : c * Tn ≤ T')
    (hQρ : R ≤ ((q.rescale c hc).neckRadius Tn ^ 2)⁻¹) :
    ¬ c * (q.neckRadius T' ^ 2)⁻¹ < R := by
  intro hlt
  have h0 : 0 ≤ c * Tn := mul_nonneg hc.le hTn
  change R ≤ ((q.neckRadius (c * Tn) / Real.sqrt c) ^ 2)⁻¹ at hQρ
  rw [div_pow, Real.sq_sqrt hc.le, inv_div] at hQρ
  have hinv : (q.neckRadius (c * Tn) ^ 2)⁻¹ ≤ (q.neckRadius T' ^ 2)⁻¹ :=
    DifferentialGeometry.Analysis.Calculus.antitoneOn_inv_sq hρa
      (fun x hx => q.neckRadius_pos x hx) (Set.mem_Ici.mpr h0)
      (Set.mem_Ici.mpr (h0.trans hT')) hT'
  have h1 : c / q.neckRadius (c * Tn) ^ 2 ≤ c * (q.neckRadius T' ^ 2)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv hc.le
  linarith

theorem not_scaled_inv_sq_lt_at_horizon (q : Surgery.Topology.CutoffParameters) (hρa : AntitoneOn q.neckRadius (Ici 0))
    (Ho : Surgery.Topology.RetainedCoreHistory.{u}) {c : ℝ} (hc : 0 < c) (Tno : Icc (0 : ℝ) Ho.toHistory.horizon)
    {R : ℝ} (hQρ : R ≤ ((q.rescale c hc).neckRadius (Ho.rescaleTime hc Tno) ^ 2)⁻¹) :
    ¬ c * (q.neckRadius Ho.horizon ^ 2)⁻¹ < R := by
  refine not_scaled_inv_sq_lt_of_antitone q hρa hc (div_nonneg Tno.2.1 hc.le) ?_ hQρ
  rw [mul_div_cancel₀ _ hc.ne']
  exact Tno.2.2

theorem not_forall_scaled_inv_sq_lt_of_antitone {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters)
    (hρa : AntitoneOn q.neckRadius (Ici 0)) (ind : ℕ → ℕ) (r : ℕ → ℝ) (hr : ∀ k, 0 < r k)
    (Tno : ∀ k, Icc (0 : ℝ) (F.tower.history (ind k)).toHistory.horizon) (R : ℕ → ℝ)
    (hQρ : ∀ k, R k ≤ ((q.rescale (r k ^ 2) (pow_pos (hr k) 2)).neckRadius
      ((F.tower.history (ind k)).rescaleTime (pow_pos (hr k) 2) (Tno k)) ^ 2)⁻¹) :
    let Ho : ℕ → Surgery.Topology.RetainedCoreHistory.{u} := fun k => F.tower.history (ind k)
    let c : ℕ → ℝ := fun k => r k ^ 2
    let Qs : ℕ → ℝ := fun n => (q.neckRadius (Ho n).horizon ^ 2)⁻¹
    ∀ n, ¬ c n * Qs n < R n :=
  fun n => not_scaled_inv_sq_lt_at_horizon q hρa (F.tower.history (ind n)) (pow_pos (hr n) 2) (Tno n)
    (hQρ n)

end DifferentialGeometry.RicciFlow.LongTime
