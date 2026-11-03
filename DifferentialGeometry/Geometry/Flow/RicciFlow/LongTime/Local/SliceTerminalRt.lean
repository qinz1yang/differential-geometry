module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventData

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem tendsto_mul_time_of_window {t R a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hR : ∀ n, 0 < R n)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, a n ≤ t n - T / R n) :
    Tendsto (fun n => R n * t n) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [hwin (max b 1) (lt_max_of_lt_right one_pos)] with n hn
  have h1 : max b 1 / R n ≤ t n := by linarith [ha n]
  have h2 : max b 1 ≤ t n * R n := (div_le_iff₀ (hR n)).mp h1
  exact (le_max_left b 1).trans (by rw [mul_comm]; exact h2)

theorem tendsto_scalar_mul_time_of_window {Kh : ℕ → ObservedHistory.{u}}
    {σ aSeed : ∀ n, Icc (0 : ℝ) (Kh n).horizon} {t R X : ℕ → ℝ}
    (hσ : ∀ n, (σ n : ℝ) = t n) (hRn : ∀ n, R n = X n) (hRpos : ∀ n, 0 < R n)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n) :
    Tendsto (fun n => X n * t n) atTop atTop := by
  have h := tendsto_mul_time_of_window (a := fun n => (aSeed n : ℝ)) (t := t) (R := R)
    (fun n => (aSeed n).2.1) hRpos (fun T hT => by
      filter_upwards [hwin T hT] with n hn
      rwa [hσ n] at hn)
  have e : (fun n => R n * t n) = fun n => X n * t n := funext fun n => by rw [hRn n]
  rwa [e] at h

end DifferentialGeometry.RicciFlow.Surgery.Topology
