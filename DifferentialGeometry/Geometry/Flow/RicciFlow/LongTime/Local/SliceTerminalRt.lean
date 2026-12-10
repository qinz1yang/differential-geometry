module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Analysis.Asymptotics.WindowBounds

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.RicciFlow.LongTime.Local
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem tendsto_scalar_mul_time_of_window {Kh : ℕ → EventData.ObservedHistory.{u}}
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

end DifferentialGeometry.RicciFlow.LongTime.Local
