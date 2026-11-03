module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
public import DifferentialGeometry.Analysis.Calculus.Derivative.UpperContact

@[expose] public section

open Filter Manifold Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem eventually_slope_riemannianEDistOf_lt
    [PreconnectedSpace M]
    (g : Real → SmoothRiemannianMetric I M)
    (x y : Real → M) (phi : Real → Real)
    {tau d vx vy : Real}
    (hcontact : phi tau =
      (riemannianEDistOf (I := I) (g tau) (x tau) (y tau)).toReal)
    (hupper :
      (fun s ↦
        (riemannianEDistOf (I := I) (g s) (x tau) (y tau)).toReal)
          ≤ᶠ[𝓝[>] tau] phi)
    (hphi : HasDerivWithinAt phi d (Ioi tau) tau)
    (hx : ∀ eps > 0, ∀ᶠ s in 𝓝[>] tau,
      (riemannianEDistOf (I := I) (g s) (x s) (x tau)).toReal /
          (s - tau) < vx + eps)
    (hy : ∀ eps > 0, ∀ᶠ s in 𝓝[>] tau,
      (riemannianEDistOf (I := I) (g s) (y tau) (y s)).toReal /
          (s - tau) < vy + eps) :
    ∀ eps > 0, ∀ᶠ s in 𝓝[>] tau,
      slope
          (fun u ↦
            (riemannianEDistOf (I := I) (g u) (x u) (y u)).toReal)
          tau s < d + vx + vy + eps := by
  intro eps heps
  let rho : ℝ → M → M → ℝ := fun s a b =>
    (riemannianEDistOf (I := I) (g s) a b).toReal
  have hlim := DifferentialGeometry.Analysis.limsup_right_slope_dist_le_of_upper_contact
    (X := M) (ρ := rho) (x := x) (y := y) (φ := phi) (τ := tau)
    (d := d) (vx := vx) (vy := vy) hcontact hupper ?_ hphi hx hy
  · have hlt : limsup
        (fun s => (slope (fun u => rho u (x u) (y u)) tau s : EReal))
          (𝓝[>] tau) < ((d + vx + vy) + eps : EReal) :=
      hlim.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
    filter_upwards [eventually_lt_of_limsup_lt hlt] with s hs
    dsimp only [rho] at hs
    exact EReal.coe_lt_coe_iff.mp hs
  · filter_upwards with s
    have h1 := riemannianEDistOf_toReal_triangle (g s) (x s) (x tau) (y s)
      (riemannianEDistOf_ne_top (g s) _ _)
      (riemannianEDistOf_ne_top (g s) _ _)
    have h2 := riemannianEDistOf_toReal_triangle (g s) (x tau) (y tau) (y s)
      (riemannianEDistOf_ne_top (g s) _ _)
      (riemannianEDistOf_ne_top (g s) _ _)
    dsimp only [rho]
    linarith

end DifferentialGeometry
