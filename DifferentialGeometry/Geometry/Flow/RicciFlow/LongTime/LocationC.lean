module

public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Analysis.Calculus.Matrix.Continuity
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.RicciFlow.Surgery.Topology
  DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem location_of_forward_dist {P : OrientedThreeStage.{u}} (g : P.Metric)
    {p q yf : P.Carrier} {ρ θ' K τ c : ℝ} (hρ : 0 < ρ) (hθ' : 0 < θ') (hc : 0 ≤ c)
    (hθc : 3 * c * θ' ≤ 1) (hτK : 9 * K * τ ≤ 1) (hq : q ∈ riemannianBallOf g p ρ)
    (hyf : riemannianEDistOf g q yf ≤
      ENNReal.ofReal (Real.exp (9 * K * τ) * (c * (θ' * ρ)))) :
    yf ∈ riemannianBallOf g p (2 * ρ) := by
  have he : Real.exp (9 * K * τ) ≤ 3 :=
    ((Real.exp_le_exp.mpr hτK).trans (Real.exp_one_lt_d9.le)).trans (by norm_num)
  have hnn : 0 ≤ c * (θ' * ρ) := mul_nonneg hc (mul_nonneg hθ'.le hρ.le)
  have hd : Real.exp (9 * K * τ) * (c * (θ' * ρ)) ≤ ρ := by
    calc Real.exp (9 * K * τ) * (c * (θ' * ρ)) ≤ 3 * (c * (θ' * ρ)) :=
          mul_le_mul_of_nonneg_right he hnn
      _ = (3 * c * θ') * ρ := by rw [← mul_assoc, ← mul_assoc]
      _ ≤ 1 * ρ := mul_le_mul_of_nonneg_right hθc hρ.le
      _ = ρ := one_mul ρ
  have h1 : riemannianEDistOf g q yf ≤ ENNReal.ofReal ρ := hyf.trans (ENNReal.ofReal_le_ofReal hd)
  have htri := riemannianEDistOf_triangle g p q yf
  have hsum : riemannianEDistOf g p yf < ENNReal.ofReal ρ + ENNReal.ofReal ρ :=
    htri.trans_lt (ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1) hq h1)
  change riemannianEDistOf g p yf < ENNReal.ofReal (2 * ρ)
  rwa [two_mul, ENNReal.ofReal_add hρ.le hρ.le]

theorem mem_riemannianBallOf_two_mul_of_edist_le_of_theta_le_sixtieth {P : OrientedThreeStage.{u}} (g : P.Metric)
    {p q yf : P.Carrier} {ρ θ' K τ : ℝ} (hρ : 0 < ρ) (hθ' : 0 < θ') (hθ60 : θ' ≤ 1 / 60)
    (hτK : 9 * K * τ ≤ 1) (hq : q ∈ riemannianBallOf g p ρ)
    (hyf : riemannianEDistOf g q yf ≤
      ENNReal.ofReal (Real.exp (9 * K * τ) * (20 * (θ' * ρ)))) :
    yf ∈ riemannianBallOf g p (2 * ρ) :=
  location_of_forward_dist g hρ hθ' (by norm_num) (by linarith only [hθ60]) hτK hq hyf

end DifferentialGeometry.RicciFlow.LongTime
