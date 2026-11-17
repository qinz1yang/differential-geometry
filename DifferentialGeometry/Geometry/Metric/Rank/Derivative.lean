module

public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Analysis.InnerProductSpace.RankOneSaturation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem rank_metric {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X) (q : X) (c : ℝ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : X → ℝ) (F : X → H)
    (T : ℝ →L[ℝ] H) (hT : ∀ z, ‖z‖ ≤ ‖T z‖) {C e : ℝ} (hTC : ‖T‖ ≤ C)
    (hlow : ∃ w : TangentSpace 𝓘(ℝ, E3) q,
      c ^ 2 * g.inner q w w = 1 ∧ 9 / 10 < mvfderiv 𝓘(ℝ, E3) f q w)
    (hup : ∀ v : TangentSpace 𝓘(ℝ, E3) q,
      |mvfderiv 𝓘(ℝ, E3) f q v| ≤ 2 * Real.sqrt (c ^ 2 * g.inner q v v))
    (hD : ∀ v : TangentSpace 𝓘(ℝ, E3) q,
      ‖c • mvfderiv 𝓘(ℝ, E3) F q v - T (mvfderiv 𝓘(ℝ, E3) f q v)‖ ≤
        e * Real.sqrt (c ^ 2 * g.inner q v v))
    (he : e < 2 / 5) (heC : e ≤ C) :
    let P := T.range.orthogonalProjectionOnto.comp (c • mvfderiv 𝓘(ℝ, E3) F q)
    Function.Surjective P ∧
      (∀ v, ‖c • mvfderiv 𝓘(ℝ, E3) F q v - (P v : H)‖ ≤ e * Real.sqrt (c ^ 2 * g.inner q v v)) ∧
      (∀ v, (∀ k, P k = 0 → g.inner q v k = 0) →
        1 / 2 * Real.sqrt (c ^ 2 * g.inner q v v) ≤ ‖P v‖) ∧
      ∀ v, ‖P v‖ ≤ 3 * C * Real.sqrt (c ^ 2 * g.inner q v v) := by
  intro P
  obtain ⟨hBapp, hBs, hBp⟩ := scaled_inner_eq_and_symm_and_nonneg g q c
  have hlow' : ∃ w, (c ^ 2 • g.inner q) w w = 1 ∧ 9 / 10 < mvfderiv 𝓘(ℝ, E3) f q w := by
    obtain ⟨w, hw1, hw⟩ := hlow
    exact ⟨w, by rw [hBapp]; exact hw1, hw⟩
  have hup' : ∀ v, |mvfderiv 𝓘(ℝ, E3) f q v| ≤ 2 * Real.sqrt ((c ^ 2 • g.inner q) v v) := by
    intro v
    rw [hBapp]
    exact hup v
  have hD' : ∀ v, ‖(c • mvfderiv 𝓘(ℝ, E3) F q) v - T (mvfderiv 𝓘(ℝ, E3) f q v)‖ ≤
      e * Real.sqrt ((c ^ 2 • g.inner q) v v) := by
    intro v
    rw [hBapp, smul_apply]
    exact hD v
  obtain ⟨k1, k2, k3, k4⟩ := surjective_orthogonalProjection_comp_of_close (c ^ 2 • g.inner q) hBs hBp T hT hTC
    (mvfderiv 𝓘(ℝ, E3) f q) hlow' hup' (c • mvfderiv 𝓘(ℝ, E3) F q) hD' he heC
  refine ⟨k1, fun v => ?_, fun v hv => ?_, fun v => ?_⟩
  · have h := k2 v
    rw [hBapp, smul_apply] at h
    exact h
  · have h := k3 v (fun k hk => by rw [hBapp, hv k hk, mul_zero])
    rw [hBapp] at h
    exact h
  · have h := k4 v
    rw [hBapp] at h
    exact h

end DifferentialGeometry.Geometry.Metric
