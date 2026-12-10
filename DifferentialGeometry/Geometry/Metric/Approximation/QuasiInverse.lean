module

public import DifferentialGeometry.Geometry.Metric.Approximation.PointedBallApproximation

public section

set_option autoImplicit false

noncomputable section

open Set Metric

namespace DifferentialGeometry.Geometry.Metric.Approximation.PointedBallApprox



theorem exists_of_injOn_of_distortion
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] {q : X} {p : Y} {f : X → Y} (hfq : f q = p)
    {R ε b : ℝ} (hε : 0 < ε) (hεR : ε < R) (hRb : R + ε ≤ b)
    (hinj : InjOn f (ball q b))
    (hdist : ∀ x ∈ ball q b, ∀ y ∈ ball q b, |dist (f x) (f y) - dist x y| < ε)
    (hcov : closedBall p R ⊆ f '' ball q b) :
    ∃ h : PointedBallApprox p q R ε,
      ∀ x ∈ ball q b, ∀ hx : dist (f x) p ≤ R, h.toFun ⟨f x, hx⟩ = x := by
  have hpre : ∀ y : BallCarrier p R, ∃ x ∈ ball q b, f x = y.val := fun y =>
    hcov (mem_closedBall.mpr y.2)
  choose s hs hfs using hpre
  have hqb : q ∈ ball q b := mem_ball_self (by linarith)
  have hspec : ∀ x ∈ ball q b, ∀ hx : dist (f x) p ≤ R, s ⟨f x, hx⟩ = x := fun x hx hfx =>
    hinj (hs _) hx (hfs _)
  have hfqR : dist (f q) p ≤ R := by rw [hfq, dist_self]; linarith
  refine ⟨⟨hε, hεR, s, ?_, ?_, ?_⟩, hspec⟩
  · calc s _ = s ⟨f q, hfqR⟩ := congrArg s (Subtype.ext hfq.symm)
      _ = q := hspec q hqb hfqR
  · intro y y'
    have h := hdist (s y) (hs y) (s y') (hs y')
    rw [hfs, hfs] at h
    rw [abs_sub_comm]
    exact h
  · intro z hz
    have hzb : z ∈ ball q b := mem_ball.mpr (by linarith)
    have hfz : dist (f z) p ≤ R := by
      have h := hdist z hzb q hqb
      rw [hfq] at h
      linarith [(abs_lt.mp h).2]
    refine ⟨⟨f z, hfz⟩, ?_⟩
    rw [hspec z hzb hfz, dist_self]
    exact hε



end DifferentialGeometry.Geometry.Metric.Approximation.PointedBallApprox
