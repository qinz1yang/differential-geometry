module

public import DifferentialGeometry.Geometry.Metric.Splitting.LineVelocity
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function Metric Bundle WithLp
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

open DifferentialGeometry.Geometry.ExactSplitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I x)] [IsRiemannianManifold I N]
  [CompleteSpace N] {r : ℕ∞} {W : Type*} [MetricSpace W]

theorem mfderiv_vertical_eq_zero_of_const_on_lines
    (G : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : N → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : N) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (Φ : N ≃ᵢ WithLp 2 (ℝ × W)) {ℓ : ℝ} (hℓ : 0 < ℓ) (V : ∀ x : N, TangentSpace I x)
    (hVdir : ∀ x, G.finiteMinimizingDirectionsTo
      {Φ.symm (toLp 2 ((Φ x).fst + ℓ, (Φ x).snd))} x = {V x})
    {F' H' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F' H'} {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]
    {pr : N → X} {x : N} (hpr : MDifferentiableAt I J pr x)
    (hconst : ∀ s : ℝ, pr (Φ.symm (toLp 2 (s, (Φ x).snd))) = pr x) :
    mfderiv I J pr x (V x) = 0 := by
  have hx : Φ.symm (toLp 2 ((Φ x).fst, (Φ x).snd)) = x := Φ.symm_apply_apply x
  have hline := hasMFDerivAt_splitting_line G hr hnorm Φ hℓ V hVdir (Φ x).snd (Φ x).fst
  rw [hx] at hline
  have h0x : Φ.symm (toLp 2 ((Φ x).fst + 0, (Φ x).snd)) = x := by rw [add_zero, hx]
  have hpr' : MDifferentiableAt I J pr
      ((fun s => Φ.symm (toLp 2 ((Φ x).fst + s, (Φ x).snd))) 0) := by
    simp only [h0x]
    exact hpr
  have hcomp := hpr'.hasMFDerivAt.comp 0 hline
  have hfun : (pr ∘ fun s => Φ.symm (toLp 2 ((Φ x).fst + s, (Φ x).snd))) = fun _ => pr x :=
    funext fun s => hconst _
  rw [hfun] at hcomp
  have h0 := hcomp.mfderiv.symm.trans (hasMFDerivAt_const (pr x) (0 : ℝ)).mfderiv
  have h1 : mfderiv I J pr (Φ.symm (toLp 2 ((Φ x).fst + 0, (Φ x).snd))) (V x) = 0 := by
    have h2 := congrArg (fun L => L (1 : ℝ)) h0
    have h3 : (1 : ℝ →L[ℝ] ℝ).smulRight (V x) (1 : ℝ) = V x := by simp
    change mfderiv I J pr (Φ.symm (toLp 2 ((Φ x).fst + 0, (Φ x).snd)))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V x) (1 : ℝ)) = 0 at h2
    rw [h3] at h2
    exact h2
  have key : ∀ p : N, p = x → mfderiv I J pr p (V x) = 0 → mfderiv I J pr x (V x) = 0 := by
    intro p hp h
    rw [hp] at h
    exact h
  exact key _ h0x h1

end DifferentialGeometry.Geometry.Collapse
