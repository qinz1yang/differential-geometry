module

public import DifferentialGeometry.Geometry.Metric.Splitting.Distance
public import DifferentialGeometry.Geometry.Metric.Splitting.SplittingFrame
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SlimGraph
public import DifferentialGeometry.Analysis.Real.InterpolationBounds
public import DifferentialGeometry.Analysis.Calculus.Inverse.MonotoneRoot
public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.MinimizingDirections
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

theorem hasDerivAt_comp_splitting_line
    (G : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : N → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : N) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (Φ : N ≃ᵢ WithLp 2 (ℝ × W)) {ℓ : ℝ} (hℓ : 0 < ℓ) (V : ∀ x : N, TangentSpace I x)
    (hVdir : ∀ x, G.finiteMinimizingDirectionsTo
      {Φ.symm (toLp 2 ((Φ x).fst + ℓ, (Φ x).snd))} x = {V x})
    {f : N → ℝ} (w₀ : W) (t : ℝ)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (Φ.symm (toLp 2 (t, w₀)))) :
    HasDerivAt (fun s => f (Φ.symm (toLp 2 (s, w₀))))
      (mvfderiv I f (Φ.symm (toLp 2 (t, w₀))) (V (Φ.symm (toLp 2 (t, w₀))))) t := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  set x : N := Φ.symm (toLp 2 (t, w₀)) with hx
  have hΦx : Φ x = toLp 2 (t, w₀) := Φ.apply_symm_apply _
  have hfst : (Φ x).fst = t := by rw [hΦx]; rfl
  have hsnd : (Φ x).snd = w₀ := by rw [hΦx]; rfl
  obtain ⟨w, hw1, hdw, hline⟩ := exists_unit_line_expMap_forall G hr hnorm Φ x
    (u := (1 : ℝ)) (by simp)
  have hwV : w = V x := by
    have hmem : (w : TangentSpace I x) ∈ G.finiteMinimizingDirectionsTo
        {Φ.symm (toLp 2 ((Φ x).fst + ℓ, (Φ x).snd))} x := by
      refine ⟨hw1, ?_⟩
      rw [infDist_singleton, dist_splitting_shift Φ x hℓ.le]
      erw [hline ℓ hℓ.le]
      rw [smul_eq_mul, mul_one]
      exact mem_singleton _
    rw [hVdir x] at hmem
    exact hmem
  obtain ⟨w', hw'1, hdw', hline'⟩ := exists_unit_line_expMap_forall G hr hnorm Φ x
    (u := (-1 : ℝ)) (by simp)
  have hw'V : w' = -w := by
    refine eq_of_mvfderiv_splitting_fst_eq G hr hnorm Φ x (u := (-1 : ℝ)) (by simp) hw'1 ?_ hdw' ?_
    · set W' : TangentSpace I x := w
      change G.inner x (-W') (-W') = 1
      simp only [map_neg, neg_apply, neg_neg]
      exact hw1
    · have hneg := (mvfderiv I (fun x => (Φ x).fst) x).map_neg (w : TangentSpace I x)
      erw [hneg, hdw]
  have hD : ∀ s : ℝ, ((⟨x, V x⟩ : TangentBundle I N), s) ∈ G.geodesicFlowDomain := by
    rw [G.geodesicFlowDomain_eq_univ hr hnorm]
    exact fun _ => mem_univ _
  have hγ : ∀ s : ℝ, (G.geodesicFlow (⟨x, V x⟩ : TangentBundle I N) s).proj =
      Φ.symm (toLp 2 (t + s, w₀)) := by
    intro s
    rw [← G.expMap_smul_eq_proj_geodesicFlow hr1 x (V x) s (hD s)]
    rcases le_total 0 s with hs | hs
    · rw [← hwV]
      erw [hline s hs]
      rw [hfst, hsnd, smul_eq_mul, mul_one]
    · set W'' : TangentSpace I x := w' with hW''
      have hw'V' : W'' = -(V x) := by
        rw [← hwV]
        exact hw'V
      have hsv : s • V x = (-s) • W'' := by
        rw [hw'V']
        simp only [smul_neg, neg_smul, neg_neg]
      rw [hsv]
      erw [hline' (-s) (by linarith)]
      rw [hfst, hsnd, smul_eq_mul, mul_neg, mul_one, neg_neg]
  have hvel := G.hasMFDerivAt_geodesicFlow_proj hr1 (hD 0)
  rw [G.geodesicFlow_zero hr1] at hvel
  have h0 : (G.geodesicFlow (⟨x, V x⟩ : TangentBundle I N) 0).proj = x := by
    rw [G.geodesicFlow_zero hr1]
  have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f
      (G.geodesicFlow (⟨x, V x⟩ : TangentBundle I N) 0).proj := by
    rw [h0]; exact hf
  have hder0 := TauCeti.Manifold.hasDerivAt_comp_curve hfd hvel
  rw [h0] at hder0
  have hcomp : (f ∘ fun s => (G.geodesicFlow (⟨x, V x⟩ : TangentBundle I N) s).proj) =
      fun s => f (Φ.symm (toLp 2 (s + t, w₀))) := by
    funext s
    simp only [Function.comp_apply, hγ s, add_comm t s]
  rw [hcomp] at hder0
  have hder0' : HasDerivAt (fun s => f (Φ.symm (toLp 2 (s + t, w₀))))
      (mvfderiv I f x (V x)) (t + -t) := by
    rw [add_neg_cancel]
    exact hder0
  have h := hder0'.comp_add_const t (-t)
  simp only [neg_add_cancel_right] at h
  exact h

end DifferentialGeometry.Geometry.Collapse
