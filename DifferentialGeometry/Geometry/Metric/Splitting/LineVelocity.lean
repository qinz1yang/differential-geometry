module

public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.MinimizingDirections
public import DifferentialGeometry.Geometry.Geodesic.FiniteMetric.Completeness
public import DifferentialGeometry.Geometry.Metric.Splitting.Distance
public import DifferentialGeometry.Geometry.Metric.Splitting.SplittingFrame

public section

set_option autoImplicit false

noncomputable section

open Set Filter Function Metric Bundle WithLp
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

open DifferentialGeometry.Geometry.Metric.Splitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I x)] [IsRiemannianManifold I N]
  [CompleteSpace N] {r : ℕ∞} {W : Type*} [MetricSpace W]

theorem hasMFDerivAt_splitting_line
    (G : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : N → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : N) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (Φ : N ≃ᵢ WithLp 2 (ℝ × W)) {ℓ : ℝ} (hℓ : 0 < ℓ) (V : ∀ x : N, TangentSpace I x)
    (hVdir : ∀ x, G.finiteMinimizingDirectionsTo
      {Φ.symm (toLp 2 ((Φ x).fst + ℓ, (Φ x).snd))} x = {V x})
    (w₀ : W) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ.symm (toLp 2 (t + s, w₀))) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ.symm (toLp 2 (t, w₀))))) := by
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
      rw [infDist_singleton, DifferentialGeometry.Geometry.Metric.Splitting.dist_splitting_shift Φ x hℓ.le]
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
  have hcurve : (fun s => (G.geodesicFlow (⟨x, V x⟩ : TangentBundle I N) s).proj) =
      fun s => Φ.symm (toLp 2 (t + s, w₀)) := funext hγ
  rw [hcurve] at hvel
  exact hvel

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
      rw [infDist_singleton, DifferentialGeometry.Geometry.Metric.Splitting.dist_splitting_shift Φ x hℓ.le]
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


theorem strictMonoOn_comp_splitting_line
    (G : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : N → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : N) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (Φ : N ≃ᵢ WithLp 2 (ℝ × W)) {ℓ : ℝ} (hℓ : 0 < ℓ) (V : ∀ x : N, TangentSpace I x)
    (hVdir : ∀ x, G.finiteMinimizingDirectionsTo
      {Φ.symm (toLp 2 ((Φ x).fst + ℓ, (Φ x).snd))} x = {V x})
    {f : N → ℝ} (w₀ : W) {b : ℝ}
    (hf : ∀ s ∈ Icc (-b) b, MDifferentiableAt I 𝓘(ℝ, ℝ) f (Φ.symm (toLp 2 (s, w₀))))
    (hpos : ∀ s ∈ Icc (-b) b,
      0 < mvfderiv I f (Φ.symm (toLp 2 (s, w₀))) (V (Φ.symm (toLp 2 (s, w₀))))) :
    StrictMonoOn (fun s => f (Φ.symm (toLp 2 (s, w₀)))) (Icc (-b) b) := by
  have hder : ∀ s ∈ Icc (-b) b, HasDerivAt (fun s => f (Φ.symm (toLp 2 (s, w₀))))
      (mvfderiv I f (Φ.symm (toLp 2 (s, w₀))) (V (Φ.symm (toLp 2 (s, w₀))))) s :=
    fun s hs => DifferentialGeometry.Geometry.hasDerivAt_comp_splitting_line G hr hnorm Φ hℓ V hVdir w₀ s (hf s hs)
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun s hs => (hder s hs).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    rw [(hder s (Ioo_subset_Icc_self hs)).deriv]
    exact hpos s (Ioo_subset_Icc_self hs)

end DifferentialGeometry.Geometry
