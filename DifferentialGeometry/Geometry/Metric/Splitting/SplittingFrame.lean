module

public import DifferentialGeometry.Analysis.Calculus.ContDiff.AffineGeodesicHessian
public import DifferentialGeometry.Analysis.Calculus.ContDiff.ConnectionBootstrap
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.SquaredDistanceChart
public import DifferentialGeometry.Geometry.Metric.SplittingCoordinate
public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.SquaredDistanceGeodesic
public import DifferentialGeometry.Geometry.Metric.L2ProductSegment
public import DifferentialGeometry.Geometry.Exponential.FiniteMetric.Segments
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Order.CompletePartialOrder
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
import all DifferentialGeometry.Geometry.Geodesic.Equation.MetricSpray

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Metric WithLp
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.ExactSplitting

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  {r : ℕ∞} {F Y : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MetricSpace Y]

private theorem exists_contDiffOn_inner_fst_chart
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) (v : F) (x₀ : M) :
    ∃ U : Set E, IsOpen U ∧ extChartAt I x₀ x₀ ∈ U ∧ U ⊆ (extChartAt I x₀).target ∧
      ContDiffOn ℝ 2 (fun y => inner ℝ (e ((extChartAt I x₀).symm y)).fst v) U := by
  obtain ⟨U₀, hU₀o, hmem, hsub, hQ⟩ := FiniteSoul.exists_contDiffOn_sq_dist_chart g hr hnorm x₀
  set κ := extChartAt I x₀ with hκ
  set u₀ : F := (e x₀).fst with hu₀
  set y₀ : Y := (e x₀).snd with hy₀
  have hex₀ : toLp 2 (u₀, y₀) = e x₀ := by
    apply (WithLp.equiv 2 _).injective
    rfl
  set aP : ℝ → M := fun s => e.symm (toLp 2 (u₀ + s • v, y₀)) with haP
  set aM : ℝ → M := fun s => e.symm (toLp 2 (u₀ - s • v, y₀)) with haM
  have haP0 : aP 0 = x₀ := by simp [haP, hex₀]
  have haM0 : aM 0 = x₀ := by simp [haM, hex₀]
  have hcP : Continuous aP := e.symm.continuous.comp
    ((WithLp.prod_continuous_toLp 2 F Y).comp
      ((continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const))
  have hcM : Continuous aM := e.symm.continuous.comp
    ((WithLp.prod_continuous_toLp 2 F Y).comp
      ((continuous_const.sub (continuous_id.smul continuous_const)).prodMk continuous_const))
  have hgood : ∀ a : ℝ → M, Continuous a → a 0 = x₀ →
      ∀ᶠ s in 𝓝 (0 : ℝ), a s ∈ κ.source ∧ ((κ x₀, κ (a s)) : E × E) ∈ U₀ := by
    intro a ha ha0
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), a s ∈ κ.source :=
      (ha.tendsto 0).eventually (by rw [ha0]; exact extChartAt_source_mem_nhds x₀)
    have h2 : Tendsto (fun s => ((κ x₀, κ (a s)) : E × E)) (𝓝 0) (𝓝 (κ x₀, κ x₀)) := by
      refine tendsto_const_nhds.prodMk_nhds ?_
      have hκc : ContinuousAt κ (a 0) := by rw [ha0]; exact continuousAt_extChartAt x₀
      have := hκc.tendsto.comp (ha.tendsto 0)
      rwa [ha0] at this
    exact h1.and (h2.eventually (hU₀o.mem_nhds hmem))
  obtain ⟨s, ⟨⟨hPs, hPU⟩, hMs, hMU⟩, hs0⟩ :=
    (((hgood aP hcP haP0).and (hgood aM hcM haM0)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ) (a := 0)) |>.exists
  have hs : s ≠ 0 := hs0
  set Q : E × E → ℝ := fun z => dist (κ.symm z.1) (κ.symm z.2) ^ 2 with hQdef
  set U : Set E := {y | ((y, κ (aP s)) : E × E) ∈ U₀} ∩ {y | ((y, κ (aM s)) : E × E) ∈ U₀}
    with hUdef
  have hUo : IsOpen U :=
    (hU₀o.preimage (continuous_id.prodMk continuous_const)).inter
      (hU₀o.preimage (continuous_id.prodMk continuous_const))
  refine ⟨U, hUo, ⟨hPU, hMU⟩, fun y hy => (hsub hy.1).1, ?_⟩
  have hQP : ContDiffOn ℝ 2 (fun y => Q (y, κ (aP s))) U :=
    hQ.comp (contDiffOn_id.prodMk contDiffOn_const) (fun y hy => hy.1)
  have hQM : ContDiffOn ℝ 2 (fun y => Q (y, κ (aM s))) U :=
    hQ.comp (contDiffOn_id.prodMk contDiffOn_const) (fun y hy => hy.2)
  have hrhs : ContDiffOn ℝ 2
      (fun y => inner ℝ u₀ v + (Q (y, κ (aM s)) - Q (y, κ (aP s))) / (4 * s)) U :=
    contDiffOn_const.add ((hQM.sub hQP).div_const _)
  refine hrhs.congr fun y _ => ?_
  have hid := DifferentialGeometry.MetricGeometry.inner_fst_sub_eq_sq_dist_sub e (κ.symm y) u₀ y₀ v hs
  rw [inner_sub_left] at hid
  have hP : κ.symm (κ (aP s)) = aP s := κ.left_inv hPs
  have hM : κ.symm (κ (aM s)) = aM s := κ.left_inv hMs
  simp only [hQdef, hP, hM]
  change inner ℝ (e (κ.symm y)).fst v =
    inner ℝ u₀ v + (dist (κ.symm y) (aM s) ^ 2 - dist (κ.symm y) (aP s) ^ 2) / (4 * s)
  rw [← hid]
  ring

private theorem contMDiff_inner_fst
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) (v : F) :
    ContMDiff I 𝓘(ℝ, ℝ) 2 (fun x => inner ℝ (e x).fst v) := by
  intro x₀
  obtain ⟨U, hUo, hx₀U, -, hU⟩ := exists_contDiffOn_inner_fst_chart g hr hnorm e v x₀
  have h1 : ContMDiffAt I 𝓘(ℝ, ℝ) 2
      ((fun y => inner ℝ (e ((extChartAt I x₀).symm y)).fst v) ∘ extChartAt I x₀) x₀ :=
    ((hU.contDiffAt (hUo.mem_nhds hx₀U)).contMDiffAt).comp x₀ (contMDiffAt_extChartAt)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) x₀] with x hx
  simp only [Function.comp_apply, (extChartAt I x₀).left_inv hx]


end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]
  {r : ℕ∞} {F Y : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MetricSpace Y]

private local instance splittingDualEquiv : DifferentialGeometry.ContinuousDualEquiv E :=
  IsCoercive.continuousDualEquivOfFiniteDimensional

private theorem exists_affine_inner_fst_geodesicFlow
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) (v : F) (P : TangentBundle I M)
    (hP : g.inner P.proj P.snd P.snd = 1) (t₀ : ℝ) :
    ∃ a b : ℝ, ∀ᶠ s in 𝓝 t₀, inner ℝ (e (g.geodesicFlow P s).proj).fst v = a + b * s := by
  obtain ⟨ε, hε, hiso⟩ := FiniteComparison.isometric_proj_geodesicFlow_near g hr hnorm P hP t₀
  set c : ℝ → WithLp 2 (F × Y) := fun s => e (g.geodesicFlow P s).proj with hc
  have hseg : ∀ s ∈ Icc (t₀ - ε) (t₀ + ε), ∀ s' ∈ Icc (t₀ - ε) (t₀ + ε),
      dist (c s) (c s') = 1 * |s - s'| := by
    intro s hs s' hs'
    simp only [hc, e.dist_eq, one_mul]
    exact hiso s hs s' hs'
  have hab : t₀ - ε < t₀ + ε := by linarith
  set B : ℝ := inner ℝ ((c (t₀ + ε)).fst - (c (t₀ - ε)).fst) v / ((t₀ + ε) - (t₀ - ε)) with hB
  refine ⟨inner ℝ (c (t₀ - ε)).fst v - (t₀ - ε) * B, B, ?_⟩
  filter_upwards [Icc_mem_nhds (by linarith : t₀ - ε < t₀) (by linarith : t₀ < t₀ + ε)] with s hs
  have h := DifferentialGeometry.MetricGeometry.fst_eq_affine_of_dist_eq_mul hab hseg hs
  change inner ℝ (c s).fst v = _
  rw [h, inner_add_left, real_inner_smul_left, hB]
  have hne : (t₀ + ε) - (t₀ - ε) ≠ 0 := by linarith
  field_simp
  ring

private theorem fderiv_fderiv_inner_fst_chart_apply_self_of_unit
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) (v : F) (x₀ : M) {y : E} (hy : y ∈ (extChartAt I x₀).target)
    {w : E} (hw : g.inner ((extChartAt I x₀).symm y)
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y w)
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y w) = 1) :
    fderiv ℝ (fderiv ℝ (fun y => inner ℝ (e ((extChartAt I x₀).symm y)).fst v)) y w w =
      fderiv ℝ (fun y => inner ℝ (e ((extChartAt I x₀).symm y)).fst v) y
        (MetricKoszul.raisedKoszulOp (g.chartInner x₀ y) (fderiv ℝ (g.chartInner x₀) y) w w) := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  let κ := extChartAt I x₀
  let f : E → ℝ := fun y => inner ℝ (e (κ.symm y)).fst v
  let G := g.chartInner x₀
  let x : M := κ.symm y
  have hxs : x ∈ κ.source := κ.map_target hy
  have hxc : x ∈ (chartAt H x₀).source := by
    simpa only [κ, extChartAt_source] using hxs
  have hκx : κ x = y := κ.right_inv hy
  let w' : TangentSpace I x := mfderiv 𝓘(ℝ, E) I κ.symm y w
  let P : TangentBundle I M := ⟨x, w'⟩
  let q : TangentBundle I M := ⟨x₀, 0⟩
  let Z : ℝ → E × E := fun s => extChartAt I.tangent q (g.geodesicFlow P s)
  have hD : ∀ s : ℝ, (P, s) ∈ g.geodesicFlowDomain := by
    rw [g.geodesicFlowDomain_eq_univ hr hnorm]
    exact fun _ => mem_univ _
  have hcomp : (mfderiv I 𝓘(ℝ, E) κ x).comp (mfderiv 𝓘(ℝ, E) I κ.symm y) =
      ContinuousLinearMap.id ℝ E := by
    have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := I) (x := x₀) hy
    rw [I.range_eq_univ, mfderivWithin_univ] at h
    exact h
  have hZ0 : Z 0 = (y, w) := by
    simp only [Z, g.geodesicFlow_zero hr1]
    rw [Bundle.ContMDiffRiemannianMetric.extChartAt_tangent_mk x₀ hxc w', hκx]
    congr 1
    exact congrArg (fun L : E →L[ℝ] E => L w) hcomp
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), (g.geodesicFlow P s).proj ∈ (chartAt H x₀).source := by
    have hcont := (g.hasMFDerivAt_geodesicFlow_proj hr1 (hD 0)).continuousAt
    have h0 : (g.geodesicFlow P 0).proj = x := by rw [g.geodesicFlow_zero hr1]
    exact hcont.preimage_mem_nhds (by rw [h0]; exact (chartAt H x₀).open_source.mem_nhds hxc)
  have hderZ : ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt Z (MetricKoszul.metricSpray G (Z s)) s := by
    filter_upwards [hev] with s hs
    exact g.hasDerivAt_geodesicFlow_chart hr1 (hD s) q hs
  have hc : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s => (Z s).1) (Z s).2 s := by
    filter_upwards [hderZ] with s hs
    exact (hasFDerivAt_fst (p := Z s)).comp_hasDerivAt s hs
  have hv : HasDerivAt (fun s => (Z s).2)
      (-MetricKoszul.raisedKoszulOp (G y) (fderiv ℝ G y) (Z 0).2 (Z 0).2) 0 := by
    have h := (hasFDerivAt_snd (p := Z 0)).comp_hasDerivAt (0 : ℝ) hderZ.self_of_nhds
    have h1 : (Z 0).1 = y := by rw [hZ0]
    simp only [MetricKoszul.metricSpray, h1] at h
    exact h
  have hfC2 : ContDiffAt ℝ 2 f (Z 0).1 := by
    rw [hZ0]
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 f y :=
      (contMDiff_inner_fst g hr hnorm e v x).comp y
        ((contMDiffOn_extChartAt_symm (n := 2) x₀).contMDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds hy))
    exact h1.contDiffAt
  obtain ⟨a, b, hab⟩ := exists_affine_inner_fst_geodesicFlow g hr hnorm e v P hw 0
  have haff : ∀ᶠ s in 𝓝 (0 : ℝ), f (Z s).1 = a + b * s := by
    filter_upwards [hab, hev] with s hs hsc
    have hsrc : (g.geodesicFlow P s).proj ∈ κ.source := by
      simpa only [κ, extChartAt_source] using hsc
    have h1 : (Z s).1 = κ (g.geodesicFlow P s).proj :=
      TangentBundle.extChartAt_tangent_apply_fst q
    simp only [f, h1, κ.left_inv hsrc]
    exact hs
  have hK3 := DifferentialGeometry.Analysis.fderiv_fderiv_apply_self_eq_of_comp_affine
    (Γ := MetricKoszul.raisedKoszulOp (G y) (fderiv ℝ G y)) hfC2 hc hv haff
  rw [hZ0] at hK3
  exact hK3

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem mfderiv_extChartAt_symm_injective (x₀ : M) {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    Function.Injective (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y) := by
  intro a b hab
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := I) (x := x₀) hy
  rw [I.range_eq_univ, mfderivWithin_univ] at h
  have ha : mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) ((extChartAt I x₀).symm y)
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y a) = a := DFunLike.congr_fun h a
  have hb : mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) ((extChartAt I x₀).symm y)
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y b) = b := DFunLike.congr_fun h b
  rw [← ha, ← hb, hab]

private theorem fderiv_fderiv_inner_fst_chart_apply_self
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) (v : F) (x₀ : M) {y : E} (hy : y ∈ (extChartAt I x₀).target)
    (w : E) :
    fderiv ℝ (fderiv ℝ (fun y => inner ℝ (e ((extChartAt I x₀).symm y)).fst v)) y w w =
      fderiv ℝ (fun y => inner ℝ (e ((extChartAt I x₀).symm y)).fst v) y
        (MetricKoszul.raisedKoszulOp (g.chartInner x₀ y) (fderiv ℝ (g.chartInner x₀) y) w w) := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  have hinj := mfderiv_extChartAt_symm_injective (I := I) x₀ hy
  have hAw : mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y w ≠ 0 := by
    intro h
    apply hw0
    apply hinj
    rw [h]
    exact (map_zero (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y)).symm
  set lam : ℝ := g.inner ((extChartAt I x₀).symm y)
    (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y w)
    (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y w) with hlam
  have hlam0 : 0 < lam := g.pos _ _ hAw
  set μ : ℝ := (Real.sqrt lam)⁻¹ with hμ
  have hμ0 : μ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hlam0).ne'
  have hsm : mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y (μ • w) =
      μ • mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y w :=
    map_smul (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y) μ w
  have hunit : g.inner ((extChartAt I x₀).symm y)
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y (μ • w))
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y (μ • w)) = 1 := by
    rw [hsm, Bundle.ContMDiffRiemannianMetric.inner_smul_self_smul, ← hlam, hμ, inv_pow,
      Real.sq_sqrt hlam0.le, inv_mul_cancel₀ hlam0.ne']
  have h := fderiv_fderiv_inner_fst_chart_apply_self_of_unit g hr hnorm e v x₀ hy hunit
  simp only [map_smul, smul_apply, smul_eq_mul] at h
  have hμ2 : μ * μ ≠ 0 := mul_ne_zero hμ0 hμ0
  apply mul_left_cancel₀ hμ2
  linarith

private theorem contDiffOn_inner_fst_chart
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) (v : F) (x₀ : M) :
    ContDiffOn ℝ ((r : ℕ∞ω) + 2) (fun y => inner ℝ (e ((extChartAt I x₀).symm y)).fst v)
      (extChartAt I x₀).target := by
  set κ := extChartAt I x₀ with hκ
  set f : E → ℝ := fun y => inner ℝ (e (κ.symm y)).fst v with hf
  set G := g.chartInner x₀ with hG
  have hU : IsOpen κ.target := isOpen_extChartAt_target x₀
  have hfC2 : ContDiffOn ℝ 2 f κ.target := by
    intro y hy
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 f y :=
      (contMDiff_inner_fst g hr hnorm e v (κ.symm y)).comp y
        ((contMDiffOn_extChartAt_symm (n := 2) x₀).contMDiffAt (hU.mem_nhds hy))
    exact h1.contDiffAt.contDiffWithinAt
  have hGC : ContDiffOn ℝ ((r : ℕ∞ω) + 1) G κ.target := by
    have hrs : (r : ℕ∞ω) + 1 + 1 ≤ ∞ := by exact_mod_cast le_top
    exact g.contDiffOn_pullback_inner (r := (r : ℕ∞ω) + 1) (s := ∞) le_rfl hrs hU
      (contMDiffOn_extChartAt_symm x₀)
  have hΓ : ContDiffOn ℝ (r : ℕ∞ω)
      (fun y => MetricKoszul.raisedKoszulOp (G y) (fderiv ℝ G y)) κ.target :=
    MetricKoszul.raisedOp_contDiffOn_succ hU hGC
      (fun y hy => g.isCoercive_chartInner x₀ hy)
  have hA := DifferentialGeometry.Analysis.contDiffOn_symmBilin hΓ
  have hB : ContDiffOn ℝ (r : ℕ∞ω) (fun _ : ℝ => (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) univ :=
    contDiffOn_const
  refine DifferentialGeometry.Analysis.contDiffOn_of_fderiv_fderiv_eq_enat hU hfC2
    (mapsTo_univ _ _) hA hB ?_
  intro y hy w₁ w₂
  have hfy : ContDiffAt ℝ 2 f y := (hfC2 y hy).contDiffAt (hU.mem_nhds hy)
  have h := DifferentialGeometry.Analysis.fderiv_fderiv_eq_of_apply_self hfy
    (MetricKoszul.raisedKoszulOp (G y) (fderiv ℝ G y))
    (fun w => fderiv_fderiv_inner_fst_chart_apply_self g hr hnorm e v x₀ hy w) w₁ w₂
  rw [h]
  simp

private theorem contMDiff_inner_splitting_fst
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) (v : F) :
    ContMDiff I 𝓘(ℝ, ℝ) ((r : ℕ∞ω) + 2) (fun x => inner ℝ (e x).fst v) := by
  intro x₀
  have hU := contDiffOn_inner_fst_chart g hr hnorm e v x₀
  have h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ((r : ℕ∞ω) + 2)
      ((fun y => inner ℝ (e ((extChartAt I x₀).symm y)).fst v) ∘ extChartAt I x₀) x₀ :=
    ((hU.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds
      (mem_extChartAt_target x₀))).contMDiffAt).comp x₀ (contMDiffAt_extChartAt)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) x₀] with x hx
  simp only [Function.comp_apply, (extChartAt I x₀).left_inv hx]

private theorem contMDiff_splitting_fst [FiniteDimensional ℝ F]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) :
    ContMDiff I 𝓘(ℝ, F) ((r : ℕ∞ω) + 2) (fun x => (e x).fst) := by
  set b := stdOrthonormalBasis ℝ F with hb
  have hsum : (fun x => (e x).fst) = fun x => ∑ i, inner ℝ (e x).fst (b i) • b i := by
    funext x
    conv_lhs => rw [← b.sum_repr' (e x).fst]
    simp only [real_inner_comm]
  rw [hsum]
  exact contMDiff_finsetSum fun i _ =>
    (contMDiff_inner_splitting_fst g hr hnorm e (b i)).smul contMDiff_const


end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]
  {r : ℕ∞} {F Y : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MetricSpace Y]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] in
private theorem splitting_line_zero (e : M ≃ᵢ WithLp 2 (F × Y)) (x : M) (u : F) :
    e.symm (toLp 2 ((e x).fst + (0 : ℝ) • u, (e x).snd)) = x := by
  have h : toLp 2 ((e x).fst, (e x).snd) = e x := by
    apply (WithLp.equiv 2 _).injective
    rfl
  rw [zero_smul, add_zero, h, e.symm_apply_apply]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] in
private theorem dist_splitting_line (e : M ≃ᵢ WithLp 2 (F × Y)) (x : M) {u : F} (hu : ‖u‖ = 1)
    (s s' : ℝ) :
    dist (e.symm (toLp 2 ((e x).fst + s • u, (e x).snd)))
      (e.symm (toLp 2 ((e x).fst + s' • u, (e x).snd))) = |s - s'| := by
  rw [e.symm.dist_eq]
  have h := (WithLp.isometry_prodMk_right (E := F) (e x).snd).dist_eq
    ((e x).fst + s • u) ((e x).fst + s' • u)
  rw [h, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hu, mul_one,
    Real.norm_eq_abs]

omit [CompleteSpace M] in
private theorem exists_unit_line_expMap [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) (x : M) {u : F} (hu : ‖u‖ = 1) (L : ℝ) :
    ∃ w : E, g.inner x w w = 1 ∧ ∀ s ∈ Icc 0 L,
      g.expMap (⟨x, s • w⟩ : TangentBundle I M) =
        e.symm (toLp 2 ((e x).fst + s • u, (e x).snd)) := by
  set c : ℝ → M := fun s => e.symm (toLp 2 ((e x).fst + s • u, (e x).snd)) with hc
  have hseg : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (c s) (c t) = |s - t| :=
    fun s _ t _ => dist_splitting_line e x hu s t
  obtain ⟨w, hw, hexp⟩ := g.exists_expMap_eq_of_segment hr hnorm hseg
  have hc0 : c 0 = x := splitting_line_zero e x u
  refine ⟨w, ?_, fun s hs => ?_⟩
  · rw [← hc0]; exact hw
  · have h := (hexp s hs).2
    rw [hc0] at h
    exact h.symm

private theorem mvfderiv_splitting_fst_of_line [FiniteDimensional ℝ F]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) (x : M) {u : F} {L : ℝ} (hL : 0 < L) {w : E}
    (hw : ∀ s ∈ Icc 0 L, g.expMap (⟨x, s • w⟩ : TangentBundle I M) =
      e.symm (toLp 2 ((e x).fst + s • u, (e x).snd))) :
    mvfderiv I (fun x => (e x).fst) x w = u := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : ∀ s : ℝ, ((⟨x, w⟩ : TangentBundle I M), s) ∈ g.geodesicFlowDomain := by
    rw [g.geodesicFlowDomain_eq_univ hr hnorm]
    exact fun _ => mem_univ _
  have hγ := g.hasMFDerivAt_geodesicFlow_proj hr1 (hD 0)
  rw [g.geodesicFlow_zero hr1] at hγ
  have h0 : (g.geodesicFlow (⟨x, w⟩ : TangentBundle I M) 0).proj = x := by
    rw [g.geodesicFlow_zero hr1]
  have htd : MDifferentiableAt I 𝓘(ℝ, F) (fun x => (e x).fst)
      (g.geodesicFlow (⟨x, w⟩ : TangentBundle I M) 0).proj := by
    rw [h0]
    exact ((contMDiff_splitting_fst g hr hnorm e) x).mdifferentiableAt (by simp)
  have hder0 := TauCeti.Manifold.hasDerivAt_comp_curve htd hγ
  have hder : HasDerivAt ((fun x => (e x).fst) ∘
      (fun s => (g.geodesicFlow (⟨x, w⟩ : TangentBundle I M) s).proj))
      (mvfderiv I (fun x => (e x).fst) x w) 0 := by
    rw [h0] at hder0
    exact hder0
  have heq : ∀ s ∈ Icc 0 L, ((fun x => (e x).fst) ∘
      (fun s => (g.geodesicFlow (⟨x, w⟩ : TangentBundle I M) s).proj)) s =
        (e x).fst + s • u := by
    intro s hs
    have h1 := (g.expMap_smul_eq_proj_geodesicFlow hr1 x w s (hD s)).symm
    simp only [Function.comp_apply]
    rw [h1]
    erw [hw s hs, e.apply_symm_apply]
    rfl
  have hwithin : HasDerivWithinAt ((fun x => (e x).fst) ∘
      (fun s => (g.geodesicFlow (⟨x, w⟩ : TangentBundle I M) s).proj)) u (Ici 0) 0 := by
    have h1 : HasDerivWithinAt (fun s : ℝ => (e x).fst + s • u) u (Ici 0) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (e x).fst).hasDerivWithinAt
        (s := Ici 0)
      simpa using this
    refine h1.congr_of_eventuallyEq ?_ (heq 0 ⟨le_rfl, hL.le⟩)
    filter_upwards [Ico_mem_nhdsGE hL] with s hs using heq s ⟨hs.1, hs.2.le⟩
  exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ hder.hasDerivWithinAt hwithin

end

section


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]
  {r : ℕ∞} {F Y : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MetricSpace Y]

theorem norm_mvfderiv_splitting_fst_le
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) (x : M) (w : E) :
    ‖mvfderiv I (fun x => (e x).fst) x w‖ ≤ Real.sqrt (g.inner x w w) := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : ∀ s : ℝ, ((⟨x, w⟩ : TangentBundle I M), s) ∈ g.geodesicFlowDomain := by
    rw [g.geodesicFlowDomain_eq_univ hr hnorm]
    exact fun _ => mem_univ _
  have hγ := g.hasMFDerivAt_geodesicFlow_proj hr1 (hD 0)
  rw [g.geodesicFlow_zero hr1] at hγ
  have h0 : (g.geodesicFlow (⟨x, w⟩ : TangentBundle I M) 0).proj = x := by
    rw [g.geodesicFlow_zero hr1]
  have htd : MDifferentiableAt I 𝓘(ℝ, F) (fun x => (e x).fst)
      (g.geodesicFlow (⟨x, w⟩ : TangentBundle I M) 0).proj := by
    rw [h0]
    exact ((contMDiff_splitting_fst g hr hnorm e) x).mdifferentiableAt (by simp)
  have hder0 := TauCeti.Manifold.hasDerivAt_comp_curve htd hγ
  have hder : HasDerivAt ((fun x => (e x).fst) ∘
      (fun s => (g.geodesicFlow (⟨x, w⟩ : TangentBundle I M) s).proj))
      (mvfderiv I (fun x => (e x).fst) x w) 0 := by
    rw [h0] at hder0
    exact hder0
  have hsq : 0 ≤ Real.sqrt (g.inner x w w) := Real.sqrt_nonneg _
  have hlip : LipschitzWith (Real.toNNReal (Real.sqrt (g.inner x w w)))
      ((fun x => (e x).fst) ∘
        (fun s => (g.geodesicFlow (⟨x, w⟩ : TangentBundle I M) s).proj)) := by
    apply LipschitzWith.of_dist_le_mul
    intro s s'
    simp only [Function.comp_apply]
    calc dist (e (g.geodesicFlow (⟨x, w⟩ : TangentBundle I M) s).proj).fst
          (e (g.geodesicFlow (⟨x, w⟩ : TangentBundle I M) s').proj).fst
        ≤ dist (e (g.geodesicFlow (⟨x, w⟩ : TangentBundle I M) s).proj)
            (e (g.geodesicFlow (⟨x, w⟩ : TangentBundle I M) s').proj) :=
          WithLp.dist_fst_le _ _
      _ = dist (g.geodesicFlow (⟨x, w⟩ : TangentBundle I M) s).proj
            (g.geodesicFlow (⟨x, w⟩ : TangentBundle I M) s').proj := e.dist_eq _ _
      _ ≤ Real.sqrt (g.inner x w w) * |s' - s| :=
          g.dist_proj_geodesicFlow_le hr1 hnorm (fun τ _ => hD τ)
      _ = (Real.toNNReal (Real.sqrt (g.inner x w w)) : ℝ) * dist s s' := by
          rw [Real.coe_toNNReal _ hsq, Real.dist_eq, abs_sub_comm]
  have h := hder.le_of_lipschitz hlip
  rwa [Real.coe_toNNReal _ hsq] at h

theorem eq_of_mvfderiv_splitting_fst_eq
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) (x : M) {w₁ w₂ : E} {u : F} (hu : ‖u‖ = 1)
    (h₁ : g.inner x w₁ w₁ = 1) (h₂ : g.inner x w₂ w₂ = 1)
    (hd₁ : mvfderiv I (fun x => (e x).fst) x w₁ = u)
    (hd₂ : mvfderiv I (fun x => (e x).fst) x w₂ = u) : w₁ = w₂ := by
  set W₁ : TangentSpace I x := w₁
  set W₂ : TangentSpace I x := w₂
  have hsum : mvfderiv I (fun x => (e x).fst) x (W₁ + W₂) = (2 : ℝ) • u := by
    rw [map_add]
    change mvfderiv I (fun x => (e x).fst) x w₁ + mvfderiv I (fun x => (e x).fst) x w₂ = _
    rw [hd₁, hd₂, two_smul]
  have hle := norm_mvfderiv_splitting_fst_le g hr hnorm e x (W₁ + W₂)
  rw [hsum, norm_smul, hu, Real.norm_two, mul_one] at hle
  have hsymm : g.inner x W₂ W₁ = g.inner x W₁ W₂ := g.symm x W₂ W₁
  have hexp : g.inner x (W₁ + W₂) (W₁ + W₂) = 2 + 2 * g.inner x W₁ W₂ := by
    simp only [map_add, add_apply]
    change g.inner x w₁ w₁ + g.inner x W₂ W₁ + (g.inner x W₁ W₂ + g.inner x w₂ w₂) = _
    rw [h₁, h₂, hsymm]
    ring
  have h0 : 0 ≤ g.inner x (W₁ + W₂) (W₁ + W₂) := g.inner_self_nonneg' x _
  have h4 : 4 ≤ g.inner x (W₁ + W₂) (W₁ + W₂) := by
    have h1 := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 2) hle
    rw [Real.mul_self_sqrt h0] at h1
    linarith
  have hdiff : g.inner x (W₁ - W₂) (W₁ - W₂) = 2 - 2 * g.inner x W₁ W₂ := by
    simp only [map_sub, sub_apply]
    change g.inner x w₁ w₁ - g.inner x W₂ W₁ - (g.inner x W₁ W₂ - g.inner x w₂ w₂) = _
    rw [h₁, h₂, hsymm]
    ring
  by_contra hne
  have hne' : W₁ - W₂ ≠ 0 := sub_ne_zero.mpr hne
  have hpos := g.pos x (W₁ - W₂) hne'
  rw [hexp] at h4
  linarith

theorem exists_unit_line_expMap_forall [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) (x : M) {u : F} (hu : ‖u‖ = 1) :
    ∃ w : E, g.inner x w w = 1 ∧ mvfderiv I (fun x => (e x).fst) x w = u ∧ ∀ s : ℝ, 0 ≤ s →
      g.expMap (⟨x, s • w⟩ : TangentBundle I M) =
        e.symm (toLp 2 ((e x).fst + s • u, (e x).snd)) := by
  obtain ⟨w, hw1, hw⟩ := exists_unit_line_expMap g hr hnorm e x hu 1
  have hdw := mvfderiv_splitting_fst_of_line g hr hnorm e x one_pos hw
  refine ⟨w, hw1, hdw, fun s hs => ?_⟩
  obtain ⟨w', hw'1, hw'⟩ := exists_unit_line_expMap g hr hnorm e x hu (s + 1)
  have hdw' := mvfderiv_splitting_fst_of_line g hr hnorm e x (by linarith) hw'
  have heq : w' = w := eq_of_mvfderiv_splitting_fst_eq g hr hnorm e x hu hw'1 hw1 hdw' hdw
  rw [← heq]
  exact hw' s ⟨hs, by linarith⟩

end

end DifferentialGeometry.Geometry.ExactSplitting
