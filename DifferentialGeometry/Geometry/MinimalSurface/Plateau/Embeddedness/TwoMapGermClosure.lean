import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import DifferentialGeometry.Analysis.Calculus.Inverse.TwoMapCommonProjection
import DifferentialGeometry.Analysis.Complex.CauchyTransform.BoundedFixedPoint
import DifferentialGeometry.Analysis.Complex.CauchyTransform.BoundedWeakEquation
import DifferentialGeometry.Analysis.Complex.FirstOrderSystems.BoundedCoefficient
import DifferentialGeometry.Analysis.Complex.FirstOrderSystems.WeakGaugeApproximation
import DifferentialGeometry.Analysis.Complex.WeakHolomorphic.Continuous
import DifferentialGeometry.Analysis.Elliptic.Planar.FirstOrderReduction
import DifferentialGeometry.Analysis.Elliptic.Planar.IsothermalPrincipal
import DifferentialGeometry.Geometry.HarmonicMap.ComplexGradientZero
import DifferentialGeometry.Geometry.HarmonicMap.TwoMapMinimalGraphDifference
import DifferentialGeometry.Analysis.Calculus.Inverse.ImageGermRange
import DifferentialGeometry.Analysis.Complex.FirstOrderSystems.UniqueContinuation

set_option autoImplicit false
noncomputable section

open Set Filter Metric MeasureTheory Manifold Bundle DifferentialGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open DifferentialGeometry.Tensor.Coordinates
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

private theorem pair_eq_zero_on_half_ball_of_dbar_bound
    (a : ℂ) (R C : ℝ) (hR : 0 < R) (hC : 0 ≤ C) (hk : 4 * R * C < 1 / 2)
    (Z : ℂ → ℂ × ℂ) (hZ : ContDiffOn ℝ 1 Z (ball a R))
    (hbound : ∀ z ∈ ball a R, ‖complexDbar Z z‖ ≤ C * ‖Z z‖)
    {b : ℂ} (hb : b ∈ ball a (R / 2)) (hzero : Z =ᶠ[𝓝 b] 0) :
    EqOn Z 0 (ball a (R / 2)) := by
  have hk' : 4 * R * C < 1 / 2 := hk
  clear hk'
  let S : Set ℂ := {x | x ∈ ball a (R / 2) ∧ Z =ᶠ[𝓝 x] 0}
  have hSopen : IsOpen S := isOpen_ball.inter isOpen_setOfPred_eventually_nhds
  have hSsub : S ⊆ interior (Z ⁻¹' ({0} : Set (ℂ × ℂ))) := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hx.2] with y hy
    simpa only [Pi.zero_apply, mem_preimage, mem_singleton_iff] using hy
  have hclosure : closure S ∩ ball a (R / 2) ⊆ S := by
    intro x hx
    have hxacc : x ∈ closure (interior (Z ⁻¹' ({0} : Set (ℂ × ℂ)))) :=
      closure_mono hSsub hx.1
    have hxR : x ∈ ball a R :=
      ball_subset_ball (by linarith : R / 2 ≤ R) hx.2
    have hxz : Z =ᶠ[𝓝 x] 0 :=
      eventually_eq_zero_of_norm_complexDbar_le_mul_norm isOpen_ball hZ hC hbound hxR hxacc
    exact ⟨hx.2, hxz⟩
  have hbS : b ∈ S := ⟨hb, hzero⟩
  have hS : ball a (R / 2) ⊆ S :=
    (convex_ball a (R / 2)).isPreconnected.subset_of_closure_inter_subset hSopen
      ⟨b, hb, hbS⟩ hclosure
  intro z hz
  simpa only [Pi.zero_apply] using (hS hz).2.self_of_nhds

private theorem scalar_zero_germ_of_closure_interior_zero
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {v : ℂ → ℝ} {B : ℂ → ℂ} {q : ℂ → ℝ}
    (hv : ContDiffOn ℝ ∞ v Ω) (hB : ContDiffOn ℝ ∞ B Ω)
    (hq : ContDiffOn ℝ ∞ q Ω)
    (hpde : ∀ z ∈ Ω,
      Laplacian.laplacian v z + fderiv ℝ v z (B z) + q z * v z = 0)
    {a : ℂ} (ha : a ∈ Ω)
    (hcl : a ∈ closure (interior (v ⁻¹' ({0} : Set ℝ)))) :
    ∀ᶠ z in 𝓝 a, v z = 0 := by
  obtain ⟨U, C, hU, haU, hUΩ, hC, hbound⟩ :=
    exists_local_planarGradientSection_dbar_bound hΩ hv hB hq hpde ha
  have hZ : ContDiffOn ℝ 1 (planarGradientSection v) U :=
    ((contDiffOn_planarGradientSection hΩ hv).mono hUΩ).of_le (by simp)
  have hacc : a ∈ closure (interior ((planarGradientSection v) ⁻¹'
      ({0} : Set (ℂ × ℂ)))) := by
    apply closure_mono ?_ hcl
    intro z hz
    have hz0 : v =ᶠ[𝓝 z] 0 := mem_interior_iff_mem_nhds.mp hz
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hz0, hz0.fderiv (𝕜 := ℝ)] with w hw hdw
    have hd0 : fderiv ℝ (0 : ℂ → ℝ) w = 0 := by
      change fderiv ℝ (fun _ : ℂ => (0 : ℝ)) w = 0
      exact fderiv_const_apply (𝕜 := ℝ) (x := w) (c := (0 : ℝ))
    apply (planarGradientSection_eq_zero_iff v w).mpr
    exact ⟨hw, hdw.trans hd0⟩
  have hZgerm : planarGradientSection v =ᶠ[𝓝 a] 0 :=
    eventually_eq_zero_of_norm_complexDbar_le_mul_norm hU hZ hC.le
      (fun z hz => by simpa only [complexDbar] using hbound z hz) haU hacc
  filter_upwards [hZgerm] with z hz
  exact ((planarGradientSection_eq_zero_iff v z).mp hz).1

private theorem range_fderiv_le_of_two_map_germ_limit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X₁ X₂ : ℂ → E} {s₁ s₂ : Set ℂ}
    (hs₁ : IsOpen s₁) (hs₂ : IsOpen s₂)
    (hX₁ : ContDiffOn ℝ ∞ X₁ s₁) (hX₂ : ContDiffOn ℝ ∞ X₂ s₂)
    {a b : ℂ} (ha : a ∈ s₁) (hb : b ∈ s₂) (hvalue : X₁ a = X₂ b)
    (hDb : Function.Injective (fderiv ℝ X₂ b))
    {α β : ℕ → ℂ} (hα : Tendsto α atTop (𝓝 a)) (hβ : Tendsto β atTop (𝓝 b))
    (hgerm : ∀ᶠ n in atTop, Filter.map X₁ (𝓝 (α n)) = Filter.map X₂ (𝓝 (β n))) :
    LinearMap.range (fderiv ℝ X₁ a).toLinearMap ≤
      LinearMap.range (fderiv ℝ X₂ b).toLinearMap :=
  range_fderiv_le_of_image_germ_eq hs₁ hs₂ hX₁ hX₂ ha hb hvalue hDb hα hβ hgerm

private theorem fixed_two_graphs_eventuallyEq_of_image_germs
    {E : Type*} {X₁ X₂ : ℂ → E} (P : E → ℂ)
    (e₁ e₂ : OpenPartialHomeomorph ℂ ℂ)
    (he₁ : (e₁ : ℂ → ℂ) = P ∘ X₁) (he₂ : (e₂ : ℂ → ℂ) = P ∘ X₂)
    {a b : ℂ} (ha : a ∈ e₁.source) (hb : b ∈ e₂.source)
    (hgerm : Filter.map X₁ (𝓝 a) = Filter.map X₂ (𝓝 b)) :
    (X₁ ∘ e₁.symm) =ᶠ[𝓝 (P (X₁ a))] (X₂ ∘ e₂.symm) := by
  have hpre : X₁ ⁻¹' (X₂ '' e₂.source) ∈ 𝓝 a := by
    apply Filter.mem_map.mp
    rw [hgerm]
    exact Filter.image_mem_map (e₂.open_source.mem_nhds hb)
  have hmap : Filter.map e₁.symm (𝓝 (P (X₁ a))) = 𝓝 a := by
    simpa only [he₁, Function.comp_apply] using e₁.symm_map_nhds_eq ha
  have ht : Tendsto e₁.symm (𝓝 (P (X₁ a))) (𝓝 a) := by
    change Filter.map e₁.symm (𝓝 (P (X₁ a))) ≤ 𝓝 a
    rw [hmap]
  have hat : P (X₁ a) ∈ e₁.target := by
    simpa only [he₁, Function.comp_apply] using e₁.map_source ha
  filter_upwards [ht.eventually hpre, e₁.open_target.mem_nhds hat] with y hy hyt
  obtain ⟨z, hz, hXz⟩ := hy
  have hey : e₂ z = y := by
    calc
      e₂ z = P (X₂ z) := congrFun he₂ z
      _ = P (X₁ (e₁.symm y)) := congrArg P hXz
      _ = e₁ (e₁.symm y) := (congrFun he₁ _).symm
      _ = y := e₁.right_inv hyt
  have hzy : e₂.symm y = z := by rw [← hey]; exact e₂.left_inv hz
  change X₁ (e₁.symm y) = X₂ (e₂.symm y)
  rw [hzy]
  exact hXz.symm

private theorem fixed_isothermal_interior_zero_accumulation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X₁ X₂ : ℂ → E} (P : E →L[ℝ] ℂ) (height : E → ℝ)
    (e₁ e₂ e : OpenPartialHomeomorph ℂ ℂ)
    (he₁ : (e₁ : ℂ → ℂ) = P ∘ X₁) (he₂ : (e₂ : ℂ → ℂ) = P ∘ X₂)
    {a b : ℂ} (ha : a ∈ e₁.source) (hb : b ∈ e₂.source)
    (he : P (X₁ a) ∈ e.source) (he0 : e (P (X₁ a)) = 0)
    (hXa : ContinuousAt X₁ a)
    {α β : ℕ → ℂ} (hα : Tendsto α atTop (𝓝 a)) (hβ : Tendsto β atTop (𝓝 b))
    (hgerm : ∀ᶠ n in atTop, Filter.map X₁ (𝓝 (α n)) = Filter.map X₂ (𝓝 (β n))) :
    let w : ℂ → ℝ := fun y => height (X₁ (e₁.symm y)) - height (X₂ (e₂.symm y))
    let v : ℂ → ℝ := w ∘ e.symm
    (0 : ℂ) ∈ closure (interior (v ⁻¹' ({0} : Set ℝ))) := by
  intro w v
  have hF : Tendsto (fun n => P (X₁ (α n))) atTop (𝓝 (P (X₁ a))) :=
    (P.continuous.continuousAt.comp hXa).tendsto.comp hα
  have htheta : Tendsto (fun n => e (P (X₁ (α n)))) atTop (𝓝 (0 : ℂ)) := by
    simpa only [he0, Function.comp_def] using (e.continuousAt he).tendsto.comp hF
  apply mem_closure_of_tendsto htheta
  filter_upwards [hα.eventually (e₁.open_source.mem_nhds ha),
    hβ.eventually (e₂.open_source.mem_nhds hb),
    hF.eventually (e.open_source.mem_nhds he), hgerm] with n hn₁ hn₂ hnE hgn
  have hgraph := fixed_two_graphs_eventuallyEq_of_image_germs P e₁ e₂ he₁ he₂ hn₁ hn₂ hgn
  have hw : ∀ᶠ y in 𝓝 (P (X₁ (α n))), w y = 0 := by
    filter_upwards [hgraph] with y hy
    change height (X₁ (e₁.symm y)) - height (X₂ (e₂.symm y)) = 0
    exact sub_eq_zero.mpr (congrArg height hy)
  have hi : Tendsto e.symm (𝓝 (e (P (X₁ (α n))))) (𝓝 (P (X₁ (α n)))) := by
    change Filter.map e.symm _ ≤ _
    rw [e.symm_map_nhds_eq hnE]
  exact mem_interior_iff_mem_nhds.mpr (hi.eventually hw)

private theorem graph_reconstruction_of_splitting
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : F →L[ℝ] ℂ) (lift : ℂ → F) (normal : F →L[ℝ] ℝ)
    (N x₀ x : F) (y : ℂ)
    (hsplit : ∀ v : F, v = lift (P v) + normal v • N)
    (hproj : P x = y) :
    x = x₀ + lift (y - P x₀) + normal (x - x₀) • N := by
  have h := hsplit (x - x₀)
  rw [map_sub, hproj] at h
  exact (sub_eq_iff_eq_add.mp h).trans
    ((add_comm _ _).trans (add_assoc _ _ _).symm)

section MorreyMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private theorem smooth_chart_gradient
    {U : ℂ → M} {s : Set ℂ} (hs : IsOpen s)
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s) {p : M}
    (hchart : ∀ z ∈ s, U z ∈ (chartAt E p).source) :
    ContDiffOn ℝ ∞ (fun z (i : Fin (Module.finrank ℝ E)) =>
      chartComplexGradient (E := E) p U i z) s := by
  have hX : ContDiffOn ℝ ∞ (fun z => extChartAt 𝓘(ℝ, E) p (U z)) s := by
    intro z hz
    exact (((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞)
      (hchart z hz)).comp z (hU.contMDiffAt (hs.mem_nhds hz))).contDiffAt).contDiffWithinAt
  apply contDiffOn_pi.mpr
  intro i
  have hc := (chartCoordCLM E i).contDiff.comp_contDiffOn hX
  have hd := hc.fderiv_of_isOpen (m := ∞) hs (by simp)
  have ha := hd.clm_apply (contDiffOn_const (c := (1 : ℂ)))
  have hb := hd.clm_apply (contDiffOn_const (c := Complex.I))
  have hp := (ha.mul (contDiffOn_const (c := (2 : ℝ)⁻¹))).prodMk
    (hb.neg.mul (contDiffOn_const (c := (2 : ℝ)⁻¹)))
  refine (Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn hp).congr ?_
  intro z _
  change (⟨fderiv ℝ (fun q => chartCoordCLM E i (extChartAt 𝓘(ℝ, E) p (U q))) z 1 / 2,
      -fderiv ℝ (fun q => chartCoordCLM E i (extChartAt 𝓘(ℝ, E) p (U q))) z Complex.I / 2⟩ : ℂ) =
    Complex.equivRealProdCLM.symm _
  apply Complex.ext <;> simp [Function.comp_def,
    Complex.equivRealProdCLM_symm_apply, div_eq_mul_inv]

private theorem image_germs_eq_of_regular_interior_limit_of_disk_map_data
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (U₁ U₂ : ℂ → M)
    (hUc₁ : Continuous U₁) (hUc₂ : Continuous U₂)
    (hSmooth₁ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U₁ (Metric.ball (0 : ℂ) 1))
    (hSmooth₂ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U₂ (Metric.ball (0 : ℂ) 1))
    (hconf₁ : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g U₁ z)
    (hconf₂ : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g U₂ z)
    (htension₁ : ∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension g U₁ z = 0)
    (htension₂ : ∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension g U₂ z = 0)
    (hd3 : Module.finrank ℝ E = 3)
    {a b : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    (hb : b ∈ Metric.ball (0 : ℂ) 1)
    (hvalue : U₁ a = U₂ b)
    (hDa : Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (U₁) a))
    (hDb : Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (U₂) b))
    {α β : ℕ → ℂ} (hα : Tendsto α atTop (𝓝 a))
    (hβ : Tendsto β atTop (𝓝 b))
    (hgerm : ∀ᶠ n in atTop,
      Filter.map (U₁) (𝓝 (α n)) =
        Filter.map (U₂) (𝓝 (β n))) :
    Filter.map (U₁) (𝓝 a) =
      Filter.map (U₂) (𝓝 b) := by
  set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
    classical
    let p := U₁ a
    let s₁ : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ U₁ ⁻¹' (chartAt E p).source
    let s₂ : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ U₂ ⁻¹' (chartAt E p).source
    let X₁ : ℂ → E := fun z => extChartAt 𝓘(ℝ, E) p (U₁ z)
    let X₂ : ℂ → E := fun z => extChartAt 𝓘(ℝ, E) p (U₂ z)
    have hUV : U₁ a = U₂ b := hvalue
    have hs₁ : IsOpen s₁ :=
      Metric.isOpen_ball.inter ((chartAt E p).open_source.preimage hUc₁)
    have hs₂ : IsOpen s₂ :=
      Metric.isOpen_ball.inter ((chartAt E p).open_source.preimage hUc₂)
    have has : a ∈ s₁ := ⟨ha, mem_chart_source E p⟩
    have hbs : b ∈ s₂ := ⟨hb, by
      change U₂ b ∈ (chartAt E p).source
      rw [← hUV]
      exact mem_chart_source E p⟩
    have hU₁ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U₁ s₁ :=
      hSmooth₁.mono inter_subset_left
    have hU₂ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U₂ s₂ :=
      hSmooth₂.mono inter_subset_left
    have hX₁ : ContDiffOn ℝ ∞ X₁ s₁ := by
      intro z hz
      exact (((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) hz.2).comp z
        (hU₁.contMDiffAt (hs₁.mem_nhds hz))).contDiffAt).contDiffWithinAt
    have hX₂ : ContDiffOn ℝ ∞ X₂ s₂ := by
      intro z hz
      exact (((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) hz.2).comp z
        (hU₂.contMDiffAt (hs₂.mem_nhds hz))).contDiffAt).contDiffWithinAt
    have hXvalue : X₁ a = X₂ b := congrArg (extChartAt 𝓘(ℝ, E) p) hvalue
    have hrankChart (U : ℂ → M) (z : ℂ)
        (hz : U z ∈ (chartAt E p).source)
        (hU : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U z)
        (hi : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z)) :
        Function.Injective (fderiv ℝ (fun w => extChartAt 𝓘(ℝ, E) p (U w)) z) := by
      have hc := contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) hz
      have hDX : fderiv ℝ (fun w => extChartAt 𝓘(ℝ, E) p (U w)) z =
          (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
            (extChartAt 𝓘(ℝ, E) p) (U z)).comp
          (show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z) :=
        mfderiv_eq_fderiv.symm.trans
          (mfderiv_comp z (hc.mdifferentiableAt (by simp)) (hU.mdifferentiableAt (by simp)))
      rw [hDX]
      exact (isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, E))
        (show U z ∈ (extChartAt 𝓘(ℝ, E) p).source by
          simpa only [extChartAt_source] using hz)).injective.comp hi
    have hXDa : Function.Injective (fderiv ℝ X₁ a) :=
      hrankChart U₁ a has.2 (hU₁.contMDiffAt (hs₁.mem_nhds has)) hDa
    have hXDb : Function.Injective (fderiv ℝ X₂ b) :=
      hrankChart U₂ b hbs.2 (hU₂.contMDiffAt (hs₂.mem_nhds hbs)) hDb
    have hXgerm : ∀ᶠ n in atTop,
        Filter.map X₁ (𝓝 (α n)) = Filter.map X₂ (𝓝 (β n)) := by
      refine hgerm.mono fun n hn => ?_
      calc
        Filter.map X₁ (𝓝 (α n)) =
            Filter.map (extChartAt 𝓘(ℝ, E) p) (Filter.map U₁ (𝓝 (α n))) :=
          Filter.map_map.symm
        _ = Filter.map (extChartAt 𝓘(ℝ, E) p) (Filter.map U₂ (𝓝 (β n))) :=
          congrArg (Filter.map (extChartAt 𝓘(ℝ, E) p)) hn
        _ = Filter.map X₂ (𝓝 (β n)) := Filter.map_map
    have hrangeX : LinearMap.range (fderiv ℝ X₂ b).toLinearMap ≤
        LinearMap.range (fderiv ℝ X₁ a).toLinearMap :=
      range_fderiv_le_of_two_map_germ_limit hs₂ hs₁ hX₂ hX₁ hbs has hXvalue.symm
        hXDa hβ hα (by filter_upwards [hXgerm] with n hn using hn.symm)
    let ξ : ℂ → (Fin (Module.finrank ℝ E) → ℂ) :=
      fun z i => chartComplexGradient p U₁ i z
    let Q := chartGramBilin g p p
    let proj := chartLeadingPlaneProjection g p p (ξ a)
    let F₁ : ℂ → ℂ := fun z => proj (X₁ z)
    let F₂ : ℂ → ℂ := fun z => proj (X₂ z)
    let lift : ℂ → E := fun w => (chartModelBasis E).equivFunL.symm
      (fun i => (2 : ℝ) * (w * ξ a i).re)
    have hUa := hU₁.contMDiffAt (hs₁.mem_nhds has)
    have hξ : ContDiffAt ℝ 1 ξ a :=
      ((smooth_chart_gradient hs₁ hU₁ (fun _ hz => hz.2)).contDiffAt
        (hs₁.mem_nhds has)).of_le (by simp)
    have hξne : ξ a ≠ 0 := by
      intro hzero
      have hgrad : ∀ i, chartComplexGradient p U₁ i a = 0 := fun i => congrFun hzero i
      have hDzero := (_root_.DifferentialGeometry.Geometry.chartComplexGradient_eq_zero_iff_mfderiv_eq_zero
        (hUa.of_le (by simp)) has.2).mp hgrad
      apply one_ne_zero (α := ℂ)
      apply hDa
      rw [hDzero]
      rfl
    have hfactor : ∀ᶠ z in 𝓝 a,
        (fun i => chartComplexGradient p U₁ i z) = (z - a) ^ (0 : ℕ) • ξ z := by
      filter_upwards [] with z
      simp only [pow_zero, one_smul]
      rfl
    obtain ⟨C, r, _, hr, _, _, herr⟩ :=
      chartComplexGradient_leading_projection_fderiv_error g hs₁ (hU₁.of_le (by simp))
        (fun z hz => hconf₁ z hz.1) has has.2 hξ hξne hfactor
    have hFa : fderiv ℝ F₁ a = ContinuousLinearMap.id ℝ ℂ := by
      ext v
      have hbound := herr a (Metric.mem_ball_self hr) v
      have hnorm : ‖fderiv ℝ F₁ a v - v‖ ≤ 0 := by
        simpa only [sub_self, norm_zero, Nat.zero_add, pow_zero, pow_one,
          one_mul, mul_zero, zero_mul] using hbound
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))
    have hF₁ : ContDiffOn ℝ ∞ F₁ s₁ := proj.contDiff.comp_contDiffOn hX₁
    have hDF : fderiv ℝ F₁ a = proj.comp (fderiv ℝ X₁ a) :=
      (proj.hasFDerivAt.comp a ((hX₁.contDiffAt (hs₁.mem_nhds has)).differentiableAt
        (by simp)).hasFDerivAt).fderiv
    have hPa : (proj.comp (fderiv ℝ X₁ a)).IsInvertible := by
      rw [← hDF, hFa]
      exact ⟨ContinuousLinearEquiv.refl ℝ ℂ, rfl⟩
    obtain ⟨e₁, e₂, hae₁, hbe₂, he₁s, he₂s, he₁, he₂, hei₁, hei₂, htargets⟩ :=
      Analysis.exists_two_map_common_projection_inverse_germs hs₁ hs₂ hX₁ hX₂ proj
        has hbs hXvalue hPa hXDb hrangeX
    change (e₁ : ℂ → ℂ) = F₁ at he₁
    change (e₂ : ℂ → ℂ) = F₂ at he₂
    have hnear : ∀ᶠ z in 𝓝 a, z ∈ s₁ ∧ (fderiv ℝ F₁ z).IsInvertible := by
      have hcont := (hF₁.continuousOn_fderiv_of_isOpen hs₁ (by simp) a has).continuousAt
        (hs₁.mem_nhds has)
      have hset : {L : ℂ →L[ℝ] ℂ | L.IsInvertible} ∈ 𝓝 (fderiv ℝ F₁ a) := by
        rw [hFa]
        exact (ContinuousLinearEquiv.refl ℝ ℂ).nhds
      filter_upwards [hs₁.mem_nhds has, hcont hset] with z hzs hzinv
      exact ⟨hzs, hzinv⟩
    obtain ⟨V, hVsub, hVo, haV⟩ := _root_.mem_nhds_iff.mp hnear
    have hVs : V ⊆ s₁ := fun z hz => (hVsub hz).1
    have hnull := chartComplexGradient_isotropic g (hUa.of_le (by simp)) has.2
      (hconf₁ a ha)
    obtain ⟨N, hNN, hPN, hsplit, _⟩ :=
      chartLeadingPlaneProjection_exists_graph_germs g hd3 hVo (hU₁.mono hVs) haV
        (fun z hz => (hVs hz).2) hξne hnull (fun z hz _ => (hVsub hz).2)
    change Q N N = 1 at hNN
    change proj N = 0 at hPN
    change ∀ v : E, v = lift (proj v) + (Q N v) • N at hsplit
    have haChart : X₁ a ∈ (extChartAt 𝓘(ℝ, E) p).target :=
      (extChartAt 𝓘(ℝ, E) p).map_source (by
        simpa only [extChartAt_source] using
          (show U₁ a ∈ (chartAt E p).source from has.2))
    obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp
      (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) p) (X₁ a) haChart
    let O : Set ℂ := (e₁.target ∩ e₂.target) ∩
      ((fun y => X₁ (e₁.symm y)) ⁻¹' Metric.ball (X₁ a) ε ∩
        (fun y => X₂ (e₂.symm y)) ⁻¹' Metric.ball (X₁ a) ε)
    have hXe₁ : ContDiffOn ℝ ∞ (fun y => X₁ (e₁.symm y)) e₁.target :=
      hX₁.comp hei₁ (fun y hy => he₁s (e₁.map_target hy))
    have hXe₂ : ContDiffOn ℝ ∞ (fun y => X₂ (e₂.symm y)) e₂.target :=
      hX₂.comp hei₂ (fun y hy => he₂s (e₂.map_target hy))
    have hOo : IsOpen O := by
      have ho₁ := hXe₁.continuousOn.isOpen_inter_preimage
        (t := Metric.ball (X₁ a) ε) e₁.open_target Metric.isOpen_ball
      have ho₂ := hXe₂.continuousOn.isOpen_inter_preimage
        (t := Metric.ball (X₁ a) ε) e₂.open_target Metric.isOpen_ball
      convert ho₁.inter ho₂ using 1
      ext y
      exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩,
        fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩
    have hFvalue : F₁ a = F₂ b := congrArg proj hXvalue
    have hinv₁ : e₁.symm (F₁ a) = a := by rw [← he₁]; exact e₁.left_inv hae₁
    have hinv₂ : e₂.symm (F₁ a) = b := by rw [hFvalue, ← he₂]; exact e₂.left_inv hbe₂
    have haO : F₁ a ∈ O := by
      refine ⟨htargets, ?_, ?_⟩
      · change X₁ (e₁.symm (F₁ a)) ∈ Metric.ball (X₁ a) ε
        rw [hinv₁]
        exact Metric.mem_ball_self hε
      · change X₂ (e₂.symm (F₁ a)) ∈ Metric.ball (X₁ a) ε
        rw [hinv₂, ← hXvalue]
        exact Metric.mem_ball_self hε
    have hOsub : O ⊆ e₁.target ∩ e₂.target := inter_subset_left
    have hsegment : ∀ y ∈ O, ∀ t ∈ Icc (0 : ℝ) 1,
        (1 - t) • X₂ (e₂.symm y) + t • X₁ (e₁.symm y) ∈
          (extChartAt 𝓘(ℝ, E) p).target := by
      intro y hy t ht
      exact hεsub ((convex_ball (X₁ a) ε) hy.2.2 hy.2.1
        (sub_nonneg.mpr ht.2) ht.1 (by ring))
    let height : E → ℝ := fun x => Q N (x - X₁ a)
    let H₁ : ℂ → ℝ := fun y => height (X₁ (e₁.symm y))
    let H₂ : ℂ → ℝ := fun y => height (X₂ (e₂.symm y))
    have hH₁ : ContDiffOn ℝ ∞ H₁ O :=
      (Q N).contDiff.comp_contDiffOn
        ((hXe₁.mono (hOsub.trans inter_subset_left)).sub contDiffOn_const)
    have hH₂ : ContDiffOn ℝ ∞ H₂ O :=
      (Q N).contDiff.comp_contDiffOn
        ((hXe₂.mono (hOsub.trans inter_subset_right)).sub contDiffOn_const)
    have hright₁ (y : ℂ) (hy : y ∈ O) : proj (X₁ (e₁.symm y)) = y := by
      change F₁ (e₁.symm y) = y
      rw [← he₁]
      exact e₁.right_inv (hOsub hy).1
    have hright₂ (y : ℂ) (hy : y ∈ O) : proj (X₂ (e₂.symm y)) = y := by
      change F₂ (e₂.symm y) = y
      rw [← he₂]
      exact e₂.right_inv (hOsub hy).2
    have hrecon₁ (y : ℂ) (hy : y ∈ O) :
        X₁ (e₁.symm y) = X₁ a + lift (y - F₁ a) + H₁ y • N :=
      graph_reconstruction_of_splitting proj lift (Q N) N (X₁ a)
        (X₁ (e₁.symm y)) y hsplit (hright₁ y hy)
    have hrecon₂ (y : ℂ) (hy : y ∈ O) :
        X₂ (e₂.symm y) = X₁ a + lift (y - F₁ a) + H₂ y • N :=
      graph_reconstruction_of_splitting proj lift (Q N) N (X₁ a)
        (X₂ (e₂.symm y)) y hsplit (hright₂ y hy)
    obtain ⟨A, beta, c, hA, hpos, hbeta, hc, hpde⟩ :=
      two_original_maps_graph_height_difference_on g p p (ξ a) N hNN hPN hsplit
        (a₁ := a) (a₂ := b) rfl hUV.symm hs₁ hs₂ hU₁ hU₂
        (fun z hz => hconf₁ z hz.1) (fun z hz => hconf₂ z hz.1)
        (fun z hz => htension₁ z hz.1) (fun z hz => htension₂ z hz.1)
        (fun _ hz => hz.2) (fun _ hz => hz.2) hOo hOo (Subset.refl O) ⟨F₁ a, haO⟩
        H₁ H₂ hH₁ hH₂ e₁.symm e₂.symm
        (hei₁.mono (hOsub.trans inter_subset_left))
        (hei₂.mono (hOsub.trans inter_subset_right))
        (fun _ hy => he₁s (e₁.map_target (hOsub hy).1))
        (fun _ hy => he₂s (e₂.map_target (hOsub hy).2))
        hright₁ hright₂ (fun _ _ => rfl) (fun _ _ => rfl) (by
          intro y hy t ht
          change (1 - t) • (X₁ a + lift (y - F₁ a) + H₂ y • N) +
            t • (X₁ a + lift (y - F₁ a) + H₁ y • N) ∈ _
          rw [← hrecon₂ y hy, ← hrecon₁ y hy]
          exact hsegment y hy t ht)
    let w : ℂ → ℝ := H₁ - H₂
    have hw : ContDiffOn ℝ ∞ w O := hH₁.sub hH₂
    have hpdeOriginal : ∀ y ∈ O, planarScalarOperator A beta c w y = 0 := hpde
    obtain ⟨e, lam, hep, _heO, he0, _he, _hei, _hlam, _hlampos,
      hv, hB, hq, hpdeReduced, hmap, _hzeros⟩ :=
      exists_local_isothermal_scalar_equation hOo A beta c w hA hbeta hc hw hpos
        hpdeOriginal haO
    let v : ℂ → ℝ := w ∘ e.symm
    have hcl : (0 : ℂ) ∈ closure (interior (v ⁻¹' ({0} : Set ℝ))) :=
      fixed_isothermal_interior_zero_accumulation proj height e₁ e₂ e he₁ he₂
        hae₁ hbe₂ hep he0 (hX₁.continuousOn.continuousAt (hs₁.mem_nhds has))
        hα hβ hXgerm
    have h0e : (0 : ℂ) ∈ e.target := by simpa only [he0] using e.map_source hep
    have hvzero : ∀ᶠ z in 𝓝 (0 : ℂ), v z = 0 :=
      scalar_zero_germ_of_closure_interior_zero e.open_target hv hB hq
        hpdeReduced h0e hcl
    have heT : Tendsto e (𝓝 (F₁ a)) (𝓝 (0 : ℂ)) := by
      simpa only [he0] using (e.continuousAt hep).tendsto
    have hwzero : ∀ᶠ y in 𝓝 (F₁ a), w y = 0 := by
      filter_upwards [heT.eventually hvzero, e.open_source.mem_nhds hep] with y hy hys
      exact (hmap y hys).symm.trans hy
    have hgraphs : (U₁ ∘ e₁.symm) =ᶠ[𝓝 (F₁ a)] (U₂ ∘ e₂.symm) := by
      filter_upwards [hwzero, hOo.mem_nhds haO] with y hy hyO
      have hheight : height (X₁ (e₁.symm y)) = height (X₂ (e₂.symm y)) :=
        sub_eq_zero.mp hy
      have hnormal : Q N (X₁ (e₁.symm y)) = Q N (X₂ (e₂.symm y)) := by
        simpa only [height, map_sub, sub_left_inj] using hheight
      apply (extChartAt 𝓘(ℝ, E) p).injOn
      · have hmem := (he₁s (e₁.map_target (hOsub hyO).1)).2
        change U₁ (e₁.symm y) ∈ (chartAt E p).source at hmem
        simpa only [extChartAt_source, Function.comp_def] using hmem
      · have hmem := (he₂s (e₂.map_target (hOsub hyO).2)).2
        change U₂ (e₂.symm y) ∈ (chartAt E p).source at hmem
        simpa only [extChartAt_source, Function.comp_def] using hmem
      · change X₁ (e₁.symm y) = X₂ (e₂.symm y)
        calc
          X₁ (e₁.symm y) =
              lift (proj (X₁ (e₁.symm y))) + Q N (X₁ (e₁.symm y)) • N := hsplit _
          _ = lift (proj (X₂ (e₂.symm y))) + Q N (X₂ (e₂.symm y)) • N := by
            rw [hright₁ y hyO, hright₂ y hyO, hnormal]
          _ = X₂ (e₂.symm y) := (hsplit _).symm
    have hmap₁ : Filter.map e₁.symm (𝓝 (F₁ a)) = 𝓝 a := by
      rw [← he₁]
      exact e₁.symm_map_nhds_eq hae₁
    have hmap₂ : Filter.map e₂.symm (𝓝 (F₁ a)) = 𝓝 b := by
      rw [hFvalue, ← he₂]
      exact e₂.symm_map_nhds_eq hbe₂
    change Filter.map U₁ (𝓝 a) = Filter.map U₂ (𝓝 b)
    rw [← hmap₁, ← hmap₂, Filter.map_map, Filter.map_map]
    exact Filter.map_congr hgraphs

theorem IsMorreyDisk.image_germs_eq_of_regular_interior_limit
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {γ₁ γ₂ : freeLoop M}
    {q₁ q₂ : C(closedDisk, M)}
    (h₁ : IsMorreyDisk g γ₁ q₁) (h₂ : IsMorreyDisk g γ₂ q₂)
    (hd3 : Module.finrank ℝ E = 3)
    {a b : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    (hb : b ∈ Metric.ball (0 : ℂ) 1)
    (hvalue : diskExtension q₁ a = diskExtension q₂ b)
    (hDa : Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q₁) a))
    (hDb : Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q₂) b))
    {α β : ℕ → ℂ} (hα : Tendsto α atTop (𝓝 a))
    (hβ : Tendsto β atTop (𝓝 b))
    (hgerm : ∀ᶠ n in atTop,
      Filter.map (diskExtension q₁) (𝓝 (α n)) =
        Filter.map (diskExtension q₂) (𝓝 (β n))) :
    Filter.map (diskExtension q₁) (𝓝 a) =
      Filter.map (diskExtension q₂) (𝓝 b) := by
  set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
    classical
    let U₁ : ℂ → M := diskExtension q₁
    let U₂ : ℂ → M := diskExtension q₂
    exact image_germs_eq_of_regular_interior_limit_of_disk_map_data U₁ U₂
      (q₁.continuous.comp diskRetraction_lipschitz.continuous)
      (q₂.continuous.comp diskRetraction_lipschitz.continuous)
      h₁.smoothInterior h₂.smoothInterior h₁.conformal h₂.conformal
      h₁.harmonic h₂.harmonic hd3 ha hb hvalue hDa hDb hα hβ hgerm

end MorreyMaps

end DifferentialGeometry.Geometry
