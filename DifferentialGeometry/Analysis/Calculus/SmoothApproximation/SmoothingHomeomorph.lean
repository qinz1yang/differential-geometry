module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import DifferentialGeometry.Analysis.Calculus.Inverse.PerturbationDeterminant
public import DifferentialGeometry.Analysis.Calculus.SmoothApproximation.FineChart

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Set Filter Metric Asymptotics
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

theorem indicator_eventuallyEq_of_mem {E G : Type*} [TopologicalSpace E] [Zero G] {U : Set E}
    (hU : IsOpen U) (g : E → G) {x : E} (hx : x ∈ U) : U.indicator g =ᶠ[𝓝 x] g := by
  filter_upwards [hU.mem_nhds hx] with y hy
  exact Set.indicator_of_mem hy g

private theorem hasFDerivAt_indicator_zero_of_sq_decay {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set E} {g : E → G}
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ y ∈ U, ‖g y‖ ≤ C * infDist y Uᶜ ^ 2) {x : E} (hx : x ∉ U) :
    HasFDerivAt (U.indicator g) (0 : E →L[ℝ] G) x := by
  have hO : U.indicator g =O[𝓝 x] fun y => ‖y - x‖ ^ 2 := by
    refine IsBigO.of_bound C (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg ‖y - x‖)]
    by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem hy]
      have hd : infDist y Uᶜ ≤ ‖y - x‖ := by
        rw [← dist_eq_norm_sub]
        exact infDist_le_dist_of_mem (Set.mem_compl hx)
      exact (hg y hy).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ infDist_nonneg hd 2) hC)
    · rw [Set.indicator_of_notMem hy, norm_zero]
      exact mul_nonneg hC (sq_nonneg _)
  exact hO.hasFDerivAt (by decide)

private theorem continuousMultilinearMap_curryLeft_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (j : ℕ) :
    (0 : E [×(j + 1)]→L[ℝ] F).curryLeft = 0 := by
  ext v m
  rfl

theorem hasFTaylorSeriesUpTo_indicator_of_quadratic_jet_decay {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {f : E → F} (k : ℕ) (hf : ContDiffOn ℝ (k : ℕ∞ω) f U)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ j, j ≤ k → ∀ x ∈ U, ‖iteratedFDeriv ℝ j f x‖ ≤ C * infDist x Uᶜ ^ 2) :
    HasFTaylorSeriesUpTo ((k : ℕ∞) : ℕ∞ω) (U.indicator f)
      (fun x j => U.indicator (fun y => iteratedFDeriv ℝ j f y) x :
        E → FormalMultilinearSeries ℝ E F) := by
  have hs : HasFTaylorSeriesUpToOn ((k : ℕ∞) : ℕ∞ω) f (ftaylorSeries ℝ f) U :=
    (hf.ftaylorSeriesWithin hU.uniqueDiffOn).congr_series fun j _ x hx =>
      iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := f) j hU hx
  refine ⟨fun x => ?_, fun j hj x => ?_, fun j hj => ?_⟩
  · change (U.indicator (fun y => iteratedFDeriv ℝ 0 f y) x).curry0 = U.indicator f x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      rfl
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      rfl
  · change HasFDerivAt (U.indicator fun y => iteratedFDeriv ℝ j f y)
      (U.indicator (fun y => iteratedFDeriv ℝ (j + 1) f y) x).curryLeft x
    have hjk : j < k := Nat.cast_lt.mp (hj : (j : ℕ∞ω) < (k : ℕ∞ω))
    by_cases hx : x ∈ U
    · have h1 : HasFDerivAt (fun y => iteratedFDeriv ℝ j f y)
          (iteratedFDeriv ℝ (j + 1) f x).curryLeft x :=
        (hs.fderivWithin j hj x hx).hasFDerivAt (hU.mem_nhds hx)
      rw [Set.indicator_of_mem hx]
      exact h1.congr_of_eventuallyEq (indicator_eventuallyEq_of_mem hU _ hx)
    · rw [Set.indicator_of_notMem hx, continuousMultilinearMap_curryLeft_zero]
      exact hasFDerivAt_indicator_zero_of_sq_decay
        (g := fun y => iteratedFDeriv ℝ j f y) hC (hbound j hjk.le) hx
  · change Continuous (U.indicator fun y => iteratedFDeriv ℝ j f y)
    have hjk : j ≤ k := Nat.cast_le.mp (hj : (j : ℕ∞ω) ≤ (k : ℕ∞ω))
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ U
    · have h1 : ContinuousAt (fun y => iteratedFDeriv ℝ j f y) x :=
        (hs.cont j hj).continuousAt (hU.mem_nhds hx)
      exact h1.congr_of_eventuallyEq (indicator_eventuallyEq_of_mem hU _ hx)
    · exact (hasFDerivAt_indicator_zero_of_sq_decay
        (g := fun y => iteratedFDeriv ℝ j f y) hC (hbound j hjk) hx).continuousAt

theorem contDiff_indicator_of_quadratic_jet_decay {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {f : E → F} (k : ℕ) (hf : ContDiffOn ℝ (k : ℕ∞ω) f U)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ j, j ≤ k → ∀ x ∈ U, ‖iteratedFDeriv ℝ j f x‖ ≤ C * infDist x Uᶜ ^ 2) :
    ContDiff ℝ (k : ℕ∞ω) (U.indicator f) ∧
      ∀ j, j ≤ k → ∀ x, iteratedFDeriv ℝ j (U.indicator f) x =
        U.indicator (fun y => iteratedFDeriv ℝ j f y) x := by
  have hp := hasFTaylorSeriesUpTo_indicator_of_quadratic_jet_decay hU k hf hC hbound
  have hcd : ContDiff ℝ ((k : ℕ∞) : ℕ∞ω) (U.indicator f) := hp.contDiff
  refine ⟨hcd, fun j hj x => ?_⟩
  have hjk : (j : ℕ∞ω) ≤ ((k : ℕ∞) : ℕ∞ω) := (Nat.cast_le.mpr hj : (j : ℕ∞ω) ≤ (k : ℕ∞ω))
  exact (hp.eq_iteratedFDeriv hjk x).symm

private theorem norm_fderiv_indicator_le_of_iteratedFDeriv_one_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} {c : ℝ} (hc : 0 ≤ c) {x : E}
    (heq : iteratedFDeriv ℝ 1 (U.indicator f) x =
      U.indicator (fun y => iteratedFDeriv ℝ 1 f y) x)
    (hb : x ∈ U → ‖iteratedFDeriv ℝ 1 f x‖ ≤ c) :
    ‖fderiv ℝ (U.indicator f) x‖ ≤ c := by
  rw [← norm_iteratedFDeriv_one, heq]
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx]
    exact hb hx
  · rw [Set.indicator_of_notMem hx, norm_zero]
    exact hc

theorem contDiff_indicator_of_weight_decay {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {f : E → F} (k : ℕ) (hf : ContDiffOn ℝ (k : ℕ∞ω) f U)
    {c : ℝ} (hc : 0 ≤ c) {δ : E → ℝ} (hδ0 : ∀ x, 0 ≤ δ x) (hδ1 : ∀ x, δ x ≤ 1)
    (hδU : U ≠ univ → ∀ x, δ x ≤ infDist x Uᶜ)
    (hbound : ∀ j, j ≤ k → ∀ x ∈ U, ‖iteratedFDeriv ℝ j f x‖ ≤ c * δ x ^ 2) :
    ContDiff ℝ (k : ℕ∞ω) (U.indicator f) ∧
      (∀ j, j ≤ k → ∀ x, iteratedFDeriv ℝ j (U.indicator f) x =
        U.indicator (fun y => iteratedFDeriv ℝ j f y) x) ∧
      (1 ≤ k → ∀ x, ‖fderiv ℝ (U.indicator f) x‖ ≤ c) := by
  have hmain : ContDiff ℝ (k : ℕ∞ω) (U.indicator f) ∧
      ∀ j, j ≤ k → ∀ x, iteratedFDeriv ℝ j (U.indicator f) x =
        U.indicator (fun y => iteratedFDeriv ℝ j f y) x := by
    by_cases hUu : U = univ
    · subst hUu
      refine ⟨?_, fun j _ x => ?_⟩
      · rw [Set.indicator_univ]
        exact contDiffOn_univ.mp hf
      · simp only [Set.indicator_univ]
    · refine contDiff_indicator_of_quadratic_jet_decay hU k hf hc fun j hj x hx => ?_
      exact (hbound j hj x hx).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hδ0 x) (hδU hUu x) 2) hc)
  refine ⟨hmain.1, hmain.2, fun hk x => ?_⟩
  refine norm_fderiv_indicator_le_of_iteratedFDeriv_one_eq hc (hmain.2 1 hk x) fun hx => ?_
  calc ‖iteratedFDeriv ℝ 1 f x‖ ≤ c * δ x ^ 2 := hbound 1 hk x hx
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (hδ0 x) (hδ1 x)) hc
    _ = c := mul_one c

theorem contDiff_indicator_of_min_one_sq_decay {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {f : E → F} (k : ℕ) (hf : ContDiffOn ℝ (k : ℕ∞ω) f U)
    {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ j, j ≤ k → ∀ x ∈ U,
      ‖iteratedFDeriv ℝ j f x‖ ≤ c * min 1 (infDist x Uᶜ) ^ 2) :
    ContDiff ℝ (k : ℕ∞ω) (U.indicator f) ∧
      (∀ j, j ≤ k → ∀ x, iteratedFDeriv ℝ j (U.indicator f) x =
        U.indicator (fun y => iteratedFDeriv ℝ j f y) x) ∧
      (1 ≤ k → ∀ x, ‖fderiv ℝ (U.indicator f) x‖ ≤ c) :=
  contDiff_indicator_of_weight_decay hU k hf hc (δ := fun x => min 1 (infDist x Uᶜ))
    (fun _ => le_min zero_le_one infDist_nonneg) (fun _ => min_le_left _ _)
    (fun _ _ => min_le_right _ _) hbound

theorem exists_jet_decay_weight {E : Type*} [PseudoMetricSpace E] {U : Set E}
    (hU : IsOpen U) :
    ∃ δ : E → ℝ, Continuous δ ∧ (∀ x, 0 ≤ δ x) ∧ (∀ x, δ x ≤ 1) ∧ (∀ x ∈ U, 0 < δ x) ∧
      (U ≠ univ → ∀ x, δ x ≤ infDist x Uᶜ) := by
  by_cases hUu : U = univ
  · exact ⟨fun _ => 1, continuous_const, fun _ => zero_le_one, fun _ => le_rfl,
      fun _ _ => zero_lt_one, fun h => absurd hUu h⟩
  · refine ⟨fun x => min 1 (infDist x Uᶜ), continuous_const.min (continuous_infDist_pt Uᶜ),
      fun _ => le_min zero_le_one infDist_nonneg, fun _ => min_le_left _ _, fun x hx => ?_,
      fun _ _ => min_le_right _ _⟩
    have hpos : 0 < infDist x Uᶜ :=
      (hU.isClosed_compl.notMem_iff_infDist_pos (Set.nonempty_compl.mpr hUu)).mp
        (Set.notMem_compl_iff.mpr hx)
    exact lt_min zero_lt_one hpos

end DifferentialGeometry.Analysis
end
end

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

theorem exists_hasFDerivAt_equiv_of_contDiffOn_symm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℕ} (hr : 1 ≤ r) (e : OpenPartialHomeomorph E E)
    (he : ContDiffOn ℝ r e e.source) (hesymm : ContDiffOn ℝ r e.symm e.target) {y : E}
    (hy : y ∈ e.target) :
    ∃ M : E ≃L[ℝ] E, HasFDerivAt e.symm (M : E →L[ℝ] E) y := by
  have hr0 : ((r : ℕ) : ℕ∞ω) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx : e.symm y ∈ e.source := e.map_target hy
  have hA : HasFDerivAt e.symm (fderiv ℝ e.symm y) y :=
    ((hesymm.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt hr0).hasFDerivAt
  have hB : HasFDerivAt e (fderiv ℝ e (e.symm y)) (e.symm y) :=
    ((he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt hr0).hasFDerivAt
  have h1 : (fderiv ℝ e (e.symm y)).comp (fderiv ℝ e.symm y) = ContinuousLinearMap.id ℝ E := by
    have hcomp : HasFDerivAt (⇑e ∘ ⇑e.symm)
        ((fderiv ℝ e (e.symm y)).comp (fderiv ℝ e.symm y)) y :=
      hB.comp y hA
    have hid : HasFDerivAt (⇑e ∘ ⇑e.symm) (ContinuousLinearMap.id ℝ E) y := by
      refine (hasFDerivAt_id (𝕜 := ℝ) y).congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds hy] with z hz
      exact e.right_inv hz
    exact hcomp.unique hid
  have h2 : (fderiv ℝ e.symm y).comp (fderiv ℝ e (e.symm y)) = ContinuousLinearMap.id ℝ E := by
    have hA' : HasFDerivAt e.symm (fderiv ℝ e.symm y) (e (e.symm y)) := by
      rw [e.right_inv hy]
      exact hA
    have hcomp : HasFDerivAt (⇑e.symm ∘ ⇑e)
        ((fderiv ℝ e.symm y).comp (fderiv ℝ e (e.symm y))) (e.symm y) :=
      hA'.comp (e.symm y) hB
    have hid : HasFDerivAt (⇑e.symm ∘ ⇑e) (ContinuousLinearMap.id ℝ E) (e.symm y) := by
      refine (hasFDerivAt_id (𝕜 := ℝ) (e.symm y)).congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hx] with z hz
      exact e.left_inv hz
    exact hcomp.unique hid
  refine ⟨ContinuousLinearEquiv.equivOfInverse' (fderiv ℝ e.symm y) (fderiv ℝ e (e.symm y)) h2 h1,
    ?_⟩
  exact hA.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)

private theorem contDiffOn_comp_homeomorph_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r : ℕ} (hr : 1 ≤ r) (e : OpenPartialHomeomorph E E)
    (he : ContDiffOn ℝ r e e.source) (hesymm : ContDiffOn ℝ r e.symm e.target) (g : E ≃ₜ E)
    (hg : ContDiffOn ℝ ∞ (⇑g ∘ ⇑e.symm) e.target)
    (hgL : ∀ x, ∃ L : E ≃L[ℝ] E, HasFDerivAt g (L : E →L[ℝ] E) x) :
    ContDiffOn ℝ ∞ (⇑e ∘ ⇑g.symm) (⇑g '' e.source) := by
  rintro _ ⟨x, hx, rfl⟩
  have hy : e x ∈ e.target := e.map_source hx
  obtain ⟨M, hM⟩ := exists_hasFDerivAt_equiv_of_contDiffOn_symm hr e he hesymm hy
  obtain ⟨L, hL⟩ := hgL (e.symm (e x))
  have hΦt : g x ∈ (e.symm.trans g.toOpenPartialHomeomorph).target := by
    rw [OpenPartialHomeomorph.trans_target]
    refine ⟨mem_univ _, ?_⟩
    change g.symm (g x) ∈ e.source
    rw [g.symm_apply_apply]
    exact hx
  have hΦs : (e.symm.trans g.toOpenPartialHomeomorph).symm (g x) = e x := by
    change e (g.symm (g x)) = e x
    rw [g.symm_apply_apply]
  have hcomp : HasFDerivAt (⇑g ∘ ⇑e.symm) ((L : E →L[ℝ] E).comp (M : E →L[ℝ] E)) (e x) :=
    hL.comp (e x) hM
  have hderiv : HasFDerivAt (e.symm.trans g.toOpenPartialHomeomorph)
      ((M.trans L : E ≃L[ℝ] E) : E →L[ℝ] E)
      ((e.symm.trans g.toOpenPartialHomeomorph).symm (g x)) := by
    rw [hΦs]
    exact hcomp
  have hsmooth : ContDiffAt ℝ ∞ (e.symm.trans g.toOpenPartialHomeomorph)
      ((e.symm.trans g.toOpenPartialHomeomorph).symm (g x)) := by
    rw [hΦs]
    exact hg.contDiffAt (e.open_target.mem_nhds hy)
  exact ((e.symm.trans g.toOpenPartialHomeomorph).contDiffAt_symm hΦt hderiv
    hsmooth).contDiffWithinAt

theorem exists_smoothing_homeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} {r : ℕ} (hr : 1 ≤ r)
    (χ : ι → OpenPartialHomeomorph E E)
    (hχ : ∀ a, ContDiffOn ℝ r (χ a) (χ a).source)
    (hχsymm : ∀ a, ContDiffOn ℝ r (χ a).symm (χ a).target)
    (htrans : ∀ a b,
      ContDiffOn ℝ ∞ ((χ a).symm.trans (χ b)) ((χ a).symm.trans (χ b)).source) :
    ∃ g : E ≃ₜ E,
      (ContDiff ℝ r g ∧ ContDiff ℝ r g.symm) ∧
      (∀ x, x ∉ ⋃ a, (χ a).source → g x = x) ∧
      (∀ a, ContDiffOn ℝ ∞ (⇑g ∘ ⇑(χ a).symm) (χ a).target) ∧
      (∀ a, ContDiffOn ℝ ∞ (⇑(χ a) ∘ ⇑g.symm) (⇑g '' (χ a).source)) ∧
      ∀ x, 0 < (fderiv ℝ g x).det := by
  have hW : IsOpen (⋃ a, (χ a).source) := isOpen_iUnion fun a => (χ a).open_source
  obtain ⟨δ, hδc, hδ0, hδ1, hδpos, hδU⟩ := exists_jet_decay_weight hW
  have hεc : Continuous fun x => 1 / 2 * δ x ^ 2 := (hδc.fun_pow 2).const_mul (1 / 2)
  obtain ⟨h, hh, hhW, hhbd⟩ := exists_chart_smooth_fine_approximation χ hχ hχsymm htrans
    (ε := fun x => 1 / 2 * δ x ^ 2) hεc.continuousOn
    (fun x hx => mul_pos (by norm_num) (pow_pos (hδpos x hx) 2))
  have hf : ContDiffOn ℝ (r : ℕ∞ω) (fun y => h y - y) (⋃ a, (χ a).source) :=
    hhW.sub contDiffOn_id
  obtain ⟨hηc, -, hηd⟩ := contDiff_indicator_of_weight_decay hW r hf (c := 1 / 2)
    (by norm_num) hδ0 hδ1 hδU fun j hj x hx => hhbd x hx j hj
  obtain ⟨g, hgη, hgc, hgsc, hgL, -⟩ :=
    exists_homeomorph_add_of_norm_fderiv_le hr hηc (c := 1 / 2) (by norm_num) (hηd hr)
  have hgfix : ∀ x, x ∉ ⋃ a, (χ a).source → g x = x := by
    intro x hx
    rw [hgη x, indicator_of_notMem hx, add_zero]
  have hgh : ∀ x ∈ ⋃ a, (χ a).source, g x = h x := by
    intro x hx
    rw [hgη x, indicator_of_mem hx]
    exact add_sub_cancel x (h x)
  have h3 : ∀ a, ContDiffOn ℝ ∞ (⇑g ∘ ⇑(χ a).symm) (χ a).target := by
    intro a
    refine (hh a).congr fun y hy => ?_
    exact hgh _ (mem_iUnion_of_mem a ((χ a).map_target hy))
  refine ⟨g, ⟨hgc, hgsc⟩, hgfix, h3, fun a => ?_, fun x => ?_⟩
  · exact contDiffOn_comp_homeomorph_symm hr (χ a) (hχ a) (hχsymm a) g (h3 a)
      fun x => (hgL x).imp fun _ hL => hL.2.hasFDerivAt
  · obtain ⟨L, hL1, hL2⟩ := hgL x
    rw [hL2.hasFDerivAt.fderiv, hL1]
    exact det_id_add_pos _ ((hηd hr x).trans_lt (by norm_num))

theorem exists_smoothing_homeomorph_trans {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} {r : ℕ} (hr : 1 ≤ r)
    (χ : ι → OpenPartialHomeomorph E E)
    (hχ : ∀ a, ContDiffOn ℝ r (χ a) (χ a).source)
    (hχsymm : ∀ a, ContDiffOn ℝ r (χ a).symm (χ a).target)
    (htrans : ∀ a b,
      ContDiffOn ℝ ∞ ((χ a).symm.trans (χ b)) ((χ a).symm.trans (χ b)).source) :
    ∃ g : E ≃ₜ E,
      (ContDiff ℝ r g ∧ ContDiff ℝ r g.symm) ∧
      (∀ x, x ∉ ⋃ a, (χ a).source → g x = x ∧ g.symm x = x) ∧
      g '' (⋃ a, (χ a).source) = ⋃ a, (χ a).source ∧
      (∀ a, ContDiffOn ℝ ∞ ((χ a).symm.trans g.toOpenPartialHomeomorph)
        ((χ a).symm.trans g.toOpenPartialHomeomorph).source) ∧
      (∀ a, ContDiffOn ℝ ∞ (g.toOpenPartialHomeomorph.symm.trans (χ a))
        (g.toOpenPartialHomeomorph.symm.trans (χ a)).source) ∧
      ∀ x, 0 < (fderiv ℝ g x).det := by
  obtain ⟨g, hgc, hgfix, h3, h4, hdet⟩ := exists_smoothing_homeomorph hr χ hχ hχsymm htrans
  refine ⟨g, hgc, fun x hx => ⟨hgfix x hx, homeomorph_symm_apply_eq_self_of_apply_eq g hgfix hx⟩,
    homeomorph_image_eq_self_of_apply_eq g hgfix, fun a => ?_, fun a => ?_, hdet⟩
  · have hsub : ((χ a).symm.trans g.toOpenPartialHomeomorph).source ⊆ (χ a).target := by
      intro y hy
      rw [OpenPartialHomeomorph.trans_source] at hy
      exact hy.1
    exact (h3 a).mono hsub
  · have hsub : (g.toOpenPartialHomeomorph.symm.trans (χ a)).source ⊆ ⇑g '' (χ a).source := by
      intro z hz
      rw [OpenPartialHomeomorph.trans_source] at hz
      exact ⟨g.symm z, hz.2, g.apply_symm_apply z⟩
    exact (h4 a).mono hsub

end DifferentialGeometry.Analysis
