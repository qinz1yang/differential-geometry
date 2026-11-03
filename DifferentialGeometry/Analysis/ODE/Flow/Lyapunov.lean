module

public import Mathlib.Dynamics.Flow
public import DifferentialGeometry.Geometry.VectorField.Bump
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology _root_.Manifold ContDiff

namespace DifferentialGeometry.Analysis.ODE

open DifferentialGeometry.Geometry (dfV continuousOn_dfV)

theorem exists_exit_of_deriv_ge_on_compact
    {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsCompact U)
    {L : X → ℝ} (hL : ContinuousOn L U) {γ : ℝ → X}
    {d : ℝ → ℝ} {t₀ m : ℝ} (hm : 0 < m)
    (hderiv : ∀ t, t₀ ≤ t → γ t ∈ U → HasDerivAt (fun s => L (γ s)) (d t) t)
    (hbound : ∀ t, t₀ ≤ t → γ t ∈ U → m ≤ d t) :
    ∃ t, t₀ < t ∧ γ t ∉ U := by
  by_contra hcon
  push Not at hcon
  set t₁ : ℝ := t₀ + 1 with ht₁
  have ht₀₁ : t₀ < t₁ := by rw [ht₁]; linarith
  obtain ⟨B, hB⟩ := hU.exists_bound_of_continuousOn hL
  have hderiv' : ∀ t, t₁ ≤ t → HasDerivAt (fun r => L (γ r)) (d t) t :=
    fun t ht => hderiv t (by linarith) (hcon t (by linarith))
  have hcontOn : ContinuousOn (fun r => L (γ r)) (Ici t₁) := by
    intro t ht
    exact (hderiv' t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun r => L (γ r)) (interior (Ici t₁)) := by
    intro t ht
    rw [interior_Ici] at ht
    exact (hderiv' t ht.le).differentiableAt.differentiableWithinAt
  have hge : ∀ t ∈ interior (Ici t₁), m ≤ deriv (fun r => L (γ r)) t := by
    intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    rw [(hderiv' t ht.le).deriv]
    exact hbound t (by linarith) (hcon t (by linarith))
  have key := (convex_Ici t₁).mul_sub_le_image_sub_of_le_deriv hcontOn hdiff hge
  set y : ℝ := t₁ + (B - L (γ t₁) + 1) / m with hy
  have hBt₁ : L (γ t₁) ≤ B := (abs_le.1 (hB _ (hcon t₁ ht₀₁))).2
  have hypos : 0 ≤ (B - L (γ t₁) + 1) / m := div_nonneg (by linarith) hm.le
  have ht₁y : t₁ ≤ y := by rw [hy]; linarith
  have h1 := key t₁ (mem_Ici.2 le_rfl) y ht₁y ht₁y
  have h2 : m * (y - t₁) = B - L (γ t₁) + 1 := by
    rw [hy]; field_simp; ring
  have hyU : L (γ y) ≤ B := (abs_le.1 (hB _ (hcon y (by linarith)))).2
  linarith

theorem frequently_of_clusterPt_within
    {X : Type*} [TopologicalSpace X] {C : Set X} {F : Filter X} {z : X} (hz : ClusterPt z F)
    (hF : F ≤ 𝓟 C) {P : X → Prop} (hP : ∀ᶠ y in 𝓝[C] z, P y) : ∃ᶠ y in F, P y := by
  have hne := hz.neBot
  have h1 : 𝓝 z ⊓ F ≤ 𝓝[C] z := le_inf inf_le_left (inf_le_right.trans hF)
  exact (Eventually.frequently (h1 hP)).filter_mono inf_le_right

private theorem exists_pos_lt_of_hasDerivAt_pos {g : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hg : HasDerivAt g r 0) : ∃ t₀ : ℝ, 0 < t₀ ∧ g 0 < g t₀ := by
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hg)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < slope g 0 t :=
    ((tendsto_order.1 (hslope.mono_left (nhdsWithin_mono _ fun t (ht : 0 < t) => ht.ne'))).1
      0 hr)
  obtain ⟨t₀, ht₀, hpos⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht₀' : (0 : ℝ) < t₀ := hpos
  rw [slope_def_field, sub_zero] at ht₀
  refine ⟨t₀, ht₀', ?_⟩
  have := (div_pos_iff_of_pos_right ht₀').1 ht₀
  linarith

private theorem exists_pos_gt_of_hasDerivAt_neg {g : ℝ → ℝ} {r : ℝ} (hr : r < 0)
    (hg : HasDerivAt g r 0) : ∃ t₀ : ℝ, 0 < t₀ ∧ g t₀ < g 0 := by
  obtain ⟨t₀, ht₀, h⟩ := exists_pos_lt_of_hasDerivAt_pos (g := fun t => -g t) (r := -r)
    (by linarith) hg.neg
  exact ⟨t₀, ht₀, by simpa using h⟩

private theorem tendsto_add_atTop (t : ℝ) : Tendsto (t + ·) atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨b - t, fun s hs => by linarith⟩

private theorem hasDerivAt_comp_flow_shift
    {X : Type*} [TopologicalSpace X] (Φ : Flow ℝ X) {L : X → ℝ} {x : X} {t r : ℝ}
    (h : HasDerivAt (fun s => L (Φ s (Φ t x))) r 0) :
    HasDerivAt (fun s => L (Φ s x)) r t := by
  have h2 : HasDerivAt (fun s => L (Φ (t + s) x)) r 0 := by
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    change L (Φ (t + s) x) = L (Φ s (Φ t x))
    rw [← Flow.map_add, add_comm]
  have h2' : HasDerivAt (fun s => L (Φ (t + s) x)) r (t - t) := by rwa [sub_self]
  have h3 := h2'.comp_sub_const t t
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  change L (Φ s x) = L (Φ (t + (s - t)) x)
  rw [add_sub_cancel]

theorem exists_compact_omegaLimit_subset_of_lyapunov
    {M : Type*} [TopologicalSpace M] [T2Space M] {Φ : Flow ℝ M} {C : Set M}
    (hC : IsCompact C) {L : M → ℝ} (hL : ContinuousOn L C) {Z : Set M}
    (hd : ∀ x ∈ C, ∃ r : ℝ, r ≤ 0 ∧ HasDerivAt (fun s => L (Φ s x)) r 0 ∧ (r = 0 → x ∈ Z))
    {x : M} (hcon : ∀ t : ℝ, 0 ≤ t → Φ t x ∈ C) :
    ∃ Ω : Set M, Ω.Nonempty ∧ IsCompact Ω ∧ Ω ⊆ C ∩ Z ∧ ∀ t : ℝ, MapsTo (Φ t) Ω Ω := by
  set g : ℝ → ℝ := fun t => L (Φ t x) with hg
  have hder : ∀ t, 0 ≤ t → ∃ r : ℝ, r ≤ 0 ∧ HasDerivAt g r t := by
    intro t ht
    obtain ⟨r, hr, hd', -⟩ := hd _ (hcon t ht)
    exact ⟨r, hr, hasDerivAt_comp_flow_shift Φ hd'⟩
  have hanti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · intro t ht
      obtain ⟨r, -, h⟩ := hder t ht
      exact h.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      obtain ⟨r, -, h⟩ := hder t ht.le
      exact h.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      obtain ⟨r, hr, h⟩ := hder t ht.le
      rw [h.deriv]
      exact hr
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hL
  set G : ℝ → ℝ := fun t => g (max t 0) with hG
  have hGanti : Antitone G := fun a b hab =>
    hanti (by simp) (by simp) (max_le_max hab le_rfl)
  have hGbdd : BddBelow (range G) := ⟨-B, by
    rintro _ ⟨m, rfl⟩
    have h1 := hB _ (hcon (max m 0) (le_max_right _ _))
    rw [Real.norm_eq_abs] at h1
    have := neg_abs_le (L (Φ (max m 0) x))
    change -B ≤ L (Φ (max m 0) x)
    linarith⟩
  set ℓ := ⨅ m, G m with hℓ
  have hGℓ : Tendsto G atTop (𝓝 ℓ) := tendsto_atTop_ciInf hGanti hGbdd
  have hGle : ∀ m, ℓ ≤ G m := fun m => ciInf_le hGbdd m
  have hGeq : ∀ t, 0 ≤ t → G t = L (Φ t x) := fun t ht => by
    simp only [hG, hg, max_eq_left ht]
  set Ω := omegaLimit atTop (⇑Φ) {x} with hΩ
  have himage : closure (image2 (⇑Φ) (Ici 0) {x}) ⊆ C := by
    refine closure_minimal ?_ hC.isClosed
    rintro _ ⟨t, ht, y, hy, rfl⟩
    rw [mem_singleton_iff] at hy
    subst hy
    exact hcon t ht
  have hΩC : Ω ⊆ C :=
    (omegaLimit_subset_closure_image2 atTop (⇑Φ) {x} (Ici_mem_atTop (0 : ℝ))).trans himage
  have hΩne : Ω.Nonempty :=
    nonempty_omegaLimit_of_isCompact_absorbing atTop (⇑Φ) {x} hC
      ⟨Ici 0, Ici_mem_atTop 0, himage⟩ (singleton_nonempty x)
  have hΩc : IsCompact Ω := hC.of_isClosed_subset (isClosed_omegaLimit _ _ _) hΩC
  have hinv : ∀ t, MapsTo (Φ t) Ω Ω :=
    Flow.isInvariant_omegaLimit atTop Φ {x} fun t => tendsto_add_atTop t
  set u : ℝ → M := fun t => Φ t x with hu
  set F : Filter M := map u atTop with hF
  have hFC : F ≤ 𝓟 C := by
    rw [hF, le_principal_iff, mem_map]
    exact eventually_atTop.2 ⟨0, fun t ht => hcon t ht⟩
  have hΩZ : ∀ z ∈ Ω, z ∈ Z := by
    intro z hz
    have hzC : z ∈ C := hΩC hz
    obtain ⟨r, hr0, hdz, hrZ⟩ := hd z hzC
    by_contra hzZ
    have hrneg : r < 0 := lt_of_le_of_ne hr0 fun h => hzZ (hrZ h)
    have hzF : ClusterPt z F :=
      ((mem_omegaLimit_singleton_iff_mapClusterPt atTop (⇑Φ) x z).1 hz).clusterPt
    have hLz : L z = ℓ := by
      by_contra hne
      set ε := |L z - ℓ| / 2 with hε
      have hε0 : 0 < ε := by
        have : 0 < |L z - ℓ| := abs_pos.2 (sub_ne_zero.2 hne)
        positivity
      have h1 : ∀ᶠ y in 𝓝[C] z, |L y - L z| < ε :=
        (hL z hzC).tendsto (Metric.ball_mem_nhds (L z) hε0)
      have h2 : ∀ᶠ y in F, |L y - ℓ| < ε := by
        rw [hF, eventually_map]
        filter_upwards [hGℓ (Metric.ball_mem_nhds ℓ hε0), eventually_ge_atTop 0] with t ht ht0
        rw [← hGeq t ht0]; exact ht
      obtain ⟨y, hy1, hy2⟩ :=
        ((frequently_of_clusterPt_within hzF hFC h1).and_eventually h2).exists
      have := abs_sub_le (L z) (L y) ℓ
      rw [abs_sub_comm (L z) (L y)] at this
      linarith
    obtain ⟨t₀, ht₀, hlt⟩ := exists_pos_gt_of_hasDerivAt_neg hrneg hdz
    rw [Flow.map_zero_apply, hLz] at hlt
    set F' : Filter M := map (Φ t₀) F with hF'
    have hF'C : F' ≤ 𝓟 C := by
      rw [hF', hF, map_map, le_principal_iff, mem_map]
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      change Φ t₀ (Φ t x) ∈ C
      rw [← Flow.map_add]; exact hcon _ (by linarith)
    have hzF' : ClusterPt (Φ t₀ z) F' :=
      hzF.map (Φ.continuous_toFun t₀).continuousAt tendsto_map
    have hzC' : Φ t₀ z ∈ C := by
      rw [← hC.isClosed.closure_eq, mem_closure_iff_clusterPt]
      exact hzF'.mono hF'C
    have h1 : ∀ᶠ y in 𝓝[C] (Φ t₀ z), L y < ℓ := (hL _ hzC').tendsto (Iio_mem_nhds hlt)
    have h2 : ∀ᶠ y in F', ℓ ≤ L y := by
      rw [hF', hF, map_map, eventually_map]
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      change ℓ ≤ L (Φ t₀ (Φ t x))
      rw [← Flow.map_add, ← hGeq _ (by linarith)]
      exact hGle _
    obtain ⟨y, hy1, hy2⟩ :=
      ((frequently_of_clusterPt_within hzF' hF'C h1).and_eventually h2).exists
    linarith
  exact ⟨Ω, hΩne, hΩc, fun z hz => ⟨hΩC hz, hΩZ z hz⟩, hinv⟩

theorem exists_exit_of_lyapunov_pair
    {M : Type*} [TopologicalSpace M] [T2Space M] {Φ : Flow ℝ M} {C : Set M}
    (hC : IsCompact C) {L₁ L₂ : M → ℝ} (hL₁ : ContinuousOn L₁ C)
    (hL₂ : ContinuousOn L₂ C) {Z : Set M}
    (hd₁ : ∀ x ∈ C, ∃ r : ℝ, r ≤ 0 ∧ HasDerivAt (fun s => L₁ (Φ s x)) r 0 ∧ (r = 0 → x ∈ Z))
    (hd₂ : ∀ x ∈ C ∩ Z, ∃ r : ℝ, 0 < r ∧ HasDerivAt (fun s => L₂ (Φ s x)) r 0) :
    ∀ x ∈ C, ∃ t : ℝ, 0 ≤ t ∧ Φ t x ∉ C := by
  intro x _
  by_contra hcon
  push Not at hcon
  obtain ⟨Ω, hΩne, hΩc, hΩCZ, hinv⟩ :=
    exists_compact_omegaLimit_subset_of_lyapunov hC hL₁ hd₁ hcon
  obtain ⟨w, hwΩ, hwmax⟩ := hΩc.exists_isMaxOn hΩne (hL₂.mono fun z hz => (hΩCZ hz).1)
  obtain ⟨r, hr, hdw⟩ := hd₂ w (hΩCZ hwΩ)
  obtain ⟨t₀, -, hgt⟩ := exists_pos_lt_of_hasDerivAt_pos hr hdw
  have h1 : L₂ (Φ 0 w) < L₂ (Φ t₀ w) := hgt
  rw [Flow.map_zero_apply] at h1
  have h2 : L₂ (Φ t₀ w) ≤ L₂ w := hwmax (hinv t₀ hwΩ)
  linarith


theorem exists_backward_clusterPt_of_lyapunov
    {X : Type*} [TopologicalSpace X] [T2Space X] (φ : Flow ℝ X) {f : X → ℝ}
    (hf : Continuous f)
    {C : Set X} {a b : ℝ}
    (hmono : ∀ t, 0 ≤ t → ∀ x, f (φ t x) ≤ f x)
    (hneg : ∀ x ∈ f ⁻¹' Icc a b, x ∉ C → ∃ r : ℝ, r < 0 ∧ HasDerivAt (fun s => f (φ s x)) r 0)
    (hCinv : ∀ t, MapsTo (φ t) C C)
    (hK : IsCompact (f ⁻¹' Icc a b)) {x : X} (hx : f x ∈ Icc a b) (hxc : x ∉ C)
    (hback : ∀ t, t ≤ 0 → f (φ t x) ≤ b) :
    ∃ r ∈ C, f x < f r ∧ MapClusterPt r atTop (fun t => φ (-t) x) ∧
      ∀ t, 0 ≤ t → f (φ (-t) x) < f r := by
  set ψ : Flow ℝ X := φ.reverse with hψ
  have hψ' : ∀ t y, ψ t y = φ (-t) y := fun t y => rfl
  set Ω := omegaLimit atTop (⇑ψ) {x} with hΩ
  have hmono' : ∀ s t : ℝ, s ≤ t → f (φ (-s) x) ≤ f (φ (-t) x) := by
    intro s t hst
    have h := hmono (t - s) (by linarith) (φ (-t) x)
    rw [← Flow.map_add] at h
    rwa [show t - s + -t = -s by ring] at h
  have hcon : ∀ t, 0 ≤ t → φ (-t) x ∈ f ⁻¹' Icc a b := fun t ht =>
    ⟨hx.1.trans (by simpa using hmono' 0 t ht), hback (-t) (by linarith)⟩
  have himg : ∀ (C' : Set X), IsClosed C' → ∀ T : ℝ, (∀ t, T ≤ t → φ (-t) x ∈ C') →
      closure (image2 (⇑ψ) (Ici T) {x}) ⊆ C' := by
    intro C' hC' T hT
    refine closure_minimal ?_ hC'
    rintro _ ⟨t, ht, y, hy, rfl⟩
    rw [mem_singleton_iff] at hy
    subst hy
    rw [hψ']
    exact hT t ht
  have hclos : ∀ (C' : Set X), IsClosed C' → ∀ T : ℝ, (∀ t, T ≤ t → φ (-t) x ∈ C') →
      Ω ⊆ C' := fun C' hC' T hT =>
    (omegaLimit_subset_closure_image2 atTop (⇑ψ) {x} (Ici_mem_atTop T)).trans (himg C' hC' T hT)
  have hΩne : Ω.Nonempty :=
    nonempty_omegaLimit_of_isCompact_absorbing atTop (⇑ψ) {x} hK
      ⟨Ici 0, Ici_mem_atTop 0, himg _ hK.isClosed 0 hcon⟩ (singleton_nonempty x)
  have hinv : ∀ t, MapsTo (ψ t) Ω Ω :=
    Flow.isInvariant_omegaLimit atTop ψ {x} fun t => tendsto_add_atTop t
  have hlow : ∀ z ∈ Ω, ∀ t, 0 ≤ t → f (φ (-t) x) ≤ f z := by
    intro z hz t _
    exact hclos {y | f (φ (-t) x) ≤ f y} (isClosed_le continuous_const hf) t
      (fun s hs => hmono' t s hs) hz
  have hup : ∀ z ∈ Ω, ∀ w ∈ Ω, f z ≤ f w := by
    intro z hz w hw
    exact hclos {y | f y ≤ f w} (isClosed_le hf continuous_const) 0
      (fun s hs => hlow w hw s hs) hz
  obtain ⟨r, hr⟩ := hΩne
  have hrK : r ∈ f ⁻¹' Icc a b := hclos _ hK.isClosed 0 hcon hr
  have hconst : ∀ s, f (φ s r) = f r := by
    intro s
    have hm : φ s r ∈ Ω := by
      have := hinv (-s) hr
      rwa [hψ', neg_neg] at this
    exact le_antisymm (hup _ hm r hr) (hup r hr _ hm)
  have hrc : r ∈ C := by
    by_contra hrc
    obtain ⟨r₀, hr₀, hd⟩ := hneg r hrK hrc
    have hmax : IsLocalMax (fun s => f (φ s r)) 0 :=
      Filter.Eventually.of_forall fun s => by
        change f (φ s r) ≤ f (φ 0 r)
        rw [hconst s, Flow.map_zero_apply]
    exact (ne_of_lt hr₀) (hmax.hasDerivAt_eq_zero hd)
  have hstrict : ∀ t, 0 ≤ t → f (φ (-t) x) < f r := by
    intro t ht
    refine lt_of_le_of_ne (hlow r hr t ht) fun heq => ?_
    have hyc : φ (-t) x ∉ C := fun hyc => hxc (by
      have h2 := hCinv t hyc
      rwa [show φ t (φ (-t) x) = x by
        rw [← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]] at h2)
    obtain ⟨r₀, hr₀, hd⟩ := hneg (φ (-t) x) (hcon t ht) hyc
    have hmax : IsLocalMax (fun s => f (φ s (φ (-t) x))) 0 := by
      refine Filter.Eventually.of_forall fun s => ?_
      change f (φ s (φ (-t) x)) ≤ f (φ 0 (φ (-t) x))
      rw [Flow.map_zero_apply]
      rcases le_total 0 s with hs | hs
      · exact hmono s hs (φ (-t) x)
      · rw [heq, show φ s (φ (-t) x) = φ (-(t - s)) x by
          rw [← Flow.map_add]; congr 2; ring]
        exact hlow r hr (t - s) (by linarith)
    exact (ne_of_lt hr₀) (hmax.hasDerivAt_eq_zero hd)
  refine ⟨r, hrc, by simpa using hstrict 0 le_rfl, ?_, hstrict⟩
  exact (mem_omegaLimit_singleton_iff_mapClusterPt atTop (⇑ψ) x r).1 hr



private theorem dfV_add
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [I.Boundaryless]
    {W : Set M} (hW : IsOpen W) {L₀ A : M → ℝ}
    (hL₀ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ L₀ W)
    (hA : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ A W) {μ : ℝ} {x : M} (hxW : x ∈ W)
    (D : (x : M) → TangentSpace I x) :
    dfV (fun y => L₀ y + μ * A y) D x = dfV L₀ D x + μ * dfV A D x := by
  have h0 : MDifferentiableAt I 𝓘(ℝ, ℝ) L₀ x :=
    (hL₀.contMDiffAt (hW.mem_nhds hxW)).mdifferentiableAt (by simp)
  have h1 : MDifferentiableAt I 𝓘(ℝ, ℝ) A x :=
    (hA.contMDiffAt (hW.mem_nhds hxW)).mdifferentiableAt (by simp)
  have hd := h0.hasMFDerivAt.add (h1.hasMFDerivAt.const_smul μ)
  have hgeq : (fun y => L₀ y + μ * A y) = L₀ + μ • A := rfl
  unfold dfV
  rw [hgeq, hd.mfderiv]
  rfl

theorem exists_lyapunov_separation
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [FiniteDimensional ℝ E]
    {D : (x : M) → TangentSpace I x}
    (hD : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, D x⟩ : TangentBundle I M)))
    {K Γ : Set M} (hK : IsCompact K)
    {W : Set M} (hW : IsOpen W) (hKW : K ⊆ W)
    {L₀ A : M → ℝ} (hL₀ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ L₀ W)
    (hA : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ A W)
    (hpos : ∀ x ∈ K, 0 ≤ dfV L₀ D x)
    (hoff : ∀ x ∈ K, x ∉ Γ →
      0 < dfV L₀ D x ∨
        (dfV L₀ D x = 0 ∧ 0 < dfV A D x))
    (hnc : ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → ∀ x ∈ K,
      dfV (fun y => L₀ y + μ * A y) D x ≤ 0 →
        mfderiv I 𝓘(ℝ, ℝ) (fun y => L₀ y + μ * A y) x ≠ 0)
    {O : Set M} (hO : IsOpen O) (hΓO : Γ ⊆ O) :
    ∃ L : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ L ∧
      ∀ x ∈ K, dfV L D x ≤ 0 → x ∈ O ∧ mfderiv I 𝓘(ℝ, ℝ) L x ≠ 0 := by
  classical
  obtain ⟨μ₀, hμ₀, hnc⟩ := hnc
  have hg₀ : ContinuousOn (fun x => dfV L₀ D x) W :=
    continuousOn_dfV hD hW hL₀
  have hg₁ : ContinuousOn (fun x => dfV A D x) W :=
    continuousOn_dfV hD hW hA
  obtain ⟨μ, hμ, hμle, hμpos⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ μ₀ ∧
      ∀ x ∈ K, x ∉ O → 0 < dfV L₀ D x +
        μ * dfV A D x := by
    have hKOc : IsCompact (K \ O) := hK.diff hO
    set C : Set M := (K \ O) ∩ (fun x => dfV A D x) ⁻¹' Iic 0 with hC
    have hCcl : IsClosed C :=
      (hg₁.mono (sdiff_subset.trans hKW)).preimage_isClosed_of_isClosed hKOc.isClosed isClosed_Iic
    have hCc : IsCompact C := hKOc.of_isClosed_subset hCcl inter_subset_left
    have hoff' : ∀ x ∈ K, x ∉ O →
        0 < dfV L₀ D x ∨
          (dfV L₀ D x = 0 ∧
            0 < dfV A D x) :=
      fun x hx hxO => hoff x hx fun hxΓ => hxO (hΓO hxΓ)
    rcases C.eq_empty_or_nonempty with hCe | hCne
    · refine ⟨μ₀, hμ₀, le_rfl, fun x hx hxO => ?_⟩
      have h1 : 0 < dfV A D x := by
        by_contra hle
        push Not at hle
        have : x ∈ C := ⟨⟨hx, hxO⟩, hle⟩
        rw [hCe] at this
        exact this
      have h2 := hpos x hx
      have h3 : 0 < μ₀ * dfV A D x := mul_pos hμ₀ h1
      linarith
    · have hCK : C ⊆ W := fun x hx => hKW hx.1.1
      obtain ⟨xm, hxm, hmin⟩ := hCc.exists_isMinOn hCne (hg₀.mono hCK)
      obtain ⟨xM, hxM, hmax⟩ := hCc.exists_isMinOn hCne (hg₁.mono hCK)
      set m : ℝ := dfV L₀ D xm with hm
      set B : ℝ := -dfV A D xM with hB
      have hm0 : 0 < m := by
        rcases hoff' xm hxm.1.1 hxm.1.2 with h | h
        · exact h
        · exact absurd hxm.2 (not_le.2 h.2)
      have hB0 : 0 ≤ B := by
        have : dfV A D xM ≤ 0 := hxM.2
        rw [hB]; linarith
      refine ⟨min μ₀ (m / (B + 1)), lt_min hμ₀ (by positivity), min_le_left _ _,
        fun x hx hxO => ?_⟩
      set μ := min μ₀ (m / (B + 1)) with hμdef
      have hμ : 0 < μ := lt_min hμ₀ (by positivity)
      rcases lt_or_ge 0 (dfV A D x) with h1 | h1
      · have h2 := hpos x hx
        have h3 : 0 < μ * dfV A D x := mul_pos hμ h1
        linarith
      · have hxC : x ∈ C := ⟨⟨hx, hxO⟩, h1⟩
        have h2 : m ≤ dfV L₀ D x := isMinOn_iff.1 hmin x hxC
        have h3 : -dfV A D x ≤ B := by
          have := isMinOn_iff.1 hmax x hxC
          rw [hB]; linarith
        have h4 : μ * (-dfV A D x) ≤ μ * B :=
          mul_le_mul_of_nonneg_left h3 hμ.le
        have h5 : μ * B ≤ m / (B + 1) * B :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hB0
        have h6 : m / (B + 1) * B < m := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith only [hm0]
        nlinarith only [h1, h2, h3, h4, h5, h6, hμ]
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : NormalSpace M := inferInstance
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := (⊤ : ℕ∞))
    hW.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKW)
  set g : M → ℝ := fun y => L₀ y + μ * A y with hg
  set L : M → ℝ := fun y => χ y * g y with hL
  have hgW : ∀ x ∈ W, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ g x := fun x hx =>
    ((hL₀.contMDiffAt (hW.mem_nhds hx)).add
      (contMDiffAt_const.mul (hA.contMDiffAt (hW.mem_nhds hx))))
  have hLs : ContMDiff I 𝓘(ℝ, ℝ) ∞ L := by
    intro x
    by_cases hx : x ∈ W
    · exact χ.contMDiff.contMDiffAt.mul (hgW x hx)
    · have hev : ∀ᶠ y in 𝓝 x, χ y = 0 :=
        (hχ0.filter_mono (nhds_le_nhdsSet (mem_compl hx)))
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hev] with y hy
      simp [hL, hy]
  refine ⟨L, hLs, fun x hx hLx => ?_⟩
  have hLg : L =ᶠ[𝓝 x] g := by
    filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [hL, hy]
  have hLgx : L x = g x := hLg.eq_of_nhds
  have hmf : mfderiv I 𝓘(ℝ, ℝ) L x = mfderiv I 𝓘(ℝ, ℝ) g x := by
    rw [hLg.mfderiv_eq, hLgx]
    rfl
  have hderiv : dfV L D x = dfV g D x := by
    simp only [dfV, hmf]
    exact congrArg (fun v => (NormedSpace.fromTangentSpace v) ((mfderiv I 𝓘(ℝ, ℝ) g x) (D x))) hLgx
  have hxW := hKW hx
  have hadd : dfV g D x =
      dfV L₀ D x + μ * dfV A D x :=
    dfV_add hW hL₀ hA hxW D
  rw [hderiv] at hLx
  refine ⟨?_, ?_⟩
  · by_contra hxO
    have := hμpos x hx hxO
    rw [← hadd] at this
    linarith
  · rw [hmf]
    exact hnc μ hμ hμle x hx hLx

end DifferentialGeometry.Analysis.ODE
