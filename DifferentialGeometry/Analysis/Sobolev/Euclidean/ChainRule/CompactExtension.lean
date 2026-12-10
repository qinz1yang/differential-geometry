module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import DifferentialGeometry.Analysis.Calculus.ContDiff.Support
public import DifferentialGeometry.Analysis.Sobolev.Chart.ChartTransition.TransitionDiffeo
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal

public section

section

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private lemma exists_continuousLinearEquiv_of_det_ne_zero
    {L : E →L[ℝ] E} (hL : L.det ≠ 0) :
    ∃ L' : E ≃L[ℝ] E, (L' : E →L[ℝ] E) = L := by
  let e : E ≃ₗ[ℝ] E := LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hL)
  have he : (e : E → E) = L := by
    funext x
    exact LinearMap.equivOfIsUnitDet_apply (isUnit_iff_ne_zero.mpr hL) x
  refine ⟨e.toContinuousLinearEquivOfContinuous ?_, ?_⟩
  · simpa [he] using L.continuous
  · apply ContinuousLinearMap.ext
    intro x
    exact congrFun he x

private lemma exists_open_injOn_det_ne_zero_of_compact
    {U : Set E} (hU : IsOpen U) {T : E → E} (hT : ContDiffOn ℝ (⊤ : ℕ∞) T U)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    (hinj : Set.InjOn T K) (hlocal : ∀ x ∈ K, (fderiv ℝ T x).det ≠ 0) :
    ∃ W : Set E, IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧ Set.InjOn T W ∧
      ∀ x ∈ W, (fderiv ℝ T x).det ≠ 0 := by
  classical
  have hdet_open : IsOpen (U ∩ {x : E | (fderiv ℝ T x).det ≠ 0}) := by
    have hcont_fderiv : ContinuousOn (fderiv ℝ T) U :=
      hT.continuousOn_fderiv_of_isOpen hU (by simp)
    have hcont : ContinuousOn (fun x => (fderiv ℝ T x).det) U :=
      ContinuousLinearMap.continuous_det.comp_continuousOn hcont_fderiv
    exact hcont.isOpen_inter_preimage hU isOpen_ne
  have hlocal_inj : ∀ x ∈ K, ∃ u ∈ 𝓝 x, Set.InjOn T u := by
    intro x hx
    have hxU : x ∈ U := hKU hx
    have hTx : ContDiffAt ℝ (⊤ : ℕ∞) T x := hT.contDiffAt (hU.mem_nhds hxU)
    obtain ⟨L, hL⟩ := exists_continuousLinearEquiv_of_det_ne_zero (hlocal x hx)
    have hderiv : HasFDerivAt T (L : E →L[ℝ] E) x := by
      rw [hL]
      exact (hTx.differentiableAt (by simp)).hasFDerivAt
    have hstrict : HasStrictFDerivAt T (L : E →L[ℝ] E) x :=
      hTx.hasStrictFDerivAt hderiv (by simp)
    let e := hstrict.toOpenPartialHomeomorph T
    refine ⟨e.source, e.open_source.mem_nhds ?_, ?_⟩
    · simpa [e] using hstrict.mem_toOpenPartialHomeomorph_source
    · simpa [e] using e.injOn
  obtain ⟨t, htK, ht_inj⟩ := Set.InjOn.exists_mem_nhdsSet hinj hK
    (fun x hx => hT.continuousOn.continuousAt (hU.mem_nhds (hKU hx))) hlocal_inj
  obtain ⟨W0, hW0_open, hK_W0, hW0_t⟩ := mem_nhdsSet_iff_exists.mp htK
  refine ⟨W0 ∩ (U ∩ {x : E | (fderiv ℝ T x).det ≠ 0}), ?_, ?_, ?_, ?_, ?_⟩
  · exact hW0_open.inter hdet_open
  · intro x hx
    exact ⟨hK_W0 hx, hKU hx, hlocal x hx⟩
  · intro x hx
    exact hx.2.1
  · intro x hx y hy hxy
    exact ht_inj (hW0_t hx.1) (hW0_t hy.1) hxy
  · intro x hx
    exact hx.2.2

private lemma exists_pos_le_abs_det_of_compact
    {U K : Set E} (hU : IsOpen U) {T : E → E}
    (hT : ContDiffOn ℝ (⊤ : ℕ∞) T U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hdet : ∀ x ∈ K, (fderiv ℝ T x).det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ |(fderiv ℝ T x).det| := by
  classical
  by_cases hKne : K.Nonempty
  swap
  · refine ⟨1, one_pos, ?_⟩
    intro x hx
    exact absurd ⟨x, hx⟩ hKne
  have hcont_fderiv : ContinuousOn (fderiv ℝ T) K :=
    (hT.continuousOn_fderiv_of_isOpen hU (by simp)).mono hKU
  have hcont : ContinuousOn (fun x => |(fderiv ℝ T x).det|) K :=
    (continuous_abs.comp ContinuousLinearMap.continuous_det).comp_continuousOn hcont_fderiv
  obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hKne hcont
  have hx0pos : 0 < |(fderiv ℝ T x0).det| := abs_pos.mpr (hdet x0 hx0)
  exact ⟨|(fderiv ℝ T x0).det|, hx0pos, fun x hx => hmin hx⟩


theorem exists_smoothDiffeoBoundedAtOrder_of_compact_localDiffeomorph
    {k : ℕ} {U V : Set E}
    (hU : IsOpen U) {T : E → E} (hT : ContDiffOn ℝ (⊤ : ℕ∞) T U)
    (hTU : Set.MapsTo T U V) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    (hinj : Set.InjOn T K) (hlocal : ∀ x ∈ K, (fderiv ℝ T x).det ≠ 0) :
    ∃ U0 V0 : Set E, IsOpen U0 ∧ IsOpen V0 ∧ K ⊆ U0 ∧ U0 ⊆ U ∧
      T '' K ⊆ V0 ∧ V0 ⊆ V ∧
      ∃ Φ : Chart.ChartTransition.TransitionDiffeo.SmoothDiffeoBoundedAtOrder d U0 V0 k,
        (∀ x ∈ U0, Φ.toFun x = T x) ∧ ∀ x ∈ K, Φ.toFun x = T x := by
  classical
  obtain ⟨W, hW_open, hK_W, hW_U, hT_inj_W, hdet_W⟩ :=
    exists_open_injOn_det_ne_zero_of_compact hU hT hK hKU hinj hlocal
  obtain ⟨e, hsource, htarget, heq, _he_smooth, he_symm_smooth⟩ :=
    DifferentialGeometry.Analysis.exists_smooth_openPartialHomeomorph_of_injOn_det_ne_zero
      hW_open (hT.mono hW_U) hT_inj_W hdet_W
  obtain ⟨δ, η, hδ_pos, _hδ_subset, hη_smooth, hη_compact, _hη_range, hη_one, hη_support⟩ :=
    exists_smooth_cutoff_with_neighborhood (d := d) hK hU hKU
  let Text : E → E := fun y => η y • T y
  have hText_on : ContDiffOn ℝ (⊤ : ℕ∞) Text U := hη_smooth.contDiffOn.smul hT
  have hText_support_η : Function.support Text ⊆ tsupport η := by
    intro y hy
    by_contra hnot
    have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport hnot
    apply hy
    simp [Text, hη0]
  have hText_tsupport_sub : tsupport Text ⊆ U := by
    refine (closure_mono hText_support_η).trans ?_
    rw [(isClosed_tsupport η).closure_eq]
    exact hη_support
  have hText_smooth : ContDiff ℝ (⊤ : ℕ∞) Text :=
    hText_on.contDiff_of_tsupport_subset hU hText_tsupport_sub
  have hText_compact : HasCompactSupport Text :=
    HasCompactSupport.of_support_subset_isCompact hη_compact hText_support_η
  obtain ⟨εW, hεW_pos, hεW_sub⟩ := hK.exists_thickening_subset_open hW_open hK_W
  let ε : ℝ := min εW δ / 2
  have hε_pos : 0 < ε := by
    dsimp [ε]
    positivity
  have hε_le_W : ε ≤ εW := by
    dsimp [ε]
    have hmin : min εW δ ≤ εW := min_le_left _ _
    linarith
  have hε_lt_W : ε < εW := by
    dsimp [ε]
    have : 0 < min εW δ := lt_min hεW_pos hδ_pos
    have hmin : min εW δ ≤ εW := min_le_left _ _
    linarith
  have hε_le_δ : ε ≤ δ := by
    dsimp [ε]
    have hmin : min εW δ ≤ δ := min_le_right _ _
    linarith
  let U0 : Set E := Metric.thickening ε K
  have hU0_open : IsOpen U0 := Metric.isOpen_thickening
  have hK_U0 : K ⊆ U0 := Metric.self_subset_thickening hε_pos K
  have hU0_closure_W : closure U0 ⊆ W := by
    refine (Metric.closure_thickening_subset_cthickening ε K).trans ?_
    exact (Metric.cthickening_subset_thickening' hεW_pos hε_lt_W K).trans hεW_sub
  have hU0_W : U0 ⊆ W := subset_closure.trans hU0_closure_W
  have hη_one_U0 : ∀ x ∈ U0, η x = 1 := by
    intro x hx
    refine hη_one x ?_
    exact (Metric.cthickening_mono hε_le_δ K)
      ((Metric.thickening_subset_cthickening ε K) hx)
  have hText_eq_U0 : ∀ x ∈ U0, Text x = T x := by
    intro x hx
    simp [Text, hη_one_U0 x hx]
  have hU0_inj : Set.InjOn T U0 := hT_inj_W.mono hU0_W
  have hU0_det : ∀ x ∈ U0, (fderiv ℝ T x).det ≠ 0 := fun x hx => hdet_W x (hU0_W hx)
  let V1 : Set E := T '' U0
  have hT_U0_smooth : ContDiffOn ℝ (⊤ : ℕ∞) T U0 := hT.mono (hU0_W.trans hW_U)
  have hV1_open : IsOpen V1 := by
    obtain ⟨e0, _hsrc0, htgt0, _heq0, _he0, _he0inv⟩ :=
      DifferentialGeometry.Analysis.exists_smooth_openPartialHomeomorph_of_injOn_det_ne_zero
        hU0_open hT_U0_smooth hU0_inj hU0_det
    change IsOpen (T '' U0)
    rw [← htgt0]
    exact e0.open_target
  have hTK_compact : IsCompact (T '' K) :=
    hK.image_of_continuousOn (hT.continuousOn.mono hKU)
  have hTK_V1 : T '' K ⊆ V1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hK_U0 hx, rfl⟩
  obtain ⟨εV, hεV_pos, hεV_sub⟩ := hTK_compact.exists_thickening_subset_open hV1_open hTK_V1
  let V0 : Set E := Metric.thickening (εV / 2) (T '' K)
  have hV0_open : IsOpen V0 := Metric.isOpen_thickening
  have hTK_V0 : T '' K ⊆ V0 :=
    Metric.self_subset_thickening (half_pos hεV_pos) (T '' K)
  have hV0_closure_V1 : closure V0 ⊆ V1 := by
    refine (Metric.closure_thickening_subset_cthickening (εV / 2) (T '' K)).trans ?_
    exact (Metric.cthickening_subset_thickening' hεV_pos
      (half_lt_self hεV_pos) (T '' K)).trans hεV_sub
  have hV0_V1 : V0 ⊆ V1 := subset_closure.trans hV0_closure_V1
  have : V0 ⊆ e.target := by
    rw [htarget]
    exact hV0_V1.trans (Set.image_mono hU0_W)
  have hV0_closure_compact : IsCompact (closure V0) :=
    (hTK_compact.cthickening (r := εV / 2)).of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening (εV / 2) (T '' K))
  have hV0_closure_target : closure V0 ⊆ e.target := by
    rw [htarget]
    exact hV0_closure_V1.trans (Set.image_mono hU0_W)
  obtain ⟨_δχ, χ, _hδχ, _hδχ_sub, hχ_smooth, hχ_compact, _hχ_range, hχ_one, hχ_support⟩ :=
    exists_smooth_cutoff_with_neighborhood (d := d) hV0_closure_compact e.open_target
      hV0_closure_target
  let invExt : E → E := fun y => χ y • e.symm y
  have hχ_one_V0 : ∀ y ∈ V0, χ y = 1 := by
    intro y hy
    exact hχ_one y ((Metric.self_subset_cthickening (closure V0) (subset_closure hy)))
  have hInv_on : ContDiffOn ℝ (⊤ : ℕ∞) invExt e.target := by
    exact hχ_smooth.contDiffOn.smul he_symm_smooth
  have hInv_support_χ : Function.support invExt ⊆ tsupport χ := by
    intro y hy
    exact subset_tsupport χ (by
      intro hχ0
      exact hy (by simp [invExt, hχ0]))
  have hInv_tsupport_target : tsupport invExt ⊆ e.target := by
    refine (closure_mono hInv_support_χ).trans ?_
    rw [(isClosed_tsupport χ).closure_eq]
    exact hχ_support
  have hInv_smooth : ContDiff ℝ (⊤ : ℕ∞) invExt :=
    hInv_on.contDiff_of_tsupport_subset e.open_target hInv_tsupport_target
  have hInv_compact : HasCompactSupport invExt :=
    HasCompactSupport.of_support_subset_isCompact hχ_compact (by
      intro y hy
      exact subset_tsupport χ (by
        intro hχ0
        exact hy (by simp [invExt, hχ0])))
  obtain ⟨MT, hMT_pos, hMT⟩ :=
    Chart.ChartTransition.iter_deriv_bound_of_eq_const_offCompactSupport_atOrder (d := d)
      hText_smooth (y₀ := 0) (by simpa using hText_compact) k
  obtain ⟨MI, hMI_pos, hMI⟩ :=
    Chart.ChartTransition.exists_iter_deriv_bound_of_smooth_compactSupport_atOrder (d := d) hInv_smooth hInv_compact k
  let Mbd : ℝ := max MT MI + 1
  have hMbd_pos : 0 < Mbd := by
    dsimp [Mbd]
    positivity
  have hText_bound : ∀ i ≤ k, ∀ x : E, ‖iteratedFDeriv ℝ i Text x‖ ≤ Mbd := by
    intro i hi x
    have h1 := hMT i hi x
    have h2 : MT ≤ Mbd := by
      dsimp [Mbd]
      have : MT ≤ max MT MI := le_max_left _ _
      linarith
    exact h1.trans h2
  have hInv_bound : ∀ i ≤ k, ∀ x : E, ‖iteratedFDeriv ℝ i invExt x‖ ≤ Mbd := by
    intro i hi x
    have h1 := hMI i hi x
    have h2 : MI ≤ Mbd := by
      dsimp [Mbd]
      have : MI ≤ max MT MI := le_max_right _ _
      linarith
    exact h1.trans h2
  have hU0_closure_compact : IsCompact (closure U0) :=
    (hK.cthickening (r := ε)).of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening ε K)
  have hU0_closure_W : closure U0 ⊆ W := hU0_closure_W
  have hU0_closure_det : ∀ x ∈ closure U0, (fderiv ℝ T x).det ≠ 0 :=
    fun x hx => hdet_W x (hU0_closure_W hx)
  obtain ⟨c, hc, hc_lower⟩ :=
    exists_pos_le_abs_det_of_compact hU hT hU0_closure_compact
      (hU0_closure_W.trans hW_U) hU0_closure_det
  let U0s : Set E := U0 ∩ Text ⁻¹' V0
  have hU0s_open : IsOpen U0s := hU0_open.inter (hV0_open.preimage hText_smooth.continuous)
  have hK_U0s : K ⊆ U0s := by
    intro x hx
    refine ⟨hK_U0 hx, ?_⟩
    change Text x ∈ V0
    rw [hText_eq_U0 x (hK_U0 hx)]
    exact hTK_V0 ⟨x, hx, rfl⟩
  have hText_maps : Set.MapsTo Text U0s V0 := fun x hx => hx.2
  have hText_inj : Set.InjOn Text U0s := by
    intro x hx y hy hxy
    exact hU0_inj hx.1 hy.1 (by
      rw [← hText_eq_U0 x hx.1, ← hText_eq_U0 y hy.1]
      exact hxy)
  have hText_surj : Set.SurjOn Text U0s V0 := by
    intro y hy
    have hyV1 : y ∈ V1 := hV0_V1 hy
    rcases hyV1 with ⟨x, hxU0, hxy⟩
    refine ⟨x, ?_, ?_⟩
    · refine ⟨hxU0, ?_⟩
      change Text x ∈ V0
      rw [hText_eq_U0 x hxU0, hxy]
      exact hy
    · rw [hText_eq_U0 x hxU0]
      exact hxy
  have hText_bij : Set.BijOn Text U0s V0 := ⟨hText_maps, hText_inj, hText_surj⟩
  have hInv_maps : Set.MapsTo invExt V0 U0s := by
    intro y hy
    rcases hText_surj hy with ⟨x, hx, hxy⟩
    have hxW : x ∈ W := hU0_W hx.1
    have hTx : T x = y := by
      rw [← hText_eq_U0 x hx.1]
      exact hxy
    have hInv_eq : invExt y = x := by
      rw [show invExt y = e.symm y by simp [invExt, hχ_one_V0 y hy]]
      rw [← hTx, ← heq]
      exact e.left_inv (hsource ▸ hxW)
    rw [hInv_eq]
    exact hx
  have hright : Set.RightInvOn invExt Text V0 := by
    intro y hy
    have hyV1 : y ∈ V1 := hV0_V1 hy
    rcases hyV1 with ⟨x, hxU0, hxy⟩
    have hxW : x ∈ W := hU0_W hxU0
    have hsymm : e.symm y = x := by
      rw [← hxy, ← heq]
      exact e.left_inv (hsource ▸ hxW)
    have hinv : invExt y = x := by
      simp [invExt, hχ_one_V0 y hy, hsymm]
    rw [hinv, ← hxy, hText_eq_U0 x hxU0]
  have hleft : Set.LeftInvOn invExt Text U0s := by
    intro x hx
    have hy : Text x ∈ V0 := hText_maps hx
    have hinv_mem : invExt (Text x) ∈ U0s := hInv_maps hy
    have hright_x : Text (invExt (Text x)) = Text x := hright hy
    exact hText_inj hinv_mem hx hright_x
  have hInv_inj : Set.InjOn invExt V0 := by
    intro y hy z hz hyz
    rw [← hright hy, ← hright hz, hyz]
  have hInv_surj : Set.SurjOn invExt V0 U0s := by
    intro x hx
    exact ⟨Text x, hText_maps hx, hleft hx⟩
  have hInv_bij : Set.BijOn invExt V0 U0s := ⟨hInv_maps, hInv_inj, hInv_surj⟩
  have hjac : ∀ x ∈ U0s, c ≤ |(fderiv ℝ Text x).det| := by
    intro x hx
    have heq_nhds : Text =ᶠ[𝓝 x] T := by
      filter_upwards [hU0_open.mem_nhds hx.1] with y hy using hText_eq_U0 y hy
    rw [heq_nhds.fderiv_eq]
    exact hc_lower x (subset_closure hx.1)
  let Φ : Chart.ChartTransition.TransitionDiffeo.SmoothDiffeoBoundedAtOrder d U0s V0 k :=
    Chart.ChartTransition.TransitionDiffeo.SmoothDiffeoBoundedAtOrder.mkFromConcrete (d := d) Text invExt
      hText_smooth hInv_smooth hText_bij hInv_bij hleft hright
      Mbd hMbd_pos hText_bound hInv_bound c hc hjac
  have hU0s_U : U0s ⊆ U := fun x hx => hW_U (hU0_W hx.1)
  have hV0_V : V0 ⊆ V := by
    intro y hy
    rcases hV0_V1 hy with ⟨x, hxU0, rfl⟩
    exact hTU (hW_U (hU0_W hxU0))
  refine ⟨U0s, V0, hU0s_open, hV0_open, hK_U0s, hU0s_U, ?_, hV0_V, Φ, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hTK_V0 ⟨x, hx, rfl⟩
  · intro x hx
    exact hText_eq_U0 x hx.1
  · intro x hx
    exact hText_eq_U0 x (hK_U0 hx)

lemma det_ne_zero_of_eventually_left_inverse
    {T S : E → E} {y : E}
    (hT : DifferentiableAt ℝ T y) (hS : DifferentiableAt ℝ S (T y))
    (hleft : (fun z => S (T z)) =ᶠ[𝓝 y] (fun z => z)) :
    (fderiv ℝ T y).det ≠ 0 := by
  have hcomp : fderiv ℝ (fun z => S (T z)) y =
      (fderiv ℝ S (T y)).comp (fderiv ℝ T y) :=
    fderiv_comp y hS hT
  have hid : fderiv ℝ (fun z => S (T z)) y = ContinuousLinearMap.id ℝ E := by
    rw [hleft.fderiv_eq]
    exact fderiv_fun_id
  have hcomp_eq : (fderiv ℝ S (T y)).comp (fderiv ℝ T y) =
      ContinuousLinearMap.id ℝ E := by
    rw [← hcomp]
    exact hid
  have hdet : (fderiv ℝ S (T y)).det * (fderiv ℝ T y).det = 1 := by
    have hlin :
        (((fderiv ℝ S (T y)).comp (fderiv ℝ T y)) : E →ₗ[ℝ] E) =
          ((fderiv ℝ S (T y) : E →ₗ[ℝ] E).comp
            (fderiv ℝ T y : E →ₗ[ℝ] E)) := rfl
    have hdetid : ((ContinuousLinearMap.id ℝ E) : E →ₗ[ℝ] E).det = 1 := by
      change LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) = 1
      exact LinearMap.det_id
    have hcompdet :
        LinearMap.det (((fderiv ℝ S (T y)).comp (fderiv ℝ T y)) : E →ₗ[ℝ] E) =
          LinearMap.det ((ContinuousLinearMap.id ℝ E) : E →ₗ[ℝ] E) := by
      rw [hcomp_eq]
    rw [hlin, LinearMap.det_comp, hdetid] at hcompdet
    exact hcompdet
  intro hzero
  rw [hzero, mul_zero] at hdet
  exact zero_ne_one hdet


end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry
