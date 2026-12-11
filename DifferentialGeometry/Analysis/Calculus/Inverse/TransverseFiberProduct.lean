module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
public import DifferentialGeometry.Analysis.Calculus.Inverse.LocalSubmersion

public section

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

omit [FiniteDimensional ℝ G] in
private theorem exists_open_injective_fderiv
    {f : E → G} {A : Set E} {a : E}
    (hA : IsOpen A) (ha : a ∈ A) (hf : ContDiffOn ℝ ∞ f A)
    (hi : Function.Injective (fderiv ℝ f a)) :
    ∃ V : Set E, IsOpen V ∧ a ∈ V ∧ V ⊆ A ∧
      ∀ x ∈ V, Function.Injective (fderiv ℝ f x) := by
  have hn : {x | Function.Injective (fderiv ℝ f x)} ∈ 𝓝 a :=
    ((hf.contDiffAt (hA.mem_nhds ha)).continuousAt_fderiv (by simp)).preimage_mem_nhds
      (ContinuousLinearMap.isOpen_injective.mem_nhds hi)
  obtain ⟨V, hV, hVo, haV⟩ := mem_nhds_iff.mp (Filter.inter_mem (hA.mem_nhds ha) hn)
  exact ⟨V, hVo, haV, fun x hx => (hV hx).1, fun x hx => (hV hx).2⟩

theorem exists_local_transverse_fiber_curve
    {f : E → G} {g : F → G} {A : Set E} {B : Set F}
    {a : E} {b : F}
    (hA : IsOpen A) (hB : IsOpen B) (ha : a ∈ A) (hb : b ∈ B)
    (hf : ContDiffOn ℝ ∞ f A) (hg : ContDiffOn ℝ ∞ g B)
    (heq : f a = g b)
    (hfi : Function.Injective (fderiv ℝ f a))
    (hgi : Function.Injective (fderiv ℝ g b))
    (htrans : Function.Surjective
      ((fderiv ℝ f a).coprod (-(fderiv ℝ g b))))
    (hdim : Module.finrank ℝ E + Module.finrank ℝ F =
      Module.finrank ℝ G + 1) :
    ∃ (r : ℝ) (W : Set (E × F)) (c : ℝ → E × F),
      0 < r ∧ IsOpen W ∧ (a, b) ∈ W ∧ W ⊆ A ×ˢ B ∧
      ContDiffOn ℝ ∞ c (Set.Ioo (-r) r) ∧ c 0 = (a, b) ∧
      (∀ t ∈ Set.Ioo (-r) r,
        c t ∈ W ∧ f (c t).1 = g (c t).2) ∧
      (∀ z ∈ W,
        f z.1 = g z.2 ↔
          ∃! t : ℝ, t ∈ Set.Ioo (-r) r ∧ c t = z) ∧
      Set.InjOn c (Set.Ioo (-r) r) ∧
      (∀ t ∈ Set.Ioo (-r) r,
        deriv (fun s : ℝ => (c s).1) t ≠ 0 ∧
        deriv (fun s : ℝ => (c s).2) t ≠ 0) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨A₀, hA₀, ha₀, hA₀A, hiA₀⟩ := exists_open_injective_fderiv hA ha hf hfi
  obtain ⟨B₀, hB₀, hb₀, hB₀B, hiB₀⟩ := exists_open_injective_fderiv hB hb hg hgi
  let H : E × F → G := fun z => f z.1 - g z.2
  let L : E × F →L[ℝ] G := (fderiv ℝ f a).coprod (-(fderiv ℝ g b))
  have hH : ContDiffOn ℝ ∞ H (A₀ ×ˢ B₀) :=
    ((hf.mono hA₀A).comp contDiffOn_fst Set.mapsTo_fst_prod).sub
      ((hg.mono hB₀B).comp contDiffOn_snd (fun _ hz => hz.2))
  have hL : HasFDerivAt H L (a, b) := by
    have hLeq : L = (fderiv ℝ f a).comp (ContinuousLinearMap.fst ℝ E F) -
        (fderiv ℝ g b).comp (ContinuousLinearMap.snd ℝ E F) := by
      apply ContinuousLinearMap.ext
      intro z
      change fderiv ℝ f a z.1 + -(fderiv ℝ g b z.2) =
        fderiv ℝ f a z.1 - fderiv ℝ g b z.2
      exact (sub_eq_add_neg _ _).symm
    rw [hLeq]
    exact (((hf.contDiffAt (hA.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt.comp
      (a, b) hasFDerivAt_fst).sub
      (((hg.contDiffAt (hB.mem_nhds hb)).differentiableAt (by simp)).hasFDerivAt.comp
        (a, b) hasFDerivAt_snd)
  have hsplit : L.HasRightInverse :=
    ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional htrans
  obtain ⟨e, heab, heAB, hesm, heism, hefst, heproj⟩ :=
    exists_localProjection_of_hasRightInverse hH (hA₀.prod hB₀) ⟨ha₀, hb₀⟩ hL hsplit
  let Q := ContinuousLinearEquiv.equivOfRightInverse L hsplit.rightInverse
    hsplit.rightInverse_rightInverse
  have hkdim : Module.finrank ℝ ℝ = Module.finrank ℝ L.ker := by
    have hQ := Q.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod] at hQ
    rw [Module.finrank_self]
    omega
  let η : ℝ ≃L[ℝ] L.ker := ContinuousLinearEquiv.ofFinrankEq hkdim
  let k₀ : L.ker := (e (a, b)).2
  let φ : ℝ → G × L.ker := fun t => (0, k₀ + η t)
  let T : G × L.ker → ℝ := fun z => η.symm (z.2 - k₀)
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.prodMk (contDiff_const.add η.contDiff)
  have hT : Continuous T := η.symm.continuous.comp (continuous_snd.sub continuous_const)
  have hfirst : (e (a, b)).1 = 0 := by
    rw [hefst]
    exact sub_eq_zero.mpr heq
  have hφzero : φ 0 = e (a, b) := by
    apply Prod.ext
    · exact hfirst.symm
    · simp [φ, k₀]
  have hpre : φ ⁻¹' e.target ∈ 𝓝 (0 : ℝ) :=
    hφ.continuous.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds (hφzero.symm ▸ e.map_source heab))
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hpre
  have hφmem (t : ℝ) (ht : t ∈ Ioo (-r) r) : φ t ∈ e.target := by
    apply hrsub
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt, Set.mem_Ioo] using ht
  have hTφ (t : ℝ) : T (φ t) = t := by simp [T, φ]
  have hφT (z : E × F) (hz : (e z).1 = 0) : φ (T (e z)) = e z := by
    apply Prod.ext
    · exact hz.symm
    · change k₀ + η (η.symm ((e z).2 - k₀)) = (e z).2
      rw [η.apply_symm_apply]
      abel
  let W : Set (E × F) := e.source ∩ e ⁻¹' (T ⁻¹' Ioo (-r) r)
  let c : ℝ → E × F := fun t => e.symm (φ t)
  have hWo : IsOpen W := e.isOpen_inter_preimage (isOpen_Ioo.preimage hT)
  have habW : (a, b) ∈ W := by
    refine ⟨heab, ?_⟩
    change T (e (a, b)) ∈ Ioo (-r) r
    rw [← hφzero, hTφ]
    exact ⟨neg_neg_of_pos hr, hr⟩
  have hWAB : W ⊆ A ×ˢ B := fun _ hz =>
    ⟨hA₀A (heAB hz.1).1, hB₀B (heAB hz.1).2⟩
  have hcsm : ContDiffOn ℝ ∞ c (Ioo (-r) r) :=
    heism.comp hφ.contDiffOn hφmem
  have hec (t : ℝ) (ht : t ∈ Ioo (-r) r) : e (c t) = φ t :=
    e.right_inv (hφmem t ht)
  have hcW (t : ℝ) (ht : t ∈ Ioo (-r) r) : c t ∈ W := by
    refine ⟨e.map_target (hφmem t ht), ?_⟩
    change T (e (c t)) ∈ Ioo (-r) r
    rwa [hec t ht, hTφ]
  have hcfiber (t : ℝ) (ht : t ∈ Ioo (-r) r) : f (c t).1 = g (c t).2 := by
    apply sub_eq_zero.mp
    exact heproj (φ t) (hφmem t ht)
  have hcT (t : ℝ) (ht : t ∈ Ioo (-r) r) : T (e (c t)) = t := by
    rw [hec t ht, hTφ]
  have hchar (z : E × F) (hz : z ∈ W) :
      f z.1 = g z.2 ↔ ∃! t : ℝ, t ∈ Ioo (-r) r ∧ c t = z := by
    constructor
    · intro hfg
      have hzfirst : (e z).1 = 0 := by
        rw [hefst]
        exact sub_eq_zero.mpr hfg
      refine ⟨T (e z), ⟨hz.2, ?_⟩, ?_⟩
      · change e.symm (φ (T (e z))) = z
        rw [hφT z hzfirst]
        exact e.left_inv hz.1
      · intro t ht
        exact (hcT t ht.1).symm.trans (congrArg (fun y => T (e y)) ht.2)
    · rintro ⟨t, ⟨ht, rfl⟩, _⟩
      exact hcfiber t ht
  have hcinj : InjOn c (Ioo (-r) r) := by
    intro s hs t ht hst
    exact (hcT s hs).symm.trans ((congrArg (fun z => T (e z)) hst).trans (hcT t ht))
  refine ⟨r, W, c, hr, hWo, habW, hWAB, hcsm, ?_,
    fun t ht => ⟨hcW t ht, hcfiber t ht⟩, hchar, hcinj, ?_⟩
  · change e.symm (φ 0) = (a, b)
    rw [hφzero]
    exact e.left_inv heab
  · intro t ht
    have hct : HasDerivAt c (deriv c t) t :=
      ((hcsm.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
    have hedt := ((hesm.contDiffAt (e.open_source.mem_nhds (hcW t ht).1)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hct
    have heqnear : φ =ᶠ[𝓝 t] fun s => e (c s) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (hec s hs).symm
    have hφdt : HasDerivAt φ ((0 : G), η 1) t := by
      simpa only [φ, Pi.add_apply, ContinuousLinearEquiv.coe_coe, zero_add] using
        (hasDerivAt_const t (0 : G)).prodMk
          ((hasDerivAt_const t k₀).add η.toContinuousLinearMap.hasDerivAt)
    have hcne : deriv c t ≠ 0 := by
      intro hzero
      have hh := (hedt.congr_of_eventuallyEq heqnear).unique hφdt
      rw [hzero, map_zero] at hh
      have hη : η 1 = 0 := (congrArg Prod.snd hh).symm
      exact one_ne_zero (η.injective (hη.trans (map_zero η).symm))
    have hα : HasDerivAt (fun s : ℝ => (c s).1) (deriv c t).1 t := by
      simpa only [ContinuousLinearMap.coe_fst', Function.comp_def] using
        (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt t hct
    have hβ : HasDerivAt (fun s : ℝ => (c s).2) (deriv c t).2 t := by
      simpa only [ContinuousLinearMap.coe_snd', Function.comp_def] using
        (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt t hct
    have hctp := heAB (hcW t ht).1
    have hfd := ((hf.contDiffAt (hA.mem_nhds (hA₀A hctp.1))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hα
    have hgd := ((hg.contDiffAt (hB.mem_nhds (hB₀B hctp.2))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hβ
    have hnear : (fun s => g (c s).2) =ᶠ[𝓝 t] fun s => f (c s).1 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (hcfiber s hs).symm
    have hvel := (hfd.congr_of_eventuallyEq hnear).unique hgd
    constructor
    · rw [hα.deriv]
      intro hz
      have hz₂ : (deriv c t).2 = 0 := (hiB₀ _ hctp.2) (by
        simpa only [hz, map_zero] using hvel.symm)
      exact hcne (Prod.ext hz hz₂)
    · rw [hβ.deriv]
      intro hz
      have hz₁ : (deriv c t).1 = 0 := (hiA₀ _ hctp.1) (by
        simpa only [hz, map_zero] using hvel)
      exact hcne (Prod.ext hz₁ hz)

end DifferentialGeometry.Analysis

end

section GraphTransversality

set_option autoImplicit false

noncomputable section

theorem DifferentialGeometry.Analysis.surjective_coprod_graphs_of_ne
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : V →L[ℝ] E) (N : E) (ℓ₁ ℓ₂ : V →L[ℝ] ℝ)
    (hspan : ∀ v : E, ∃ (w : V) (t : ℝ), v = L w + t • N)
    (hne : ℓ₁ ≠ ℓ₂) :
    Function.Surjective
      ((L + ℓ₁.smulRight N).coprod (-(L + ℓ₂.smulRight N))) := by
  have hnonzero : (ℓ₁ - ℓ₂).toLinearMap ≠ 0 := by
    intro hzero
    apply hne
    apply ContinuousLinearMap.ext
    intro w
    have hw := LinearMap.congr_fun hzero w
    change ℓ₁ w - ℓ₂ w = 0 at hw
    exact sub_eq_zero.mp hw
  have hsurj : Function.Surjective (ℓ₁ - ℓ₂) :=
    surjective_of_ne_zero_of_finrank_eq_one (K := ℝ) (A := ℝ)
      (f := (ℓ₁ - ℓ₂).toLinearMap) (by simp) hnonzero
  intro v
  obtain ⟨w, t, hv⟩ := hspan v
  obtain ⟨z, hz⟩ := hsurj (t - ℓ₁ w)
  change ℓ₁ z - ℓ₂ z = t - ℓ₁ w at hz
  have hscalar : ℓ₁ (w + z) = t + ℓ₂ z := by
    rw [map_add, (sub_eq_iff_eq_add).mp hz, ← add_assoc, add_sub_cancel]
  have hsum : L (w + z) + ℓ₁ (w + z) • N = v + (L z + ℓ₂ z • N) := by
    rw [map_add, hscalar, add_smul, hv]
    exact add_add_add_comm _ _ _ _
  refine ⟨(w + z, z), ?_⟩
  change (L (w + z) + ℓ₁ (w + z) • N) + -(L z + ℓ₂ z • N) = v
  rw [hsum, add_neg_cancel_right]

end

end GraphTransversality

section Transversality

set_option autoImplicit false

open Set Filter

noncomputable section

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem uniform_taylor_bound {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [ProperSpace E] {φ : E → F'} {W : Set E} (hW : IsOpen W) (hφ : ContDiffOn ℝ 2 φ W) {K : Set E}
    (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ y ∈ K, ∀ z : E, ‖z - y‖ ≤ r →
      z ∈ W ∧ ‖φ z - φ y - fderiv ℝ φ y (z - y)‖ ≤ C * ‖z - y‖ ^ 2 ∧
        ‖fderiv ℝ φ z - fderiv ℝ φ y‖ ≤ C * ‖z - y‖ := by
  obtain ⟨r, hr, hrW⟩ := hK.exists_cthickening_subset_open hW hKW
  set T : Set E := Metric.cthickening r K with hTdef
  have hTc : IsCompact T := hK.cthickening
  have hD1 : ContDiffOn ℝ 1 (fderiv ℝ φ) W := hφ.fderiv_of_isOpen hW (by norm_num)
  have hD2c : ContinuousOn (fderiv ℝ (fderiv ℝ φ)) W :=
    hD1.continuousOn_fderiv_of_isOpen hW le_rfl
  obtain ⟨M, hM⟩ := hTc.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ φ)) (hD2c.mono hrW)
  have hφd : ∀ x ∈ W, DifferentiableAt ℝ φ x := fun x hx =>
    ((hφ.differentiableOn (by norm_num)) x hx).differentiableAt (hW.mem_nhds hx)
  have hDd : ∀ x ∈ W, DifferentiableAt ℝ (fderiv ℝ φ) x := fun x hx =>
    ((hD1.differentiableOn one_ne_zero) x hx).differentiableAt (hW.mem_nhds hx)
  refine ⟨r, max M 0, hr, le_max_right _ _, ?_⟩
  intro y hy z hz
  have hball : Metric.closedBall y r ⊆ W :=
    (Metric.closedBall_subset_cthickening hy r).trans hrW
  have hballT : Metric.closedBall y r ⊆ T := Metric.closedBall_subset_cthickening hy r
  have hyB : y ∈ Metric.closedBall y r := Metric.mem_closedBall_self hr.le
  have hzB : z ∈ Metric.closedBall y r := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hz
  have hDlip : ∀ x ∈ Metric.closedBall y r,
      ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ max M 0 * ‖x - y‖ := by
    intro x hx
    exact (convex_closedBall y r).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => hDd w (hball hw))
      (fun w hw => (hM w (hballT hw)).trans (le_max_left _ _)) hyB hx
  refine ⟨hball hzB, ?_, hDlip z hzB⟩
  set ρ : ℝ := ‖z - y‖ with hρ
  have hsub : Metric.closedBall y ρ ⊆ Metric.closedBall y r :=
    _root_.Metric.closedBall_subset_closedBall hz
  have hyρ : y ∈ Metric.closedBall y ρ := Metric.mem_closedBall_self (norm_nonneg _)
  have hzρ : z ∈ Metric.closedBall y ρ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
  have key := (convex_closedBall y ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun x => φ x - fderiv ℝ φ y x) (f' := fun x => fderiv ℝ φ x - fderiv ℝ φ y)
    (C := max M 0 * ρ)
    (fun x hx => (((hφd x (hball (hsub hx))).hasFDerivAt).sub
      (fderiv ℝ φ y).hasFDerivAt).hasFDerivWithinAt)
    (fun x hx => by
      refine (hDlip x (hsub hx)).trans ?_
      have : ‖x - y‖ ≤ ρ := by
        have := hx; rw [Metric.mem_closedBall, dist_eq_norm] at this; exact this
      exact mul_le_mul_of_nonneg_left this (le_max_right _ _))
    hyρ hzρ
  have heq : (φ z - fderiv ℝ φ y z) - (φ y - fderiv ℝ φ y y)
      = φ z - φ y - fderiv ℝ φ y (z - y) := by
    rw [map_sub]; abel
  rw [heq] at key
  calc ‖φ z - φ y - fderiv ℝ φ y (z - y)‖ ≤ max M 0 * ρ * ‖z - y‖ := key
    _ = max M 0 * ‖z - y‖ ^ 2 := by rw [hρ]; ring


theorem exists_dist_le_mul_norm_of_transverse {E Ea Eb : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
    [NormedAddCommGroup Eb] [NormedSpace ℝ Eb]
    {N : E → ℝ} {a : E → Ea} {b : E → Eb} {σ : ℝ → E} {s₁ s₂ : ℝ} {W : Set E}
    (hW : IsOpen W) (hσc : ContinuousOn σ (Icc s₁ s₂))
    (hσW : ∀ s ∈ Icc s₁ s₂, σ s ∈ W) (hN : ContDiffOn ℝ 2 N W) (ha : ContDiffOn ℝ 2 a W)
    (hb : ContDiffOn ℝ 2 b W)
    (hσ : ∀ s ∈ Icc s₁ s₂, N (σ s) = s ∧ a (σ s) = 0 ∧ b (σ s) = 0)
    (hker : ∀ s ∈ Icc s₁ s₂, ∀ w : E, fderiv ℝ N (σ s) w = 0 → fderiv ℝ a (σ s) w = 0 →
      fderiv ℝ b (σ s) w = 0 → w = 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ y : E, N y ∈ Icc s₁ s₂ → ‖y - σ (N y)‖ ≤ r →
      y ∈ W ∧ ‖y - σ (N y)‖ ≤ C * (‖a y‖ + ‖b y‖) := by
  classical
  set K : Set E := σ '' Icc s₁ s₂ with hKdef
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hσc
  have hKW : K ⊆ W := by
    rintro _ ⟨s, hs, rfl⟩
    exact hσW s hs
  obtain ⟨rN, CN, hrN, hCN, hTN⟩ := uniform_taylor_bound hW hN hK hKW
  obtain ⟨ra, Ca, hra, hCa, hTa⟩ := uniform_taylor_bound hW ha hK hKW
  obtain ⟨rb, Cb, hrb, hCb, hTb⟩ := uniform_taylor_bound hW hb hK hKW
  have hmaps : MapsTo σ (Icc s₁ s₂) W := fun s hs => hσW s hs
  have hcN : ContinuousOn (fun s => fderiv ℝ N (σ s)) (Icc s₁ s₂) :=
    (hN.continuousOn_fderiv_of_isOpen hW (by norm_num)).comp hσc hmaps
  have hca : ContinuousOn (fun s => fderiv ℝ a (σ s)) (Icc s₁ s₂) :=
    (ha.continuousOn_fderiv_of_isOpen hW (by norm_num)).comp hσc hmaps
  have hcb : ContinuousOn (fun s => fderiv ℝ b (σ s)) (Icc s₁ s₂) :=
    (hb.continuousOn_fderiv_of_isOpen hW (by norm_num)).comp hσc hmaps
  let f : ℝ × E → ℝ := fun p =>
    ‖fderiv ℝ N (σ p.1) p.2‖ + ‖fderiv ℝ a (σ p.1) p.2‖ + ‖fderiv ℝ b (σ p.1) p.2‖
  set S : Set (ℝ × E) := Icc s₁ s₂ ×ˢ Metric.sphere (0 : E) 1 with hSdef
  have hfst : MapsTo Prod.fst S (Icc s₁ s₂) := fun p hp => hp.1
  have hcont : ContinuousOn f S := by
    have h1 := (hcN.comp continuousOn_fst hfst).clm_apply continuousOn_snd
    have h2 := (hca.comp continuousOn_fst hfst).clm_apply continuousOn_snd
    have h3 := (hcb.comp continuousOn_fst hfst).clm_apply continuousOn_snd
    exact (h1.norm.add h2.norm).add h3.norm
  have hscale : ∀ s : ℝ, ∀ w : E, w ≠ 0 → f (s, ‖w‖⁻¹ • w) = ‖w‖⁻¹ * f (s, w) := by
    intro s w _
    simp only [f, map_smul, norm_smul, norm_inv, norm_norm]
    ring
  have hsph : ∀ w : E, w ≠ 0 → ‖w‖⁻¹ • w ∈ Metric.sphere (0 : E) 1 := by
    intro w hw
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)
  have hfnn : ∀ p : ℝ × E, 0 ≤ f p := fun p => by positivity
  have hm : ∃ m : ℝ, 0 < m ∧ ∀ s ∈ Icc s₁ s₂, ∀ w : E, m * ‖w‖ ≤ f (s, w) := by
    by_cases hne : S.Nonempty
    · obtain ⟨p, hp, hmin⟩ :=
        (isCompact_Icc.prod (isCompact_sphere (0 : E) 1)).exists_isMinOn hne hcont
      have hp2 : p.2 ≠ 0 := by
        intro h0
        have := hp.2
        rw [mem_sphere_zero_iff_norm, h0, norm_zero] at this
        exact zero_ne_one this
      refine ⟨f p, ?_, ?_⟩
      · by_contra hle
        have h0 : f p = 0 := le_antisymm (not_lt.mp hle) (hfnn p)
        have n1 := norm_nonneg (fderiv ℝ N (σ p.1) p.2)
        have n2 := norm_nonneg (fderiv ℝ a (σ p.1) p.2)
        have n3 := norm_nonneg (fderiv ℝ b (σ p.1) p.2)
        have e : ‖fderiv ℝ N (σ p.1) p.2‖ + ‖fderiv ℝ a (σ p.1) p.2‖
            + ‖fderiv ℝ b (σ p.1) p.2‖ = 0 := h0
        apply hp2
        apply hker p.1 hp.1 p.2
        · exact norm_eq_zero.mp (by linarith)
        · exact norm_eq_zero.mp (by linarith)
        · exact norm_eq_zero.mp (by linarith)
      · intro s hs w
        by_cases hw : w = 0
        · subst hw
          simp only [norm_zero, mul_zero]
          exact hfnn _
        · have hmem : (s, ‖w‖⁻¹ • w) ∈ S := ⟨hs, hsph w hw⟩
          have h1 : f p ≤ f (s, ‖w‖⁻¹ • w) := hmin hmem
          rw [hscale s w hw] at h1
          have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
          calc f p * ‖w‖ ≤ (‖w‖⁻¹ * f (s, w)) * ‖w‖ :=
                mul_le_mul_of_nonneg_right h1 hwpos.le
            _ = f (s, w) := by field_simp
    · refine ⟨1, one_pos, ?_⟩
      intro s hs w
      by_cases hw : w = 0
      · subst hw
        simp only [norm_zero, mul_zero]
        exact hfnn _
      · exact absurd ⟨(s, ‖w‖⁻¹ • w), hs, hsph w hw⟩ hne
  obtain ⟨m, hm0, hmf⟩ := hm
  set D : ℝ := CN + Ca + Cb with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨min (min rN ra) (min rb (m / (2 * (D + 1)))), 2 / m, ?_, by positivity, ?_⟩
  · have : 0 < m / (2 * (D + 1)) := by positivity
    exact lt_min (lt_min hrN hra) (lt_min hrb this)
  intro y hy hyr
  set s := N y with hs
  set x := σ s with hx
  have hxK : x ∈ K := ⟨s, hy, rfl⟩
  obtain ⟨hNx, hax, hbx⟩ := hσ s hy
  have hr1 : ‖y - x‖ ≤ rN := hyr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr2 : ‖y - x‖ ≤ ra := hyr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr3 : ‖y - x‖ ≤ rb := hyr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr4 : ‖y - x‖ ≤ m / (2 * (D + 1)) :=
    hyr.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hyW, hN1, -⟩ := hTN x hxK y hr1
  obtain ⟨-, ha1, -⟩ := hTa x hxK y hr2
  obtain ⟨-, hb1, -⟩ := hTb x hxK y hr3
  refine ⟨hyW, ?_⟩
  set z := y - x with hz
  have eN : N y - N x = 0 := by rw [hNx]; exact sub_self _
  rw [eN, zero_sub, norm_neg] at hN1
  rw [hax, sub_zero] at ha1
  rw [hbx, sub_zero] at hb1
  have ha2 : ‖fderiv ℝ a x z‖ ≤ ‖a y‖ + Ca * ‖z‖ ^ 2 := by
    have : fderiv ℝ a x z = a y - (a y - fderiv ℝ a x z) := by abel
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)
  have hb2 : ‖fderiv ℝ b x z‖ ≤ ‖b y‖ + Cb * ‖z‖ ^ 2 := by
    have : fderiv ℝ b x z = b y - (b y - fderiv ℝ b x z) := by abel
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)
  have hmz : m * ‖z‖ ≤ f (s, z) := hmf s hy z
  have hfz : f (s, z) = ‖fderiv ℝ N x z‖ + ‖fderiv ℝ a x z‖ + ‖fderiv ℝ b x z‖ := rfl
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hDz : D * ‖z‖ ≤ m / 2 := by
    have h1 : D * ‖z‖ ≤ (D + 1) * ‖z‖ := by nlinarith
    have h2 : (D + 1) * ‖z‖ ≤ (D + 1) * (m / (2 * (D + 1))) :=
      mul_le_mul_of_nonneg_left hr4 (by linarith)
    have h3 : (D + 1) * (m / (2 * (D + 1))) = m / 2 := by
      field_simp
    linarith
  have hDz2 : D * ‖z‖ ^ 2 ≤ m / 2 * ‖z‖ := by
    have := mul_le_mul_of_nonneg_right hDz hz0
    nlinarith
  have hmain : m / 2 * ‖z‖ ≤ ‖a y‖ + ‖b y‖ := by
    have : m * ‖z‖ ≤ ‖a y‖ + ‖b y‖ + D * ‖z‖ ^ 2 := by
      rw [hD]; nlinarith
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
  nlinarith


end DifferentialGeometry.Analysis

end

end Transversality
