module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
public import DifferentialGeometry.Topology.Manifold.LocalExtrema

@[expose] public section

open Filter
open scoped Topology Manifold ContDiff

theorem IsLocalMax.deriv_deriv_nonpos {f : ℝ → ℝ} {x : ℝ}
    (hmax : IsLocalMax f x) (hcont : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra h
  have hpos : 0 < deriv (deriv f) x := lt_of_not_ge h
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero hcont
  have heq : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hmax, hmin] with y hle hge
    exact le_antisymm hle hge
  have hzero : deriv (deriv f) x = 0 := by
    simpa only [deriv_const', deriv_const] using heq.deriv.deriv_eq
  exact hpos.ne' hzero

theorem mem_posTangentConeAt_halfSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    (phi : E →L[Real] Real) {a : Real} {x v : E}
    (hx : phi x = a) (hv : 0 ≤ phi v) :
    v ∈ posTangentConeAt {z | a ≤ phi z} x := by
  have hconv : Convex Real {z | a ≤ phi z} :=
    convex_halfSpace_ge phi.toLinearMap.isLinear a
  have hmem : x + v ∈ {z | a ≤ phi z} := by
    simp only [Set.mem_ofPred_eq, map_add, hx]
    linarith
  have hseg := hconv.openSegment_subset (show x ∈ {z | a ≤ phi z} from hx.ge) hmem
  simpa only [add_sub_cancel_left] using sub_mem_posTangentConeAt_of_openSegment_subset hseg

theorem IsLocalMinOn.hasFDerivWithinAt_pos_of_halfSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {f : E → Real} {f' : E →L[Real] Real} (phi : E →L[Real] Real)
    {a : Real} {x v : E} (hx : phi x = a)
    (hmin : IsLocalMinOn f {z | a ≤ phi z} x)
    (hf : HasFDerivWithinAt f f' {z | a ≤ phi z} x)
    (hf' : f' ≠ 0) (hv : 0 < phi v) : 0 < f' v := by
  have hnonneg : 0 ≤ f' v := hmin.hasFDerivWithinAt_nonneg hf
    (mem_posTangentConeAt_halfSpace phi hx hv.le)
  apply lt_of_le_of_ne hnonneg
  intro hzero
  apply hf'
  ext w
  have ht : phi (w - (phi w / phi v) • v) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul]
    rw [div_mul_cancel₀ _ hv.ne']
    exact sub_self _
  have heq := hmin.hasFDerivWithinAt_eq_zero hf
    (mem_posTangentConeAt_halfSpace phi hx ht.ge)
    (mem_posTangentConeAt_halfSpace phi hx (by rw [map_neg, ht, neg_zero]))
  change f' w = 0
  simpa only [map_sub, map_smul, smul_eq_mul, ← hzero, mul_zero, sub_zero,
    Pi.zero_apply] using heq

theorem HasFDerivAt.apply_nonneg_of_eventually_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {a : E} {f' g' : E →L[ℝ] ℝ}
    (hf : HasFDerivAt f f' a) (hg : HasFDerivAt g g' a)
    (hfa : f a = 0) (hga : g a = 0)
    (hpos : ∀ᶠ x in 𝓝 a, 0 < f x → 0 ≤ g x)
    {v : E} (hv : 0 < f' v) : 0 ≤ g' v := by
  by_contra! hn
  have hc : HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
  have hfc : HasDerivAt (fun t : ℝ => f (a + t • v)) (f' v) 0 := by
    exact (show HasFDerivAt f f' (a + (0 : ℝ) • v) by simpa using hf).comp_hasDerivAt 0 hc
  have hgc : HasDerivAt (fun t : ℝ => g (a + t • v)) (g' v) 0 := by
    exact (show HasFDerivAt g g' (a + (0 : ℝ) • v) by simpa using hg).comp_hasDerivAt 0 hc
  have hfs := eventually_nhdsWithin_sign_eq_of_deriv_pos
    (hfc.deriv.symm ▸ hv) (by simpa using hfa)
  have hgs := eventually_nhdsWithin_sign_eq_of_deriv_neg
    (hgc.deriv.symm ▸ hn) (by simpa using hga)
  have hct : Tendsto (fun t : ℝ => a + t • v) (𝓝 0) (𝓝 a) := by
    simpa using hc.continuousAt.tendsto
  have hps := hct.eventually hpos
  have hboth := hfs.and (hgs.and hps)
  obtain ⟨ε, hε, hεprop⟩ := Metric.eventually_nhds_iff.mp hboth
  have ht : 0 < ε / 2 := by linarith
  have hdist : dist (ε / 2) (0 : ℝ) < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    linarith
  obtain ⟨hft, hgt, hpt⟩ := hεprop hdist
  have hfpos : 0 < f (a + (ε / 2) • v) := by
    apply sign_eq_one_iff.mp
    simpa only [sub_zero, sign_pos ht] using hft
  have hgneg : g (a + (ε / 2) • v) < 0 := by
    apply sign_eq_neg_one_iff.mp
    simpa only [zero_sub, sign_neg (neg_neg_of_pos ht)] using hgt
  exact (hpt hfpos).not_gt hgneg

private theorem continuousLinearMap_apply_pos_of_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ ψ : E →L[ℝ] ℝ) (hψ : ψ ≠ 0)
    (h : ∀ v, 0 < φ v → 0 ≤ ψ v) {v : E} (hv : 0 < φ v) : 0 < ψ v := by
  apply lt_of_le_of_ne (h v hv)
  intro heq
  have hz : ψ v = 0 := heq.symm
  apply hψ
  ext w
  let t := (|φ w| + 1) / φ v
  have ht : t * φ v = |φ w| + 1 := div_mul_cancel₀ _ hv.ne'
  have hp : 0 < φ (w + t • v) := by
    rw [map_add, map_smul, smul_eq_mul, ht]
    linarith [neg_abs_le (φ w)]
  have hn : 0 < φ (-w + t • v) := by
    rw [map_add, map_neg, map_smul, smul_eq_mul, ht]
    linarith [le_abs_self (φ w)]
  have hwp := h _ hp
  have hwn := h _ hn
  simp only [map_add, map_smul, smul_eq_mul, hz, mul_zero, add_zero, map_neg] at hwp hwn
  change ψ w = 0
  exact le_antisymm (by linarith) hwp

theorem HasFDerivAt.apply_pos_of_eventually_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {a : E} {f' g' : E →L[ℝ] ℝ}
    (hf : HasFDerivAt f f' a) (hg : HasFDerivAt g g' a)
    (hfa : f a = 0) (hga : g a = 0) (hg' : g' ≠ 0)
    (hpos : ∀ᶠ x in 𝓝 a, 0 < f x → 0 ≤ g x)
    {v : E} (hv : 0 < f' v) : 0 < g' v :=
  continuousLinearMap_apply_pos_of_nonneg f' g' hg'
    (fun _ hw => HasFDerivAt.apply_nonneg_of_eventually_nonneg hf hg hfa hga hpos hw) hv

namespace DifferentialGeometry

theorem frequently_lt_of_mfderiv_ne_zero
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {p : M} (hp : I.IsInteriorPoint p)
    (hreg : mfderiv I 𝓘(ℝ, ℝ) f p ≠ 0) :
    ∃ᶠ y in 𝓝 p, f y < f p := by
  intro h
  have hmin : IsLocalMin f p := h.mono fun y hy => not_lt.mp hy
  have hzero : mvfderiv I f p = 0 := hmin.mvfderiv_eq_zero hp
  apply hreg
  apply ContinuousLinearMap.ext
  intro v
  have hv : mvfderiv I f p v = 0 := by rw [hzero]; rfl
  change (NormedSpace.fromTangentSpace (f p)) (mfderiv I 𝓘(ℝ, ℝ) f p v) = 0 at hv
  exact (NormedSpace.fromTangentSpace (f p)).injective (by simpa using hv)

end DifferentialGeometry

theorem IsLocalMax.iteratedFDeriv_two_apply_self_nonpos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hmax : IsLocalMax f x) (hf : ContDiffAt ℝ 2 f x) (v : E) :
    (fderiv ℝ (fderiv ℝ f) x v) v ≤ 0 := by
  classical
  set g : ℝ → ℝ := fun t => f (x + t • v) with hg_def
  set φ : ℝ → E := fun t => x + t • v with hφ_def
  have hφ_smooth : ContDiff ℝ ∞ φ :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hφ_zero : φ 0 = x := by simp [hφ_def]
  have hg_eq : g = f ∘ φ := by funext t; rfl
  have hg_C2 : ContDiffAt ℝ 2 g 0 := by
    rw [hg_eq]
    refine ContDiffAt.comp 0 ?_ (hφ_smooth.contDiffAt.of_le ?_)
    · rw [hφ_zero]; exact hf
    · have h1 : (2 : WithTop ℕ∞) = ((2 : ℕ∞) : WithTop ℕ∞) := by norm_cast
      have h2 : ((⊤ : ℕ∞) : WithTop ℕ∞) = (∞ : WithTop ℕ∞) := rfl
      rw [h1]
      exact_mod_cast (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞))
  have hφ_cont : Continuous φ := hφ_smooth.continuous
  have hg_max : IsLocalMax g 0 := by
    have hf_max_filter : ∀ᶠ y in 𝓝 x, f y ≤ f x := hmax
    have h_pre : ∀ᶠ t in 𝓝 (0 : ℝ), φ t ∈ {y | f y ≤ f x} := by
      have : Tendsto φ (𝓝 0) (𝓝 x) := by
        rw [← hφ_zero]; exact hφ_cont.continuousAt
      exact this hf_max_filter
    change ∀ᶠ t in 𝓝 (0 : ℝ), g t ≤ g 0
    have hg_eval0 : g 0 = f x := by
      change f (φ 0) = f x
      rw [hφ_zero]
    rw [hg_eval0]
    exact h_pre
  have h_g_2nd : deriv (deriv g) 0 ≤ 0 :=
    hg_max.deriv_deriv_nonpos hg_C2.continuousAt
  obtain ⟨w, hw_nhd, hw_C2⟩ := hf.contDiffOn (n := 2) le_rfl
    (by intro h; exfalso; revert h; decide)
  have hw_open : interior w ∈ 𝓝 x := interior_mem_nhds.mpr hw_nhd
  have hf_C1 : ContDiffOn ℝ 1 f (interior w) :=
    (hw_C2.of_le (by norm_num)).mono interior_subset
  have hf_diff_w : DifferentiableOn ℝ f (interior w) :=
    hf_C1.differentiableOn (by norm_num)
  have hφ_in_int_w : ∀ᶠ t in 𝓝 (0 : ℝ), φ t ∈ interior w := by
    rw [← hφ_zero] at hw_open
    exact hφ_cont.continuousAt.preimage_mem_nhds hw_open
  have hf_diff_near : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (φ t) := by
    filter_upwards [hφ_in_int_w] with t ht
    exact (hf_diff_w (φ t) ht).differentiableAt (isOpen_interior.mem_nhds ht)
  have h_deriv_g_eq : ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv g t = fderiv ℝ f (φ t) v := by
    filter_upwards [hf_diff_near] with t hf_diff
    have hφ_deriv : HasDerivAt φ v t := by
      have h1 : HasDerivAt (fun s : ℝ => s • v) v t := by
        simpa using (hasDerivAt_id t).smul_const v
      rw [hφ_def]
      exact h1.const_add x
    have hf_hasFDeriv : HasFDerivAt f (fderiv ℝ f (φ t)) (φ t) := hf_diff.hasFDerivAt
    have hcomp := hf_hasFDeriv.comp_hasDerivAt t hφ_deriv
    have hg_hasDeriv : HasDerivAt g (fderiv ℝ f (φ t) v) t := by
      simpa [hg_eq] using hcomp
    exact hg_hasDeriv.deriv
  have h_deriv_deriv_g_eq : deriv (deriv g) 0 =
      deriv (fun t : ℝ => fderiv ℝ f (φ t) v) 0 :=
    Filter.EventuallyEq.deriv_eq h_deriv_g_eq
  have h_chain : HasDerivAt (fun t : ℝ => fderiv ℝ f (φ t) v)
      ((fderiv ℝ (fderiv ℝ f) x v) v) 0 := by
    set L_v : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v with hLv_def
    have heq : (fun t : ℝ => fderiv ℝ f (φ t) v) = L_v ∘ (fderiv ℝ f) ∘ φ := by
      funext t; rfl
    have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ f) x := by
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
        hf.fderiv_right (m := 1) (by norm_num)
      exact h1.differentiableAt one_ne_zero
    have hfderiv_hasFDeriv : HasFDerivAt (fderiv ℝ f)
        (fderiv ℝ (fderiv ℝ f) x) x := hfderiv_diff.hasFDerivAt
    have hφ_hasDeriv : HasDerivAt φ v 0 := by
      have h1 : HasDerivAt (fun s : ℝ => s • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      rw [hφ_def]
      exact h1.const_add x
    have h_inner : HasDerivAt ((fderiv ℝ f) ∘ φ)
        ((fderiv ℝ (fderiv ℝ f) x) v) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (hl := hfderiv_hasFDeriv)
        (hf := hφ_hasDeriv) (hy := hφ_zero.symm)
    have h_outer : HasDerivAt (L_v ∘ (fderiv ℝ f) ∘ φ)
        (L_v ((fderiv ℝ (fderiv ℝ f) x) v)) 0 :=
      HasFDerivAt.comp_hasDerivAt (hl := L_v.hasFDerivAt) (hf := h_inner)
    rw [heq]
    exact h_outer
  rw [h_deriv_deriv_g_eq, h_chain.deriv] at h_g_2nd
  exact h_g_2nd

section LocalExtremum

set_option autoImplicit false

open Set

noncomputable section

namespace DifferentialGeometry.Analysis

theorem exists_isLocalMin_of_eqOn_compl_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {g g0 : E → ℝ} {x0 : E} {R : ℝ}
    (hg : Continuous g)
    (hbelow : ∃ x₁ ∈ Metric.ball x0 R, ∀ y, ‖y - x0‖ = R → g x₁ < g0 y)
    (heq : Set.EqOn g g0 (Metric.ball x0 R)ᶜ) :
    ∃ x ∈ Metric.ball x0 R, IsLocalMin g x := by
  obtain ⟨x₁, hx₁, hlt⟩ := hbelow
  refine Metric.exists_isLocalMin_mem_ball (a := x0) (z := x₁) hg.continuousOn
    (Metric.mem_closedBall.2 ?_) ?_
  · exact (Metric.mem_ball.1 hx₁).le
  · intro y hy
    rw [Metric.mem_sphere, dist_eq_norm] at hy
    have hyout : y ∈ (Metric.ball x0 R)ᶜ := by
      rw [mem_compl_iff, Metric.mem_ball, dist_eq_norm]
      exact not_lt.2 hy.symm.le
    rw [heq hyout]
    exact hlt y hy

end DifferentialGeometry.Analysis
end
end LocalExtremum

section SlopeObstruction

noncomputable section

open Set

namespace DifferentialGeometry.Analysis

theorem not_slope_bound_of_constant_on_Icc {A S Err : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hA : ∀ t ∈ Icc a b, A t = A a) (hErr : Err a = 0) (hSA : 0 ≤ S a * A a / 2) :
    ¬ (∀ t ∈ Ico a b, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
      (A (t + h) - A t) / h ≤ -2 * Real.pi - S t * A t / 2 + Err t + ε) := by
  intro h
  obtain ⟨δ, hδpos, hδ⟩ := h a ⟨le_rfl, hab⟩ Real.pi Real.pi_pos
  obtain ⟨k, hkpos, hkδ, hkb⟩ :
      ∃ k : ℝ, 0 < k ∧ k < δ ∧ k ≤ (b - a) / 2 := by
    refine ⟨min (δ / 2) ((b - a) / 2), lt_min (by linarith) (by linarith), ?_,
      min_le_right _ _⟩
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hak : a + k ≤ b := by linarith
  have hAeq : A (a + k) = A a := hA (a + k) ⟨by linarith, hak⟩
  have hquot : (A (a + k) - A a) / k = 0 := by rw [hAeq, sub_self, zero_div]
  have hle := hδ k ⟨hkpos, hkδ⟩ hak
  rw [hquot, hErr] at hle
  have hneg : 0 ≤ -Real.pi - S a * A a / 2 := by linarith
  linarith [Real.pi_pos, hSA]

theorem two_pi_add_half_scalar_mul_le_error_of_constant_on_Icc {A S Err : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hA : ∀ t ∈ Icc a b, A t = A a)
    (h : ∀ t ∈ Ico a b, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
      (A (t + h) - A t) / h ≤ -2 * Real.pi - S t * A t / 2 + Err t + ε) :
    2 * Real.pi + S a * A a / 2 ≤ Err a := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδpos, hδ⟩ := h a ⟨le_rfl, hab⟩ (ε / 2) (by linarith)
  obtain ⟨k, hkpos, hkδ, hkb⟩ :
      ∃ k : ℝ, 0 < k ∧ k < δ ∧ k ≤ (b - a) / 2 := by
    refine ⟨min (δ / 2) ((b - a) / 2), lt_min (by linarith) (by linarith), ?_,
      min_le_right _ _⟩
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hak : a + k ≤ b := by linarith
  have hAeq : A (a + k) = A a := hA (a + k) ⟨by linarith, hak⟩
  have hquot : (A (a + k) - A a) / k = 0 := by rw [hAeq, sub_self, zero_div]
  have hle := hδ k ⟨hkpos, hkδ⟩ hak
  rw [hquot] at hle
  linarith

theorem le_of_isLocalMin_of_slope_bound {F : ℝ → ℝ} {a b C t : ℝ} (hat : a < t) (htb : t < b)
    (hmin : ∀ s ∈ Ioo a b, F t ≤ F s)
    (hslope : ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
      (F (t + h) - F t) / h ≤ C + ε) :
    0 ≤ C := by
  by_contra hC
  have hCneg : C < 0 := lt_of_not_ge hC
  obtain ⟨δ, hδpos, hδ⟩ := hslope (-C / 2) (by linarith)
  obtain ⟨k, hkpos, hkδ, hkb⟩ :
      ∃ k : ℝ, 0 < k ∧ k < δ ∧ k < b - t := by
    refine ⟨min (δ / 2) ((b - t) / 2), lt_min (by linarith) (by linarith), ?_, ?_⟩
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hmem : t + k ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hle := hδ k ⟨hkpos, hkδ⟩ (le_of_lt (by linarith : t + k < b))
  have hnonneg : 0 ≤ (F (t + k) - F t) / k :=
    div_nonneg (sub_nonneg.mpr (hmin (t + k) hmem)) hkpos.le
  have hsum : 0 ≤ C + (-C / 2) := hnonneg.trans hle
  linarith

end DifferentialGeometry.Analysis
end
end SlopeObstruction
