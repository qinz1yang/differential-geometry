module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Ring.Units
public import DifferentialGeometry.Analysis.Calculus.Inverse.ImplicitDerivativeBounds

@[expose] public section

section



set_option autoImplicit false

open Set Filter Topology
open scoped ContDiff NNReal

namespace DifferentialGeometry.Analysis.Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem approx_defect {u : E → E} (a b : E) :
    (fun y => y + u y) a - (fun y => y + u y) b -
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) (a - b) = u a - u b := by
  have h : ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) (a - b) = a - b := rfl
  change a + u a - (b + u b) -
    ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) (a - b) = u a - u b
  rw [h]
  abel

theorem norm_fderiv_le_half {u : E → E} {V : Set E} (hV : IsOpen V)
    (hA : ApproximatesLinearOn (fun y => y + u y)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) V (1 / 2 : ℝ≥0)) :
    ∀ y ∈ V, ‖fderiv ℝ u y‖ ≤ 1 / 2 := by
  intro y hy
  have hlip : LipschitzOnWith (1 / 2 : ℝ≥0) u V := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    have h := hA a ha b hb
    rw [approx_defect] at h
    simpa [dist_eq_norm] using h
  have := norm_fderiv_le_of_lipschitzOn ℝ (hV.mem_nhds hy) hlip
  simpa using this

theorem injOn_id_add {u : E → E} {V : Set E}
    (hA : ApproximatesLinearOn (fun y => y + u y)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) V (1 / 2 : ℝ≥0)) :
    InjOn (fun y => y + u y) V := by
  intro a ha b hb hab
  have h := hA a ha b hb
  have h3 : (fun y => y + u y) a - (fun y => y + u y) b = 0 := sub_eq_zero.2 hab
  rw [h3, zero_sub, norm_neg] at h
  have hr : ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) (a - b) = a - b := rfl
  rw [hr] at h
  have h8 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [h8] at h
  have h7 : ‖a - b‖ = 0 := by linarith [norm_nonneg (a - b)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h7)

theorem exists_equiv_one_add [CompleteSpace E] (A : E →L[ℝ] E) (hA : ‖A‖ ≤ 1 / 2) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = 1 + A := by
  have h : ‖-A‖ < 1 := by rw [norm_neg]; linarith
  refine ⟨ContinuousLinearEquiv.ofUnit (Units.oneSub (-A) h), ?_⟩
  ext x
  simp [ContinuousLinearEquiv.ofUnit]

theorem contDiffOn_inverse [CompleteSpace E] {u Φ : E → E} {V W : Set E} (hV : IsOpen V)
    (hW : IsOpen W) (hu : ContDiffOn ℝ ∞ u V)
    (hA : ApproximatesLinearOn (fun y => y + u y)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) V (1 / 2 : ℝ≥0))
    (hΦ : ∀ x ∈ W, Φ x ∈ V ∧ Φ x + u (Φ x) = x) : ContDiffOn ℝ ∞ Φ W := by
  intro x₀ hx₀
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ⟨hy₀, hΨy₀⟩ := hΦ x₀ hx₀
  obtain ⟨y₀, hy₀eq⟩ : ∃ y₀, y₀ = Φ x₀ := ⟨_, rfl⟩
  rw [← hy₀eq] at hy₀ hΨy₀
  have hinj := injOn_id_add hA
  have hua : ContDiffAt ℝ ∞ u y₀ := hu.contDiffAt (hV.mem_nhds hy₀)
  have hΨ : ContDiffAt ℝ ∞ (fun y => y + u y) y₀ := contDiffAt_id.add hua
  obtain ⟨e, he⟩ := exists_equiv_one_add (fderiv ℝ u y₀)
    (norm_fderiv_le_half hV hA y₀ hy₀)
  have hf' : HasFDerivAt (fun y => y + u y) (e : E →L[ℝ] E) y₀ := by
    rw [he, ContinuousLinearMap.one_def]
    exact (hasFDerivAt_id y₀).add (hua.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hΨ.hasStrictFDerivAt' hf' hn
  have hg : ContDiffAt ℝ ∞ (hs.localInverse (fun y => y + u y) e y₀) (y₀ + u y₀) :=
    hΨ.to_localInverse hf' hn
  have hx₀' : y₀ + u y₀ = x₀ := hΨy₀
  rw [hx₀'] at hg
  have hcont : ContinuousAt (hs.localInverse (fun y => y + u y) e y₀) x₀ := by
    have := hs.localInverse_continuousAt
    rwa [hx₀'] at this
  have hgy : hs.localInverse (fun y => y + u y) e y₀ x₀ = y₀ := by
    have := hs.localInverse_apply_image
    rwa [hx₀'] at this
  have hright : ∀ᶠ x in 𝓝 x₀, hs.localInverse (fun y => y + u y) e y₀ x +
      u (hs.localInverse (fun y => y + u y) e y₀ x) = x := by
    have := hs.eventually_right_inverse
    rwa [hx₀'] at this
  have hVg : ∀ᶠ x in 𝓝 x₀, hs.localInverse (fun y => y + u y) e y₀ x ∈ V :=
    hcont.eventually_mem (by rw [hgy]; exact hV.mem_nhds hy₀)
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [hW.mem_nhds hx₀, hright, hVg] with x hxW hxr hxV
  obtain ⟨hΦV, hΦx⟩ := hΦ x hxW
  exact hinj hΦV hxV (hΦx.trans hxr.symm)

theorem fderiv_inverse_comp [CompleteSpace E] {u Φ : E → E} {V W : Set E} (hV : IsOpen V)
    (hW : IsOpen W) (hu : ContDiffOn ℝ ∞ u V)
    (hA : ApproximatesLinearOn (fun y => y + u y)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) V (1 / 2 : ℝ≥0))
    (hΦ : ∀ x ∈ W, Φ x ∈ V ∧ Φ x + u (Φ x) = x) :
    ∀ x ∈ W, (fderiv ℝ Φ x).comp (1 + fderiv ℝ u (Φ x)) = 1 := by
  intro x hx
  obtain ⟨hy, hΨy⟩ := hΦ x hx
  have hinj := injOn_id_add hA
  have hΦc := contDiffOn_inverse hV hW hu hA hΦ
  have hΦd : DifferentiableAt ℝ Φ x :=
    (hΦc.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hud : DifferentiableAt ℝ u (Φ x) :=
    (hu.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
  have hΨd : DifferentiableAt ℝ (fun y => y + u y) (Φ x) := differentiableAt_id.add hud
  have hcomp : Φ ∘ (fun y => y + u y) =ᶠ[𝓝 (Φ x)] id := by
    have hc : ContinuousAt (fun y => y + u y) (Φ x) := hΨd.continuousAt
    have h1 : ∀ᶠ z in 𝓝 (Φ x), (fun y => y + u y) z ∈ W :=
      hc.eventually_mem (by rw [hΨy]; exact hW.mem_nhds hx)
    filter_upwards [hV.mem_nhds hy, h1] with z hzV hzW
    obtain ⟨hΦV, hΦz⟩ := hΦ _ hzW
    exact hinj hΦV hzV (by simpa using hΦz)
  have hfd : fderiv ℝ (fun y => y + u y) (Φ x) = 1 + fderiv ℝ u (Φ x) := by
    have := ((hasFDerivAt_id (𝕜 := ℝ) (Φ x)).add hud.hasFDerivAt).fderiv
    rw [ContinuousLinearMap.one_def]; exact this
  have h := hcomp.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp (Φ x) (by rw [hΨy]; exact hΦd) hΨd, fderiv_id, hfd, hΨy] at h
  rwa [ContinuousLinearMap.one_def]

end DifferentialGeometry.Analysis.Calculus

end

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

open Set Filter Topology
open scoped ContDiff NNReal Nat

namespace DifferentialGeometry.Analysis.Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem jets_fixedpoint {W : Set E} (hW : IsOpen W) {v : E → E} {B : E → E →L[ℝ] E}
    (hv : ContDiffOn ℝ ∞ v W) (hB : ContDiffOn ℝ ∞ B W)
    (hF : ∀ z ∈ W, fderiv ℝ v z = -B z - (fderiv ℝ v z).comp (B z))
    {x : E} (hx : x ∈ W) (hBx : ‖B x‖ ≤ 1 / 2) (n : ℕ) :
    ‖iteratedFDeriv ℝ (n + 1) v x‖ ≤ 2 * (‖iteratedFDeriv ℝ n B x‖ +
      ∑ i ∈ Finset.range n, (n.choose i : ℝ) * ‖iteratedFDeriv ℝ (i + 1) v x‖ *
        ‖iteratedFDeriv ℝ (n - i) B x‖) := by
  have hdv : ContDiffOn ℝ ∞ (fderiv ℝ v) W := hv.fderiv_of_isOpen hW (by simp)
  have hnN : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨G, hG⟩ : ∃ G : E → E →L[ℝ] E, G = fun z => (ContinuousLinearMap.compL ℝ E E E)
      (fderiv ℝ v z) (B z) := ⟨_, rfl⟩
  have hGc : ContDiffOn ℝ ∞ G W := by
    rw [hG]
    exact (ContinuousLinearMap.compL ℝ E E E).isBoundedBilinearMap.contDiff.comp_contDiffOn
      (hdv.prodMk hB)
  have hEq : EqOn (fderiv ℝ v) (-B - G) W := by
    intro z hz
    rw [hF z hz, hG]
    simp [sub_eq_add_neg]
  have hnB : ContDiffOn ℝ ∞ (-B) W := hB.neg
  have h1 : ‖iteratedFDeriv ℝ (n + 1) v x‖ = ‖iteratedFDerivWithin ℝ n (-B - G) W x‖ := by
    rw [← norm_iteratedFDeriv_fderiv, ← iteratedFDerivWithin_of_isOpen n hW hx,
      iteratedFDerivWithin_congr hEq hx n]
  have h2 : ‖iteratedFDerivWithin ℝ n (-B - G) W x‖ ≤ ‖iteratedFDeriv ℝ n B x‖ +
      ‖iteratedFDerivWithin ℝ n G W x‖ := by
    rw [iteratedFDerivWithin_sub_apply (hnB.contDiffWithinAt hx |>.of_le hnN)
      ((hGc.contDiffWithinAt hx).of_le hnN) hW.uniqueDiffOn hx,
      iteratedFDerivWithin_neg_apply hW.uniqueDiffOn hx, iteratedFDerivWithin_of_isOpen n hW hx]
    calc ‖-iteratedFDeriv ℝ n B x - iteratedFDerivWithin ℝ n G W x‖
        ≤ ‖-iteratedFDeriv ℝ n B x‖ + ‖iteratedFDerivWithin ℝ n G W x‖ := norm_sub_le _ _
      _ = _ := by rw [norm_neg]
  have h3 : ‖iteratedFDerivWithin ℝ n G W x‖ ≤ ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ (i + 1) v x‖ * ‖iteratedFDeriv ℝ (n - i) B x‖ := by
    have := (ContinuousLinearMap.compL ℝ E E E).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
      (hdv.of_le (by exact_mod_cast le_top)) (hB.of_le (by exact_mod_cast le_top))
      hW.uniqueDiffOn hx hnN (ContinuousLinearMap.norm_compL_le ℝ E E E)
    rw [hG] at *
    refine this.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [iteratedFDerivWithin_of_isOpen i hW hx, iteratedFDerivWithin_of_isOpen (n - i) hW hx,
      norm_iteratedFDeriv_fderiv]
  rw [Finset.sum_range_succ] at h3
  have h4 : (n.choose n : ℝ) * ‖iteratedFDeriv ℝ (n + 1) v x‖ * ‖iteratedFDeriv ℝ (n - n) B x‖ ≤
      ‖iteratedFDeriv ℝ (n + 1) v x‖ * (1 / 2) := by
    rw [Nat.choose_self, Nat.sub_self, norm_iteratedFDeriv_zero]
    simp only [Nat.cast_one, one_mul]
    exact mul_le_mul_of_nonneg_left hBx (norm_nonneg _)
  have h5 := norm_nonneg (iteratedFDeriv ℝ (n + 1) v x)
  linarith

theorem jets_comp_fderiv {u Φ : E → E} {V W : Set E} (hV : IsOpen V) (hW : IsOpen W)
    (hu : ContDiffOn ℝ ∞ u V) (hΦc : ContDiffOn ℝ ∞ Φ W) (hmaps : ∀ x ∈ W, Φ x ∈ V)
    {x : E} (hx : x ∈ W) (l : ℕ) {η Dφ : ℝ}
    (hη : ∀ j : ℕ, j ≤ l + 1 → ‖iteratedFDeriv ℝ j u (Φ x)‖ ≤ η)
    (hD : ∀ i : ℕ, 1 ≤ i → i ≤ l → ‖iteratedFDeriv ℝ i Φ x‖ ≤ Dφ ^ i) :
    ‖iteratedFDeriv ℝ l (fun z => fderiv ℝ u (Φ z)) x‖ ≤ l ! * η * Dφ ^ l := by
  have hg : ContDiffOn ℝ ∞ (fderiv ℝ u) V := hu.fderiv_of_isOpen hV (by simp)
  have hn : (l : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hC : ∀ i : ℕ, i ≤ l → ‖iteratedFDerivWithin ℝ i (fderiv ℝ u) V (Φ x)‖ ≤ η := by
    intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hV (hmaps x hx), norm_iteratedFDeriv_fderiv]
    exact hη (i + 1) (by omega)
  have hD' : ∀ i : ℕ, 1 ≤ i → i ≤ l → ‖iteratedFDerivWithin ℝ i Φ W x‖ ≤ Dφ ^ i := by
    intro i h1 hi
    rw [iteratedFDerivWithin_of_isOpen i hW hx]
    exact hD i h1 hi
  have := norm_iteratedFDerivWithin_comp_le hg hΦc hn hV.uniqueDiffOn hW.uniqueDiffOn hmaps hx hC hD'
  rw [iteratedFDerivWithin_of_isOpen l hW hx] at this
  exact this

theorem fderiv_sub_id_eq {Φ : E → E} {B : E →L[ℝ] E} {x : E}
    (hΦd : DifferentiableAt ℝ Φ x) (hcomp : (fderiv ℝ Φ x).comp (1 + B) = 1) :
    fderiv ℝ (fun z => Φ z - z) x =
      -B - (fderiv ℝ (fun z => Φ z - z) x).comp B := by
  rw [fderiv_fun_sub hΦd differentiableAt_fun_id, fderiv_fun_id]
  rw [ContinuousLinearMap.one_def] at hcomp
  rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_id] at hcomp
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp]
  have h2 : (fderiv ℝ Φ x).comp B = ContinuousLinearMap.id ℝ E - fderiv ℝ Φ x := by
    rw [eq_sub_iff_add_eq, add_comm]; exact hcomp
  rw [h2]
  abel

theorem norm_iteratedFDeriv_le_sub_id {Φ : E → E} {x : E} (hΦ : ContDiffAt ℝ ∞ Φ x)
    (i : ℕ) (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i Φ x‖ ≤ ‖iteratedFDeriv ℝ i (fun z => Φ z - z) x‖ + 1 := by
  have hi' : (i : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have h : iteratedFDeriv ℝ i (fun z => Φ z - z) x = iteratedFDeriv ℝ i Φ x -
      iteratedFDeriv ℝ i (fun z : E => z) x :=
    iteratedFDeriv_sub_apply (hΦ.of_le hi') (contDiffAt_id.of_le hi')
  have h2 : iteratedFDeriv ℝ i Φ x = iteratedFDeriv ℝ i (fun z => Φ z - z) x +
      iteratedFDeriv ℝ i (fun z : E => z) x := by
    rw [h]; abel
  rw [h2]
  exact (norm_add_le _ _).trans (by linarith [DifferentialGeometry.Analysis.norm_iteratedFDeriv_id_le_one i hi x])

theorem term_bound {c b ch K m η : ℝ} (hb0 : 0 ≤ b) (hch : 0 ≤ ch)
    (hK : 0 ≤ K) (hm : 0 ≤ m) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hc : c ≤ K * η) (hb : b ≤ m * η) :
    ch * c * b ≤ η * (ch * (K * m)) := by
  calc ch * c * b ≤ ch * (K * η) * (m * η) := by gcongr
    _ = (η * (ch * (K * m))) * η := by ring
    _ ≤ η * (ch * (K * m)) := mul_le_of_le_one_right (by positivity) hη1

theorem jets_aux [CompleteSpace E] (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u Φ : E → E) (V W : Set E), IsOpen V → IsOpen W → ContDiffOn ℝ ∞ u V →
      ApproximatesLinearOn (fun y => y + u y)
        ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) V (1 / 2 : ℝ≥0) →
      (∀ x ∈ W, Φ x ∈ V ∧ Φ x + u (Φ x) = x) →
      ∀ η : ℝ, 0 ≤ η → η ≤ 1 → (∀ j : ℕ, j ≤ n → ∀ y ∈ V, ‖iteratedFDeriv ℝ j u y‖ ≤ η) →
        ∀ j : ℕ, j ≤ n → ∀ x ∈ W, ‖iteratedFDeriv ℝ j (fun z => Φ z - z) x‖ ≤ K * η := by
  induction n with
  | zero =>
    refine ⟨1, zero_le_one, ?_⟩
    intro u Φ V W hV hW hu hA hΦ η hη0 hη1 hj j hj0 x hx
    obtain rfl : j = 0 := by omega
    obtain ⟨hy, hΨ⟩ := hΦ x hx
    rw [norm_iteratedFDeriv_zero, one_mul]
    have h1 : Φ x - x = -u (Φ x) := by
      calc Φ x - x = Φ x - (Φ x + u (Φ x)) := by rw [hΨ]
        _ = -u (Φ x) := by abel
    have h2 := hj 0 le_rfl (Φ x) hy
    rw [norm_iteratedFDeriv_zero] at h2
    change ‖Φ x - x‖ ≤ η
    rw [h1, norm_neg]
    exact h2
  | succ n ih =>
    obtain ⟨K, hK0, hK⟩ := ih
    obtain ⟨Dφ, hDφ⟩ : ∃ Dφ : ℝ, Dφ = K + 1 := ⟨_, rfl⟩
    have hDφ1 : 1 ≤ Dφ := by rw [hDφ]; linarith
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ i ∈ Finset.range n,
        (n.choose i : ℝ) * (K * (((n - i)! : ℕ) * Dφ ^ (n - i))) := ⟨_, rfl⟩
    have hS0 : 0 ≤ S := by
      rw [hS]
      refine Finset.sum_nonneg fun i _ => ?_
      have : 0 ≤ Dφ := by linarith
      positivity
    have hR0 : 0 ≤ 2 * (((n ! : ℕ) : ℝ) * Dφ ^ n + S) := by
      have : 0 ≤ Dφ := by linarith
      positivity
    refine ⟨K + 2 * (((n ! : ℕ) : ℝ) * Dφ ^ n + S), by linarith, ?_⟩
    intro u Φ V W hV hW hu hA hΦ η hη0 hη1 hj j hj' x hx
    have hΦc := contDiffOn_inverse hV hW hu hA hΦ
    have hDu := norm_fderiv_le_half hV hA
    have hcomp := fderiv_inverse_comp hV hW hu hA hΦ
    have hlow := hK u Φ V W hV hW hu hA hΦ η hη0 hη1 (fun j hj0 y hy => hj j (by omega) y hy)
    have hmaps : ∀ z ∈ W, Φ z ∈ V := fun z hz => (hΦ z hz).1
    rcases Nat.lt_or_ge j (n + 1) with hjn | hjn
    · refine (hlow j (by omega) x hx).trans ?_
      nlinarith [mul_nonneg hR0 hη0]
    · obtain rfl : j = n + 1 := by omega
      have hv : ContDiffOn ℝ ∞ (fun z => Φ z - z) W := hΦc.sub contDiffOn_id
      have hB : ContDiffOn ℝ ∞ (fun z => fderiv ℝ u (Φ z)) W :=
        (hu.fderiv_of_isOpen hV (by simp)).comp hΦc hmaps
      have hF : ∀ z ∈ W, fderiv ℝ (fun z => Φ z - z) z = -(fderiv ℝ u (Φ z)) -
          (fderiv ℝ (fun z => Φ z - z) z).comp (fderiv ℝ u (Φ z)) := fun z hz =>
        fderiv_sub_id_eq ((hΦc.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp))
          (hcomp z hz)
      have hBx : ‖fderiv ℝ u (Φ x)‖ ≤ 1 / 2 := hDu (Φ x) (hmaps x hx)
      have hfp := jets_fixedpoint hW hv hB hF hx hBx n
      have hb : ∀ l : ℕ, l ≤ n →
          ‖iteratedFDeriv ℝ l (fun z => fderiv ℝ u (Φ z)) x‖ ≤ (((l ! : ℕ) : ℝ) * Dφ ^ l) * η := by
        intro l hl
        have h := jets_comp_fderiv hV hW hu hΦc hmaps hx l (η := η) (Dφ := Dφ)
          (fun j hj1 => hj j (by omega) (Φ x) (hmaps x hx)) (fun i h1 hi => by
            have h1' := norm_iteratedFDeriv_le_sub_id
              (hΦc.contDiffAt (hW.mem_nhds hx)) i h1
            have h2' := hlow i (by omega) x hx
            calc ‖iteratedFDeriv ℝ i Φ x‖ ≤ K * η + 1 := by linarith
              _ ≤ Dφ := by rw [hDφ]; nlinarith
              _ ≤ Dφ ^ i := le_self_pow₀ hDφ1 (by omega))
        calc _ ≤ _ := h
          _ = _ := by ring
      have hsum : ∑ i ∈ Finset.range n, (n.choose i : ℝ) *
            ‖iteratedFDeriv ℝ (i + 1) (fun z => Φ z - z) x‖ *
            ‖iteratedFDeriv ℝ (n - i) (fun z => fderiv ℝ u (Φ z)) x‖ ≤ η * S := by
        rw [hS, Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        have hDφ0 : 0 ≤ Dφ := by linarith
        exact term_bound (norm_nonneg _) (by positivity) hK0
          (by positivity) hη0 hη1 (hlow (i + 1) (by omega) x hx) (hb (n - i) (Nat.sub_le _ _))
      have hbn := hb n le_rfl
      have hfp' := hfp
      nlinarith [mul_nonneg hR0 hη0, mul_nonneg hK0 hη0]

theorem inverse_jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (u Φ : E → E) (V W : Set E), IsOpen V → IsOpen W →
      ContDiffOn ℝ ∞ u V →
      ApproximatesLinearOn (fun y => y + u y) ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) :
        E →L[ℝ] E) V (1 / 2 : ℝ≥0) →
      (∀ j : ℕ, j ≤ k → ∀ y ∈ V, ‖iteratedFDeriv ℝ j u y‖ ≤ η) →
      (∀ x ∈ W, Φ x ∈ V ∧ Φ x + u (Φ x) = x) →
      ContDiffOn ℝ ∞ Φ W ∧
        ∀ j : ℕ, j ≤ k → ∀ x ∈ W, ‖iteratedFDeriv ℝ j (fun z => Φ z - z) x‖ < ε := by
  obtain ⟨K, hK0, hK⟩ := jets_aux (E := E) k
  have hpos : 0 < ε / (2 * (K + 1)) := by positivity
  refine ⟨min 1 (ε / (2 * (K + 1))), lt_min one_pos hpos, ?_⟩
  intro u Φ V W hV hW hu hA hj hΦ
  refine ⟨contDiffOn_inverse hV hW hu hA hΦ, fun j hjk x hx => ?_⟩
  have hη0 : 0 ≤ min 1 (ε / (2 * (K + 1))) := le_min zero_le_one hpos.le
  have h := hK u Φ V W hV hW hu hA hΦ _ hη0 (min_le_left _ _) hj j hjk x hx
  have h2 : K * min 1 (ε / (2 * (K + 1))) ≤ ε / 2 := by
    calc K * min 1 (ε / (2 * (K + 1))) ≤ K * (ε / (2 * (K + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hK0
      _ ≤ ε / 2 := by
          rw [← sub_nonneg]
          have : ε / 2 - K * (ε / (2 * (K + 1))) = ε / (2 * (K + 1)) := by field_simp; ring
          rw [this]; exact hpos.le
  linarith

theorem isOpen_image_id_add_of_contDiffOn_of_approximatesLinearOn [CompleteSpace E]
    {u : E → E} {V : Set E} (hV : IsOpen V) (hu : ContDiffOn ℝ ∞ u V)
    (hA : ApproximatesLinearOn (fun y => y + u y)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) V (1 / 2 : ℝ≥0)) :
    IsOpen ((fun y => y + u y) '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨e, he⟩ := exists_equiv_one_add (fderiv ℝ u y)
    (norm_fderiv_le_half hV hA y hy)
  have hua : ContDiffAt ℝ ∞ u y := hu.contDiffAt (hV.mem_nhds hy)
  have hΨ : ContDiffAt ℝ ∞ (fun y => y + u y) y := contDiffAt_id.add hua
  have hf' : HasFDerivAt (fun y => y + u y) (e : E →L[ℝ] E) y := by
    rw [he, ContinuousLinearMap.one_def]
    exact (hasFDerivAt_id y).add (hua.differentiableAt (by simp)).hasFDerivAt
  have hs := hΨ.hasStrictFDerivAt' hf' (by simp)
  rw [← hs.map_nhds_eq_of_equiv]
  exact Filter.image_mem_map (hV.mem_nhds hy)

theorem contDiffOn_invFunOn_id_add_of_approximatesLinearOn [CompleteSpace E]
    {u : E → E} {V : Set E} (hV : IsOpen V) (hu : ContDiffOn ℝ ∞ u V)
    (hA : ApproximatesLinearOn (fun y => y + u y)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) V (1 / 2 : ℝ≥0)) :
    IsOpen ((fun y => y + u y) '' V) ∧
      ContDiffOn ℝ ∞ (Function.invFunOn (fun y => y + u y) V) ((fun y => y + u y) '' V) := by
  have hW := isOpen_image_id_add_of_contDiffOn_of_approximatesLinearOn hV hu hA
  refine ⟨hW, contDiffOn_inverse hV hW hu hA fun x hx => ?_⟩
  have hx' : ∃ a ∈ V, (fun y => y + u y) a = x := by
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨a, ha, rfl⟩
  exact ⟨Function.invFunOn_mem hx', Function.invFunOn_eq hx'⟩

theorem exists_iteratedFDeriv_invFunOn_id_add_sub_id_lt [CompleteSpace E]
    (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (u : E → E) (V : Set E), IsOpen V → ContDiffOn ℝ ∞ u V →
      ApproximatesLinearOn (fun y => y + u y) ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) :
        E →L[ℝ] E) V (1 / 2 : ℝ≥0) →
      (∀ j : ℕ, j ≤ k → ∀ y ∈ V, ‖iteratedFDeriv ℝ j u y‖ ≤ η) →
      ∀ j : ℕ, j ≤ k → ∀ x ∈ (fun y => y + u y) '' V,
        ‖iteratedFDeriv ℝ j (fun z => Function.invFunOn (fun y => y + u y) V z - z) x‖ < ε := by
  obtain ⟨η, hη, h⟩ := inverse_jets (E := E) k ε hε
  refine ⟨η, hη, fun u V hV hu hA hj => ?_⟩
  have hW := isOpen_image_id_add_of_contDiffOn_of_approximatesLinearOn hV hu hA
  exact (h u (Function.invFunOn (fun y => y + u y) V) V _ hV hW hu hA hj fun x hx => by
    have hx' : ∃ a ∈ V, (fun y => y + u y) a = x := by
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨a, ha, rfl⟩
    exact ⟨Function.invFunOn_mem hx', Function.invFunOn_eq hx'⟩).2

end DifferentialGeometry.Analysis.Calculus
