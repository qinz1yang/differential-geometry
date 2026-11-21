module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import DifferentialGeometry.Analysis.Calculus.Inverse.ContractionGraph
public import DifferentialGeometry.Analysis.Calculus.Inverse.ImplicitDerivativeBounds

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace DifferentialGeometry.Analysis

section GraphPartialDerivativeBounds

variable {N E F K : Type*}
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

theorem norm_iteratedFDeriv_partial_along_graph_le
    (G : N × E → F) (g : E → N) (x : E) (m : ℕ)
    (L : K →L[ℝ] N × E) (hL : ‖L‖ ≤ 1) (C D : ℝ)
    (hG : ContDiffAt ℝ (m + 1 : ℕ) G (g x, x))
    (hg : ContDiffAt ℝ m g x)
    (hC : ∀ i, 1 ≤ i → i ≤ m + 1 → ‖iteratedFDeriv ℝ i G (g x, x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i g x‖ ≤ D ^ i)
    (hD1 : 1 ≤ D) :
    ‖iteratedFDeriv ℝ m (fun y => (fderiv ℝ G (g y, y)).comp L) x‖ ≤
      (m.factorial : ℝ) * C * D ^ m := by
  let T : ((N × E) →L[ℝ] F) →L[ℝ] K →L[ℝ] F :=
    (ContinuousLinearMap.compL ℝ K (N × E) F).flip L
  have hT : ‖T‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro A
    change ‖A.comp L‖ ≤ 1 * ‖A‖
    have h := (ContinuousLinearMap.opNorm_comp_le A L).trans
      (mul_le_mul_of_nonneg_left hL (norm_nonneg A))
    simpa only [mul_one, one_mul] using h
  have hdG : ContDiffAt ℝ m (fderiv ℝ G) (g x, x) :=
    hG.fderiv_right (by exact_mod_cast (le_refl (m + 1)))
  let H : N × E → K →L[ℝ] F := fun p => T (fderiv ℝ G p)
  have hH : ContDiffAt ℝ m H (g x, x) := T.contDiff.contDiffAt.comp _ hdG
  have hHjet (i : ℕ) (hi : i ≤ m) : ‖iteratedFDeriv ℝ i H (g x, x)‖ ≤ C := by
    have h := T.norm_iteratedFDeriv_comp_left
      (hdG.of_le (by exact_mod_cast hi)) le_rfl
    apply h.trans
    calc
      _ ≤ 1 * ‖iteratedFDeriv ℝ i (fderiv ℝ G) (g x, x)‖ :=
        mul_le_mul_of_nonneg_right hT (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ (i + 1) G (g x, x)‖ := by
        rw [one_mul, norm_iteratedFDeriv_fderiv]
      _ ≤ C := hC (i + 1) (by omega) (by omega)
  exact norm_iteratedFDeriv_graph_comp_le H g x m C D hH hg hHjet hD hD1

end GraphPartialDerivativeBounds

section GraphImplicitSuccessor

variable {N E : Type*}
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isUnit_id_add_and_norm_inverse_le_two
    (B : N →L[ℝ] N) (hB : ‖B‖ ≤ 1 / 2) :
    IsUnit (ContinuousLinearMap.id ℝ N + B) ∧
      ‖Ring.inverse (ContinuousLinearMap.id ℝ N + B)‖ ≤ 2 := by
  have hu : IsUnit (ContinuousLinearMap.id ℝ N + B) := by
    have hn : ‖-B‖ < 1 := by rw [norm_neg]; linarith
    simpa only [sub_neg_eq_add, ContinuousLinearMap.one_def] using
      (isUnit_one_sub_of_norm_lt_one hn)
  refine ⟨hu, ?_⟩
  let V := Ring.inverse (ContinuousLinearMap.id ℝ N + B)
  have hmul : (ContinuousLinearMap.id ℝ N + B) * V = 1 :=
    Ring.mul_inverse_cancel _ hu
  have hsum : V + B * V = 1 := by
    simpa only [add_mul, ← ContinuousLinearMap.one_def, one_mul] using hmul
  have heq : V = 1 - B * V := (eq_sub_iff_add_eq).mpr hsum
  have hOne : ‖(1 : N →L[ℝ] N)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have habsorb : ‖V‖ ≤ 1 + (1 / 2 : ℝ) * ‖V‖ := by
    calc
      ‖V‖ = ‖1 - B * V‖ := congrArg norm heq
      _ ≤ ‖(1 : N →L[ℝ] N)‖ + ‖B * V‖ := norm_sub_le _ _
      _ ≤ 1 + ‖B‖ * ‖V‖ := add_le_add hOne (norm_mul_le B V)
      _ ≤ 1 + (1 / 2 : ℝ) * ‖V‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hB (norm_nonneg V))
  change ‖V‖ ≤ 2
  linarith

theorem normal_graph_fderiv_eventually_eq_inverse
    (e : N × E → N) (g : E → N) (x : E)
    (he : ContDiffAt ℝ 1 e (g x, x)) (hg : ContDiffAt ℝ 1 g x)
    (hrel : ∀ᶠ y in 𝓝 x, g y + e (g y, y) = 0)
    (hsmall : ‖fderiv ℝ (fun n : N => e (n, x)) (g x)‖ ≤ 1 / 2) :
    let A : E → N →L[ℝ] N := fun y => ContinuousLinearMap.id ℝ N +
      (fderiv ℝ e (g y, y)).comp (ContinuousLinearMap.inl ℝ N E)
    let B : E → E →L[ℝ] N := fun y =>
      (fderiv ℝ e (g y, y)).comp (ContinuousLinearMap.inr ℝ N E)
    (∀ᶠ y in 𝓝 x, IsUnit (A y)) ∧ ‖Ring.inverse (A x)‖ ≤ 2 ∧
      fderiv ℝ g =ᶠ[𝓝 x] (fun y => -(Ring.inverse (A y)).comp (B y)) := by
  dsimp only
  let A : E → N →L[ℝ] N := fun y => ContinuousLinearMap.id ℝ N +
    (fderiv ℝ e (g y, y)).comp (ContinuousLinearMap.inl ℝ N E)
  let B : E → E →L[ℝ] N := fun y =>
    (fderiv ℝ e (g y, y)).comp (ContinuousLinearMap.inr ℝ N E)
  let J : E → (N × E) →L[ℝ] N := fun y =>
    ContinuousLinearMap.fst ℝ N E + fderiv ℝ e (g y, y)
  have hslice : (fderiv ℝ e (g x, x)).comp (ContinuousLinearMap.inl ℝ N E) =
      fderiv ℝ (fun n : N => e (n, x)) (g x) := by
    exact ((he.differentiableAt (by norm_num)).hasFDerivAt.comp (g x)
      ((hasFDerivAt_id (g x)).prodMk (hasFDerivAt_const x (g x)))).fderiv.symm
  have hunitbound := isUnit_id_add_and_norm_inverse_le_two
    ((fderiv ℝ e (g x, x)).comp (ContinuousLinearMap.inl ℝ N E))
    (by rw [hslice]; exact hsmall)
  have hgraph : ContDiffAt ℝ 1 (fun y => (g y, y)) x := hg.prodMk contDiffAt_id
  have hd : ContDiffAt ℝ 0 (fderiv ℝ e) (g x, x) :=
    he.fderiv_right (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)
  have hDe : ContDiffAt ℝ 0 (fun y => fderiv ℝ e (g y, y)) x :=
    hd.comp (f := fun y => (g y, y)) x (hgraph.of_le (show (0 : ℕ∞ω) ≤ 1 by norm_num))
  let T : ((N × E) →L[ℝ] N) →L[ℝ] N →L[ℝ] N :=
    (ContinuousLinearMap.compL ℝ N (N × E) N).flip (ContinuousLinearMap.inl ℝ N E)
  have hAc : ContinuousAt A x :=
    (contDiffAt_const.add (T.contDiff.contDiffAt.comp x hDe)).continuousAt
  have hunits : ∀ᶠ y in 𝓝 x, IsUnit (A y) :=
    hAc (Units.isOpen.mem_nhds hunitbound.1)
  refine ⟨hunits, hunitbound.2, ?_⟩
  have hge : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 g y := hg.eventually (by simp)
  have hee : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 e (g y, y) :=
    hgraph.continuousAt (he.eventually (by simp))
  have hJinl (y : E) : (J y).comp (ContinuousLinearMap.inl ℝ N E) = A y := by
    ext v
    simp [J, A, ContinuousLinearMap.comp_apply]
  have hJinr (y : E) : (J y).comp (ContinuousLinearMap.inr ℝ N E) = B y := by
    ext v
    simp [J, B, ContinuousLinearMap.comp_apply]
  have hform := implicit_fderiv_eventually_eq
    (fun n : N => fun y : E => n + e (n, y)) g x (fderiv ℝ g) J
    (by
      filter_upwards [hge] with y hy
      exact (hy.differentiableAt (by norm_num)).hasFDerivAt)
    (by
      filter_upwards [hee] with y hy
      exact (ContinuousLinearMap.fst ℝ N E).hasFDerivAt.add
        (hy.differentiableAt (by norm_num)).hasFDerivAt)
    hrel (by
      filter_upwards [hunits] with y hy
      rw [hJinl]
      exact hy)
  filter_upwards [hform] with y hy
  simpa only [hJinl, hJinr] using hy

end GraphImplicitSuccessor

section GraphQuantitativeSuccessor

variable {N E : Type*}
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [CompleteSpace N] in
private theorem graph_partial_uniform_envelope
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : N × E → N) (g : E → N) (x : E) (m : ℕ)
    (he : ContDiffAt ℝ (m + 1 : ℕ) e (g x, x))
    (hg : ContDiffAt ℝ (m + 1 : ℕ) g x)
    (C D δ : ℝ) (hC0 : 0 ≤ C) (hD1 : 1 ≤ D) (hδ0 : 0 ≤ δ)
    (hC : ∀ i, 1 ≤ i → i ≤ m + 1 →
      ‖iteratedFDeriv ℝ i e (g x, x)‖ ≤ C * δ)
    (hD : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i g x‖ ≤ D ^ i)
    (L : V →L[ℝ] N × E) (hL : ‖L‖ ≤ 1) (i : ℕ) (hi : i ≤ m) :
    ‖iteratedFDeriv ℝ i (fun y => (fderiv ℝ e (g y, y)).comp L) x‖ ≤
      ((m.factorial : ℝ) * C * D ^ m) * δ := by
  have h := norm_iteratedFDeriv_partial_along_graph_le
    (N := N) (E := E) (F := N) (K := V) e g x i L hL (C * δ) D
    (he.of_le (by exact_mod_cast (Nat.add_le_add_right hi 1)))
    (hg.of_le (by exact_mod_cast (hi.trans (Nat.le_succ m))))
    (fun j hj hji => hC j hj (hji.trans (Nat.add_le_add_right hi 1)))
    (fun j hj hji => hD j hj (hji.trans hi)) hD1
  apply h.trans
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hfac : (i.factorial : ℝ) ≤ (m.factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le hi)
  have hpow : D ^ i ≤ D ^ m := pow_le_pow_right₀ hD1 hi
  calc
    (i.factorial : ℝ) * (C * δ) * D ^ i ≤
        (m.factorial : ℝ) * (C * δ) * D ^ m := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right hfac (mul_nonneg hC0 hδ0)) hpow
        (pow_nonneg hD0 _) (by positivity)
    _ = ((m.factorial : ℝ) * C * D ^ m) * δ := by ring

theorem norm_iteratedFDeriv_normal_graph_succ_le
    (e : N × E → N) (g : E → N) (x : E) (m : ℕ)
    (he : ContDiffAt ℝ (m + 1 : ℕ) e (g x, x))
    (hg : ContDiffAt ℝ (m + 1 : ℕ) g x)
    (hrel : ∀ᶠ y in 𝓝 x, g y + e (g y, y) = 0)
    (hsmall : ‖fderiv ℝ (fun n : N => e (n, x)) (g x)‖ ≤ 1 / 2)
    (C D δ : ℝ) (hC0 : 0 ≤ C) (hD1 : 1 ≤ D) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hC : ∀ i, 1 ≤ i → i ≤ m + 1 →
      ‖iteratedFDeriv ℝ i e (g x, x)‖ ≤ C * δ)
    (hD : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i g x‖ ≤ D ^ i) :
    let K : ℝ := (m.factorial : ℝ) * C * D ^ m
    ‖iteratedFDeriv ℝ (m + 1) g x‖ ≤
      ((2 : ℝ) ^ m * ((m.factorial : ℝ) *
        ((m.factorial : ℝ) * (2 : ℝ) ^ (m + 1)) * (max K 1) ^ m) * K) * δ := by
  dsimp only
  let K : ℝ := (m.factorial : ℝ) * C * D ^ m
  let a : E → N →L[ℝ] N := fun y =>
    (fderiv ℝ e (g y, y)).comp (ContinuousLinearMap.inl ℝ N E)
  let A : E → N →L[ℝ] N := fun y => ContinuousLinearMap.id ℝ N + a y
  let B : E → E →L[ℝ] N := fun y =>
    (fderiv ℝ e (g y, y)).comp (ContinuousLinearMap.inr ℝ N E)
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hDA1 : 1 ≤ max K 1 := le_max_right _ _
  have hregular : ContDiffAt ℝ m (fun y => fderiv ℝ e (g y, y)) x := by
    have hd : ContDiffAt ℝ m (fderiv ℝ e) (g x, x) :=
      he.fderiv_right (by exact_mod_cast (le_refl (m + 1)))
    exact hd.comp (f := fun y => (g y, y)) x
      ((hg.of_le (by exact_mod_cast (Nat.le_succ m))).prodMk contDiffAt_id)
  let LN : ((N × E) →L[ℝ] N) →L[ℝ] N →L[ℝ] N :=
    (ContinuousLinearMap.compL ℝ N (N × E) N).flip (ContinuousLinearMap.inl ℝ N E)
  let LE : ((N × E) →L[ℝ] N) →L[ℝ] E →L[ℝ] N :=
    (ContinuousLinearMap.compL ℝ E (N × E) N).flip (ContinuousLinearMap.inr ℝ N E)
  have ha : ContDiffAt ℝ m a x := LN.contDiff.contDiffAt.comp x hregular
  have hA : ContDiffAt ℝ m A x := contDiffAt_const.add ha
  have hB : ContDiffAt ℝ m B x := LE.contDiff.contDiffAt.comp x hregular
  have hnormaljets (i : ℕ) (hi : i ≤ m) :
      ‖iteratedFDeriv ℝ i a x‖ ≤ K * δ := by
    change ‖iteratedFDeriv ℝ i
      (fun y => (fderiv ℝ e (g y, y)).comp (ContinuousLinearMap.inl ℝ N E)) x‖ ≤
        ((m.factorial : ℝ) * C * D ^ m) * δ
    exact graph_partial_uniform_envelope (N := N) (E := E) (V := N)
      e g x m he hg C D δ hC0 hD1 hδ0 hC hD
      (ContinuousLinearMap.inl ℝ N E) (ContinuousLinearMap.norm_inl_le_one ℝ N E) i hi
  have hBjets (i : ℕ) (hi : i ≤ m) : ‖iteratedFDeriv ℝ i B x‖ ≤ K * δ := by
    change ‖iteratedFDeriv ℝ i
      (fun y => (fderiv ℝ e (g y, y)).comp (ContinuousLinearMap.inr ℝ N E)) x‖ ≤
        ((m.factorial : ℝ) * C * D ^ m) * δ
    exact graph_partial_uniform_envelope (N := N) (E := E) (V := E)
      e g x m he hg C D δ hC0 hD1 hδ0 hC hD
      (ContinuousLinearMap.inr ℝ N E) (ContinuousLinearMap.norm_inr_le_one ℝ N E) i hi
  have hAjets (i : ℕ) (hi : 1 ≤ i) (him : i ≤ m) :
      ‖iteratedFDeriv ℝ i A x‖ ≤ (max K 1) ^ i := by
    have hidentity : iteratedFDeriv ℝ i A x = iteratedFDeriv ℝ i a x := by
      change iteratedFDeriv ℝ i (fun y => ContinuousLinearMap.id ℝ N + a y) x = _
      rw [fun_iteratedFDeriv_add_apply contDiffAt_const
        (ha.of_le (by exact_mod_cast him)),
        iteratedFDeriv_const_of_ne (by omega : i ≠ 0), Pi.zero_apply, zero_add]
    rw [hidentity]
    calc
      ‖iteratedFDeriv ℝ i a x‖ ≤ K * δ :=
        hnormaljets i him
      _ ≤ K := (mul_le_mul_of_nonneg_left hδ1 hK0).trans_eq (mul_one K)
      _ ≤ max K 1 := le_max_left _ _
      _ = (max K 1) ^ 1 := (pow_one _).symm
      _ ≤ (max K 1) ^ i := pow_le_pow_right₀ hDA1 hi
  have hactual := normal_graph_fderiv_eventually_eq_inverse e g x
    (he.of_le (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le m))))
    (hg.of_le (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le m)))) hrel hsmall
  have hunits : ∀ᶠ y in 𝓝 x, IsUnit (A y) := hactual.1
  have hinverse : ‖Ring.inverse (A x)‖ ≤ 2 := hactual.2.1
  have hformula : fderiv ℝ g =ᶠ[𝓝 x]
      (fun y => -(Ring.inverse (A y)).comp (B y)) := hactual.2.2
  have h := norm_iteratedFDeriv_implicit_succ_le g A B x m 2 (max K 1) (K * δ)
    hformula hA hB hunits hinverse (zero_le_one.trans hDA1) hAjets hBjets
  simpa only [K, show max (2 : ℝ) 1 = 2 by norm_num, max_eq_left hDA1, max_assoc, max_self, mul_assoc] using h

end GraphQuantitativeSuccessor

section GraphJetBounds

universe u v

theorem exists_bound_normal_graph_jets (m : ℕ) (C : ℝ) (hC0 : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (N : Type u) (E : Type v)
        [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
        [NormedAddCommGroup E] [NormedSpace ℝ E]
        (e : N × E → N) (g : E → N) (x : E),
        ContDiffAt ℝ (max m 1 : ℕ) e (g x, x) →
        ContDiffAt ℝ (max m 1 : ℕ) g x →
        (∀ᶠ y in 𝓝 x, g y + e (g y, y) = 0) →
        ‖fderiv ℝ (fun n : N => e (n, x)) (g x)‖ ≤ 1 / 2 →
        ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        (∀ i, i ≤ m → ‖iteratedFDeriv ℝ i e (g x, x)‖ ≤ C * δ) →
        ∀ j, j ≤ m → ‖iteratedFDeriv ℝ j g x‖ ≤ B * δ := by
  induction m with
  | zero =>
    refine ⟨C, hC0, ?_⟩
    intro N E _ _ _ _ _ e g x _he _hg hrel _hsmall δ _hδ0 _hδ1 herror j hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    rw [norm_iteratedFDeriv_zero]
    have hvalue : g x = -e (g x, x) := eq_neg_of_add_eq_zero_left hrel.self_of_nhds
    calc
      ‖g x‖ = ‖e (g x, x)‖ := (congrArg norm hvalue).trans (norm_neg _)
      _ ≤ C * δ := by simpa only [norm_iteratedFDeriv_zero] using herror 0 le_rfl
  | succ m ih =>
    obtain ⟨B, hB0, hbound⟩ := ih
    let D : ℝ := max B 1
    let K : ℝ := (m.factorial : ℝ) * C * D ^ m
    let F : ℝ := (2 : ℝ) ^ m * ((m.factorial : ℝ) *
      ((m.factorial : ℝ) * (2 : ℝ) ^ (m + 1)) * (max K 1) ^ m) * K
    have hD1 : 1 ≤ D := le_max_right _ _
    have hD0 : 0 ≤ D := zero_le_one.trans hD1
    have hK0 : 0 ≤ K := by dsimp [K]; positivity
    have hF0 : 0 ≤ F := by dsimp [F]; positivity
    refine ⟨max B F, hF0.trans (le_max_right _ _), ?_⟩
    intro N E _ _ _ _ _ e g x he hg hrel hsmall δ hδ0 hδ1 herror
    have horder : max m 1 ≤ max (m + 1) 1 := by omega
    have hprior : ∀ j, j ≤ m → ‖iteratedFDeriv ℝ j g x‖ ≤ B * δ :=
      hbound N E e g x
        (he.of_le (by exact_mod_cast horder))
        (hg.of_le (by exact_mod_cast horder)) hrel hsmall δ hδ0 hδ1
        (fun i hi => herror i (hi.trans (Nat.le_succ m)))
    have hgraph (i : ℕ) (hi : 1 ≤ i) (him : i ≤ m) :
        ‖iteratedFDeriv ℝ i g x‖ ≤ D ^ i := by
      calc
        ‖iteratedFDeriv ℝ i g x‖ ≤ B * δ := hprior i him
        _ ≤ B := (mul_le_mul_of_nonneg_left hδ1 hB0).trans_eq (mul_one B)
        _ ≤ D := le_max_left _ _
        _ = D ^ 1 := (pow_one D).symm
        _ ≤ D ^ i := pow_le_pow_right₀ hD1 hi
    have he' : ContDiffAt ℝ (m + 1 : ℕ) e (g x, x) :=
      he.of_le (by exact_mod_cast (le_max_left (m + 1) 1))
    have hg' : ContDiffAt ℝ (m + 1 : ℕ) g x :=
      hg.of_le (by exact_mod_cast (le_max_left (m + 1) 1))
    have hnext : ‖iteratedFDeriv ℝ (m + 1) g x‖ ≤ F * δ := by
      exact norm_iteratedFDeriv_normal_graph_succ_le e g x m he' hg' hrel hsmall
        C D δ hC0 hD1 hδ0 hδ1 (fun i _ hi => herror i hi) hgraph
    intro j hj
    by_cases hjm : j ≤ m
    · exact (hprior j hjm).trans (mul_le_mul_of_nonneg_right (le_max_left B F) hδ0)
    · have hjtop : j = m + 1 := by omega
      subst j
      exact hnext.trans (mul_le_mul_of_nonneg_right (le_max_right B F) hδ0)

end GraphJetBounds

section ContractionGraphJets

universe u v

theorem exists_uniform_contraction_graph_jets (m : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (N : Type u) (E : Type v)
        [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
        [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (U : Set E) (W : Set (E × N)), IsOpen U → IsOpen W →
        ∀ r δ : ℝ, 0 < r → 0 ≤ δ → δ ≤ 1 →
        U ×ˢ Metric.closedBall (0 : N) r ⊆ W →
        ∀ e : E × N → N, ContDiffOn ℝ (max m 1 : ℕ) e W →
        (∀ t ∈ U, ∀ z ∈ Metric.closedBall (0 : N) r, ‖e (t, z)‖ ≤ r / 4) →
        (∀ t ∈ U, ∀ z ∈ Metric.closedBall (0 : N) r,
          ‖fderiv ℝ (fun w : N => e (t, w)) z‖ ≤ 1 / 2) →
        (∀ p ∈ W, ∀ i, i ≤ m → ‖iteratedFDeriv ℝ i e p‖ ≤ C * δ) →
        ∃ g : E → N, ContDiffOn ℝ (max m 1 : ℕ) g U ∧
          (∀ t ∈ U, ‖g t‖ ≤ r / 4 ∧ g t + e (t, g t) = 0) ∧
          (∀ t ∈ U, ∀ z ∈ Metric.closedBall (0 : N) r,
            z + e (t, z) = 0 ↔ z = g t) ∧
          ∀ t ∈ U, ∀ j, j ≤ m → ‖iteratedFDeriv ℝ j g t‖ ≤ B * δ := by
  obtain ⟨B, hB, hjet⟩ := exists_bound_normal_graph_jets.{u,v} m C hC
  refine ⟨B, hB, ?_⟩
  intro N E _ _ _ _ _ _ U W hU hW r δ hr hδ0 hδ1 hcylinder e he hsmall hnormal herr
  have hn : ((max m 1 : ℕ) : ℕ∞ω) ≠ 0 := by
    have hpos : 0 < max m 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    exact_mod_cast hpos.ne'
  obtain ⟨g, hg, hvalue, huniq⟩ := exists_contDiffOn_contraction_graph
    hn hU hW hr hcylinder he hsmall hnormal
  refine ⟨g, hg, hvalue, huniq, ?_⟩
  let swap : N × E ≃ₗᵢ[ℝ] E × N := LinearIsometryEquiv.prodComm ℝ N E
  let e' : N × E → N := e ∘ swap
  intro t ht
  have hmem : g t ∈ Metric.closedBall (0 : N) r := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hvalue t ht).1.trans (by linarith)
  have hp : (t, g t) ∈ W := hcylinder ⟨ht, hmem⟩
  have he' : ContDiffAt ℝ (max m 1 : ℕ) e' (g t, t) := by
    change ContDiffAt ℝ (max m 1 : ℕ) (fun p : N × E => e (p.2, p.1)) (g t, t)
    exact (he.contDiffAt (hW.mem_nhds hp)).comp (g t, t)
      (contDiffAt_snd.prodMk contDiffAt_fst)
  have hrel : ∀ᶠ y in 𝓝 t, g y + e' (g y, y) = 0 := by
    filter_upwards [hU.mem_nhds ht] with y hy
    exact (hvalue y hy).2
  have hnorm : ‖fderiv ℝ (fun n : N => e' (n, t)) (g t)‖ ≤ 1 / 2 :=
    hnormal t ht (g t) hmem
  apply hjet N E e' g t he' (hg.contDiffAt (hU.mem_nhds ht)) hrel hnorm δ hδ0 hδ1
  intro i hi
  change ‖iteratedFDeriv ℝ i (e ∘ swap) (g t, t)‖ ≤ C * δ
  rw [swap.norm_iteratedFDeriv_comp_right]
  exact herr (t, g t) hp i hi

end ContractionGraphJets

end DifferentialGeometry.Analysis
