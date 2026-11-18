/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import DifferentialGeometry.Analysis.Integration.Convolution.IteratedDerivative
public import DifferentialGeometry.Analysis.Sobolev.Tools.Mollification.Basic
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.Basic

@[expose] public section

open MeasureTheory Filter Set Metric
open scoped ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Currents

noncomputable section

private theorem constancy_mollifier_iteratedFDeriv_norm_le_integral
    (n : ℕ) (phi : EuclideanSpace ℝ (Fin n) → ℝ)
    (hphi : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) phi) (hphic : HasCompactSupport phi)
    (q : ℕ) :
    ∃ C : ℝ, ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, Integrable g volume →
      ∀ x : EuclideanSpace ℝ (Fin n),
        ‖iteratedFDeriv ℝ q (convolution phi g (ContinuousLinearMap.lsmul ℝ ℝ) volume) x‖ ≤
          C * ∫ y, |g y| ∂volume := by
  have key : ∀ (k : ℕ) (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] ℝ →L[ℝ] F) (B : ℝ), 0 ≤ B →
      (∀ u t, ‖L u t‖ ≤ B * ‖u‖ * |t|) → ∀ f : EuclideanSpace ℝ (Fin n) → E,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → HasCompactSupport f → ∀ S : ℝ,
      (∀ t, ‖iteratedFDeriv ℝ k f t‖ ≤ S) → ∀ g : EuclideanSpace ℝ (Fin n) → ℝ,
      Integrable g volume → ∀ x,
        ‖iteratedFDeriv ℝ k (convolution f g L volume) x‖ ≤ B * S * ∫ y, |g y| ∂volume := by
    intro k
    induction k with
    | zero =>
      intro E F _ _ _ _ L B hB hL f hf hfc S hS g hg x
      rw [norm_iteratedFDeriv_zero, convolution_def]
      have hS' : ∀ t, ‖f t‖ ≤ S := fun t ↦ by simpa using hS t
      calc ‖∫ t, L (f t) (g (x - t)) ∂volume‖
          ≤ ∫ t, B * S * |g (x - t)| ∂volume := by
            apply norm_integral_le_of_norm_le
            · exact (hg.comp_sub_left x).abs.const_mul (B * S)
            · refine Filter.Eventually.of_forall fun t ↦ ?_
              calc ‖L (f t) (g (x - t))‖ ≤ B * ‖f t‖ * |g (x - t)| := hL _ _
                _ ≤ B * S * |g (x - t)| := by gcongr; exact hS' t
        _ = B * S * ∫ y, |g y| ∂volume := by
            rw [integral_const_mul]
            congr 1
            exact integral_sub_left_eq_self (fun y ↦ |g y|) volume x
    | succ k ih =>
      intro E F _ _ _ _ L B hB hL f hf hfc S hS g hg x
      have hderiv : fderiv ℝ (convolution f g L volume) =
          convolution (fderiv ℝ f) g (ContinuousLinearMap.precompL (EuclideanSpace ℝ (Fin n)) L)
            volume := by
        funext y
        exact (hfc.hasFDerivAt_convolution_left L (hf.of_le (mod_cast le_top))
          hg.locallyIntegrable y).fderiv
      rw [← norm_iteratedFDeriv_fderiv, hderiv]
      refine ih (EuclideanSpace ℝ (Fin n) →L[ℝ] E) (EuclideanSpace ℝ (Fin n) →L[ℝ] F)
        (ContinuousLinearMap.precompL (EuclideanSpace ℝ (Fin n)) L) B hB
        ?_ (fderiv ℝ f) (contDiff_infty_iff_fderiv.mp hf).2 (hfc.fderiv ℝ) S ?_ g hg x
      · intro u t
        refine ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (mul_nonneg hB (norm_nonneg u)) (abs_nonneg t)) fun v ↦ ?_
        rw [ContinuousLinearMap.precompL_apply]
        calc ‖L (u v) t‖ ≤ B * ‖u v‖ * |t| := hL _ _
          _ ≤ B * (‖u‖ * ‖v‖) * |t| := by gcongr; exact u.le_opNorm v
          _ = B * ‖u‖ * |t| * ‖v‖ := by ring
      · intro t
        rw [norm_iteratedFDeriv_fderiv]
        exact hS t
  obtain ⟨S, -, hS⟩ := hphic.exists_bound_iteratedFDeriv hphi q
  refine ⟨1 * S, fun g hg x ↦ key q ℝ ℝ (ContinuousLinearMap.lsmul ℝ ℝ) 1 zero_le_one ?_ phi hphi
    hphic S (fun t ↦ hS q le_rfl t) g hg x⟩
  intro u t
  simp [Real.norm_eq_abs]

private theorem constancy_closed_kills_partial_derivatives
    (m : ℕ) (U : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (T : CurrentOn U (m + 1)) (hT : T.boundary = 0)
    (a : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a) (hac : HasCompactSupport a)
    (haU : tsupport a ⊆ U) (j : Fin (m + 1)) (omega : TestFormOn U (m + 1))
    (homega : ∀ x, (omega : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) x
      (fun i ↦ EuclideanSpace.single i (1 : ℝ)) =
        fderiv ℝ a x (EuclideanSpace.single j (1 : ℝ))) :
    T omega = 0 := by
  classical
  set e : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun k ↦ EuclideanSpace.single k (1 : ℝ) with he
  set dx : Covector (EuclideanSpace ℝ (Fin (m + 1))) (m + 1) :=
    wedgeCovectors (m + 1) (fun i ↦ EuclideanSpace.proj i) with hdx
  have hdx_e : dx e = 1 := by
    rw [hdx, wedgeCovectors_apply_det]
    have : (Matrix.of fun i k : Fin (m + 1) ↦
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) (e k)) = 1 := by
      ext i k
      simp [he, Matrix.one_apply]
    rw [this, Matrix.det_one]
  have htop : ∀ alpha beta : Covector (EuclideanSpace ℝ (Fin (m + 1))) (m + 1),
      alpha e = beta e → alpha = beta := by
    intro alpha beta h
    let b : Module.Basis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1))) :=
      (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
    have hb : (⇑b) = e := by
      funext i
      simp [b, he]
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    rw [AlternatingMap.eq_smul_basis_det b alpha.toAlternatingMap,
      AlternatingMap.eq_smul_basis_det b beta.toAlternatingMap]
    congr 1
    simp only [ContinuousAlternatingMap.coe_toAlternatingMap, hb]
    exact h
  set iota : Covector (EuclideanSpace ℝ (Fin (m + 1))) m := dx.curryLeft (e j) with hiota
  have hiota_val : ∀ i : Fin (m + 1),
      iota (i.removeNth e) = if i = j then ((-1 : ℤ) ^ (j : ℕ) : ℤ) else 0 := by
    intro i
    rw [hiota, ContinuousAlternatingMap.curryLeft_apply_apply]
    split_ifs with hij
    · subst hij
      have hcons : (Matrix.vecCons (e i) (i.removeNth e) :
          Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) =
          e ∘ ⇑(Equiv.symm i.cycleRange) :=
        Fin.cons_removeNth_eq_comp_cycleRange_symm e i
      rw [hcons]
      have hperm := dx.toAlternatingMap.map_perm e (Equiv.symm i.cycleRange)
      simp only [ContinuousAlternatingMap.coe_toAlternatingMap] at hperm
      rw [hperm, Equiv.Perm.sign_symm, Fin.sign_cycleRange, hdx_e, Units.smul_def]
      push_cast
      simp
    · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := j) (y := i) (Ne.symm hij)
      rw [Int.cast_zero]
      apply dx.map_eq_zero_of_eq _ (i := 0) (j := k.succ)
      · simp [Matrix.vecCons, Fin.removeNth_apply, hk]
      · exact (Fin.succ_ne_zero k).symm
  have hsmooth : IsSmoothForm (fun x ↦ a x • iota) := ha.smul contDiff_const
  have hcs : HasCompactSupport (fun x ↦ a x • iota) := hac.smul_right
  have hsupp : tsupport (fun x ↦ a x • iota) ⊆ U :=
    (tsupport_smul_subset_left a (fun _ ↦ iota)).trans haU
  let eta : TestFormOn U m := ⟨fun x ↦ a x • iota, ⟨⟨hsmooth, hcs⟩, hsupp⟩⟩
  have hda : Differentiable ℝ a := ha.differentiable (by simp)
  have hdeta_e : ∀ x, extDeriv (fun y ↦ a y • iota) x e =
      fderiv ℝ a x (EuclideanSpace.single j (1 : ℝ)) := by
    intro x
    rw [extDeriv_apply ((hda x).smul_const iota)]
    have hterm : ∀ i : Fin (m + 1),
        (fderiv ℝ (fun y ↦ (a y • iota) (i.removeNth e)) x) (e i) =
          fderiv ℝ a x (e i) * iota (i.removeNth e) := by
      intro i
      have hfun : (fun y ↦ (a y • iota) (i.removeNth e)) =
          fun y ↦ a y * iota (i.removeNth e) := by
        funext y
        simp
      rw [hfun, fderiv_mul_const (hda x)]
      simp [mul_comm]
    simp only [hterm, hiota_val]
    rw [Finset.sum_eq_single j]
    · simp only [ite_true, zsmul_eq_mul]
      push_cast
      have hsq : ((-1 : ℝ) ^ (j : ℕ)) * ((-1 : ℝ) ^ (j : ℕ)) = 1 := by
        rw [← mul_pow]; norm_num
      calc ((-1 : ℝ) ^ (j : ℕ)) * (fderiv ℝ a x (e j) * (-1 : ℝ) ^ (j : ℕ))
          = (((-1 : ℝ) ^ (j : ℕ)) * ((-1 : ℝ) ^ (j : ℕ))) * fderiv ℝ a x (e j) := by ring
        _ = fderiv ℝ a x (e j) := by rw [hsq, one_mul]
    · intro i _ hij
      simp [hij]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hdeta : extDerivTestOn U m eta = omega := by
    apply Subtype.ext
    funext x
    apply htop
    rw [homega x]
    exact hdeta_e x
  have h1 : T omega = T.boundary eta := by
    rw [CurrentOn.boundary_apply, hdeta]
  rw [h1, hT]
  rfl

private theorem constancy_topForm_scalar_reduction
    (m : ℕ) (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (T : CurrentOn U (m + 1)) :
    ∃ u : (EuclideanSpace ℝ (Fin (m + 1)) → ℝ) → ℝ,
      (∀ omega : TestFormOn U (m + 1),
        T omega = u (fun x ↦ (omega : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) x
          (fun i ↦ EuclideanSpace.single i (1 : ℝ)))) ∧
      (∀ b : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b → HasCompactSupport b → tsupport b ⊆ U →
        ∃ omega : TestFormOn U (m + 1), ∀ x,
          (omega : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) x
            (fun i ↦ EuclideanSpace.single i (1 : ℝ)) = b x) ∧
      (∀ a b : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a → HasCompactSupport a → tsupport a ⊆ U →
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b → HasCompactSupport b → tsupport b ⊆ U →
        u (a + b) = u a + u b) ∧
      (∀ (c : ℝ) (a : EuclideanSpace ℝ (Fin (m + 1)) → ℝ),
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a → HasCompactSupport a → tsupport a ⊆ U →
        u (c • a) = c * u a) ∧
      (∀ (a : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (b : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
        (K : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        IsCompact K → K ⊆ U → (∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (a k)) →
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b → (∀ k, tsupport (a k) ⊆ K) → tsupport b ⊆ K →
        (∀ q : ℕ, TendstoUniformly (fun k x ↦ iteratedFDeriv ℝ q (a k) x)
          (fun x ↦ iteratedFDeriv ℝ q b x) atTop) →
        Tendsto (fun k ↦ u (a k)) atTop (nhds (u b))) := by
  classical
  set e : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  set dx : Covector (EuclideanSpace ℝ (Fin (m + 1))) (m + 1) :=
    wedgeCovectors (m + 1) (fun i ↦ EuclideanSpace.proj i)
  have hdx_apply : ∀ v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)),
      dx v = (Matrix.of fun i j ↦ (v j) i).det := fun v ↦ wedgeCovectors_apply_det _ _ v
  have hdx_e : dx e = 1 := by
    have h1 : (Matrix.of fun i j ↦ (e j) i :
        Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) = 1 := by
      ext i j
      simp [e, Matrix.one_apply]
    rw [hdx_apply, h1, Matrix.det_one]
  have hrep : ∀ alpha : Covector (EuclideanSpace ℝ (Fin (m + 1))) (m + 1),
      alpha = alpha e • dx := by
    intro alpha
    ext v
    set B := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
    have hB : (⇑B) = e := by
      funext i
      simp [B, e]
    have hdet : B.det v = dx v := by
      rw [Module.Basis.det_apply, hdx_apply]
      congr 1
    have h := congrArg (fun f ↦ f v) (AlternatingMap.eq_smul_basis_det B alpha.toAlternatingMap)
    simp only [AlternatingMap.smul_apply, ContinuousAlternatingMap.coe_toAlternatingMap, hB,
      hdet] at h
    simpa using h
  set L : ℝ →L[ℝ] Covector (EuclideanSpace ℝ (Fin (m + 1))) (m + 1) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight dx
  have hL_apply : ∀ t, L t = t • dx := fun _ ↦ rfl
  have hL_e : ∀ t, L t e = t := fun t ↦ by
    rw [hL_apply, ContinuousAlternatingMap.smul_apply, hdx_e, smul_eq_mul, mul_one]
  let adm : (EuclideanSpace ℝ (Fin (m + 1)) → ℝ) → Prop := fun b ↦
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b ∧ HasCompactSupport b ∧ tsupport b ⊆ U
  have hmem : ∀ b, adm b → (fun x ↦ L (b x)) ∈ testFormOnSubmodule U (m + 1) := fun b hb ↦
    ⟨⟨L.contDiff.comp hb.1, hb.2.1.comp_left (map_zero L)⟩,
      (tsupport_comp_subset (map_zero L) b).trans hb.2.2⟩
  let lift : ∀ b, adm b → TestFormOn U (m + 1) := fun b hb ↦ ⟨fun x ↦ L (b x), hmem b hb⟩
  let u : (EuclideanSpace ℝ (Fin (m + 1)) → ℝ) → ℝ := fun b ↦
    if h : adm b then T (lift b h) else 0
  have hu : ∀ b (hb : adm b), u b = T (lift b hb) := fun b hb ↦ dite_eq_left hb
  have hadm_add : ∀ a b, adm a → adm b → adm (a + b) := fun a b ha hb ↦
    ⟨ha.1.add hb.1, ha.2.1.add hb.2.1, (tsupport_add a b).trans (union_subset ha.2.2 hb.2.2)⟩
  have hadm_smul : ∀ (c : ℝ) a, adm a → adm (c • a) := fun c a ha ↦
    ⟨ha.1.const_smul c, ha.2.1.smul_left (f := fun _ ↦ c),
      (tsupport_smul_subset_right (fun _ ↦ c) a).trans ha.2.2⟩
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · intro omega
    have homega := omega.property
    have ha : adm (fun x ↦ (omega : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) x e) :=
      ⟨(ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ e).contDiff.comp
          homega.1.1,
        homega.1.2.comp_left (g := fun alpha : Covector (EuclideanSpace ℝ (Fin (m + 1))) (m + 1) ↦
          alpha e) rfl,
        (tsupport_comp_subset (g := fun alpha : Covector (EuclideanSpace ℝ (Fin (m + 1))) (m + 1) ↦
          alpha e) rfl _).trans homega.2⟩
    rw [hu _ ha]
    congr 1
    apply Subtype.ext
    funext x
    exact hrep ((omega : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) x)
  · intro b hb hcb hsb
    exact ⟨lift b ⟨hb, hcb, hsb⟩, fun x ↦ hL_e (b x)⟩
  · intro a b ha hca hsa hb hcb hsb
    have ha' : adm a := ⟨ha, hca, hsa⟩
    have hb' : adm b := ⟨hb, hcb, hsb⟩
    rw [hu _ (hadm_add a b ha' hb'), hu a ha', hu b hb']
    have : lift (a + b) (hadm_add a b ha' hb') = lift a ha' + lift b hb' := by
      apply Subtype.ext
      funext x
      exact map_add L (a x) (b x)
    rw [this]
    exact map_add T.toAlgebraicCurrent _ _
  · intro c a ha hca hsa
    have ha' : adm a := ⟨ha, hca, hsa⟩
    rw [hu _ (hadm_smul c a ha'), hu a ha']
    have : lift (c • a) (hadm_smul c a ha') = c • lift a ha' := by
      apply Subtype.ext
      funext x
      exact map_smul L c (a x)
    rw [this]
    exact map_smul T.toAlgebraicCurrent c _
  · intro a b K hK hKU ha hb hsa hsb hconv
    have ha' : ∀ k, adm (a k) := fun k ↦
      ⟨ha k, hK.of_isClosed_subset (isClosed_tsupport _) (hsa k), (hsa k).trans hKU⟩
    have hb' : adm b := ⟨hb, hK.of_isClosed_subset (isClosed_tsupport _) hsb, hsb.trans hKU⟩
    simp only [hu _ (ha' _), hu b hb']
    rw [← tendsto_sub_nhds_zero_iff]
    set omegaSeq : ℕ → TestFormOn U (m + 1) := fun k ↦ lift (a k) (ha' k) - lift b hb'
    have hTomega : ∀ k, T (omegaSeq k) = T (lift (a k) (ha' k)) - T (lift b hb') := fun k ↦
      map_sub T.toAlgebraicCurrent _ _
    simp only [← hTomega]
    apply T.continuous'
    refine ⟨K, hK, hKU, ?_, ?_, ?_⟩
    · intro k
      exact (tsupport_sub _ _).trans (union_subset
        ((tsupport_comp_subset (map_zero L) (a k)).trans (hsa k))
        ((tsupport_comp_subset (map_zero L) b).trans hsb))
    · simp
    · intro q
      apply TendstoUniformly.tendstoUniformlyOn
      rw [Metric.tendstoUniformly_iff]
      intro eps heps
      have hLpos : 0 < ‖L‖ + 1 := by positivity
      have hdelta : 0 < eps / (‖L‖ + 1) := div_pos heps hLpos
      filter_upwards [Metric.tendstoUniformly_iff.mp (hconv q) _ hdelta] with k hk x
      have hD : iteratedFDeriv ℝ q
          ((omegaSeq k : TestFormOn U (m + 1)) :
            EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) x =
          L.compContinuousMultilinearMap
            (iteratedFDeriv ℝ q (a k) x - iteratedFDeriv ℝ q b x) := by
        have h1 : ((omegaSeq k : TestFormOn U (m + 1)) :
            EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) = L ∘ (a k - b) := by
          funext y
          exact (map_sub L (a k y) (b y)).symm
        have hsub : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (a k - b) := (ha k).sub hb
        rw [h1, L.iteratedFDeriv_comp_left hsub.contDiffAt
          (by exact_mod_cast le_top), iteratedFDeriv_sub_apply
          ((ha k).contDiffAt.of_le (by exact_mod_cast le_top))
          (hb.contDiffAt.of_le (by exact_mod_cast le_top))]
      have h0 : iteratedFDeriv ℝ q
          (((0 : TestFormOn U (m + 1)) :
            EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))) x = 0 := by
        simp
      rw [hD, h0, dist_zero_left]
      calc ‖L.compContinuousMultilinearMap
              (iteratedFDeriv ℝ q (a k) x - iteratedFDeriv ℝ q b x)‖
          ≤ ‖L‖ * ‖iteratedFDeriv ℝ q (a k) x - iteratedFDeriv ℝ q b x‖ :=
            L.norm_compContinuousMultilinearMap_le _
        _ ≤ ‖L‖ * (eps / (‖L‖ + 1)) := by
            gcongr
            rw [← dist_eq_norm, dist_comm]
            exact (hk x).le
        _ < (‖L‖ + 1) * (eps / (‖L‖ + 1)) := mul_lt_mul_of_pos_right (lt_add_one _) hdelta
        _ = eps := by field_simp

private theorem constancy_mollified_functional_l1_bounded
    (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) (u : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    (hadd : ∀ a b : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a → HasCompactSupport a → tsupport a ⊆ U →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b → HasCompactSupport b → tsupport b ⊆ U →
      u (a + b) = u a + u b)
    (hsmul : ∀ (c : ℝ) (a : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a → HasCompactSupport a → tsupport a ⊆ U →
      u (c • a) = c * u a)
    (hcont : ∀ (a : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (b : EuclideanSpace ℝ (Fin n) → ℝ)
      (K : Set (EuclideanSpace ℝ (Fin n))),
      IsCompact K → K ⊆ U → (∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (a k)) →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b → (∀ k, tsupport (a k) ⊆ K) → tsupport b ⊆ K →
      (∀ q : ℕ, TendstoUniformly (fun k x ↦ iteratedFDeriv ℝ q (a k) x)
        (fun x ↦ iteratedFDeriv ℝ q b x) atTop) →
      Tendsto (fun k ↦ u (a k)) atTop (nhds (u b)))
    (x0 : EuclideanSpace ℝ (Fin n)) (rho eps : ℝ) (_hrho : 0 < rho) (_heps : 0 < eps)
    (hU : closedBall x0 (rho + eps) ⊆ U) (phi : EuclideanSpace ℝ (Fin n) → ℝ)
    (hphi : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) phi) (hphic : HasCompactSupport phi)
    (hphis : tsupport phi ⊆ closedBall 0 eps)
    (hBd : ∀ q : ℕ, ∃ C : ℝ, ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, Integrable g volume →
      ∀ x : EuclideanSpace ℝ (Fin n),
        ‖iteratedFDeriv ℝ q (convolution phi g (ContinuousLinearMap.lsmul ℝ ℝ) volume) x‖ ≤
          C * ∫ y, |g y| ∂volume) :
    (∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      IntegrableOn f (ball x0 rho) volume → IntegrableOn g (ball x0 rho) volume →
      u (convolution phi ((ball x0 rho).indicator (f + g)) (ContinuousLinearMap.lsmul ℝ ℝ) volume) =
        u (convolution phi ((ball x0 rho).indicator f) (ContinuousLinearMap.lsmul ℝ ℝ) volume) +
          u (convolution phi ((ball x0 rho).indicator g)
            (ContinuousLinearMap.lsmul ℝ ℝ) volume)) ∧
    (∀ (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ),
      IntegrableOn f (ball x0 rho) volume →
      u (convolution phi ((ball x0 rho).indicator (c • f)) (ContinuousLinearMap.lsmul ℝ ℝ) volume) =
        c * u (convolution phi ((ball x0 rho).indicator f)
          (ContinuousLinearMap.lsmul ℝ ℝ) volume)) ∧
    ∃ C : ℝ, ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, IntegrableOn f (ball x0 rho) volume →
      |u (convolution phi ((ball x0 rho).indicator f) (ContinuousLinearMap.lsmul ℝ ℝ) volume)| ≤
        C * ∫ x in ball x0 rho, |f x| ∂volume := by
  have hKc : IsCompact (closedBall x0 (rho + eps)) := isCompact_closedBall x0 (rho + eps)
  have hint : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, IntegrableOn f (ball x0 rho) volume →
      Integrable ((ball x0 rho).indicator f) volume :=
    fun f hf ↦ hf.integrable_indicator measurableSet_ball
  have hsmooth : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, IntegrableOn f (ball x0 rho) volume →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (convolution phi ((ball x0 rho).indicator f) (ContinuousLinearMap.lsmul ℝ ℝ) volume) :=
    fun f hf ↦ hphic.contDiff_convolution_left _ hphi (hint f hf).locallyIntegrable
  have hexists : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, IntegrableOn f (ball x0 rho) volume →
      ConvolutionExists phi ((ball x0 rho).indicator f) (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    fun f hf ↦ hphic.convolutionExists_left _ hphi.continuous (hint f hf).locallyIntegrable
  have hsupp : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      tsupport (convolution phi ((ball x0 rho).indicator f) (ContinuousLinearMap.lsmul ℝ ℝ) volume)
        ⊆ closedBall x0 (rho + eps) := by
    intro f
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
    obtain ⟨s, hs, t, ht, rfl⟩ := Set.mem_add.mp (support_convolution_subset _ hx)
    have hs' : ‖s‖ ≤ eps := mem_closedBall_zero_iff.mp (hphis (subset_tsupport _ hs))
    have ht' : t ∈ ball x0 rho := Set.support_indicator_subset ht
    rw [mem_ball, dist_eq_norm] at ht'
    rw [mem_closedBall, dist_eq_norm, add_sub_assoc]
    exact (norm_add_le _ _).trans (by linarith)
  have hcs : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      HasCompactSupport
        (convolution phi ((ball x0 rho).indicator f) (ContinuousLinearMap.lsmul ℝ ℝ) volume) :=
    fun f ↦ hKc.of_isClosed_subset (isClosed_tsupport _) (hsupp f)
  have hFadd : ∀ f g : EuclideanSpace ℝ (Fin n) → ℝ, IntegrableOn f (ball x0 rho) volume →
      IntegrableOn g (ball x0 rho) volume →
      u (convolution phi ((ball x0 rho).indicator (f + g)) (ContinuousLinearMap.lsmul ℝ ℝ) volume) =
        u (convolution phi ((ball x0 rho).indicator f) (ContinuousLinearMap.lsmul ℝ ℝ) volume) +
          u (convolution phi ((ball x0 rho).indicator g)
            (ContinuousLinearMap.lsmul ℝ ℝ) volume) := by
    intro f g hf hg
    rw [Set.indicator_add', (hexists f hf).distrib_add (hexists g hg)]
    exact hadd _ _ (hsmooth f hf) (hcs f) ((hsupp f).trans hU) (hsmooth g hg) (hcs g)
      ((hsupp g).trans hU)
  have hFsmul : ∀ (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ),
      IntegrableOn f (ball x0 rho) volume →
      u (convolution phi ((ball x0 rho).indicator (c • f)) (ContinuousLinearMap.lsmul ℝ ℝ) volume) =
        c * u (convolution phi ((ball x0 rho).indicator f)
          (ContinuousLinearMap.lsmul ℝ ℝ) volume) := by
    intro c f hf
    have hind : (ball x0 rho).indicator (c • f) = c • (ball x0 rho).indicator f :=
      Set.indicator_const_smul (ball x0 rho) c f
    rw [hind, convolution_smul]
    exact hsmul c _ (hsmooth f hf) (hcs f) ((hsupp f).trans hU)
  have hu0 : u 0 = 0 := by
    have h := hsmul 0 0 contDiff_zero_fun HasCompactSupport.zero (by simp)
    rwa [zero_smul, zero_mul] at h
  refine ⟨hFadd, hFsmul, ?_⟩
  by_contra hcon
  push Not at hcon
  choose f hfint hfbig using fun k : ℕ ↦ hcon ((k : ℝ) + 1)
  set F : ℕ → ℝ := fun k ↦
    u (convolution phi ((ball x0 rho).indicator (f k)) (ContinuousLinearMap.lsmul ℝ ℝ) volume)
  have hL1nn : ∀ h : EuclideanSpace ℝ (Fin n) → ℝ, 0 ≤ ∫ x in ball x0 rho, |h x| :=
    fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have hFne : ∀ k, F k ≠ 0 := by
    intro k hk
    have h1 := hfbig k
    have h2 : 0 ≤ ((k : ℝ) + 1) * ∫ x in ball x0 rho, |f k x| :=
      mul_nonneg (by positivity) (hL1nn _)
    change _ < |F k| at h1
    rw [hk, abs_zero] at h1
    linarith
  set g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k ↦ (F k)⁻¹ • f k with hgdef
  have hgint : ∀ k, IntegrableOn (g k) (ball x0 rho) volume := fun k ↦ (hfint k).smul _
  have hFg : ∀ k,
      u (convolution phi ((ball x0 rho).indicator (g k))
        (ContinuousLinearMap.lsmul ℝ ℝ) volume) = 1 :=
    fun k ↦ by rw [hFsmul _ _ (hfint k)]; exact inv_mul_cancel₀ (hFne k)
  have hgL1 : ∀ k : ℕ, ∫ x in ball x0 rho, |g k x| ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    have heq : ∫ x in ball x0 rho, |g k x| = |F k|⁻¹ * ∫ x in ball x0 rho, |f k x| := by
      simp only [hgdef, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv]
      exact integral_const_mul _ _
    have hpos : 0 < |F k| := abs_pos.mpr (hFne k)
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [heq, inv_mul_le_iff₀ hpos, mul_one_div, le_div_iff₀ hk1]
    have := hfbig k
    change _ < |F k| at this
    linarith
  have hunif : ∀ q : ℕ, TendstoUniformly
      (fun k x ↦ iteratedFDeriv ℝ q
        (convolution phi ((ball x0 rho).indicator (g k))
          (ContinuousLinearMap.lsmul ℝ ℝ) volume) x)
      (fun x ↦ iteratedFDeriv ℝ q (0 : EuclideanSpace ℝ (Fin n) → ℝ) x) atTop := by
    intro q
    obtain ⟨C, hC⟩ := hBd q
    rw [Metric.tendstoUniformly_iff]
    intro delta hdelta
    have hlim : Tendsto (fun k : ℕ ↦ max C 0 * (1 / ((k : ℝ) + 1))) atTop (nhds 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (max C 0)
    filter_upwards [hlim.eventually (gt_mem_nhds hdelta)] with k hk x
    have hzero : iteratedFDeriv ℝ q (0 : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by simp
    rw [hzero, dist_zero_left]
    have habs : ∫ y, |(ball x0 rho).indicator (g k) y| = ∫ y in ball x0 rho, |g k y| := by
      have hpt : (fun y ↦ |(ball x0 rho).indicator (g k) y|) =
          (ball x0 rho).indicator (fun y ↦ |g k y|) := by
        ext y
        by_cases hy : y ∈ ball x0 rho <;> simp [hy]
      rw [hpt, integral_indicator measurableSet_ball]
    calc ‖iteratedFDeriv ℝ q
          (convolution phi ((ball x0 rho).indicator (g k))
            (ContinuousLinearMap.lsmul ℝ ℝ) volume) x‖
        ≤ C * ∫ y, |(ball x0 rho).indicator (g k) y| := hC _ (hint _ (hgint k)) x
      _ = C * ∫ y in ball x0 rho, |g k y| := by rw [habs]
      _ ≤ max C 0 * ∫ y in ball x0 rho, |g k y| :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hL1nn _)
      _ ≤ max C 0 * (1 / ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (hgL1 k) (le_max_right _ _)
      _ < delta := hk
  have hlim := hcont
    (fun k ↦ convolution phi ((ball x0 rho).indicator (g k))
      (ContinuousLinearMap.lsmul ℝ ℝ) volume)
    0 (closedBall x0 (rho + eps)) hKc hU (fun k ↦ hsmooth _ (hgint k)) contDiff_zero_fun
    (fun k ↦ hsupp _) (by simp) hunif
  simp only [hFg, hu0] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

private theorem constancy_mdc_weak_partials_vanish
    (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) (u : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    (hu : ∀ a : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a → HasCompactSupport a →
      tsupport a ⊆ U → ∀ j : Fin n,
        u (fun x ↦ fderiv ℝ a x (EuclideanSpace.single j (1 : ℝ))) = 0)
    (x0 : EuclideanSpace ℝ (Fin n)) (rho eps : ℝ) (hU : closedBall x0 (rho + eps) ⊆ U)
    (phi : EuclideanSpace ℝ (Fin n) → ℝ)
    (hphi : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) phi) (hphic : HasCompactSupport phi)
    (hphis : tsupport phi ⊆ closedBall 0 eps)
    (theta : EuclideanSpace ℝ (Fin n) → ℝ)
    (h1 : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, IntegrableOn f (ball x0 rho) volume →
      u (convolution phi ((ball x0 rho).indicator f) (ContinuousLinearMap.lsmul ℝ ℝ) volume) =
        ∫ x in ball x0 rho, f x * theta x ∂volume)
    (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a) (hac : HasCompactSupport a)
    (has : tsupport a ⊆ ball x0 rho) (j : Fin n) :
    ∫ x, theta x * fderiv ℝ a x (EuclideanSpace.single j (1 : ℝ)) ∂volume = 0 := by
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by exact_mod_cast le_top)
  set v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1 : ℝ) with hv
  set d : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ fderiv ℝ a x v with hd
  have hdcont : Continuous d := (ha1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdsupp : tsupport d ⊆ tsupport a := tsupport_fderiv_apply_subset ℝ v
  have hdc : HasCompactSupport d := hac.fderiv_apply ℝ v
  have hdint : Integrable d volume := hdcont.integrable_of_hasCompactSupport hdc
  have hdzero : ∀ x, x ∉ ball x0 rho → d x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (has (hdsupp h)))
  have hind : (ball x0 rho).indicator d = d :=
    Set.indicator_eq_self.2 ((subset_tsupport d).trans (hdsupp.trans has))
  have hphili : LocallyIntegrable phi volume := hphi.continuous.locallyIntegrable
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (convolution phi a (ContinuousLinearMap.lsmul ℝ ℝ) volume) :=
    hphic.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hphi
      ha.continuous.locallyIntegrable
  have hcs : HasCompactSupport (convolution phi a (ContinuousLinearMap.lsmul ℝ ℝ) volume) :=
    hphic.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hac
  have hts : tsupport (convolution phi a (ContinuousLinearMap.lsmul ℝ ℝ) volume) ⊆ U := by
    refine (closure_minimal ?_ isClosed_closedBall).trans hU
    intro x hx
    obtain ⟨s, hs, t, ht, rfl⟩ :=
      Set.mem_add.1 (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hx)
    have hs' := hphis (subset_tsupport _ hs)
    have ht' := has (subset_tsupport _ ht)
    rw [mem_closedBall, dist_zero_right] at hs'
    rw [mem_ball, dist_eq_norm] at ht'
    rw [mem_closedBall, dist_eq_norm]
    calc ‖s + t - x0‖ = ‖s + (t - x0)‖ := by rw [add_sub_assoc]
      _ ≤ ‖s‖ + ‖t - x0‖ := norm_add_le _ _
      _ ≤ rho + eps := by linarith
  have hderiv : (fun x ↦ fderiv ℝ (convolution phi a (ContinuousLinearMap.lsmul ℝ ℝ) volume) x v) =
      convolution phi ((ball x0 rho).indicator d) (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    rw [hind]
    funext x
    rw [(hac.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hphili ha1 x).fderiv]
    exact convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) hphili (hac.fderiv ℝ)
      (ha1.continuous_fderiv one_ne_zero) x v
  have hu0 := hu _ hsm hcs hts j
  rw [← hv, hderiv, h1 d hdint.integrableOn] at hu0
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball x0 rho)
    (fun x hx ↦ by simp only [hd] at hdzero ⊢; rw [hdzero x hx, mul_zero])]
  simpa only [mul_comm] using hu0

theorem exists_smooth_approx_identity_ae_tendsto :
    ∀ n : ℕ, ∃ ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ k)) ∧
      (∀ k, HasCompactSupport (ψ k)) ∧
      (∀ k : ℕ, tsupport (ψ k) ⊆ closedBall 0 (1 / ((k : ℝ) + 1))) ∧
      (∀ k y, 0 ≤ ψ k y) ∧
      (∀ k, ∫ y, ψ k y ∂volume = 1) ∧
      ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, LocallyIntegrable g volume → ∀ᵐ x ∂volume,
        Tendsto (fun k ↦ convolution g (ψ k) (ContinuousLinearMap.lsmul ℝ ℝ) volume x)
          atTop (𝓝 (g x)) := by
  intro n
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε : ∀ k : ℕ, 0 < ε k := fun k ↦ by positivity
  refine ⟨fun k ↦ DifferentialGeometry.Analysis.Sobolev.mollifierEps (d := n) (hε k),
    fun k ↦ DifferentialGeometry.Analysis.Sobolev.mollifierEps_smooth (d := n) (hε k),
    fun k ↦ DifferentialGeometry.Analysis.Sobolev.mollifierEps_compactSupport (d := n) (hε k),
    fun k ↦ (DifferentialGeometry.Analysis.Sobolev.mollifierEps_tsupport_eq (d := n) (hε k)).subset,
    fun k y ↦ DifferentialGeometry.Analysis.Sobolev.mollifierEps_nonneg (d := n) (hε k) y,
    fun k ↦ DifferentialGeometry.Analysis.Sobolev.mollifierEps_integral_eq_one (d := n) (hε k),
    fun g hg ↦ ?_⟩
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [DifferentialGeometry.Analysis.Sobolev.ae_tendsto_mollifyEps_of_locallyIntegrable
    (d := n) hε ht hg] with x hx
  exact hx.congr fun k ↦ DifferentialGeometry.Analysis.Sobolev.mollifyEps_eq_convolution_swap
    (d := n) (hε k) g x

private theorem constancy_mdc_ae_const_of_weak_partials_vanish
    (n : ℕ) (theta : EuclideanSpace ℝ (Fin n) → ℝ) (htheta : LocallyIntegrable theta volume)
    (x0 : EuclideanSpace ℝ (Fin n)) (rho : ℝ) (hrho : 0 < rho)
    (hw : ∀ a : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a → HasCompactSupport a →
      tsupport a ⊆ ball x0 rho → ∀ j : Fin n,
        ∫ x, theta x * fderiv ℝ a x (EuclideanSpace.single j (1 : ℝ)) ∂volume = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict (ball x0 rho), theta x = c := by
  let eps : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have heps : ∀ k, 0 < eps k := fun _ ↦ by positivity
  let psi : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k ↦
    DifferentialGeometry.Analysis.Sobolev.mollifierEps (d := n) (heps k)
  have hpsis : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (psi k) := fun k ↦
    DifferentialGeometry.Analysis.Sobolev.mollifierEps_smooth (d := n) (heps k)
  have hpsic : ∀ k, HasCompactSupport (psi k) := fun k ↦
    DifferentialGeometry.Analysis.Sobolev.mollifierEps_compactSupport (d := n) (heps k)
  have hpsit : ∀ k : ℕ, tsupport (psi k) ⊆ closedBall 0 (1 / ((k : ℝ) + 1)) := fun k ↦
    (DifferentialGeometry.Analysis.Sobolev.mollifierEps_tsupport_eq (d := n) (heps k)).subset
  have hpsilim : ∀ᵐ x ∂volume,
      Tendsto (fun k ↦ convolution theta (psi k) (ContinuousLinearMap.lsmul ℝ ℝ) volume x)
        atTop (nhds (theta x)) := by
    have hae := DifferentialGeometry.Analysis.Sobolev.ae_tendsto_mollifyEps_of_locallyIntegrable
      (d := n) heps tendsto_one_div_add_atTop_nhds_zero_nat htheta
    filter_upwards [hae] with x hx
    exact hx.congr fun k ↦
      DifferentialGeometry.Analysis.Sobolev.mollifyEps_eq_convolution_swap (d := n) (heps k) theta x
  have hd : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      closedBall x (1 / ((k : ℝ) + 1)) ⊆ ball x0 rho →
      fderiv ℝ (convolution theta (psi k) (ContinuousLinearMap.lsmul ℝ ℝ) volume) x = 0 := by
    intro k x hx
    have hpsi1 : ContDiff ℝ 1 (psi k) := (hpsis k).of_le (by exact_mod_cast le_top)
    let a : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ psi k (x - y)
    have ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a :=
      (hpsis k).comp (contDiff_const.sub contDiff_id)
    have hac : HasCompactSupport a := (hpsic k).comp_homeomorph (Homeomorph.subLeft x)
    have has : tsupport a ⊆ ball x0 rho := by
      refine (tsupport_comp_subset_preimage (psi k) (continuous_const.sub continuous_id)).trans ?_
      intro y hy
      apply hx
      have hy' := hpsit k hy
      rw [mem_closedBall, dist_eq_norm, sub_zero] at hy'
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
      exact hy'
    have hda : ∀ y, fderiv ℝ a y = -(fderiv ℝ (psi k) (x - y)) := by
      intro y
      have h1 : HasFDerivAt (psi k) (fderiv ℝ (psi k) (x - y)) (x - y) :=
        ((hpsi1.differentiable one_ne_zero) (x - y)).hasFDerivAt
      have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ x - y)
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y :=
        (hasFDerivAt_id y).const_sub x
      simpa [a, Function.comp_def] using (h1.comp y h2).fderiv
    rw [((hpsic k).hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      htheta hpsi1 x).fderiv]
    apply ContinuousLinearMap.coe_injective
    refine (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun j ↦ ?_
    rw [ContinuousLinearMap.coe_coe, convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ)
      htheta ((hpsic k).fderiv ℝ) (hpsi1.continuous_fderiv one_ne_zero)]
    have hz := hw a ha hac has j
    simp only [hda, neg_apply, mul_neg, integral_neg, neg_eq_zero] at hz
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, LinearMap.zero_apply,
      ContinuousLinearMap.toLinearMap_zero]
    simpa only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hz
  have hconst : ∀ (k : ℕ) (x y : EuclideanSpace ℝ (Fin n)),
      x ∈ ball x0 (rho - 1 / ((k : ℝ) + 1)) → y ∈ ball x0 (rho - 1 / ((k : ℝ) + 1)) →
      convolution theta (psi k) (ContinuousLinearMap.lsmul ℝ ℝ) volume x =
        convolution theta (psi k) (ContinuousLinearMap.lsmul ℝ ℝ) volume y := by
    intro k x y hx hy
    have hdiff : Differentiable ℝ
        (convolution theta (psi k) (ContinuousLinearMap.lsmul ℝ ℝ) volume) :=
      ((hpsic k).contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) htheta
        (hpsis k)).differentiable (by simp)
    refine isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
      hdiff.differentiableOn ?_ hx hy
    intro z hz
    apply hd k z
    intro w hw'
    rw [mem_ball] at hz ⊢
    rw [mem_closedBall] at hw'
    calc dist w x0 ≤ dist w z + dist z x0 := dist_triangle _ _ _
      _ < rho := by linarith
  have hpos : volume (ball x0 rho) ≠ 0 := (measure_ball_pos volume x0 hrho).ne'
  obtain ⟨x1, hx1, hlim1⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hpos (ae_restrict_of_ae hpsilim)
  refine ⟨theta x1, ?_⟩
  filter_upwards [ae_restrict_of_ae hpsilim, ae_restrict_mem measurableSet_ball] with x hx hxb
  apply tendsto_nhds_unique hx
  apply hlim1.congr'
  have hr : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have e1 : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < rho - dist x1 x0 :=
    hr.eventually (gt_mem_nhds (by have := mem_ball.mp hx1; linarith))
  have e2 : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < rho - dist x x0 :=
    hr.eventually (gt_mem_nhds (by have := mem_ball.mp hxb; linarith))
  filter_upwards [e1, e2] with k hk1 hk2
  exact hconst k x1 x (by rw [mem_ball]; linarith) (by rw [mem_ball]; linarith)

private theorem constancy_mollified_density_const
    (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) (u : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    (hu : ∀ a : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a → HasCompactSupport a →
      tsupport a ⊆ U → ∀ j : Fin n,
        u (fun x ↦ fderiv ℝ a x (EuclideanSpace.single j (1 : ℝ))) = 0)
    (x0 : EuclideanSpace ℝ (Fin n)) (rho eps : ℝ) (hrho : 0 < rho) (_heps : 0 < eps)
    (hU : closedBall x0 (rho + eps) ⊆ U)
    (phi : EuclideanSpace ℝ (Fin n) → ℝ)
    (hphi : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) phi) (hphic : HasCompactSupport phi)
    (hphis : tsupport phi ⊆ closedBall 0 eps)
    (theta : EuclideanSpace ℝ (Fin n) → ℝ) (hthetam : Measurable theta)
    (hthetab : ∃ M : ℝ, ∀ x, |theta x| ≤ M)
    (h1 : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, IntegrableOn f (ball x0 rho) volume →
      u (convolution phi ((ball x0 rho).indicator f) (ContinuousLinearMap.lsmul ℝ ℝ) volume) =
        ∫ x in ball x0 rho, f x * theta x ∂volume) :
    ∃ c : ℝ, ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, IntegrableOn f (ball x0 rho) volume →
      u (convolution phi ((ball x0 rho).indicator f) (ContinuousLinearMap.lsmul ℝ ℝ) volume) =
        c * ∫ x in ball x0 rho, f x ∂volume := by
  obtain ⟨M, hM⟩ := hthetab
  have hthetali : LocallyIntegrable theta volume :=
    locallyIntegrable_iff.2 fun K hK ↦
      Measure.integrableOn_of_bounded (M := M) hK.measure_lt_top.ne hthetam.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ (Real.norm_eq_abs (theta x)).le.trans (hM x))
  have hw := constancy_mdc_weak_partials_vanish n U u hu x0 rho eps hU phi hphi hphic hphis theta h1
  obtain ⟨c, hc⟩ :=
    constancy_mdc_ae_const_of_weak_partials_vanish n theta hthetali x0 rho hrho hw
  refine ⟨c, fun f hf ↦ ?_⟩
  rw [h1 f hf, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hc] with x hx
  rw [hx, mul_comm]

private theorem constancy_local_of_mollified_const
    (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) (u : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    (hC : ∀ (a : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (b : EuclideanSpace ℝ (Fin n) → ℝ)
      (K : Set (EuclideanSpace ℝ (Fin n))),
      IsCompact K → K ⊆ U → (∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (a k)) →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b → (∀ k, tsupport (a k) ⊆ K) → tsupport b ⊆ K →
      (∀ q : ℕ, TendstoUniformly (fun k x ↦ iteratedFDeriv ℝ q (a k) x)
        (fun x ↦ iteratedFDeriv ℝ q b x) atTop) →
      Tendsto (fun k ↦ u (a k)) atTop (nhds (u b)))
    (x0 : EuclideanSpace ℝ (Fin n)) (rho R : ℝ) (_hrho : 0 < rho)
    (hRU : closedBall x0 R ⊆ U)
    (psi : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (r : ℕ → ℝ)
    (hpsic : ∀ k, Continuous (psi k)) (hpsis : ∀ k, tsupport (psi k) ⊆ closedBall 0 (r k))
    (hr0 : ∀ k, 0 ≤ r k) (hrR : ∀ k, rho + r k ≤ R)
    (hconv : ∀ b : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b → HasCompactSupport b → ∀ q : ℕ,
      TendstoUniformly (fun k x ↦ iteratedFDeriv ℝ q
        (convolution (psi k) b (ContinuousLinearMap.lsmul ℝ ℝ) volume) x)
        (fun x ↦ iteratedFDeriv ℝ q b x) atTop)
    (c : ℕ → ℝ)
    (hc : ∀ (k : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ), IntegrableOn f (ball x0 rho) volume →
      u (convolution (psi k) ((ball x0 rho).indicator f) (ContinuousLinearMap.lsmul ℝ ℝ) volume) =
        c k * ∫ x in ball x0 rho, f x ∂volume) :
    ∃ c0 : ℝ, ∀ b : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b → HasCompactSupport b → tsupport b ⊆ ball x0 rho →
      u b = c0 * ∫ x, b x ∂volume := by
  have key : ∀ b : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b → HasCompactSupport b → tsupport b ⊆ ball x0 rho →
      Tendsto (fun k ↦ c k * ∫ x, b x ∂volume) atTop (nhds (u b)) := by
    intro b hb hbc hbs
    have hrep : ∀ k, u (convolution (psi k) b (ContinuousLinearMap.lsmul ℝ ℝ) volume) =
        c k * ∫ x, b x ∂volume := by
      intro k
      have hint : IntegrableOn b (ball x0 rho) volume :=
        (hb.continuous.integrable_of_hasCompactSupport hbc).integrableOn
      have hind : (ball x0 rho).indicator b = b :=
        Set.indicator_eq_self.2 ((subset_tsupport b).trans hbs)
      have hset : ∫ x in ball x0 rho, b x ∂volume = ∫ x, b x ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
          image_eq_zero_of_notMem_tsupport fun h ↦ hx (hbs h)
      have h := hc k b hint
      rwa [hind, hset] at h
    have hsmooth : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (convolution (psi k) b (ContinuousLinearMap.lsmul ℝ ℝ) volume) := fun k ↦
      hbc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (hpsic k).locallyIntegrable hb
    have hsupp : ∀ k, tsupport (convolution (psi k) b (ContinuousLinearMap.lsmul ℝ ℝ) volume) ⊆
        closedBall x0 R := by
      intro k
      refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
      obtain ⟨s, hs, t, ht, rfl⟩ :=
        Set.mem_add.1 (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hx)
      have h1 : ‖s‖ ≤ r k := mem_closedBall_zero_iff.1 (hpsis k (subset_tsupport _ hs))
      have h2 : ‖t - x0‖ < rho := by
        have h := hbs (subset_tsupport _ ht)
        rwa [mem_ball, dist_eq_norm] at h
      rw [mem_closedBall, dist_eq_norm, add_sub_assoc]
      linarith [norm_add_le s (t - x0), hrR k]
    have hbK : tsupport b ⊆ closedBall x0 R :=
      hbs.trans (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith [hrR 0, hr0 0])))
    exact Tendsto.congr hrep
      (hC (fun k ↦ convolution (psi k) b (ContinuousLinearMap.lsmul ℝ ℝ) volume) b
        (closedBall x0 R) (isCompact_closedBall x0 R) hRU hsmooth hb hsupp hbK (hconv b hb hbc))
  by_cases h : ∃ b0 : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b0 ∧ HasCompactSupport b0 ∧
      tsupport b0 ⊆ ball x0 rho ∧ ∫ x, b0 x ∂volume ≠ 0
  · obtain ⟨b0, hb0, hb0c, hb0s, hI⟩ := h
    refine ⟨u b0 / ∫ x, b0 x ∂volume, fun b hb hbc hbs ↦ ?_⟩
    have hck : Tendsto c atTop (nhds (u b0 / ∫ x, b0 x ∂volume)) :=
      Tendsto.congr (fun k ↦ mul_div_cancel_right₀ (c k) hI)
        ((key b0 hb0 hb0c hb0s).div_const _)
    exact tendsto_nhds_unique (key b hb hbc hbs) (hck.mul_const _)
  · push Not at h
    refine ⟨0, fun b hb hbc hbs ↦ ?_⟩
    have h0 := h b hb hbc hbs
    have hlim := key b hb hbc hbs
    simp only [h0, mul_zero] at hlim ⊢
    exact tendsto_nhds_unique hlim tendsto_const_nhds

private theorem constancy_riesz_bounded_density_of_dominated_additive
    {alpha : Type} [MeasurableSpace alpha] (mu : Measure alpha) [IsFiniteMeasure mu]
    (nu : Set alpha → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hadd : ∀ A B : Set alpha, MeasurableSet A → MeasurableSet B → Disjoint A B →
      nu (A ∪ B) = nu A + nu B)
    (hdom : ∀ A : Set alpha, MeasurableSet A → |nu A| ≤ C * mu.real A) :
    ∃ theta : alpha → ℝ, Measurable theta ∧ (∀ x, |theta x| ≤ C) ∧
      ∀ A : Set alpha, MeasurableSet A → nu A = ∫ x in A, theta x ∂mu := by
  have hnu0 : nu ∅ = 0 := by
    have h := hdom ∅ MeasurableSet.empty
    rw [measureReal_empty, mul_zero] at h
    exact abs_nonpos_iff.mp h
  set g : Set alpha → ℝ := fun A ↦ nu A + C * mu.real A with hg_def
  have hg_nonneg : ∀ A, MeasurableSet A → 0 ≤ g A := fun A hA ↦ by
    have h := hdom A hA
    have := neg_abs_le (nu A)
    simp only [hg_def]; linarith
  have hg_le : ∀ A, MeasurableSet A → g A ≤ 2 * C * mu.real A := fun A hA ↦ by
    have h := hdom A hA
    have := le_abs_self (nu A)
    simp only [hg_def]; linarith
  have hg_add : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B →
      g (A ∪ B) = g A + g B := by
    intro A B hA hB hAB
    simp only [hg_def]
    rw [hadd A B hA hB hAB, measureReal_union hAB hB]; ring
  have hfin : ∀ s : ℕ → Set alpha, (∀ i, MeasurableSet (s i)) →
      Pairwise (Function.onFun Disjoint s) →
      ∀ N, g (⋃ i ∈ Finset.range N, s i) = ∑ i ∈ Finset.range N, g (s i) := by
    intro s hs hd N
    induction N with
    | zero => simp [hg_def, hnu0]
    | succ N ih =>
      rw [Finset.range_add_one, Finset.set_biUnion_insert,
        Finset.sum_insert Finset.notMem_range_self,
        hg_add _ _ (hs N) (Finset.measurableSet_biUnion _ fun i _ ↦ hs i), ih]
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hd (Finset.mem_range.mp hi).ne'
  have hcount : ∀ s : ℕ → Set alpha, (∀ i, MeasurableSet (s i)) →
      Pairwise (Function.onFun Disjoint s) → HasSum (fun i ↦ g (s i)) (g (⋃ i, s i)) := by
    intro s hs hd
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ hg_nonneg _ (hs i))]
    set S : ℕ → Set alpha := fun N ↦ ⋃ i ∈ Finset.range N, s i with hS_def
    have hSm : ∀ N, MeasurableSet (S N) := fun N ↦
      Finset.measurableSet_biUnion _ fun i _ ↦ hs i
    have hA : MeasurableSet (⋃ i, s i) := MeasurableSet.iUnion hs
    have hSA : ∀ N, S N ⊆ ⋃ i, s i := fun N ↦ Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion s i
    have hmono : Monotone S := by
      intro a b hab x hx
      simp only [hS_def, Set.mem_iUnion, Finset.mem_range] at hx ⊢
      obtain ⟨i, hi, hx⟩ := hx
      exact ⟨i, by omega, hx⟩
    have hU : ⋃ N, S N = ⋃ i, s i := by
      ext x
      simp only [hS_def, Set.mem_iUnion, Finset.mem_range]
      constructor
      · rintro ⟨N, i, _, hx⟩; exact ⟨i, hx⟩
      · rintro ⟨i, hx⟩; exact ⟨i + 1, i, by omega, hx⟩
    have hlim : Tendsto (fun N ↦ mu.real (S N)) atTop (nhds (mu.real (⋃ i, s i))) := by
      have h := tendsto_measure_iUnion_atTop (μ := mu) hmono
      rw [hU] at h
      exact (ENNReal.tendsto_toReal (measure_ne_top mu _)).comp h
    have hdiff : ∀ N, g (⋃ i, s i) = g (S N) + g ((⋃ i, s i) \ S N) := fun N ↦ by
      rw [← hg_add _ _ (hSm N) (hA.diff (hSm N)) disjoint_sdiff_right,
        Set.union_sdiff_cancel (hSA N)]
    have hS : Tendsto (fun N ↦ g (S N)) atTop (nhds (g (⋃ i, s i))) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun N ↦ g (⋃ i, s i) - 2 * C * (mu.real (⋃ i, s i) - mu.real (S N)))
        (h := fun _ ↦ g (⋃ i, s i)) ?_ tendsto_const_nhds ?_ ?_
      · have h := tendsto_const_nhds (x := g (⋃ i, s i)) |>.sub
          (tendsto_const_nhds (x := 2 * C) |>.mul
            (tendsto_const_nhds (x := mu.real (⋃ i, s i)) |>.sub hlim))
        simpa using h
      · intro N
        have h1 := hdiff N
        have h2 := hg_le _ (hA.diff (hSm N))
        rw [measureReal_sdiff (hSA N) (hSm N)] at h2
        dsimp only
        linarith
      · intro N
        have h1 := hdiff N
        have h2 := hg_nonneg _ (hA.diff (hSm N))
        dsimp only
        linarith
    exact hS.congr fun N ↦ hfin s hs hd N
  let rho : Measure alpha := Measure.ofMeasurable (fun A _ ↦ ENNReal.ofReal (g A))
    (by simp [hg_def, hnu0]) (fun s hs hd ↦ by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hg_nonneg _ (hs i)) (hcount s hs hd).summable,
        (hcount s hs hd).tsum_eq])
  have hrho : ∀ A, MeasurableSet A → rho A = ENNReal.ofReal (g A) := fun A hA ↦
    Measure.ofMeasurable_apply A hA
  have : IsFiniteMeasure rho := ⟨by rw [hrho _ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
  have hrhomu : rho ≪ mu := by
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ ?_
    have hr : mu.real A = 0 := by rw [measureReal_def, h0, ENNReal.toReal_zero]
    rw [hrho A hA, ENNReal.ofReal_eq_zero]
    have := hg_le A hA
    rwa [hr, mul_zero] at this
  have hrho_eq : mu.withDensity (rho.rnDeriv mu) = rho := by
    have h := Measure.haveLebesgueDecomposition_add rho mu
    rw [Measure.singularPart_eq_zero_of_ac hrhomu, zero_add] at h
    exact h.symm
  set f := rho.rnDeriv mu with hf_def
  have hf_meas : Measurable f := Measure.measurable_rnDeriv rho mu
  have hf_lint : ∀ A, MeasurableSet A → ∫⁻ x in A, f x ∂mu = ENNReal.ofReal (g A) := fun A hA ↦ by
    rw [← withDensity_apply _ hA, hrho_eq, hrho A hA]
  have hf_le : f ≤ᵐ[mu] fun _ ↦ ENNReal.ofReal (2 * C) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hf_meas fun A hA _ ↦ ?_
    rw [hf_lint A hA, setLIntegral_const, ← ENNReal.ofReal_toReal (measure_ne_top mu A),
      ← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal (hg_le A hA)
  refine ⟨fun x ↦ min (f x).toReal (2 * C) - C,
    (hf_meas.ennreal_toReal.min measurable_const).sub_const C, ?_, ?_⟩
  · intro x
    rw [abs_le]
    have h1 : 0 ≤ min (f x).toReal (2 * C) := le_min ENNReal.toReal_nonneg (by linarith)
    have h2 : min (f x).toReal (2 * C) ≤ 2 * C := min_le_right _ _
    constructor <;> linarith
  · intro A hA
    have hfin_int : ∫⁻ x in A, f x ∂mu ≠ (∞ : ℝ≥0∞) := by
      rw [hf_lint A hA]; exact ENNReal.ofReal_ne_top
    have hint : Integrable (fun x ↦ (f x).toReal) (mu.restrict A) :=
      integrable_toReal_of_lintegral_ne_top hf_meas.aemeasurable hfin_int
    have h1 : ∫ x in A, (min (f x).toReal (2 * C) - C) ∂mu = ∫ x in A, ((f x).toReal - C) ∂mu := by
      refine setIntegral_congr_ae hA ?_
      filter_upwards [hf_le] with x hx _
      rw [min_eq_left (ENNReal.toReal_le_of_le_ofReal (by linarith) hx)]
    rw [h1, integral_sub hint (integrable_const C), setIntegral_const,
      integral_toReal hf_meas.aemeasurable ?_, hf_lint A hA, ENNReal.toReal_ofReal (hg_nonneg A hA)]
    · simp only [hg_def, smul_eq_mul]; ring
    · exact ae_restrict_of_ae (hf_le.mono fun x hx ↦ lt_of_le_of_lt hx ENNReal.ofReal_lt_top)

private theorem constancy_riesz_eq_integral_mul_of_indicator_eq
    {alpha : Type} [MeasurableSpace alpha] (mu : Measure alpha) [IsFiniteMeasure mu]
    (F : (alpha → ℝ) → ℝ) (C : ℝ)
    (hadd : ∀ f g : alpha → ℝ, Integrable f mu → Integrable g mu → F (f + g) = F f + F g)
    (hsmul : ∀ (c : ℝ) (f : alpha → ℝ), Integrable f mu → F (c • f) = c * F f)
    (hbound : ∀ f : alpha → ℝ, Integrable f mu → |F f| ≤ C * ∫ x, |f x| ∂mu)
    (theta : alpha → ℝ) (M : ℝ) (htheta : Measurable theta) (hthetaM : ∀ x, |theta x| ≤ M)
    (hind : ∀ A : Set alpha, MeasurableSet A → F (A.indicator 1) = ∫ x in A, theta x ∂mu)
    (f : alpha → ℝ) (hf : Integrable f mu) :
    F f = ∫ x, f x * theta x ∂mu := by
  have hsub : ∀ g h : alpha → ℝ, Integrable g mu → Integrable h mu → F (g - h) = F g - F h := by
    intro g h hg hh
    have e : g - h = g + (-1 : ℝ) • h := by rw [neg_one_smul, sub_eq_add_neg]
    rw [e, hadd _ _ hg (hh.smul _), hsmul _ _ hh]
    ring
  have hFlip : ∀ g h : alpha → ℝ, Integrable g mu → Integrable h mu →
      |F g - F h| ≤ C * ∫ x, |g x - h x| ∂mu := by
    intro g h hg hh
    rw [← hsub g h hg hh]
    exact hbound _ (hg.sub hh)
  have hFae : ∀ g h : alpha → ℝ, Integrable g mu → Integrable h mu → g =ᵐ[mu] h → F g = F h := by
    intro g h hg hh hgh
    have h0 : ∫ x, |g x - h x| ∂mu = 0 := integral_eq_zero_of_ae (by
      filter_upwards [hgh] with x hx
      simp [hx])
    have hle := hFlip g h hg hh
    rw [h0, mul_zero] at hle
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  have hthetabd : ∀ᵐ x ∂mu, ‖theta x‖ ≤ M := Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]
    exact hthetaM x
  have hint : ∀ g : alpha → ℝ, Integrable g mu → Integrable (fun x ↦ g x * theta x) mu :=
    fun g hg ↦ hg.mul_bdd htheta.aestronglyMeasurable hthetabd
  have hIlip : ∀ g h : alpha → ℝ, Integrable g mu → Integrable h mu →
      |∫ x, g x * theta x ∂mu - ∫ x, h x * theta x ∂mu| ≤ M * ∫ x, |g x - h x| ∂mu := by
    intro g h hg hh
    rw [← integral_sub (hint g hg) (hint h hh), ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono ((hint g hg).sub (hint h hh)).abs
      ((hg.sub hh).abs.const_mul _) fun x ↦ ?_)
    change |g x * theta x - h x * theta x| ≤ M * |g x - h x|
    rw [← sub_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hthetaM x) (abs_nonneg _)
  have hcont : ∀ (Phi : (alpha → ℝ) → ℝ) (K : ℝ),
      (∀ g h : alpha → ℝ, Integrable g mu → Integrable h mu →
        |Phi g - Phi h| ≤ K * ∫ x, |g x - h x| ∂mu) →
      Continuous fun u : alpha →₁[mu] ℝ ↦ Phi u := by
    intro Phi K hPhi
    refine LipschitzWith.continuous (LipschitzWith.of_dist_le' (K := K) fun u v ↦ ?_)
    rw [Real.dist_eq, dist_eq_norm, L1.norm_eq_integral_norm]
    refine (hPhi _ _ (L1.integrable_coeFn u) (L1.integrable_coeFn v)).trans_eq ?_
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u v] with x hx
    rw [hx, Pi.sub_apply, Real.norm_eq_abs]
  refine Integrable.induction (fun g ↦ F g = ∫ x, g x * theta x ∂mu) ?_ ?_ ?_ ?_ hf
  · intro c s hs _
    have hs1 : Integrable (s.indicator (1 : alpha → ℝ)) mu := (integrable_const (1 : ℝ)).indicator hs
    have e : (s.indicator fun _ ↦ c) = c • s.indicator (1 : alpha → ℝ) := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [e, hsmul c _ hs1, hind s hs, ← integral_const_mul, ← integral_indicator hs]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ s <;> simp [hx]
  · intro g h _ hg hh hPg hPh
    rw [hadd g h hg hh, hPg, hPh, ← integral_add (hint g hg) (hint h hh)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, add_mul]
  · exact isClosed_eq (hcont F C hFlip) (hcont (fun g ↦ ∫ x, g x * theta x ∂mu) M hIlip)
  · intro g h hgh hg hPg
    have hh : Integrable h mu := hg.congr hgh
    rw [← hFae g h hg hh hgh, hPg]
    refine integral_congr_ae ?_
    filter_upwards [hgh] with x hx
    rw [hx]

private theorem constancy_riesz_l1_dual_bounded_density
    {alpha : Type} [MeasurableSpace alpha] (mu : Measure alpha) [IsFiniteMeasure mu]
    (F : (alpha → ℝ) → ℝ) (C : ℝ)
    (hadd : ∀ f g : alpha → ℝ, Integrable f mu → Integrable g mu → F (f + g) = F f + F g)
    (hsmul : ∀ (c : ℝ) (f : alpha → ℝ), Integrable f mu → F (c • f) = c * F f)
    (hbound : ∀ f : alpha → ℝ, Integrable f mu → |F f| ≤ C * ∫ x, |f x| ∂mu) :
    ∃ theta : alpha → ℝ, Measurable theta ∧ (∃ M : ℝ, ∀ x, |theta x| ≤ M) ∧
      ∀ f : alpha → ℝ, Integrable f mu → F f = ∫ x, f x * theta x ∂mu := by
  have hind : ∀ A : Set alpha, MeasurableSet A → Integrable (A.indicator (1 : alpha → ℝ)) mu :=
    fun _ hA ↦ (integrable_const (1 : ℝ)).indicator hA
  have hnuadd : ∀ A B : Set alpha, MeasurableSet A → MeasurableSet B → Disjoint A B →
      F ((A ∪ B).indicator 1) = F (A.indicator 1) + F (B.indicator 1) := by
    intro A B hA hB hAB
    rw [Set.indicator_union_of_disjoint hAB]
    exact hadd _ _ (hind A hA) (hind B hB)
  have hnudom : ∀ A : Set alpha, MeasurableSet A → |F (A.indicator 1)| ≤ max C 0 * mu.real A := by
    intro A hA
    have h1 : ∫ x, |A.indicator (1 : alpha → ℝ) x| ∂mu = mu.real A := by
      rw [← integral_indicator_one hA]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      exact abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    calc |F (A.indicator 1)| ≤ C * mu.real A := by
          rw [← h1]
          exact hbound _ (hind A hA)
      _ ≤ max C 0 * mu.real A := mul_le_mul_of_nonneg_right (le_max_left C 0) measureReal_nonneg
  obtain ⟨theta, htheta, hthetaC, hthetanu⟩ := constancy_riesz_bounded_density_of_dominated_additive
    mu (fun A ↦ F (A.indicator 1)) (max C 0) (le_max_right C 0) hnuadd hnudom
  exact ⟨theta, htheta, ⟨max C 0, hthetaC⟩, constancy_riesz_eq_integral_mul_of_indicator_eq mu F C
    hadd hsmul hbound theta (max C 0) htheta hthetaC hthetanu⟩

private theorem constancy_approx_identity_iteratedFDeriv_tendstoUniformly :
    ∀ (n : ℕ) (b : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b → HasCompactSupport b →
      ∀ (ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (r : ℕ → ℝ),
        (∀ k, Continuous (ψ k)) → (∀ k x, 0 ≤ ψ k x) →
        (∀ k, ∫ x, ψ k x ∂volume = 1) → (∀ k, tsupport (ψ k) ⊆ closedBall 0 (r k)) →
        Tendsto r atTop (𝓝 0) → ∀ q : ℕ,
        TendstoUniformly (fun k x ↦ iteratedFDeriv ℝ q
          (convolution (ψ k) b (ContinuousLinearMap.lsmul ℝ ℝ) volume) x)
          (fun x ↦ iteratedFDeriv ℝ q b x) atTop := by
  intro n b hb hbc ψ r hψc hψn hψi hψs hr q
  have hcomm : ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
      [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) (u : EuclideanSpace ℝ (Fin n) → E),
      ∫ t, e (u t) ∂volume = e (∫ t, u t ∂volume) := fun e u ↦
    ContinuousLinearEquiv.integral_comp_comm e.toContinuousLinearEquiv u
  have key : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, LocallyIntegrable φ volume → ∀ m : ℕ,
      iteratedFDeriv ℝ m (convolution φ b (ContinuousLinearMap.lsmul ℝ ℝ) volume) =
        convolution φ (iteratedFDeriv ℝ m b) (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    intro φ hφ m
    induction m with
    | zero =>
      funext x
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, convolution_def,
        ContinuousLinearMap.lsmul_apply]
      refine (hcomm (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).symm
        _).symm.trans (integral_congr_ae (Eventually.of_forall fun t ↦ ?_))
      exact map_smul _ _ _
    | succ m ih =>
      funext x
      have hd := (hbc.iteratedFDeriv m).hasFDerivAt_convolution_right
        (ContinuousLinearMap.lsmul ℝ ℝ) hφ (hb.iteratedFDeriv_right (by exact_mod_cast le_top)) x
      rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left, ih,
        Function.comp_apply, hd.fderiv]
      simp only [convolution_def, Function.comp_apply, ContinuousLinearMap.lsmul_apply]
      refine (hcomm (E := EuclideanSpace ℝ (Fin n) →L[ℝ] ContinuousMultilinearMap ℝ
          (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)) ℝ)
        (F := ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin n)) ℝ)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin n))
          ℝ).symm _).symm.trans (integral_congr_ae (Eventually.of_forall fun t ↦ ?_))
      dsimp only
      rw [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply]
      have : (ContinuousLinearMap.lsmul ℝ ℝ (φ t)).comp (fderiv ℝ (iteratedFDeriv ℝ m b) (x - t)) =
          φ t • fderiv ℝ (iteratedFDeriv ℝ m b) (x - t) := by
        ext v
        simp
      rw [this, map_smul]
  have hΨc : Continuous (iteratedFDeriv ℝ q b) :=
    hb.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have hΨ : UniformContinuous (iteratedFDeriv ℝ q b) :=
    (hbc.iteratedFDeriv q).uniformContinuous_of_continuous hΨc
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨s, hs, hsΨ⟩ := Metric.uniformContinuous_iff.mp hΨ (ε / 2) (half_pos hε)
  filter_upwards [hr.eventually (gt_mem_nhds hs)] with k hk x
  rw [key (ψ k) (hψc k).locallyIntegrable q, dist_comm]
  refine lt_of_le_of_lt (dist_convolution_le (half_pos hε).le ?_ (hψn k) (hψi k)
    hΨc.aestronglyMeasurable fun y hy ↦ (hsΨ hy).le) (half_lt_self hε)
  exact (subset_tsupport _).trans ((hψs k).trans (closedBall_subset_ball hk))

private theorem constancy_local_on_balls
    (m : ℕ) (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (hU : IsOpen U)
    (T : CurrentOn U (m + 1))
    (hH : ∀ (a : EuclideanSpace ℝ (Fin (m + 1)) → ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a → HasCompactSupport a →
      tsupport a ⊆ U → ∀ (j : Fin (m + 1)) (omega : TestFormOn U (m + 1)),
      (∀ x, (omega : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) x
        (fun i ↦ EuclideanSpace.single i (1 : ℝ)) =
          fderiv ℝ a x (EuclideanSpace.single j (1 : ℝ))) →
      T omega = 0)
    (x0 : EuclideanSpace ℝ (Fin (m + 1))) (hx0 : x0 ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ball x0 r ⊆ U ∧ ∃ c : ℝ, ∀ omega : TestFormOn U (m + 1),
      tsupport (omega : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) ⊆ ball x0 r →
      T omega = c * ∫ x, (omega : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) x
        (fun i ↦ EuclideanSpace.single i (1 : ℝ)) ∂volume := by
  obtain ⟨R0, hR0, hR0U⟩ := Metric.isOpen_iff.mp hU x0 hx0
  obtain ⟨rho, hrhodef⟩ : ∃ rho : ℝ, rho = R0 / 4 := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = R0 / 2 := ⟨_, rfl⟩
  have hrho : 0 < rho := by rw [hrhodef]; positivity
  have hKU : closedBall x0 R ⊆ U := (closedBall_subset_ball (by linarith)).trans hR0U
  refine ⟨rho, hrho, (ball_subset_ball (by linarith)).trans hR0U, ?_⟩
  obtain ⟨u, hTu, hlift, hadd, hsmul, hC⟩ := constancy_topForm_scalar_reduction m U T
  have hD : ∀ a : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a → HasCompactSupport a →
      tsupport a ⊆ U → ∀ j : Fin (m + 1),
        u (fun x ↦ fderiv ℝ a x (EuclideanSpace.single j (1 : ℝ))) = 0 := by
    intro a ha hac has j
    obtain ⟨omega, homega⟩ := hlift (fun x ↦ fderiv ℝ a x (EuclideanSpace.single j (1 : ℝ)))
      ((contDiff_infty_iff_fderiv.mp ha).2.clm_apply contDiff_const) (hac.fderiv_apply ℝ _)
      ((tsupport_fderiv_apply_subset ℝ _).trans has)
    calc u (fun x ↦ fderiv ℝ a x (EuclideanSpace.single j (1 : ℝ)))
        = u (fun x ↦ (omega : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) x
            (fun i ↦ EuclideanSpace.single i (1 : ℝ))) := by
          congr 1
          funext x
          exact (homega x).symm
      _ = T omega := (hTu omega).symm
      _ = 0 := hH a ha hac has j omega homega
  let eps : ℕ → ℝ := fun k ↦ rho / ((k : ℝ) + 2)
  have heps : ∀ k, 0 < eps k := fun _ ↦ by positivity
  have hepsR : ∀ k, rho + eps k ≤ R := fun k ↦ by
    have h : eps k ≤ rho :=
      div_le_self hrho.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    linarith
  have hepslim : Tendsto eps atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  let phi : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin (m + 1))) := fun k ↦
    ⟨eps k / 2, eps k, half_pos (heps k), half_lt_self (heps k)⟩
  let psi : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun k ↦ (phi k).normed volume
  have hpsis : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (psi k) := fun k ↦ (phi k).contDiff_normed
  have hpsic : ∀ k, HasCompactSupport (psi k) := fun k ↦ (phi k).hasCompactSupport_normed
  have hpsit : ∀ k, tsupport (psi k) ⊆ closedBall 0 (eps k) := fun k ↦ by
    rw [(phi k).tsupport_normed_eq]
  have hpsicont : ∀ k, Continuous (psi k) := fun k ↦ (phi k).continuous_normed
  have hck : ∀ k, ∃ c : ℝ, ∀ f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      IntegrableOn f (ball x0 rho) volume →
      u (convolution (psi k) ((ball x0 rho).indicator f) (ContinuousLinearMap.lsmul ℝ ℝ) volume) =
        c * ∫ x in ball x0 rho, f x ∂volume := by
    intro k
    have hball : closedBall x0 (rho + eps k) ⊆ U := (closedBall_subset_closedBall (hepsR k)).trans hKU
    obtain ⟨hFadd, hFsmul, C, hFC⟩ := constancy_mollified_functional_l1_bounded (m + 1)
      U u hadd hsmul hC x0 rho (eps k) hrho (heps k) hball (psi k) (hpsis k) (hpsic k) (hpsit k)
      (constancy_mollifier_iteratedFDeriv_norm_le_integral (m + 1) (psi k) (hpsis k) (hpsic k))
    have : IsFiniteMeasure (volume.restrict (ball x0 rho)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    obtain ⟨theta, htheta, hthetaM, hthetaF⟩ := constancy_riesz_l1_dual_bounded_density
      (volume.restrict (ball x0 rho))
      (fun f ↦ u (convolution (psi k) ((ball x0 rho).indicator f)
        (ContinuousLinearMap.lsmul ℝ ℝ) volume))
      C hFadd hFsmul hFC
    exact constancy_mollified_density_const (m + 1) U u hD x0 rho (eps k) hrho (heps k) hball
      (psi k) (hpsis k) (hpsic k) (hpsit k) theta htheta hthetaM hthetaF
  choose c hc using hck
  have hrOutlim : Tendsto (fun k ↦ (phi k).rOut) atTop (nhds 0) := hepslim
  obtain ⟨c0, hc0⟩ := constancy_local_of_mollified_const (m + 1) U u hC x0 rho R hrho hKU
    psi eps hpsicont hpsit (fun k ↦ (heps k).le) hepsR
    (fun b hb hbc q ↦ ContDiffBump.tendstoUniformly_iteratedFDeriv_normed_convolution
      (μ := volume) hrOutlim hbc q (hb.of_le (mod_cast le_top)) q le_rfl)
    c hc
  refine ⟨c0, fun omega homega ↦ ?_⟩
  have homegap := omega.property
  rw [hTu omega]
  exact hc0 _
    ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ
      (fun i ↦ EuclideanSpace.single i (1 : ℝ))).contDiff.comp homegap.1.1)
    (homegap.1.2.comp_left (g := fun alpha : Covector (EuclideanSpace ℝ (Fin (m + 1))) (m + 1) ↦
      alpha (fun i ↦ EuclideanSpace.single i (1 : ℝ))) rfl)
    ((tsupport_comp_subset (g := fun alpha : Covector (EuclideanSpace ℝ (Fin (m + 1))) (m + 1) ↦
      alpha (fun i ↦ EuclideanSpace.single i (1 : ℝ))) rfl _).trans homega)

private theorem constancy_exists_topTestForm_integral_eq_one
    (m : ℕ) (U W : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (hW : IsOpen W) (hne : W.Nonempty) (hWU : W ⊆ U) :
    ∃ omega : TestFormOn U (m + 1),
      tsupport (omega : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) ⊆ W ∧
      ∫ x, (omega : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) x
        (fun i ↦ EuclideanSpace.single i (1 : ℝ)) ∂volume = 1 := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨delta, hdelta, hball⟩ := Metric.isOpen_iff.mp hW z hz
  let f : ContDiffBump z := ⟨delta / 4, delta / 2, by positivity, by linarith⟩
  have hfi : Integrable (fun x ↦ f x) volume :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hI : 0 < ∫ x, f x ∂volume := by
    refine (integral_pos_iff_support_of_nonneg f.nonneg' hfi).mpr ?_
    rw [f.support_eq]
    exact measure_ball_pos volume z f.rOut_pos
  let dx : Covector (EuclideanSpace ℝ (Fin (m + 1))) (m + 1) :=
    wedgeCovectors (m + 1) (fun i ↦ EuclideanSpace.proj i)
  have hdx : dx (fun i ↦ EuclideanSpace.single i (1 : ℝ)) = 1 := by
    simp only [dx, wedgeCovectors_apply_det]
    have : (Matrix.of fun i j : Fin (m + 1) ↦
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
          (EuclideanSpace.single j (1 : ℝ))) = 1 := by
      ext i j
      simp [Matrix.one_apply]
    rw [this, Matrix.det_one]
  let omegaf : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (m + 1) :=
    fun x ↦ f x • ((∫ y, f y ∂volume)⁻¹ • dx)
  have hsmooth : IsSmoothForm omegaf := by
    change ContDiff ℝ _ (fun x ↦ f x • ((∫ y, f y ∂volume)⁻¹ • dx))
    exact f.contDiff.smul contDiff_const
  have hsub_f : tsupport omegaf ⊆ tsupport f := tsupport_smul_subset_left _ _
  have hf_ball : tsupport f ⊆ ball z delta := by
    rw [f.tsupport_eq]
    exact closedBall_subset_ball (show delta / 2 < delta by linarith)
  have hsubW : tsupport omegaf ⊆ W := hsub_f.trans (hf_ball.trans hball)
  have hcpt : HasCompactSupport omegaf :=
    f.hasCompactSupport.mono' ((subset_tsupport _).trans hsub_f)
  refine ⟨⟨omegaf, ⟨hsmooth, hcpt⟩, hsubW.trans hWU⟩, hsubW, ?_⟩
  change ∫ x, (f x • ((∫ y, f y ∂volume)⁻¹ • dx))
    (fun i ↦ EuclideanSpace.single i (1 : ℝ)) ∂volume = 1
  simp only [ContinuousAlternatingMap.smul_apply, hdx, smul_eq_mul, mul_one]
  rw [integral_mul_const]
  exact mul_inv_cancel₀ hI.ne'

theorem TestFormOn.exists_finset_sum_subordinate {P n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin P))} {ι : Type}
    (V : ι → Set (EuclideanSpace ℝ (Fin P))) (hV : ∀ i, IsOpen (V i))
    (omega : TestFormOn U n)
    (hsub : tsupport (omega : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) ⊆ ⋃ i, V i) :
    ∃ (s : Finset ι) (eta : ι → TestFormOn U n),
      (∀ i ∈ s, tsupport (eta i : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) ⊆ V i) ∧
        omega = ∑ i ∈ s, eta i := by
  classical
  set K := tsupport (omega : EuclideanForm (EuclideanSpace ℝ (Fin P)) n)
  have hK : IsCompact K := omega.property.1.2
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hV hsub
  have hcov : K ⊆ ⋃ i : s, V i := by
    intro x hx
    have := hs hx
    simp only [mem_iUnion] at this ⊢
    obtain ⟨i, hi, hxi⟩ := this
    exact ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin P)))
    (isClosed_tsupport _) (fun i : s ↦ V i) (fun i ↦ hV i) hcov
  have hfsmooth : ∀ i : s, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i) := fun i ↦
    contMDiff_iff_contDiff.mp (f i).contMDiff
  let piece : s → TestFormOn U n := fun i ↦
    ⟨fun x ↦ f i x • (omega : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x,
      ⟨((hfsmooth i).smul omega.property.1.1),
        omega.property.1.2.mono' ((subset_tsupport _).trans (tsupport_smul_subset_right _ _))⟩,
      (tsupport_smul_subset_right _ _).trans omega.property.2⟩
  have hpiece_coe : ∀ i : s,
      ((piece i : TestFormOn U n) : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) =
        fun x ↦ f i x • (omega : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x := fun _ ↦ rfl
  let eta : ι → TestFormOn U n := fun i ↦ if h : i ∈ s then piece ⟨i, h⟩ else 0
  refine ⟨s, eta, ?_, ?_⟩
  · intro i hi
    simp only [eta, hi, ↓reduceDIte, hpiece_coe]
    exact (tsupport_smul_subset_left _ _).trans (hf ⟨i, hi⟩)
  · have hsum : ∑ i ∈ s, eta i = ∑ i : s, piece i := by
      rw [← Finset.sum_attach s]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [eta, i.2, ↓reduceDIte]
    rw [hsum]
    apply Subtype.ext
    funext x
    rw [Submodule.coe_sum, Finset.sum_apply]
    simp only [hpiece_coe]
    rw [← Finset.sum_smul]
    by_cases hx : x ∈ K
    · have h1 : ∑ i : s, f i x = 1 := by
        rw [← finsum_eq_sum_of_fintype]
        exact f.sum_eq_one hx
      rw [h1, one_smul]
    · have h0 : (omega : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x = 0 :=
        image_eq_zero_of_notMem_tsupport hx
      rw [h0, smul_zero]

private theorem constancy_of_local_constancy
    (m : ℕ) (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (_hU : IsOpen U) (hconn : IsConnected U)
    (T : CurrentOn U (m + 1))
    (hloc : ∀ x0 ∈ U, ∃ r : ℝ, 0 < r ∧ ball x0 r ⊆ U ∧ ∃ c : ℝ,
      ∀ omega : TestFormOn U (m + 1),
        tsupport (omega : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) ⊆ ball x0 r →
        T omega = c * ∫ x, (omega : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) x
          (fun i ↦ EuclideanSpace.single i (1 : ℝ)) ∂volume) :
    ∃ c : ℝ, ∀ omega : TestFormOn U (m + 1),
      T omega = c * ∫ x in U,
        (omega : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) x
          (fun i ↦ EuclideanSpace.single i (1 : ℝ)) ∂volume := by
  classical
  choose r hr hrU c hc using fun x : U ↦ hloc x x.2
  have hlc : IsLocallyConstant c := by
    apply (IsLocallyConstant.iff_eventually_eq c).mpr
    intro x
    have hn : ∀ᶠ y : U in nhds x,
        (y : EuclideanSpace ℝ (Fin (m + 1))) ∈ ball (x : EuclideanSpace ℝ (Fin (m + 1))) (r x) :=
      continuous_subtype_val.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (hr x)))
    filter_upwards [hn] with y hy
    obtain ⟨omega, homegaW, homega1⟩ := constancy_exists_topTestForm_integral_eq_one m U
      (ball (y : EuclideanSpace ℝ (Fin (m + 1))) (r y) ∩
        ball (x : EuclideanSpace ℝ (Fin (m + 1))) (r x))
      (isOpen_ball.inter isOpen_ball) ⟨y, mem_ball_self (hr y), hy⟩
      (inter_subset_left.trans (hrU y))
    have h1 := hc y omega (homegaW.trans inter_subset_left)
    have h2 := hc x omega (homegaW.trans inter_subset_right)
    rw [homega1, mul_one] at h1 h2
    exact h1.symm.trans h2
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hconn.isPreconnected
  obtain ⟨c0, hc0⟩ := hlc.exists_eq_const
  refine ⟨c0, fun omega ↦ ?_⟩
  obtain ⟨s, eta, hetaV, homegasum⟩ := TestFormOn.exists_finset_sum_subordinate
    (fun x : U ↦ ball (x : EuclideanSpace ℝ (Fin (m + 1))) (r x)) (fun _ ↦ isOpen_ball) omega
    (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, omega.property.2 hz⟩, mem_ball_self (hr _)⟩)
  have hint : ∀ eta' : TestFormOn U (m + 1), Integrable (fun x ↦
      (eta' : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) x
        (fun i ↦ EuclideanSpace.single i (1 : ℝ))) volume := by
    intro eta'
    have hcont : Continuous (fun x ↦
        (eta' : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) x
          (fun i ↦ EuclideanSpace.single i (1 : ℝ))) :=
      (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ
        (fun i ↦ EuclideanSpace.single i (1 : ℝ))).continuous.comp
        eta'.property.1.1.continuous
    exact hcont.integrable_of_hasCompactSupport
      (eta'.property.1.2.comp_left
        (g := fun alpha : Covector (EuclideanSpace ℝ (Fin (m + 1))) (m + 1) ↦
          alpha (fun i ↦ EuclideanSpace.single i (1 : ℝ))) rfl)
  have hpt : ∀ x, (omega : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) x
      (fun i ↦ EuclideanSpace.single i (1 : ℝ)) =
      ∑ i ∈ s, (eta i : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) x
        (fun i ↦ EuclideanSpace.single i (1 : ℝ)) := by
    intro x
    rw [homegasum, Submodule.coe_sum, Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
  have hT : T omega = ∑ i ∈ s, T (eta i) := by
    rw [homegasum]
    exact map_sum T.toAlgebraicCurrent eta s
  have hU0 : ∀ x, x ∉ U → (omega : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) x
      (fun i ↦ EuclideanSpace.single i (1 : ℝ)) = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (omega.property.2 h))]
    rfl
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hU0, hT]
  simp_rw [hpt]
  rw [integral_finsetSum s (fun i _ ↦ hint (eta i)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hci : c i = c0 := congrFun hc0 i
  rw [hc i (eta i) (hetaV i hi), hci]

theorem CurrentOn.eq_const_mul_fundamental_of_boundary_eq_zero {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U) (hconn : IsConnected U)
    (T : CurrentOn U (m + 1)) (hT : T.boundary = 0) :
    ∃ c : ℝ, ∀ omega : TestFormOn U (m + 1),
      T omega = c * ∫ x in U,
        (omega : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) x
          (fun i ↦ EuclideanSpace.single i (1 : ℝ)) ∂volume :=
  constancy_of_local_constancy m U hU hconn T
    (constancy_local_on_balls m U hU T
      (constancy_closed_kills_partial_derivatives m U T hT))

end

end DifferentialGeometry.Analysis.GeometricMeasure.Currents
