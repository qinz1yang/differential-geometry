module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import DifferentialGeometry.Geometry.Metric.CloudSupportScale

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Metric

namespace DifferentialGeometry.Geometry.Metric

variable {H A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

def actualCloudPrunedProjection (V : A → Submodule ℝ H) (R : A → ℝ) (a : A) : H →L[ℝ] H :=
  (⨆ (i : A) (_ : R i ≤ R a / 2), V i)ᗮ.starProjection

theorem actualCloudPrunedProjection_norm_le (V : A → Submodule ℝ H) (R : A → ℝ) (a : A) :
    ‖actualCloudPrunedProjection V R a‖ ≤ 1 :=
  Submodule.starProjection_norm_le _

theorem actualCloudPrunedProjection_apply_mem_orthogonal (V : A → Submodule ℝ H) (R : A → ℝ)
    (a i : A) (hi : R i ≤ R a / 2) (y : H) :
    actualCloudPrunedProjection V R a y ∈ (V i)ᗮ := by
  have hle : V i ≤ ⨆ (j : A) (_ : R j ≤ R a / 2), V j :=
    le_iSup₂_of_le (f := fun (j : A) (_ : R j ≤ R a / 2) => V j) i hi le_rfl
  exact Submodule.orthogonal_le hle (Submodule.starProjection_apply_mem _ y)

theorem actualCloudPrunedProjection_apply_eq_self (V : A → Submodule ℝ H) (R : A → ℝ) (a : A)
    {y : H} (hy : ∀ i, R i ≤ R a / 2 → (V i).starProjection y = 0) :
    actualCloudPrunedProjection V R a y = y := by
  apply Submodule.starProjection_eq_self_iff.mpr
  rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
  intro i
  by_cases hi : R i ≤ R a / 2
  · rw [iSup_pos hi]
    exact ((V i).starProjection_apply_eq_zero_iff).mp (hy i hi)
  · rw [iSup_neg hi, Submodule.bot_orthogonal_eq_top]
    exact Submodule.mem_top

theorem actualCloudPrunedProjection_retained_identity {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (V : A → Submodule ℝ H) (R : A → ℝ) (a : A) (Qc : H →L[ℝ] F)
    (hQc : ∀ i, R i ≤ R a / 2 → ∀ v ∈ V i, Qc v = 0) :
    Qc.comp (actualCloudPrunedProjection V R a) = Qc := by
  set W : Submodule ℝ H := ⨆ (i : A) (_ : R i ≤ R a / 2), V i with hW
  have hker : W ≤ LinearMap.ker (Qc : H →ₗ[ℝ] F) := by
    refine iSup₂_le fun i hi v hv => ?_
    exact (LinearMap.mem_ker).mpr (hQc i hi v hv)
  ext y
  have hmem : y - Wᗮ.starProjection y ∈ W := by
    have h := Submodule.sub_starProjection_mem_orthogonal (K := Wᗮ) y
    rwa [Submodule.orthogonal_orthogonal] at h
  have h0 : Qc (y - Wᗮ.starProjection y) = 0 := hker hmem
  rw [map_sub, sub_eq_zero] at h0
  exact h0.symm

theorem actualCloud_pruned_model_plane {M E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F' : M → H) (ρ : M → ℝ) (V : A → Submodule ℝ H) (marker : A → H → ℝ) (R : A → ℝ)
    (hnonneg : ∀ i q, 0 ≤ marker i (F' q))
    (hsupport : ∀ i q, 0 < marker i (F' q) → 3 * R i / 4 ≤ ρ q ∧ ρ q ≤ 5 * R i / 4)
    (hblock : ∀ i q, marker i (F' q) = 0 → (V i).starProjection (F' q) = 0)
    (a : A) (ha : 0 < R a) (q : M) (hq : 3 * R a / 4 ≤ ρ q) (T : E →L[ℝ] H) :
    actualCloudPrunedProjection V R a (F' q) = F' q ∧
    (∀ i, R i ≤ R a / 2 → (V i).starProjection (F' q) = 0 ∧
      LinearMap.range (((actualCloudPrunedProjection V R a).comp T : E →L[ℝ] H) : E →ₗ[ℝ] H) ≤
        (V i)ᗮ) ∧
    ∀ y : H, ‖F' q - actualCloudPrunedProjection V R a y‖ ≤ ‖F' q - y‖ := by
  have hzero : ∀ i, R i ≤ R a / 2 → (V i).starProjection (F' q) = 0 := by
    intro i hi
    apply hblock i q
    apply le_antisymm ?_ (hnonneg i q)
    by_contra hpos
    have hs := hsupport i q (lt_of_not_ge hpos)
    linarith [hs.2]
  have hfix := actualCloudPrunedProjection_apply_eq_self V R a hzero
  refine ⟨hfix, fun i hi => ⟨hzero i hi, ?_⟩, ?_⟩
  · rintro w ⟨t, rfl⟩
    exact actualCloudPrunedProjection_apply_mem_orthogonal V R a i hi (T t)
  · intro y
    calc ‖F' q - actualCloudPrunedProjection V R a y‖
        = ‖actualCloudPrunedProjection V R a (F' q - y)‖ := by rw [map_sub, hfix]
      _ ≤ ‖actualCloudPrunedProjection V R a‖ * ‖F' q - y‖ :=
          (actualCloudPrunedProjection V R a).le_opNorm _
      _ ≤ 1 * ‖F' q - y‖ :=
          mul_le_mul_of_nonneg_right (actualCloudPrunedProjection_norm_le V R a) (norm_nonneg _)
      _ = ‖F' q - y‖ := one_mul _

theorem actualCloudPrunedProjection_error_le {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (V : A → Submodule ℝ H) (R : A → ℝ) (a : A) (D : E →L[ℝ] H)
    (hD : (actualCloudPrunedProjection V R a).comp D = D) (T : G →L[ℝ] H) (L : E →L[ℝ] G) :
    ‖D - ((actualCloudPrunedProjection V R a).comp T).comp L‖ ≤ ‖D - T.comp L‖ ∧
      ‖(actualCloudPrunedProjection V R a).comp T‖ ≤ ‖T‖ := by
  set K := actualCloudPrunedProjection V R a
  have hK := actualCloudPrunedProjection_norm_le V R a
  constructor
  · have heq : D - (K.comp T).comp L = K.comp (D - T.comp L) := by
      conv_lhs => rw [← hD]
      rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_assoc]
    rw [heq]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right hK (norm_nonneg _)).trans_eq (one_mul _))
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right hK (norm_nonneg _)).trans_eq (one_mul _))

theorem actualCloud_clipped_marker_lipschitz :
    LipschitzWith 1 (fun z : ℝ => max 0 (min 1 (200 - |z|))) := by
  have h : LipschitzWith 1 (fun z : ℝ => 200 - |z|) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
      show 200 - |x| - (200 - |y|) = -(|x| - |y|) by ring, abs_neg]
    exact abs_abs_sub_abs_le_abs_sub x y
  exact (h.const_min 1).const_max 0

theorem support_scale_bounds_on_ball :
    (∀ p ∈ ball (0 : ℝ) 199, ∀ q ∈ ball (0 : ℝ) 199,
      dist p q ≤ 128 * max ((1 / 640 : ℝ) * 1) ((1 / 640 : ℝ) * 1) →
      (3 / 5 : ℝ) * 1 ≤ 1 ∧ (1 : ℝ) ≤ (5 / 3 : ℝ) * 1) ∧
    ∀ select : ℝ → ℝ, (∀ x ∈ (fun p : ℝ => p) '' ball 0 199, select x ∈ ball (0 : ℝ) 199 ∧ select x = x) →
      ∀ x ∈ (fun p : ℝ => p) '' ball 0 199, ∀ y ∈ (fun p : ℝ => p) '' ball 0 199,
        dist y x ≤ 128 * max ((1 / 640 : ℝ) * 1) ((1 / 640 : ℝ) * 1) →
        (1 / 640 : ℝ) * 1 / (5 / 3) ≤ (1 / 640 : ℝ) * 1 ∧
          (1 / 640 : ℝ) * 1 ≤ (5 / 3) * ((1 / 640 : ℝ) * 1) := by
  classical
  let ζ : ∀ _ : Unit, ball (0 : ℝ) (200 * (fun _ : ℝ => (1 : ℝ)) 0) → ℝ :=
    fun _ p => min 1 (200 - |(p : ℝ)|)
  have hmarker : ∀ (i : Unit) (p : ℝ), (fun (_ : Unit) (z : ℝ) => max 0 (min 1 (200 - |z|))) i
      ((fun p : ℝ => p) p) = (fun _ : ℝ => (1 : ℝ)) ((fun _ : Unit => (0 : ℝ)) i) *
      (Subtype.val : ball ((fun _ : Unit => (0 : ℝ)) i)
        ((fun _ : Unit => (200 : ℝ)) i * (fun _ : ℝ => (1 : ℝ)) ((fun _ : Unit => (0 : ℝ)) i)) → ℝ).extend
        (ζ i) 0 p := by
    intro i p
    simp only [one_mul]
    by_cases hp : p ∈ ball (0 : ℝ) (200 * 1)
    · have he := Function.Injective.extend_apply Subtype.val_injective (ζ i) (0 : ℝ → ℝ)
        (⟨p, hp⟩ : ball (0 : ℝ) (200 * 1))
      simp only at he
      rw [he]
      have hlt : |p| < 200 := by simpa [Real.dist_eq] using hp
      simp only [ζ]
      exact max_eq_right (le_min zero_le_one (by linarith))
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨a, rfl⟩; exact hp a.property)]
      have hge : 200 ≤ |p| := by
        by_contra h
        exact hp (by simpa [Real.dist_eq] using lt_of_not_ge h)
      simp only [Pi.zero_apply]
      exact max_eq_left (min_le_of_right_le (by linarith))
  have hcore : ∀ i : Unit, (fun _ : Unit => ball (0 : ℝ) 199) i ⊆
      ball ((fun _ : Unit => (0 : ℝ)) i)
        ((fun _ : Unit => (200 : ℝ)) i * (fun _ : ℝ => (1 : ℝ)) ((fun _ : Unit => (0 : ℝ)) i)) := by
    intro i
    simp only [mul_one]
    exact ball_subset_ball (by norm_num)
  have hres := actualCloud_support_scale_all_preimages (M := ℝ) (H := ℝ) (I := Unit)
    (fun p => p) (fun _ => (1 : ℝ)) (Λ := 0) (LipschitzWith.const 1)
    (fun _ => (0 : ℝ)) (fun _ => (200 : ℝ)) 1 le_rfl (fun _ => Or.inl rfl)
    (by norm_num) (fun _ => one_pos) ζ (fun _ z => max 0 (min 1 (200 - |z|)))
    (fun _ => actualCloud_clipped_marker_lipschitz) hmarker (fun _ => ball (0 : ℝ) 199) hcore
    (by
      intro i p hp
      have hlt : |p| < 199 := by simpa [Real.dist_eq] using hp
      exact min_eq_left (by linarith))
    (ball 0 199) (fun p hp => ⟨(), hp⟩) (σ := 1 / 640) (L := 128) (by norm_num) (by norm_num)
    (by norm_num)
  exact ⟨hres.1, fun select hsel => hres.2 select hsel⟩

theorem prunedProjection_coordinatePlane_retains_axis :
    let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j => EuclideanSpace.single j 1
    let V : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := fun j => ℝ ∙ e j
    let R : Fin 2 → ℝ := ![1, 1 / 4]
    let K := actualCloudPrunedProjection V R 0
    K (e 0) = e 0 ∧ (e 0 + e 1) 1 ≠ 0 ∧ K (e 0 + e 1) 1 = 0 ∧ K (e 0 + e 1) 0 = 1 := by
  intro e V R K
  let coord : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun j =>
    innerSL ℝ (e j)
  have hcoord : ∀ j y, coord j y = y j := by
    intro j y
    simp only [coord, e, innerSL_apply_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
  have hR0 : R 0 = 1 := rfl
  have hR1 : R 1 = 1 / 4 := rfl
  have hdel : ∀ j : Fin 2, R j ≤ R 0 / 2 ↔ j = 1 := by
    intro j
    fin_cases j <;> simp [hR0, hR1] <;> norm_num
  have hproj_zero : ∀ (j : Fin 2) (y : EuclideanSpace ℝ (Fin 2)), y j = 0 →
      (V j).starProjection y = 0 := by
    intro j y hy
    apply ((V j).starProjection_apply_eq_zero_iff).mpr
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← innerSL_apply_apply (𝕜 := ℝ)]
    change coord j y = 0
    rw [hcoord, hy]
  have hres := actualCloud_pruned_model_plane (M := Unit) (E := ℝ) (fun _ => e 0) (fun _ => 1) V
    (fun j y => coord j y) R
    (by intro j q; fin_cases j <;> simp [hcoord, e])
    (by
      intro j q hpos
      fin_cases j
      · simp [hR0]; norm_num
      · simp [hcoord, e] at hpos)
    (by
      intro j q hzero
      exact hproj_zero j (e 0) (by rw [← hcoord]; exact hzero))
    0 (by rw [hR0]; norm_num) () (by rw [hR0]; norm_num)
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (e 0 + e 1))
  obtain ⟨hfix, hplane, -⟩ := hres
  have hmem : K (e 0 + e 1) ∈ (V 1)ᗮ := by
    have h := (hplane 1 ((hdel 1).mpr rfl)).2
    apply h
    refine ⟨(1 : ℝ), ?_⟩
    simp [K]
  have hzero1 : K (e 0 + e 1) 1 = 0 := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← innerSL_apply_apply (𝕜 := ℝ)] at hmem
    change coord 1 (K (e 0 + e 1)) = 0 at hmem
    rwa [hcoord] at hmem
  have hretain : (coord 0).comp K = coord 0 := by
    apply actualCloudPrunedProjection_retained_identity V R 0 (coord 0)
    intro j hj v hv
    have hj1 := (hdel j).mp hj
    subst hj1
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul, hcoord]
    simp [e]
  refine ⟨hfix, ?_, hzero1, ?_⟩
  · simp [e]
  · have h := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L (e 0 + e 1)) hretain
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [hcoord, hcoord] at h
    rw [h]
    simp [e]

end DifferentialGeometry.Geometry.Metric
