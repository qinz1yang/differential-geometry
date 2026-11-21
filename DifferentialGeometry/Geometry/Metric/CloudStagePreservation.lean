module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Analysis.InnerProductSpace.AdjustmentFactorization
public import DifferentialGeometry.Geometry.Metric.RetainedMarkerBindings

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Metric DifferentialGeometry.Analysis

namespace DifferentialGeometry.MetricGeometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem actualCloud_adjustment_block_eq_zero (Q V : Submodule ℝ H) {P : H → H} (hP : ∀ z, P z ∈ Q)
    (ψ : H → ℝ) {y : H} (hy : V.starProjection y = 0)
    (hcase : (V ≤ Q ∧ (ψ y ≠ 0 → V.starProjection (P (Q.starProjection y)) = 0)) ∨ V ≤ Qᗮ) :
    V.starProjection (adjustmentMap Q P ψ y) = 0 := by
  rw [adjustmentMap_apply, map_add, map_smul, hy, zero_add]
  rcases hcase with ⟨hVQ, hnear⟩ | hVQ
  · have hproj : V.starProjection (Q.starProjection y) = V.starProjection y := by
      have := congrArg (fun L : H →L[ℝ] H => L y)
        (Submodule.starProjection_comp_starProjection_of_le hVQ)
      simpa using this
    by_cases hψ : ψ y = 0
    · rw [hψ, zero_smul]
    · rw [map_sub, hproj, hy, sub_zero, hnear hψ, smul_zero]
  · have hQV : Q ≤ Vᗮ := (Submodule.le_orthogonal_orthogonal Q).trans (Submodule.orthogonal_le hVQ)
    have hmem : P (Q.starProjection y) - Q.starProjection y ∈ Vᗮ :=
      hQV (Q.sub_mem (hP _) (Q.starProjection_apply_mem y))
    rw [(V.starProjection_apply_eq_zero_iff).mpr hmem, smul_zero]

theorem actualCloud_stage_small_marker_preservation {M A : Type*}
    (Q : Submodule ℝ H) (Pst : H → H) (hP : ∀ z, Pst z ∈ Q) (ψ : H → ℝ)
    (F f : M → H) (ρ : M → ℝ) (V : A → Submodule ℝ H) (marker : A → H → ℝ) (R : A → ℝ)
    (hR : ∀ i, 0 < R i)
    (hsupport : ∀ i q, 0 < marker i (Q.starProjection (F q)) →
      3 * R i / 4 ≤ ρ q ∧ ρ q ≤ 5 * R i / 4)
    (hfull : ∀ q, ψ (f q) ≠ 0 → ∃ i, marker i (Q.starProjection (F q)) = R i)
    (S : Set H) (select : H → M) (hselect : ∀ x ∈ S, Q.starProjection (F (select x)) = x)
    {σ e : ℝ} (hσ : 0 < σ) (he : e ≤ 3 * σ / 10)
    (hloc : ∀ q, ψ (f q) ≠ 0 → Q.starProjection (F q) ∈ S)
    (herror : ∀ q, ψ (f q) ≠ 0 → ‖f q - F q‖ ≤ e * ρ q)
    (hnear : ∀ x ∈ S, ∀ z ∈ ball x (σ * ρ (select x)), ∀ q, Q.starProjection (F q) = x →
      ∀ i, R i < ρ q / 16 → (V i).starProjection (Pst z) = 0)
    (hretained : ∀ i, V i ≤ Q ∨ V i ≤ Qᗮ)
    (hinput : ∀ q i, R i < ρ q / 16 → (V i).starProjection (f q) = 0) :
    ∀ q i, R i < ρ q / 16 → (V i).starProjection (adjustmentMap Q Pst ψ (f q)) = 0 := by
  intro q i hi
  apply actualCloud_adjustment_block_eq_zero Q (V i) hP ψ (hinput q i hi)
  rcases hretained i with hVQ | hVQ
  · refine Or.inl ⟨hVQ, fun hψ => ?_⟩
    set x := Q.starProjection (F q) with hxdef
    have hx : x ∈ S := hloc q hψ
    obtain ⟨j, hj⟩ := hfull q hψ
    have hbuf := retained_marker_projected_half_buffer Q.starProjection
      (Submodule.starProjection_norm_le Q) F f ρ marker R hR hsupport q (select x)
      (hselect x hx).symm j hj σ e hσ he (herror q hψ)
    obtain ⟨hr, -, -, hd, -⟩ := hbuf
    have hz : Q.starProjection (f q) ∈ ball x (σ * ρ (select x)) := by
      rw [mem_ball, dist_eq_norm]
      exact hd.trans_lt (half_lt_self hr)
    exact hnear x hx _ hz q rfl i hi
  · exact Or.inr hVQ

theorem adjustmentMap_preserves_coordinatePlane :
    let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun j => EuclideanSpace.single j 1
    let V : Fin 3 → Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := fun j => ℝ ∙ e j
    let Pst : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z => z 0 • e 0
    let y : EuclideanSpace ℝ (Fin 3) := e 0 + (1 / 10000 : ℝ) • e 2
    (V 1).starProjection (adjustmentMap ⊤ Pst (fun _ => 1 / 2) y) = 0 ∧
      adjustmentMap ⊤ Pst (fun _ => 1 / 2) y ≠ y := by
  intro e V Pst y
  let coord : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun j => innerSL ℝ (e j)
  have hcoord : ∀ j z, coord j z = z j := by
    intro j z
    simp only [coord, e, innerSL_apply_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
  have he00 : e 0 0 = 1 := by simp [e]
  have he01 : e 0 1 = 0 := by simp [e]
  have he02 : e 0 2 = 0 := by simp [e]
  have he20 : e 2 0 = 0 := by simp [e]
  have he21 : e 2 1 = 0 := by simp [e]
  have he22 : e 2 2 = 1 := by simp [e]
  have hproj_zero : ∀ (j : Fin 3) (z : EuclideanSpace ℝ (Fin 3)), z j = 0 →
      (V j).starProjection z = 0 := by
    intro j z hz
    apply ((V j).starProjection_apply_eq_zero_iff).mpr
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← innerSL_apply_apply (𝕜 := ℝ)]
    change coord j z = 0
    rw [hcoord, hz]
  have htop : ∀ z : EuclideanSpace ℝ (Fin 3), (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))).starProjection z = z :=
    fun z => Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top
  let R : Fin 3 → ℝ := ![1, 1 / 100, 1]
  have hR0 : R 0 = 1 := rfl
  have hR1 : R 1 = 1 / 100 := rfl
  have hR2 : R 2 = 1 := rfl
  have hsmall : ∀ i : Fin 3, R i < 1 / 16 → i = 1 := by
    intro i hi
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, hR0] at hi; norm_num at hi
    · rfl
    · simp only [Fin.reduceFinMk, hR2] at hi; norm_num at hi
  have hyerr : ‖y - e 0‖ ≤ (3 * (1 / 640 : ℝ) / 10) * 1 := by
    simp only [y, add_sub_cancel_left, norm_smul, e, PiLp.norm_single, norm_one, mul_one,
      Real.norm_eq_abs]
    norm_num
  have hres := actualCloud_stage_small_marker_preservation (M := Unit) ⊤ Pst
    (fun _ => Submodule.mem_top) (fun _ => (1 / 2 : ℝ)) (fun _ => e 0) (fun _ => y) (fun _ => 1) V
    (fun j z => coord j z) R
    (by intro j; fin_cases j <;> simp [R])
    (by
      intro j q hpos
      rw [htop] at hpos
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, hR0]; norm_num
      · simp only [Fin.mk_one, Fin.isValue, hcoord, he01] at hpos
        exact absurd hpos (lt_irrefl 0)
      · simp only [Fin.reduceFinMk, Fin.isValue, hcoord, he02] at hpos
        exact absurd hpos (lt_irrefl 0))
    (fun _ _ => ⟨0, by rw [htop, hcoord, he00, hR0]⟩)
    {e 0} (fun _ => ()) (by intro x hx; rw [htop]; exact hx.symm)
    (σ := 1 / 640) (e := 3 * (1 / 640) / 10) (by norm_num) le_rfl
    (fun q _ => by rw [htop]; exact rfl)
    (fun q _ => hyerr)
    (by
      intro x _ z _ q _ i hi
      have hi1 := hsmall i (by simpa using hi)
      subst hi1
      apply hproj_zero
      simp only [Pst, PiLp.smul_apply, smul_eq_mul, he01, mul_zero])
    (fun _ => Or.inl le_top)
    (by
      intro q i hi
      have hi1 := hsmall i (by simpa using hi)
      subst hi1
      apply hproj_zero
      simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he01, he21, mul_zero, add_zero])
    () 1 (by rw [hR1]; norm_num)
  refine ⟨hres, ?_⟩
  intro heq
  have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) heq
  simp only [adjustmentMap_apply, htop, Pst, y, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, he00, he02, he20, he22] at h2
  norm_num at h2

end DifferentialGeometry.MetricGeometry
