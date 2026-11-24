module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Basic
public import DifferentialGeometry.Topology.Attachment.Defs
public import DifferentialGeometry.Topology.ClosedBall.AnnulusHomeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped Topology

namespace DifferentialGeometry.Topology.Manifold

private abbrev Annulus (n : ℕ) :=
  (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) × Icc (1 / 4 : ℝ) 1

private abbrev NormAnnulus (n : ℕ) :=
  {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ∈ Icc (1 / 4 : ℝ) 1}

@[reducible] private noncomputable def annulusPoint {n : ℕ} (q : Annulus n) : ClosedCell n :=
  ⟨q.2.1 • q.1.1, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [q.2.2.1]),
      mem_sphere_zero_iff_norm.mp q.1.2, mul_one]
    exact q.2.2.2⟩

private theorem annulusPoint_norm {n : ℕ} (q : Annulus n) :
    ‖(annulusPoint q).val‖ = q.2.1 := by
  change ‖q.2.1 • q.1.1‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [q.2.2.1]),
    mem_sphere_zero_iff_norm.mp q.1.2, mul_one]

private abbrev ClosedAnnulus (n : ℕ) :=
  {x : ClosedCell n // 1 / 4 ≤ ‖x.val‖}

private noncomputable def normAnnulusClosedAnnulus (n : ℕ) :
    NormAnnulus n ≃ₜ ClosedAnnulus n where
  toFun x := ⟨⟨x.1, x.2.2⟩, x.2.1⟩
  invFun x := ⟨x.1.1, ⟨x.2, x.1.2⟩⟩
  left_inv x := rfl
  right_inv x := rfl
  continuous_toFun := by
    fun_prop
  continuous_invFun := by
    fun_prop

@[reducible] private noncomputable def annulusHomeomorph {n : ℕ} :
    Annulus n ≃ₜ ClosedAnnulus n :=
  (sphereProdIccHomeomorphAnnulus (E := EuclideanSpace ℝ (Fin n)) (1 / 4) 1
    (by norm_num)).trans (normAnnulusClosedAnnulus n)

@[simp] private theorem annulusHomeomorph_apply_val {n : ℕ} (q : Annulus n) :
    ((normAnnulusClosedAnnulus n)
      ((sphereProdIccHomeomorphAnnulus (E := EuclideanSpace ℝ (Fin n)) (1 / 4) 1
        (by norm_num)) q)).val = annulusPoint q := by
  apply Subtype.ext
  rfl

private theorem norm_ge_quarter_of_fixes_small {n : ℕ}
    (B : ClosedCell n ≃ₜ ClosedCell n)
    (hsmall : ∀ x : ClosedCell n, ‖x.val‖ ≤ 1 / 4 → B x = x)
    (x : ClosedCell n) (hx : 1 / 4 ≤ ‖x.val‖) : 1 / 4 ≤ ‖(B x).val‖ := by
  by_contra! h
  have hfix := hsmall (B x) h.le
  have heq : B x = x := B.injective hfix
  rw [heq] at h
  exact not_lt_of_ge hx h

private theorem symm_fixes_small {n : ℕ}
    (B : ClosedCell n ≃ₜ ClosedCell n)
    (hsmall : ∀ x : ClosedCell n, ‖x.val‖ ≤ 1 / 4 → B x = x)
    (x : ClosedCell n) (hx : ‖x.val‖ ≤ 1 / 4) : B.symm x = x := by
  have h := B.symm_apply_apply x
  rw [hsmall x hx] at h
  exact h

@[reducible] private noncomputable def annulusRestriction {n : ℕ}
    (B : ClosedCell n ≃ₜ ClosedCell n)
    (hsmall : ∀ x : ClosedCell n, ‖x.val‖ ≤ 1 / 4 → B x = x) :
    ClosedAnnulus n ≃ₜ ClosedAnnulus n where
  toFun x := ⟨B x.1, norm_ge_quarter_of_fixes_small B hsmall x.1 x.2⟩
  invFun x := ⟨B.symm x.1,
    norm_ge_quarter_of_fixes_small B.symm (symm_fixes_small B hsmall) x.1 x.2⟩
  left_inv x := by
    apply Subtype.ext
    exact B.symm_apply_apply x.1
  right_inv x := by
    apply Subtype.ext
    exact B.apply_symm_apply x.1
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact B.continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact B.symm.continuous.comp continuous_subtype_val

@[reducible] private noncomputable def annulusHomeomorphOfClosedBall {n : ℕ}
    (B : ClosedCell n ≃ₜ ClosedCell n)
    (hsmall : ∀ x : ClosedCell n, ‖x.val‖ ≤ 1 / 4 → B x = x) :
    Annulus n ≃ₜ Annulus n :=
  (annulusHomeomorph (n := n)).trans
    ((annulusRestriction B hsmall).trans (annulusHomeomorph (n := n)).symm)

private theorem annulusHomeomorphOfClosedBall_commute {n : ℕ}
    (B : ClosedCell n ≃ₜ ClosedCell n)
    (hsmall : ∀ x : ClosedCell n, ‖x.val‖ ≤ 1 / 4 → B x = x)
    (q : Annulus n) :
    annulusPoint (annulusHomeomorphOfClosedBall B hsmall q) = B (annulusPoint q) := by
  apply Subtype.ext
  have h := congrArg Subtype.val ((annulusHomeomorph (n := n)).apply_symm_apply
    (annulusRestriction B hsmall (annulusHomeomorph q)))
  change (annulusHomeomorph (annulusHomeomorphOfClosedBall B hsmall q)).val =
    (annulusRestriction B hsmall (annulusHomeomorph q)).val at h
  change (annulusHomeomorph (annulusHomeomorphOfClosedBall B hsmall q)).val =
    (B ((annulusHomeomorph q).val)).val
  exact congrArg Subtype.val h

private theorem annulusHomeomorphOfClosedBall_inner {n : ℕ}
    (B : ClosedCell n ≃ₜ ClosedCell n)
    (hsmall : ∀ x : ClosedCell n, ‖x.val‖ ≤ 1 / 4 → B x = x)
    (z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    annulusHomeomorphOfClosedBall B hsmall (z, ⟨1 / 4, by norm_num⟩) =
      (z, ⟨1 / 4, by norm_num⟩) := by
  apply (annulusHomeomorph (n := n)).injective
  apply Subtype.ext
  have hcomm := annulusHomeomorphOfClosedBall_commute B hsmall
    (z, ⟨1 / 4, by norm_num⟩)
  have hfix : B (annulusPoint (z, ⟨1 / 4, by norm_num⟩)) =
      annulusPoint (z, ⟨1 / 4, by norm_num⟩) := by
    apply hsmall
    rw [annulusPoint_norm]
  change annulusPoint (annulusHomeomorphOfClosedBall B hsmall
      (z, ⟨1 / 4, by norm_num⟩)) = annulusPoint (z, ⟨1 / 4, by norm_num⟩)
  exact hcomm.trans hfix

private theorem annulusHomeomorphOfClosedBall_outer {n : ℕ}
    (B : ClosedCell n ≃ₜ ClosedCell n)
    (hsmall : ∀ x : ClosedCell n, ‖x.val‖ ≤ 1 / 4 → B x = x)
    (hboundary : ∀ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      B ⟨z.val, by rw [norm_eq_of_mem_sphere]⟩ =
        ⟨z.val, by rw [norm_eq_of_mem_sphere]⟩)
    (z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    annulusHomeomorphOfClosedBall B hsmall (z, ⟨1, by norm_num⟩) =
      (z, ⟨1, by norm_num⟩) := by
  apply (annulusHomeomorph (n := n)).injective
  apply Subtype.ext
  have hcomm := annulusHomeomorphOfClosedBall_commute B hsmall (z, ⟨1, by norm_num⟩)
  have hone : annulusPoint (z, ⟨1, by norm_num⟩) =
      (⟨z.val, by rw [norm_eq_of_mem_sphere]⟩ : ClosedCell n) := by
    apply Subtype.ext
    change (1 : ℝ) • z.val = z.val
    exact one_smul ℝ z.val
  have hfix : B (annulusPoint (z, ⟨1, by norm_num⟩)) =
      annulusPoint (z, ⟨1, by norm_num⟩) := by
    rw [hone, hboundary z]
  change annulusPoint (annulusHomeomorphOfClosedBall B hsmall
      (z, ⟨1, by norm_num⟩)) = annulusPoint (z, ⟨1, by norm_num⟩)
  exact hcomm.trans hfix

theorem exists_homeomorph_sphereProd_Icc_of_homeomorph_closedBall {n : ℕ}
    {B : ClosedCell n ≃ₜ ClosedCell n}
    (hsmall : ∀ x : ClosedCell n, ‖x.val‖ ≤ 1 / 4 → B x = x)
    (hboundary : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      B ⟨z.val, by rw [norm_eq_of_mem_sphere]⟩ =
        ⟨z.val, by rw [norm_eq_of_mem_sphere]⟩) :
    ∃ e : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Icc (1 / 4 : ℝ) 1) ≃ₜ (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Icc (1 / 4 : ℝ) 1),
      (∀ (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (r : Icc (1 / 4 : ℝ) 1),
        B ⟨r.val • z.val, by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [r.2.1]),
            norm_eq_of_mem_sphere, mul_one]
          exact r.2.2⟩ =
        ⟨(e (z, r)).2.val • (e (z, r)).1.val, by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [(e (z, r)).2.2.1]),
            norm_eq_of_mem_sphere, mul_one]
          exact (e (z, r)).2.2.2⟩) ∧
      (∀ z, e (z, ⟨1 / 4, by norm_num⟩) = (z, ⟨1 / 4, by norm_num⟩)) ∧
      (∀ z, e (z, ⟨1, by norm_num⟩) = (z, ⟨1, by norm_num⟩)) := by
  refine ⟨annulusHomeomorphOfClosedBall B hsmall, ?_, ?_, ?_⟩
  · intro z r
    have hcomm := annulusHomeomorphOfClosedBall_commute B hsmall (z, r)
    change B (annulusPoint (z, r)) = annulusPoint
      (annulusHomeomorphOfClosedBall B hsmall (z, r))
    exact hcomm.symm
  · exact annulusHomeomorphOfClosedBall_inner B hsmall
  · exact annulusHomeomorphOfClosedBall_outer B hsmall hboundary

theorem exists_homeomorph_sphereProd_Icc_of_homeomorph_closedBall_of_fixes_small {n : ℕ}
    {B : ClosedCell n ≃ₜ ClosedCell n}
    (hsmall : ∀ x : ClosedCell n, ‖x.val‖ ≤ 1 / 4 → B x = x) :
    ∃ e : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Icc (1 / 4 : ℝ) 1) ≃ₜ (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Icc (1 / 4 : ℝ) 1),
      (∀ (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (r : Icc (1 / 4 : ℝ) 1),
        B ⟨r.val • z.val, by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [r.2.1]),
            norm_eq_of_mem_sphere, mul_one]
          exact r.2.2⟩ =
        ⟨(e (z, r)).2.val • (e (z, r)).1.val, by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [(e (z, r)).2.2.1]),
            norm_eq_of_mem_sphere, mul_one]
          exact (e (z, r)).2.2.2⟩) ∧
      (∀ z, e (z, ⟨1 / 4, by norm_num⟩) = (z, ⟨1 / 4, by norm_num⟩)) := by
  refine ⟨annulusHomeomorphOfClosedBall B hsmall, ?_, ?_⟩
  · intro z r
    have hcomm := annulusHomeomorphOfClosedBall_commute B hsmall (z, r)
    change B (annulusPoint (z, r)) = annulusPoint
      (annulusHomeomorphOfClosedBall B hsmall (z, r))
    exact hcomm.symm
  · exact annulusHomeomorphOfClosedBall_inner B hsmall

end DifferentialGeometry.Topology.Manifold
