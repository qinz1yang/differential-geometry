module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

open Set

namespace WithLp

variable {E Y : Type*} [MetricSpace E] [MetricSpace Y]

theorem prod_dist_sq_eq_add_sq (a b : WithLp 2 (E × Y)) :
    dist a b ^ 2 = dist a.fst b.fst ^ 2 + dist a.snd b.snd ^ 2 := by
  have h : dist a b = Real.sqrt (dist a.fst b.fst ^ 2 + dist a.snd b.snd ^ 2) := by
    rw [prod_dist_eq_add (by norm_num : 0 < (2 : ENNReal).toReal)]
    norm_num [Real.sqrt_eq_rpow, Real.rpow_two]
  rw [h, Real.sq_sqrt (by positivity)]

theorem prod_dist_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ}
    (hR : 0 < R) (a b : E) (s t : ℝ) :
    dist (toLp 2 ((R * s) • a, R * s)) (toLp 2 ((R * t) • b, R * t)) =
      R * dist (toLp 2 (s • a, s)) (toLp 2 (t • b, t)) := by
  have h : ∀ (u : ℝ) (c : E),
      toLp 2 ((R * u) • c, R * u) = R • toLp 2 (u • c, u) := by
    intro u c
    rw [← WithLp.toLp_smul, Prod.smul_mk, smul_smul, smul_eq_mul]
  rw [h, h, dist_smul₀, Real.norm_eq_abs, abs_of_pos hR]

theorem isometry_prodMk_left (u : E) : Isometry (fun y : Y => toLp 2 (u, y)) := by
  apply Isometry.of_dist_eq
  intro a b
  have h := prod_dist_sq_eq_add_sq (toLp 2 (u, a)) (toLp 2 (u, b))
  simp only [toLp_fst, toLp_snd, dist_self, zero_pow (by decide : 2 ≠ 0), zero_add] at h
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp h

theorem isometry_prodMk_right (y : Y) : Isometry (fun u : E => toLp 2 (u, y)) := by
  apply Isometry.of_dist_eq
  intro a b
  have h := prod_dist_sq_eq_add_sq (toLp 2 (a, y)) (toLp 2 (b, y))
  simp only [toLp_fst, toLp_snd, dist_self, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp h

theorem fst_eq_of_dist_add_eq (u : E) (a b : Y) (z : WithLp 2 (E × Y))
    (hz : dist (toLp 2 (u, a)) z + dist z (toLp 2 (u, b)) = dist a b) : z.fst = u := by
  have h₁ := dist_snd_le (toLp 2 (u, a)) z
  have h₂ := dist_snd_le z (toLp 2 (u, b))
  have htri := dist_triangle a z.snd b
  have heq : dist (toLp 2 (u, a)) z = dist a z.snd := by
    change dist a z.snd ≤ _ at h₁
    change dist z.snd b ≤ _ at h₂
    linarith
  have hs := prod_dist_sq_eq_add_sq (toLp 2 (u, a)) z
  simp only [toLp_fst, toLp_snd, heq] at hs
  have hzero : dist u z.fst = 0 := by nlinarith [dist_nonneg (x := u) (y := z.fst)]
  exact (dist_eq_zero.mp hzero).symm

end WithLp

namespace IsometryEquiv

variable {X E Y : Type*} [MetricSpace X] [MetricSpace E] [MetricSpace Y]

noncomputable def l2ProductSlice (e : X ≃ᵢ WithLp 2 (E × Y)) (u : E) :
    Y ≃ᵢ {x : X // (e x).fst = u} where
  toFun y := ⟨e.symm (WithLp.toLp 2 (u, y)), by simp⟩
  invFun x := (e x.val).snd
  left_inv y := by simp
  right_inv x := by
    apply Subtype.ext
    apply e.injective
    simp only [apply_symm_apply]
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext x.property.symm rfl
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro a b
    exact e.symm.dist_eq _ _ |>.trans ((WithLp.isometry_prodMk_left u).dist_eq a b)

theorem isClosed_l2ProductSlice (e : X ≃ᵢ WithLp 2 (E × Y)) (u : E) :
    IsClosed {x : X | (e x).fst = u} :=
  isClosed_eq ((WithLp.continuous_fst 2 E Y).comp e.continuous) continuous_const

theorem completeSpace_l2_product_factor [CompleteSpace X]
    (e : X ≃ᵢ WithLp 2 (E × Y)) (u : E) : CompleteSpace Y := by
  let : CompleteSpace {x : X // (e x).fst = u} :=
    (isClosed_l2ProductSlice e u).completeSpace_coe
  exact (e.l2ProductSlice u).completeSpace

theorem properSpace_l2_product_factor [ProperSpace X]
    (e : X ≃ᵢ WithLp 2 (E × Y)) (u : E) : ProperSpace Y := by
  let : ProperSpace {x : X // (e x).fst = u} :=
    ProperSpace.of_isClosed (isClosed_l2ProductSlice e u)
  refine ⟨fun y r => ?_⟩
  have he := e.l2ProductSlice u
  have h : Metric.closedBall y r = he ⁻¹' Metric.closedBall (he y) r := by
    ext z
    simp only [mem_preimage, Metric.mem_closedBall, he.dist_eq]
  rw [h]
  exact he.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)

end IsometryEquiv

namespace DifferentialGeometry.MetricGeometry

section Congr

variable {A A' Z Z' : Type*} [MetricSpace A] [MetricSpace A'] [MetricSpace Z] [MetricSpace Z']

def prodCongrLeft (e : A ≃ᵢ A') : WithLp 2 (A × Z) ≃ᵢ WithLp 2 (A' × Z) where
  toFun w := WithLp.toLp 2 (e w.fst, w.snd)
  invFun w := WithLp.toLp 2 (e.symm w.fst, w.snd)
  left_inv w := by
    simp only [IsometryEquiv.symm_apply_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    rfl
  right_inv w := by
    simp only [IsometryEquiv.apply_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    rfl
  isometry_toFun := by
    refine Isometry.of_dist_eq fun v w => ?_
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [WithLp.prod_dist_sq_eq_add_sq, WithLp.prod_dist_sq_eq_add_sq]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, e.dist_eq]

theorem prodCongrLeft_apply (e : A ≃ᵢ A') (a : A) (z : Z) :
    prodCongrLeft e (WithLp.toLp 2 (a, z)) = WithLp.toLp 2 (e a, z) := rfl

def prodCongrRight (e : Z ≃ᵢ Z') : WithLp 2 (A × Z) ≃ᵢ WithLp 2 (A × Z') where
  toFun w := WithLp.toLp 2 (w.fst, e w.snd)
  invFun w := WithLp.toLp 2 (w.fst, e.symm w.snd)
  left_inv w := by
    simp only [IsometryEquiv.symm_apply_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    rfl
  right_inv w := by
    simp only [IsometryEquiv.apply_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    rfl
  isometry_toFun := by
    refine Isometry.of_dist_eq fun v w => ?_
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [WithLp.prod_dist_sq_eq_add_sq, WithLp.prod_dist_sq_eq_add_sq]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, e.dist_eq]

theorem prodCongrRight_apply (e : Z ≃ᵢ Z') (a : A) (z : Z) :
    prodCongrRight (A := A) e (WithLp.toLp 2 (a, z)) = WithLp.toLp 2 (a, e z) := rfl

end Congr

section Assoc

variable {A B Z : Type*} [MetricSpace A] [MetricSpace B] [MetricSpace Z]

def prodAssocIso :
    WithLp 2 (WithLp 2 (A × B) × Z) ≃ᵢ WithLp 2 (A × WithLp 2 (B × Z)) where
  toFun w := WithLp.toLp 2 (w.fst.fst, WithLp.toLp 2 (w.fst.snd, w.snd))
  invFun w := WithLp.toLp 2 (WithLp.toLp 2 (w.fst, w.snd.fst), w.snd.snd)
  left_inv w := rfl
  right_inv w := rfl
  isometry_toFun := by
    refine Isometry.of_dist_eq fun v w => ?_
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    have h1 := WithLp.prod_dist_sq_eq_add_sq v w
    have h2 := WithLp.prod_dist_sq_eq_add_sq v.fst w.fst
    have h3 := WithLp.prod_dist_sq_eq_add_sq
      (WithLp.toLp 2 (v.fst.fst, WithLp.toLp 2 (v.fst.snd, v.snd)) :
        WithLp 2 (A × WithLp 2 (B × Z)))
      (WithLp.toLp 2 (w.fst.fst, WithLp.toLp 2 (w.fst.snd, w.snd)))
    have h4 := WithLp.prod_dist_sq_eq_add_sq
      (WithLp.toLp 2 (v.fst.snd, v.snd) : WithLp 2 (B × Z))
      (WithLp.toLp 2 (w.fst.snd, w.snd))
    simp only [WithLp.toLp_fst, WithLp.toLp_snd] at h3 h4
    rw [h3, h4, h1, h2]
    ring

end Assoc

section RealLine

noncomputable def realEuclideanOneIso : ℝ ≃ᵢ EuclideanSpace ℝ (Fin 1) where
  toFun x := !₂[x]
  invFun v := v 0
  left_inv x := by simp
  right_inv v := by
    ext i
    fin_cases i
    simp
  isometry_toFun := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [EuclideanSpace.dist_eq]
    simp [Real.sqrt_sq_eq_abs, Real.dist_eq]

theorem realEuclideanOneIso_apply (x : ℝ) : realEuclideanOneIso x = !₂[x] := rfl

end RealLine

theorem dist_toLp_le_add {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (x y : WithLp 2 (α × β)) : dist x y ≤ dist x.fst y.fst + dist x.snd y.snd := by
  rw [WithLp.prod_dist_eq_add (by norm_num)]
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2]
  have ha := dist_nonneg (x := x.fst) (y := y.fst)
  have hb := dist_nonneg (x := x.snd) (y := y.snd)
  rw [← Real.sqrt_eq_rpow, Real.rpow_two, Real.rpow_two, Real.sqrt_le_left (by positivity)]
  nlinarith

end DifferentialGeometry.MetricGeometry
