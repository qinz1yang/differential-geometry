/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Allard.TiltExcessHeightEstimate
public import DifferentialGeometry.Analysis.GeometricMeasure.Monotonicity.LpMonotonicity
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.ApproximateTangent

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Allard

open Varifold

private theorem hilbertSchmidtInner_self_eq_sum_single {m k : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    A.hilbertSchmidtInner A = ∑ i, ‖A (EuclideanSpace.single i 1)‖ ^ 2 := by
  rw [ContinuousLinearMap.hilbertSchmidtInner_eq_sum (EuclideanSpace.basisFun (Fin m) ℝ)]
  simp [EuclideanSpace.basisFun_apply]

private theorem graph_map_sqrt_two : ∀ (n ℓ : ℕ) (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (D : Set (EuclideanSpace ℝ (Fin n))), LipschitzOnWith 1 f D → (∀ x ∈ D, ∀ x' ∈ D, ‖q (EuclideanSpace.finAddEquivProd.symm (x, f x)) - q (EuclideanSpace.finAddEquivProd.symm (x', f x'))‖ ≤ Real.sqrt 2 * ‖x - x'‖) ∧ (f 0 = 0 → (0 : EuclideanSpace ℝ (Fin n)) ∈ D → ∀ x ∈ D, ‖q (EuclideanSpace.finAddEquivProd.symm (x, f x))‖ ≤ Real.sqrt 2 * ‖x‖) := by
  intro n ℓ q f D hf
  have hsub : ∀ (a a' : EuclideanSpace ℝ (Fin n)) (b b' : EuclideanSpace ℝ (Fin ℓ)),
      (EuclideanSpace.finAddEquivProd.symm (a, b) : EuclideanSpace ℝ (Fin (n + ℓ))) -
        EuclideanSpace.finAddEquivProd.symm (a', b') =
          EuclideanSpace.finAddEquivProd.symm (a - a', b - b') := fun a a' b b' => by
    rw [← map_sub, Prod.mk_sub_mk]
  have hnorm := norm_sq_finAddEquivProd_symm (n := n) (ℓ := ℓ)
  have hlip : ∀ x ∈ D, ∀ x' ∈ D,
      ‖q (EuclideanSpace.finAddEquivProd.symm (x, f x)) - q (EuclideanSpace.finAddEquivProd.symm (x', f x'))‖ ≤ Real.sqrt 2 * ‖x - x'‖ := by
    intro x hx x' hx'
    have hf' : ‖f x - f x'‖ ≤ ‖x - x'‖ := by
      have h := hf.dist_le_mul x hx x' hx'
      rwa [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h
    rw [← map_sub, q.norm_map, hsub]
    have hsq : ‖EuclideanSpace.finAddEquivProd.symm (x - x', f x - f x')‖ ^ 2 ≤ (Real.sqrt 2 * ‖x - x'‖) ^ 2 := by
      rw [hnorm, mul_pow, Real.sq_sqrt zero_le_two, two_mul]
      exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hf' 2)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) two_ne_zero).mp hsq
  refine ⟨hlip, fun hf0 h0 x hx => ?_⟩
  have hzero : EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), (0 : EuclideanSpace ℝ (Fin ℓ))) = 0 := by
    have h := hsub 0 0 0 0
    rw [sub_self, sub_self, sub_self] at h
    exact h.symm
  have h := hlip x hx 0 h0
  rwa [hf0, hzero, map_zero, sub_zero, sub_zero] at h

private theorem hilbertSchmidt_bounds : ∀ (m k : ℕ) (A B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)), ‖A‖ ≤ Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner A A) ∧ Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner A A) ≤ Real.sqrt m * ‖A‖ ∧ Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner (A + B) (A + B)) ≤ Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner A A) + Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner B B) := by
  intro m k A B
  refine ⟨?_, ?_, ?_⟩
  · exact (le_abs_self _).trans (Real.abs_le_sqrt (sq_norm_le_hilbertSchmidtInner_self A))
  · have h1 : ContinuousLinearMap.hilbertSchmidtInner A A ≤ m * ‖A‖ ^ 2 := by
      calc ContinuousLinearMap.hilbertSchmidtInner A A = ∑ i : Fin m, ‖A (EuclideanSpace.single i 1)‖ ^ 2 :=
            hilbertSchmidtInner_self_eq_sum_single A
        _ ≤ ∑ _i : Fin m, ‖A‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            simpa using A.le_opNorm (EuclideanSpace.single i (1 : ℝ))
        _ = m * ‖A‖ ^ 2 := by simp
    calc Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner A A) = √(ContinuousLinearMap.hilbertSchmidtInner A A) := rfl
      _ ≤ √(m * ‖A‖ ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt m * ‖A‖ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  · let F : (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)) → PiLp 2 (fun _ : Fin m => EuclideanSpace ℝ (Fin k)) :=
      fun X => WithLp.toLp 2 fun i => X (EuclideanSpace.single i 1)
    have hF : ∀ X, Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner X X) = ‖F X‖ := fun X => by
      rw [PiLp.norm_eq_of_L2, hilbertSchmidtInner_self_eq_sum_single]
    rw [hF, hF, hF]
    exact norm_add_le (F A) (F B)

theorem exists_rotatedPlane_eq {n ℓ : ℕ} (T : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))))
    (hT : Module.finrank ℝ T = n) :
    ∃ q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)), rotatedPlane q = T := by
  let u : OrthonormalBasis (Fin n) ℝ T := (stdOrthonormalBasis ℝ T).reindex (finCongr hT)
  let v : Fin (n + ℓ) → EuclideanSpace ℝ (Fin (n + ℓ)) := Fin.addCases (fun i => (u i : EuclideanSpace ℝ (Fin (n + ℓ)))) fun _ => 0
  have hv : Orthonormal ℝ ((Set.range (Fin.castAdd ℓ)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro x y
    obtain ⟨i, hi⟩ := x.2
    obtain ⟨j, hj⟩ := y.2
    have hxy : x = y ↔ i = j := by
      rw [Subtype.ext_iff, ← hi, ← hj, Fin.castAdd_inj]
    simp only [Set.domRestrict_apply, ← hi, ← hj, v, Fin.addCases_left, hxy]
    rw [← Submodule.coe_inner, orthonormal_iff_ite.mp u.orthonormal i j]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (by simp) hv
  refine ⟨b.repr.symm, ?_⟩
  have hq : ∀ i : Fin n,
      b.repr.symm (EuclideanSpace.single (Fin.castAdd ℓ i) (1 : ℝ)) = (u i : EuclideanSpace ℝ (Fin (n + ℓ))) := by
    intro i
    rw [b.repr_symm_single, hb _ (Set.mem_range_self i)]
    simp [v]
  rw [rotatedPlane, horizontalPlane, Submodule.map_span, ← Set.range_comp]
  have hcomp : (b.repr.symm.toLinearEquiv.toLinearMap ∘ fun i : Fin n =>
      EuclideanSpace.single (Fin.castAdd ℓ i) (1 : ℝ)) = T.subtype ∘ u := by
    funext i
    exact hq i
  rw [hcomp, Set.range_comp, Submodule.span_image, ← u.coe_toBasis, u.toBasis.span_eq,
    Submodule.map_subtype_top]

private theorem graph_normal_bound : ∀ (n ℓ : ℕ) (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin ℓ)), ‖A‖ ≤ 1 → ‖y - A x‖ ≤ 2 * ‖q (EuclideanSpace.finAddEquivProd.symm (x, y)) - ((Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v))).map q.toLinearEquiv.toLinearMap).starProjection (q (EuclideanSpace.finAddEquivProd.symm (x, y)))‖ := by
  intro n ℓ q A x y hA
  have hl : ∀ (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin ℓ)) (i : Fin n), EuclideanSpace.finAddEquivProd.symm (a, b) (Fin.castAdd ℓ i) = a i := by
    intro a b i
    simp 
  have hr : ∀ (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin ℓ)) (j : Fin ℓ), EuclideanSpace.finAddEquivProd.symm (a, b) (Fin.natAdd n j) = b j := by
    intro a b j
    simp 
  have hadd : ∀ (a a' : EuclideanSpace ℝ (Fin n)) (b b' : EuclideanSpace ℝ (Fin ℓ)),
      EuclideanSpace.finAddEquivProd.symm (a + a', b + b') = EuclideanSpace.finAddEquivProd.symm (a, b) + EuclideanSpace.finAddEquivProd.symm (a', b') := by
    intro a a' b b'
    ext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [PiLp.add_apply, hl]
    · simp only [PiLp.add_apply, hr]
  have hsmul : ∀ (c : ℝ) (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin ℓ)), EuclideanSpace.finAddEquivProd.symm (c • a, c • b) = c • EuclideanSpace.finAddEquivProd.symm (a, b) := by
    intro c a b
    ext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [PiLp.smul_apply, hl]
    · simp only [PiLp.smul_apply, hr]
  have hsub : ∀ (a a' : EuclideanSpace ℝ (Fin n)) (b b' : EuclideanSpace ℝ (Fin ℓ)),
      EuclideanSpace.finAddEquivProd.symm (a, b) - EuclideanSpace.finAddEquivProd.symm (a', b') = EuclideanSpace.finAddEquivProd.symm (a - a', b - b') := by
    intro a a' b b'
    ext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [PiLp.sub_apply, hl]
    · simp only [PiLp.sub_apply, hr]
  have hnorm : ∀ (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin ℓ)), ‖EuclideanSpace.finAddEquivProd.symm (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    intro a b
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_add]
    simp only [hl, hr]
  let J : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)) :=
    { toFun := fun v => EuclideanSpace.finAddEquivProd.symm (v, A v)
      map_add' := fun a a' => by
        simp only [map_add]
        exact hadd a a' (A a) (A a')
      map_smul' := fun c a => by
        simp only [map_smul, RingHom.id_apply]
        exact hsmul c a (A a) }
  have hspan : Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v)) =
      LinearMap.range J := by
    rw [← Submodule.span_eq (LinearMap.range J), LinearMap.coe_range]
    rfl
  obtain ⟨z, hz, hzw⟩ := Submodule.mem_map.mp
    (((Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v))).map
      q.toLinearEquiv.toLinearMap).starProjection_apply_mem (q (EuclideanSpace.finAddEquivProd.symm (x, y))))
  rw [hspan] at hz
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hz
  rw [← hzw]
  have hd : ‖q (EuclideanSpace.finAddEquivProd.symm (x, y)) - q.toLinearEquiv.toLinearMap (J v)‖ =
      ‖EuclideanSpace.finAddEquivProd.symm (x - v, y - A v)‖ := by
    change ‖q (EuclideanSpace.finAddEquivProd.symm (x, y)) - q (EuclideanSpace.finAddEquivProd.symm (v, A v))‖ = _
    rw [← map_sub, LinearIsometryEquiv.norm_map, hsub]
  rw [hd]
  have h1 : ‖y - A x‖ ≤ ‖y - A v‖ + ‖x - v‖ := by
    have e : y - A x = (y - A v) + A (v - x) := by
      rw [map_sub]
      abel
    calc ‖y - A x‖ = ‖(y - A v) + A (v - x)‖ := by rw [e]
      _ ≤ ‖y - A v‖ + ‖A (v - x)‖ := norm_add_le _ _
      _ ≤ ‖y - A v‖ + ‖x - v‖ := by
        gcongr
        calc ‖A (v - x)‖ ≤ ‖A‖ * ‖v - x‖ := A.le_opNorm _
          _ ≤ 1 * ‖v - x‖ := by gcongr
          _ = ‖x - v‖ := by rw [one_mul, norm_sub_rev]
  have h2 : ‖y - A v‖ + ‖x - v‖ ≤ 2 * ‖EuclideanSpace.finAddEquivProd.symm (x - v, y - A v)‖ := by
    have hsq := hnorm (x - v) (y - A v)
    have ha := norm_nonneg (x - v)
    have hc := norm_nonneg (y - A v)
    have hdn := norm_nonneg (EuclideanSpace.finAddEquivProd.symm (x - v, y - A v))
    nlinarith [sq_nonneg (‖x - v‖ - ‖y - A v‖)]
  linarith

private theorem isometry_conj : ∀ (n ℓ : ℕ) (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))), (∀ K : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))), (K.map q.toLinearEquiv.toLinearMap).starProjection = q.toLinearIsometry.toContinuousLinearMap ∘L K.starProjection ∘L q.symm.toLinearIsometry.toContinuousLinearMap) ∧ ∀ X : EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)), ContinuousLinearMap.hilbertSchmidtInner (q.toLinearIsometry.toContinuousLinearMap ∘L X ∘L q.symm.toLinearIsometry.toContinuousLinearMap) (q.toLinearIsometry.toContinuousLinearMap ∘L X ∘L q.symm.toLinearIsometry.toContinuousLinearMap) = ContinuousLinearMap.hilbertSchmidtInner X X := by
  intro n ℓ q
  refine ⟨fun K => ContinuousLinearMap.ext fun z => Submodule.starProjection_map_apply q K z, ?_⟩
  intro X
  exact ContinuousLinearMap.hilbertSchmidtInner_congr q q.toLinearIsometry X X

private theorem span_graph_zero : ∀ (n ℓ : ℕ),
    Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) v))) =
      horizontalPlane n ℓ := by
  intro n ℓ
  have hsum : ∀ v : EuclideanSpace ℝ (Fin n), EuclideanSpace.finAddEquivProd.symm (v, ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) v)) =
      ∑ i : Fin n, v i • EuclideanSpace.single (Fin.castAdd ℓ i) (1 : ℝ) := by
    intro v
    ext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp [Pi.single_apply]
    · have hne : ∀ i : Fin n, Fin.natAdd n j ≠ Fin.castAdd ℓ i := by
        intro i h
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      simp [hne]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    dsimp only
    rw [hsum v]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [horizontalPlane, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span ⟨EuclideanSpace.single i 1, ?_⟩
    dsimp only
    rw [hsum]
    simp

private theorem finAddEquivProd_symm_split : ∀ (n ℓ : ℕ), ∃ (ι : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (κ : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))), ∀ (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin ℓ)), EuclideanSpace.finAddEquivProd.symm (x, y) = ι x + κ y := by
  intro n ℓ
  let Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)) :=
    ((EuclideanSpace.finAddEquivProd : EuclideanSpace ℝ (Fin (n + ℓ)) ≃L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ)).symm :
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
  refine ⟨Φ ∘L ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin ℓ)),
    Φ ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin ℓ)), fun x y => ?_⟩
  have hΦ : EuclideanSpace.finAddEquivProd.symm (x, y) = Φ (x, y) := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · simp [Φ]
    · simp [Φ]
  rw [hΦ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk,
    add_zero, zero_add]

private theorem gram_fderiv_zero : ∀ (n ℓ : ℕ) (ι : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    (κ : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (τ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) →L[ℝ] (EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin n))),
    (∀ (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (w : EuclideanSpace ℝ (Fin (n + ℓ))) (v : EuclideanSpace ℝ (Fin n)), inner ℝ (τ L w) v = inner ℝ w (L v)) →
    (∀ v u : EuclideanSpace ℝ (Fin n), inner ℝ (ι v) (ι u) = inner ℝ v u) →
    (∀ (v : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin ℓ)), inner ℝ (ι v) (κ z) = 0) → ∀ H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ),
    fderiv ℝ (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) =>
      (ι + κ ∘L A) ∘L Ring.inverse (τ (ι + κ ∘L A) ∘L (ι + κ ∘L A)) ∘L τ (ι + κ ∘L A)) 0 H =
      ι ∘L τ (κ ∘L H) + κ ∘L H ∘L τ ι := by
  intro n ℓ ι κ τ hT hI hO H
  have hπι : τ ι ∘L ι = 1 := by
    ext1 v
    refine ext_inner_right ℝ fun u => ?_
    rw [ContinuousLinearMap.comp_apply, hT, hI, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply]
  have hπκ : ∀ z : EuclideanSpace ℝ (Fin ℓ), τ ι (κ z) = 0 := fun z =>
    ext_inner_right ℝ fun u => by rw [hT, real_inner_comm, hO, inner_zero_left]
  have hτκι : ∀ (H' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) (v : EuclideanSpace ℝ (Fin n)), τ (κ ∘L H') (ι v) = 0 := fun H' v =>
    ext_inner_right ℝ fun u => by rw [hT, ContinuousLinearMap.comp_apply, hO, inner_zero_left]
  set K := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin ℓ)) (EuclideanSpace ℝ (Fin (n + ℓ))) κ with hK
  have hJ : HasFDerivAt (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) => ι + κ ∘L A) K 0 :=
    K.hasFDerivAt.const_add ι
  have hτJ : HasFDerivAt (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) => τ (ι + κ ∘L A)) (τ ∘L K) 0 :=
    τ.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) hJ
  have hG : HasFDerivAt (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) => τ (ι + κ ∘L A) ∘L (ι + κ ∘L A))
      (0 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) 0 := by
    convert hτJ.clm_comp hJ using 1
    ext H' v
    simp [hK, hπκ, hτκι]
  have hG0 : τ (ι + κ ∘L (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))) ∘L (ι + κ ∘L 0) = 1 := by
    rw [ContinuousLinearMap.comp_zero, add_zero, hπι]
  have hR : HasFDerivAt (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) =>
      Ring.inverse (τ (ι + κ ∘L A) ∘L (ι + κ ∘L A)))
      (0 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) 0 := by
    have hinv : DifferentiableAt ℝ (Ring.inverse : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
        (τ (ι + κ ∘L (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))) ∘L (ι + κ ∘L 0)) := by
      rw [hG0]
      exact differentiableAt_inverse isUnit_one
    have := hinv.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) hG
    rwa [ContinuousLinearMap.comp_zero] at this
  have hF := hJ.clm_comp (hR.clm_comp hτJ)
  rw [hF.fderiv]
  ext v
  simp [hK, hπι]

private theorem transpose_eq_sum : ∀ (n m : ℕ) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)), (∀ (w : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)), inner ℝ (T w) v = inner ℝ w (L v)) → ∀ w : EuclideanSpace ℝ (Fin m), T w = ∑ i : Fin n, inner ℝ (L (EuclideanSpace.single i 1)) w • EuclideanSpace.single i 1 := by
  intro n m L T hT w
  refine ext_inner_right ℝ fun u => ?_
  have hu : u = ∑ i, u i • EuclideanSpace.single i (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u).symm
  rw [hT]
  conv_lhs => rw [hu]
  simp only [map_sum, map_smul, inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.inner_single_left, map_one, one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm]
  ring

private theorem transpose_exists : ∀ (n m : ℕ), ∃ τ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)), ∀ (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)), inner ℝ (τ L w) v = inner ℝ w (L v) := by
  intro n m
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i => EuclideanSpace.single i (1 : ℝ)
  let τ₀ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun L => ∑ i, (innerSL ℝ (L (e i))).smulRight (e i)
      map_add' := fun L L' => by
        ext1 w
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c L => by
        ext1 w
        simp [smul_smul, Finset.smul_sum] }
  refine ⟨LinearMap.toContinuousLinearMap τ₀, fun L w v => ?_⟩
  have hv : v = ∑ i, v i • e i := by
    simpa [e] using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
  have hτ : LinearMap.toContinuousLinearMap τ₀ L w = ∑ i, inner ℝ (L (e i)) w • e i := by
    simp [τ₀]
  rw [hτ]
  conv_rhs => rw [hv]
  simp only [sum_inner, inner_sum, map_sum, map_smul, real_inner_smul_left,
    real_inner_smul_right, e, EuclideanSpace.inner_single_left, one_mul, map_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm]
  ring

private theorem starProjection_eq_gram : ∀ (n ℓ : ℕ) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) (J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (T : EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin n)), (∀ v : EuclideanSpace ℝ (Fin n), J v = EuclideanSpace.finAddEquivProd.symm (v, A v)) → (∀ (w : EuclideanSpace ℝ (Fin (n + ℓ))) (v : EuclideanSpace ℝ (Fin n)), inner ℝ (T w) v = inner ℝ w (J v)) → IsUnit (T ∘L J) ∧ (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v))).starProjection = J ∘L Ring.inverse (T ∘L J) ∘L T := by
  intro n ℓ A J T hJ hT
  have hJinj : Function.Injective J := by
    intro v v' h
    rw [hJ, hJ] at h
    ext i
    simpa  using congrArg (fun z : EuclideanSpace ℝ (Fin (n + ℓ)) => z (Fin.castAdd ℓ i)) h
  have hU : IsUnit (T ∘L J) := by
    rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_ker_eq_bot,
      LinearMap.ker_eq_bot']
    intro v hv
    have h0 : T (J v) = 0 := hv
    have h1 : inner ℝ (J v) (J v) = 0 := by
      rw [← hT, h0, inner_zero_left]
    exact hJinj (by rw [inner_self_eq_zero.mp h1, map_zero])
  refine ⟨hU, ?_⟩
  have hTJR : ∀ u : EuclideanSpace ℝ (Fin n), T (J (Ring.inverse (T ∘L J) u)) = u := by
    intro u
    simpa using congrArg (fun S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => S u) (Ring.mul_inverse_cancel _ hU)
  have hle : Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v)) ≤
      LinearMap.range J.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    exact ⟨v, hJ v⟩
  ext1 w
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.subset_span ⟨Ring.inverse (T ∘L J) (T w), (hJ _).symm⟩
  · intro z hz
    obtain ⟨v, rfl⟩ := hle hz
    rw [inner_sub_left, ContinuousLinearMap.coe_coe, ← hT, ← hT]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [hTJR, sub_self]

private theorem graphProj_contDiff : ∀ (n ℓ : ℕ), ContDiff ℝ 2 (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) => (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v))).starProjection) := by
  intro n ℓ
  let Φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)) :=
    (EuclideanSpace.finAddEquivProd : EuclideanSpace ℝ (Fin (n + ℓ)) ≃L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ)).symm
  let ι : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)) :=
    (Φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin ℓ)))
  let κ : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)) :=
    (Φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))).comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin ℓ)))
  have hΦ : ∀ (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin ℓ)), EuclideanSpace.finAddEquivProd.symm (x, y) = Φ (x, y) := by
    intro x y
    ext i
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · simp [Φ]
    · simp [Φ]
  have hgp : ∀ (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin ℓ)), EuclideanSpace.finAddEquivProd.symm (x, y) = ι x + κ y := by
    intro x y
    have hxy : ((x, y) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ)) = (x, 0) + (0, y) := by simp
    rw [hΦ, hxy, map_add]
    rfl
  obtain ⟨τ, hτ⟩ := transpose_exists n (n + ℓ)
  let J : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) := fun A => ι + κ.comp A
  let T : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) → (EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin n)) := fun A => τ (J A)
  have hJ : ∀ (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) (v : EuclideanSpace ℝ (Fin n)), J A v = EuclideanSpace.finAddEquivProd.symm (v, A v) := by
    intro A v
    rw [hgp]
    rfl
  have hP : ∀ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), IsUnit (T A ∘L J A) ∧
      (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v))).starProjection =
        J A ∘L Ring.inverse (T A ∘L J A) ∘L T A :=
    fun A => starProjection_eq_gram n ℓ A (J A) (T A) (hJ A)
      (fun w v => hτ (J A) w v)
  have hJc : ContDiff ℝ 2 J := contDiff_const.add (contDiff_const.clm_comp contDiff_id)
  have hTc : ContDiff ℝ 2 T := τ.contDiff.comp hJc
  have hGc : ContDiff ℝ 2 fun A => T A ∘L J A := hTc.clm_comp hJc
  have hIc : ContDiff ℝ 2 fun A => Ring.inverse (T A ∘L J A) := by
    rw [contDiff_iff_contDiffAt]
    intro A
    obtain ⟨u, hu⟩ := (hP A).1
    have h := contDiffAt_ringInverse ℝ (n := 2) u
    rw [hu] at h
    exact h.comp A hGc.contDiffAt
  have hF : ContDiff ℝ 2 fun A => J A ∘L Ring.inverse (T A ∘L J A) ∘L T A :=
    hJc.clm_comp (hIc.clm_comp hTc)
  have hPF : (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) =>
      (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v))).starProjection) =
        fun A => J A ∘L Ring.inverse (T A ∘L J A) ∘L T A :=
    funext fun A => (hP A).2
  rw [hPF]
  exact hF

private theorem graphProj_fderiv_zero_apply : ∀ (n ℓ : ℕ) (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin ℓ)), fderiv ℝ (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) => (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v))).starProjection) 0 H (EuclideanSpace.finAddEquivProd.symm (x, y)) = EuclideanSpace.finAddEquivProd.symm ((∑ i : Fin n, inner ℝ (H (EuclideanSpace.single i 1)) y • EuclideanSpace.single i 1), H x) := by
  intro n ℓ H x y
  obtain ⟨ι, κ, hgp⟩ := finAddEquivProd_symm_split n ℓ
  have hι : ∀ v : EuclideanSpace ℝ (Fin n), ι v = EuclideanSpace.finAddEquivProd.symm (v, 0) := fun v => by
    rw [hgp, map_zero, add_zero]
  have hκ : ∀ z : EuclideanSpace ℝ (Fin ℓ), κ z = EuclideanSpace.finAddEquivProd.symm (0, z) := fun z => by
    rw [hgp, map_zero, zero_add]
  have hI : ∀ v u : EuclideanSpace ℝ (Fin n), inner ℝ (ι v) (ι u) = inner ℝ v u := fun v u => by
    rw [hι, hι, inner_finAddEquivProd_symm, inner_zero_left, add_zero]
  have hO : ∀ (v : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin ℓ)), inner ℝ (ι v) (κ z) = 0 := fun v z => by
    rw [hι, hκ, inner_finAddEquivProd_symm, inner_zero_right, inner_zero_left,
      add_zero]
  obtain ⟨τ, hτ⟩ : ∃ τ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) →L[ℝ] (EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      ∀ (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (w : EuclideanSpace ℝ (Fin (n + ℓ))) (v : EuclideanSpace ℝ (Fin n)), inner ℝ (τ L w) v = inner ℝ w (L v) :=
    transpose_exists n (n + ℓ)
  have hP : (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) =>
      (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v))).starProjection) =
        fun A => (ι + κ ∘L A) ∘L Ring.inverse (τ (ι + κ ∘L A) ∘L (ι + κ ∘L A)) ∘L
          τ (ι + κ ∘L A) :=
    funext fun A => (starProjection_eq_gram n ℓ A (ι + κ ∘L A) (τ (ι + κ ∘L A))
      (fun v => (hgp v (A v)).symm) (hτ (ι + κ ∘L A))).2
  rw [hP, gram_fderiv_zero n ℓ ι κ τ hτ hI hO H]
  have hπ : τ ι (EuclideanSpace.finAddEquivProd.symm (x, y)) = x := ext_inner_right ℝ fun u => by
    rw [hτ, hι, inner_finAddEquivProd_symm, inner_zero_right, add_zero]
  have hHt : τ (κ ∘L H) (EuclideanSpace.finAddEquivProd.symm (x, y)) =
      ∑ i : Fin n, inner ℝ (H (EuclideanSpace.single i 1)) y • EuclideanSpace.single i 1 := by
    rw [transpose_eq_sum n (n + ℓ) (κ ∘L H) (τ (κ ∘L H)) (hτ (κ ∘L H))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.comp_apply, hκ, inner_finAddEquivProd_symm,
      inner_zero_left, zero_add]
  simp only [add_apply, ContinuousLinearMap.comp_apply]
  rw [hπ, hHt, hgp]

private theorem hilbertSchmidtInner_swap : ∀ (n ℓ : ℕ) (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))
    (D : EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))), (∀ (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin ℓ)), D (EuclideanSpace.finAddEquivProd.symm (x, y)) =
      EuclideanSpace.finAddEquivProd.symm ((∑ i : Fin n, inner ℝ (H (EuclideanSpace.single i 1)) y •
        EuclideanSpace.single i 1), H x)) → ContinuousLinearMap.hilbertSchmidtInner D D = 2 * ContinuousLinearMap.hilbertSchmidtInner H H := by
  intro n ℓ H D hD
  have hnorm : ∀ (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin ℓ)), ‖EuclideanSpace.finAddEquivProd.symm (x, y)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    intro x y
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
    simp 
  have hE₁ : ∀ i : Fin n, (EuclideanSpace.single (Fin.castAdd ℓ i) (1 : ℝ) : EuclideanSpace ℝ (Fin (n + ℓ))) =
      EuclideanSpace.finAddEquivProd.symm (EuclideanSpace.single i 1, 0) := by
    intro i
    ext k
    refine Fin.addCases (fun i' => ?_) (fun j' => ?_) k
    · simp
    · have h : Fin.natAdd n j' ≠ Fin.castAdd ℓ i := by
        rw [Ne, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
        have := i.isLt
        omega
      simp [h]
  have hE₂ : ∀ j : Fin ℓ, (EuclideanSpace.single (Fin.natAdd n j) (1 : ℝ) : EuclideanSpace ℝ (Fin (n + ℓ))) =
      EuclideanSpace.finAddEquivProd.symm (0, EuclideanSpace.single j 1) := by
    intro j
    ext k
    refine Fin.addCases (fun i' => ?_) (fun j' => ?_) k
    · have h : Fin.castAdd ℓ i' ≠ Fin.natAdd n j := by
        rw [Ne, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
        have := i'.isLt
        omega
      simp [h]
    · simp
  have hcol₁ : ∀ i : Fin n, ‖D (EuclideanSpace.single (Fin.castAdd ℓ i) 1)‖ ^ 2 =
      ‖H (EuclideanSpace.single i 1)‖ ^ 2 := by
    intro i
    rw [hE₁, hD, hnorm]
    simp
  have hcol₂ : ∀ j : Fin ℓ, ‖D (EuclideanSpace.single (Fin.natAdd n j) 1)‖ ^ 2 =
      ∑ i : Fin n, (H (EuclideanSpace.single i 1) j) ^ 2 := by
    intro j
    rw [hE₂, hD, hnorm, map_zero, norm_zero, EuclideanSpace.real_norm_sq_eq]
    simp [EuclideanSpace.inner_single_right, Pi.single_apply]
  simp only [hilbertSchmidtInner_self_eq_sum_single]
  rw [Fin.sum_univ_add]
  simp_rw [hcol₁, hcol₂]
  rw [Finset.sum_comm]
  simp_rw [← EuclideanSpace.real_norm_sq_eq]
  ring

private theorem graphProj_smooth : ∀ (n ℓ : ℕ), ContDiff ℝ 2 (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) => (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v))).starProjection) ∧ ∀ H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) => (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v))).starProjection) 0 H) (fderiv ℝ (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) => (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v))).starProjection) 0 H) = 2 * ContinuousLinearMap.hilbertSchmidtInner H H := by
  intro n ℓ
  exact ⟨graphProj_contDiff n ℓ, fun H =>
    hilbertSchmidtInner_swap n ℓ H _ (graphProj_fderiv_zero_apply n ℓ H)⟩

private theorem graphProj_bilipschitz : ∀ (n ℓ : ℕ), ∃ L₀ : ℝ, 0 < L₀ ∧ L₀ ≤ 1 / 4 ∧ ∀ (A B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)), Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner A A) ≤ L₀ → Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner B B) ≤ L₀ → ContinuousLinearMap.hilbertSchmidtInner (A - B) (A - B) ≤ ContinuousLinearMap.hilbertSchmidtInner ((Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v))).starProjection - (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, B v))).starProjection) ((Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v))).starProjection - (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, B v))).starProjection) ∧ ContinuousLinearMap.hilbertSchmidtInner ((Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v))).starProjection - (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, B v))).starProjection) ((Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v))).starProjection - (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, B v))).starProjection) ≤ 3 * ContinuousLinearMap.hilbertSchmidtInner (A - B) (A - B) := by
  have remainder : ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F), ContDiff ℝ 2 f → ∃ K : ℝ, 0 ≤ K ∧
      ∀ r : ℝ, r ≤ 1 → ∀ X Y : E, ‖X‖ ≤ r → ‖Y‖ ≤ r →
        ‖f X - f Y - fderiv ℝ f 0 (X - Y)‖ ≤ K * r * ‖X - Y‖ := by
    intro E F _ _ _ _ _ f hf
    have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
    obtain ⟨K, hK⟩ := (hf'.contDiffOn (s := closedBall (0 : E) 1)).exists_lipschitzOnWith
      one_ne_zero (convex_closedBall 0 1) (isCompact_closedBall 0 1)
    refine ⟨K, K.coe_nonneg, fun r hr X Y hX hY => ?_⟩
    have hdiff : ∀ x ∈ closedBall (0 : E) r, DifferentiableAt ℝ f x :=
      fun x _ => hf.differentiable (by norm_num) x
    have hbound : ∀ x ∈ closedBall (0 : E) r, ‖fderiv ℝ f x - fderiv ℝ f 0‖ ≤ K * r := fun x hx =>
      hK.norm_sub_le_of_le (closedBall_subset_closedBall hr hx)
        (mem_closedBall_self zero_le_one) (by simpa using hx)
    exact (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_fderiv_le' hdiff hbound
      (mem_closedBall_zero_iff.2 hY) (mem_closedBall_zero_iff.2 hX)
  have perturb : ∀ (m k p q : ℕ) (X Y : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)) (Z : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin q)),
      ContinuousLinearMap.hilbertSchmidtInner X X = 2 * ContinuousLinearMap.hilbertSchmidtInner Z Z → Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner Y Y) ≤ (Real.sqrt 3 - Real.sqrt 2) * Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner Z Z) →
        ContinuousLinearMap.hilbertSchmidtInner Z Z ≤ ContinuousLinearMap.hilbertSchmidtInner (X + Y) (X + Y) ∧ ContinuousLinearMap.hilbertSchmidtInner (X + Y) (X + Y) ≤ 3 * ContinuousLinearMap.hilbertSchmidtInner Z Z := by
    intro m k p q X Y Z hX hY
    have hsq : ∀ {a b : ℕ} (T : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin b)), Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner T T) ^ 2 = ContinuousLinearMap.hilbertSchmidtInner T T :=
      fun T => Real.sq_sqrt (hilbertSchmidtInner_self_nonneg T)
    have hneg : Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner (-Y) (-Y)) = Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner Y Y) := by
      rw [hilbertSchmidtInner_self_eq_sum_single, hilbertSchmidtInner_self_eq_sum_single]; simp
    have hz : 0 ≤ Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner Z Z) := Real.sqrt_nonneg _
    have hx : Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner X X) = Real.sqrt 2 * Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner Z Z) := by
      rw [hX, Real.sqrt_mul (by norm_num)]
    have tri1 := (hilbertSchmidt_bounds m k X Y).2.2
    have tri2 := (hilbertSchmidt_bounds m k (X + Y) (-Y)).2.2
    rw [add_neg_cancel_right, hneg] at tri2
    have ha : 0 ≤ Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner (X + Y) (X + Y)) := Real.sqrt_nonneg _
    have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have s3le : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have key : 1 ≤ 2 * Real.sqrt 2 - Real.sqrt 3 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
    have up : Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner (X + Y) (X + Y)) ≤ Real.sqrt 3 * Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner Z Z) := by linarith
    have low : Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner Z Z) ≤ Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner (X + Y) (X + Y)) := by nlinarith
    rw [← hsq (X + Y), ← hsq Z]
    exact ⟨pow_le_pow_left₀ hz low 2, (pow_le_pow_left₀ ha up 2).trans_eq (by rw [mul_pow, s3])⟩
  intro n ℓ
  obtain ⟨hC2, hD⟩ := graphProj_smooth n ℓ
  obtain ⟨K, hK0, hK⟩ := remainder _ hC2
  set D := fderiv ℝ (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) =>
    (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v))).starProjection) 0 with hDdef
  have h23 : Real.sqrt 2 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set Cg : ℝ := 1 + Real.sqrt ((n + ℓ : ℕ) : ℝ) * K with hCg
  have hCg1 : 1 ≤ Cg := by
    have := mul_nonneg (Real.sqrt_nonneg ((n + ℓ : ℕ) : ℝ)) hK0
    linarith
  set L₀ : ℝ := min (1 / 4) ((Real.sqrt 3 - Real.sqrt 2) / Cg) with hL₀
  have hL₀pos : 0 < L₀ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hL₀1 : L₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hCgL : Cg * L₀ ≤ Real.sqrt 3 - Real.sqrt 2 := by
    have := mul_le_mul_of_nonneg_left (min_le_right (1 / 4 : ℝ) ((Real.sqrt 3 - Real.sqrt 2) / Cg))
      (show (0 : ℝ) ≤ Cg by linarith)
    rwa [mul_div_cancel₀ _ (by linarith : Cg ≠ 0)] at this
  refine ⟨L₀, hL₀pos, min_le_left _ _, fun A B hA hB => ?_⟩
  have hA' : ‖A‖ ≤ L₀ := (hilbertSchmidt_bounds n ℓ A B).1.trans hA
  have hB' : ‖B‖ ≤ L₀ := (hilbertSchmidt_bounds n ℓ B A).1.trans hB
  have hR := hK L₀ hL₀1 A B hA' hB'
  set R : EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)) :=
    (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v))).starProjection -
      (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, B v))).starProjection - D (A - B)
    with hRdef
  have hRb : Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner R R) ≤ (Real.sqrt 3 - Real.sqrt 2) * Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner (A - B) (A - B)) := by
    have hs0 : 0 ≤ Real.sqrt ((n + ℓ : ℕ) : ℝ) := Real.sqrt_nonneg _
    have hh0 : 0 ≤ Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner (A - B) (A - B)) := Real.sqrt_nonneg _
    calc Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner R R) ≤ Real.sqrt ((n + ℓ : ℕ) : ℝ) * ‖R‖ :=
          (hilbertSchmidt_bounds (n + ℓ) (n + ℓ) R R).2.1
      _ ≤ Real.sqrt ((n + ℓ : ℕ) : ℝ) * (K * L₀ * ‖A - B‖) := by gcongr
      _ ≤ Real.sqrt ((n + ℓ : ℕ) : ℝ) * (K * L₀ * Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner (A - B) (A - B))) := by
          gcongr; exact (hilbertSchmidt_bounds n ℓ (A - B) (A - B)).1
      _ = (Real.sqrt ((n + ℓ : ℕ) : ℝ) * K) * L₀ * Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner (A - B) (A - B)) := by ring
      _ ≤ Cg * L₀ * Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner (A - B) (A - B)) := by gcongr; linarith
      _ ≤ (Real.sqrt 3 - Real.sqrt 2) * Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner (A - B) (A - B)) := by gcongr
  have hsum : (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v))).starProjection -
      (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, B v))).starProjection =
      D (A - B) + R := by
    rw [hRdef]; abel
  rw [hsum]
  exact perturb (n + ℓ) (n + ℓ) n ℓ (D (A - B)) R (A - B) (hD (A - B)) hRb

private theorem graph_plane_algebra : ∀ (n ℓ : ℕ), ∃ L₀ : ℝ, 0 < L₀ ∧ L₀ ≤ 1 / 4 ∧ (∀ (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (A B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)), Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner A A) ≤ L₀ → Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner B B) ≤ L₀ → ContinuousLinearMap.hilbertSchmidtInner (A - B) (A - B) ≤ ContinuousLinearMap.hilbertSchmidtInner (((Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v))).map q.toLinearEquiv.toLinearMap).starProjection - ((Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, B v))).map q.toLinearEquiv.toLinearMap).starProjection) (((Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v))).map q.toLinearEquiv.toLinearMap).starProjection - ((Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, B v))).map q.toLinearEquiv.toLinearMap).starProjection) ∧ ContinuousLinearMap.hilbertSchmidtInner (((Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v))).map q.toLinearEquiv.toLinearMap).starProjection - ((Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, B v))).map q.toLinearEquiv.toLinearMap).starProjection) (((Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v))).map q.toLinearEquiv.toLinearMap).starProjection - ((Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, B v))).map q.toLinearEquiv.toLinearMap).starProjection) ≤ 3 * ContinuousLinearMap.hilbertSchmidtInner (A - B) (A - B)) ∧ (∀ (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)), Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner A A) ≤ L₀ → ContinuousLinearMap.hilbertSchmidtInner A A ≤ ContinuousLinearMap.hilbertSchmidtInner (((Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v))).map q.toLinearEquiv.toLinearMap).starProjection - (rotatedPlane q).starProjection) (((Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v))).map q.toLinearEquiv.toLinearMap).starProjection - (rotatedPlane q).starProjection)) ∧ (∀ (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin ℓ)), ‖A‖ ≤ 1 → ‖y - A x‖ ≤ 2 * ‖q (EuclideanSpace.finAddEquivProd.symm (x, y)) - ((Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v))).map q.toLinearEquiv.toLinearMap).starProjection (q (EuclideanSpace.finAddEquivProd.symm (x, y)))‖) ∧ (∀ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ‖A‖ ≤ Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner A A) ∧ Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner A A) ≤ Real.sqrt n * ‖A‖) ∧ (∀ T : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))), Module.finrank ℝ T = n → ∃ q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)), rotatedPlane q = T) ∧ (∀ q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)), Continuous fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) => ((Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (v, A v))).map q.toLinearEquiv.toLinearMap).starProjection) := by
  intro n ℓ
  obtain ⟨L₀, hL₀, hL₀le, hbil⟩ := graphProj_bilipschitz n ℓ
  have hconj : ∀ (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (K K' : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))),
      ContinuousLinearMap.hilbertSchmidtInner ((K.map q.toLinearEquiv.toLinearMap).starProjection -
        (K'.map q.toLinearEquiv.toLinearMap).starProjection) ((K.map q.toLinearEquiv.toLinearMap).starProjection -
        (K'.map q.toLinearEquiv.toLinearMap).starProjection) =
      ContinuousLinearMap.hilbertSchmidtInner (K.starProjection - K'.starProjection) (K.starProjection - K'.starProjection) := by
    intro q K K'
    obtain ⟨hmap, hhs⟩ := isometry_conj n ℓ q
    rw [hmap, hmap, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp, hhs]
  refine ⟨L₀, hL₀, hL₀le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q A B hA hB
    rw [hconj]
    exact hbil A B hA hB
  · intro q A hA
    have h0 : Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))) ≤ L₀ := by
      rw [hilbertSchmidtInner_self_eq_sum_single]; simpa using hL₀.le
    have h := (hbil A 0 hA h0).1
    rw [sub_zero] at h
    rw [rotatedPlane, ← span_graph_zero n ℓ, hconj]
    exact h
  · exact graph_normal_bound n ℓ
  · intro A
    obtain ⟨h1, h2, -⟩ := hilbertSchmidt_bounds n ℓ A 0
    exact ⟨h1, h2⟩
  · exact fun T hT => exists_rotatedPlane_eq T hT
  · intro q
    obtain ⟨hmap, -⟩ := isometry_conj n ℓ q
    exact (continuous_const.clm_comp
      ((graphProj_smooth n ℓ).1.continuous.clm_comp continuous_const)).congr
      fun A => (hmap _).symm


private theorem ae_tendsto_hilbertSchmidt_average : ∀ (n m k : ℕ) (G : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k))) (B : ℝ), Measurable G → (∀ x, ‖G x‖ ≤ B) → ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), Tendsto (fun t : ℝ => (volume (closedBall z t))⁻¹ * ∫⁻ x in closedBall z t, ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G x - G z) (G x - G z))) (𝓝[>] 0) (𝓝 0) := by
  intro n m k G B hG hB
  have hloc : LocallyIntegrable G (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    locallyIntegrable_iff.2 fun K hK =>
      Measure.integrableOn_of_bounded hK.measure_lt_top.ne hG.aestronglyMeasurable
        (ae_of_all _ hB)
  have hpt : ∀ x z, ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G x - G z) (G x - G z)) ≤
      ENNReal.ofReal (2 * m * B) * ‖G x - G z‖ₑ := by
    intro x z
    have hT : ‖G x - G z‖ ≤ 2 * B := by
      linarith [norm_sub_le (G x) (G z), hB x, hB z]
    have hsum : ContinuousLinearMap.hilbertSchmidtInner (G x - G z) (G x - G z) ≤ m * ‖G x - G z‖ ^ 2 := by
      simp only [hilbertSchmidtInner_self_eq_sum_single]
      calc ∑ i : Fin m, ‖(G x - G z) (EuclideanSpace.single i 1)‖ ^ 2
          ≤ ∑ _i : Fin m, ‖G x - G z‖ ^ 2 := by
            gcongr with i
            calc ‖(G x - G z) (EuclideanSpace.single i 1)‖
                ≤ ‖G x - G z‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := (G x - G z).le_opNorm _
              _ = ‖G x - G z‖ := by simp
        _ = m * ‖G x - G z‖ ^ 2 := by simp
    rw [← ofReal_norm, ← ENNReal.ofReal_mul' (norm_nonneg (G x - G z))]
    apply ENNReal.ofReal_le_ofReal
    have hm : (0 : ℝ) ≤ m * ‖G x - G z‖ := mul_nonneg (Nat.cast_nonneg m) (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hT hm]
  filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure (EuclideanSpace ℝ (Fin n))) 1).ae_tendsto_lintegral_enorm_sub_div hloc] with z hz
  have hballs : Tendsto (fun t : ℝ => closedBall z t) (𝓝[>] 0)
      ((IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure (EuclideanSpace ℝ (Fin n))) 1).filterAt z) :=
    IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (fun _ => z) id tendsto_id (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact mem_closedBall_self (by simpa using (Set.mem_Ioi.1 ht).le))
  have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * m * B)) (hz.comp hballs)
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun t => ?_
  calc (volume (closedBall z t))⁻¹ * ∫⁻ x in closedBall z t, ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G x - G z) (G x - G z))
      ≤ (volume (closedBall z t))⁻¹ *
          ∫⁻ x in closedBall z t, ENNReal.ofReal (2 * m * B) * ‖G x - G z‖ₑ := by
        gcongr with x
        exact hpt x z
    _ = ENNReal.ofReal (2 * m * B) *
          ((∫⁻ x in closedBall z t, ‖G x - G z‖ₑ) / volume (closedBall z t)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.div_eq_inv_mul, mul_left_comm]

private theorem center_eq_at_lebesgue_point : ∀ (n m k : ℕ) (G : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k))) (z : EuclideanSpace ℝ (Fin n)) (T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)) (A R α s₀ : ℝ), 0 < R → 0 < α → 0 < s₀ → Measurable G → Tendsto (fun t : ℝ => (volume (closedBall z t))⁻¹ * ∫⁻ x in closedBall z t, ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G x - G z) (G x - G z))) (𝓝[>] 0) (𝓝 0) → (∀ s : ℝ, 0 < s → s ≤ s₀ → ∫⁻ x in closedBall z (s / 2), ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G x - T) (G x - T)) ≤ ENNReal.ofReal (A * s ^ n * (s / R) ^ (2 * α))) → G z = T := by
  intro n m k G z T A R α s₀ _hR hα hs₀ hG hleb hcamp
  have hs_nonneg : ∀ S : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k), 0 ≤ ContinuousLinearMap.hilbertSchmidtInner S S := fun S =>
    hilbertSchmidtInner_self_nonneg S
  have hs_sub : ∀ S S' : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k),
      ContinuousLinearMap.hilbertSchmidtInner (S - S') (S - S') ≤ 2 * ContinuousLinearMap.hilbertSchmidtInner S S + 2 * ContinuousLinearMap.hilbertSchmidtInner S' S' :=
    fun S S' => hilbertSchmidtInner_sub_self_le S S'
  have hs_zero : ∀ S : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k), ContinuousLinearMap.hilbertSchmidtInner S S = 0 → S = 0 := by
    intro S hS
    by_contra h
    exact (ContinuousLinearMap.hilbertSchmidtInner_self_pos h).ne' hS
  have hcont : Continuous fun S : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k) => ContinuousLinearMap.hilbertSchmidtInner S S := by
    simp only [hilbertSchmidtInner_self_eq_sum_single]
    fun_prop
  have hmeasT : Measurable fun x => ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G x - T) (G x - T)) :=
    ENNReal.measurable_ofReal.comp
      ((hcont.comp (continuous_id.sub continuous_const)).measurable.comp hG)
  set v : ℝ≥0∞ := volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hv0 : v ≠ 0 := (measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin n)) one_pos).ne'
  have hvol : ∀ t : ℝ, 0 ≤ t → volume (closedBall z t) = ENNReal.ofReal (t ^ n) * v := by
    intro t ht
    rw [Measure.addHaar_closedBall' volume z ht, finrank_euclideanSpace_fin]
  set h : ℝ := ContinuousLinearMap.hilbertSchmidtInner (G z - T) (G z - T)
  have hpt : ∀ x, ENNReal.ofReal h ≤
      2 * ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G x - T) (G x - T)) + 2 * ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G x - G z) (G x - G z)) := by
    intro x
    have h1 : h ≤ 2 * ContinuousLinearMap.hilbertSchmidtInner (G x - T) (G x - T) + 2 * ContinuousLinearMap.hilbertSchmidtInner (G x - G z) (G x - G z) := by
      have := hs_sub (G x - T) (G x - G z)
      rwa [sub_sub_sub_cancel_left] at this
    calc ENNReal.ofReal h
        ≤ ENNReal.ofReal (2 * ContinuousLinearMap.hilbertSchmidtInner (G x - T) (G x - T) + 2 * ContinuousLinearMap.hilbertSchmidtInner (G x - G z) (G x - G z)) :=
          ENNReal.ofReal_le_ofReal h1
      _ = _ := by
          rw [ENNReal.ofReal_add (mul_nonneg zero_le_two (hs_nonneg _))
              (mul_nonneg zero_le_two (hs_nonneg _)),
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hbound : ∀ s : ℝ, 0 < s → s ≤ s₀ → ENNReal.ofReal h ≤
      2 * ENNReal.ofReal (2 ^ n * A * (s / R) ^ (2 * α)) * v⁻¹ +
        2 * ((volume (closedBall z (s / 2)))⁻¹ *
          ∫⁻ x in closedBall z (s / 2), ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G x - G z) (G x - G z))) := by
    intro s hs hss
    have ht : 0 < s / 2 := half_pos hs
    set W : ℝ≥0∞ := volume (closedBall z (s / 2))
    have hW0 : W ≠ 0 := (measure_closedBall_pos volume z ht).ne'
    have hWtop : W ≠ ∞ := measure_closedBall_lt_top.ne
    have hint : ENNReal.ofReal h * W ≤ 2 * ENNReal.ofReal (A * s ^ n * (s / R) ^ (2 * α)) +
        2 * ∫⁻ x in closedBall z (s / 2), ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G x - G z) (G x - G z)) := by
      calc ENNReal.ofReal h * W = ∫⁻ _ in closedBall z (s / 2), ENNReal.ofReal h :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in closedBall z (s / 2), (2 * ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G x - T) (G x - T)) +
              2 * ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G x - G z) (G x - G z))) := lintegral_mono hpt
        _ = 2 * (∫⁻ x in closedBall z (s / 2), ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G x - T) (G x - T))) +
              2 * ∫⁻ x in closedBall z (s / 2), ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G x - G z) (G x - G z)) := by
            rw [lintegral_add_left (hmeasT.const_mul 2), lintegral_const_mul 2 hmeasT,
              lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top]
        _ ≤ _ := by
            gcongr
            exact hcamp s hs hss
    have hsplit : ENNReal.ofReal (A * s ^ n * (s / R) ^ (2 * α)) =
        ENNReal.ofReal (2 ^ n * A * (s / R) ^ (2 * α)) * ENNReal.ofReal ((s / 2) ^ n) := by
      rw [← ENNReal.ofReal_mul' (pow_nonneg ht.le n)]
      congr 1
      have : s ^ n = 2 ^ n * (s / 2) ^ n := by
        rw [← mul_pow]
        congr 1
        ring
      rw [this]
      ring
    have hq0 : ENNReal.ofReal ((s / 2) ^ n) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact pow_pos ht n
    have hqtop : ENNReal.ofReal ((s / 2) ^ n) ≠ ∞ := ENNReal.ofReal_ne_top
    have hWeq : W = ENNReal.ofReal ((s / 2) ^ n) * v := hvol _ ht.le
    have hfirst : ENNReal.ofReal (A * s ^ n * (s / R) ^ (2 * α)) * W⁻¹ =
        ENNReal.ofReal (2 ^ n * A * (s / R) ^ (2 * α)) * v⁻¹ := by
      rw [hsplit, hWeq, ENNReal.mul_inv (Or.inl hq0) (Or.inl hqtop), mul_assoc,
        ← mul_assoc (ENNReal.ofReal ((s / 2) ^ n)), ENNReal.mul_inv_cancel hq0 hqtop, one_mul]
    calc ENNReal.ofReal h = ENNReal.ofReal h * W * W⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hW0 hWtop, mul_one]
      _ ≤ (2 * ENNReal.ofReal (A * s ^ n * (s / R) ^ (2 * α)) +
            2 * ∫⁻ x in closedBall z (s / 2), ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G x - G z) (G x - G z))) * W⁻¹ := by
          gcongr
      _ = 2 * (ENNReal.ofReal (A * s ^ n * (s / R) ^ (2 * α)) * W⁻¹) +
            2 * (W⁻¹ * ∫⁻ x in closedBall z (s / 2), ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G x - G z) (G x - G z))) := by
          ring
      _ = _ := by
          rw [hfirst]
          ring
  have hlim : Tendsto (fun s : ℝ => 2 * ENNReal.ofReal (2 ^ n * A * (s / R) ^ (2 * α)) * v⁻¹ +
      2 * ((volume (closedBall z (s / 2)))⁻¹ *
        ∫⁻ x in closedBall z (s / 2), ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G x - G z) (G x - G z)))) (𝓝[>] 0) (𝓝 0) := by
    have hrpow : Tendsto (fun s : ℝ => (s / R) ^ (2 * α)) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (fun s : ℝ => (s / R) ^ (2 * α)) 0 :=
        (Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))).comp
          (continuous_id.div_const R).continuousAt
      simpa [Real.zero_rpow (show 2 * α ≠ 0 by positivity)] using hc.tendsto
    have hreal : Tendsto (fun s : ℝ => 2 ^ n * A * (s / R) ^ (2 * α)) (𝓝[>] 0) (𝓝 0) := by
      have := (hrpow.const_mul (2 ^ n * A)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have h1 : Tendsto (fun s : ℝ => 2 * ENNReal.ofReal (2 ^ n * A * (s / R) ^ (2 * α)) * v⁻¹)
        (𝓝[>] 0) (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const
        (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hreal) (Or.inr ENNReal.ofNat_ne_top))
        (Or.inr (ENNReal.inv_ne_top.2 hv0)) (b := v⁻¹) (a := 2 * ENNReal.ofReal 0)
      simpa using this
    have hhalf : Tendsto (fun s : ℝ => s / 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℝ => s / 2) (𝓝 0) (𝓝 (0 / 2)) := tendsto_id.div_const 2
        rw [zero_div] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact half_pos (Set.mem_Ioi.mp hs)
    have h2 := ENNReal.Tendsto.const_mul (hleb.comp hhalf) (Or.inr ENNReal.ofNat_ne_top) (a := 2)
    simpa using h1.add h2
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ENNReal.ofReal h ≤
      2 * ENNReal.ofReal (2 ^ n * A * (s / R) ^ (2 * α)) * v⁻¹ +
        2 * ((volume (closedBall z (s / 2)))⁻¹ *
          ∫⁻ x in closedBall z (s / 2), ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G x - G z) (G x - G z))) := by
    filter_upwards [Ioc_mem_nhdsGT hs₀] with s hs
    exact hbound s hs.1 hs.2
  have hle : ENNReal.ofReal h ≤ 0 := ge_of_tendsto hlim hev
  have hh0 : h = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.1 (nonpos_iff_eq_zero.1 hle)) (hs_nonneg _)
  exact sub_eq_zero.1 (hs_zero _ hh0)

private theorem campanato_center_holder : ∀ (n : ℕ), 1 ≤ n → ∃ C : ℝ, 0 ≤ C ∧ ∀ (m k : ℕ) (G c : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k))) (A R α : ℝ), 0 ≤ A → 0 < R → 0 < α → α ≤ 1 → Measurable G → (∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (R / 4), ∀ s : ℝ, 0 < s → s ≤ R / 4 → ∫⁻ x in closedBall z (s / 2), ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G x - c z) (G x - c z)) ≤ ENNReal.ofReal (A * s ^ n * (s / R) ^ (2 * α))) → ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R / 16), ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R / 16), Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner (c x - c y) (c x - c y)) ≤ C * Real.sqrt A * (‖x - y‖ / R) ^ α := by
  intro n _
  set v : ℝ := (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal with hv_def
  have hV0 : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ 0 := (measure_closedBall_pos volume 0 one_pos).ne'
  have hVtop : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ∞ := measure_closedBall_lt_top.ne
  have hv : 0 < v := ENNReal.toReal_pos hV0 hVtop
  refine ⟨Real.sqrt (4 ^ (n + 2) / v), Real.sqrt_nonneg _, ?_⟩
  intro m k G c A R α hA hR hα hα1 hG hcamp x hx y hy
  have hRHS : 0 ≤ Real.sqrt (4 ^ (n + 2) / v) * Real.sqrt A * (‖x - y‖ / R) ^ α :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hR.le) _)
  have hHS0 : ∀ T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k), 0 ≤ ContinuousLinearMap.hilbertSchmidtInner T T := fun T =>
    hilbertSchmidtInner_self_nonneg T
  have hHSsub : ∀ T T' : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k),
      ContinuousLinearMap.hilbertSchmidtInner (T - T') (T - T') ≤ 2 * ContinuousLinearMap.hilbertSchmidtInner T T + 2 * ContinuousLinearMap.hilbertSchmidtInner T' T' :=
    fun T T' => hilbertSchmidtInner_sub_self_le T T'
  have hHScont : Continuous fun T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k) => ContinuousLinearMap.hilbertSchmidtInner T T := by
    simp only [hilbertSchmidtInner_self_eq_sum_single]
    fun_prop
  rcases eq_or_ne x y with rfl | hxy
  · have h0 : Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner (c x - c x) (c x - c x)) = 0 := by
      simp [hilbertSchmidtInner_self_eq_sum_single]
    rw [h0]
    exact hRHS
  set d := ‖x - y‖ with hd_def
  have hd : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hxR : ‖x‖ < R / 16 := mem_ball_zero_iff.1 hx
  have hyR : ‖y‖ < R / 16 := mem_ball_zero_iff.1 hy
  have hdR : d < R / 8 := by
    calc d ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ < R / 16 + R / 16 := add_lt_add hxR hyR
      _ = R / 8 := by ring
  have hs0 : 0 < 2 * d := by positivity
  have hsR : 2 * d ≤ R / 4 := by linarith
  have hs2 : 2 * d / 2 = d := by ring
  have hxB : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (R / 4) :=
    mem_closedBall_zero_iff.2 (by linarith)
  have hyB : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (R / 4) :=
    mem_closedBall_zero_iff.2 (by linarith)
  set m₀ : EuclideanSpace ℝ (Fin n) := midpoint ℝ x y with hm₀
  have hm₀x : dist m₀ x = d / 2 := by
    rw [hm₀, dist_midpoint_left, dist_eq_norm, Real.norm_two]
    ring
  have hm₀y : dist m₀ y = d / 2 := by
    rw [hm₀, dist_midpoint_right, dist_eq_norm, Real.norm_two]
    ring
  have hBx : closedBall m₀ (d / 2) ⊆ closedBall x (2 * d / 2) := by
    rw [hs2]
    exact closedBall_subset_closedBall' (by rw [hm₀x]; linarith)
  have hBy : closedBall m₀ (d / 2) ⊆ closedBall y (2 * d / 2) := by
    rw [hs2]
    exact closedBall_subset_closedBall' (by rw [hm₀y]; linarith)
  have hpt : ∀ w, ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (c x - c y) (c x - c y)) ≤
      2 * ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G w - c x) (G w - c x)) + 2 * ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G w - c y) (G w - c y)) := by
    intro w
    have h := hHSsub (G w - c y) (G w - c x)
    rw [sub_sub_sub_cancel_left] at h
    calc ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (c x - c y) (c x - c y))
        ≤ ENNReal.ofReal (2 * ContinuousLinearMap.hilbertSchmidtInner (G w - c x) (G w - c x) + 2 * ContinuousLinearMap.hilbertSchmidtInner (G w - c y) (G w - c y)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = 2 * ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G w - c x) (G w - c x)) +
            2 * ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G w - c y) (G w - c y)) := by
          rw [ENNReal.ofReal_add (mul_nonneg zero_le_two (hHS0 _))
              (mul_nonneg zero_le_two (hHS0 _)),
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hmeas : ∀ T₀ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k), Measurable fun w => ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G w - T₀) (G w - T₀)) :=
    fun T₀ => ENNReal.measurable_ofReal.comp
      ((hHScont.comp (continuous_id.sub continuous_const)).measurable.comp hG)
  set K : ℝ := A * (2 * d) ^ n * (2 * d / R) ^ (2 * α) with hK_def
  have hK0 : 0 ≤ K := by positivity
  have hint : ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (c x - c y) (c x - c y)) * volume (closedBall m₀ (d / 2)) ≤
      4 * ENNReal.ofReal K := by
    calc ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (c x - c y) (c x - c y)) * volume (closedBall m₀ (d / 2))
        = ∫⁻ _ in closedBall m₀ (d / 2), ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (c x - c y) (c x - c y)) :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ w in closedBall m₀ (d / 2),
            (2 * ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G w - c x) (G w - c x)) +
              2 * ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G w - c y) (G w - c y))) := lintegral_mono fun w => hpt w
      _ = 2 * (∫⁻ w in closedBall m₀ (d / 2), ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G w - c x) (G w - c x))) +
            2 * ∫⁻ w in closedBall m₀ (d / 2), ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G w - c y) (G w - c y)) := by
          rw [lintegral_add_left ((hmeas (c x)).const_mul 2), lintegral_const_mul 2 (hmeas (c x)),
            lintegral_const_mul 2 (hmeas (c y))]
      _ ≤ 2 * (∫⁻ w in closedBall x (2 * d / 2), ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G w - c x) (G w - c x))) +
            2 * ∫⁻ w in closedBall y (2 * d / 2), ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G w - c y) (G w - c y)) := by
          gcongr
      _ ≤ 2 * ENNReal.ofReal K + 2 * ENNReal.ofReal K := by
          gcongr
          · exact hcamp x hxB (2 * d) hs0 hsR
          · exact hcamp y hyB (2 * d) hs0 hsR
      _ = 4 * ENNReal.ofReal K := by ring
  have hvolB : volume (closedBall m₀ (d / 2)) = ENNReal.ofReal ((d / 2) ^ n * v) := by
    rw [Measure.addHaar_closedBall' volume m₀ (by positivity), finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (by positivity), hv_def, ENNReal.ofReal_toReal hVtop]
  rw [hvolB, ← ENNReal.ofReal_mul (hHS0 _), ← ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hint
  have hpow : (2 * d) ^ n = 4 ^ n * (d / 2) ^ n := by
    rw [← mul_pow]
    ring
  have hrpow : (2 * d / R) ^ (2 * α) ≤ 4 * (d / R) ^ (2 * α) := by
    rw [mul_div_assoc, Real.mul_rpow zero_le_two (by positivity)]
    gcongr
    calc (2 : ℝ) ^ (2 * α) ≤ 2 ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 4 := by norm_num [Real.rpow_two]
  have hsq : ((d / R) ^ α) ^ 2 = (d / R) ^ (2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
    norm_num
  have hdn : 0 < (d / 2) ^ n := by positivity
  have hmain : ContinuousLinearMap.hilbertSchmidtInner (c x - c y) (c x - c y) ≤ 4 ^ (n + 2) / v * A * ((d / R) ^ α) ^ 2 := by
    rw [hsq, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hv]
    have h4 : 4 * K ≤ 4 ^ (n + 2) * A * (d / R) ^ (2 * α) * (d / 2) ^ n := by
      rw [hK_def, hpow]
      calc 4 * (A * (4 ^ n * (d / 2) ^ n) * (2 * d / R) ^ (2 * α))
          ≤ 4 * (A * (4 ^ n * (d / 2) ^ n) * (4 * (d / R) ^ (2 * α))) := by gcongr
        _ = 4 ^ (n + 2) * A * (d / R) ^ (2 * α) * (d / 2) ^ n := by ring
    have h5 : ContinuousLinearMap.hilbertSchmidtInner (c x - c y) (c x - c y) * v * (d / 2) ^ n ≤
        4 ^ (n + 2) * A * (d / R) ^ (2 * α) * (d / 2) ^ n := by
      calc ContinuousLinearMap.hilbertSchmidtInner (c x - c y) (c x - c y) * v * (d / 2) ^ n
          = ContinuousLinearMap.hilbertSchmidtInner (c x - c y) (c x - c y) * ((d / 2) ^ n * v) := by ring
        _ ≤ 4 * K := hint
        _ ≤ _ := h4
    exact le_of_mul_le_mul_right h5 hdn
  rw [Real.sqrt_le_left hRHS, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt hA]
  exact hmain

private theorem campanato_ae_center : ∀ (n m k : ℕ) (G c : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k))) (A R α B : ℝ), 1 ≤ n → 0 < R → 0 < α → Measurable G → (∀ x, ‖G x‖ ≤ B) → (∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (R / 4), ∀ s : ℝ, 0 < s → s ≤ R / 4 → ∫⁻ x in closedBall z (s / 2), ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (G x - c z) (G x - c z)) ≤ ENNReal.ofReal (A * s ^ n * (s / R) ^ (2 * α))) → ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R / 4) → G z = c z := by
  intro n m k G c A R α B _hn hR hα hG hB hcamp
  filter_upwards [ae_tendsto_hilbertSchmidt_average n m k G B hG hB] with z hz hzR
  exact center_eq_at_lebesgue_point n m k G z (c z) A R α (R / 4) hR hα
    (by positivity) hG hz (hcamp z (ball_subset_closedBall hzR))

private theorem opNorm_le_hilbertSchmidt_continuous : ∀ (m k : ℕ), (∀ A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k), ‖A‖ ≤ Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner A A)) ∧ Continuous (fun A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k) => Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner A A)) := by
  intro m k
  exact ⟨fun A => (le_abs_self _).trans (Real.abs_le_sqrt (sq_norm_le_hilbertSchmidtInner_self A)),
    (ContinuousLinearMap.continuous_hilbertSchmidtInner.comp (continuous_id.prodMk continuous_id)).sqrt⟩

private theorem holder_extension : ∀ (n m k : ℕ) (F : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k))) (S Z : Set (EuclideanSpace ℝ (Fin n))) (M R α : ℝ), 0 ≤ M → 0 < R → 0 < α → S ⊆ closure Z → (∀ x ∈ Z, ∀ y ∈ Z, Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner (F x - F y) (F x - F y)) ≤ M * (‖x - y‖ / R) ^ α) → ∃ g : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)), ContinuousOn g S ∧ (∀ x ∈ Z, g x = F x) ∧ ∀ x ∈ S, ∀ y ∈ S, Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner (g x - g y) (g x - g y)) ≤ M * (‖x - y‖ / R) ^ α := by
  intro n m k F S Z M R α _hM _hR hα hSZ hF
  obtain ⟨hop, hcont⟩ := opNorm_le_hilbertSchmidt_continuous m k
  have hκc : Continuous fun t : ℝ => M * (t / R) ^ α :=
    continuous_const.mul ((Real.continuous_rpow_const hα.le).comp (continuous_id.div_const R))
  have hκ0 : M * ((0 : ℝ) / R) ^ α = 0 := by rw [zero_div, Real.zero_rpow hα.ne', mul_zero]
  have hmod : ∀ x y : EuclideanSpace ℝ (Fin n), Tendsto (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => M * (‖p.1 - p.2‖ / R) ^ α)
      (𝓝[Z] x ×ˢ 𝓝[Z] y) (𝓝 (M * (‖x - y‖ / R) ^ α)) := by
    intro x y
    rw [← nhdsWithin_prod_eq]
    exact ((hκc.comp (continuous_fst.sub continuous_snd).norm).tendsto (x, y)).mono_left
      nhdsWithin_le_nhds
  have hZ : ∀ x y : EuclideanSpace ℝ (Fin n), ∀ᶠ p in 𝓝[Z] x ×ˢ 𝓝[Z] y,
      Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner (F p.1 - F p.2) (F p.1 - F p.2)) ≤ M * (‖p.1 - p.2‖ / R) ^ α := by
    intro x y
    filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
    exact hF p.1 hp.1 p.2 hp.2
  have hlim : ∀ x ∈ closure Z, ∃ A, Tendsto F (𝓝[Z] x) (𝓝 A) := by
    intro x hx
    have := mem_closure_iff_nhdsWithin_neBot.1 hx
    refine cauchy_map_iff_exists_tendsto.1 (cauchy_map_iff.2 ⟨inferInstance, ?_⟩)
    have h0 := hmod x x
    rw [sub_self, norm_zero, hκ0] at h0
    refine tendsto_uniformity_iff_dist_tendsto_zero.2
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0)
    filter_upwards [hZ x x] with p hp
    exact (dist_eq_norm _ _).trans_le ((hop _).trans hp)
  have hg : ∀ x ∈ closure Z, Tendsto F (𝓝[Z] x) (𝓝 (extendFrom Z F x)) := fun x hx =>
    tendsto_extendFrom (hlim x hx)
  refine ⟨extendFrom Z F, continuousOn_extendFrom hSZ fun x hx => hlim x (hSZ hx),
    fun x hx => ?_, fun x hx y hy => ?_⟩
  · refine extendFrom_eq (subset_closure hx) (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
    have h0 : Tendsto (fun z : EuclideanSpace ℝ (Fin n) => M * (‖z - x‖ / R) ^ α) (𝓝[Z] x)
        (𝓝 (M * (‖x - x‖ / R) ^ α)) :=
      ((hκc.comp (continuous_id.sub continuous_const).norm).tendsto x).mono_left
        nhdsWithin_le_nhds
    rw [sub_self, norm_zero, hκ0] at h0
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hop _).trans (hF z hz x hx)
  · have := mem_closure_iff_nhdsWithin_neBot.1 (hSZ hx)
    have := mem_closure_iff_nhdsWithin_neBot.1 (hSZ hy)
    exact le_of_tendsto_of_tendsto ((hcont.tendsto _).comp
      (((hg x (hSZ hx)).comp tendsto_fst).sub ((hg y (hSZ hy)).comp tendsto_snd)))
      (hmod x y) (hZ x y)

private theorem segment_null : ∀ (n : ℕ) (N : Set (EuclideanSpace ℝ (Fin n))), volume N = 0 → ∀ (x h : EuclideanSpace ℝ (Fin n)), ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), volume {t : ℝ | x + w + t • h ∈ N} = 0 := by
  intro n N hN x h
  obtain ⟨N', hNN', hN'm, hN'0⟩ := exists_measurable_superset_of_null hN
  set E : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {p | x + p.1 + p.2 • h ∈ N'} with hE
  have hEm : MeasurableSet E :=
    (show Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ => x + p.1 + p.2 • h by fun_prop).measurable hN'm
  have hsec : ∀ t : ℝ, (volume : Measure (EuclideanSpace ℝ (Fin n))) ((fun w => (w, t)) ⁻¹' E) = 0 := by
    intro t
    have hset : (fun w => (w, t)) ⁻¹' E = (fun w => w + (x + t • h)) ⁻¹' N' := by
      ext w
      simp only [mem_preimage, hE, mem_ofPred_eq]
      rw [show x + w + t • h = w + (x + t • h) by abel]
    rw [hset, measure_preimage_add_right]
    exact hN'0
  have hprod : (volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume : Measure ℝ) E = 0 := by
    rw [Measure.prod_apply_symm hEm]
    exact (lintegral_congr hsec).trans lintegral_zero
  rw [Measure.measure_prod_null hEm] at hprod
  filter_upwards [hprod] with w hw
  exact measure_mono_null (fun t ht => hNN' ht) hw

private theorem lipschitz_ftc : ∀ (ℓ : ℕ) (φ k : ℝ → EuclideanSpace ℝ (Fin ℓ)) (a b : ℝ) (L : ℝ≥0), a ≤ b → LipschitzOnWith L φ (Icc a b) → ContinuousOn k (Icc a b) → (∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo a b → HasDerivAt φ (k t) t) → φ b - φ a = ∫ t in a..b, k t := by
  intro ℓ φ k a b L hab hφ _ hderiv
  set ψ : ℝ → EuclideanSpace ℝ (Fin ℓ) := fun t => φ (projIcc a b hab t) with hψ
  have hψL : LipschitzWith L ψ := by
    have h := hφ.to_restrict.comp (LipschitzWith.projIcc hab)
    rw [mul_one] at h
    exact h
  have hψc : Continuous ψ := hψL.continuous
  have hψa : ψ a = φ a := by
    simp only [hψ, projIcc_left]
  have hψb : ψ b = φ b := by
    simp only [hψ, projIcc_right]
  have hψeq : ∀ t ∈ Ioo a b, ψ =ᶠ[𝓝 t] φ := by
    intro t ht
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    simp only [hψ, projIcc_of_mem hab hs]
  have hbound : ∀ h : ℝ, 0 < h → ∀ t : ℝ, ‖h⁻¹ • (ψ (t + h) - ψ t)‖ ≤ L := by
    intro h hh t
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hh, ← dist_eq_norm]
    have h1 := hψL.dist_le_mul (t + h) t
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh] at h1
    calc h⁻¹ * dist (ψ (t + h)) (ψ t) ≤ h⁻¹ * (L * h) := by gcongr
      _ = L := by field_simp
  have hlim1 : Tendsto (fun h : ℝ => ∫ t in a..b, h⁻¹ • (ψ (t + h) - ψ t)) (𝓝[>] 0)
      (𝓝 (∫ t in a..b, k t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (L : ℝ))
      ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall (fun h => ?_)
      exact (((hψc.comp (continuous_id.add continuous_const)).sub hψc).const_smul
        h⁻¹).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact ae_of_all _ (fun t _ => hbound h hh t)
    · filter_upwards [hderiv, Measure.ae_ne volume b] with t ht htb htI
      rw [uIoc_of_le hab] at htI
      have htIoo : t ∈ Ioo a b := ⟨htI.1, lt_of_le_of_ne htI.2 htb⟩
      exact ((ht htIoo).congr_of_eventuallyEq (hψeq t htIoo)).tendsto_slope_zero_right
  set G : ℝ → EuclideanSpace ℝ (Fin ℓ) := fun x => ∫ t in a..x, ψ t
  have hGd : ∀ x, HasDerivAt G (ψ x) x := fun x =>
    (hψc.integral_hasStrictDerivAt a x).hasDerivAt
  have hGint : ∀ u v, ∫ t in u..v, ψ t = G v - G u := fun u v =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hGd x) (hψc.intervalIntegrable u v)
  have hrepr : ∀ h : ℝ, ∫ t in a..b, h⁻¹ • (ψ (t + h) - ψ t) =
      h⁻¹ • (G (b + h) - G b) - h⁻¹ • (G (a + h) - G a) := by
    intro h
    have hint : IntervalIntegrable (fun t => ψ (t + h)) volume a b :=
      (hψc.comp (continuous_id.add continuous_const)).intervalIntegrable a b
    rw [intervalIntegral.integral_smul,
      intervalIntegral.integral_sub hint (hψc.intervalIntegrable a b),
      intervalIntegral.integral_comp_add_right ψ h, hGint (a + h) (b + h), hGint a b, ← smul_sub]
    congr 1
    abel
  have hlim2 : Tendsto (fun h : ℝ => ∫ t in a..b, h⁻¹ • (ψ (t + h) - ψ t)) (𝓝[>] 0)
      (𝓝 (ψ b - ψ a)) := by
    simp only [hrepr]
    exact (hGd b).tendsto_slope_zero_right.sub (hGd a).tendsto_slope_zero_right
  rw [← hψa, ← hψb]
  exact tendsto_nhds_unique hlim2 hlim1

private theorem segment_integral_continuousOn : ∀ (n ℓ : ℕ) (g : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))) (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U → Convex ℝ U → ContinuousOn g U → ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => ∫ τ in (0:ℝ)..1, g (p.1 + τ • (p.2 - p.1)) (p.2 - p.1)) (U ×ˢ U) := by
  intro n ℓ g U hU hconv hg
  rintro ⟨a₀, b₀⟩ ⟨ha₀, hb₀⟩
  refine ContinuousAt.continuousWithinAt ?_
  set S₀ : Set (EuclideanSpace ℝ (Fin n)) := (fun τ : ℝ => a₀ + τ • (b₀ - a₀)) '' Icc (0 : ℝ) 1
  have hS₀c : IsCompact S₀ := isCompact_Icc.image (by fun_prop)
  have hS₀U : S₀ ⊆ U := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact hconv.add_smul_sub_mem ha₀ hb₀ hτ
  obtain ⟨δ, hδ, hδU⟩ := hS₀c.exists_cthickening_subset_open hU hS₀U
  obtain ⟨M, hM⟩ := hS₀c.cthickening.exists_bound_of_continuousOn (hg.mono hδU)
  have hM0 : 0 ≤ M :=
    (norm_nonneg _).trans (hM a₀ (self_subset_cthickening S₀ ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩))
  have hmem : ∀ a b : EuclideanSpace ℝ (Fin n), dist a a₀ < δ → dist b b₀ < δ → ∀ τ ∈ Icc (0 : ℝ) 1,
      a + τ • (b - a) ∈ cthickening δ S₀ := by
    intro a b ha hb τ hτ
    refine mem_cthickening_of_dist_le _ (a₀ + τ • (b₀ - a₀)) _ _ ⟨τ, hτ, rfl⟩ ?_
    have heq : a + τ • (b - a) - (a₀ + τ • (b₀ - a₀)) = (1 - τ) • (a - a₀) + τ • (b - b₀) := by
      module
    rw [dist_eq_norm] at ha hb ⊢
    rw [heq]
    calc ‖(1 - τ) • (a - a₀) + τ • (b - b₀)‖
        ≤ ‖(1 - τ) • (a - a₀)‖ + ‖τ • (b - b₀)‖ := norm_add_le _ _
      _ = (1 - τ) * ‖a - a₀‖ + τ * ‖b - b₀‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hτ.2),
          Real.norm_of_nonneg hτ.1]
      _ ≤ (1 - τ) * δ + τ * δ := by
        gcongr
        · exact sub_nonneg.2 hτ.2
        · exact hτ.1
      _ = δ := by ring
  have hlen : ∀ a b : EuclideanSpace ℝ (Fin n), dist a a₀ < δ → dist b b₀ < δ → ‖b - a‖ ≤ ‖b₀ - a₀‖ + 2 * δ := by
    intro a b ha hb
    rw [dist_eq_norm] at ha hb
    have heq : b - a = (b₀ - a₀) + (b - b₀) - (a - a₀) := by abel
    calc ‖b - a‖ = ‖(b₀ - a₀) + (b - b₀) - (a - a₀)‖ := by rw [heq]
      _ ≤ ‖(b₀ - a₀) + (b - b₀)‖ + ‖a - a₀‖ := norm_sub_le _ _
      _ ≤ ‖b₀ - a₀‖ + ‖b - b₀‖ + ‖a - a₀‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖b₀ - a₀‖ + 2 * δ := by linarith
  have hW : ∀ᶠ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) in 𝓝 (a₀, b₀), dist p.1 a₀ < δ ∧ dist p.2 b₀ < δ := by
    filter_upwards [ball_mem_nhds (a₀, b₀) hδ] with p hp
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hp
    exact hp
  have hIoc : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]
    exact Ioc_subset_Icc_self
  refine intervalIntegral.continuousAt_of_dominated_interval
    (F := fun (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (τ : ℝ) => g (p.1 + τ • (p.2 - p.1)) (p.2 - p.1))
    (bound := fun _ => M * (‖b₀ - a₀‖ + 2 * δ)) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hW] with p hp
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    refine ContinuousOn.clm_apply ?_ continuousOn_const
    exact hg.comp (by fun_prop) fun τ hτ => hδU (hmem p.1 p.2 hp.1 hp.2 τ (hIoc hτ))
  · filter_upwards [hW] with p hp
    refine ae_of_all _ fun τ hτ => ?_
    calc ‖g (p.1 + τ • (p.2 - p.1)) (p.2 - p.1)‖
        ≤ ‖g (p.1 + τ • (p.2 - p.1))‖ * ‖p.2 - p.1‖ := (g _).le_opNorm _
      _ ≤ M * (‖b₀ - a₀‖ + 2 * δ) :=
        mul_le_mul (hM _ (hmem p.1 p.2 hp.1 hp.2 τ (hIoc hτ))) (hlen p.1 p.2 hp.1 hp.2)
          (norm_nonneg _) hM0
  · refine ae_of_all _ fun τ hτ => ?_
    have hgτ : ContinuousAt g (a₀ + τ • (b₀ - a₀)) :=
      hg.continuousAt (hU.mem_nhds (hS₀U ⟨τ, hIoc hτ, rfl⟩))
    have hseg : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => p.1 + τ • (p.2 - p.1)) (a₀, b₀) := by
      fun_prop
    exact (hgτ.comp_of_eq hseg rfl).clm_apply (by fun_prop)

private theorem line_integral_rep : ∀ (n ℓ : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (g : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))) (U : Set (EuclideanSpace ℝ (Fin n))) (K : ℝ≥0), IsOpen U → Convex ℝ U → LipschitzOnWith K f U → ContinuousOn g U → (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ U → HasFDerivAt f (g x) x) → ∀ x ∈ U, ∀ y ∈ U, f y - f x = ∫ τ in (0:ℝ)..1, g (x + τ • (y - x)) (y - x) := by
  intro n ℓ f g U K hU hUc hf hg hae x hx y hy
  let N₀ : Set (EuclideanSpace ℝ (Fin n)) := {p | ¬(p ∈ U → HasFDerivAt f (g p) p)}
  have hN₀ : volume N₀ = 0 := ae_iff.mp hae
  obtain ⟨ρ₁, hρ₁, hxU⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨ρ₂, hρ₂, hyU⟩ := Metric.isOpen_iff.mp hU y hy
  have hρ : 0 < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
  have hxw : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (min ρ₁ ρ₂), x + w ∈ U := fun w hw =>
    hxU (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact (mem_ball_zero_iff.mp hw).trans_le (min_le_left _ _))
  have hyw : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (min ρ₁ ρ₂), y + w ∈ U := fun w hw =>
    hyU (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact (mem_ball_zero_iff.mp hw).trans_le (min_le_right _ _))
  let I : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ) := fun p =>
    ∫ τ in (0:ℝ)..1, g (p.1 + τ • (p.2 - p.1)) (p.2 - p.1)
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ) := fun w => f (y + w) - f (x + w) - I (x + w, y + w)
  have hgood : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (min ρ₁ ρ₂),
      volume {t : ℝ | x + w + t • (y - x) ∈ N₀} = 0 → F w = 0 := by
    intro w hw hnull
    have hseg : ∀ t ∈ Icc (0:ℝ) 1, x + w + t • (y - x) ∈ U := fun t ht => by
      simpa only [add_sub_add_right_eq_sub] using hUc.add_smul_sub_mem (hxw w hw) (hyw w hw) ht
    let φ : ℝ → EuclideanSpace ℝ (Fin ℓ) := fun t => f (x + w + t • (y - x))
    let k : ℝ → EuclideanSpace ℝ (Fin ℓ) := fun t => g (x + w + t • (y - x)) (y - x)
    have hφ : LipschitzOnWith (K * ‖y - x‖₊) φ (Icc 0 1) := by
      refine LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => ?_
      calc dist (φ t) (φ t')
          ≤ K * dist (x + w + t • (y - x)) (x + w + t' • (y - x)) :=
            hf.dist_le_mul _ (hseg t ht) _ (hseg t' ht')
        _ = ↑(K * ‖y - x‖₊) * dist t t' := by
            rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.dist_eq,
              Real.norm_eq_abs, NNReal.coe_mul, coe_nnnorm]
            ring
    have hk : ContinuousOn k (Icc 0 1) :=
      (hg.comp (by fun_prop : Continuous fun t : ℝ => x + w + t • (y - x)).continuousOn
        fun t ht => hseg t ht).clm_apply continuousOn_const
    have hderiv : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo (0:ℝ) 1 → HasDerivAt φ (k t) t := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with t ht htI
      have hfd : HasFDerivAt f (g (x + w + t • (y - x))) (x + w + t • (y - x)) :=
        not_not.mp ht (hseg t (Ioo_subset_Icc_self htI))
      have hσ : HasDerivAt (fun t : ℝ => x + w + t • (y - x)) (y - x) t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y - x)).const_add (x + w)
      exact hfd.comp_hasDerivAt t hσ
    have hftc := lipschitz_ftc ℓ φ k 0 1 (K * ‖y - x‖₊) zero_le_one hφ
      hk hderiv
    have hyx : x + w + (y - x) = y + w := by abel
    simp only [φ, k, zero_smul, add_zero, one_smul, hyx] at hftc
    change f (y + w) - f (x + w) - I (x + w, y + w) = 0
    simp only [I, add_sub_add_right_eq_sub, ← hftc, sub_self]
  have hFae : F =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (min ρ₁ ρ₂))] 0 := by
    refine (ae_restrict_iff' measurableSet_ball).mpr ?_
    filter_upwards [segment_null n N₀ hN₀ x (y - x)] with w hw hwB
    exact hgood w hwB hw
  have hFc : ContinuousOn F (ball (0 : EuclideanSpace ℝ (Fin n)) (min ρ₁ ρ₂)) := by
    have hfU : ContinuousOn f U := hf.continuousOn
    have hIc : ContinuousOn I (U ×ˢ U) :=
      segment_integral_continuousOn n ℓ g U hU hUc hg
    exact ((hfU.comp (by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin n) => y + w).continuousOn hyw).sub
      (hfU.comp (by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin n) => x + w).continuousOn hxw)).sub
      (hIc.comp (by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin n) => (x + w, y + w)).continuousOn
        fun w hw => ⟨hxw w hw, hyw w hw⟩)
  have hF0 : F 0 = 0 :=
    Measure.eqOn_open_of_ae_eq hFae isOpen_ball hFc continuousOn_const (mem_ball_self hρ)
  simpa only [F, I, add_zero, sub_eq_zero] using hF0

private theorem hasFDerivAt_of_line_integral : ∀ (n ℓ : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (g : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))) (U : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)), IsOpen U → x ∈ U → ContinuousOn g U → (∀ y ∈ U, f y - f x = ∫ τ in (0:ℝ)..1, g (x + τ • (y - x)) (y - x)) → HasFDerivAt f (g x) x := by
  intro n ℓ f g U x hU hx hg hf
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨η₁, hη₁, hη₁U⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨η₂, hη₂, hη₂g⟩ := Metric.continuousAt_iff.1 (hg.continuousAt (hU.mem_nhds hx)) ε hε
  obtain ⟨η, hη, hηη₁, hηη₂⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ η₁ ∧ η ≤ η₂ :=
    ⟨min η₁ η₂, lt_min hη₁ hη₂, min_le_left _ _, min_le_right _ _⟩
  filter_upwards [ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hη] with h hh
  rw [mem_ball_zero_iff] at hh
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, dist (x + τ • h) x < η := by
    intro τ hτ
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1]
    calc τ * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg h)
      _ < η := by rwa [one_mul]
  have hsegU : MapsTo (fun τ : ℝ => x + τ • h) (Icc 0 1) U := fun τ hτ =>
    hη₁U (mem_ball.2 ((hseg τ hτ).trans_le hηη₁))
  have hfh := hf (x + h) (by simpa using hsegU ⟨zero_le_one, le_rfl⟩)
  rw [add_sub_cancel_left] at hfh
  have hint : IntervalIntegrable (fun τ : ℝ => g (x + τ • h) h) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact (hg.comp (by fun_prop) hsegU).clm_apply continuousOn_const
  have hrem : f (x + h) - f x - g x h = ∫ τ in (0:ℝ)..1, (g (x + τ • h) h - g x h) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const, hfh,
      intervalIntegral.integral_const, sub_zero, one_smul]
  have hbound : ∀ τ ∈ uIoc (0 : ℝ) 1, ‖g (x + τ • h) h - g x h‖ ≤ ε * ‖h‖ := by
    intro τ hτ
    rw [uIoc_of_le zero_le_one] at hτ
    have hgτ : dist (g (x + τ • h)) (g x) < ε :=
      hη₂g ((hseg τ (Ioc_subset_Icc_self hτ)).trans_le hηη₂)
    rw [dist_eq_norm] at hgτ
    calc ‖g (x + τ • h) h - g x h‖ = ‖(g (x + τ • h) - g x) h‖ := by
          rw [sub_apply]
      _ ≤ ‖g (x + τ • h) - g x‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hgτ.le (norm_nonneg h)
  rw [hrem]
  calc ‖∫ τ in (0:ℝ)..1, (g (x + τ • h) h - g x h)‖ ≤ ε * ‖h‖ * |(1 : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = ε * ‖h‖ := by rw [sub_zero, abs_one, mul_one]

private theorem lipschitz_hasFDerivAt_of_ae : ∀ (n ℓ : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (g : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) (K : ℝ≥0), LipschitzOnWith K f (ball c r) → ContinuousOn g (ball c r) → (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ ball c r → HasFDerivAt f (g x) x) → ∀ x ∈ ball c r, HasFDerivAt f (g x) x := by
  intro n ℓ f g c r K hf hg hae x hx
  have hrep : ∀ y ∈ ball c r, f y - f x = ∫ τ in (0:ℝ)..1, g (x + τ • (y - x)) (y - x) :=
    line_integral_rep n ℓ f g (ball c r) K isOpen_ball
      (convex_ball c r) hf hg hae x hx
  exact hasFDerivAt_of_line_integral n ℓ f g (ball c r) x isOpen_ball hx
    hg hrep

private theorem c1_holder_of_ae_fderiv : ∀ (n ℓ : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) (K : ℝ≥0) (Z : Set (EuclideanSpace ℝ (Fin n))) (M R α : ℝ), 0 ≤ M → 0 < R → 0 < α → LipschitzOnWith K f (ball c r) → Z ⊆ ball c r → volume (ball c r \ Z) = 0 → (∀ x ∈ Z, DifferentiableAt ℝ f x) → (∀ x ∈ Z, ∀ y ∈ Z, Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x - fderiv ℝ f y) (fderiv ℝ f x - fderiv ℝ f y)) ≤ M * (‖x - y‖ / R) ^ α) → ContDiffOn ℝ 1 f (ball c r) ∧ ∀ x ∈ ball c r, ∀ y ∈ ball c r, Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x - fderiv ℝ f y) (fderiv ℝ f x - fderiv ℝ f y)) ≤ M * (‖x - y‖ / R) ^ α := by
  intro n ℓ f c r K Z M R α hM hR hα hf _hZ hnull hdiff hhol
  have hdense : ball c r ⊆ closure Z :=
    sdiff_eq_empty.mp <| (isOpen_ball.sdiff isClosed_closure).eq_empty_of_measure_zero <|
      measure_mono_null (sdiff_subset_sdiff_right subset_closure) hnull
  obtain ⟨g, hg, hgZ, hgB⟩ := holder_extension n n ℓ (fderiv ℝ f)
    (ball c r) Z M R α hM hR hα hdense hhol
  have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ ball c r → HasFDerivAt f (g x) x := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx hxB
    have hxZ : x ∈ Z := not_not.mp fun h => hx ⟨hxB, h⟩
    exact hgZ x hxZ ▸ (hdiff x hxZ).hasFDerivAt
  have hfd := lipschitz_hasFDerivAt_of_ae n ℓ f g c r K hf hg hae
  have hfg : EqOn (fderiv ℝ f) g (ball c r) := fun x hx => (hfd x hx).fderiv
  refine ⟨?_, fun x hx y hy => hfg hx ▸ hfg hy ▸ hgB x hx y hy⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  exact ⟨fun x hx => (hfd x hx).differentiableAt.differentiableWithinAt,
    fun h => absurd h WithTop.coe_ne_top, contDiffOn_zero.mpr (hg.congr hfg)⟩

private theorem map_span_graph {n ℓ : ℕ}
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) :
    (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) =>
      (EuclideanSpace.finAddEquivProd.symm (v, A v) : EuclideanSpace ℝ (Fin (n + ℓ))))).map
        q.toLinearEquiv.toLinearMap =
      Submodule.span ℝ (Set.range fun v => q (EuclideanSpace.finAddEquivProd.symm (v, A v))) := by
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

theorem exists_starProjection_graph_bilipschitz (n ℓ : ℕ) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ L₀ ≤ 1 / 4 ∧
      (∀ (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
        (A B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)),
        Real.sqrt (A.hilbertSchmidtInner A) ≤ L₀ → Real.sqrt (B.hilbertSchmidtInner B) ≤ L₀ →
          (A - B).hilbertSchmidtInner (A - B) ≤
            ((Submodule.span ℝ (Set.range fun v =>
                q (EuclideanSpace.finAddEquivProd.symm (v, A v)))).starProjection -
              (Submodule.span ℝ (Set.range fun v =>
                q (EuclideanSpace.finAddEquivProd.symm (v, B v)))).starProjection).hilbertSchmidtInner
              ((Submodule.span ℝ (Set.range fun v =>
                q (EuclideanSpace.finAddEquivProd.symm (v, A v)))).starProjection -
              (Submodule.span ℝ (Set.range fun v =>
                q (EuclideanSpace.finAddEquivProd.symm (v, B v)))).starProjection) ∧
          ((Submodule.span ℝ (Set.range fun v =>
                q (EuclideanSpace.finAddEquivProd.symm (v, A v)))).starProjection -
              (Submodule.span ℝ (Set.range fun v =>
                q (EuclideanSpace.finAddEquivProd.symm (v, B v)))).starProjection).hilbertSchmidtInner
              ((Submodule.span ℝ (Set.range fun v =>
                q (EuclideanSpace.finAddEquivProd.symm (v, A v)))).starProjection -
              (Submodule.span ℝ (Set.range fun v =>
                q (EuclideanSpace.finAddEquivProd.symm (v, B v)))).starProjection) ≤
            3 * (A - B).hilbertSchmidtInner (A - B)) ∧
      ∀ (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
        (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)),
        Real.sqrt (A.hilbertSchmidtInner A) ≤ L₀ →
          A.hilbertSchmidtInner A ≤
            ((Submodule.span ℝ (Set.range fun v =>
                q (EuclideanSpace.finAddEquivProd.symm (v, A v)))).starProjection -
              (rotatedPlane q).starProjection).hilbertSchmidtInner
              ((Submodule.span ℝ (Set.range fun v =>
                q (EuclideanSpace.finAddEquivProd.symm (v, A v)))).starProjection -
              (rotatedPlane q).starProjection) := by
  obtain ⟨L₀, hL₀, hL₀le, h1, h2, -, -, -, -⟩ := graph_plane_algebra n ℓ
  refine ⟨L₀, hL₀, hL₀le, fun q A B hA hB => ?_, fun q A hA => ?_⟩
  · simpa only [map_span_graph] using h1 q A B hA hB
  · simpa only [map_span_graph] using h2 q A hA

theorem norm_sub_le_two_mul_norm_sub_starProjection_graph {n ℓ : ℕ}
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)} (hA : ‖A‖ ≤ 1)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin ℓ)) :
    ‖y - A x‖ ≤ 2 * ‖q (EuclideanSpace.finAddEquivProd.symm (x, y)) -
      (Submodule.span ℝ (Set.range fun v =>
        q (EuclideanSpace.finAddEquivProd.symm (v, A v)))).starProjection
          (q (EuclideanSpace.finAddEquivProd.symm (x, y)))‖ := by
  simpa only [map_span_graph] using graph_normal_bound n ℓ q A x y hA

theorem continuous_starProjection_graph {n ℓ : ℕ}
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) :
    Continuous fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) =>
      (Submodule.span ℝ (Set.range fun v =>
        q (EuclideanSpace.finAddEquivProd.symm (v, A v)))).starProjection := by
  obtain ⟨-, -, -, -, -, -, -, -, h6⟩ := graph_plane_algebra n ℓ
  simpa only [map_span_graph] using h6 q

theorem lipschitzOnWith_graph_map {n ℓ : ℕ}
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)} {D : Set (EuclideanSpace ℝ (Fin n))}
    {L : ℝ≥0} (hf : LipschitzOnWith L f D) :
    LipschitzOnWith (NNReal.sqrt (1 + L ^ 2))
      (fun x => q (EuclideanSpace.finAddEquivProd.symm (x, f x))) D := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [LinearIsometryEquiv.dist_map, dist_eq_norm, dist_eq_norm, Real.coe_sqrt, NNReal.coe_add,
    NNReal.coe_one, NNReal.coe_pow]
  have hfxy : ‖f x - f y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hf.norm_sub_le hx hy) 2
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [← map_sub, Prod.mk_sub_mk, norm_sq_finAddEquivProd_symm, mul_pow,
    Real.sq_sqrt (by positivity)]
  rw [mul_pow] at hfxy
  linarith

private theorem gram_symm_psd_trace : ∀ (n ℓ : ℕ) (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)), Matrix.IsSymm (Matrix.of fun a b : Fin n => inner ℝ (D (EuclideanSpace.single a (1 : ℝ))) (D (EuclideanSpace.single b (1 : ℝ)))) ∧ (∀ x : Fin n → ℝ, 0 ≤ dotProduct x (Matrix.mulVec (Matrix.of fun a b : Fin n => inner ℝ (D (EuclideanSpace.single a (1 : ℝ))) (D (EuclideanSpace.single b (1 : ℝ)))) x)) ∧ Matrix.trace (Matrix.of fun a b : Fin n => inner ℝ (D (EuclideanSpace.single a (1 : ℝ))) (D (EuclideanSpace.single b (1 : ℝ)))) = ContinuousLinearMap.hilbertSchmidtInner D D := by
  intro n ℓ D
  refine ⟨?_, fun x => ?_, ?_⟩
  · refine Matrix.IsSymm.ext fun a b => ?_
    simp only [Matrix.of_apply]
    exact real_inner_comm _ _
  · have h : dotProduct x (Matrix.mulVec (Matrix.of fun a b : Fin n =>
        inner ℝ (D (EuclideanSpace.single a (1 : ℝ))) (D (EuclideanSpace.single b (1 : ℝ)))) x) =
        inner ℝ (∑ a, x a • D (EuclideanSpace.single a (1 : ℝ)))
          (∑ b, x b • D (EuclideanSpace.single b (1 : ℝ))) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, sum_inner, inner_sum,
        real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [real_inner_comm (D (EuclideanSpace.single a (1 : ℝ)))]
      ring
    rw [h]
    exact real_inner_self_nonneg
  · simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, real_inner_self_eq_norm_sq,
      hilbertSchmidtInner_self_eq_sum_single]

private theorem det_one_add_bounds : ∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℝ), Matrix.IsSymm G → (∀ x : Fin n → ℝ, 0 ≤ dotProduct x (Matrix.mulVec G x)) → 1 ≤ Matrix.det ((1 : Matrix (Fin n) (Fin n) ℝ) + G) ∧ Matrix.det ((1 : Matrix (Fin n) (Fin n) ℝ) + G) ≤ Real.exp (Matrix.trace G) := by
  have key : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ), (∀ i j, A j i = A i j) →
      (∀ x : Fin m → ℝ, dotProduct x x ≤ dotProduct x (Matrix.mulVec A x)) →
      1 ≤ A.det ∧ A.det ≤ Real.exp (A.trace - m) := by
    intro m
    induction m with
    | zero =>
      intro A _ _
      simp [Matrix.det_fin_zero, Matrix.trace]
    | succ m ih =>
      intro A hA hq
      have ha : 1 ≤ A 0 0 := by
        have h := hq (Pi.single 0 1)
        simpa using h
      have ha0 : A 0 0 ≠ 0 := (by linarith : (0 : ℝ) < A 0 0).ne'
      obtain ⟨S, hS⟩ : ∃ S : Matrix (Fin m) (Fin m) ℝ,
          S = Matrix.of fun i j => A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ := ⟨_, rfl⟩
      have hSs : ∀ i j, S j i = S i j := by
        intro i j
        rw [hS, Matrix.of_apply, Matrix.of_apply, hA i.succ j.succ, hA 0 i.succ, hA 0 j.succ]
        ring
      have hSq : ∀ x : Fin m → ℝ, dotProduct x x ≤ dotProduct x (Matrix.mulVec S x) := by
        intro x
        obtain ⟨b, hb⟩ : ∃ b : ℝ, b = ∑ j : Fin m, A 0 j.succ * x j := ⟨_, rfl⟩
        obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑ i : Fin m, x i * ∑ j : Fin m, A i.succ j.succ * x j :=
          ⟨_, rfl⟩
        have hrow : ∀ i : Fin m,
            Matrix.mulVec S x i = ∑ j, A i.succ j.succ * x j - A 0 i.succ / A 0 0 * b := by
          intro i
          simp only [Matrix.mulVec, dotProduct, hS, Matrix.of_apply]
          rw [hb, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hA 0 i.succ]
          ring
        have eS : dotProduct x (Matrix.mulVec S x) = Q - b * b / A 0 0 := by
          calc dotProduct x (Matrix.mulVec S x)
              = ∑ i, (x i * ∑ j, A i.succ j.succ * x j - A 0 i.succ * x i * (b / A 0 0)) := by
                simp only [dotProduct]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [hrow i]
                ring
            _ = Q - b * b / A 0 0 := by
                rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hQ, ← hb]
                ring
        have eA : ∀ t : ℝ, dotProduct (Fin.cons t x : Fin (m + 1) → ℝ)
            (Matrix.mulVec A (Fin.cons t x)) = A 0 0 * t * t + 2 * t * b + Q := by
          intro t
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          have h1 : ∑ i : Fin m, x i * (A i.succ 0 * t + ∑ j, A i.succ j.succ * x j) =
              t * b + Q := by
            rw [hb, hQ, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hA 0 i.succ]
            ring
          rw [h1, ← hb]
          ring
        have eI : ∀ t : ℝ, dotProduct (Fin.cons t x : Fin (m + 1) → ℝ) (Fin.cons t x) =
            t * t + dotProduct x x := by
          intro t
          simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        have h := hq (Fin.cons (-b / A 0 0) x)
        rw [eA, eI] at h
        rw [eS]
        have e : A 0 0 * (-b / A 0 0) * (-b / A 0 0) + 2 * (-b / A 0 0) * b + Q =
            Q - b * b / A 0 0 := by
          field_simp
          ring
        nlinarith [mul_self_nonneg (-b / A 0 0)]
      have hdet : A.det = A 0 0 * S.det := by
        obtain ⟨c, hc⟩ : ∃ c : Fin (m + 1) → ℝ,
            c = Fin.cons 0 (fun i : Fin m => A i.succ 0 / A 0 0) := ⟨_, rfl⟩
        obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
            E = Matrix.of fun i j => A i j - c i * A 0 j := ⟨_, rfl⟩
        have hc0 : c 0 = 0 := by rw [hc]; rfl
        have hE0 : ∀ j, E 0 j = A 0 j := by
          intro j
          rw [hE, Matrix.of_apply, hc0]
          ring
        have hAE : A.det = E.det :=
          Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 hc0 fun i j => by
            rw [hE0, hE, Matrix.of_apply]
            ring
        have hcol : ∀ i : Fin m, E i.succ 0 = 0 := by
          intro i
          rw [hE, Matrix.of_apply, hc, Fin.cons_succ, div_mul_cancel₀ _ ha0, sub_self]
        have hsub : E.submatrix Fin.succ Fin.succ = S := by
          ext i j
          simp only [Matrix.submatrix_apply, hE, hS, Matrix.of_apply, hc, Fin.cons_succ]
        rw [hAE, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
        simp only [hcol, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero,
          pow_zero, one_mul, Fin.succAbove_zero, hE0, hsub]
      have htr : A.trace = A 0 0 + S.trace + ∑ i : Fin m, A 0 i.succ ^ 2 / A 0 0 := by
        simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, hS, Matrix.of_apply]
        rw [Finset.sum_sub_distrib]
        have e : ∀ i : Fin m, A i.succ 0 / A 0 0 * A 0 i.succ = A 0 i.succ ^ 2 / A 0 0 := by
          intro i
          rw [hA 0 i.succ]
          ring
        simp only [e]
        ring
      obtain ⟨h1, h2⟩ := ih S hSs hSq
      have hsum : 0 ≤ ∑ i : Fin m, A 0 i.succ ^ 2 / A 0 0 :=
        Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (by linarith)
      have hexp : A 0 0 ≤ Real.exp (A 0 0 - 1) := by
        have := Real.add_one_le_exp (A 0 0 - 1)
        linarith
      refine ⟨?_, ?_⟩
      · rw [hdet]
        nlinarith
      · rw [hdet]
        calc A 0 0 * S.det ≤ Real.exp (A 0 0 - 1) * Real.exp (S.trace - m) :=
              mul_le_mul hexp h2 (by linarith) (Real.exp_pos _).le
          _ = Real.exp (A 0 0 - 1 + (S.trace - m)) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (A.trace - ↑(m + 1)) := by
              apply Real.exp_le_exp.mpr
              rw [htr]
              push_cast
              linarith
  intro n G hG hpos
  have hsymm : ∀ i j, ((1 : Matrix (Fin n) (Fin n) ℝ) + G) j i =
      ((1 : Matrix (Fin n) (Fin n) ℝ) + G) i j :=
    (Matrix.isSymm_one.add hG).apply
  have hquad : ∀ x : Fin n → ℝ,
      dotProduct x x ≤ dotProduct x (Matrix.mulVec ((1 : Matrix (Fin n) (Fin n) ℝ) + G) x) := by
    intro x
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
    linarith [hpos x]
  obtain ⟨h1, h2⟩ := key n _ hsymm hquad
  refine ⟨h1, h2.trans_eq ?_⟩
  rw [Matrix.trace_add, Matrix.trace_one, Fintype.card_fin]
  congr 1
  ring

private theorem exp_half_le : ∀ (s T : ℝ), 0 ≤ s → s ≤ T → Real.exp (s / 2) ≤ 1 + Real.exp (T / 2) / 2 * s := by
  intro s T hs hsT
  have h1 : 1 - s / 2 ≤ Real.exp (-(s / 2)) := by
    linarith [Real.add_one_le_exp (-(s / 2))]
  have h2 : (1 - s / 2) * Real.exp (s / 2) ≤ 1 := by
    calc (1 - s / 2) * Real.exp (s / 2) ≤ Real.exp (-(s / 2)) * Real.exp (s / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h4 : s / 2 * Real.exp (s / 2) ≤ s / 2 * Real.exp (T / 2) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by linarith)
  linarith

theorem one_le_sqrt_det_one_add_gram {n ℓ : ℕ}
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) :
    1 ≤ Real.sqrt (Matrix.det ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.of fun a b : Fin n =>
      inner ℝ (D (EuclideanSpace.single a (1 : ℝ))) (D (EuclideanSpace.single b (1 : ℝ))))) := by
  obtain ⟨hsymm, hpsd, -⟩ := gram_symm_psd_trace n ℓ D
  exact Real.one_le_sqrt.2 (det_one_add_bounds n _ hsymm hpsd).1

theorem sqrt_det_one_add_gram_le {n ℓ : ℕ}
    {D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)} (hD : ‖D‖ ≤ 1) :
    Real.sqrt (Matrix.det ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.of fun a b : Fin n =>
      inner ℝ (D (EuclideanSpace.single a (1 : ℝ))) (D (EuclideanSpace.single b (1 : ℝ))))) ≤
      1 + Real.exp ((n : ℝ) / 2) / 2 * D.hilbertSchmidtInner D := by
  obtain ⟨hsymm, hpsd, htr⟩ := gram_symm_psd_trace n ℓ D
  have hdet_le := (det_one_add_bounds n _ hsymm hpsd).2
  rw [htr] at hdet_le
  have hle := ContinuousLinearMap.hilbertSchmidtInner_self_le_finrank_mul_norm_sq D
  rw [finrank_euclideanSpace_fin] at hle
  have hn : D.hilbertSchmidtInner D ≤ n :=
    hle.trans (mul_le_of_le_one_right (Nat.cast_nonneg n) (pow_le_one₀ (norm_nonneg D) hD))
  calc Real.sqrt _ ≤ Real.sqrt (Real.exp (D.hilbertSchmidtInner D)) := Real.sqrt_le_sqrt hdet_le
    _ = Real.exp (D.hilbertSchmidtInner D / 2) := (Real.exp_half _).symm
    _ ≤ 1 + Real.exp ((n : ℝ) / 2) / 2 * D.hilbertSchmidtInner D :=
        exp_half_le _ _ (hilbertSchmidtInner_self_nonneg D) hn

theorem ae_toSubmodule_eq_span_graph_of_lipschitzOnWith {n ℓ : ℕ} {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {V : Varifold n U} {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ} (hVM : V.isVarifoldOf M θ)
    {P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hPt : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M),
      Rectifiable.HasWeightedApproximateTangentSpaceAt n M θ x (P x).toSubmodule)
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)} {R : ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (closedBall 0 R)) :
    ∀ᵐ x ∂V.weight, ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R,
      x = q (EuclideanSpace.finAddEquivProd.symm (x', f x')) →
        (P x).toSubmodule = Submodule.span ℝ (Set.range fun v =>
          q (EuclideanSpace.finAddEquivProd.symm (v, fderiv ℝ f x' v))) := by
  have hgt := Varifold.ae_hasWeightedApproximateTangentSpaceAt_of_lipschitzOnWith_graph
    V.isOpen_domain hVM.2.1 q hf
  refine hVM.ae_of_ae_restrict ?_
  filter_upwards [hPt, hgt, ae_restrict_mem₀ hVM.2.1.2.1] with y hy1 hy2 hyM x' hx' hyx'
  exact Rectifiable.HasWeightedApproximateTangentSpaceAt.unique (hVM.2.1.2.2.1 y hyM).ne' hy1
    (hy2 x' hx' hyx')

theorem euclideanHausdorffMeasure_supportInDomain_inter_diff_eq_zero {n ℓ : ℕ} {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {V : Varifold n U} {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ} (hVM : V.isVarifoldOf M θ)
    {W : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} (hWo : IsOpen W) (hWfin : V.weight W < ⊤)
    (hlow : ∀ y ∈ V.supportInDomain ∩ W, ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (c * s ^ n) ≤ V.weight (closedBall y s)) :
    (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) ((V.supportInDomain ∩ W) \ M) = 0 := by
  obtain ⟨S, hSM, hSm, hSae⟩ := hVM.2.1.2.1.exists_measurable_subset_ae_eq
  have hrestr : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M =
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict S :=
    Measure.restrict_congr_set hSae.symm
  have hwSc : V.weight Sᶜ = 0 := by
    rw [hVM.weight_eq, hrestr, withDensity_apply _ hSm.compl, Measure.restrict_restrict hSm.compl,
      compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  have : IsFiniteMeasure (V.weight.restrict W) := isFiniteMeasure_restrict.2 hWfin.ne
  have hdens := Varifold.ae_tendsto_density_compl_zero n ℓ (V.weight.restrict W) S inferInstance hSm
  have hnull : ∀ᵐ y ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))),
      y ∈ V.supportInDomain ∩ W → y ∈ S := by
    filter_upwards [hdens] with y hy hyW
    by_contra hyS
    obtain ⟨c, hc, hev⟩ := hlow y hyW
    have hloc : ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall y r ⊆ W :=
      nhdsWithin_le_nhds (eventually_closedBall_subset (hWo.mem_nhds hyW.2))
    have hev2 : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        c ≤ (V.weight.restrict W).real (S ∩ closedBall y s) / s ^ n := by
      filter_upwards [hev, hloc, self_mem_nhdsWithin] with s hs1 hs2 hs3
      have heq : (V.weight.restrict W) (S ∩ closedBall y s) = V.weight (closedBall y s) := by
        rw [Measure.restrict_apply (hSm.inter measurableSet_closedBall), inter_assoc,
          inter_eq_left.2 hs2, inter_comm]
        exact measure_inter_conull hwSc
      have hfin : V.weight (closedBall y s) ≠ ⊤ :=
        ne_top_of_le_ne_top hWfin.ne (measure_mono hs2)
      rw [measureReal_def, heq, le_div_iff₀ (pow_pos hs3 n)]
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 hs1
    have := ge_of_tendsto (hy hyS) hev2
    linarith
  refine measure_mono_null (t := (V.supportInDomain ∩ W) \ S)
    (fun y hy => ⟨hy.1, fun h => hy.2 (hSM h)⟩) ?_
  exact measure_eq_zero_iff_ae_notMem.2 (hnull.mono fun y hy h => h.2 (hy h.1))

theorem lintegral_graph_le_lintegral_toMeasure {n ℓ : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : (n : ℝ) < p)
    {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {V : Varifold n U}
    {H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))} {δ ρ : ℝ}
    (hV : V.allardHypotheses H p δ ρ)
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)} {R : ℝ} (hRρ : R ≤ ρ)
    (hf0 : f 0 = 0) (hf : LipschitzOnWith 1 f (closedBall 0 R))
    (hgraph : V.supportInDomain ∩ closedBall 0 R =
      q '' graphOver f (closedBall 0 R) ∩ closedBall 0 R)
    (Φ : EuclideanSpace ℝ (Fin (n + ℓ)) →
      (EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) → ℝ≥0∞)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hAR : A ⊆ ball 0 (R / 2)) :
    ∫⁻ x in A, Φ (q (EuclideanSpace.finAddEquivProd.symm (x, f x)))
        (Submodule.span ℝ (Set.range fun v =>
          q (EuclideanSpace.finAddEquivProd.symm (v, fderiv ℝ f x v)))).starProjection ≤
      ∫⁻ z in (q '' graphOver f A) ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))),
        Φ z.1 z.2.starProjection ∂V.toMeasure := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hR : 0 < R := by
    have := mem_ball_zero_iff.mp (hAR hx₀)
    linarith [norm_nonneg x₀]
  have hV' := hV
  obtain ⟨-, -, ⟨M, θ, hVM, hθ1⟩, -, -, -, -⟩ := hV'
  have hAR' : A ⊆ closedBall 0 R := fun x hx =>
    ball_subset_closedBall (ball_subset_ball (by linarith) (hAR hx))
  set F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + ℓ)) :=
    fun x => q (EuclideanSpace.finAddEquivProd.symm (x, f x)) with hFdef
  obtain ⟨-, hnormF⟩ := graph_map_sqrt_two n ℓ q f (closedBall 0 R) hf
  have hsqrt2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' two_pos]
    norm_num
  have hFn : ∀ x ∈ A, ‖F x‖ < R := by
    intro x hx
    have h1 := hnormF hf0 (mem_closedBall_self hR.le) x (hAR' hx)
    have h2 : ‖x‖ < R / 2 := mem_ball_zero_iff.mp (hAR hx)
    have h3 := mul_le_mul_of_nonneg_right hsqrt2.le (norm_nonneg x)
    linarith
  have hFspt : ∀ x ∈ A, F x ∈ V.supportInDomain := by
    intro x hx
    have hmem : F x ∈ q '' graphOver f (closedBall 0 R) ∩ closedBall 0 R :=
      ⟨⟨_, ⟨x, hAR' hx, rfl⟩, rfl⟩, mem_closedBall_zero_iff.mpr (hFn x hx).le⟩
    rw [← hgraph] at hmem
    exact hmem.1
  have hFc : ContinuousOn F (closedBall 0 R) :=
    q.continuous.comp_continuousOn (EuclideanSpace.finAddEquivProd.symm.continuous.comp_continuousOn
      (continuousOn_id.prodMk hf.continuousOn))
  have hFinj : Function.Injective F := by
    intro x y hxy
    have := congrArg (fun z => (EuclideanSpace.finAddEquivProd (q.symm z)).1) hxy
    simpa [F] using this
  have hFA_eq : q '' graphOver f A = F '' A := by
    rw [graphOver, image_image]
  have hFAm : MeasurableSet (q '' graphOver f A) := by
    rw [hFA_eq]
    exact hA.image_of_continuousOn_injOn (hFc.mono hAR') hFinj.injOn
  have hBRfin : V.weight (ball 0 R) < ⊤ :=
    lt_of_le_of_lt (measure_mono ball_subset_closedBall)
      (lt_top_iff_ne_top.2 (V.weight_finite_on_compact _ (isCompact_closedBall 0 R)
        ((closedBall_subset_closedBall hRρ).trans hV.2.2.2.2.1)))
  have hcar := euclideanHausdorffMeasure_supportInDomain_inter_diff_eq_zero hVM isOpen_ball hBRfin
    fun y hy => ⟨(1 - 1 / 2) * Geometry.Riemannian.VolumeComparison.euclideanUnitBallVolume n,
      mul_pos (by norm_num) (Geometry.Riemannian.VolumeComparison.euclideanUnitBallVolume_pos n), by
        have h := eventually_le_weight_closedBall_of_allardHypotheses hn hp hV
          ⟨hy.1, ball_subset_ball hRρ hy.2⟩ (ε := 1 / 2) (by norm_num)
        filter_upwards [h] with s hs
        rwa [mul_assoc]⟩
  have hFAsub : q '' graphOver f A ⊆ V.supportInDomain ∩ ball 0 R := by
    rw [hFA_eq]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hFspt x hx, mem_ball_zero_iff.mpr (hFn x hx)⟩
  have hle : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (q '' graphOver f A) ≤
      V.weight.restrict (q '' graphOver f A) := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs, hVM.weight_eq,
      withDensity_apply _ (hs.inter hFAm)]
    calc (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (s ∩ q '' graphOver f A)
        ≤ (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (s ∩ q '' graphOver f A ∩ M) +
          (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
            ((V.supportInDomain ∩ ball 0 R) \ M) :=
          (measure_mono fun y hy => by
            by_cases hyM : y ∈ M
            · exact Or.inl ⟨hy, hyM⟩
            · exact Or.inr ⟨hFAsub hy.2, hyM⟩).trans (measure_union_le _ _)
      _ = ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M)
            (s ∩ q '' graphOver f A) := by
          rw [hcar, add_zero, Measure.restrict_apply (hs.inter hFAm)]
      _ = ∫⁻ _ in s ∩ q '' graphOver f A, 1
            ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M) :=
          (setLIntegral_one _).symm
      _ ≤ ∫⁻ x in s ∩ q '' graphOver f A, ENNReal.ofReal (θ x)
            ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M) :=
          lintegral_mono_ae ((ae_restrict_of_ae hθ1).mono fun x hx =>
            ENNReal.one_le_ofReal.2 hx)
  obtain ⟨P, hPm, hPt, hVP⟩ := hVM.exists_aemeasurable_toMeasure_eq_map
  have htan := ae_toSubmodule_eq_span_graph_of_lipschitzOnWith hVM hPt q hf
  set g : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ≥0∞ := fun y =>
    Φ y (Submodule.span ℝ (Set.range fun v => q (EuclideanSpace.finAddEquivProd.symm
      (v, fderiv ℝ f (EuclideanSpace.finAddEquivProd (q.symm y)).1 v)))).starProjection with hg
  have hgF : ∀ x, g (F x) = Φ (F x) (Submodule.span ℝ (Set.range fun v =>
      q (EuclideanSpace.finAddEquivProd.symm (v, fderiv ℝ f x v)))).starProjection := fun x => by
    simp [g, F]
  calc ∫⁻ x in A, Φ (F x) (Submodule.span ℝ (Set.range fun v =>
          q (EuclideanSpace.finAddEquivProd.symm (v, fderiv ℝ f x v)))).starProjection
      ≤ ∫⁻ x in A, ENNReal.ofReal (Real.sqrt (Matrix.det ((1 : Matrix (Fin n) (Fin n) ℝ) +
          Matrix.of fun a b : Fin n => inner ℝ (fderiv ℝ f x (EuclideanSpace.single a (1 : ℝ)))
            (fderiv ℝ f x (EuclideanSpace.single b (1 : ℝ)))))) * g (F x) := by
        refine lintegral_mono fun x => ?_
        rw [hgF]
        exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2
          (one_le_sqrt_det_one_add_gram (fderiv ℝ f x)))
    _ = ∫⁻ y in q '' graphOver f A, g y ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) :=
        (lintegral_image_graphOver_eq hn q hf hA hAR' g).symm
    _ ≤ ∫⁻ y in q '' graphOver f A, g y ∂V.weight := lintegral_mono' hle le_rfl
    _ = ∫⁻ y in q '' graphOver f A, Φ y (P y).starProjection ∂V.weight := by
        refine setLIntegral_congr_fun_ae hFAm ?_
        filter_upwards [htan] with y hy hyA
        rw [hFA_eq] at hyA
        obtain ⟨x, hx, rfl⟩ := hyA
        rw [hgF, Grassmannian.starProjection]
        simp only [hy x (ball_subset_ball (by linarith) (hAR hx)) rfl]
    _ = ∫⁻ z in (q '' graphOver f A) ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))),
          Φ z.1 z.2.starProjection ∂V.toMeasure :=
        (setLIntegral_toMeasure_eq_of_eq_map hPm hVP (fun z => Φ z.1 z.2.starProjection) _).symm

private theorem campanato_from_tilt {n ℓ : ℕ} {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (V : Varifold n U) (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ))
    (S : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))
    {R A e : ℝ} (hR : 0 < R) (hf0 : f 0 = 0) (hlip : LipschitzOnWith 1 f (closedBall 0 R))
    (hspt : V.supportInDomain ∩ closedBall 0 R = q '' graphOver f (closedBall 0 R) ∩ closedBall 0 R)
    (hcomp : ∀ (Φ : EuclideanSpace ℝ (Fin (n + ℓ)) →
        (EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) → ℝ≥0∞)
      (D : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet D → D ⊆ ball 0 (R / 2) →
      ∫⁻ x in D, Φ (q (EuclideanSpace.finAddEquivProd.symm (x, f x)))
          (Submodule.span ℝ (Set.range fun v =>
            q (EuclideanSpace.finAddEquivProd.symm (v, fderiv ℝ f x v)))).starProjection ≤
        ∫⁻ z in (q '' graphOver f D) ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))),
          Φ z.1 z.2.starProjection ∂V.toMeasure)
    (htilt : ∀ ζ ∈ V.supportInDomain ∩ closedBall 0 (R / 2), ∀ s : ℝ, 0 < s → s ≤ R / 2 →
      V.tiltExcess ζ s (S ζ) ≤ ENNReal.ofReal (A * (s / R) ^ e))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (R / 4))
    {s : ℝ} (hs : 0 < s) (hsR : s ≤ R / 4) :
    ∫⁻ x in closedBall z (s / 2), ENNReal.ofReal
        (((Submodule.span ℝ (Set.range fun v =>
            q (EuclideanSpace.finAddEquivProd.symm (v, fderiv ℝ f x v)))).starProjection -
          (S (q (EuclideanSpace.finAddEquivProd.symm (z, f z)))).starProjection).hilbertSchmidtInner
          ((Submodule.span ℝ (Set.range fun v =>
            q (EuclideanSpace.finAddEquivProd.symm (v, fderiv ℝ f x v)))).starProjection -
          (S (q (EuclideanSpace.finAddEquivProd.symm (z, f z)))).starProjection)) ≤
      ENNReal.ofReal (A * s ^ n * (s / R) ^ e) := by
  set ζ : EuclideanSpace ℝ (Fin (n + ℓ)) := q (EuclideanSpace.finAddEquivProd.symm (z, f z))
  obtain ⟨hlipF, hnormF⟩ := graph_map_sqrt_two n ℓ q f (closedBall 0 R) hlip
  have h2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hzn : ‖z‖ ≤ R / 4 := mem_closedBall_zero_iff.mp hz
  have hzR : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := mem_closedBall_zero_iff.mpr (by linarith)
  have hζn : ‖ζ‖ ≤ R / 2 :=
    calc ‖ζ‖ ≤ Real.sqrt 2 * ‖z‖ := hnormF hf0 (mem_closedBall_self hR.le) z hzR
      _ ≤ 2 * (R / 4) := mul_le_mul h2 hzn (norm_nonneg z) (by norm_num)
      _ = R / 2 := by ring
  have hζspt : ζ ∈ V.supportInDomain ∩ closedBall 0 (R / 2) := by
    have hmem : ζ ∈ q '' graphOver f (closedBall 0 R) ∩ closedBall 0 R :=
      ⟨Set.mem_image_of_mem q (Set.mem_image_of_mem
        (fun x => EuclideanSpace.finAddEquivProd.symm (x, f x)) hzR),
        mem_closedBall_zero_iff.mpr (by linarith)⟩
    rw [← hspt] at hmem
    exact ⟨hmem.1, mem_closedBall_zero_iff.mpr hζn⟩
  have hDball : closedBall z (s / 2) ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (R / 2) :=
    closedBall_subset_ball' (by rw [dist_zero_right]; linarith)
  have hDR : closedBall z (s / 2) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
    closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
  have hFB : ∀ x ∈ closedBall z (s / 2),
      q (EuclideanSpace.finAddEquivProd.symm (x, f x)) ∈ closedBall ζ s := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm]
    have hxz : ‖x - z‖ ≤ s / 2 := by rw [← dist_eq_norm]; exact hx
    calc ‖q (EuclideanSpace.finAddEquivProd.symm (x, f x)) - ζ‖ ≤ Real.sqrt 2 * ‖x - z‖ :=
          hlipF x (hDR hx) z hzR
      _ ≤ 2 * (s / 2) := mul_le_mul h2 hxz (norm_nonneg _) (by norm_num)
      _ = s := by ring
  have hBbound : ∫⁻ w in closedBall ζ s ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))),
      ENNReal.ofReal ((w.2.starProjection - (S ζ).starProjection).hilbertSchmidtInner
        (w.2.starProjection - (S ζ).starProjection)) ∂V.toMeasure ≤
      ENNReal.ofReal (A * s ^ n * (s / R) ^ e) := by
    have h0 : ENNReal.ofReal s ^ n ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 hs).ne'
    have htop : ENNReal.ofReal s ^ n ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have ht := htilt ζ hζspt s hs (by linarith)
    rw [Varifold.tiltExcess] at ht
    calc _ = ENNReal.ofReal s ^ n * ((ENNReal.ofReal s ^ n)⁻¹ *
          ∫⁻ w in closedBall ζ s ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))),
            ENNReal.ofReal ((w.2.starProjection - (S ζ).starProjection).hilbertSchmidtInner
              (w.2.starProjection - (S ζ).starProjection)) ∂V.toMeasure) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel h0 htop, one_mul]
      _ ≤ ENNReal.ofReal s ^ n * ENNReal.ofReal (A * (s / R) ^ e) := by gcongr
      _ = ENNReal.ofReal (A * s ^ n * (s / R) ^ e) := by
          rw [← ENNReal.ofReal_pow hs.le, ← ENNReal.ofReal_mul (pow_nonneg hs.le n)]
          ring_nf
  set Φ : EuclideanSpace ℝ (Fin (n + ℓ)) →
      (EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) → ℝ≥0∞ :=
    fun w T => (closedBall ζ s).indicator
      (fun _ => ENNReal.ofReal ((T - (S ζ).starProjection).hilbertSchmidtInner
        (T - (S ζ).starProjection))) w with hΦ
  have hcmp := hcomp Φ (closedBall z (s / 2)) measurableSet_closedBall hDball
  refine le_trans (le_of_eq ?_) (hcmp.trans ((setLIntegral_le_lintegral _ _).trans
    (le_trans (le_of_eq ?_) hBbound)))
  · exact setLIntegral_congr_fun measurableSet_closedBall fun x hx => by
      simp only [Φ, Set.indicator_of_mem (hFB x hx)]
  · rw [← lintegral_indicator (measurableSet_closedBall.prod MeasurableSet.univ)]
    refine lintegral_congr fun w => ?_
    by_cases hw : w.1 ∈ closedBall ζ s
    · rw [Set.indicator_of_mem (mk_mem_prod hw (mem_univ w.2))]
      simp only [Φ, Set.indicator_of_mem hw]
    · rw [Set.indicator_of_notMem (fun h => hw h.1)]
      simp only [Φ, Set.indicator_of_notMem hw]

theorem graph_c1_holder_of_tiltExcess_decay {n ℓ : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : (n : ℝ) < p) :
    ∃ L C : ℝ, 0 < L ∧ L ≤ 1 / 4 ∧ 0 ≤ C ∧
      ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U)
        (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (δ ρ : ℝ),
        V.allardHypotheses H p δ ρ →
        ∀ (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
          (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (R : ℝ), 0 < R → R ≤ ρ →
          f 0 = 0 → LipschitzOnWith (Real.toNNReal L) f (closedBall 0 R) →
          V.supportInDomain ∩ closedBall 0 R = q '' graphOver f (closedBall 0 R) ∩ closedBall 0 R →
          ∀ (S : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))
            (A : ℝ), 0 ≤ A →
            (∀ ζ ∈ V.supportInDomain ∩ closedBall 0 (R / 2), ∀ s : ℝ, 0 < s → s ≤ R / 2 →
              V.tiltExcess ζ s (S ζ) ≤ ENNReal.ofReal (A * (s / R) ^ (2 * (1 - n / p)))) →
            ContDiffOn ℝ 1 f (ball 0 (R / 16)) ∧
              (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R / 16),
                ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R / 16),
                  Real.sqrt ((fderiv ℝ f x - fderiv ℝ f y).hilbertSchmidtInner
                    (fderiv ℝ f x - fderiv ℝ f y)) ≤ C * Real.sqrt A * (‖x - y‖ / R) ^ (1 - n / p)) ∧
              ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R / 16),
                Submodule.span ℝ (Set.range fun v =>
                  q (EuclideanSpace.finAddEquivProd.symm (v, fderiv ℝ f z v))) =
                  (S (q (EuclideanSpace.finAddEquivProd.symm (z, f z)))).toSubmodule := by
  obtain ⟨L₀, hL₀pos, hL₀le, hAlg1, -⟩ := exists_starProjection_graph_bilipschitz n ℓ
  obtain ⟨C₃, hC₃, hHolc⟩ := campanato_center_holder n hn
  have hsqrt_ge : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hsqrt_pos : 0 < Real.sqrt n := one_pos.trans_le hsqrt_ge
  have hLpos : 0 < L₀ / Real.sqrt n := div_pos hL₀pos hsqrt_pos
  have hLle : L₀ / Real.sqrt n ≤ 1 / 4 := (div_le_self hL₀pos.le hsqrt_ge).trans hL₀le
  refine ⟨L₀ / Real.sqrt n, C₃, hLpos, hLle, hC₃, ?_⟩
  intro U V H δ ρ hAH q f R hR hRρ hf0 hfL hgraph S A hA hdecay
  set α : ℝ := 1 - (n : ℝ) / p
  have hp0 : 0 < p := (Nat.cast_nonneg n).trans_lt hp
  have hα0 : 0 < α := sub_pos.2 ((div_lt_one hp0).2 hp)
  have hα1 : α ≤ 1 := sub_le_self _ (div_nonneg (Nat.cast_nonneg n) hp0.le)
  have hL1 : Real.toNNReal (L₀ / Real.sqrt n) ≤ 1 := by
    rw [← Real.toNNReal_one]
    exact Real.toNNReal_le_toNNReal (hLle.trans (by norm_num))
  have hf1 : LipschitzOnWith 1 f (closedBall 0 R) := hfL.weaken hL1
  have hcmp : ∀ (Φ : EuclideanSpace ℝ (Fin (n + ℓ)) →
        (EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) → ℝ≥0∞)
      (D : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet D → D ⊆ ball 0 (R / 2) → _ :=
    fun Φ D hD hDR => lintegral_graph_le_lintegral_toMeasure hn hp hAH q hRρ hf0 hf1 hgraph Φ hD hDR
  have hCamp : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (R / 4), ∀ s : ℝ, 0 < s →
      s ≤ R / 4 → _ := fun z hz s hs hsR =>
    campanato_from_tilt V q f S hR hf0 hf1 hgraph hcmp hdecay hz hs hsR
  set G : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) := fun x =>
    (Submodule.span ℝ (Set.range fun v =>
      q (EuclideanSpace.finAddEquivProd.symm (v, fderiv ℝ f x v)))).starProjection with hGdef
  set c : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) := fun z =>
    (S (q (EuclideanSpace.finAddEquivProd.symm (z, f z)))).starProjection with hcdef
  have hGmeas : Measurable G :=
    (continuous_starProjection_graph q).measurable.comp (measurable_fderiv ℝ f)
  have hGbd : ∀ x, ‖G x‖ ≤ 1 := fun x => Submodule.starProjection_norm_le _
  have hGc := campanato_ae_center n (n + ℓ) (n + ℓ) G c A R α 1 hn hR hα0 hGmeas hGbd hCamp
  have hcHol := hHolc (n + ℓ) (n + ℓ) G c A R α hA hR hα0 hα1 hGmeas hCamp
  have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) (R / 16) ⊆ closedBall 0 R :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hfLb : LipschitzOnWith (Real.toNNReal (L₀ / Real.sqrt n)) f (ball 0 (R / 16)) :=
    hfL.mono hsub
  have hRad : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R / 16) → DifferentiableAt ℝ f x := by
    filter_upwards [hfLb.ae_differentiableWithinAt_of_mem] with x hx hxb
    exact (hx hxb).differentiableAt (isOpen_ball.mem_nhds hxb)
  set Z : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R / 16) ∧ DifferentiableAt ℝ f x ∧ G x = c x}
  have hZsub : Z ⊆ ball 0 (R / 16) := fun x hx => hx.1
  have hZnull : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (R / 16) \ Z) = 0 := by
    have h1 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
        x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R / 16) → x ∈ Z := by
      filter_upwards [hRad, hGc] with x hx1 hx2 hxb
      exact ⟨hxb, hx1 hxb, hx2 (ball_subset_ball (by linarith) hxb)⟩
    rw [ae_iff] at h1
    refine measure_mono_null (fun x hx => ?_) h1
    exact fun h => hx.2 (h hx.1)
  have hDf : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R / 16),
      Real.sqrt ((fderiv ℝ f x).hilbertSchmidtInner (fderiv ℝ f x)) ≤ L₀ := by
    intro x hx
    have h1 : ‖fderiv ℝ f x‖ ≤ L₀ / Real.sqrt n := by
      simpa only [Real.coe_toNNReal _ hLpos.le] using
        norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hx) hfLb
    calc Real.sqrt ((fderiv ℝ f x).hilbertSchmidtInner (fderiv ℝ f x)) ≤
          Real.sqrt n * ‖fderiv ℝ f x‖ := (hilbertSchmidt_bounds n ℓ (fderiv ℝ f x) 0).2.1
      _ ≤ Real.sqrt n * (L₀ / Real.sqrt n) := by gcongr
      _ = L₀ := mul_div_cancel₀ L₀ hsqrt_pos.ne'
  have hZHol : ∀ x ∈ Z, ∀ y ∈ Z,
      Real.sqrt ((fderiv ℝ f x - fderiv ℝ f y).hilbertSchmidtInner (fderiv ℝ f x - fderiv ℝ f y)) ≤
        C₃ * Real.sqrt A * (‖x - y‖ / R) ^ α := by
    intro x hx y hy
    have h1 := (hAlg1 q (fderiv ℝ f x) (fderiv ℝ f y) (hDf x hx.1) (hDf y hy.1)).1
    have h2 : G x - G y = c x - c y := by rw [hx.2.2, hy.2.2]
    refine le_trans (Real.sqrt_le_sqrt ?_) (hcHol x hx.1 y hy.1)
    rw [← h2]
    exact h1
  obtain ⟨hC1, hHol⟩ := c1_holder_of_ae_fderiv n ℓ f 0 (R / 16)
    (Real.toNNReal (L₀ / Real.sqrt n)) Z (C₃ * Real.sqrt A) R α
    (mul_nonneg hC₃ (Real.sqrt_nonneg A)) hR hα0 hfLb hZsub hZnull (fun x hx => hx.2.1) hZHol
  refine ⟨hC1, hHol, ?_⟩
  have hGcont : ContinuousOn G (ball (0 : EuclideanSpace ℝ (Fin n)) (R / 16)) :=
    (continuous_starProjection_graph q).comp_continuousOn
      (hC1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  have hccont : ContinuousOn c (ball (0 : EuclideanSpace ℝ (Fin n)) (R / 16)) := by
    intro x hx
    have hlim : Tendsto (fun y : EuclideanSpace ℝ (Fin n) => C₃ * Real.sqrt A * (‖y - x‖ / R) ^ α)
        (𝓝 x) (𝓝 0) := by
      have h0 : Tendsto (fun y : EuclideanSpace ℝ (Fin n) => ‖y - x‖ / R) (𝓝 x) (𝓝 0) := by
        have h : Continuous fun y : EuclideanSpace ℝ (Fin n) => ‖y - x‖ / R := by fun_prop
        simpa using h.tendsto x
      have h1 := (Real.continuousAt_rpow_const 0 α (Or.inr hα0.le)).tendsto.comp h0
      rw [Real.zero_rpow hα0.ne'] at h1
      simpa using h1.const_mul (C₃ * Real.sqrt A)
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ (tendsto_nhdsWithin_of_tendsto_nhds hlim)
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [norm_norm]
    exact (hilbertSchmidt_bounds (n + ℓ) (n + ℓ) (c y - c x) 0).1.trans (hcHol y hy x hx)
  have hEq : EqOn G c (ball (0 : EuclideanSpace ℝ (Fin n)) (R / 16)) := by
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) ?_
      isOpen_ball hGcont hccont
    rw [EventuallyEq, ae_restrict_iff' measurableSet_ball]
    filter_upwards [hGc] with x hx hxb
    exact hx (ball_subset_ball (by linarith) hxb)
  intro z hz
  have hPz : G z = c z := hEq hz
  simp only [hGdef, hcdef, Grassmannian.starProjection] at hPz
  rw [← Submodule.range_starProjection (Submodule.span ℝ (Set.range fun v =>
      q (EuclideanSpace.finAddEquivProd.symm (v, fderiv ℝ f z v)))), hPz,
    Submodule.range_starProjection]

end DifferentialGeometry.Analysis.GeometricMeasure.Allard

end
