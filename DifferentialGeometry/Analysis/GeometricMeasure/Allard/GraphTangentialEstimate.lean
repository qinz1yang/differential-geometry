/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Allard.Basic
public import DifferentialGeometry.Analysis.Calculus.Cutoff.Ball
public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Gram
public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Lipschitz
public import DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Geometry.Euclidean.Volume.Measure

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Allard

open Varifold

section LinearAlgebra

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem hilbertSchmidtInner_self_nonneg (A : E →L[ℝ] F) : 0 ≤ A.hilbertSchmidtInner A :=
  Finset.sum_nonneg fun _ _ => real_inner_self_nonneg

private theorem hilbertSchmidtInner_self_eq_sum (A : E →L[ℝ] F) :
    A.hilbertSchmidtInner A = ∑ i, ‖A (stdOrthonormalBasis ℝ E i)‖ ^ 2 := by
  simp only [ContinuousLinearMap.hilbertSchmidtInner, real_inner_self_eq_norm_sq]

theorem sq_norm_le_hilbertSchmidtInner_self (A : E →L[ℝ] F) :
    ‖A‖ ^ 2 ≤ A.hilbertSchmidtInner A := by
  set b := stdOrthonormalBasis ℝ E
  have h : ‖A‖ ≤ Real.sqrt (A.hilbertSchmidtInner A) := by
    refine A.opNorm_le_bound (Real.sqrt_nonneg _) fun v => ?_
    have hv : ∑ i, b.repr v i • b i = v := b.sum_repr v
    calc ‖A v‖ = ‖A (∑ i, b.repr v i • b i)‖ := by rw [hv]
      _ = ‖∑ i, b.repr v i • A (b i)‖ := by simp only [map_sum, map_smul]
      _ ≤ ∑ i, ‖b.repr v i‖ * ‖A (b i)‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => norm_smul _ _)
      _ ≤ √(∑ i, ‖b.repr v i‖ ^ 2) * √(∑ i, ‖A (b i)‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = Real.sqrt (A.hilbertSchmidtInner A) * ‖v‖ := by
          rw [hilbertSchmidtInner_self_eq_sum, mul_comm, ← b.repr.norm_map v,
            EuclideanSpace.norm_eq]
  calc ‖A‖ ^ 2 ≤ Real.sqrt (A.hilbertSchmidtInner A) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = A.hilbertSchmidtInner A := Real.sq_sqrt (hilbertSchmidtInner_self_nonneg A)

theorem hilbertSchmidtInner_sub_self_le (A B : E →L[ℝ] F) :
    (A - B).hilbertSchmidtInner (A - B) ≤
      2 * A.hilbertSchmidtInner A + 2 * B.hilbertSchmidtInner B := by
  rw [hilbertSchmidtInner_self_eq_sum, hilbertSchmidtInner_self_eq_sum,
    hilbertSchmidtInner_self_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sub_apply]
  have h1 := norm_sub_le (A (stdOrthonormalBasis ℝ E i)) (B (stdOrthonormalBasis ℝ E i))
  nlinarith [norm_nonneg (A (stdOrthonormalBasis ℝ E i) - B (stdOrthonormalBasis ℝ E i)),
    sq_nonneg (‖A (stdOrthonormalBasis ℝ E i)‖ - ‖B (stdOrthonormalBasis ℝ E i)‖),
    norm_nonneg (A (stdOrthonormalBasis ℝ E i)), norm_nonneg (B (stdOrthonormalBasis ℝ E i))]

theorem trace_starProjection_orthogonal_comp_starProjection (P T : Submodule ℝ E)
    (hPT : Module.finrank ℝ P = Module.finrank ℝ T) :
    LinearMap.trace ℝ E (Tᗮ.starProjection.toLinearMap ∘ₗ P.starProjection.toLinearMap) =
      (P.starProjection - T.starProjection).hilbertSchmidtInner
        (P.starProjection - T.starProjection) / 2 := by
  set b := stdOrthonormalBasis ℝ E
  have htr : ∀ f : E →ₗ[ℝ] E, LinearMap.trace ℝ E f = ∑ i, inner ℝ (b i) (f (b i)) :=
    fun f => LinearMap.trace_eq_sum_inner f b
  have hproj : ∀ W : Submodule ℝ E,
      LinearMap.trace ℝ E W.starProjection.toLinearMap = Module.finrank ℝ W := fun W =>
    LinearMap.IsProj.trace
      ⟨W.starProjection_apply_mem, fun _ hx => W.starProjection_eq_self_iff.2 hx⟩
  have hsq : ∀ (W : Submodule ℝ E) (x : E),
      ‖W.starProjection x‖ ^ 2 = inner ℝ x (W.starProjection x) := by
    intro W x
    rw [← real_inner_self_eq_norm_sq, W.inner_starProjection_left_eq_right,
      W.starProjection_eq_self_iff.2 (W.starProjection_apply_mem x)]
  have hterm : ∀ x : E, 2 * inner ℝ x (Tᗮ.starProjection (P.starProjection x)) =
      ‖(P.starProjection - T.starProjection) x‖ ^ 2 + inner ℝ x (P.starProjection x) -
        inner ℝ x (T.starProjection x) := by
    intro x
    rw [Submodule.starProjection_orthogonal_val, sub_apply, norm_sub_sq_real,
      hsq P, hsq T, inner_sub_right, ← T.inner_starProjection_left_eq_right,
      real_inner_comm (T.starProjection x)]
    ring
  have hdim : ∑ i, inner ℝ (b i) (P.starProjection (b i)) =
      ∑ i, inner ℝ (b i) (T.starProjection (b i)) := by
    have h := hproj P
    rw [hPT, ← hproj T, htr, htr] at h
    exact h
  rw [htr, hilbertSchmidtInner_self_eq_sum, eq_div_iff two_ne_zero, mul_comm, Finset.mul_sum]
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [Finset.sum_congr rfl fun i _ => hterm (b i), Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hdim, add_sub_cancel_right]

private theorem abs_inner_starProjection_sub_inner_le (S T : Submodule ℝ E) (u w : E) (hu : u ∈ T)
    (hw : w ∈ T) :
    |inner ℝ (S.starProjection u) (S.starProjection w) - inner ℝ u w| ≤
      (S.starProjection - T.starProjection).hilbertSchmidtInner
        (S.starProjection - T.starProjection) * (‖u‖ * ‖w‖) := by
  have hfix : ∀ x ∈ T, (S.starProjection - T.starProjection) x = S.starProjection x - x :=
    fun x hx => by rw [sub_apply, T.starProjection_eq_self_iff.2 hx]
  have hid : inner ℝ (S.starProjection u) (S.starProjection w) - inner ℝ u w =
      -inner ℝ ((S.starProjection - T.starProjection) u)
        ((S.starProjection - T.starProjection) w) := by
    have h1 := S.inner_starProjection_left_eq_right u (S.starProjection w)
    have h2 := S.inner_starProjection_left_eq_right u w
    rw [S.starProjection_eq_self_iff.2 (S.starProjection_apply_mem w)] at h1
    rw [hfix u hu, hfix w hw, inner_sub_left, inner_sub_right, inner_sub_right]
    linarith
  have key : ∀ (A : E →L[ℝ] E) (x y : E),
      |inner ℝ (A x) (A y)| ≤ A.hilbertSchmidtInner A * (‖x‖ * ‖y‖) := by
    intro A x y
    have hA := sq_norm_le_hilbertSchmidtInner_self A
    calc |inner ℝ (A x) (A y)| ≤ ‖A x‖ * ‖A y‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖A‖ * ‖x‖ * (‖A‖ * ‖y‖) :=
          mul_le_mul (A.le_opNorm x) (A.le_opNorm y) (norm_nonneg _) (by positivity)
      _ = ‖A‖ ^ 2 * (‖x‖ * ‖y‖) := by ring
      _ ≤ A.hilbertSchmidtInner A * (‖x‖ * ‖y‖) := by gcongr
  rw [hid, abs_neg]
  exact key _ u w

end LinearAlgebra

section Graph

variable {n ℓ : ℕ}

private theorem hilbertSchmidtInner_self_eq_sum_single {m k : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    A.hilbertSchmidtInner A = ∑ i, ‖A (EuclideanSpace.single i 1)‖ ^ 2 := by
  rw [ContinuousLinearMap.hilbertSchmidtInner_eq_sum (EuclideanSpace.basisFun (Fin m) ℝ)]
  simp [EuclideanSpace.basisFun_apply]

theorem finAddEquivProd_symm_apply_castAdd (a : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin ℓ)) (i : Fin n) :
    (EuclideanSpace.finAddEquivProd.symm (a, b) : EuclideanSpace ℝ (Fin (n + ℓ)))
      (Fin.castAdd ℓ i) = a i := by
  simp

theorem finAddEquivProd_symm_apply_natAdd (a : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin ℓ)) (j : Fin ℓ) :
    (EuclideanSpace.finAddEquivProd.symm (a, b) : EuclideanSpace ℝ (Fin (n + ℓ)))
      (Fin.natAdd n j) = b j := by
  simp

theorem inner_finAddEquivProd_symm (a a' : EuclideanSpace ℝ (Fin n))
    (b b' : EuclideanSpace ℝ (Fin ℓ)) :
    inner ℝ (EuclideanSpace.finAddEquivProd.symm (a, b) : EuclideanSpace ℝ (Fin (n + ℓ)))
        (EuclideanSpace.finAddEquivProd.symm (a', b')) =
      inner ℝ a a' + inner ℝ b b' := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_add]
  simp only [finAddEquivProd_symm_apply_castAdd, finAddEquivProd_symm_apply_natAdd]

theorem norm_sq_finAddEquivProd_symm (a : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin ℓ)) :
    ‖(EuclideanSpace.finAddEquivProd.symm (a, b) : EuclideanSpace ℝ (Fin (n + ℓ)))‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_finAddEquivProd_symm, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

private theorem single_castAdd_eq (i : Fin n) :
    EuclideanSpace.single (Fin.castAdd ℓ i) (1 : ℝ) =
      EuclideanSpace.finAddEquivProd.symm
        (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin ℓ))) := by
  ext k
  refine Fin.addCases (fun i' => ?_) (fun j => ?_) k
  · rw [finAddEquivProd_symm_apply_castAdd]
    simp only [PiLp.single_apply, (Fin.castAdd_injective n ℓ).eq_iff]
  · rw [finAddEquivProd_symm_apply_natAdd]
    have hne : Fin.natAdd n j ≠ Fin.castAdd ℓ i := by
      intro h
      have hval := congrArg Fin.val h
      simp at hval
      omega
    simp [hne]

private theorem single_natAdd_eq (j : Fin ℓ) :
    EuclideanSpace.single (Fin.natAdd n j) (1 : ℝ) =
      EuclideanSpace.finAddEquivProd.symm
        ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single j (1 : ℝ)) := by
  ext k
  refine Fin.addCases (fun i' => ?_) (fun j' => ?_) k
  · rw [finAddEquivProd_symm_apply_castAdd]
    have hne : Fin.castAdd ℓ i' ≠ Fin.natAdd n j := by
      intro h
      have hval := congrArg Fin.val h
      simp at hval
      omega
    simp [hne]
  · rw [finAddEquivProd_symm_apply_natAdd]
    by_cases h : j' = j
    · subst h
      simp
    · have hne : Fin.natAdd n j' ≠ Fin.natAdd n j := fun h' => h (Fin.ext (by
        have := congrArg Fin.val h'
        simpa using this))
      simp [hne, h]

private theorem horizontalPlane_eq_range :
    horizontalPlane n ℓ = LinearMap.range
      ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := ℓ)).symm.toLinearMap ∘ₗ
        LinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin ℓ))) := by
  set G := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := ℓ)).symm.toLinearMap ∘ₗ
    LinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin ℓ))
  have hfun : (fun i : Fin n => EuclideanSpace.single (Fin.castAdd ℓ i) (1 : ℝ)) =
      G ∘ fun i : Fin n => EuclideanSpace.single i (1 : ℝ) := by
    funext i
    exact single_castAdd_eq i
  have hspan :
      Submodule.span ℝ (Set.range fun i : Fin n => EuclideanSpace.single i (1 : ℝ)) = ⊤ := by
    have hb : ⇑(EuclideanSpace.basisFun (Fin n) ℝ) = fun i => EuclideanSpace.single i (1 : ℝ) :=
      funext (EuclideanSpace.basisFun_apply (Fin n) ℝ)
    have := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.span_eq
    rwa [OrthonormalBasis.coe_toBasis, hb] at this
  rw [horizontalPlane, hfun, Set.range_comp, Submodule.span_image, hspan,
    LinearMap.range_eq_map]

theorem starProjection_rotatedPlane_apply
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin ℓ)) :
    (rotatedPlane q).starProjection (q (EuclideanSpace.finAddEquivProd.symm (a, b))) =
      q (EuclideanSpace.finAddEquivProd.symm (a, 0)) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.mem_map_of_mem (by rw [horizontalPlane_eq_range]; exact ⟨a, rfl⟩)
  · intro w hw
    obtain ⟨h, hh, rfl⟩ := Submodule.mem_map.mp hw
    rw [horizontalPlane_eq_range] at hh
    obtain ⟨c, rfl⟩ := hh
    simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
    rw [← map_sub, ← map_sub, LinearIsometryEquiv.inner_map_map]
    simp

theorem infDist_rotatedPlane
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin ℓ)) :
    infDist (q (EuclideanSpace.finAddEquivProd.symm (a, b)))
      (rotatedPlane q : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) = ‖b‖ := by
  rw [← Submodule.dist_starProjection_eq_infDist, starProjection_rotatedPlane_apply,
    dist_eq_norm, ← map_sub, ← map_sub, LinearIsometryEquiv.norm_map,
    show ((a, b) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ)) - (a, 0) = (0, b) by
      simp]
  have h := norm_sq_finAddEquivProd_symm (ℓ := ℓ) (0 : EuclideanSpace ℝ (Fin n)) b
  rw [norm_zero, zero_pow two_ne_zero, zero_add] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem finrank_rotatedPlane
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) :
    Module.finrank ℝ (rotatedPlane q) = n := by
  have hli : LinearIndependent ℝ
      (fun i : Fin n => EuclideanSpace.single (Fin.castAdd ℓ i) (1 : ℝ)) :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + ℓ))).linearIndependent.comp _
      (Fin.castAdd_injective n ℓ)
  rw [rotatedPlane, LinearEquiv.finrank_map_eq, horizontalPlane, finrank_span_eq_card hli,
    Fintype.card_fin]

theorem finrank_span_range_graph
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) :
    Module.finrank ℝ (Submodule.span ℝ
      (Set.range fun v => q (EuclideanSpace.finAddEquivProd.symm (v, A v)))) = n := by
  let Φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)) :=
    q.toLinearEquiv.toLinearMap ∘ₗ
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := ℓ)).symm.toLinearEquiv.toLinearMap ∘ₗ
        LinearMap.id.prod A.toLinearMap
  have hinj : Function.Injective Φ := fun v w hvw =>
    (Prod.mk.inj (EuclideanSpace.finAddEquivProd.symm.injective (q.injective hvw))).1
  have hrange : (Set.range fun v => q (EuclideanSpace.finAddEquivProd.symm (v, A v))) =
      (LinearMap.range Φ : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) := by
    rw [LinearMap.coe_range]
    rfl
  rw [hrange, Submodule.span_eq, LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]

theorem isCompact_image_graphOver
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)} {R : ℝ}
    (hf : ContinuousOn f (closedBall 0 R)) :
    IsCompact (q '' graphOver f (closedBall 0 R)) := by
  rw [graphOver, Set.image_image]
  exact (isCompact_closedBall 0 R).image_of_continuousOn
    (q.continuous.comp_continuousOn (EuclideanSpace.finAddEquivProd.symm.continuous.comp_continuousOn
      (continuousOn_id.prodMk hf)))

theorem measurableSet_image_graphOver_ball
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)} {R r : ℝ}
    (hf : ContinuousOn f (closedBall 0 R)) (hrR : r ≤ R) :
    MeasurableSet (q '' graphOver f (ball 0 r)) := by
  have hac : Continuous fun z : EuclideanSpace ℝ (Fin (n + ℓ)) =>
      (EuclideanSpace.finAddEquivProd (q.symm z)).1 :=
    continuous_fst.comp ((ContinuousLinearEquiv.continuous _).comp q.symm.continuous)
  have heq : q '' graphOver f (ball 0 r) =
      q '' graphOver f (closedBall 0 R) ∩
        (fun z : EuclideanSpace ℝ (Fin (n + ℓ)) =>
          (EuclideanSpace.finAddEquivProd (q.symm z)).1) ⁻¹' ball 0 r := by
    rw [graphOver, graphOver, Set.image_image, Set.image_image]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, (ball_subset_closedBall.trans (closedBall_subset_closedBall hrR)) hx, rfl⟩, ?_⟩
      simpa using hx
    · rintro ⟨⟨x, -, rfl⟩, hz⟩
      exact ⟨x, by simpa using hz, rfl⟩
  rw [heq]
  exact (isCompact_image_graphOver q hf).isClosed.measurableSet.inter
    (isOpen_ball.preimage hac).measurableSet

private theorem vertical_trace_sum
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))) (hS : Module.finrank ℝ S = n) :
    ∑ j : Fin ℓ, ‖S.starProjection (q (EuclideanSpace.finAddEquivProd.symm
        (0, EuclideanSpace.single j (1 : ℝ))))‖ ^ 2 =
      (S.starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner
        (S.starProjection - (rotatedPlane q).starProjection) / 2 := by
  let b : OrthonormalBasis (Fin (n + ℓ)) ℝ (EuclideanSpace ℝ (Fin (n + ℓ))) :=
    (EuclideanSpace.basisFun (Fin (n + ℓ)) ℝ).map q
  have hb : ∀ k, b k = q (EuclideanSpace.single k 1) := by
    intro k
    simp [b, EuclideanSpace.basisFun_apply]
  have htrace : ∀ f : EuclideanSpace ℝ (Fin (n + ℓ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)),
      LinearMap.trace ℝ _ f = ∑ k, inner ℝ (b k) (f (b k)) :=
    fun f => LinearMap.trace_eq_sum_inner f b
  have hterm_cast : ∀ i : Fin n, inner ℝ (b (Fin.castAdd ℓ i))
      ((rotatedPlane q)ᗮ.starProjection (S.starProjection (b (Fin.castAdd ℓ i)))) = 0 := by
    intro i
    rw [← Submodule.inner_starProjection_left_eq_right, hb, single_castAdd_eq,
      Submodule.starProjection_orthogonal_val, starProjection_rotatedPlane_apply, sub_self,
      inner_zero_left]
  have hterm_nat : ∀ j : Fin ℓ, inner ℝ (b (Fin.natAdd n j))
      ((rotatedPlane q)ᗮ.starProjection (S.starProjection (b (Fin.natAdd n j)))) =
        ‖S.starProjection (q (EuclideanSpace.finAddEquivProd.symm
          (0, EuclideanSpace.single j (1 : ℝ))))‖ ^ 2 := by
    intro j
    rw [← Submodule.inner_starProjection_left_eq_right, hb, single_natAdd_eq,
      Submodule.starProjection_orthogonal_val, starProjection_rotatedPlane_apply]
    rw [show ((0 : EuclideanSpace ℝ (Fin n)), (0 : EuclideanSpace ℝ (Fin ℓ))) = 0 from rfl,
      map_zero, map_zero, sub_zero, ← real_inner_self_eq_norm_sq,
      S.inner_starProjection_left_eq_right,
      S.starProjection_eq_self_iff.2 (S.starProjection_apply_mem _)]
  have htr := trace_starProjection_orthogonal_comp_starProjection S (rotatedPlane q)
    (by rw [hS, finrank_rotatedPlane])
  rw [← htr, htrace, Fin.sum_univ_add]
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [Finset.sum_eq_zero fun i _ => hterm_cast i, zero_add]
  exact (Finset.sum_congr rfl fun j _ => hterm_nat j).symm

private theorem graph_row_orthogonal
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) (j : Fin ℓ)
    (r : EuclideanSpace ℝ (Fin n)) (hr : ∀ v, inner ℝ r v = D v j) :
    (Submodule.span ℝ (Set.range fun v =>
        q (EuclideanSpace.finAddEquivProd.symm (v, D v)))).starProjection
        (q (EuclideanSpace.finAddEquivProd.symm (0, EuclideanSpace.single j (1 : ℝ)))) =
      (Submodule.span ℝ (Set.range fun v =>
        q (EuclideanSpace.finAddEquivProd.symm (v, D v)))).starProjection
        (q (EuclideanSpace.finAddEquivProd.symm (r, 0))) := by
  set x := q (EuclideanSpace.finAddEquivProd.symm (0, EuclideanSpace.single j (1 : ℝ))) -
    q (EuclideanSpace.finAddEquivProd.symm (r, 0)) with hx
  have hgen : ∀ v, inner ℝ x (q (EuclideanSpace.finAddEquivProd.symm (v, D v))) = 0 := by
    intro v
    rw [hx, ← map_sub, ← map_sub, LinearIsometryEquiv.inner_map_map]
    rw [show ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single j (1 : ℝ)) - (r, 0) =
      (0 - r, EuclideanSpace.single j (1 : ℝ) - 0) from rfl, inner_finAddEquivProd_symm,
      zero_sub, sub_zero, inner_neg_left, hr v, EuclideanSpace.inner_single_left]
    simp
  have hmem : x ∈ (Submodule.span ℝ (Set.range fun v =>
      q (EuclideanSpace.finAddEquivProd.symm (v, D v))))ᗮ := by
    have hle : Submodule.span ℝ (Set.range fun v =>
        q (EuclideanSpace.finAddEquivProd.symm (v, D v))) ≤ (ℝ ∙ x)ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hgen v)
    refine (Submodule.mem_orthogonal' _ _).mpr (fun u hu => ?_)
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hu)
  have h0 := (Submodule.starProjection_apply_eq_zero_iff _).mpr hmem
  rw [hx, map_sub, sub_eq_zero] at h0
  exact h0

private theorem graph_row_bounds (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) :
    (∀ (j : Fin ℓ) (r : EuclideanSpace ℝ (Fin n)), (∀ v, inner ℝ r v = D v j) → ‖r‖ ≤ ‖D‖) ∧
      ∃ R : Fin ℓ → EuclideanSpace ℝ (Fin n), (∀ j v, inner ℝ (R j) v = D v j) ∧
        ∑ j : Fin ℓ, ‖R j‖ ^ 2 = D.hilbertSchmidtInner D := by
  refine ⟨?_, ?_⟩
  · intro j r hr
    have h1 : ‖r‖ ^ 2 ≤ ‖D‖ * ‖r‖ :=
      calc ‖r‖ ^ 2 = inner ℝ r r := (real_inner_self_eq_norm_sq r).symm
        _ = D r j := hr r
        _ ≤ |D r j| := le_abs_self _
        _ = ‖D r j‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖D r‖ := PiLp.norm_apply_le (D r) j
        _ ≤ ‖D‖ * ‖r‖ := D.le_opNorm r
    rcases (norm_nonneg r).eq_or_lt with h | h
    · rw [← h]
      exact norm_nonneg D
    · nlinarith
  · let R : Fin ℓ → EuclideanSpace ℝ (Fin n) := fun j =>
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        ((EuclideanSpace.proj j).comp D)
    have hR : ∀ (j : Fin ℓ) (v : EuclideanSpace ℝ (Fin n)), inner ℝ (R j) v = D v j := by
      intro j v
      simp only [R, InnerProductSpace.toDual_symm_apply]
      rfl
    refine ⟨R, hR, ?_⟩
    have hcoord : ∀ (j : Fin ℓ) (i : Fin n), R j i = D (EuclideanSpace.single i 1) j := by
      intro j i
      rw [← hR j (EuclideanSpace.single i 1), EuclideanSpace.inner_single_right]
      simp
    rw [hilbertSchmidtInner_self_eq_sum_single]
    calc ∑ j : Fin ℓ, ‖R j‖ ^ 2
        = ∑ j : Fin ℓ, ∑ i : Fin n, (D (EuclideanSpace.single i 1) j) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [EuclideanSpace.real_norm_sq_eq]
          exact Finset.sum_congr rfl fun i _ => by rw [hcoord]
      _ = ∑ i : Fin n, ∑ j : Fin ℓ, (D (EuclideanSpace.single i 1) j) ^ 2 := Finset.sum_comm
      _ = ∑ i : Fin n, ‖D (EuclideanSpace.single i 1)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [EuclideanSpace.real_norm_sq_eq]

theorem hilbertSchmidtInner_self_le_graphPlane_tilt
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) (hD : ‖D‖ ≤ 1) :
    D.hilbertSchmidtInner D ≤ ((ℓ : ℝ) + 1 / 2) *
      ((Submodule.span ℝ (Set.range fun v =>
          q (EuclideanSpace.finAddEquivProd.symm (v, D v)))).starProjection -
          (rotatedPlane q).starProjection).hilbertSchmidtInner
        ((Submodule.span ℝ (Set.range fun v =>
          q (EuclideanSpace.finAddEquivProd.symm (v, D v)))).starProjection -
          (rotatedPlane q).starProjection) := by
  have hmem : ∀ a : EuclideanSpace ℝ (Fin n),
      q (EuclideanSpace.finAddEquivProd.symm (a, 0)) ∈ rotatedPlane q := fun a =>
    Submodule.starProjection_eq_self_iff.mp (starProjection_rotatedPlane_apply q a 0)
  have hnorm0 : ∀ a : EuclideanSpace ℝ (Fin n),
      ‖q (EuclideanSpace.finAddEquivProd.symm (a, (0 : EuclideanSpace ℝ (Fin ℓ))))‖ = ‖a‖ :=
    fun a => by
      have h := norm_sq_finAddEquivProd_symm (ℓ := ℓ) a 0
      rw [norm_zero, zero_pow two_ne_zero, add_zero] at h
      rw [LinearIsometryEquiv.norm_map]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  obtain ⟨hrow, R, hR, hRsum⟩ := graph_row_bounds D
  have horth := graph_row_orthogonal q D
  have hvert := vertical_trace_sum q _ (finrank_span_range_graph q D)
  have hdefect := abs_inner_starProjection_sub_inner_le
    (Submodule.span ℝ (Set.range fun v => q (EuclideanSpace.finAddEquivProd.symm (v, D v))))
    (rotatedPlane q)
  generalize Submodule.span ℝ (Set.range fun v =>
    q (EuclideanSpace.finAddEquivProd.symm (v, D v))) = S at horth hvert hdefect ⊢
  have hE := hilbertSchmidtInner_self_nonneg (S.starProjection - (rotatedPlane q).starProjection)
  generalize (S.starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner
    (S.starProjection - (rotatedPlane q).starProjection) = E at hvert hdefect hE ⊢
  have hj : ∀ j : Fin ℓ, ‖R j‖ ^ 2 ≤ ‖S.starProjection (q (EuclideanSpace.finAddEquivProd.symm
      (0, EuclideanSpace.single j (1 : ℝ))))‖ ^ 2 + E := by
    intro j
    have h := hdefect _ _ (hmem (R j)) (hmem (R j))
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← horth j (R j) (hR j),
      hnorm0] at h
    have h1 : ‖R j‖ ≤ 1 := (hrow j (R j) (hR j)).trans hD
    have h2 : E * (‖R j‖ * ‖R j‖) ≤ E :=
      mul_le_of_le_one_right hE ((mul_le_of_le_one_left (norm_nonneg _) h1).trans h1)
    linarith [(abs_le.mp h).1]
  calc D.hilbertSchmidtInner D = ∑ j : Fin ℓ, ‖R j‖ ^ 2 := hRsum.symm
    _ ≤ ∑ j : Fin ℓ, (‖S.starProjection (q (EuclideanSpace.finAddEquivProd.symm
          (0, EuclideanSpace.single j (1 : ℝ))))‖ ^ 2 + E) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = E / 2 + ℓ * E := by
        rw [Finset.sum_add_distrib, hvert, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    _ = ((ℓ : ℝ) + 1 / 2) * E := by ring

theorem abs_inner_graphPlane_sub_inner_le
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) (hD : ‖D‖ ≤ 1) (j : Fin ℓ)
    (r w : EuclideanSpace ℝ (Fin n)) (hr : ∀ v, inner ℝ r v = D v j) :
    |inner ℝ ((Submodule.span ℝ (Set.range fun v =>
          q (EuclideanSpace.finAddEquivProd.symm (v, D v)))).starProjection
          (q (EuclideanSpace.finAddEquivProd.symm (0, EuclideanSpace.single j (1 : ℝ)))))
        ((Submodule.span ℝ (Set.range fun v =>
          q (EuclideanSpace.finAddEquivProd.symm (v, D v)))).starProjection
          (q (EuclideanSpace.finAddEquivProd.symm (w, 0)))) - inner ℝ r w| ≤
      ((Submodule.span ℝ (Set.range fun v =>
          q (EuclideanSpace.finAddEquivProd.symm (v, D v)))).starProjection -
          (rotatedPlane q).starProjection).hilbertSchmidtInner
        ((Submodule.span ℝ (Set.range fun v =>
          q (EuclideanSpace.finAddEquivProd.symm (v, D v)))).starProjection -
          (rotatedPlane q).starProjection) * ‖w‖ := by
  have hmem : ∀ a : EuclideanSpace ℝ (Fin n),
      q (EuclideanSpace.finAddEquivProd.symm (a, 0)) ∈ rotatedPlane q := fun a =>
    Submodule.starProjection_eq_self_iff.mp (starProjection_rotatedPlane_apply q a 0)
  have hnorm0 : ∀ a : EuclideanSpace ℝ (Fin n),
      ‖q (EuclideanSpace.finAddEquivProd.symm (a, (0 : EuclideanSpace ℝ (Fin ℓ))))‖ = ‖a‖ :=
    fun a => by
      have h := norm_sq_finAddEquivProd_symm (ℓ := ℓ) a 0
      rw [norm_zero, zero_pow two_ne_zero, add_zero] at h
      rw [LinearIsometryEquiv.norm_map]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  have hinner0 : ∀ a b : EuclideanSpace ℝ (Fin n),
      inner ℝ (q (EuclideanSpace.finAddEquivProd.symm (a, (0 : EuclideanSpace ℝ (Fin ℓ)))))
        (q (EuclideanSpace.finAddEquivProd.symm (b, 0))) = inner ℝ a b := fun a b => by
    rw [LinearIsometryEquiv.inner_map_map, inner_finAddEquivProd_symm, inner_zero_left, add_zero]
  obtain ⟨hrow, -⟩ := graph_row_bounds D
  rw [graph_row_orthogonal q D j r hr]
  have h := abs_inner_starProjection_sub_inner_le
    (Submodule.span ℝ (Set.range fun v => q (EuclideanSpace.finAddEquivProd.symm (v, D v))))
    (rotatedPlane q) _ _ (hmem r) (hmem w)
  rw [hinner0, hnorm0, hnorm0] at h
  have h1 : ‖r‖ ≤ 1 := (hrow j r hr).trans hD
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg w) h1)
    (hilbertSchmidtInner_self_nonneg _))

private theorem norm_le_norm_fst_add_infDist_rotatedPlane
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    (x : EuclideanSpace ℝ (Fin (n + ℓ))) :
    ‖x‖ ≤ ‖(EuclideanSpace.finAddEquivProd (q.symm x)).1‖ +
      infDist x (rotatedPlane q : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) := by
  set a := (EuclideanSpace.finAddEquivProd (q.symm x)).1
  set b := (EuclideanSpace.finAddEquivProd (q.symm x)).2
  have hx : x = q (EuclideanSpace.finAddEquivProd.symm (a, b)) := by
    rw [show (a, b) = EuclideanSpace.finAddEquivProd (q.symm x) from rfl,
      ContinuousLinearEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  have hb : infDist x (rotatedPlane q : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) = ‖b‖ := by
    rw [hx, infDist_rotatedPlane]
  have hxn : ‖x‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [hx, q.norm_map, norm_sq_finAddEquivProd_symm]
  rw [hb]
  refine (pow_le_pow_iff_left₀ (norm_nonneg x) (add_nonneg (norm_nonneg a) (norm_nonneg b))
    two_ne_zero).1 ?_
  rw [hxn, add_sq]
  linarith [mul_nonneg (norm_nonneg a) (norm_nonneg b)]

private theorem det_gram_graph_eq
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) :
    (Matrix.gram ℝ (fun i => (q.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := ℓ)).symm.toContinuousLinearMap.comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod D)))
        (((EuclideanSpace.basisFun (Fin n) ℝ).reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)) i))).det =
      Matrix.det ((1 : Matrix (Fin n) (Fin n) ℝ) +
        Matrix.of fun a b : Fin n => inner ℝ (D (EuclideanSpace.single a (1 : ℝ)))
          (D (EuclideanSpace.single b (1 : ℝ)))) := by
  set e : Fin n ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm
  have hM : Matrix.gram ℝ (fun i => (q.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := ℓ)).symm.toContinuousLinearMap.comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod D)))
        (((EuclideanSpace.basisFun (Fin n) ℝ).reindex e) i)) =
      ((1 : Matrix (Fin n) (Fin n) ℝ) +
        Matrix.of fun a b : Fin n => inner ℝ (D (EuclideanSpace.single a (1 : ℝ)))
          (D (EuclideanSpace.single b (1 : ℝ)))).submatrix e.symm e.symm := by
    ext i j
    simp only [Matrix.gram, Matrix.of_apply, Matrix.submatrix_apply, Matrix.add_apply,
      OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.inner_map_map,
      inner_finAddEquivProd_symm, EuclideanSpace.inner_single_left, Matrix.one_apply,
      PiLp.single_apply, map_one, one_mul]
  rw [hM, Matrix.det_submatrix_equiv_self]

theorem lintegral_image_graphOver_eq (hn : 1 ≤ n)
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)} {K : ℝ≥0} {R : ℝ}
    (hf : LipschitzOnWith K f (closedBall 0 R)) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hAR : A ⊆ closedBall 0 R)
    (g : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ≥0∞) :
    ∫⁻ y in q '' graphOver f A, g y ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) =
      ∫⁻ x in A, ENNReal.ofReal (Real.sqrt (Matrix.det ((1 : Matrix (Fin n) (Fin n) ℝ) +
        Matrix.of fun a b : Fin n => inner ℝ (fderiv ℝ f x (EuclideanSpace.single a (1 : ℝ)))
          (fderiv ℝ f x (EuclideanSpace.single b (1 : ℝ)))))) *
        g (q (EuclideanSpace.finAddEquivProd.symm (x, f x))) := by
  obtain ⟨f', hf', hff'⟩ := hf.extend_finite_dimension
  set K' := lipschitzExtensionConstant (EuclideanSpace ℝ (Fin ℓ)) * K
  set G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + ℓ)) :=
    fun x => q (EuclideanSpace.finAddEquivProd.symm (x, f' x)) with hG
  have hGL : LipschitzWith (1 + K') G := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hfxy : ‖f' x - f' y‖ ≤ K' * ‖x - y‖ := by
      simpa [dist_eq_norm] using hf'.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm, hG]
    simp only
    rw [← map_sub, LinearIsometryEquiv.norm_map, ← map_sub]
    change ‖(EuclideanSpace.finAddEquivProd.symm (x - y, f' x - f' y) :
      EuclideanSpace ℝ (Fin (n + ℓ)))‖ ≤ ((1 + K' : ℝ≥0) : ℝ) * ‖x - y‖
    have h := norm_sq_finAddEquivProd_symm (x - y) (f' x - f' y)
    have hK0 : (0 : ℝ) ≤ K' := K'.2
    have h2 : ‖(EuclideanSpace.finAddEquivProd.symm (x - y, f' x - f' y) :
        EuclideanSpace ℝ (Fin (n + ℓ)))‖ ^ 2 ≤ ((1 + K' : ℝ) * ‖x - y‖) ^ 2 := by
      rw [h]
      nlinarith [mul_le_mul hfxy hfxy (norm_nonneg _) (by positivity),
        mul_nonneg hK0 (sq_nonneg ‖x - y‖)]
    rw [NNReal.coe_add, NNReal.coe_one]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2
  have hinj : InjOn G A := fun x _ y _ hxy =>
    (Prod.mk.inj (EuclideanSpace.finAddEquivProd.symm.injective (q.injective hxy))).1
  have h := AreaFormula.weighted_area_formula_lipschitz_injOn hGL hA hinj g
  rw [finrank_euclideanSpace_fin] at h
  have himg : G '' A = q '' graphOver f A := by
    rw [graphOver, image_image]
    exact image_congr fun x hx => by simp only [hG, hff' (hAR hx)]
  rw [himg] at h
  rw [h]
  refine setLIntegral_congr_fun_ae hA ?_
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hsphere : volume (sphere (0 : EuclideanSpace ℝ (Fin n)) R) = 0 :=
    Measure.addHaar_sphere volume 0 R
  filter_upwards [hf'.ae_differentiableAt (μ := volume),
    measure_eq_zero_iff_ae_notMem.mp hsphere] with x hxd hxs hxA
  have hxball : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R := by
    have hx := hAR hxA
    rw [mem_closedBall] at hx
    rw [mem_ball]
    exact lt_of_le_of_ne hx fun h => hxs (by rw [mem_sphere]; exact h)
  have hev : f =ᶠ[𝓝 x] f' := Filter.eventually_of_mem (isOpen_ball.mem_nhds hxball)
    fun y hy => hff' (ball_subset_closedBall hy)
  have hGd : HasFDerivAt G (q.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := ℓ)).symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod (fderiv ℝ f' x)))) x :=
    q.toContinuousLinearEquiv.hasFDerivAt.comp x
      ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := ℓ)).symm.hasFDerivAt.comp x
        ((hasFDerivAt_id x).prodMk hxd.hasFDerivAt))
  have hGx : G x = q (EuclideanSpace.finAddEquivProd.symm (x, f x)) := by
    simp only [hG, hff' (hAR hxA)]
  rw [hev.fderiv_eq, hGx,
    AreaFormula.areaJacobian_eq_sqrt_det_gram G x ((EuclideanSpace.basisFun (Fin n) ℝ).reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)), hGd.fderiv,
    det_gram_graph_eq]

private theorem abs_le_mul_of_tsupport_subset_ball (hn : 1 ≤ n)
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} {r M : ℝ} (hr : 0 ≤ r) (hζ : Differentiable ℝ ζ)
    (hsupp : tsupport ζ ⊆ ball 0 r) (hM : ∀ x, ‖gradient ζ x‖ ≤ M) (y : EuclideanSpace ℝ (Fin n)) :
    |ζ y| ≤ M * r := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hzero : ∀ z : EuclideanSpace ℝ (Fin n), r ≤ ‖z‖ → ζ z = 0 := by
    intro z hz
    by_contra h
    have hz' := hsupp (subset_tsupport ζ h)
    rw [mem_ball_zero_iff] at hz'
    linarith
  have hD : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M := by
    intro x
    have h := hM x
    rwa [gradient, LinearIsometryEquiv.norm_map] at h
  rcases le_or_gt r ‖y‖ with hy | hy
  · rw [hzero y hy, abs_zero]
    exact mul_nonneg hM0 hr
  obtain ⟨w, hw1, hw2⟩ : ∃ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 ∧ ‖y - r • w‖ ≤ r := by
    rcases eq_or_ne y 0 with hy0 | hy0
    · refine ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp, ?_⟩
      rw [hy0, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
      simp
    · have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy'.ne']
      · have hyw : y - r • (‖y‖⁻¹ • y) = (1 - r * ‖y‖⁻¹) • y := by
          rw [smul_smul, sub_smul, one_smul]
        have hc : 1 - r * ‖y‖⁻¹ ≤ 0 := by
          rw [sub_nonpos, ← div_eq_mul_inv, le_div_iff₀ hy', one_mul]
          exact hy.le
        rw [hyw, norm_smul, Real.norm_eq_abs, abs_of_nonpos hc, neg_sub, sub_mul, mul_assoc,
          inv_mul_cancel₀ hy'.ne', mul_one, one_mul]
        linarith
  have hrw : ζ (r • w) = 0 :=
    hzero _ (by rw [norm_smul, hw1, Real.norm_eq_abs, abs_of_nonneg hr, mul_one])
  have hmv : ‖ζ y - ζ (r • w)‖ ≤ M * ‖y - r • w‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hζ x) (fun x _ => hD x)
      (mem_univ _) (mem_univ _)
  calc |ζ y| = ‖ζ y - ζ (r • w)‖ := by rw [hrw, sub_zero, Real.norm_eq_abs]
    _ ≤ M * ‖y - r • w‖ := hmv
    _ ≤ M * r := mul_le_mul_of_nonneg_left hw2 hM0

private theorem hasFDerivAt_comp_fst_finAddEquivProd
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (x : EuclideanSpace ℝ (Fin (n + ℓ)))
    (hζ : DifferentiableAt ℝ ζ (EuclideanSpace.finAddEquivProd (q.symm x)).1) :
    HasFDerivAt (fun y => ζ (EuclideanSpace.finAddEquivProd (q.symm y)).1)
      (innerSL ℝ (q (EuclideanSpace.finAddEquivProd.symm
        (gradient ζ (EuclideanSpace.finAddEquivProd (q.symm x)).1, 0)))) x := by
  let L : EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin ℓ))).comp
      ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := ℓ)).toContinuousLinearMap.comp
        q.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hL : ∀ y, L y = (EuclideanSpace.finAddEquivProd (q.symm y)).1 := fun y => rfl
  have hcoord : ∀ (w : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (n + ℓ))),
      inner ℝ (EuclideanSpace.finAddEquivProd.symm (w, (0 : EuclideanSpace ℝ (Fin ℓ)))) z =
        inner ℝ w (EuclideanSpace.finAddEquivProd z).1 := by
    intro w z
    conv_lhs => rw [← ContinuousLinearEquiv.symm_apply_apply EuclideanSpace.finAddEquivProd z]
    rw [show EuclideanSpace.finAddEquivProd z = ((EuclideanSpace.finAddEquivProd z).1,
      (EuclideanSpace.finAddEquivProd z).2) from rfl, inner_finAddEquivProd_symm,
      inner_zero_left, add_zero]
  have hd : HasFDerivAt (fun y => ζ (L y)) ((fderiv ℝ ζ (L x)).comp L) x :=
    hζ.hasFDerivAt.comp x L.hasFDerivAt
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, LinearIsometryEquiv.inner_map_eq_flip,
    hcoord, gradient, InnerProductSpace.toDual_symm_apply, hL, hL]

end Graph

section Varifold

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {U : Set E}

theorem ae_mem_supportInDomain (V : Varifold n U) : ∀ᵐ x ∂V.weight, x ∈ V.supportInDomain := by
  have h1 : ∀ᵐ x ∂V.weight, x ∈ V.weight.support := Measure.support_mem_ae
  have h2 : ∀ᵐ x ∂V.weight, x ∈ U := by
    rw [ae_iff]
    change V.weight Uᶜ = 0
    rw [V.weight_apply V.isOpen_domain.measurableSet.compl]
    exact V.supported
  filter_upwards [h1, h2] with x hx1 hx2
  exact ⟨hx2, hx1⟩

private theorem ae_fst_mem_supportInDomain (V : Varifold n U) :
    ∀ᵐ z ∂V.toMeasure, z.1 ∈ V.supportInDomain :=
  ae_of_ae_map measurable_fst.aemeasurable (ae_mem_supportInDomain V)

theorem weight_compl_supportInDomain (V : Varifold n U) : V.weight V.supportInDomainᶜ = 0 :=
  ae_iff.mp (ae_mem_supportInDomain V)

omit [BorelSpace E] in
theorem setIntegral_weight_eq (V : Varifold n U) {A : Set E} (hA : MeasurableSet A)
    {f : E → ℝ} (hf : AEStronglyMeasurable f (V.weight.restrict A)) :
    ∫ x in A, f x ∂V.weight =
      ∫ z in A ×ˢ (univ : Set (Grassmannian n E)), f z.1 ∂V.toMeasure := by
  have hpre : (Prod.fst ⁻¹' A : Set (E × Grassmannian n E)) = A ×ˢ univ := by
    ext z
    simp
  rw [Varifold.weight, Measure.restrict_map measurable_fst hA] at hf ⊢
  rw [integral_map measurable_fst.aemeasurable hf, hpre]

theorem weight_eq_withDensity_of_isVarifoldOf {V : Varifold n U} {M : Set E} {θ : E → ℝ}
    (hV : V.isVarifoldOf M θ) :
    V.weight = ((μHE[n] : Measure E).restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x)) := by
  obtain ⟨-, -, P, hP, -, hVeq⟩ := hV
  rw [Varifold.weight, hVeq, AEMeasurable.map_map_of_aemeasurable
    measurable_fst.aemeasurable (aemeasurable_id'.prodMk hP)]
  exact Measure.map_id'

theorem weight_absolutelyContinuous_of_isRectifiable {V : Varifold n U} (hV : V.isRectifiable) :
    V.weight ≪ (μHE[n] : Measure E) := by
  obtain ⟨M, θ, hMθ⟩ := hV
  rw [weight_eq_withDensity_of_isVarifoldOf hMθ]
  exact (withDensity_absolutelyContinuous _ _).trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

theorem integrableOn_hilbertSchmidtInner_tilt (V : Varifold n U) {K : Set E} (hK : IsCompact K)
    (hKU : K ⊆ U) (T : Submodule ℝ E) :
    IntegrableOn (fun z : E × Grassmannian n E =>
      (z.2.starProjection - T.starProjection).hilbertSchmidtInner
        (z.2.starProjection - T.starProjection)) (K ×ˢ univ) V.toMeasure := by
  have hPc : Continuous fun z : E × Grassmannian n E => z.2.starProjection :=
    Grassmannian.continuous_starProjection.comp continuous_snd
  have hψc : Continuous fun z : E × Grassmannian n E =>
      (z.2.starProjection - T.starProjection).hilbertSchmidtInner
        (z.2.starProjection - T.starProjection) :=
    ContinuousLinearMap.continuous_hilbertSchmidtInner.comp
      ((hPc.sub continuous_const).prodMk (hPc.sub continuous_const))
  refine Measure.integrableOn_of_bounded (M := Module.finrank ℝ E * 2 ^ 2)
    (V.finite_on_compact K hK hKU) hψc.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (hilbertSchmidtInner_self_nonneg _)]
  refine (ContinuousLinearMap.hilbertSchmidtInner_self_le_finrank_mul_norm_sq _).trans ?_
  gcongr
  calc ‖z.2.starProjection - T.starProjection‖ ≤
      ‖z.2.starProjection‖ + ‖T.starProjection‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (Submodule.starProjection_norm_le _)
        (Submodule.starProjection_norm_le _)
    _ = 2 := by norm_num

omit [MeasurableSpace E] [BorelSpace E] in
private theorem tangentialDivergence_smul_const_eq_inner {f : E → ℝ} {e g x : E}
    (S : Grassmannian n E) (hf : HasFDerivAt f (innerSL ℝ g) x) :
    tangentialDivergence (fun y => f y • e) x S =
      inner ℝ (S.starProjection e) (S.starProjection g) := by
  have hp : ∀ u v : E,
      inner ℝ (S.starProjection u) (S.starProjection v) = inner ℝ u (S.starProjection v) := by
    intro u v
    simp only [Grassmannian.starProjection]
    rw [Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ v)]
  have hcomp : (fderiv ℝ (fun y => f y • e) x).toLinearMap ∘ₗ S.starProjection.toLinearMap =
      ((innerSL ℝ g).comp S.starProjection).toLinearMap.smulRight e := by
    rw [(hf.smul_const e).fderiv]
    refine LinearMap.ext fun w => ?_
    simp
  rw [tangentialDivergence, hcomp, LinearMap.trace_smulRight, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, ← hp g e, real_inner_comm]

private theorem integral_tangentialDivergence_smul_localized {V : Varifold n U} {H : E → E}
    (hH : V.hasMeanCurvature H) {φ : E → ℝ} (e : E) {r s R : ℝ} (hφ : ContDiff ℝ 1 φ)
    (hr : 0 < r) (h2r : 2 * r ≤ R) (hrs : r ≤ s) (hsR : s ≤ R)
    (hRU : closedBall (0 : E) R ⊆ U)
    (hspt : ∀ x ∈ V.supportInDomain ∩ closedBall 0 R, x ∈ tsupport φ → ‖x‖ < r) :
    ∫ z in closedBall (0 : E) s ×ˢ (univ : Set (Grassmannian n E)),
        tangentialDivergence (fun y => φ y • e) z.1 z.2 ∂V.toMeasure =
      -∫ x in closedBall (0 : E) s, φ x * inner ℝ e (H x) ∂V.weight := by
  set χ : E → ℝ := Analysis.ballCutoff (0 : E) r (2 * r) with hχ_def
  have hχ : ContDiff ℝ 1 χ := (Analysis.ballCutoff_contDiff (0 : E) r (2 * r)).of_le (by simp)
  have hχ1' : ∀ y : E, ‖y‖ ≤ r → χ y = 1 := fun y hy =>
    Analysis.ballCutoff_eq_one_of_mem_closedBall hr.le (by linarith)
      (by rwa [mem_closedBall, dist_zero_right])
  have hχ0' : ∀ y : E, 2 * r ≤ ‖y‖ → χ y = 0 := fun y hy =>
    Analysis.ballCutoff_eq_zero_of_le_dist hr.le (by linarith) (by rwa [dist_zero_right])
  set X : E → E := fun y => (χ y * φ y) • e with hX_def
  have hX : ContDiff ℝ 1 X := (hχ.mul hφ).smul contDiff_const
  have hX_supp : tsupport X ⊆ closedBall 0 (2 * r) := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    rw [mem_closedBall, dist_zero_right]
    by_contra h
    exact hy (by simp only [hX_def, hχ0' y (by linarith), zero_mul, zero_smul])
  have hXc : HasCompactSupport X :=
    (isCompact_closedBall 0 (2 * r)).of_isClosed_subset (isClosed_tsupport X) hX_supp
  have hXU : tsupport X ⊆ U :=
    hX_supp.trans ((closedBall_subset_closedBall (by linarith)).trans hRU)
  have hfv : V.firstVariation X = -∫ x, inner ℝ (X x) (H x) ∂V.weight :=
    hH.2 ⟨X, hX, hXc, hXU⟩
  have hloc : ∀ (Y Z : E → E) (x : E) (S : Grassmannian n E), Y =ᶠ[𝓝 x] Z →
      tangentialDivergence Y x S = tangentialDivergence Z x S := fun Y Z x S h => by
    simp only [tangentialDivergence, h.fderiv_eq (𝕜 := ℝ)]
  have hzero : ∀ (x : E) (S : Grassmannian n E),
      tangentialDivergence (fun _ => (0 : E)) x S = 0 := fun x S => by
    simp [tangentialDivergence]
  have hpt1 : ∀ x ∈ V.supportInDomain, ∀ S : Grassmannian n E,
      tangentialDivergence X x S = (closedBall (0 : E) s).indicator
        (fun x => tangentialDivergence (fun y => φ y • e) x S) x := by
    intro x hx S
    rcases lt_or_ge ‖x‖ r with h1 | h1
    · have hxs : x ∈ closedBall (0 : E) s := by
        rw [mem_closedBall, dist_zero_right]; linarith
      have hev : X =ᶠ[𝓝 x] fun y => φ y • e := by
        have hxr : x ∈ ball (0 : E) r := by rwa [mem_ball, dist_zero_right]
        filter_upwards [isOpen_ball.mem_nhds hxr] with y hy
        rw [mem_ball, dist_zero_right] at hy
        simp only [hX_def, hχ1' y hy.le, one_mul]
      rw [indicator_of_mem hxs]
      exact hloc _ _ x S hev
    · rcases le_or_gt ‖x‖ R with h2 | h2
      · have hφx : x ∉ tsupport φ := fun h =>
          absurd (hspt x ⟨hx, by rwa [mem_closedBall, dist_zero_right]⟩ h) (not_lt.2 h1)
        have hφ0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hφx
        have hX0 : X =ᶠ[𝓝 x] fun _ => 0 := hφ0.mono fun y hy => by simp [hX_def, hy]
        have hφe0 : (fun y => φ y • e) =ᶠ[𝓝 x] fun _ => 0 :=
          hφ0.mono fun y hy => by simp [hy]
        rw [hloc _ _ x S hX0, hzero]
        by_cases hxs : x ∈ closedBall (0 : E) s
        · rw [indicator_of_mem hxs, hloc _ _ x S hφe0, hzero]
        · rw [indicator_of_notMem hxs]
      · have hxs : x ∉ closedBall (0 : E) s := by
          rw [mem_closedBall, dist_zero_right]; linarith
        have hX0 : X =ᶠ[𝓝 x] fun _ => 0 := by
          have hxR : x ∈ {y : E | R < ‖y‖} := h2
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hxR] with y hy
          have hy' : R < ‖y‖ := hy
          simp [hX_def, hχ0' y (by linarith)]
        rw [indicator_of_notMem hxs, hloc _ _ x S hX0, hzero]
  have hpt2 : ∀ x ∈ V.supportInDomain, inner ℝ (X x) (H x) =
      (closedBall (0 : E) s).indicator (fun x => φ x * inner ℝ e (H x)) x := by
    intro x hx
    rcases lt_or_ge ‖x‖ r with h1 | h1
    · have hxs : x ∈ closedBall (0 : E) s := by
        rw [mem_closedBall, dist_zero_right]; linarith
      rw [indicator_of_mem hxs]
      simp only [hX_def, hχ1' x h1.le, one_mul, real_inner_smul_left]
    · rcases le_or_gt ‖x‖ R with h2 | h2
      · have hφx : x ∉ tsupport φ := fun h =>
          absurd (hspt x ⟨hx, by rwa [mem_closedBall, dist_zero_right]⟩ h) (not_lt.2 h1)
        have hφx0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hφx
        rw [indicator_apply_eq_zero.2 fun _ => by simp only [hφx0, zero_mul]]
        simp [hX_def, hφx0]
      · have hxs : x ∉ closedBall (0 : E) s := by
          rw [mem_closedBall, dist_zero_right]; linarith
        rw [indicator_of_notMem hxs]
        simp [hX_def, hχ0' x (by linarith)]
  calc ∫ z in closedBall (0 : E) s ×ˢ (univ : Set (Grassmannian n E)),
        tangentialDivergence (fun y => φ y • e) z.1 z.2 ∂V.toMeasure
      = ∫ z, (closedBall (0 : E) s ×ˢ (univ : Set (Grassmannian n E))).indicator
          (fun z => tangentialDivergence (fun y => φ y • e) z.1 z.2) z ∂V.toMeasure :=
        (integral_indicator (measurableSet_closedBall.prod MeasurableSet.univ)).symm
    _ = ∫ z, tangentialDivergence X z.1 z.2 ∂V.toMeasure := by
        refine integral_congr_ae ((ae_fst_mem_supportInDomain V).mono fun z hz => ?_)
        dsimp only
        rw [hpt1 z.1 hz z.2]
        by_cases h : z.1 ∈ closedBall (0 : E) s <;> simp [Set.indicator, Set.mem_prod, h]
    _ = -∫ x, inner ℝ (X x) (H x) ∂V.weight := hfv
    _ = -∫ x, (closedBall (0 : E) s).indicator
          (fun x => φ x * inner ℝ e (H x)) x ∂V.weight := by
        rw [integral_congr_ae ((ae_mem_supportInDomain V).mono fun x hx => hpt2 x hx)]
    _ = -∫ x in closedBall (0 : E) s, φ x * inner ℝ e (H x) ∂V.weight := by
        rw [integral_indicator measurableSet_closedBall]

private theorem abs_setIntegral_le_of_localized_comparison {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (B B' G G' : Set X) (Φ φ ψ : X → ℝ) (M : ℝ) (m : ℝ≥0∞) (hM : 0 ≤ M)
    (hG : MeasurableSet G) (hG' : MeasurableSet G') (hG'B : G' ⊆ B) (hG'B' : G' ⊆ B')
    (hΦ : IntegrableOn Φ B μ) (hΦM : ∀ x, |Φ x| ≤ M) (hΦ0 : ∀ x ∈ (B \ G') ∩ G, Φ x = 0)
    (hμm : μ ((B \ G') \ G) ≤ m) (hm : m < ⊤) (hφ : AEStronglyMeasurable φ (μ.restrict G'))
    (hψ : IntegrableOn ψ B' μ) (hψ0 : ∀ x, 0 ≤ ψ x)
    (hcmp : ∀ᵐ x ∂μ, x ∈ G' → |Φ x - φ x| ≤ M * ψ x) :
    |∫ x in G', φ x ∂μ| ≤ |∫ x in B, Φ x ∂μ| + M * m.toReal + M * ∫ x in B', ψ x ∂μ := by
  have h1 : ∫ x in B ∩ G', Φ x ∂μ + ∫ x in B \ G', Φ x ∂μ = ∫ x in B, Φ x ∂μ :=
    integral_inter_add_sdiff hG' hΦ
  rw [inter_eq_right.mpr hG'B] at h1
  have h2 : ∫ x in (B \ G') ∩ G, Φ x ∂μ + ∫ x in (B \ G') \ G, Φ x ∂μ =
      ∫ x in B \ G', Φ x ∂μ :=
    integral_inter_add_sdiff hG (hΦ.mono_set sdiff_subset)
  rw [setIntegral_eq_zero_of_forall_eq_zero hΦ0, zero_add] at h2
  have h4 : |∫ x in (B \ G') \ G, Φ x ∂μ| ≤ M * m.toReal := by
    have h := norm_setIntegral_le_of_norm_le_const (hμm.trans_lt hm)
      (fun x _ => (Real.norm_eq_abs (Φ x)).le.trans (hΦM x))
    rw [Real.norm_eq_abs, measureReal_def] at h
    exact h.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hm.ne hμm) hM)
  have hΦG' : Integrable Φ (μ.restrict G') := (hΦ.mono_set hG'B).integrable
  have hψG' : Integrable (fun x => M * ψ x) (μ.restrict G') :=
    (hψ.mono_set hG'B').integrable.const_mul M
  have hae : ∀ᵐ x ∂μ.restrict G', ‖Φ x - φ x‖ ≤ M * ψ x := by
    rw [ae_restrict_iff' hG']
    filter_upwards [hcmp] with x hx hxG'
    rw [Real.norm_eq_abs]
    exact hx hxG'
  have hdiff : Integrable (fun x => Φ x - φ x) (μ.restrict G') :=
    hψG'.mono' (hΦG'.aestronglyMeasurable.sub hφ) hae
  have hφG' : Integrable φ (μ.restrict G') :=
    (hΦG'.sub hdiff).congr (Eventually.of_forall fun x => sub_sub_cancel (Φ x) (φ x))
  have h6 : |∫ x in G', Φ x ∂μ - ∫ x in G', φ x ∂μ| ≤ M * ∫ x in B', ψ x ∂μ := by
    rw [← integral_sub hΦG' hφG', ← Real.norm_eq_abs]
    calc ‖∫ x in G', (Φ x - φ x) ∂μ‖ ≤ ∫ x in G', M * ψ x ∂μ :=
          norm_integral_le_of_norm_le hψG' hae
      _ = M * ∫ x in G', ψ x ∂μ := integral_const_mul M _
      _ ≤ M * ∫ x in B', ψ x ∂μ :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hψ (Eventually.of_forall hψ0)
            (Eventually.of_forall hG'B')) hM
  obtain ⟨h4l, h4r⟩ := abs_le.mp h4
  obtain ⟨h6l, h6r⟩ := abs_le.mp h6
  have := le_abs_self (∫ x in B, Φ x ∂μ)
  have := neg_abs_le (∫ x in B, Φ x ∂μ)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Varifold

section GraphVarifold

variable {n ℓ : ℕ} {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}

private theorem abs_setIntegral_inner_vertical_le (hn : 1 ≤ n) {V : Varifold n U}
    {H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))}
    (hH : V.hasMeanCurvature H) {σ : ℝ} (hσ : 0 < σ) (hσU : closedBall 0 σ ⊆ U)
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    (hheight : ∀ x ∈ V.supportInDomain ∩ closedBall 0 σ,
      infDist x (rotatedPlane q : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ σ / 16)
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζσ : tsupport ζ ⊆ ball 0 (σ / 4))
    {M : ℝ} (hM : ∀ x, ‖gradient ζ x‖ ≤ M) (j : Fin ℓ) :
    |∫ z in closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (σ / 2) ×ˢ
        (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))),
        inner ℝ (z.2.starProjection (q (EuclideanSpace.finAddEquivProd.symm
          (0, EuclideanSpace.single j (1 : ℝ)))))
          (z.2.starProjection (q (EuclideanSpace.finAddEquivProd.symm
            (gradient ζ (EuclideanSpace.finAddEquivProd (q.symm z.1)).1, 0)))) ∂V.toMeasure| ≤
      M * (σ / 4) * ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (σ / 2),
        ‖H x‖ ∂V.weight := by
  have ha : Continuous fun y : EuclideanSpace ℝ (Fin (n + ℓ)) =>
      (EuclideanSpace.finAddEquivProd (q.symm y)).1 :=
    continuous_fst.comp (EuclideanSpace.finAddEquivProd.continuous.comp q.symm.continuous)
  have hζ' : ContDiff ℝ 1 fun y : EuclideanSpace ℝ (Fin (n + ℓ)) =>
      ζ (EuclideanSpace.finAddEquivProd (q.symm y)).1 :=
    hζ.comp (contDiff_fst.comp (EuclideanSpace.finAddEquivProd.contDiff.comp q.symm.contDiff))
  have hζd : Differentiable ℝ ζ := hζ.differentiable one_ne_zero
  have hdiv : ∀ z : EuclideanSpace ℝ (Fin (n + ℓ)) × Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))),
      inner ℝ (z.2.starProjection (q (EuclideanSpace.finAddEquivProd.symm
          (0, EuclideanSpace.single j (1 : ℝ)))))
        (z.2.starProjection (q (EuclideanSpace.finAddEquivProd.symm
          (gradient ζ (EuclideanSpace.finAddEquivProd (q.symm z.1)).1, 0)))) =
      tangentialDivergence (fun y => ζ (EuclideanSpace.finAddEquivProd (q.symm y)).1 •
        q (EuclideanSpace.finAddEquivProd.symm (0, EuclideanSpace.single j (1 : ℝ)))) z.1 z.2 :=
    fun z => (tangentialDivergence_smul_const_eq_inner z.2
      (hasFDerivAt_comp_fst_finAddEquivProd q z.1 (hζd _))).symm
  have hloc : ∀ x ∈ V.supportInDomain ∩ closedBall 0 σ,
      x ∈ tsupport (fun y : EuclideanSpace ℝ (Fin (n + ℓ)) =>
        ζ (EuclideanSpace.finAddEquivProd (q.symm y)).1) →
      ‖x‖ < 5 * σ / 16 := by
    intro x hx hxζ
    have h₁ : ‖(EuclideanSpace.finAddEquivProd (q.symm x)).1‖ < σ / 4 :=
      mem_ball_zero_iff.1 (hζσ (tsupport_comp_subset_preimage ζ ha hxζ))
    linarith [hheight x hx, norm_le_norm_fst_add_infDist_rotatedPlane q x]
  simp only [hdiv]
  rw [integral_tangentialDivergence_smul_localized hH _ hζ' (r := 5 * σ / 16) (s := σ / 2)
      (R := σ) (by positivity) (by linarith) (by linarith) (by linarith) hσU hloc, abs_neg,
    ← Real.norm_eq_abs, ← integral_const_mul]
  have hζM : ∀ y, |ζ y| ≤ M * (σ / 4) :=
    abs_le_mul_of_tsupport_subset_ball hn (by positivity) hζd hζσ hM
  have he : ‖q (EuclideanSpace.finAddEquivProd.symm
      ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single j (1 : ℝ)))‖ = 1 := by
    rw [q.norm_map, ← Real.sqrt_sq (norm_nonneg _), norm_sq_finAddEquivProd_symm]
    simp
  have hH' : IntegrableOn H (closedBall 0 (σ / 2)) V.weight :=
    hH.1.integrableOn_compact_subset ((closedBall_subset_closedBall (by linarith)).trans hσU)
      (isCompact_closedBall 0 _)
  refine norm_integral_le_of_norm_le (hH'.norm.const_mul _) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hζM _) ((abs_real_inner_le_norm _ _).trans_eq (by rw [he, one_mul]))
    (abs_nonneg _) ((abs_nonneg _).trans (hζM 0))

private theorem lipschitzOnWith_ball_calculus
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)} {K : ℝ≥0} {R : ℝ}
    (hf : LipschitzOnWith K f (closedBall 0 R)) :
    MeasurableSet (ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ {x | ¬DifferentiableAt ℝ f x}) ∧
      volume (ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ {x | ¬DifferentiableAt ℝ f x}) = 0 ∧
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖fderiv ℝ f x‖ ≤ K ∧
        (DifferentiableAt ℝ f x → ∀ (j : Fin ℓ) (v : EuclideanSpace ℝ (Fin n)),
          inner ℝ (gradient (fun y => f y j) x) v = fderiv ℝ f x v j) := by
  refine ⟨measurableSet_ball.inter (measurableSet_of_differentiableAt ℝ f).compl, ?_, ?_⟩
  · have hae := (hf.mono ball_subset_closedBall).ae_differentiableWithinAt_of_mem
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with x hx hxZ
    exact hxZ.2 ((hx hxZ.1).differentiableAt (isOpen_ball.mem_nhds hxZ.1))
  · intro x hx
    refine ⟨norm_fderiv_le_of_lipschitzOn ℝ
      (mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall) hf, ?_⟩
    intro hfx j v
    have hd : HasFDerivAt (fun y => f y j)
        ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] ℝ).comp (fderiv ℝ f x)) x :=
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] ℝ).hasFDerivAt.comp x
        hfx.hasFDerivAt
    rw [inner_gradient_left, hd.fderiv]
    rfl

private theorem weight_image_graphOver_nondifferentiable_eq_zero {V : Varifold n U}
    (hV : V.isRectifiable)
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)} {σ : ℝ}
    (hf : LipschitzOnWith 1 f (closedBall 0 (σ / 2)))
    (hZ0 : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 2) ∩
      {x | ¬DifferentiableAt ℝ f x}) = 0) :
    V.weight (q '' graphOver f (ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 2) ∩
      {x | ¬DifferentiableAt ℝ f x})) = 0 := by
  apply weight_absolutelyContinuous_of_isRectifiable hV
  have hF : LipschitzOnWith 2 (fun x => q (EuclideanSpace.finAddEquivProd.symm (x, f x)))
      (closedBall 0 (σ / 2)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hfxy : ‖f x - f y‖ ≤ ‖x - y‖ := by
      simpa [dist_eq_norm] using hf.dist_le_mul x hx y hy
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map, ← map_sub]
    change ‖(EuclideanSpace.finAddEquivProd.symm (x - y, f x - f y) :
      EuclideanSpace ℝ (Fin (n + ℓ)))‖ ≤ ((2 : ℝ≥0) : ℝ) * ‖x - y‖
    have h := norm_sq_finAddEquivProd_symm (x - y) (f x - f y)
    have h2 : ‖(EuclideanSpace.finAddEquivProd.symm (x - y, f x - f y) :
        EuclideanSpace ℝ (Fin (n + ℓ)))‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
      rw [h]
      nlinarith [norm_nonneg (f x - f y), norm_nonneg (x - y)]
    rw [NNReal.coe_ofNat]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2
  have hF' : LipschitzOnWith 2 (fun x => q (EuclideanSpace.finAddEquivProd.symm (x, f x)))
      (ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 2) ∩ {x | ¬DifferentiableAt ℝ f x}) :=
    hF.mono (inter_subset_left.trans ball_subset_closedBall)
  have hle := hF'.euclideanHausdorffMeasure_image_le n
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume n, hZ0, mul_zero] at hle
  rw [graphOver, image_image]
  exact le_antisymm hle bot_le

theorem abs_setIntegral_inner_gradient_graph_le (hn : 1 ≤ n) {V : Varifold n U}
    (hV : V.isRectifiable)
    {H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))}
    (hH : V.hasMeanCurvature H) {σ : ℝ} (hσ : 0 < σ) (hσU : closedBall 0 σ ⊆ U)
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)}
    (hf : LipschitzOnWith 1 f (closedBall 0 (σ / 2)))
    (hfb : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (σ / 2), ‖f x‖ ≤ σ / 16)
    (hdist : ∀ x ∈ V.supportInDomain ∩ closedBall 0 σ,
      infDist x (rotatedPlane q : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ σ / 16)
    (htan : ∀ᵐ z ∂V.toMeasure, ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 2),
      z.1 = q (EuclideanSpace.finAddEquivProd.symm (x', f x')) → DifferentiableAt ℝ f x' →
        z.2.toSubmodule = Submodule.span ℝ
          (Set.range fun v => q (EuclideanSpace.finAddEquivProd.symm (v, fderiv ℝ f x' v))))
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζs : tsupport ζ ⊆ ball 0 (σ / 4))
    {M : ℝ} (hM : ∀ x, ‖gradient ζ x‖ ≤ M) (j : Fin ℓ) :
    |∫ x in q '' graphOver f (ball 0 (σ / 4)),
        inner ℝ (gradient (fun y => f y j) (EuclideanSpace.finAddEquivProd (q.symm x)).1)
          (gradient ζ (EuclideanSpace.finAddEquivProd (q.symm x)).1) ∂V.weight| ≤
      M * (V.weight (closedBall 0 (σ / 2) ∩
          (V.supportInDomain \ q '' graphOver f (closedBall 0 (σ / 2))))).toReal +
        M * ∫ z in closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) σ ×ˢ
            (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))),
          (z.2.starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner
            (z.2.starProjection - (rotatedPlane q).starProjection) ∂V.toMeasure +
        M * (σ / 4) * ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (σ / 2),
          ‖H x‖ ∂V.weight := by
  obtain ⟨hZm, hZ0, hDf⟩ := lipschitzOnWith_ball_calculus hf
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hac : Continuous fun z : EuclideanSpace ℝ (Fin (n + ℓ)) =>
      (EuclideanSpace.finAddEquivProd (q.symm z)).1 :=
    continuous_fst.comp ((ContinuousLinearEquiv.continuous _).comp q.symm.continuous)
  have hagp : ∀ (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin ℓ)),
      (EuclideanSpace.finAddEquivProd (q.symm (q (EuclideanSpace.finAddEquivProd.symm (x, y))))).1
        = x := by
    intro x y
    simp
  have hproj : ∀ (S : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))
      (v : EuclideanSpace ℝ (Fin (n + ℓ))), ‖S.starProjection v‖ ≤ ‖v‖ := by
    intro S v
    calc ‖S.starProjection v‖ ≤ ‖S.starProjection‖ * ‖v‖ := S.starProjection.le_opNorm v
      _ ≤ 1 * ‖v‖ := by
          gcongr
          exact Submodule.starProjection_norm_le _
      _ = ‖v‖ := one_mul _
  have hgp0 : ∀ w : EuclideanSpace ℝ (Fin n),
      ‖q (EuclideanSpace.finAddEquivProd.symm (w, (0 : EuclideanSpace ℝ (Fin ℓ))))‖ = ‖w‖ := by
    intro w
    have h := norm_sq_finAddEquivProd_symm (ℓ := ℓ) w 0
    rw [norm_zero, zero_pow two_ne_zero, add_zero] at h
    rw [LinearIsometryEquiv.norm_map]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
  have he : ‖q (EuclideanSpace.finAddEquivProd.symm
      ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single j (1 : ℝ)))‖ = 1 := by
    rw [q.norm_map, ← Real.sqrt_sq (norm_nonneg _), norm_sq_finAddEquivProd_symm]
    simp
  have hBσ : closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (σ / 2) ⊆ closedBall 0 σ :=
    closedBall_subset_closedBall (by linarith)
  have hμB : V.toMeasure (closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (σ / 2) ×ˢ
      (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))))) < ⊤ :=
    (V.finite_on_compact _ (isCompact_closedBall 0 _) (hBσ.trans hσU)).lt_top
  have hμBσ : V.toMeasure (closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) σ ×ˢ
      (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))))) < ⊤ :=
    (V.finite_on_compact _ (isCompact_closedBall 0 _) hσU).lt_top
  have hΓm : MeasurableSet (q '' graphOver f (closedBall 0 (σ / 2))) :=
    (isCompact_image_graphOver q hf.continuousOn).measurableSet
  have hΓ'm : MeasurableSet (q '' graphOver f (ball 0 (σ / 4))) :=
    measurableSet_image_graphOver_ball q hf.continuousOn (by linarith)
  have hΓ'B : q '' graphOver f (ball 0 (σ / 4)) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (σ / 2) := by
    rintro _ ⟨_, ⟨x', hx', rfl⟩, rfl⟩
    have hx'n : ‖x'‖ < σ / 4 := mem_ball_zero_iff.mp hx'
    have hfx : ‖f x'‖ ≤ σ / 16 :=
      hfb x' (ball_subset_closedBall (ball_subset_ball (by linarith) hx'))
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    have h2 : ‖(EuclideanSpace.finAddEquivProd.symm (x', f x') :
        EuclideanSpace ℝ (Fin (n + ℓ)))‖ ^ 2 ≤ (σ / 2) ^ 2 := by
      rw [norm_sq_finAddEquivProd_symm]
      nlinarith [mul_le_mul hx'n.le hx'n.le (norm_nonneg _) (by linarith),
        mul_le_mul hfx hfx (norm_nonneg _) (by linarith), sq_nonneg σ]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).mp h2
  have hgrad : Continuous (gradient ζ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hζ.continuous_fderiv one_ne_zero)
  have hgcont : Continuous fun x : EuclideanSpace ℝ (Fin (n + ℓ)) =>
      q (EuclideanSpace.finAddEquivProd.symm
        (gradient ζ (EuclideanSpace.finAddEquivProd (q.symm x)).1,
          (0 : EuclideanSpace ℝ (Fin ℓ)))) :=
    q.continuous.comp (EuclideanSpace.finAddEquivProd.symm.continuous.comp
      ((hgrad.comp hac).prodMk continuous_const))
  have hPc : Continuous fun z : EuclideanSpace ℝ (Fin (n + ℓ)) ×
      Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))) => z.2.starProjection :=
    Grassmannian.continuous_starProjection.comp continuous_snd
  have hΦint : IntegrableOn (fun z : EuclideanSpace ℝ (Fin (n + ℓ)) ×
        Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))) =>
      inner ℝ (z.2.starProjection (q (EuclideanSpace.finAddEquivProd.symm
          (0, EuclideanSpace.single j (1 : ℝ)))))
        (z.2.starProjection (q (EuclideanSpace.finAddEquivProd.symm
          (gradient ζ (EuclideanSpace.finAddEquivProd (q.symm z.1)).1, 0)))))
      (closedBall 0 (σ / 2) ×ˢ univ) V.toMeasure := by
    refine Measure.integrableOn_of_bounded (M := M) hμB.ne
      ((hPc.clm_apply continuous_const).inner
        (hPc.clm_apply (hgcont.comp continuous_fst))).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    calc _ ≤ _ := abs_real_inner_le_norm _ _
      _ ≤ ‖q (EuclideanSpace.finAddEquivProd.symm
            ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single j (1 : ℝ)))‖ *
          ‖q (EuclideanSpace.finAddEquivProd.symm
            (gradient ζ (EuclideanSpace.finAddEquivProd (q.symm z.1)).1,
              (0 : EuclideanSpace ℝ (Fin ℓ))))‖ :=
          mul_le_mul (hproj _ _) (hproj _ _) (norm_nonneg _) (norm_nonneg _)
      _ ≤ 1 * M := by
          rw [he, hgp0]
          exact mul_le_mul_of_nonneg_left (hM _) zero_le_one
      _ = M := one_mul M
  have hΦle : ∀ z : EuclideanSpace ℝ (Fin (n + ℓ)) ×
      Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))),
      |inner ℝ (z.2.starProjection (q (EuclideanSpace.finAddEquivProd.symm
          (0, EuclideanSpace.single j (1 : ℝ)))))
        (z.2.starProjection (q (EuclideanSpace.finAddEquivProd.symm
          (gradient ζ (EuclideanSpace.finAddEquivProd (q.symm z.1)).1, 0))))| ≤ M := by
    intro z
    calc _ ≤ _ := abs_real_inner_le_norm _ _
      _ ≤ ‖q (EuclideanSpace.finAddEquivProd.symm
            ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single j (1 : ℝ)))‖ *
          ‖q (EuclideanSpace.finAddEquivProd.symm
            (gradient ζ (EuclideanSpace.finAddEquivProd (q.symm z.1)).1,
              (0 : EuclideanSpace ℝ (Fin ℓ))))‖ :=
          mul_le_mul (hproj _ _) (hproj _ _) (norm_nonneg _) (norm_nonneg _)
      _ ≤ 1 * M := by
          rw [he, hgp0]
          exact mul_le_mul_of_nonneg_left (hM _) zero_le_one
      _ = M := one_mul M
  have hΦzero : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (σ / 2) ×ˢ
        (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))) \
        (q '' graphOver f (ball 0 (σ / 4))) ×ˢ univ) ∩
      (q '' graphOver f (closedBall 0 (σ / 2))) ×ˢ univ,
      inner ℝ (z.2.starProjection (q (EuclideanSpace.finAddEquivProd.symm
          (0, EuclideanSpace.single j (1 : ℝ)))))
        (z.2.starProjection (q (EuclideanSpace.finAddEquivProd.symm
          (gradient ζ (EuclideanSpace.finAddEquivProd (q.symm z.1)).1, 0)))) = 0 := by
    rintro ⟨x, S⟩ ⟨⟨-, hxG'⟩, hxG⟩
    obtain ⟨_, ⟨x', -, rfl⟩, rfl⟩ := hxG.1
    have hx' : x' ∉ tsupport ζ := fun h => hxG' ⟨⟨_, ⟨x', hζs h, rfl⟩, rfl⟩, mem_univ _⟩
    have hgrad0 : gradient ζ x' = 0 := by
      rw [gradient, fderiv_of_notMem_tsupport ℝ hx', map_zero]
    simp only
    rw [hagp, hgrad0, show ((0 : EuclideanSpace ℝ (Fin n)), (0 : EuclideanSpace ℝ (Fin ℓ))) = 0
      from rfl, map_zero, map_zero, map_zero, inner_zero_right]
  have hset : (closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (σ / 2) ×ˢ
        (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))) \
        (q '' graphOver f (ball 0 (σ / 4))) ×ˢ univ) \
      (q '' graphOver f (closedBall 0 (σ / 2))) ×ˢ univ =
      ((closedBall 0 (σ / 2) \ q '' graphOver f (ball 0 (σ / 4))) \
        q '' graphOver f (closedBall 0 (σ / 2))) ×ˢ univ := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_univ, and_true]
  have hmle : V.toMeasure ((closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (σ / 2) ×ˢ
        (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))) \
        (q '' graphOver f (ball 0 (σ / 4))) ×ˢ univ) \
      (q '' graphOver f (closedBall 0 (σ / 2))) ×ˢ univ) ≤
      V.weight (closedBall 0 (σ / 2) ∩
        (V.supportInDomain \ q '' graphOver f (closedBall 0 (σ / 2)))) := by
    rw [hset, ← V.weight_apply ((measurableSet_closedBall.diff hΓ'm).diff hΓm)]
    calc _ ≤ V.weight ((closedBall 0 (σ / 2) ∩
          (V.supportInDomain \ q '' graphOver f (closedBall 0 (σ / 2)))) ∪
            V.supportInDomainᶜ) := by
          refine measure_mono fun x hx => ?_
          by_cases hs : x ∈ V.supportInDomain
          · exact Or.inl ⟨hx.1.1, hs, hx.2⟩
          · exact Or.inr hs
      _ ≤ _ + V.weight V.supportInDomainᶜ := measure_union_le _ _
      _ = _ := by rw [weight_compl_supportInDomain, add_zero]
  have hmlt : V.weight (closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (σ / 2) ∩
      (V.supportInDomain \ q '' graphOver f (closedBall 0 (σ / 2)))) < ⊤ := by
    refine (measure_mono inter_subset_left).trans_lt ?_
    rw [V.weight_apply measurableSet_closedBall]
    exact hμB
  have hφmeas : Measurable fun x : EuclideanSpace ℝ (Fin (n + ℓ)) =>
      inner ℝ (gradient (fun y => f y j) (EuclideanSpace.finAddEquivProd (q.symm x)).1)
        (gradient ζ (EuclideanSpace.finAddEquivProd (q.symm x)).1) := by
    have h1 : Measurable (gradient fun y => f y j) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp
        (measurable_fderiv ℝ _)
    exact Continuous.measurable2 (c := fun a b : EuclideanSpace ℝ (Fin n) => inner ℝ a b)
      continuous_inner (h1.comp hac.measurable) (hgrad.measurable.comp hac.measurable)
  have hψint := integrableOn_hilbertSchmidtInner_tilt V (isCompact_closedBall 0 σ) hσU
    (rotatedPlane q)
  have hZnull := weight_image_graphOver_nondifferentiable_eq_zero hV q hf hZ0
  have hae : ∀ᵐ z ∂V.toMeasure, z ∈ (q '' graphOver f (ball 0 (σ / 4))) ×ˢ
        (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))) →
      |inner ℝ (z.2.starProjection (q (EuclideanSpace.finAddEquivProd.symm
          (0, EuclideanSpace.single j (1 : ℝ)))))
        (z.2.starProjection (q (EuclideanSpace.finAddEquivProd.symm
          (gradient ζ (EuclideanSpace.finAddEquivProd (q.symm z.1)).1, 0)))) -
        inner ℝ (gradient (fun y => f y j) (EuclideanSpace.finAddEquivProd (q.symm z.1)).1)
          (gradient ζ (EuclideanSpace.finAddEquivProd (q.symm z.1)).1)| ≤
        M * (z.2.starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner
          (z.2.starProjection - (rotatedPlane q).starProjection) := by
    filter_upwards [htan, ae_of_ae_map measurable_fst.aemeasurable
      (measure_eq_zero_iff_ae_notMem.mp hZnull)] with z hzt hzZ hzG'
    obtain ⟨_, ⟨x', hx', rfl⟩, hz1⟩ := hzG'.1
    have hx'2 : x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 2) :=
      ball_subset_ball (by linarith) hx'
    have hd : DifferentiableAt ℝ f x' := by
      by_contra hnd
      exact hzZ ⟨_, ⟨x', ⟨hx'2, hnd⟩, rfl⟩, hz1⟩
    obtain ⟨hD1, hgradf⟩ := hDf x' hx'2
    have hD : ‖fderiv ℝ f x'‖ ≤ 1 := by exact_mod_cast hD1
    have hTA := abs_inner_graphPlane_sub_inner_le q (fderiv ℝ f x') hD j _
      (gradient ζ x') (hgradf hd j)
    have hz2 := hzt x' hx'2 hz1.symm hd
    have hcongr : ∀ (K K' : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))))
        [K.HasOrthogonalProjection] [K'.HasOrthogonalProjection], K = K' →
          K.starProjection = K'.starProjection := by
      intro K K' _ _ h
      subst h
      rfl
    have hz2' : z.2.starProjection = (Submodule.span ℝ (Set.range fun v =>
        q (EuclideanSpace.finAddEquivProd.symm (v, fderiv ℝ f x' v)))).starProjection :=
      hcongr _ _ hz2
    rw [← hz1, hagp, hz2']
    exact hTA.trans ((mul_le_mul_of_nonneg_left (hM _)
      (hilbertSchmidtInner_self_nonneg _)).trans_eq (mul_comm _ _))
  have hcmp := abs_setIntegral_le_of_localized_comparison V.toMeasure
    (closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (σ / 2) ×ˢ univ) (closedBall 0 σ ×ˢ univ)
    ((q '' graphOver f (closedBall 0 (σ / 2))) ×ˢ univ)
    ((q '' graphOver f (ball 0 (σ / 4))) ×ˢ univ)
    _ (fun z => inner ℝ (gradient (fun y => f y j) (EuclideanSpace.finAddEquivProd (q.symm z.1)).1)
      (gradient ζ (EuclideanSpace.finAddEquivProd (q.symm z.1)).1)) _ M _ hM0
    (hΓm.prod MeasurableSet.univ) (hΓ'm.prod MeasurableSet.univ) (prod_mono hΓ'B subset_rfl)
    (prod_mono (hΓ'B.trans hBσ) subset_rfl) hΦint hΦle hΦzero hmle hmlt
    (hφmeas.comp measurable_fst).aestronglyMeasurable hψint
    (fun _ => hilbertSchmidtInner_self_nonneg _) hae
  have hfv := abs_setIntegral_inner_vertical_le hn hH hσ hσU q hdist hζ hζs hM j
  rw [setIntegral_weight_eq V hΓ'm hφmeas.aestronglyMeasurable]
  linarith

end GraphVarifold

end DifferentialGeometry.Analysis.GeometricMeasure.Allard

end
