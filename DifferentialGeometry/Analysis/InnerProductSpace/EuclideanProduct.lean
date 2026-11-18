module

public import DifferentialGeometry.Analysis.InnerProductSpace.EuclideanOne
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.IsometricSMul

@[expose] public section

set_option autoImplicit false

namespace EuclideanSpace

noncomputable def finSuccProdIsometry (k : ℕ) :
    EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin k) × ℝ) :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin k ⊕ Fin 1 => ℝ))).trans
      (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ _)
        (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm)

theorem norm_smul_single_zero_sub_sub_smul_single_zero (s a r : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    ‖s • EuclideanSpace.single (0 : Fin 1) a - v - s • EuclideanSpace.single (0 : Fin 1) r‖ =
      |s * a - v 0 - s * r| := by
  have h : s • EuclideanSpace.single (0 : Fin 1) a - v - s • EuclideanSpace.single (0 : Fin 1) r =
      EuclideanSpace.single (0 : Fin 1) (s * a - s * r) - v := by
    ext m
    fin_cases m
    simp
    ring
  rw [h, DifferentialGeometry.Analysis.norm_single_sub]
  congr 1
  ring

theorem norm_smul_single_zero_sub (s d : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    ‖s • EuclideanSpace.single (0 : Fin 1) d - v‖ = |s * d - v 0| := by
  have h : s • EuclideanSpace.single (0 : Fin 1) d = EuclideanSpace.single (0 : Fin 1) (s * d) := by
    ext m
    fin_cases m
    simp
  rw [h, DifferentialGeometry.Analysis.norm_single_sub]

theorem norm_euclideanProj_le {κ : Type*} [Fintype κ] (o : κ) :
    ‖(EuclideanSpace.proj o : EuclideanSpace ℝ κ →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact PiLp.norm_apply_le x o

theorem single_zero_mul_sub_clm_sub_single_zero_mul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (A : F →L[ℝ] EuclideanSpace ℝ (Fin 1)) (r a c : ℝ) (u : F) :
    EuclideanSpace.single (0 : Fin 1) (r * a) - A u - EuclideanSpace.single 0 (r * c) =
      EuclideanSpace.single 0 (r * (a - c)) - A u := by
  ext m
  fin_cases m
  simp
  ring

theorem norm_proj_zero_comp_le (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
    (hA : ‖A‖ ≤ 1) :
    ‖(EuclideanSpace.proj (0 : Fin 1)).comp A‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h : ‖(EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]
      exact PiLp.norm_apply_le x 0
  nlinarith [norm_nonneg A, norm_nonneg (EuclideanSpace.proj (0 : Fin 1) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)]

theorem abs_mul_sub_proj_zero_sub_mul_le_of_norm_le {s c r ε : ℝ}
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1)) (v : EuclideanSpace ℝ (Fin 2))
    (h : ‖s • EuclideanSpace.single (0 : Fin 1) c - A v -
      s • EuclideanSpace.single (0 : Fin 1) r‖ ≤ ε) :
    |s * c - (EuclideanSpace.proj (0 : Fin 1)).comp A v - s * r| ≤ ε := by
  rw [norm_smul_single_zero_sub_sub_smul_single_zero] at h
  exact h

theorem abs_mul_sub_proj_zero_le_of_norm_smul_single_le {s d ε : ℝ}
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1)) (u : EuclideanSpace ℝ (Fin 2))
    (h : ‖s • EuclideanSpace.single (0 : Fin 1) d - A u‖ ≤ ε) :
    |s * d - (EuclideanSpace.proj (0 : Fin 1)).comp A u| ≤ ε := by
  rw [norm_smul_single_zero_sub] at h
  exact h

theorem abs_mul_sub_proj_zero_sub_mul_le_of_norm_single_le {s r ri ε : ℝ}
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1)) (v : EuclideanSpace ℝ (Fin 2))
    (h : ‖EuclideanSpace.single (0 : Fin 1) (s * (r - ri)) - A v‖ ≤ ε) :
    |s * r - (EuclideanSpace.proj (0 : Fin 1)).comp A v - s * ri| ≤ ε := by
  rw [DifferentialGeometry.Analysis.norm_single_sub] at h
  have he : s * r - (EuclideanSpace.proj (0 : Fin 1)).comp A v - s * ri =
      s * (r - ri) - A v 0 := by
    change s * r - A v 0 - s * ri = _
    ring
  rw [he]
  exact h

theorem abs_proj_zero_le_norm (v : EuclideanSpace ℝ (Fin 2)) :
    |EuclideanSpace.proj (0 : Fin 2) v| ≤ ‖v‖ := by
  have h := PiLp.norm_apply_le v (0 : Fin 2)
  rw [Real.norm_eq_abs] at h
  exact h

theorem single_zero_eq_toLp_const (t : ℝ) :
    EuclideanSpace.single (0 : Fin 1) t = WithLp.toLp 2 (Function.const (Fin 1) t) := by
  ext a
  fin_cases a
  simp

theorem smulRight_single_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] ℝ) (v : V) :
    L.smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) v = EuclideanSpace.single 0 (L v) := by
  ext k
  fin_cases k
  simp

theorem single_zero_sub (a b : ℝ) :
    EuclideanSpace.single (0 : Fin 1) a - EuclideanSpace.single 0 b =
      EuclideanSpace.single 0 (a - b) := by
  ext m
  fin_cases m
  simp

end EuclideanSpace

namespace IsometryEquiv

universe u
variable {X : Type u} [MetricSpace X]

theorem exists_pointed_euclidean_of_l2_real_product {k : ℕ}
    (e : X ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin k) × ℝ)) (p : X) :
    ∃ F : X ≃ᵢ EuclideanSpace ℝ (Fin (k + 1)), F p = 0 := by
  let f := e.trans (EuclideanSpace.finSuccProdIsometry k).symm.toIsometryEquiv
  exact ⟨f.trans (IsometryEquiv.subRight (f p)), sub_self _⟩

theorem exists_pointed_successor_splitting_of_l2_real_product {k : ℕ}
    (e : X ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin k) × ℝ)) (p : X) :
    ∃ (Z : Type u) (m : MetricSpace Z), letI := m
      ∃ (z : Z) (F : X ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin (k + 1)) × Z)),
        F p = WithLp.toLp 2 (0, z) := by
  obtain ⟨f, hf⟩ := e.exists_pointed_euclidean_of_l2_real_product p
  let Z := {x : X // x = p}
  let z : Z := ⟨p, rfl⟩
  let : Unique Z := ⟨⟨z⟩, fun x => Subtype.ext x.property⟩
  let F := f.trans (IsometryEquiv.withLpProdUnique 2 (EuclideanSpace ℝ (Fin (k + 1))) Z).symm
  refine ⟨Z, inferInstance, z, F, ?_⟩
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact hf
  · exact Subsingleton.elim _ _

end IsometryEquiv
