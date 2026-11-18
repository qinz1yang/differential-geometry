module

public import Mathlib.LinearAlgebra.Orientation
public import DifferentialGeometry.External.CanonicalTopology.LinearAlgebra.Orientation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

@[expose] public section

namespace LinearEquiv

variable {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E] [Module.Free R E]

theorem det_neg_eq_neg_one_of_odd (hodd : Odd (Module.finrank R E)) :
    LinearMap.det ((LinearEquiv.neg R : E ≃ₗ[R] E).toLinearMap) = -1 := by
  change LinearMap.det (-LinearMap.id : E →ₗ[R] E) = -1
  rw [← neg_one_smul R (LinearMap.id : E →ₗ[R] E), LinearMap.det_smul, LinearMap.det_id, mul_one]
  exact hodd.neg_one_pow


theorem det_linearIsometryEquiv_eq_one_or_neg_one
    (F : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det F.toLinearMap = 1 ∨ LinearMap.det F.toLinearMap = -1 := by
  classical
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have h : b.toBasis.det ⇑(b.map F) = LinearMap.det F.toLinearMap := by
    have hcomp : ⇑(b.map F) = ⇑F.toLinearMap ∘ ⇑b.toBasis := by
      funext i
      rw [OrthonormalBasis.map_apply, OrthonormalBasis.coe_toBasis]
      rfl
    rw [hcomp, Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  rw [← h]
  exact b.det_to_matrix_orthonormalBasis_real (b.map F)

theorem exists_linearIsometryEquiv_det_neg :
    ∃ R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      LinearMap.det R.toLinearMap < 0 := by
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hv : v ≠ 0 := by
    intro h
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
    simp [v] at this
  refine ⟨(ℝ ∙ v)ᗮ.reflection, ?_⟩
  have hdet := Submodule.det_reflection (ℝ ∙ v)ᗮ
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv] at hdet
  change LinearMap.det ((ℝ ∙ v)ᗮ.reflection.toLinearEquiv :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) < 0
  rw [hdet]
  norm_num


theorem det_trans_symm_eq_det {V T W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup T]
    [Module ℝ T] [AddCommGroup W] [Module ℝ W] (A B : V ≃ₗ[ℝ] W) (J : V ≃ₗ[ℝ] T)
    (P : T →ₗ[ℝ] T) (S : T →ₗ[ℝ] W) (hA : ∀ v, A v = S (P (J v))) (hB : ∀ v, B v = S (J v)) :
    LinearMap.det ((A.trans B.symm : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) = LinearMap.det P := by
  have heq : ((A.trans B.symm : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) =
      ((J.symm : T ≃ₗ[ℝ] V) : T →ₗ[ℝ] V) ∘ₗ P ∘ₗ ((J.symm.symm : V ≃ₗ[ℝ] T) : V →ₗ[ℝ] T) := by
    ext v
    apply B.injective
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      LinearMap.comp_apply, LinearEquiv.symm_symm]
    rw [hA, hB, LinearEquiv.apply_symm_apply]
  rw [heq, LinearMap.det_conj]

theorem det_prodMap_id_neg (E : Type*) [AddCommGroup E] [Module ℝ E] [Module.Free ℝ E]
    [Module.Finite ℝ E] :
    LinearMap.det ((LinearMap.id : E →ₗ[ℝ] E).prodMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)) = -1 := by
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, ← neg_one_smul ℝ LinearMap.id,
    LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]

end LinearEquiv

namespace Orientation

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]

theorem orientationMap_eq_iff_det_pos [FiniteDimensional ℝ V₁] (h3 : Module.finrank ℝ V₁ = 3)
    {D : V₁ ≃ₗ[ℝ] V₂} (G : V₂ ≃ₗ[ℝ] V₁) {o : Orientation ℝ V₁ (Fin 3)}
    {oT : Orientation ℝ V₂ (Fin 3)} :
    Orientation.map (Fin 3) D o = oT ↔
      (Orientation.map (Fin 3) G oT = o ↔ 0 < LinearMap.det ((D.trans G : V₁ ≃ₗ[ℝ] V₁) :
        V₁ →ₗ[ℝ] V₁)) := by
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ V₁ := by rw [h3, Fintype.card_fin]
  have htrans : Orientation.map (Fin 3) (D.trans G) o =
      Orientation.map (Fin 3) G (Orientation.map (Fin 3) D o) := by
    induction o using Module.Ray.ind with | h v hv => rfl
  rw [← (Orientation.map (Fin 3) G).injective.eq_iff, ← htrans]
  rcases Orientation.eq_or_eq_neg (Orientation.map (Fin 3) G oT) o hcard with hT | hT
  · rw [hT, Orientation.map_eq_iff_det_pos _ _ hcard]
    simp
  · rw [hT, ← Orientation.ne_iff_eq_neg _ _ hcard, Ne, Orientation.map_eq_iff_det_pos _ _ hcard]
    have hne : ¬ -o = o := fun h => Module.Ray.ne_neg_self o h.symm
    simp only [hne, false_iff]


variable {R E ι : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E] [Fintype ι]

theorem map_negLinearEquiv_of_odd (o : Orientation R E ι)
    (hcard : Fintype.card ι = Module.finrank R E) (hodd : Odd (Module.finrank R E)) :
    Orientation.map ι (LinearEquiv.neg R) o = -o := by
  apply (Orientation.map_eq_neg_iff_det_neg o _ hcard).mpr
  rw [LinearEquiv.det_neg_eq_neg_one_of_odd hodd]
  exact neg_one_lt_zero


theorem orientation_map_symm_eq_neg_of_det_neg {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {n : ℕ} (hV : Fintype.card (Fin n) = Module.finrank ℝ V)
    (A B : V ≃ₗ[ℝ] W) (o : Orientation ℝ W (Fin n))
    (h : LinearMap.det ((A.trans B.symm : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) < 0) :
    Orientation.map (Fin n) A.symm o = -Orientation.map (Fin n) B.symm o := by
  have hA : A.symm = B.symm.trans (A.trans B.symm).symm := by
    ext w
    simp
  rw [hA, DifferentialGeometry.orientation_map_trans, Orientation.map_eq_neg_iff_det_neg _ _ hV,
    LinearEquiv.det_coe_symm]
  exact inv_lt_zero.mpr h

end Orientation
