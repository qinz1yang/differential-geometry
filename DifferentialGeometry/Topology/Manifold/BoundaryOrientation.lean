module

public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.Topology.LocallyConstant.Basic
public import DifferentialGeometry.Topology.Covering.Sections
public import DifferentialGeometry.Topology.Manifold.BoundaryOrientationContraction
public import Mathlib.Geometry.Manifold.Notation
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Basis.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Module Manifold TopologicalSpace
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Manifold

section Linear
variable {E F G : Type*} [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
variable {m : ℕ}

private def normalFirstBasis (e : (ℝ × F) ≃ₗ[ℝ] E) (b : Basis (Fin m) ℝ F) :
    Basis (Fin (m + 1)) ℝ E :=
  (((Basis.singleton (Fin 1) ℝ).prod b).reindex
    (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m)))).map e

private theorem normalFirstBasis_zero (e : (ℝ × F) ≃ₗ[ℝ] E) (b : Basis (Fin m) ℝ F) :
    normalFirstBasis e b 0 = e (1, 0) := by
  simp only [normalFirstBasis, Basis.map_apply, Basis.coe_reindex]
  change e (((Basis.singleton (Fin 1) ℝ).prod b) (Sum.inl 0)) = e (1, 0)
  simp [Basis.prod_apply]

private theorem normalFirstBasis_succ (e : (ℝ × F) ≃ₗ[ℝ] E) (b : Basis (Fin m) ℝ F)
    (i : Fin m) :
    normalFirstBasis e b i.succ = e (0, b i) := by
  simp only [normalFirstBasis, Basis.map_apply, Basis.coe_reindex]
  have hi : (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))).symm i.succ = Sum.inr i := by
    apply (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))).injective
    simp [finSumFinEquiv_apply_right]
  change e (((Basis.singleton (Fin 1) ℝ).prod b)
    ((finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))).symm i.succ)) = e (0, b i)
  rw [hi]
  simp [Basis.prod_apply]

def normalFirstContraction (e : (ℝ × F) ≃ₗ[ℝ] E) :
    (E [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) →ₗ[ℝ] (F [⋀^Fin m]→ₗ[ℝ] ℝ) where
  toFun form := (form.curryLeft (e (1, 0))).compLinearMap
    (e.toLinearMap.comp (LinearMap.inr ℝ ℝ F))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem normalFirstContraction_apply (e : (ℝ × F) ≃ₗ[ℝ] E)
    (form : E [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) (v : Fin m → F) :
    normalFirstContraction e form v =
      form (Matrix.vecCons (e (1, 0)) (fun i => e (0, v i))) := rfl

theorem normalFirstContraction_ne_zero (e : (ℝ × F) ≃ₗ[ℝ] E)
    (b : Basis (Fin m) ℝ F) (form : E [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) (hform : form ≠ 0) :
    normalFirstContraction e form ≠ 0 := by
  intro hz
  have hval : normalFirstContraction e form b = form (normalFirstBasis e b) := by
    rw [normalFirstContraction_apply]
    congr 1
    funext i
    cases i using Fin.cases with
    | zero => exact (normalFirstBasis_zero e b).symm
    | succ i => exact (normalFirstBasis_succ e b i).symm
  have hne := (form.map_basis_ne_zero_iff (normalFirstBasis e b)).mpr hform
  apply hne
  rw [← hval, hz]
  rfl

def normalFirstOrientation (e : (ℝ × F) ≃ₗ[ℝ] E) (b : Basis (Fin m) ℝ F) :
    Orientation ℝ E (Fin (m + 1)) → Orientation ℝ F (Fin m) :=
  Quotient.map (fun form => (⟨normalFirstContraction e form.val,
    normalFirstContraction_ne_zero e b form.val form.property⟩ : RayVector ℝ (F [⋀^Fin m]→ₗ[ℝ] ℝ)))
    (fun _ _ h => h.map (normalFirstContraction e))

theorem normalFirstOrientation_apply (e : (ℝ × F) ≃ₗ[ℝ] E)
    (b : Basis (Fin m) ℝ F) (form : E [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) (hform : form ≠ 0) :
    normalFirstOrientation e b (rayOfNeZero ℝ form hform) =
      rayOfNeZero ℝ (normalFirstContraction e form) (normalFirstContraction_ne_zero e b form hform) := rfl

theorem normalFirstOrientation_basis_independent (e : (ℝ × F) ≃ₗ[ℝ] E)
    (b b' : Basis (Fin m) ℝ F) (o : Orientation ℝ E (Fin (m + 1))) :
    normalFirstOrientation e b o = normalFirstOrientation e b' o := rfl

private theorem normalFirstContraction_reflect (e : (ℝ × F) ≃ₗ[ℝ] E)
    (form : E [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) :
    normalFirstContraction (Topology.Manifold.normalFirstReflection.trans e) form =
      -normalFirstContraction e form := by
  ext v
  simp only [normalFirstContraction_apply, Topology.Manifold.normalFirstReflection, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_apply, LinearEquiv.neg_apply, LinearEquiv.refl_apply, neg_zero,
    AlternatingMap.neg_apply]
  change form.curryLeft (e (-1, 0)) (fun i => e (0, v i)) =
    -(form.curryLeft (e (1, 0)) (fun i => e (0, v i)))
  have he : e (-1, 0) = -e (1, 0) := by
    have h := map_neg e (1, (0 : F))
    simpa only [Prod.neg_mk, neg_zero] using h
  rw [he, map_neg]
  rfl

theorem normalFirstOrientation_reflect_normal (e : (ℝ × F) ≃ₗ[ℝ] E)
    (b : Basis (Fin m) ℝ F) (o : Orientation ℝ E (Fin (m + 1))) :
    normalFirstOrientation (Topology.Manifold.normalFirstReflection.trans e) b o =
      -normalFirstOrientation e b o := by
  induction o using Module.Ray.ind with
  | h form hform =>
    rw [normalFirstOrientation_apply, normalFirstOrientation_apply, neg_rayOfNeZero]
    congr 1
    exact normalFirstContraction_reflect e form

theorem normalFirstOrientation_map (e : (ℝ × F) ≃ₗ[ℝ] E) (g : E ≃ₗ[ℝ] E)
    (b : Basis (Fin m) ℝ F) (o : Orientation ℝ E (Fin (m + 1))) :
    normalFirstOrientation (e.trans g) b (Orientation.map (Fin (m + 1)) g o) =
      normalFirstOrientation e b o := by
  induction o using Module.Ray.ind with
  | h form hform =>
    rw [Orientation.map_apply, normalFirstOrientation_apply, normalFirstOrientation_apply]
    congr 1
    ext v
    simp only [normalFirstContraction_apply, AlternatingMap.compLinearMap_apply]
    congr 1
    funext i
    cases i using Fin.cases <;> simp

private theorem normalFirstContraction_tangent_zero (e : (ℝ × F) ≃ₗ[ℝ] E)
    (b : Basis (Fin m) ℝ F) (w : F) (form : E [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) :
    (form.curryLeft (e (0, w))).compLinearMap
      (e.toLinearMap.comp (LinearMap.inr ℝ ℝ F)) = 0 := by
  let : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  let formF : F [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ :=
    form.compLinearMap (e.toLinearMap.comp (LinearMap.inr ℝ ℝ F))
  have hz (u : Fin (m + 1) → F) : formF u = 0 := by
    apply formF.map_linearDependent
    intro hi
    have hcard := hi.fintype_card_le_finrank
    rw [Module.finrank_eq_card_basis b] at hcard
    simp only [Fintype.card_fin] at hcard
    omega
  ext v
  have h := hz (Matrix.vecCons w v)
  change form (fun i => e (0, Matrix.vecCons w v i)) = 0 at h
  change form (Matrix.vecCons (e (0, w)) (fun i => e (0, v i))) = 0
  convert h using 1
  congr 1
  funext i
  cases i using Fin.cases <;> rfl

private theorem normalFirstContraction_change_normal (e e' : (ℝ × F) ≃ₗ[ℝ] E)
    (b : Basis (Fin m) ℝ F) (c : ℝ) (w : F)
    (hn : e' (1, 0) = c • e (1, 0) + e (0, w))
    (ht : ∀ v : F, e' (0, v) = e (0, v)) (form : E [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) :
    normalFirstContraction e' form = c • normalFirstContraction e form := by
  ext v
  rw [normalFirstContraction_apply, hn]
  simp_rw [ht]
  change form.curryLeft (c • e (1, 0) + e (0, w)) (fun i => e (0, v i)) =
    c • form.curryLeft (e (1, 0)) (fun i => e (0, v i))
  have hz := congrArg (fun a : F [⋀^Fin m]→ₗ[ℝ] ℝ => a v)
    (normalFirstContraction_tangent_zero e b w form)
  change form.curryLeft (e (0, w)) (fun i => e (0, v i)) = 0 at hz
  rw [map_add, map_smul]
  change c • form.curryLeft (e (1, 0)) (fun i => e (0, v i)) +
    form.curryLeft (e (0, w)) (fun i => e (0, v i)) = _
  rw [hz, add_zero]

theorem normalFirstOrientation_change_positive_normal (e e' : (ℝ × F) ≃ₗ[ℝ] E)
    (b : Basis (Fin m) ℝ F) (c : ℝ) (hc : 0 < c) (w : F)
    (hn : e' (1, 0) = c • e (1, 0) + e (0, w))
    (ht : ∀ v : F, e' (0, v) = e (0, v)) (o : Orientation ℝ E (Fin (m + 1))) :
    normalFirstOrientation e' b o = normalFirstOrientation e b o := by
  induction o using Module.Ray.ind with
  | h form hform =>
    rw [normalFirstOrientation_apply, normalFirstOrientation_apply]
    apply (ray_eq_iff _ _).mpr
    rw [normalFirstContraction_change_normal e e' b c w hn ht form]
    exact SameRay.sameRay_pos_smul_left _ hc

theorem normalFirstOrientation_change_boundary (e : (ℝ × F) ≃ₗ[ℝ] E)
    (g : G ≃ₗ[ℝ] F) (b : Basis (Fin m) ℝ F) (b' : Basis (Fin m) ℝ G)
    (o : Orientation ℝ E (Fin (m + 1))) :
    normalFirstOrientation (((LinearEquiv.refl ℝ ℝ).prodCongr g).trans e) b' o =
      Orientation.map (Fin m) g.symm (normalFirstOrientation e b o) := by
  induction o using Module.Ray.ind with
  | h form hform =>
    rw [normalFirstOrientation_apply, normalFirstOrientation_apply, Orientation.map_apply]
    congr 1
    ext v
    simp only [normalFirstContraction_apply, AlternatingMap.compLinearMap_apply,
      LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
      map_zero, LinearEquiv.symm_symm]
    rfl

theorem normalFirstOrientation_neg (e : (ℝ × F) ≃ₗ[ℝ] E)
    (b : Basis (Fin m) ℝ F) (o : Orientation ℝ E (Fin (m + 1))) :
    normalFirstOrientation e b (-o) = -normalFirstOrientation e b o := by
  induction o using Module.Ray.ind with
  | h form hform =>
    rw [neg_rayOfNeZero, normalFirstOrientation_apply, normalFirstOrientation_apply, neg_rayOfNeZero]
    congr 1

end Linear

section Normed
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {m : ℕ} {X : Type*} [TopologicalSpace X]

theorem normalFirstOrientation_eventually_eq
    (e : X → (ℝ × F) ≃L[ℝ] E) (b : Basis (Fin m) ℝ F) (x : X)
    (he : ContinuousAt (fun y => (e y : (ℝ × F) →L[ℝ] E)) x)
    (o : Orientation ℝ E (Fin (m + 1))) :
    ∀ᶠ y in 𝓝 x, normalFirstOrientation (e y).toLinearEquiv b o =
      normalFirstOrientation (e x).toLinearEquiv b o := by
  let : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  let : FiniteDimensional ℝ E :=
    FiniteDimensional.of_injective (e x).symm.toLinearMap (e x).symm.injective
  let c : X → E ≃L[ℝ] E := fun y => (e x).symm.trans (e y)
  have hc : ContinuousAt (fun y => (c y : E →L[ℝ] E)) x := by
    change ContinuousAt (fun y => (e y : (ℝ × F) →L[ℝ] E).comp
      ((e x).symm : E →L[ℝ] (ℝ × F))) x
    exact he.clm_comp continuousAt_const
  have hcx : c x = ContinuousLinearEquiv.refl ℝ E := by
    apply ContinuousLinearEquiv.ext
    funext v
    exact (e x).apply_symm_apply v
  have hpos : 0 < (c x : E →L[ℝ] E).det := by
    rw [hcx]
    change 0 < LinearMap.det (LinearMap.id : E →ₗ[ℝ] E)
    rw [LinearMap.det_id]
    exact zero_lt_one
  have hd := ContinuousLinearMap.continuous_det.continuousAt.comp hc
  have hdim : Fintype.card (Fin (m + 1)) = Module.finrank ℝ E := by
    rw [← (e x).toLinearEquiv.finrank_eq, Module.finrank_prod,
      Module.finrank_self, Module.finrank_eq_card_basis b]
    simp only [Fintype.card_fin]
    omega
  filter_upwards [hd.eventually (lt_mem_nhds hpos)] with y hy
  have ho : Orientation.map (Fin (m + 1)) (c y).toLinearEquiv o = o :=
    (Orientation.map_eq_iff_det_pos o (c y).toLinearEquiv hdim).mpr hy
  have h := normalFirstOrientation_map (e x).toLinearEquiv (c y).toLinearEquiv b o
  rw [ho] at h
  have heq : (e x).toLinearEquiv.trans (c y).toLinearEquiv = (e y).toLinearEquiv := by
    apply LinearEquiv.ext
    intro v
    change e y ((e x).symm ((e x) v)) = e y v
    rw [(e x).symm_apply_apply]
  rw [heq] at h
  exact h

theorem normalFirstOrientation_isLocallyConstant
    (e : X → (ℝ × F) ≃L[ℝ] E) (b : Basis (Fin m) ℝ F)
    (he : Continuous (fun y => (e y : (ℝ × F) →L[ℝ] E)))
    (o : Orientation ℝ E (Fin (m + 1))) :
    IsLocallyConstant (fun y => normalFirstOrientation (e y).toLinearEquiv b o) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun x =>
    normalFirstOrientation_eventually_eq e b x he.continuousAt o

end Normed

end DifferentialGeometry.Manifold
