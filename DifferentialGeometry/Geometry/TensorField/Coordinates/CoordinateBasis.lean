module

public import DifferentialGeometry.Geometry.TensorField.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle

noncomputable section

namespace DifferentialGeometry.Geometry.TensorField.Coordinates


open _root_.Bundle Module
open scoped Manifold BigOperators

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

section ModelBasis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

def coframeOfBasis (basis : Module.Basis Idx 𝕜 V) (i : Idx) : V →L[𝕜] 𝕜 :=
  LinearMap.toContinuousLinearMap (basis.coord i)

omit [Fintype Idx] [DecidableEq Idx] in
@[simp]
theorem coframeOfBasis_apply (basis : Module.Basis Idx 𝕜 V) (i : Idx) (v : V) :
    coframeOfBasis basis i v = basis.coord i v :=
  rfl

def continuousMultilinearMapBasisElem
    (basis : Module.Basis Idx 𝕜 V) (s : Nat) (slots : Fin s -> Idx) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin s => V) 𝕜 :=
  (ContinuousMultilinearMap.mkPiRing 𝕜 (Fin s) (1 : 𝕜)).compContinuousLinearMap
    (fun a => coframeOfBasis basis (slots a))

omit [Fintype Idx] in
@[simp]
theorem continuousMultilinearMapBasisElem_apply
    (basis : Module.Basis Idx 𝕜 V) (s : Nat)
    (slots slots' : Fin s -> Idx) :
    continuousMultilinearMapBasisElem basis s slots (fun a => basis (slots' a)) =
      if slots = slots' then 1 else 0 := by
  classical
  simp_rw [continuousMultilinearMapBasisElem,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one,
    coframeOfBasis_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  by_cases h : slots = slots'
  · subst h
    simp
  · simp only [h, ite_false]
    have ⟨a, ha⟩ : ∃ a, slots a ≠ slots' a := by
      contrapose! h
      exact funext h
    exact Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right (Ne.symm ha))

omit [Fintype Idx] [DecidableEq Idx] in
theorem continuousMultilinearMapBasisElem_linearIndependent [Finite Idx]
    (basis : Module.Basis Idx 𝕜 V) (s : Nat) :
    LinearIndependent 𝕜 (continuousMultilinearMapBasisElem basis s) := by
  classical
  let := Fintype.ofFinite Idx
  rw [Fintype.linearIndependent_iff]
  intro c hc slots'
  have h1 : (∑ slots : Fin s -> Idx,
      c slots • continuousMultilinearMapBasisElem basis s slots)
      (fun a => basis (slots' a)) = 0 := by
    rw [hc]
    rfl
  simp only [sum_apply, smul_apply,
    continuousMultilinearMapBasisElem_apply] at h1
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  rwa [smul_eq_mul, mul_one] at h1

def continuousMultilinearMapBasis
    (basis : Module.Basis Idx 𝕜 V) (s : Nat) :
    Module.Basis (Fin s -> Idx) 𝕜
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => V) 𝕜) := by
  classical
  exact Module.Basis.mk (continuousMultilinearMapBasisElem_linearIndependent basis s)
    ((continuousMultilinearMapBasisElem_linearIndependent basis s).span_eq_top_of_card_eq_finrank'
      (by
        have hdim : Module.finrank 𝕜 V = Fintype.card Idx := by
          rw [Module.finrank_eq_card_basis basis]
        rw [Fintype.card_fun, Fintype.card_fin,
          finrank_continuousMultilinearMap (𝕜 := 𝕜) (F := V), hdim])).ge

omit [DecidableEq Idx] in
theorem continuousMultilinearMapBasis_apply
    (basis : Module.Basis Idx 𝕜 V) (s : Nat) (slots : Fin s -> Idx) :
    continuousMultilinearMapBasis basis s slots =
      continuousMultilinearMapBasisElem basis s slots := by
  classical
  exact congr_fun (Module.Basis.coe_mk
    (continuousMultilinearMapBasisElem_linearIndependent basis s) _) slots

omit [DecidableEq Idx] in
theorem continuousMultilinearMapBasis_repr
    (basis : Module.Basis Idx 𝕜 V) (s : Nat)
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin s => V) 𝕜)
    (slots : Fin s -> Idx) :
    (continuousMultilinearMapBasis basis s).repr A slots =
      A (fun a => basis (slots a)) := by
  classical
  conv_rhs => rw [← (continuousMultilinearMapBasis basis s).sum_repr A]
  simp only [sum_apply, smul_apply,
    smul_eq_mul, continuousMultilinearMapBasis_apply,
    continuousMultilinearMapBasisElem_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end ModelBasis

section Tensor0S

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
variable {s : Nat} {x : M}

def tensor0SBasis (basis : Module.Basis Idx 𝕜 (TangentSpace I x)) (s : Nat) :
    Module.Basis (Fin s -> Idx) 𝕜 (Tensor0SSpace s I x) :=
  continuousMultilinearMapBasis basis s

def basisTensor0S
    (basis : Module.Basis Idx 𝕜 (TangentSpace I x)) (slots : Fin s -> Idx) :
    Tensor0SSpace s I x :=
  tensor0SBasis (I := I) basis s slots

def component0S
    (basis : Module.Basis Idx 𝕜 (TangentSpace I x))
    (A : Tensor0SSpace s I x) (slots : Fin s -> Idx) : 𝕜 :=
  A (fun a => basis (slots a))

omit [FiniteDimensional 𝕜 E] [CompleteSpace 𝕜] [Fintype Idx] [DecidableEq Idx] [IsManifold I 1 M] in
@[simp]
theorem component0S_apply
    (basis : Module.Basis Idx 𝕜 (TangentSpace I x))
    (A : Tensor0SSpace s I x) (slots : Fin s -> Idx) :
    component0S (I := I) basis A slots = A (fun a => basis (slots a)) :=
  rfl

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [Fintype Idx] [DecidableEq Idx] [IsManifold I 1 M] in
theorem component0S_congr_slots
    (basis : Module.Basis Idx 𝕜 (TangentSpace I x))
    (A : Tensor0SSpace s I x) {slots slots' : Fin s -> Idx}
    (h : slots = slots') :
    component0S (I := I) basis A slots = component0S (I := I) basis A slots' := by
  rw [h]

omit [DecidableEq Idx] [IsManifold I 1 M] in
@[simp]
theorem tensor0SBasis_repr
    (basis : Module.Basis Idx 𝕜 (TangentSpace I x))
    (A : Tensor0SSpace s I x) (slots : Fin s -> Idx) :
    (tensor0SBasis (I := I) basis s).repr A slots =
      component0S (I := I) basis A slots := by
  classical
  exact continuousMultilinearMapBasis_repr basis s A slots

def coordMap0S
    (basis : Module.Basis Idx 𝕜 (TangentSpace I x)) (s : Nat) :
    Tensor0SSpace s I x →ₗ[𝕜] ((Fin s -> Idx) -> 𝕜) :=
  ((tensor0SBasis (I := I) basis s).equivFun).toLinearMap

omit [DecidableEq Idx] [IsManifold I 1 M] in
@[simp]
theorem coordMap0S_apply
    (basis : Module.Basis Idx 𝕜 (TangentSpace I x))
    (A : Tensor0SSpace s I x) :
    coordMap0S (I := I) basis s A = component0S (I := I) basis A := by
  classical
  ext slots
  change (tensor0SBasis (I := I) basis s).repr A slots =
    component0S (I := I) basis A slots
  exact tensor0SBasis_repr (I := I) basis A slots

def coordEquiv0S
    (basis : Module.Basis Idx 𝕜 (TangentSpace I x)) (s : Nat) :
    Tensor0SSpace s I x ≃ₗ[𝕜] ((Fin s -> Idx) -> 𝕜) :=
  (tensor0SBasis (I := I) basis s).equivFun

omit [DecidableEq Idx] [IsManifold I 1 M] in
@[simp]
theorem coordEquiv0S_apply
    (basis : Module.Basis Idx 𝕜 (TangentSpace I x))
    (A : Tensor0SSpace s I x) :
    coordEquiv0S (I := I) basis s A = component0S (I := I) basis A := by
  classical
  ext slots
  change (tensor0SBasis (I := I) basis s).repr A slots =
    component0S (I := I) basis A slots
  exact tensor0SBasis_repr (I := I) basis A slots

omit [Fintype Idx] [DecidableEq Idx] [IsManifold I 1 M] in
theorem ext0S_basis [Finite Idx]
    (basis : Module.Basis Idx 𝕜 (TangentSpace I x))
    {A B : Tensor0SSpace s I x}
    (h : ∀ slots : Fin s -> Idx,
      component0S (I := I) basis A slots = component0S (I := I) basis B slots) :
    A = B := by
  classical
  let := Fintype.ofFinite Idx
  apply (coordEquiv0S (I := I) basis s).injective
  ext slots
  simpa using h slots

omit [IsManifold I 1 M] in
theorem basisTensor0S_component
    (basis : Module.Basis Idx 𝕜 (TangentSpace I x))
    (slots slots' : Fin s -> Idx) :
    component0S (I := I) basis (basisTensor0S (I := I) basis slots) slots' =
      if slots = slots' then 1 else 0 := by
  change (continuousMultilinearMapBasis basis s slots) (fun a => basis (slots' a)) =
    if slots = slots' then 1 else 0
  rw [continuousMultilinearMapBasis_apply]
  exact continuousMultilinearMapBasisElem_apply basis s slots slots'

end Tensor0S

section ComponentDerivative

theorem hasDerivWithinAt_of_forall_component0S_hasDerivWithinAt
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
    {ι : Type*} [Finite ι] {s : ℕ} {x : M'}
    (basis : Module.Basis ι ℝ (TangentSpace I' x))
    (T : ℝ → Tensor0SSpace (𝕜 := ℝ) s I' x)
    (Tdot : Tensor0SSpace (𝕜 := ℝ) s I' x) (J : Set ℝ) (t : ℝ)
    (h : ∀ m : Fin s → ι, HasDerivWithinAt (fun r => component0S basis (T r) m)
      (component0S basis Tdot m) J t) : HasDerivWithinAt T Tdot J t := by
  classical
  let _ := Fintype.ofFinite ι
  let b := tensor0SBasis (I := I') basis s
  have hh := HasDerivWithinAt.sum (u := Finset.univ) (fun m _ => (h m).smul_const (b m))
  have he : (∑ m, fun r => component0S basis (T r) m • b m) = T := by
    funext r
    rw [Finset.sum_apply]
    simpa only [b, ← tensor0SBasis_repr] using (tensor0SBasis (I := I') basis s).sum_repr (T r)
  have he' : (∑ m, component0S basis Tdot m • b m) = Tdot := by
    simpa only [b, ← tensor0SBasis_repr] using (tensor0SBasis (I := I') basis s).sum_repr Tdot
  rw [he, he'] at hh
  exact hh

end ComponentDerivative


end DifferentialGeometry.Geometry.TensorField.Coordinates
