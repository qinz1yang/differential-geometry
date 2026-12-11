module

public import DifferentialGeometry.Geometry.Coordinates.NablaComponents.TensorRS.ApplyInput
public import DifferentialGeometry.Analysis.Multilinear.Coordinates.CurvatureAction

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Connection.RicciIdentity

attribute [local instance] Fintype.ofFinite Classical.propDecidable

open _root_.Bundle DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Analysis.Multilinear.Coordinates (contractUpper
  contractUpper_commutator_of_second_product_rules contractUpper_second_product_of_first_product_rules)
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section MixedComponentAlgebra

def deltaMulti {Idx : Type*} {r : ℕ} [DecidableEq Idx]
    (L A : Fin r -> Idx) : Real :=
  if A = L then 1 else 0

def covariantCurvAction {Idx : Type*} [Fintype Idx] {n : ℕ}
    (R : Idx -> Idx -> Idx -> Idx -> Real) (i j : Idx)
    (A : (Fin n -> Idx) -> Real) (K : Fin n -> Idx) : Real :=
  -∑ q : Fin n, ∑ m : Idx,
    R i j m (K q) * A (Function.update K q m)

private theorem covariantCurvAction_eq_general
    {Idx : Type*} [Fintype Idx] {n : ℕ}
    (R : Idx -> Idx -> Idx -> Idx -> Real) (i j : Idx)
    (A : (Fin n -> Idx) -> Real) (K : Fin n -> Idx) :
    covariantCurvAction R i j A K =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.covariantCurvAction R i j A K := rfl

theorem contractUpper_components_eq_component_applyInput
    {Idx : Type*} [Fintype Idx] {r s : ℕ} {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (T : TensorRSSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) r s x)
    (theta :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) r x)
    (K : Fin s -> Idx) :
    contractUpper
        (fun L : Fin r -> Idx => Coordinates.component0S (I := I) basis theta L)
        (fun L : Fin r -> Idx => fun K : Fin s -> Idx =>
          Coordinates.componentRSField (I := I) basis T L K) K =
      Coordinates.component0S (I := I) basis (T theta) K := by
  classical
  rw [Coordinates.componentRSField_apply_input_eq_sum (I := I) basis T theta K]
  rfl

@[simp] theorem deltaMulti_self {Idx : Type*} {r : ℕ} [DecidableEq Idx]
    (L : Fin r -> Idx) :
    deltaMulti L L = 1 := by
  simp [deltaMulti]

@[simp] theorem contractUpper_deltaMulti {Idx : Type*}
    [Fintype Idx] [DecidableEq Idx] {r s : ℕ}
    (L : Fin r -> Idx)
    (beta : (Fin r -> Idx) -> (Fin s -> Idx) -> Real)
    (K : Fin s -> Idx) :
    contractUpper (deltaMulti L) beta K = beta L K := by
  classical
  unfold contractUpper
  change (∑ A : Fin r -> Idx, deltaMulti L A * beta A K) = beta L K
  calc
    (∑ A : Fin r -> Idx, deltaMulti L A * beta A K)
        = deltaMulti L L * beta L K := by
          exact Fintype.sum_eq_single (α := Fin r -> Idx) (M := Real)
            (f := fun A : Fin r -> Idx => deltaMulti L A * beta A K) L
            (by
              intro A hA
              simp [deltaMulti, hA])
    _ = beta L K := by
          simp [deltaMulti]

theorem contract_covariantCurvAction_deltaMulti_eq_mixedCurvAction
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {r s : ℕ}
    (R : Idx -> Idx -> Idx -> Idx -> Real) (i j : Idx)
    (L : Fin r -> Idx) (K : Fin s -> Idx)
    (beta : (Fin r -> Idx) -> (Fin s -> Idx) -> Real) :
    covariantCurvAction R i j
        (contractUpper (deltaMulti L) beta) K -
      contractUpper
        (covariantCurvAction R i j (deltaMulti L)) beta K
      =
        (∑ p : Fin r, ∑ m : Idx,
          R i j (L p) m * beta (Function.update L p m) K) -
        (∑ q : Fin s, ∑ m : Idx,
          R i j m (K q) * beta L (Function.update K q m)) := by
  exact DifferentialGeometry.Analysis.Multilinear.Coordinates.contract_covariantCurvAction_eq_mixed
    (Rm := R) (i := i) (j := j) (L := L) (K := K) (beta := beta)

def mixedCurvAction {Idx : Type*} [Fintype Idx] {r s : ℕ}
    (R : Idx -> Idx -> Idx -> Idx -> Real) (i j : Idx)
    (beta : (Fin r -> Idx) -> (Fin s -> Idx) -> Real)
    (L : Fin r -> Idx) (K : Fin s -> Idx) : Real :=
  (∑ p : Fin r, ∑ m : Idx,
    R i j (L p) m * beta (Function.update L p m) K) -
  (∑ q : Fin s, ∑ m : Idx,
    R i j m (K q) * beta L (Function.update K q m))

def MixedRicciIdentityCoord {Idx : Type*} [Fintype Idx] {r s : ℕ}
    (R : Idx -> Idx -> Idx -> Idx -> Real) (i j : Idx)
    (commBeta beta : (Fin r -> Idx) -> (Fin s -> Idx) -> Real) : Prop :=
  ∀ L K, commBeta L K = mixedCurvAction R i j beta L K

theorem mixedRicciIdentityCoord_of_contract_probe_identities
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {r s : ℕ}
    (R : Idx -> Idx -> Idx -> Idx -> Real) (i j : Idx)
    (commBeta beta : (Fin r -> Idx) -> (Fin s -> Idx) -> Real)
    (commContract : (Fin r -> Idx) -> (Fin s -> Idx) -> Real)
    (commProbe : (Fin r -> Idx) -> (Fin r -> Idx) -> Real)
    (hcontract : ∀ L K,
      contractUpper (deltaMulti L) commBeta K =
        commContract L K - contractUpper (commProbe L) beta K)
    (hcontractCov : ∀ L K,
      commContract L K =
        covariantCurvAction R i j (contractUpper (deltaMulti L) beta) K)
    (hprobeCov : ∀ L A,
      commProbe L A = covariantCurvAction R i j (deltaMulti L) A) :
    MixedRicciIdentityCoord R i j commBeta beta := by
  classical
  intro L K
  have hprobeContract :
      contractUpper (commProbe L) beta K =
        contractUpper (covariantCurvAction R i j (deltaMulti L)) beta K := by
    unfold contractUpper
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [hprobeCov L A]
  have hcomm :
      commBeta L K =
        covariantCurvAction R i j (contractUpper (deltaMulti L) beta) K -
          contractUpper (covariantCurvAction R i j (deltaMulti L)) beta K := by
    calc
      commBeta L K = contractUpper (deltaMulti L) commBeta K := by
          rw [contractUpper_deltaMulti]
      _ = commContract L K - contractUpper (commProbe L) beta K := hcontract L K
      _ = covariantCurvAction R i j (contractUpper (deltaMulti L) beta) K -
            contractUpper (covariantCurvAction R i j (deltaMulti L)) beta K := by
          rw [hcontractCov L K, hprobeContract]
  rw [hcomm, mixedCurvAction]
  exact contract_covariantCurvAction_deltaMulti_eq_mixedCurvAction R i j L K beta

theorem mixedRicciIdentityCoord_of_second_product_identities
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {r s : ℕ}
    (R : Idx -> Idx -> Idx -> Idx -> Real) (i j : Idx)
    (commBeta beta beta_i beta_j beta_ij beta_ji :
      (Fin r -> Idx) -> (Fin s -> Idx) -> Real)
    (commContract contract_ij contract_ji :
      (Fin r -> Idx) -> (Fin s -> Idx) -> Real)
    (commProbe probe_i probe_j probe_ij probe_ji :
      (Fin r -> Idx) -> (Fin r -> Idx) -> Real)
    (hcommBeta : ∀ L K, commBeta L K = beta_ij L K - beta_ji L K)
    (hcommContract : ∀ L K, commContract L K = contract_ij L K - contract_ji L K)
    (hcommProbe : ∀ L A, commProbe L A = probe_ij L A - probe_ji L A)
    (hprod_ij : ∀ L K,
      contract_ij L K =
        contractUpper (probe_ij L) beta K +
          contractUpper (probe_j L) beta_i K +
          contractUpper (probe_i L) beta_j K +
          contractUpper (deltaMulti L) beta_ij K)
    (hprod_ji : ∀ L K,
      contract_ji L K =
        contractUpper (probe_ji L) beta K +
          contractUpper (probe_i L) beta_j K +
          contractUpper (probe_j L) beta_i K +
          contractUpper (deltaMulti L) beta_ji K)
    (hcontractCov : ∀ L K,
      commContract L K =
        covariantCurvAction R i j (contractUpper (deltaMulti L) beta) K)
    (hprobeCov : ∀ L A,
      commProbe L A = covariantCurvAction R i j (deltaMulti L) A) :
    MixedRicciIdentityCoord R i j commBeta beta := by
  classical
  refine mixedRicciIdentityCoord_of_contract_probe_identities
    R i j commBeta beta commContract commProbe ?_ hcontractCov hprobeCov
  intro L K
  have hprod :=
    contractUpper_commutator_of_second_product_rules
      (Idx := Idx) (r := r) (s := s)
      (theta := deltaMulti L)
      (theta_i := probe_i L)
      (theta_j := probe_j L)
      (theta_ij := probe_ij L)
      (theta_ji := probe_ji L)
      (beta := beta)
      (beta_i := beta_i)
      (beta_j := beta_j)
      (beta_ij := beta_ij)
      (beta_ji := beta_ji)
      (contract_ij := contract_ij L)
      (contract_ji := contract_ji L)
      (hij := hprod_ij L)
      (hji := hprod_ji L)
      K
  calc
    contractUpper (deltaMulti L) commBeta K =
        contractUpper (deltaMulti L)
          (fun A K => beta_ij A K - beta_ji A K) K := by
          unfold contractUpper
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [hcommBeta A K]
    _ = (contract_ij L K - contract_ji L K) -
        contractUpper (fun A => probe_ij L A - probe_ji L A) beta K := hprod
    _ = commContract L K - contractUpper (commProbe L) beta K := by
          rw [hcommContract L K]
          congr 1
          unfold contractUpper
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [hcommProbe L A]

omit [IsManifold I ∞ M] in
theorem coordDeriv_applyInput_eq_contractUpper
    [IsManifold I 1 M]
    [IsManifold I (∞ : WithTop ℕ∞) M]
    {r s : ℕ}
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (T : Coordinates.Field.TensorRSField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) r s)
    (theta : Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) r)
    (x₀ : M) (K : Fin s -> DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E) :
    DifferentialGeometry.Geometry.Coordinates.NablaComponents.coordDeriv0SAt (I := I) (fun x => X x) x₀
        (fun y : M =>
          tensorRSFieldApplyInput (𝕜 := Real) (E := E) (H := H) (I := I)
            (M := M) (∞ : WithTop ℕ∞) T theta y)
        K =
      contractUpper
        (fun L : Fin r -> DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E =>
          DifferentialGeometry.Geometry.Coordinates.NablaComponents.coordDeriv0SAt (I := I) (fun x => X x) x₀
            (fun x => theta x) L)
        (fun L : Fin r -> DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E =>
          fun K : Fin s -> DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E =>
            DifferentialGeometry.Geometry.Coordinates.coordComponentRSAt (I := I) (T x₀) L K)
        K +
      contractUpper
        (fun L : Fin r -> DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E =>
          DifferentialGeometry.Geometry.Coordinates.coordComponent0SAt (I := I) (theta x₀) L)
        (fun L : Fin r -> DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E =>
          fun K : Fin s -> DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E =>
            DifferentialGeometry.Geometry.Coordinates.NablaComponents.TensorRS.coordDerivRSAt (I := I) (fun x => X x) x₀
              (fun x => T x) L K)
        K := by
  rw [DifferentialGeometry.Geometry.Coordinates.NablaComponents.TensorRS.coordDeriv0SAt_applyInput_eq_sum (I := I) X T theta x₀
    K]
  rfl

theorem mixedRicciIdentityCoord_of_coordinate_second_product
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {r s : ℕ}
    (R : Idx -> Idx -> Idx -> Idx -> Real) (i j : Idx)
    (commBeta beta beta_i beta_j beta_ij beta_ji :
      (Fin r -> Idx) -> (Fin s -> Idx) -> Real)
    (commContract contract_ij contract_ji :
      (Fin r -> Idx) -> (Fin s -> Idx) -> Real)
    (commProbe probe_i probe_j probe_ij probe_ji :
      (Fin r -> Idx) -> (Fin r -> Idx) -> Real)
    (prod_ij_left prod_ij_right prod_ji_left prod_ji_right :
      (Fin r -> Idx) -> (Fin s -> Idx) -> Real)
    (hcommBeta : ∀ L K, commBeta L K = beta_ij L K - beta_ji L K)
    (hcommContract : ∀ L K, commContract L K = contract_ij L K - contract_ji L K)
    (hcommProbe : ∀ L A, commProbe L A = probe_ij L A - probe_ji L A)
    (hcontract_ij : ∀ L K,
      contract_ij L K = prod_ij_left L K + prod_ij_right L K)
    (hprod_ij_left : ∀ L K,
      prod_ij_left L K =
        contractUpper (probe_ij L) beta K +
          contractUpper (probe_j L) beta_i K)
    (hprod_ij_right : ∀ L K,
      prod_ij_right L K =
        contractUpper (probe_i L) beta_j K +
          contractUpper (deltaMulti L) beta_ij K)
    (hcontract_ji : ∀ L K,
      contract_ji L K = prod_ji_left L K + prod_ji_right L K)
    (hprod_ji_left : ∀ L K,
      prod_ji_left L K =
        contractUpper (probe_ji L) beta K +
          contractUpper (probe_i L) beta_j K)
    (hprod_ji_right : ∀ L K,
      prod_ji_right L K =
        contractUpper (probe_j L) beta_i K +
          contractUpper (deltaMulti L) beta_ji K)
    (hcontractCov : ∀ L K,
      commContract L K =
        covariantCurvAction R i j (contractUpper (deltaMulti L) beta) K)
    (hprobeCov : ∀ L A,
      commProbe L A = covariantCurvAction R i j (deltaMulti L) A) :
    MixedRicciIdentityCoord R i j commBeta beta := by
  classical
  refine mixedRicciIdentityCoord_of_second_product_identities
    R i j commBeta beta beta_i beta_j beta_ij beta_ji
    commContract contract_ij contract_ji
    commProbe probe_i probe_j probe_ij probe_ji
    hcommBeta hcommContract hcommProbe ?_ ?_ hcontractCov hprobeCov
  · intro L K
    exact contractUpper_second_product_of_first_product_rules
      (Idx := Idx) (r := r) (s := s)
      (theta := deltaMulti L)
      (theta_i := probe_i L)
      (theta_j := probe_j L)
      (theta_ij := probe_ij L)
      (beta := beta)
      (beta_i := beta_i)
      (beta_j := beta_j)
      (beta_ij := beta_ij)
      (contract_ij := contract_ij L)
      (left := prod_ij_left L)
      (right := prod_ij_right L)
      (hcontract := hcontract_ij L)
      (hleft := hprod_ij_left L)
      (hright := hprod_ij_right L)
      K
  · intro L K
    exact contractUpper_second_product_of_first_product_rules
      (Idx := Idx) (r := r) (s := s)
      (theta := deltaMulti L)
      (theta_i := probe_j L)
      (theta_j := probe_i L)
      (theta_ij := probe_ji L)
      (beta := beta)
      (beta_i := beta_j)
      (beta_j := beta_i)
      (beta_ij := beta_ji)
      (contract_ij := contract_ji L)
      (left := prod_ji_left L)
      (right := prod_ji_right L)
      (hcontract := hcontract_ji L)
      (hleft := hprod_ji_left L)
      (hright := hprod_ji_right L)
      K

end MixedComponentAlgebra

end DifferentialGeometry.Geometry.Connection.RicciIdentity
