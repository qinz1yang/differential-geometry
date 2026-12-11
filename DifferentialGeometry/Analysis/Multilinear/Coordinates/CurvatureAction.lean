module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

@[expose] public section

section ContractionProductRules

open scoped BigOperators

namespace DifferentialGeometry.Analysis.Multilinear.Coordinates

def contractUpper {R Idx : Type*} [AddCommMonoid R] [Mul R] [Fintype Idx]
    {r s : Nat}
    (theta : (Fin r -> Idx) -> R)
    (beta : (Fin r -> Idx) -> (Fin s -> Idx) -> R)
    (K : Fin s -> Idx) : R :=
  ∑ L : Fin r -> Idx, theta L * beta L K

theorem contractUpper_commutator_of_second_product_rules
    {R Idx : Type*} [NonUnitalNonAssocRing R] [Fintype Idx] {r s : Nat}
    (theta theta_i theta_j theta_ij theta_ji : (Fin r -> Idx) -> R)
    (beta beta_i beta_j beta_ij beta_ji :
      (Fin r -> Idx) -> (Fin s -> Idx) -> R)
    (contract_ij contract_ji : (Fin s -> Idx) -> R)
    (hij : ∀ K,
      contract_ij K =
        contractUpper theta_ij beta K +
          contractUpper theta_j beta_i K +
          contractUpper theta_i beta_j K +
          contractUpper theta beta_ij K)
    (hji : ∀ K,
      contract_ji K =
        contractUpper theta_ji beta K +
          contractUpper theta_i beta_j K +
          contractUpper theta_j beta_i K +
          contractUpper theta beta_ji K)
    (K : Fin s -> Idx) :
    contractUpper theta (fun L K => beta_ij L K - beta_ji L K) K =
      (contract_ij K - contract_ji K) -
        contractUpper (fun L => theta_ij L - theta_ji L) beta K := by
  classical
  have hright :
      contractUpper theta (fun L K => beta_ij L K - beta_ji L K) K =
        contractUpper theta beta_ij K - contractUpper theta beta_ji K := by
    unfold contractUpper
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
  have hleft :
      contractUpper (fun L => theta_ij L - theta_ji L) beta K =
        contractUpper theta_ij beta K - contractUpper theta_ji beta K := by
    unfold contractUpper
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
  rw [hright, hleft, hij K, hji K]
  abel

theorem contractUpper_second_product_of_first_product_rules
    {R Idx : Type*} [AddCommMonoid R] [Mul R] [Fintype Idx] {r s : Nat}
    (theta theta_i theta_j theta_ij : (Fin r -> Idx) -> R)
    (beta beta_i beta_j beta_ij :
      (Fin r -> Idx) -> (Fin s -> Idx) -> R)
    (contract_ij left right : (Fin s -> Idx) -> R)
    (hcontract : ∀ K, contract_ij K = left K + right K)
    (hleft : ∀ K,
      left K =
        contractUpper theta_ij beta K +
          contractUpper theta_j beta_i K)
    (hright : ∀ K,
      right K =
        contractUpper theta_i beta_j K +
          contractUpper theta beta_ij K)
    (K : Fin s -> Idx) :
    contract_ij K =
      contractUpper theta_ij beta K +
        contractUpper theta_j beta_i K +
        contractUpper theta_i beta_j K +
        contractUpper theta beta_ij K := by
  rw [hcontract K, hleft K, hright K]
  simp only [add_assoc]

theorem contractUpper_first_product_of_local_rules
    {R Ω Idx : Type*} [AddCommMonoid R] [Mul R] [Fintype Idx] {r s : Nat}
    (D : (Ω -> R) -> R) (z₀ : Ω)
    (theta : Ω -> (Fin r -> Idx) -> R)
    (beta : Ω -> (Fin r -> Idx) -> (Fin s -> Idx) -> R)
    (thetaD : (Fin r -> Idx) -> R)
    (betaD : (Fin r -> Idx) -> (Fin s -> Idx) -> R)
    (K : Fin s -> Idx)
    (hDsum :
      D (fun z => ∑ A : Fin r -> Idx, theta z A * beta z A K) =
        ∑ A : Fin r -> Idx, D (fun z => theta z A * beta z A K))
    (hDmul : ∀ A : Fin r -> Idx,
      D (fun z => theta z A * beta z A K) =
        thetaD A * beta z₀ A K + theta z₀ A * betaD A K) :
    D (fun z => contractUpper (theta z) (beta z) K) =
      contractUpper thetaD (fun A K => beta z₀ A K) K +
        contractUpper (theta z₀) betaD K := by
  classical
  calc
    D (fun z => contractUpper (theta z) (beta z) K)
        = D (fun z => ∑ A : Fin r -> Idx, theta z A * beta z A K) := by
            rfl
    _ = ∑ A : Fin r -> Idx, D (fun z => theta z A * beta z A K) := hDsum
    _ = ∑ A : Fin r -> Idx,
          (thetaD A * beta z₀ A K + theta z₀ A * betaD A K) := by
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [hDmul A]
    _ = (∑ A : Fin r -> Idx, thetaD A * beta z₀ A K) +
          ∑ A : Fin r -> Idx, theta z₀ A * betaD A K := by
            rw [Finset.sum_add_distrib]
    _ = contractUpper thetaD (fun A K => beta z₀ A K) K +
          contractUpper (theta z₀) betaD K := by
            rfl

theorem contractUpper_first_product_of_scalar_derivation
    {R Ω Idx : Type*} [AddCommMonoid R] [Mul R] [Fintype Idx] {r s : Nat}
    (D : (Ω -> R) -> R) (z₀ : Ω)
    (theta : Ω -> (Fin r -> Idx) -> R)
    (beta : Ω -> (Fin r -> Idx) -> (Fin s -> Idx) -> R)
    (thetaD : (Fin r -> Idx) -> R)
    (betaD : (Fin r -> Idx) -> (Fin s -> Idx) -> R)
    (hDsum : ∀ f : (Fin r -> Idx) -> Ω -> R,
      D (fun z => ∑ A : Fin r -> Idx, f A z) =
        ∑ A : Fin r -> Idx, D (f A))
    (hDmul : ∀ f g : Ω -> R,
      D (fun z => f z * g z) = D f * g z₀ + f z₀ * D g)
    (hthetaD : ∀ A, D (fun z => theta z A) = thetaD A)
    (hbetaD : ∀ A K, D (fun z => beta z A K) = betaD A K)
    (K : Fin s -> Idx) :
    D (fun z => contractUpper (theta z) (beta z) K) =
      contractUpper thetaD (fun A K => beta z₀ A K) K +
        contractUpper (theta z₀) betaD K := by
  exact contractUpper_first_product_of_local_rules
    (Idx := Idx) (r := r) (s := s) D z₀ theta beta thetaD betaD K
    (hDsum (fun A z => theta z A * beta z A K))
    (fun A => by rw [hDmul, hthetaD A, hbetaD A K])

end DifferentialGeometry.Analysis.Multilinear.Coordinates

end ContractionProductRules

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Multilinear.Coordinates

open DifferentialGeometry.Analysis.Multilinear.Coordinates (contractUpper)
open scoped BigOperators

def covariantCurvAction {R Idx : Type*} [CommRing R] [Fintype Idx] {n : Nat}
    (Rm : Idx -> Idx -> Idx -> Idx -> R) (i j : Idx)
    (A : (Fin n -> Idx) -> R) (K : Fin n -> Idx) : R :=
  -∑ q : Fin n, ∑ m : Idx,
    Rm i j m (K q) * A (Function.update K q m)

private lemma contractUpper_indicator {R Idx : Type*} [CommRing R]
    [Fintype Idx] [DecidableEq Idx] {r s : Nat}
    (L : Fin r -> Idx)
    (beta : (Fin r -> Idx) -> (Fin s -> Idx) -> R)
    (K : Fin s -> Idx) :
    contractUpper (fun A : Fin r -> Idx => if A = L then (1 : R) else 0) beta K =
      beta L K := by
  classical
  unfold contractUpper
  rw [Fintype.sum_eq_single L]
  · simp
  · intro A hA
    simp [hA]

private def updateSwapEquiv {Idx : Type*} {r : Nat}
    (p : Fin r) : ((Fin r -> Idx) × Idx) ≃ ((Fin r -> Idx) × Idx) where
  toFun Am := (Function.update Am.1 p Am.2, Am.1 p)
  invFun Am := (Function.update Am.1 p Am.2, Am.1 p)
  left_inv := by
    intro Am
    cases Am with
    | mk A m =>
        ext q <;> simp
  right_inv := by
    intro Am
    cases Am with
    | mk A m =>
        ext q <;> simp

private lemma sum_indicator_update_pair {R Idx : Type*} [CommRing R]
    [Fintype Idx] [DecidableEq Idx] {r s : Nat}
    (Rm : Idx -> Idx -> Idx -> Idx -> R) (i j : Idx)
    (L : Fin r -> Idx) (p : Fin r)
    (beta : (Fin r -> Idx) -> (Fin s -> Idx) -> R)
    (K : Fin s -> Idx) :
    (∑ A : Fin r -> Idx, ∑ m : Idx,
      Rm i j m (A p) * (if Function.update A p m = L then (1 : R) else 0) *
        beta A K)
      =
    ∑ m : Idx, Rm i j (L p) m * beta (Function.update L p m) K := by
  classical
  let F : ((Fin r -> Idx) × Idx) -> R := fun Am =>
    Rm i j Am.2 (Am.1 p) *
      (if Function.update Am.1 p Am.2 = L then (1 : R) else 0) * beta Am.1 K
  let G : ((Fin r -> Idx) × Idx) -> R := fun Bm =>
    Rm i j (Bm.1 p) Bm.2 * (if Bm.1 = L then (1 : R) else 0) *
      beta (Function.update Bm.1 p Bm.2) K
  have hFG : ∑ Am, F Am = ∑ Bm, G Bm := by
    refine Fintype.sum_equiv (updateSwapEquiv (Idx := Idx) p) F G ?_
    intro Am
    cases Am with
    | mk A m =>
        simp [F, G, updateSwapEquiv]
  have hG :
      (∑ Bm, G Bm) =
        ∑ m : Idx, Rm i j (L p) m * beta (Function.update L p m) K := by
    calc
      (∑ Bm : (Fin r -> Idx) × Idx, G Bm)
          = ∑ B : Fin r -> Idx, ∑ m : Idx, G (B, m) := by
              rw [Fintype.sum_prod_type]
      _ = ∑ B : Fin r -> Idx,
            (if B = L then
              ∑ m : Idx, Rm i j (L p) m * beta (Function.update L p m) K
            else 0) := by
              refine Fintype.sum_congr _ _ ?_
              intro B
              by_cases hB : B = L
              · subst hB
                simp [G]
              · simp [G, hB]
      _ = ∑ m : Idx, Rm i j (L p) m * beta (Function.update L p m) K := by
              let S : R := ∑ m : Idx, Rm i j (L p) m *
                beta (Function.update L p m) K
              change (∑ B : Fin r -> Idx,
                (if B = L then S else 0)) = S
              calc
                (∑ B : Fin r -> Idx, (if B = L then S else 0))
                    = (if L = L then S else 0) := by
                      refine Fintype.sum_eq_single
                        (α := Fin r -> Idx) (M := R)
                        (f := fun B : Fin r -> Idx =>
                          if B = L then S else 0) L ?_
                      intro B hB
                      simp [hB]
                _ = S := by simp
  calc
    (∑ A : Fin r -> Idx, ∑ m : Idx,
      Rm i j m (A p) * (if Function.update A p m = L then (1 : R) else 0) *
        beta A K)
        = ∑ Am : (Fin r -> Idx) × Idx, F Am := by
            rw [Fintype.sum_prod_type]
    _ = ∑ Bm : (Fin r -> Idx) × Idx, G Bm := hFG
    _ = ∑ m : Idx, Rm i j (L p) m * beta (Function.update L p m) K := hG

private lemma contractUpper_covariantCurvAction_indicator {R Idx : Type*} [CommRing R]
    [Fintype Idx] [DecidableEq Idx] {r s : Nat}
    (Rm : Idx -> Idx -> Idx -> Idx -> R) (i j : Idx)
    (L : Fin r -> Idx)
    (beta : (Fin r -> Idx) -> (Fin s -> Idx) -> R)
    (K : Fin s -> Idx) :
    contractUpper
        (covariantCurvAction Rm i j
          (fun A : Fin r -> Idx => if A = L then (1 : R) else 0)) beta K =
      -∑ p : Fin r, ∑ m : Idx,
        Rm i j (L p) m * beta (Function.update L p m) K := by
  classical
  unfold contractUpper covariantCurvAction
  simp_rw [neg_mul]
  calc
    (∑ A : Fin r -> Idx,
      -((∑ q : Fin r, ∑ m : Idx,
          Rm i j m (A q) * (if Function.update A q m = L then (1 : R) else 0)) *
        beta A K))
        = -∑ A : Fin r -> Idx, (∑ q : Fin r, ∑ m : Idx,
          Rm i j m (A q) * (if Function.update A q m = L then (1 : R) else 0)) *
            beta A K := by
            simp [Finset.sum_neg_distrib]
    _ = -∑ A : Fin r -> Idx, ∑ q : Fin r, ∑ m : Idx,
          Rm i j m (A q) * (if Function.update A q m = L then (1 : R) else 0) *
            beta A K := by
            congr 1
            refine Fintype.sum_congr _ _ ?_
            intro A
            simp [Finset.sum_mul]
    _ = -∑ q : Fin r, ∑ A : Fin r -> Idx, ∑ m : Idx,
          Rm i j m (A q) * (if Function.update A q m = L then (1 : R) else 0) *
            beta A K := by
            rw [Finset.sum_comm]
    _ = -∑ q : Fin r, ∑ m : Idx,
          Rm i j (L q) m * beta (Function.update L q m) K := by
            congr 1
            refine Fintype.sum_congr _ _ ?_
            intro q
            exact sum_indicator_update_pair Rm i j L q beta K

theorem contract_covariantCurvAction_eq_mixed {R Idx : Type*} [CommRing R]
    [Fintype Idx] [DecidableEq Idx] {r s : Nat}
    (Rm : Idx -> Idx -> Idx -> Idx -> R) (i j : Idx)
    (L : Fin r -> Idx) (K : Fin s -> Idx)
    (beta : (Fin r -> Idx) -> (Fin s -> Idx) -> R) :
    covariantCurvAction Rm i j
        (contractUpper (fun B : Fin r -> Idx => if B = L then (1 : R) else 0) beta) K -
      contractUpper
        (covariantCurvAction Rm i j
          (fun B : Fin r -> Idx => if B = L then (1 : R) else 0)) beta K
      =
        (∑ p : Fin r, ∑ m : Idx,
          Rm i j (L p) m * beta (Function.update L p m) K) -
        (∑ q : Fin s, ∑ m : Idx,
          Rm i j m (K q) * beta L (Function.update K q m)) := by
  classical
  rw [contractUpper_covariantCurvAction_indicator]
  unfold covariantCurvAction
  simp_rw [contractUpper_indicator]
  ring

end DifferentialGeometry.Analysis.Multilinear.Coordinates
