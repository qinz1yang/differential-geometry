/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.Forms
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Hom.PowersetCard

@[expose] public section

open Function

namespace DifferentialGeometry.Analysis.GeometricMeasure.Currents

noncomputable section

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev IncreasingMultiIndex (n p : ℕ) := Fin n ↪o Fin p

theorem card_increasingMultiIndex (n p : ℕ) :
    Nat.card (IncreasingMultiIndex n p) = Nat.choose p n := by
  rw [Nat.card_congr Set.powersetCard.ofFinEmbEquiv,
    Set.powersetCard.card, Nat.card_fin]

abbrev NVector (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) :=
  Covector E n →L[ℝ] ℝ

def covectorNVectorPairing {n : ℕ} [FiniteDimensional ℝ E]
    (omega : Covector E n) (w : NVector E n) : ℝ :=
  w omega

def nVectorPushforward {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (n : ℕ) (L : E →L[ℝ] F) (w : NVector E n) : NVector F n :=
  w.comp (ContinuousAlternatingMap.compContinuousLinearMapCLM L)

@[simp] theorem nVectorPushforward_id [FiniteDimensional ℝ E]
    (n : ℕ) (w : NVector E n) :
    nVectorPushforward n (ContinuousLinearMap.id ℝ E) w = w := by
  ext omega
  rfl

theorem nVectorPushforward_comp
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (n : ℕ) (L : E →L[ℝ] F) (K : F →L[ℝ] G) (w : NVector E n) :
    nVectorPushforward n (K.comp L) w =
      nVectorPushforward n K (nVectorPushforward n L w) := by
  ext omega
  rfl

@[simp] theorem pairing_pullback_eq_pairing_pushforward
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {n : ℕ} (L : E →L[ℝ] F) (omega : Covector F n) (w : NVector E n) :
    covectorNVectorPairing (ContinuousAlternatingMap.compContinuousLinearMapCLM L omega) w =
      covectorNVectorPairing omega (nVectorPushforward n L w) :=
  rfl

def simpleNVector {n : ℕ} [FiniteDimensional ℝ E] (v : Fin n → E) : NVector E n :=
  (({
    toFun := fun omega : Covector E n ↦ omega v
    map_add' := by intro; simp
    map_smul' := by intro; simp
  } : Covector E n →ₗ[ℝ] ℝ).mkContinuous (∏ i, ‖v i‖) (fun omega ↦ by
    simpa [mul_comm] using ContinuousAlternatingMap.le_opNorm omega v))

@[simp] theorem simpleNVector_apply {n : ℕ} [FiniteDimensional ℝ E]
    (v : Fin n → E) (omega : Covector E n) :
    simpleNVector v omega = omega v :=
  rfl

theorem nVectorPushforward_simple
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {n : ℕ} (L : E →L[ℝ] F) (v : Fin n → E) :
    nVectorPushforward n L (simpleNVector v) = simpleNVector (L ∘ v) := by
  ext omega
  rfl

def wedgeCovectors : ∀ n : ℕ, (Fin n → (E →L[ℝ] ℝ)) → Covector E n
  | 0, _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1
  | n + 1, alpha =>
      ContinuousAlternatingMap.alternatizeUncurryFin
        ((alpha 0).smulRight (wedgeCovectors n (Fin.tail alpha)))

@[simp] theorem wedgeCovectors_zero (alpha : Fin 0 → (E →L[ℝ] ℝ)) :
    wedgeCovectors 0 alpha = ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 :=
  rfl

theorem wedgeCovectors_apply_det (n : ℕ) (alpha : Fin n → (E →L[ℝ] ℝ))
    (v : Fin n → E) :
    wedgeCovectors n alpha v =
      Matrix.det (Matrix.of fun i j ↦ alpha i (v j)) := by
  induction n with
  | zero =>
      simp [wedgeCovectors, Matrix.det_fin_zero]
  | succ n ih =>
      rw [Matrix.det_succ_row_zero]
      simp only [wedgeCovectors,
        ContinuousAlternatingMap.alternatizeUncurryFin_apply,
        ContinuousLinearMap.smulRight_apply, zsmul_eq_mul,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [ih]
      have hdet :
          Matrix.det (Matrix.of fun i k ↦ (Fin.tail alpha i) ((j.removeNth v) k)) =
            Matrix.det ((Matrix.of fun i k ↦ alpha i (v k)).submatrix
              Fin.succ j.succAbove) := by
        congr 1
      rw [hdet]
      simp [mul_assoc]

def euclideanCovectorCoordinate {n p : ℕ}
    (omega : Covector (EuclideanSpace ℝ (Fin p)) n) (alpha : IncreasingMultiIndex n p) : ℝ :=
  omega (fun j ↦ EuclideanSpace.single (alpha j) 1)

def euclideanCovectorInner {n p : ℕ}
    (omega eta : Covector (EuclideanSpace ℝ (Fin p)) n) : ℝ :=
  ∑ alpha : IncreasingMultiIndex n p,
    euclideanCovectorCoordinate omega alpha * euclideanCovectorCoordinate eta alpha

@[simp] theorem euclideanCovectorInner_apply {n p : ℕ}
    (omega eta : Covector (EuclideanSpace ℝ (Fin p)) n) :
    euclideanCovectorInner omega eta =
      ∑ alpha : IncreasingMultiIndex n p,
        euclideanCovectorCoordinate omega alpha *
          euclideanCovectorCoordinate eta alpha :=
  rfl

def euclideanNVectorCoordinate {n p : ℕ}
    (w : NVector (EuclideanSpace ℝ (Fin p)) n) (alpha : IncreasingMultiIndex n p) : ℝ :=
  w (wedgeCovectors n (fun j ↦ EuclideanSpace.proj (alpha j)))

def euclideanNVectorInner {n p : ℕ}
    (u w : NVector (EuclideanSpace ℝ (Fin p)) n) : ℝ :=
  ∑ alpha : IncreasingMultiIndex n p,
    euclideanNVectorCoordinate u alpha * euclideanNVectorCoordinate w alpha

@[simp] theorem euclideanNVectorInner_apply {n p : ℕ}
    (u w : NVector (EuclideanSpace ℝ (Fin p)) n) :
    euclideanNVectorInner u w =
      ∑ alpha : IncreasingMultiIndex n p,
        euclideanNVectorCoordinate u alpha *
          euclideanNVectorCoordinate w alpha :=
  rfl

theorem compContinuousLinearMapCLM_wedgeCovectors
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (L : E →L[ℝ] F) (alpha : Fin n → (F →L[ℝ] ℝ)) :
    ContinuousAlternatingMap.compContinuousLinearMapCLM L (wedgeCovectors n alpha) =
      wedgeCovectors n (fun i ↦ (alpha i).comp L) := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      ext w
      have htail :
          wedgeCovectors n (Fin.tail fun i => (alpha i).comp L) =
            ContinuousAlternatingMap.compContinuousLinearMapCLM L
              (wedgeCovectors n (Fin.tail alpha)) := by
        rw [ih (Fin.tail alpha)]
        rfl
      simp only [wedgeCovectors]
      rw [htail]
      simp +unfoldPartialApp [ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
        ContinuousAlternatingMap.alternatizeUncurryFin_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        Fin.removeNth, Function.comp_def]

section InnerProduct

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def vectorCovector (v : H) : Covector H 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ H ℝ 0 (innerSL ℝ v)

@[simp] theorem vectorCovector_apply (v : H) (w : Fin 1 → H) :
    vectorCovector v w = inner ℝ v (w 0) :=
  rfl

end InnerProduct

end

end DifferentialGeometry.Analysis.GeometricMeasure.Currents
