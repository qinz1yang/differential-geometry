module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Finset

namespace DifferentialGeometry
namespace Analysis
namespace InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

noncomputable def tensorInnerPointwiseBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (r : ℕ)
    (S T : ContinuousMultilinearMap ℝ (fun _ : Fin r => V) ℝ) : ℝ :=
  ∑ J : Fin r → ι,
    S (fun k => b (J k)) * T (fun k => b (J k))

noncomputable def gramMatrix (g : V →L[ℝ] V →L[ℝ] ℝ) :
    Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
  Matrix.of (fun i j => g (stdOrthonormalBasis ℝ V i) (stdOrthonormalBasis ℝ V j))

noncomputable def tensorNormSq {s : ℕ}
    (g : V →L[ℝ] V →L[ℝ] ℝ)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin s => V) ℝ) : ℝ :=
  ∑ I : Fin s → Fin (Module.finrank ℝ V),
    ∑ J : Fin s → Fin (Module.finrank ℝ V),
      (∏ k : Fin s, (gramMatrix g)⁻¹ (I k) (J k)) *
        A (fun k => stdOrthonormalBasis ℝ V (I k)) * A (fun k => stdOrthonormalBasis ℝ V (J k))

noncomputable def tensorInnerPointwise {r : ℕ}
    (S T : ContinuousMultilinearMap ℝ (fun _ : Fin r => V) ℝ) : ℝ :=
  tensorInnerPointwiseBasis (stdOrthonormalBasis ℝ V) r S T

noncomputable def tensorInner {r : ℕ}
    (S T : ContinuousMultilinearMap ℝ (fun _ : Fin r => V) ℝ) : ℝ :=
  tensorInnerPointwise S T

omit [FiniteDimensional ℝ V] in
private lemma tensorInnerPointwiseBasis_zero {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V)
    (S T : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V) ℝ) :
    tensorInnerPointwiseBasis b 0 S T = S (fun i => Fin.elim0 i) * T (fun i => Fin.elim0 i) := by
  let e0 : Fin 0 → ι := fun i => Fin.elim0 i
  have hdefault : (default : Fin 0 → ι) = e0 := by
    funext k
    exact Fin.elim0 k
  have huniv : (Finset.univ : Finset (Fin 0 → ι)) = {e0} := by
    ext J
    simp [e0, hdefault]
  rw [tensorInnerPointwiseBasis, huniv, Finset.sum_singleton]
  congr 2 <;> funext k <;> exact Fin.elim0 k

omit [FiniteDimensional ℝ V] in
private lemma tensorInnerPointwiseBasis_succ {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (r : ℕ)
    (S T : ContinuousMultilinearMap ℝ (fun _ : Fin (r + 1) => V) ℝ) :
    tensorInnerPointwiseBasis b (r + 1) S T =
      ∑ i : ι,
        tensorInnerPointwiseBasis b r (S.curryLeft (b i)) (T.curryLeft (b i)) := by
  classical
  rw [tensorInnerPointwiseBasis]
  rw [← Fintype.sum_equiv
    (Fin.consEquiv (fun _ : Fin (r + 1) => ι))
    (fun p : ι × (Fin r → ι) =>
      S (fun k => b ((Fin.cons p.1 p.2 : Fin (r + 1) → ι) k)) *
        T (fun k => b ((Fin.cons p.1 p.2 : Fin (r + 1) → ι) k)))
    (fun J : Fin (r + 1) → ι =>
      S (fun k => b (J k)) * T (fun k => b (J k)))
    (fun p => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [tensorInnerPointwiseBasis]
  refine Finset.sum_congr rfl (fun tail _ => ?_)
  have harg : (fun k : Fin (r + 1) =>
      b ((Fin.cons (α := fun _ : Fin (r + 1) => ι) i tail) k)) =
      (Fin.cons (α := fun _ : Fin (r + 1) => V) (b i) (fun k => b (tail k))) := by
    funext k
    refine Fin.cases ?_ ?_ k <;> simp
  rw [harg]
  simp [ContinuousMultilinearMap.curryLeft_apply]

private noncomputable def dualVector (φ : V →L[ℝ] ℝ) : V :=
  (InnerProductSpace.toDual ℝ V).symm φ

private lemma inner_dualVector (φ : V →L[ℝ] ℝ) (v : V) :
    ⟪dualVector φ, v⟫ = φ v := by
  unfold dualVector
  exact InnerProductSpace.toDual_symm_apply

private noncomputable def evalFirstSlot {r : ℕ}
    (S : ContinuousMultilinearMap ℝ (fun _ : Fin (r + 1) => V) ℝ)
    (tail : Fin r → V) : V →L[ℝ] ℝ :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => V) ℝ tail).comp S.curryLeft

omit [FiniteDimensional ℝ V] in
private lemma evalFirstSlot_apply {r : ℕ}
    (S : ContinuousMultilinearMap ℝ (fun _ : Fin (r + 1) => V) ℝ)
    (tail : Fin r → V) (v : V) :
    evalFirstSlot S tail v = S (Fin.cons v tail) := by
  simp [evalFirstSlot, ContinuousMultilinearMap.curryLeft_apply]

private lemma sum_first_slot_eq {ι : Type*} [Fintype ι] {r : ℕ}
    (b : OrthonormalBasis ι ℝ V) (tail : Fin r → V)
    (S T : ContinuousMultilinearMap ℝ (fun _ : Fin (r + 1) => V) ℝ) :
    (∑ a : Fin (Module.finrank ℝ V),
        S (Fin.cons (stdOrthonormalBasis ℝ V a) tail) * T (Fin.cons (stdOrthonormalBasis ℝ V a) tail)) =
      ∑ c : ι, S (Fin.cons (b c) tail) * T (Fin.cons (b c) tail) := by
  classical
  let φ := evalFirstSlot S tail
  let ψ := evalFirstSlot T tail
  let wφ := dualVector φ
  let wψ := dualVector ψ
  have hφ : ∀ v : V, φ v = ⟪wφ, v⟫ := fun v => (inner_dualVector φ v).symm
  have hψ : ∀ v : V, ψ v = ⟪wψ, v⟫ := fun v => (inner_dualVector ψ v).symm
  have hleft :
      (∑ a : Fin (Module.finrank ℝ V),
        S (Fin.cons (stdOrthonormalBasis ℝ V a) tail) * T (Fin.cons (stdOrthonormalBasis ℝ V a) tail)) =
        ⟪wφ, wψ⟫ := by
    calc
      (∑ a : Fin (Module.finrank ℝ V),
        S (Fin.cons (stdOrthonormalBasis ℝ V a) tail) * T (Fin.cons (stdOrthonormalBasis ℝ V a) tail))
          = ∑ a : Fin (Module.finrank ℝ V),
              φ (stdOrthonormalBasis ℝ V a) * ψ (stdOrthonormalBasis ℝ V a) := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [evalFirstSlot_apply, evalFirstSlot_apply]
      _ = ∑ a : Fin (Module.finrank ℝ V),
              ⟪wφ, stdOrthonormalBasis ℝ V a⟫ * ⟪stdOrthonormalBasis ℝ V a, wψ⟫ := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [hφ, hψ, real_inner_comm (stdOrthonormalBasis ℝ V a) wψ]
      _ = ⟪wφ, wψ⟫ := (stdOrthonormalBasis ℝ V).sum_inner_mul_inner wφ wψ
  have hright :
      (∑ c : ι, S (Fin.cons (b c) tail) * T (Fin.cons (b c) tail)) =
        ⟪wφ, wψ⟫ := by
    calc
      (∑ c : ι, S (Fin.cons (b c) tail) * T (Fin.cons (b c) tail))
          = ∑ c : ι, φ (b c) * ψ (b c) := by
            refine Finset.sum_congr rfl (fun c _ => ?_)
            rw [evalFirstSlot_apply, evalFirstSlot_apply]
      _ = ∑ c : ι, ⟪wφ, b c⟫ * ⟪b c, wψ⟫ := by
            refine Finset.sum_congr rfl (fun c _ => ?_)
            rw [hφ, hψ, real_inner_comm (b c) wψ]
      _ = ⟪wφ, wψ⟫ := b.sum_inner_mul_inner wφ wψ
  exact hleft.trans hright.symm


theorem tensorInnerPointwise_eq_sum_apply_orthonormalBasis
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {r : ℕ}
    (S T : ContinuousMultilinearMap ℝ (fun _ : Fin r => V) ℝ) :
    tensorInnerPointwise S T =
      ∑ J : Fin r → ι, S (fun k => b (J k)) * T (fun k => b (J k)) := by
  induction r with
  | zero =>
      rw [tensorInnerPointwise, tensorInnerPointwiseBasis_zero]
      change S (fun i => Fin.elim0 i) * T (fun i => Fin.elim0 i) =
        tensorInnerPointwiseBasis b 0 S T
      rw [tensorInnerPointwiseBasis_zero]
  | succ r ih =>
      calc
        tensorInnerPointwise S T
            = ∑ a : Fin (Module.finrank ℝ V),
                tensorInnerPointwise (S.curryLeft (stdOrthonormalBasis ℝ V a))
                  (T.curryLeft (stdOrthonormalBasis ℝ V a)) := by
              rw [tensorInnerPointwise, tensorInnerPointwiseBasis_succ]
              rfl
        _ = ∑ a : Fin (Module.finrank ℝ V), ∑ J : Fin r → ι,
              S (Fin.cons (stdOrthonormalBasis ℝ V a) (fun k => b (J k))) *
                T (Fin.cons (stdOrthonormalBasis ℝ V a) (fun k => b (J k))) := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              exact ih (S.curryLeft (stdOrthonormalBasis ℝ V a)) (T.curryLeft (stdOrthonormalBasis ℝ V a))
        _ = ∑ J : Fin r → ι, ∑ a : Fin (Module.finrank ℝ V),
              S (Fin.cons (stdOrthonormalBasis ℝ V a) (fun k => b (J k))) *
                T (Fin.cons (stdOrthonormalBasis ℝ V a) (fun k => b (J k))) := by
              rw [Finset.sum_comm]
        _ = ∑ J : Fin r → ι, ∑ c : ι,
              S (Fin.cons (b c) (fun k => b (J k))) *
                T (Fin.cons (b c) (fun k => b (J k))) := by
              refine Finset.sum_congr rfl (fun J _ => ?_)
              exact sum_first_slot_eq b (fun k => b (J k)) S T
        _ = ∑ J : Fin (r + 1) → ι,
              S (fun k => b (J k)) * T (fun k => b (J k)) := by
              rw [Finset.sum_comm]
              change (∑ y : ι,
                tensorInnerPointwiseBasis b r (S.curryLeft (b y))
                  (T.curryLeft (b y))) =
                ∑ J : Fin (r + 1) → ι,
                  S (fun k => b (J k)) * T (fun k => b (J k))
              exact (tensorInnerPointwiseBasis_succ b r S T).symm.trans rfl

noncomputable def tensorSlotMap {r : ℕ} (A : V →L[ℝ] V) (j : Fin r)
    (W : ContinuousMultilinearMap ℝ (fun _ : Fin r => V) ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin r => V) ℝ :=
  W.compContinuousLinearMap
    (fun k : Fin r => if k = j then A else ContinuousLinearMap.id ℝ V)

omit [FiniteDimensional ℝ V] in
@[simp] theorem tensorSlotMap_apply {r : ℕ} (A : V →L[ℝ] V) (j : Fin r)
    (W : ContinuousMultilinearMap ℝ (fun _ : Fin r => V) ℝ) (v : Fin r → V) :
    tensorSlotMap A j W v = W (Function.update v j (A (v j))) := by
  rw [tensorSlotMap, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext k
  by_cases h : k = j <;> simp [h]

private lemma sum_slot_self_adjoint {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ V) (A : V →L[ℝ] V)
    (hA : ∀ x y : V, ⟪A x, y⟫ = ⟪x, A y⟫)
    (φ ψ : V →L[ℝ] ℝ) :
    (∑ a : ι, φ (e a) * ψ (A (e a))) =
      ∑ a : ι, φ (A (e a)) * ψ (e a) := by
  classical
  let wφ := dualVector φ
  let wψ := dualVector ψ
  have hφ : ∀ v : V, φ v = ⟪wφ, v⟫ := fun v => (inner_dualVector φ v).symm
  have hψ : ∀ v : V, ψ v = ⟪wψ, v⟫ := fun v => (inner_dualVector ψ v).symm
  have hleft :
      (∑ a : ι, φ (e a) * ψ (A (e a))) = ⟪wφ, A wψ⟫ := by
    calc
      (∑ a : ι, φ (e a) * ψ (A (e a)))
          = ∑ a : ι, ⟪wφ, e a⟫ * ⟪wψ, A (e a)⟫ := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [hφ, hψ]
      _ = ∑ a : ι, ⟪wφ, e a⟫ * ⟪A wψ, e a⟫ := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [hA wψ (e a)]
      _ = ∑ a : ι, ⟪wφ, e a⟫ * ⟪e a, A wψ⟫ := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [real_inner_comm (A wψ) (e a)]
      _ = ⟪wφ, A wψ⟫ := e.sum_inner_mul_inner wφ (A wψ)
  have hright :
      (∑ a : ι, φ (A (e a)) * ψ (e a)) = ⟪A wφ, wψ⟫ := by
    calc
      (∑ a : ι, φ (A (e a)) * ψ (e a))
          = ∑ a : ι, ⟪wφ, A (e a)⟫ * ⟪wψ, e a⟫ := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [hφ, hψ]
      _ = ∑ a : ι, ⟪A wφ, e a⟫ * ⟪wψ, e a⟫ := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [hA wφ (e a)]
      _ = ∑ a : ι, ⟪A wφ, e a⟫ * ⟪e a, wψ⟫ := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [real_inner_comm (wψ) (e a)]
      _ = ⟪A wφ, wψ⟫ := e.sum_inner_mul_inner (A wφ) wψ
  exact hleft.trans ((hA wφ wψ).symm.trans hright.symm)

private lemma sum_slot_apply_le {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ V) (A : V →L[ℝ] V)
    (hA : ∀ x y : V, ⟪A x, y⟫ = ⟪x, A y⟫)
    {κ : ℝ} (hκ : ∀ v : V, ⟪A v, v⟫ ≤ κ * ⟪v, v⟫)
    (φ : V →L[ℝ] ℝ) :
    (∑ a : ι, φ (e a) * φ (A (e a))) ≤
      κ * ∑ a : ι, φ (e a) ^ 2 := by
  classical
  let w := dualVector φ
  have hw : ∀ v : V, φ v = ⟪w, v⟫ := fun v => (inner_dualVector φ v).symm
  have hsum :
      (∑ a : ι, φ (e a) * φ (A (e a))) = ⟪w, A w⟫ := by
    calc
      (∑ a : ι, φ (e a) * φ (A (e a)))
          = ∑ a : ι, ⟪w, e a⟫ * ⟪w, A (e a)⟫ := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [hw (e a), hw (A (e a))]
      _ = ∑ a : ι, ⟪w, e a⟫ * ⟪A w, e a⟫ := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [hA w (e a)]
      _ = ∑ a : ι, ⟪w, e a⟫ * ⟪e a, A w⟫ := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [real_inner_comm (A w) (e a)]
      _ = ⟪w, A w⟫ := e.sum_inner_mul_inner w (A w)
  have hnorm : (∑ a : ι, φ (e a) ^ 2) = ⟪w, w⟫ := by
    calc
      (∑ a : ι, φ (e a) ^ 2) = ∑ a : ι, ⟪w, e a⟫ * ⟪w, e a⟫ := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [hw]
        ring
      _ = ∑ a : ι, ⟪w, e a⟫ * ⟪e a, w⟫ := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [real_inner_comm w (e a)]
      _ = ⟪w, w⟫ := e.sum_inner_mul_inner w w
  rw [hsum, hnorm]
  simpa [real_inner_comm] using hκ w

private lemma sum_slot_insertNth {ι : Type*} [Fintype ι] {s : ℕ}
    (j : Fin (s + 1)) (f : (Fin (s + 1) → ι) → ℝ) :
    (∑ J : Fin (s + 1) → ι, f J) =
      ∑ a : ι, ∑ tail : Fin s → ι, f (Fin.insertNth j a tail) := by
  classical
  rw [← (Fin.insertNthEquiv (fun _ : Fin (s + 1) => ι) j).sum_comp f]
  rw [Fintype.sum_prod_type]
  rfl

theorem tensorInner_slotMap_le {ι : Type*} [Fintype ι]
    (A : V →L[ℝ] V)
    (hA : ∀ x y : V, ⟪A x, y⟫ = ⟪x, A y⟫)
    {κ : ℝ} (hκ : ∀ v : V, ⟪A v, v⟫ ≤ κ * ⟪v, v⟫)
    {r : ℕ} (W : ContinuousMultilinearMap ℝ (fun _ : Fin r => V) ℝ)
    (j : Fin r) (e : OrthonormalBasis ι ℝ V) (z : Fin r → V) :
    (∑ a : ι, W (Function.update z j (e a)) *
      W (Function.update z j (A (e a)))) ≤
      κ * ∑ a : ι, W (Function.update z j (e a)) ^ 2 := by
  classical
  let φ := W.toContinuousLinearMap z j
  have hφ : ∀ v : V, φ v = W (Function.update z j v) := by
    intro v
    exact ContinuousMultilinearMap.toContinuousLinearMap_apply W z j v
  simpa only [hφ] using sum_slot_apply_le e A hA hκ φ

theorem sum_slotMap_self_adjoint
    (A : V →L[ℝ] V)
    (hA : ∀ x y : V, ⟪A x, y⟫ = ⟪x, A y⟫)
    {r : ℕ} (W Z : ContinuousMultilinearMap ℝ (fun _ : Fin r => V) ℝ)
    (j : Fin r) (e : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (z : Fin r → V) :
    (∑ a : Fin (Module.finrank ℝ V),
      W (Function.update z j (A (e a))) *
        Z (Function.update z j (e a))) =
      ∑ a : Fin (Module.finrank ℝ V),
        W (Function.update z j (e a)) *
          Z (Function.update z j (A (e a))) := by
  classical
  let φ : V →L[ℝ] ℝ := W.toContinuousLinearMap z j
  let ψ : V →L[ℝ] ℝ := Z.toContinuousLinearMap z j
  have hφ : ∀ v : V, φ v = W (Function.update z j v) := fun v =>
    ContinuousMultilinearMap.toContinuousLinearMap_apply W z j v
  have hψ : ∀ v : V, ψ v = Z (Function.update z j v) := fun v =>
    ContinuousMultilinearMap.toContinuousLinearMap_apply Z z j v
  simpa only [hφ, hψ] using (sum_slot_self_adjoint e A hA φ ψ).symm

theorem tensorInner_slotMap_self_adjoint
    (A : V →L[ℝ] V)
    (hA : ∀ x y : V, ⟪A x, y⟫ = ⟪x, A y⟫)
    {r : ℕ} (W Z : ContinuousMultilinearMap ℝ (fun _ : Fin r => V) ℝ)
    (j : Fin r) :
    tensorInner (tensorSlotMap A j W) Z =
      tensorInner W (tensorSlotMap A j Z) := by
  classical
  rw [tensorInner, tensorInner, tensorInnerPointwise_eq_sum_apply_orthonormalBasis
    (stdOrthonormalBasis ℝ V) W (tensorSlotMap A j Z),
    tensorInnerPointwise_eq_sum_apply_orthonormalBasis (stdOrthonormalBasis ℝ V)
      (tensorSlotMap A j W) Z]
  simp only [tensorSlotMap_apply]
  cases r with
  | zero => exact Fin.elim0 j
  | succ s =>
      rw [sum_slot_insertNth j
        (fun J : Fin (s + 1) → Fin (Module.finrank ℝ V) =>
          (fun v => W (Function.update v j (A (v j)))) (fun k => stdOrthonormalBasis ℝ V (J k)) *
            Z (fun k => stdOrthonormalBasis ℝ V (J k)))]
      rw [sum_slot_insertNth j
        (fun J : Fin (s + 1) → Fin (Module.finrank ℝ V) =>
          W (fun k => stdOrthonormalBasis ℝ V (J k)) *
            (fun v => Z (Function.update v j (A (v j)))) (fun k => stdOrthonormalBasis ℝ V (J k)))]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun tail _ => ?_)
      let f : Fin s → V := fun k => stdOrthonormalBasis ℝ V (tail k)
      let z0 : Fin (s + 1) → V := Fin.insertNth j (0 : V) f
      let φ : V →L[ℝ] ℝ := W.toContinuousLinearMap z0 j
      let ψ : V →L[ℝ] ℝ := Z.toContinuousLinearMap z0 j
      have hφ : ∀ v : V, φ v = W (Function.update z0 j v) := fun v =>
        ContinuousMultilinearMap.toContinuousLinearMap_apply W z0 j v
      have hψ : ∀ v : V, ψ v = Z (Function.update z0 j v) := fun v =>
        ContinuousMultilinearMap.toContinuousLinearMap_apply Z z0 j v
      have hz_eq : ∀ a : Fin (Module.finrank ℝ V),
          (fun k : Fin (s + 1) =>
            stdOrthonormalBasis ℝ V
              ((Fin.insertNth (α := fun _ : Fin (s + 1) => Fin (Module.finrank ℝ V))
                j a tail) k)) =
            Fin.insertNth j (stdOrthonormalBasis ℝ V a) f := by
        intro a
        funext k
        refine Fin.succAboveCases j ?_ ?_ k <;> simp [f]
      have hleft :
          (∑ a : Fin (Module.finrank ℝ V),
            W (Function.update
              (fun k : Fin (s + 1) =>
                stdOrthonormalBasis ℝ V
                  ((Fin.insertNth (α := fun _ : Fin (s + 1) => Fin (Module.finrank ℝ V))
                    j a tail) k)) j (A (stdOrthonormalBasis ℝ V a))) *
              Z (fun k : Fin (s + 1) => stdOrthonormalBasis ℝ V
                ((Fin.insertNth (α := fun _ : Fin (s + 1) => Fin (Module.finrank ℝ V))
                  j a tail) k))) =
            ∑ a : Fin (Module.finrank ℝ V), φ (A (stdOrthonormalBasis ℝ V a)) * ψ (stdOrthonormalBasis ℝ V a) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [hz_eq a, Fin.update_insertNth]
        simp [φ, ψ, z0, f, hφ, hψ]
      have hright :
          (∑ a : Fin (Module.finrank ℝ V),
            W (fun k : Fin (s + 1) => stdOrthonormalBasis ℝ V
              ((Fin.insertNth (α := fun _ : Fin (s + 1) => Fin (Module.finrank ℝ V))
                j a tail) k)) *
              Z (Function.update
                (fun k : Fin (s + 1) =>
                  stdOrthonormalBasis ℝ V
                    ((Fin.insertNth (α := fun _ : Fin (s + 1) => Fin (Module.finrank ℝ V))
                      j a tail) k)) j (A (stdOrthonormalBasis ℝ V a)))) =
            ∑ a : Fin (Module.finrank ℝ V), φ (stdOrthonormalBasis ℝ V a) * ψ (A (stdOrthonormalBasis ℝ V a)) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [hz_eq a, Fin.update_insertNth]
        simp [φ, ψ, z0, f, hφ, hψ]
      simp only [Fin.insertNth_apply_same]
      change (∑ a : Fin (Module.finrank ℝ V),
          W (Function.update
            (fun k : Fin (s + 1) => stdOrthonormalBasis ℝ V
              ((Fin.insertNth (α := fun _ : Fin (s + 1) => Fin (Module.finrank ℝ V))
                j a tail) k)) j (A (stdOrthonormalBasis ℝ V a))) *
            Z (fun k : Fin (s + 1) => stdOrthonormalBasis ℝ V
              ((Fin.insertNth (α := fun _ : Fin (s + 1) => Fin (Module.finrank ℝ V))
                j a tail) k))) =
        ∑ a : Fin (Module.finrank ℝ V),
          W (fun k : Fin (s + 1) => stdOrthonormalBasis ℝ V
            ((Fin.insertNth (α := fun _ : Fin (s + 1) => Fin (Module.finrank ℝ V))
              j a tail) k)) *
            Z (Function.update
              (fun k : Fin (s + 1) => stdOrthonormalBasis ℝ V
                ((Fin.insertNth (α := fun _ : Fin (s + 1) => Fin (Module.finrank ℝ V))
                  j a tail) k)) j (A (stdOrthonormalBasis ℝ V a)))
      rw [hleft, hright]
      exact (sum_slot_self_adjoint (stdOrthonormalBasis ℝ V) A hA φ ψ).symm

private lemma gramMatrix_innerSL :
    gramMatrix (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) = 1 := by
  ext i j
  rw [gramMatrix, Matrix.of_apply, Matrix.one_apply, innerSL_apply_apply]
  exact (stdOrthonormalBasis ℝ V).inner_eq_ite i j

omit [FiniteDimensional ℝ V] in
private lemma prod_identity_entry {s : ℕ}
    (I J : Fin s → Fin (Module.finrank ℝ V)) :
    (∏ k : Fin s,
      (1 : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ)
        (I k) (J k)) = if I = J then 1 else 0 := by
  simp only [Matrix.one_apply]
  rw [Fintype.prod_boole]
  by_cases h : I = J
  · subst h
    simp
  · have h' : ¬ ∀ k : Fin s, I k = J k := by
      intro hk
      exact h (funext hk)
    simp [h, h']

theorem tensorNormSq_innerSL_eq_tensorInnerPointwise {s : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin s => V) ℝ) :
    tensorNormSq (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) A = tensorInnerPointwise A A := by
  rw [tensorNormSq, tensorInnerPointwise, gramMatrix_innerSL, inv_one]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  rw [Finset.sum_congr rfl (fun J _ => by rw [prod_identity_entry I J])]
  rw [Finset.sum_eq_single I]
  · simp
  · intro J _ hJ
    simp [Ne.symm hJ]
  · intro hI
    exact absurd (Finset.mem_univ I) hI

noncomputable def metricTraceFirstTwoCLM {s : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (s + 2) => V) ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin s => V) ℝ :=
  ∑ i : Fin (Module.finrank ℝ V),
    (T.curryLeft (stdOrthonormalBasis ℝ V i)).curryLeft (stdOrthonormalBasis ℝ V i)

@[simp] theorem metricTraceFirstTwoCLM_apply {s : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (s + 2) => V) ℝ)
    (tail : Fin s → V) :
    metricTraceFirstTwoCLM T tail =
      ∑ i : Fin (Module.finrank ℝ V),
        T (Fin.cons (stdOrthonormalBasis ℝ V i) (Fin.cons (stdOrthonormalBasis ℝ V i) tail)) := by
  simp [metricTraceFirstTwoCLM, ContinuousMultilinearMap.curryLeft_apply]

private noncomputable def bilinFormOfCLM (g : V →L[ℝ] V →L[ℝ] ℝ) :
    LinearMap.BilinForm ℝ V :=
  { toFun := fun v => (g v).toLinearMap
    map_add' := by
      intro x y
      ext z
      simp
    map_smul' := by
      intro c x
      ext z
      simp }

omit [FiniteDimensional ℝ V] in
@[simp] private lemma bilinFormOfCLM_apply (g : V →L[ℝ] V →L[ℝ] ℝ)
    (x y : V) : bilinFormOfCLM g x y = g x y := rfl

private lemma gramMatrix_posDef (g : V →L[ℝ] V →L[ℝ] ℝ)
    (hgsymm : ∀ x y, g x y = g y x)
    (hg : ∀ v, v ≠ 0 → 0 < g v v) :
    (gramMatrix g).PosDef := by
  let B := bilinFormOfCLM g
  have hB : B.IsSymm := ⟨fun x y => by simpa [B] using hgsymm x y⟩
  have hQ : B.toQuadraticMap.PosDef := by
    intro v hv
    simpa [B] using hg v hv
  have hmatrix :=
    (LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix (stdOrthonormalBasis ℝ V).toBasis B hB).mp hQ
  have hmatrix' : (Matrix.of (fun i j =>
      g (stdOrthonormalBasis ℝ V i) (stdOrthonormalBasis ℝ V j))).PosDef := by
    convert hmatrix using 1
    ext i j
    simp [B, bilinFormOfCLM]
  simpa [gramMatrix] using hmatrix' 

private lemma gramMatrix_isUnit_det (g : V →L[ℝ] V →L[ℝ] ℝ)
    (hgsymm : ∀ x y, g x y = g y x)
    (hg : ∀ v, v ≠ 0 → 0 < g v v) :
    IsUnit (gramMatrix g).det := by
  exact (Matrix.isUnit_iff_isUnit_det (gramMatrix g)).mp
    (gramMatrix_posDef g hgsymm hg).isUnit

private lemma gramMatrix_scale (g : V →L[ℝ] V →L[ℝ] ℝ) (c : ℝ) :
    gramMatrix (c • g) = c • gramMatrix g := by
  ext i j
  simp [gramMatrix, Matrix.smul_apply]

theorem tensorNormSq_scale (g : V →L[ℝ] V →L[ℝ] ℝ)
    (hgsymm : ∀ x y, g x y = g y x)
    (hg : ∀ v, v ≠ 0 → 0 < g v v)
    {c : ℝ} (hc : 0 < c) {s : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin s => V) ℝ) :
    tensorNormSq (c • g) A = c ^ (-(s : ℤ)) * tensorNormSq g A := by
  classical
  rw [tensorNormSq, tensorNormSq, gramMatrix_scale]
  let u : ℝˣ := Units.mk0 c (ne_of_gt hc)
  have hu : (u : ℝ) = c := rfl
  rw [show c • gramMatrix g = (u : ℝ) • gramMatrix g by rw [hu]]
  rw [show ((u : ℝ) • gramMatrix g) = u • gramMatrix g by rw [Units.smul_def]]
  rw [Matrix.inv_smul' (A := gramMatrix g) u (gramMatrix_isUnit_det g hgsymm hg)]
  have hprod : ∀ (I J : Fin s → Fin (Module.finrank ℝ V)),
      (∏ k : Fin s,
        ((u⁻¹ : ℝˣ) • (gramMatrix g)⁻¹) (I k) (J k)) =
        (((u⁻¹ : ℝˣ) : ℝ)) ^ s * ∏ k : Fin s, (gramMatrix g)⁻¹ (I k) (J k) := by
    intro I J
    simp only [Units.smul_def, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hinner : ∀ I : Fin s → Fin (Module.finrank ℝ V),
      (∑ J : Fin s → Fin (Module.finrank ℝ V),
        (((u⁻¹ : ℝˣ) : ℝ) ^ s * ∏ k : Fin s, (gramMatrix g)⁻¹ (I k) (J k)) *
          A (fun k => stdOrthonormalBasis ℝ V (I k)) * A (fun k => stdOrthonormalBasis ℝ V (J k))) =
        (((u⁻¹ : ℝˣ) : ℝ) ^ s) * ∑ J : Fin s → Fin (Module.finrank ℝ V),
          (∏ k : Fin s, (gramMatrix g)⁻¹ (I k) (J k)) *
            A (fun k => stdOrthonormalBasis ℝ V (I k)) * A (fun k => stdOrthonormalBasis ℝ V (J k)) := by
    intro I
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    ring
  simp_rw [hprod, hinner]
  rw [← Finset.mul_sum]
  congr 1
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  simp [u]

theorem tensorNormSq_innerSL_eq_sum_sq {r : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin r => V) ℝ) :
    tensorNormSq (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) A =
      ∑ J : Fin r → Fin (Module.finrank ℝ V),
        A (fun k => stdOrthonormalBasis ℝ V (J k)) ^ 2 := by
  rw [tensorNormSq_innerSL_eq_tensorInnerPointwise, tensorInnerPointwise,
    tensorInnerPointwiseBasis]
  simp only [pow_two]

theorem tensorNormSq_innerSL_eq_sum_apply_orthonormalBasis
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {s : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin s => V) ℝ) :
    tensorNormSq (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) A =
      ∑ J : Fin s → ι, A (fun k => b (J k)) ^ 2 := by
  rw [tensorNormSq_innerSL_eq_tensorInnerPointwise,
    tensorInnerPointwise_eq_sum_apply_orthonormalBasis b]
  simp only [pow_two]

theorem tensorNormSq_innerSL_nonneg {r : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin r => V) ℝ) :
    0 ≤ tensorNormSq (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) A := by
  rw [tensorNormSq_innerSL_eq_sum_sq]
  exact Finset.sum_nonneg (fun J _ => sq_nonneg _)

private lemma abs_apply_basis_le_sqrt {r : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin r => V) ℝ)
    (J : Fin r → Fin (Module.finrank ℝ V)) :
    |A (fun k => stdOrthonormalBasis ℝ V (J k))| ≤
      Real.sqrt (tensorNormSq (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) A) := by
  rw [tensorNormSq_innerSL_eq_sum_sq, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  exact Finset.single_le_sum
    (fun J' _ => sq_nonneg (A (fun k => stdOrthonormalBasis ℝ V (J' k)))) (Finset.mem_univ J)

private lemma cons_stdBasis_eq {r : ℕ}
    (i : Fin (Module.finrank ℝ V)) (tail : Fin r → Fin (Module.finrank ℝ V)) :
    (fun k : Fin (r + 2) =>
      stdOrthonormalBasis ℝ V
        ((Fin.cons (α := fun _ : Fin (r + 2) => Fin (Module.finrank ℝ V))
          i (Fin.cons (α := fun _ : Fin (r + 1) => Fin (Module.finrank ℝ V))
            i tail)) k)) =
      Fin.cons (stdOrthonormalBasis ℝ V i) (Fin.cons (stdOrthonormalBasis ℝ V i) (fun k => stdOrthonormalBasis ℝ V (tail k))) := by
  funext k
  refine Fin.cases ?_ ?_ k
  · simp
  · intro k
    refine Fin.cases ?_ ?_ k <;> simp

theorem metricTrace_normSq_le {s : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (s + 2) => V) ℝ) :
    tensorNormSq (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) (metricTraceFirstTwoCLM T) ≤
      (Module.finrank ℝ V : ℝ) ^ (s + 2) * tensorNormSq (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) T := by
  classical
  let n : ℕ := Module.finrank ℝ V
  let NV : ℝ := Real.sqrt (tensorNormSq (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) T)
  have hNVnn : 0 ≤ NV := Real.sqrt_nonneg _
  have hcomp : ∀ φ : Fin s → Fin n,
      |metricTraceFirstTwoCLM T (fun k => stdOrthonormalBasis ℝ V (φ k))| ≤ (n : ℝ) * NV := by
    intro φ
    rw [metricTraceFirstTwoCLM_apply]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ i : Fin n,
        |T (Fin.cons (stdOrthonormalBasis ℝ V i) (Fin.cons (stdOrthonormalBasis ℝ V i)
          (fun k => stdOrthonormalBasis ℝ V (φ k))))| ≤ NV := by
      intro i
      have hbasis := abs_apply_basis_le_sqrt T (Fin.cons i (Fin.cons i φ))
      rwa [cons_stdBasis_eq] at hbasis
    calc
      (∑ i : Fin n, |T (Fin.cons (stdOrthonormalBasis ℝ V i) (Fin.cons (stdOrthonormalBasis ℝ V i)
          (fun k => stdOrthonormalBasis ℝ V (φ k))))|)
          ≤ ∑ _i : Fin n, NV := Finset.sum_le_sum (fun i _ => hterm i)
      _ = (n : ℝ) * NV := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcard : (Fintype.card (Fin s → Fin n) : ℝ) = (n : ℝ) ^ s := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_num
  rw [tensorNormSq_innerSL_eq_sum_sq]
  calc
    (∑ φ : Fin s → Fin n,
        metricTraceFirstTwoCLM T (fun k => stdOrthonormalBasis ℝ V (φ k)) ^ 2)
        ≤ ∑ _φ : Fin s → Fin n, ((n : ℝ) * NV) ^ 2 := by
          refine Finset.sum_le_sum (fun φ _ => ?_)
          have h := hcomp φ
          have hright : 0 ≤ (n : ℝ) * NV := mul_nonneg (Nat.cast_nonneg _) hNVnn
          exact sq_le_sq.mpr (by simpa [abs_of_nonneg hright] using h)
    _ = (Fintype.card (Fin s → Fin n) : ℝ) * ((n : ℝ) * NV) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (n : ℝ) ^ (s + 2) * tensorNormSq (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) T := by
          rw [hcard]
          have hNV2 : NV ^ 2 = tensorNormSq (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) T :=
            Real.sq_sqrt (tensorNormSq_innerSL_nonneg T)
          rw [mul_pow, hNV2, pow_add]
          ring

end InnerProductSpace
end Analysis
end DifferentialGeometry
