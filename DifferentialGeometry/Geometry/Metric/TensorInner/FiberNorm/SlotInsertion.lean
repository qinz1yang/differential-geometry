module

public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.TensorRS
public import DifferentialGeometry.Geometry.TensorField.SlotSubstitution
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Evaluation

@[expose] public section

open DifferentialGeometry.TensorMetric
  (coframeS coframeS_apply exists_tangent_orthonormalBasis_with_norm_sum fiberNormSqComponent
    riemannianFiberNormSq)
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace TensorMetric


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

open DifferentialGeometry.TensorMultilinear

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma curry_symm_smul (s : ℕ) (x : M) (c : ℝ)
    (a : TangentSpace I x →L[ℝ] Tensor0SSpace (s + 1) I x) :
    (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (s + 1) x).symm (c • a) =
      c • (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (s + 1) x).symm a := by
  apply Tensor0SSpace.toModel_injective (I := I) (M := M)
  ext vv
  rw [show vv = Fin.cons (vv 0) (Matrix.vecTail vv) from (Fin.cons_self_tail vv).symm]
  rw [← tensor0S_curry_toModel_apply
    (T := (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (s + 1) x).symm (c • a))]
  simp only [ContinuousLinearEquiv.apply_symm_apply, smul_apply,
    Tensor0SSpace.toModel_smul, smul_apply]
  rw [← tensor0S_curry_toModel_apply
    (T := (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (s + 1) x).symm a)]
  simp only [ContinuousLinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma curry_symm_add (s : ℕ) (x : M)
    (a b : TangentSpace I x →L[ℝ] Tensor0SSpace (s + 1) I x) :
    (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (s + 1) x).symm (a + b) =
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (s + 1) x).symm a +
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (s + 1) x).symm b := by
  apply Tensor0SSpace.toModel_injective (I := I) (M := M)
  ext vv
  rw [show vv = Fin.cons (vv 0) (Matrix.vecTail vv) from (Fin.cons_self_tail vv).symm]
  rw [← tensor0S_curry_toModel_apply
    (T := (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (s + 1) x).symm (a + b))]
  simp only [ContinuousLinearEquiv.apply_symm_apply, add_apply,
    Tensor0SSpace.toModel_add]
  rw [← tensor0S_curry_toModel_apply
    (T := (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (s + 1) x).symm a),
    ← tensor0S_curry_toModel_apply (T := (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (s + 1) x).symm b)]
  simp only [ContinuousLinearEquiv.apply_symm_apply]

def slotInsertBilinearCurriedCLM (s : ℕ) (x : M)
    (Term : TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x))
    (D : Tensor0SSpace (s + 1) I x) : TangentSpace I x →L[ℝ] Tensor0SSpace (s + 1) I x :=
  haveI : FiniteDimensional ℝ (Tensor0SSpace (s + 1) I x) := inferInstance
  LinearMap.toContinuousLinearMap
    { toFun := fun v0 => slotInsertEndoFib (I := I) (M := M) (s + 1) 0 x (Term v0) D
      map_add' := fun a b => by
        rw [map_add (Term), slotInsertEndoFib_add_left (I := I) (M := M) (s+1) 0 x (Term a) (Term b),
          add_apply]
      map_smul' := fun c a => by
        rw [map_smul (Term)]
        rw [slotInsertEndoFib_smul_left (I := I) (M := M) (s+1) 0 x c (Term a)]
        rfl }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma slotInsertBilinearCurryCLM_apply (s : ℕ) (x : M)
    (Term : TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x))
    (D : Tensor0SSpace (s + 1) I x) (v0 : TangentSpace I x) :
    slotInsertBilinearCurriedCLM (I := I) (M := M) s x Term D v0 =
      slotInsertEndoFib (I := I) (M := M) (s + 1) 0 x (Term v0) D := by
  unfold slotInsertBilinearCurriedCLM
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma slotInsertBilinearCurryCLM_add (s : ℕ) (x : M)
    (Term : TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x))
    (D D' : Tensor0SSpace (s + 1) I x) :
    slotInsertBilinearCurriedCLM (I := I) (M := M) s x Term (D + D') =
      slotInsertBilinearCurriedCLM (I := I) (M := M) s x Term D + slotInsertBilinearCurriedCLM
        (I := I) (M := M) s x Term D' := by
  apply ContinuousLinearMap.ext; intro v0
  simp only [add_apply, slotInsertBilinearCurryCLM_apply, map_add]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma slotInsertBilinearCurryCLM_smul (s : ℕ) (x : M) (c : ℝ)
    (Term : TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x))
    (D : Tensor0SSpace (s + 1) I x) :
    slotInsertBilinearCurriedCLM (I := I) (M := M) s x Term (c • D) =
      c • slotInsertBilinearCurriedCLM (I := I) (M := M) s x Term D := by
  apply ContinuousLinearMap.ext; intro v0
  simp only [smul_apply, slotInsertBilinearCurryCLM_apply, map_smul]

def slotInsertBilinearCLM (s : ℕ) (x : M)
    (Term : TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x)) :
    Tensor0SSpace (s + 1) I x →L[ℝ] Tensor0SSpace (s + 1 + 1) I x :=
  haveI : FiniteDimensional ℝ (Tensor0SSpace (s + 1) I x) := inferInstance
  LinearMap.toContinuousLinearMap
    { toFun := fun D => (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (s + 1) x).symm
        (slotInsertBilinearCurriedCLM (I := I) (M := M) s x Term D)
      map_add' := fun D D' => by
        rw [slotInsertBilinearCurryCLM_add, curry_symm_add]
      map_smul' := fun c D => by
        rw [slotInsertBilinearCurryCLM_smul, curry_symm_smul]; rfl }

abbrev slotInsertBilinear (s : ℕ) (x : M)
    (Term : TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x)) :
    Tensor0SSpace (s + 1) I x →L[ℝ] Tensor0SSpace (s + 1 + 1) I x :=
  slotInsertBilinearCLM (I := I) (M := M) s x Term

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma slotInsertBilinear_apply (s : ℕ) (x : M)
    (Term : TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x))
    (D : Tensor0SSpace (s + 1) I x) :
    slotInsertBilinearCLM (I := I) (M := M) s x Term D =
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (s + 1) x).symm
        (slotInsertBilinearCurriedCLM (I := I) (M := M) s x Term D) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma slotInsertBilinear_apply_eval (s : ℕ) (x : M)
    (Term : TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x))
    (D : Tensor0SSpace (s + 1) I x) (v : Fin (s + 1 + 1) → TangentSpace I x) :
    Tensor0SSpace.eval (slotInsertBilinearCLM (I := I) (M := M) s x Term D) v =
      Tensor0SSpace.eval
        (slotInsertEndoFib (I := I) (M := M) (s + 1) 0 x (Term (v 0)) D) (Matrix.vecTail v) := by
  rw [slotInsertBilinear_apply]
  have hkey := tensor0S_curry_apply_eval (I := I) (M := M) (n := s + 1)
    (T := (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (s + 1) x).symm
      (slotInsertBilinearCurriedCLM (I := I) (M := M) s x Term D)) (v0 := v 0)
        (vs := Matrix.vecTail v)
  rw [ContinuousLinearEquiv.apply_symm_apply, slotInsertBilinearCurryCLM_apply] at hkey
  conv_lhs => rw [show v = Fin.cons (v 0) (Matrix.vecTail v) from (Fin.cons_self_tail v).symm]
  exact hkey.symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma fiberComponent_slotInsertBilinearCLM_eq
    (g₀ : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    (Term : TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x))
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ i j : Fin n, g₀.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (K : Fin (s + 1) → Fin n) (J : Fin (s + 1 + 1) → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g₀ x (s + 1) (s + 1 + 1)
        (show TensorRSSpace (s + 1) (s + 1 + 1) I x from
          TensorRSSpace.ofCLM (slotInsertBilinearCLM (I := I) (M := M) s x Term)) n e K J =
      g₀.inner x (e (K 0)) (Term (e (J 0)) (e (J (Fin.succ 0)))) *
        ∏ l ∈ Finset.univ.erase (0 : Fin (s + 1)),
          (if K l = J (Fin.succ l) then (1 : ℝ) else 0) := by
  have hcomp : fiberNormSqComponent (I := I) (M := M) g₀ x (s + 1) (s + 1 + 1)
      (show TensorRSSpace (s + 1) (s + 1 + 1) I x from
        TensorRSSpace.ofCLM (slotInsertBilinearCLM (I := I) (M := M) s x Term)) n e K J =
      Tensor0SSpace.eval
        (slotInsertBilinearCLM (I := I) (M := M) s x Term
          (coframeS (I := I) (M := M) g₀ x (s + 1) e K))
        (fun l => e (J l)) := by
    unfold fiberNormSqComponent coframeS; rfl
  rw [hcomp, slotInsertBilinear_apply_eval, slotInsertEndoFib_apply_natural]
  change coframeS (I := I) (M := M) g₀ x (s + 1) e K
        (Function.update (Matrix.vecTail (fun l => e (J l))) 0
          (Term (e (J 0)) (Matrix.vecTail (fun l => e (J l)) 0))) = _
  rw [coframeS_apply]
  rw [← Finset.prod_erase_mul Finset.univ
    (fun k => g₀.inner x (e (K k))
      (Function.update (Matrix.vecTail (fun l => e (J l))) 0
        (Term (e (J 0)) (Matrix.vecTail (fun l => e (J l)) 0)) k))
    (Finset.mem_univ (0 : Fin (s + 1)))]
  rw [Function.update_self]
  have hvt0 : Matrix.vecTail (fun l => e (J l)) (0 : Fin (s + 1)) = e (J (Fin.succ 0)) := rfl
  rw [hvt0, mul_comm]
  congr 1
  refine Finset.prod_congr rfl (fun l hl => ?_)
  have hlk : l ≠ (0 : Fin (s + 1)) := Finset.ne_of_mem_erase hl
  rw [Function.update_of_ne hlk]
  change g₀.inner x (e (K l)) (Matrix.vecTail (fun l => e (J l)) l) = _
  rw [show Matrix.vecTail (fun l => e (J l)) l = e (J (Fin.succ l)) from rfl,
    horth (K l) (J (Fin.succ l))]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma sum_compSq_slotInsertBilinear_eq_normSq
    (g₀ : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    (Term : TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x))
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ i j : Fin n, g₀.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (hpars : ∀ v : TangentSpace I x, ∑ i : Fin n, g₀.inner x (e i) v ^ 2 = g₀.inner x v v)
    (J : Fin (s + 1 + 1) → Fin n) :
    (∑ K : Fin (s + 1) → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x (s + 1) (s + 1 + 1)
          (show TensorRSSpace (s + 1) (s + 1 + 1) I x from
            TensorRSSpace.ofCLM (slotInsertBilinearCLM (I := I) (M := M) s x Term)) n e K J) ^ 2) =
      g₀.inner x (Term (e (J 0)) (e (J (Fin.succ 0)))) (Term (e (J 0)) (e (J (Fin.succ 0)))) := by
  classical
  set w : TangentSpace I x := Term (e (J 0)) (e (J (Fin.succ 0))) with hw_def
  have hcompsq : ∀ K : Fin (s + 1) → Fin n,
      (fiberNormSqComponent (I := I) (M := M) g₀ x (s + 1) (s + 1 + 1)
        (show TensorRSSpace (s + 1) (s + 1 + 1) I x from
          TensorRSSpace.ofCLM (slotInsertBilinearCLM (I := I) (M := M) s x Term)) n e K J) ^ 2 =
        (g₀.inner x (e (K 0)) w) ^ 2 *
          ∏ l ∈ Finset.univ.erase (0 : Fin (s + 1)),
            (if K l = J (Fin.succ l) then (1 : ℝ) else 0) := by
    intro K
    rw [fiberComponent_slotInsertBilinearCLM_eq (I := I) g₀ x s Term e horth K J, ← hw_def]
    rw [mul_pow]
    congr 1
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun l _ => ?_)
    by_cases hkj : K l = J (Fin.succ l)
    · simp [hkj]
    · simp [hkj]
  rw [Finset.sum_congr rfl (fun K _ => hcompsq K)]
  set ee := Equiv.funSplitAt (0 : Fin (s + 1)) (Fin n) with hee
  rw [← (Equiv.sum_comp ee.symm
    (fun K : Fin (s + 1) → Fin n => (g₀.inner x (e (K 0)) w) ^ 2 *
      ∏ l ∈ Finset.univ.erase (0 : Fin (s + 1)),
        (if K l = J (Fin.succ l) then (1 : ℝ) else 0)))]
  rw [Fintype.sum_prod_type]
  have hkval : ∀ (m : Fin n) (ρ : {i : Fin (s + 1) // i ≠ 0} → Fin n),
      (ee.symm (m, ρ)) 0 = m := by
    intro m ρ; rw [hee]; simp [Equiv.funSplitAt, Equiv.piSplitAt]
  have hinner : ∀ m : Fin n,
      (∑ ρ : {i : Fin (s + 1) // i ≠ 0} → Fin n,
        (g₀.inner x (e ((ee.symm (m, ρ)) 0)) w) ^ 2 *
          ∏ l ∈ Finset.univ.erase (0 : Fin (s + 1)),
            (if (ee.symm (m, ρ)) l = J (Fin.succ l) then (1 : ℝ) else 0)) =
        (g₀.inner x (e m) w) ^ 2 := by
    intro m
    have hcoe : ∀ (ρ : {i : Fin (s + 1) // i ≠ 0} → Fin n) (l : Fin (s + 1)) (hl : l ≠ 0),
        (ee.symm (m, ρ)) l = ρ ⟨l, hl⟩ := by
      intro ρ l hl
      rw [hee]; simp [Equiv.funSplitAt, Equiv.piSplitAt, hl]
    have hindic : ∀ ρ : {i : Fin (s + 1) // i ≠ 0} → Fin n,
        (∏ l ∈ Finset.univ.erase (0 : Fin (s + 1)),
          (if (ee.symm (m, ρ)) l = J (Fin.succ l) then (1 : ℝ) else 0)) =
          (if ρ = (fun j : {i : Fin (s + 1) // i ≠ 0} => J (Fin.succ (j : Fin (s + 1))))
            then (1 : ℝ) else 0) := by
      intro ρ
      by_cases hρ : ρ = (fun j : {i : Fin (s + 1) // i ≠ 0} => J (Fin.succ (j : Fin (s + 1))))
      · rw [ite_eq_left hρ]
        refine Finset.prod_eq_one (fun l hl => ?_)
        have hlk : l ≠ (0 : Fin (s + 1)) := Finset.ne_of_mem_erase hl
        rw [hcoe ρ l hlk, hρ, ite_eq_left rfl]
      · rw [ite_eq_right hρ]
        obtain ⟨j, hj⟩ : ∃ j : {i : Fin (s + 1) // i ≠ 0},
            ρ j ≠ J (Fin.succ (j : Fin (s + 1))) := by
          by_contra hcon
          exact hρ (funext (fun j => not_not.mp (fun h => hcon ⟨j, h⟩)))
        refine Finset.prod_eq_zero (i := (j : Fin (s + 1)))
          (Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩) ?_
        rw [hcoe ρ (j : Fin (s + 1)) j.2, ite_eq_right hj]
    rw [Finset.sum_congr rfl (fun ρ _ => by rw [hkval m ρ, hindic ρ] :
      ∀ ρ ∈ Finset.univ,
        (g₀.inner x (e ((ee.symm (m, ρ)) 0)) w) ^ 2 *
          ∏ l ∈ Finset.univ.erase (0 : Fin (s + 1)),
            (if (ee.symm (m, ρ)) l = J (Fin.succ l) then (1 : ℝ) else 0) =
        (g₀.inner x (e m) w) ^ 2 *
          (if ρ = (fun j : {i : Fin (s + 1) // i ≠ 0} => J (Fin.succ (j : Fin (s + 1))))
            then (1 : ℝ) else 0))]
    rw [← Finset.mul_sum,
      Finset.sum_ite_eq' Finset.univ
        (fun j : {i : Fin (s + 1) // i ≠ 0} => J (Fin.succ (j : Fin (s + 1)))) (fun _ => (1 : ℝ))]
    simp
  rw [Finset.sum_congr rfl (fun m _ => hinner m)]
  exact hpars w

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_slotInsertBilinear_eq
    (g₀ : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    (Term : TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x))
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (bse : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hn : n = Module.finrank ℝ E) (hbse : ∀ i : Fin n, bse i = e i)
    (horth : ∀ i j : Fin n, g₀.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (hpars : ∀ v : TangentSpace I x, ∑ i : Fin n, g₀.inner x (e i) v ^ 2 = g₀.inner x v v) :
    riemannianFiberNormSq (I := I) (M := M) g₀ (s + 1) (s + 1 + 1) x
        (show TensorRSSpace (s + 1) (s + 1 + 1) I x from
          TensorRSSpace.ofCLM (slotInsertBilinearCLM (I := I) (M := M) s x Term)) =
      (n : ℝ) ^ s * ∑ p : Fin n × Fin n,
        g₀.inner x (Term (e p.1) (e p.2)) (Term (e p.1) (e p.2)) := by
  classical
  rw [DifferentialGeometry.TensorMetric.riemannianFiberNormSq_eq_sum_component_sq_of_basis (I := I) (M := M) g₀ (s + 1) (s + 1 + 1) x
    (show TensorRSSpace (s + 1) (s + 1 + 1) I x from
      TensorRSSpace.ofCLM (slotInsertBilinearCLM (I := I) (M := M) s x Term)) e bse hn hbse horth]
  rw [Finset.sum_comm]
  have hsumeq : (∑ J : Fin (s + 1 + 1) → Fin n, ∑ K : Fin (s + 1) → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x (s + 1) (s + 1 + 1)
          (show TensorRSSpace (s + 1) (s + 1 + 1) I x from
            TensorRSSpace.ofCLM (slotInsertBilinearCLM (I := I) (M := M) s x Term)) n e K J) ^ 2) =
      ∑ J : Fin (s + 1 + 1) → Fin n,
        g₀.inner x (Term (e (J 0)) (e (J (Fin.succ 0)))) (Term (e (J 0)) (e (J (Fin.succ 0)))) :=
    Finset.sum_congr rfl (fun J _ => sum_compSq_slotInsertBilinear_eq_normSq (I := I) g₀ x s Term e horth
      hpars J)
  rw [hsumeq]
  set F : Fin n → Fin n → ℝ := fun a b => g₀.inner x (Term (e a) (e b)) (Term (e a) (e b)) with hF
  have hJF : ∀ J : Fin (s + 1 + 1) → Fin n,
      g₀.inner x (Term (e (J 0)) (e (J (Fin.succ 0)))) (Term (e (J 0)) (e (J (Fin.succ 0)))) =
        F (J 0) (J (Fin.succ 0)) := fun J => rfl
  rw [Finset.sum_congr rfl (fun J _ => hJF J)]
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (s + 1 + 1) => Fin n))
        (fun pr : Fin n × (Fin (s + 1) → Fin n) => F pr.1 (pr.2 0))
        (fun J : Fin (s + 1 + 1) → Fin n => F (J 0) (J (Fin.succ 0)))
        (fun pr => by
          simp only [Fin.consEquiv_apply]
          rw [Fin.cons_zero, show (Fin.succ 0 : Fin (s + 1 + 1)) = (0 : Fin (s + 1)).succ from rfl,
            Fin.cons_succ])]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : Fin n,
      (∑ r : Fin (s + 1) → Fin n, F a (r 0)) = (n : ℝ) ^ s * ∑ b : Fin n, F a b := by
    intro a
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (s + 1) => Fin n))
          (fun pr : Fin n × (Fin s → Fin n) => F a pr.1)
          (fun r : Fin (s + 1) → Fin n => F a (r 0))
          (fun pr => by simp [Fin.consEquiv])]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl (fun b _ => by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow] :
      ∀ b ∈ Finset.univ, (∑ _t : Fin s → Fin n, F a b) = (n : ℝ) ^ s * F a b)]
    rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun a _ => hinner a)]
  rw [← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_prod_type]

end TensorMetric
end DifferentialGeometry

end
