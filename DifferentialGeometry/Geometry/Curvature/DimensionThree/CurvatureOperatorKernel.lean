module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Kernel
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.ExteriorSpectrum
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricCongr
public import DifferentialGeometry.Analysis.Multilinear.Alternating.Coordinates.Basis
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Metric

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle
open DifferentialGeometry.Geometry.TensorField.Coordinates
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M]

def bivectorOrderEmbedding3 (i : Fin 3) : Fin 2 ↪o Fin 3 :=
  if i = 0 then Fin.castSuccOrderEmb
  else if i = 1 then Fin.succAboveOrderEmb (1 : Fin 3)
  else Fin.succOrderEmb 2

def bivectorOrderEquiv3 : Fin 3 ≃ (Fin 2 ↪o Fin 3) :=
  Equiv.ofBijective bivectorOrderEmbedding3 (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro i j h
      have h0 := congrArg (fun e : Fin 2 ↪o Fin 3 => e 0) h
      have h1 := congrArg (fun e : Fin 2 ↪o Fin 3 => e 1) h
      fin_cases i <;> fin_cases j <;>
        simp [bivectorOrderEmbedding3, Fin.succAbove] at h0 h1 ⊢
    · rw [Fintype.card_congr
        (Set.powersetCard.ofFinEmbEquiv (I := Fin 3) (n := 2))]
      simpa using (Set.powersetCard.card (α := Fin 3) (n := 2)).symm)

noncomputable def curvatureTwoFormBasisAt {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x)) :
    Module.Basis (Fin 3) Real
      (TangentSpace I x [⋀^Fin 2]→L[Real] Real) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2) basis).reindex
    bivectorOrderEquiv3.symm

omit [CompleteSpace E] [IsManifold I ∞ M] [T2Space M] in
@[simp] theorem curvatureTwoFormBasisAt_apply {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x)) (i : Fin 3) :
    curvatureTwoFormBasisAt (I := I) basis i =
      ContinuousAlternatingMap.elementaryCovector basis.cDualBasis
        (bivectorOrderEmbedding3 i) := by
  rw [curvatureTwoFormBasisAt, Module.Basis.reindex_apply,
    ContinuousAlternatingMap.elementaryCovectorBasis_apply]
  rfl

private def curvatureKernelSlots4 (i j k l : Fin 3) : Fin 4 → Fin 3 :=
  ![i, j, k, l]

private def curvatureKernelSlots4Equiv :
    (Fin 4 → Fin 3) ≃ (((Fin 3 × Fin 3) × Fin 3) × Fin 3) where
  toFun f := (((f 0, f 1), f 2), f 3)
  invFun p := curvatureKernelSlots4 p.1.1.1 p.1.1.2 p.1.2 p.2
  left_inv f := by
    funext a
    fin_cases a <;> simp [curvatureKernelSlots4]
  right_inv p := by
    rcases p with ⟨⟨⟨i, j⟩, k⟩, l⟩
    simp [curvatureKernelSlots4]

private theorem curvatureKernel_sum_slots4
    {R : Type*} [AddCommMonoid R] (f : (Fin 4 → Fin 3) → R) :
    (∑ s : Fin 4 → Fin 3, f s) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        f (curvatureKernelSlots4 i j k l) := by
  classical
  rw [Fintype.sum_equiv curvatureKernelSlots4Equiv f
    (fun p => f (curvatureKernelSlots4 p.1.1.1 p.1.1.2 p.1.2 p.2))]
  · repeat rw [Fintype.sum_prod_type]
  · intro s
    change f s = f (curvatureKernelSlots4Equiv.symm (curvatureKernelSlots4Equiv s))
    rw [Equiv.symm_apply_apply]

omit [CompleteSpace E] [IsManifold I ∞ M] [T2Space M] in
private theorem curvatureTwoFormBasisAt_ordered_apply {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x)) (i p : Fin 3) :
    (curvatureTwoFormBasisAt (I := I) basis i)
        (basis ∘ bivectorOrderEmbedding3 p) =
      if i = p then 1 else 0 := by
  rw [curvatureTwoFormBasisAt_apply,
    ContinuousAlternatingMap.elementaryCovector_basis_eval
      basis basis.cDualBasis basis.cDualBasis_apply_self]
  by_cases hip : i = p
  · subst p
    rw [ite_eq_left rfl]
    have h := Fin.multiKroneckerDelta_comp_perm (R := Real)
      (RelEmbedding.injective (bivectorOrderEmbedding3 i))
      (Equiv.refl (Fin 2))
    simpa using h
  · rw [ite_eq_right hip]
    apply Fin.multiKroneckerDelta_eq_zero
    apply Equiv.Perm.orderEmb_ne_comp_perm
    intro hEmbedding
    apply hip
    apply bivectorOrderEquiv3.injective
    exact hEmbedding

omit [CompleteSpace E] [IsManifold I ∞ M] [T2Space M] in
private theorem curvatureTwoFormBasisAt_pair_apply {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x)) (i p : Fin 3) :
    (curvatureTwoFormBasisAt (I := I) basis i)
        ![basis (Analysis.LinearAlgebra.bivectorIndex3 p).1,
          basis (Analysis.LinearAlgebra.bivectorIndex3 p).2] =
      if i = p then 1 else 0 := by
  have hpair :
      ![basis (Analysis.LinearAlgebra.bivectorIndex3 p).1,
        basis (Analysis.LinearAlgebra.bivectorIndex3 p).2] =
        basis ∘ bivectorOrderEmbedding3 p := by
    funext a
    fin_cases p <;> fin_cases a <;>
      simp [bivectorOrderEmbedding3, Analysis.LinearAlgebra.bivectorIndex3, Fin.succAbove]
  rw [hpair, curvatureTwoFormBasisAt_ordered_apply]

omit [CompleteSpace E] [IsManifold I ∞ M] [T2Space M] in
private theorem curvatureTwoFormBasisAt_reversed_pair_apply {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x)) (i p : Fin 3) :
    (curvatureTwoFormBasisAt (I := I) basis i)
        ![basis (Analysis.LinearAlgebra.bivectorIndex3 p).2,
          basis (Analysis.LinearAlgebra.bivectorIndex3 p).1] =
      -(if i = p then 1 else 0) := by
  have hswap := (curvatureTwoFormBasisAt (I := I) basis i).map_swap
    (v := ![basis (Analysis.LinearAlgebra.bivectorIndex3 p).1,
      basis (Analysis.LinearAlgebra.bivectorIndex3 p).2])
    (i := (0 : Fin 2)) (j := 1) (by decide)
  have hvector :
      (![basis (Analysis.LinearAlgebra.bivectorIndex3 p).1,
        basis (Analysis.LinearAlgebra.bivectorIndex3 p).2] ∘ Equiv.swap 0 1) =
        ![basis (Analysis.LinearAlgebra.bivectorIndex3 p).2,
          basis (Analysis.LinearAlgebra.bivectorIndex3 p).1] := by
    funext a
    fin_cases a <;> rfl
  rw [hvector] at hswap
  change (curvatureTwoFormBasisAt (I := I) basis i)
      ![basis (Analysis.LinearAlgebra.bivectorIndex3 p).2,
        basis (Analysis.LinearAlgebra.bivectorIndex3 p).1] =
    -(curvatureTwoFormBasisAt (I := I) basis i)
      ![basis (Analysis.LinearAlgebra.bivectorIndex3 p).1,
        basis (Analysis.LinearAlgebra.bivectorIndex3 p).2] at hswap
  rw [curvatureTwoFormBasisAt_pair_apply] at hswap
  exact hswap

omit [CompleteSpace E] [T2Space M] in
theorem curvatureOperatorPairingAt_curvatureTwoFormBasisAt
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (i j : Fin 3) :
    curvatureOperatorPairingAt (I := I) g x A
        (curvatureTwoFormBasisAt (I := I) basis i)
        (curvatureTwoFormBasisAt (I := I) basis j) =
      DimensionThree.traceNormalizedCurvatureOperatorMatrixAt
        (I := I) x basis A i j := by
  classical
  rw [curvatureOperatorPairingAt]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_identity_eq_sum (I := I) g x 4 basis
    (orthonormal_invBasis3 (I := I) g basis horth)]
  rw [curvatureKernel_sum_slots4]
  rw [DimensionThree.traceNormalizedCurvatureOperatorMatrixAt_apply]
  have hA := mem_algebraicCurvatureTensorSubmodule_iff_symmetries.mp A.2
  let a := curvatureTwoFormBasisAt (I := I) basis i
  let b := curvatureTwoFormBasisAt (I := I) basis j
  let f : Fin 3 -> Fin 3 -> Fin 3 -> Fin 3 -> Real := fun p q r s =>
    tensor04StandardAt (I := I) (M := M)
        (A : Tensor04At (I := I) (M := M) x)
        (basis p) (basis q) (basis r) (basis s) *
      a ![basis p, basis q] * b ![basis r, basis s]
  have hcomponent : forall p q r s,
      component0S (I := I) basis
          (A : Tensor04At (I := I) (M := M) x)
          (curvatureKernelSlots4 p q r s) *
        component0S (I := I) basis
          (TensorField.Tensor0SSpace.product (twoFormTensorAt (I := I) a)
            (twoFormTensorAt (I := I) b))
          (curvatureKernelSlots4 p q r s) =
        f p q r s := by
    intro p q r s
    unfold f
    simp only [component0S_apply, TensorField.Tensor0SSpace.product_apply,
      twoFormTensorAt_apply, DifferentialGeometry.Geometry.Curvature.tensor04StandardAt_apply]
    have h4 : (fun z : Fin 4 => basis (curvatureKernelSlots4 p q r s z)) =
        ![basis p, basis q, basis r, basis s] := by
      funext z
      fin_cases z <;> rfl
    rw [h4]
    have hfirst :
        (![basis p, basis q, basis r, basis s] ∘ Fin.castAdd 2) =
          ![basis p, basis q] := by
      funext z
      fin_cases z <;> rfl
    have hlast :
        (![basis p, basis q, basis r, basis s] ∘ Fin.natAdd 2) =
          ![basis r, basis s] := by
      funext z
      fin_cases z <;> rfl
    have hvec : vec4 (basis p) (basis q) (basis r) (basis s) =
        ![basis p, basis q, basis r, basis s] := by
      funext z
      fin_cases z <;> rfl
    rw [hfirst, hlast, hvec]
    ring
  have hsum :
      (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
        component0S (I := I) basis
            (A : Tensor04At (I := I) (M := M) x)
            (curvatureKernelSlots4 p q r s) *
          component0S (I := I) basis
            (TensorField.Tensor0SSpace.product (twoFormTensorAt (I := I) a)
              (twoFormTensorAt (I := I) b))
            (curvatureKernelSlots4 p q r s)) =
        ∑ p, ∑ q, ∑ r, ∑ s, f p q r s := by
    refine Finset.sum_congr rfl ?_
    intro p _
    refine Finset.sum_congr rfl ?_
    intro q _
    refine Finset.sum_congr rfl ?_
    intro r _
    refine Finset.sum_congr rfl ?_
    intro s _
    exact hcomponent p q r s
  change -(1 / 2 : Real) *
      (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
        component0S (I := I) basis
            (A : Tensor04At (I := I) (M := M) x)
            (curvatureKernelSlots4 p q r s) *
          component0S (I := I) basis
            (TensorField.Tensor0SSpace.product (twoFormTensorAt (I := I) a)
              (twoFormTensorAt (I := I) b))
            (curvatureKernelSlots4 p q r s)) =
    2 * DimensionThree.curvatureOperatorMatrixAt (I := I) x basis A i j
  rw [hsum]
  have hcollapse := DimensionThree.sum_eq_four_mul_sum_bivectorIndex3 f
    (by
      intro p q r s
      have hcurv := hA.1 (basis p) (basis q) (basis r) (basis s)
      have hform : a ![basis q, basis p] = -a ![basis p, basis q] := by
        simpa using a.map_swap (v := ![basis p, basis q])
          (i := (0 : Fin 2)) (j := 1) (by decide)
      unfold f
      rw [hcurv, hform]
      ring)
    (by
      intro p q r s
      have hcurv := hA.2.1 (basis p) (basis q) (basis r) (basis s)
      have hform : b ![basis s, basis r] = -b ![basis r, basis s] := by
        simpa using b.map_swap (v := ![basis r, basis s])
          (i := (0 : Fin 2)) (j := 1) (by decide)
      unfold f
      rw [hcurv, hform]
      ring)
    (by
      intro p q r s
      have hzero : a ![basis p, basis p] = 0 := by
        exact a.map_eq_zero_of_eq ![basis p, basis p] rfl
          (i := (0 : Fin 2)) (j := 1) (by decide)
      unfold f
      rw [hzero]
      ring)
    (by
      intro p q r s
      have hzero : b ![basis r, basis r] = 0 := by
        exact b.map_eq_zero_of_eq ![basis r, basis r] rfl
          (i := (0 : Fin 2)) (j := 1) (by decide)
      unfold f
      rw [hzero]
      ring)
  rw [hcollapse]
  unfold f a b
  simp_rw [curvatureTwoFormBasisAt_pair_apply,
    curvatureTwoFormBasisAt_reversed_pair_apply]
  simp only [one_div, DifferentialGeometry.Geometry.Curvature.tensor04StandardAt_apply, mul_ite, mul_one, mul_zero, mul_neg,
    Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, reduceIte,
    neg_mul, neg_neg]
  unfold DimensionThree.curvatureOperatorMatrixAt
  rw [DifferentialGeometry.Geometry.Curvature.tensor04StandardAt_apply]
  ring

omit [CompleteSpace E] [T2Space M] in
theorem mem_curvatureOperatorKernelAt_iff_basis
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (a : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    a ∈ curvatureOperatorKernelAt (I := I) g x A ↔
      ∀ j : Fin 3, curvatureOperatorPairingAt (I := I) g x A a
        (curvatureTwoFormBasisAt (I := I) basis j) = 0 := by
  constructor
  · intro ha j
    exact ha (curvatureTwoFormBasisAt (I := I) basis j)
  · intro ha b
    have hmap : curvatureOperatorPairingRightAt (I := I) g x A a = 0 := by
      refine (curvatureTwoFormBasisAt (I := I) basis).ext ?_
      intro j
      exact ha j
    have hb := LinearMap.congr_fun hmap b
    exact hb

omit [CompleteSpace E] [T2Space M] in
theorem curvatureTwoFormBasisAt_mem_curvatureOperatorKernelAt_iff
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (i : Fin 3) :
    curvatureTwoFormBasisAt (I := I) basis i ∈
        curvatureOperatorKernelAt (I := I) g x A ↔
      ∀ j : Fin 3,
        DimensionThree.traceNormalizedCurvatureOperatorMatrixAt
          (I := I) x basis A i j = 0 := by
  rw [mem_curvatureOperatorKernelAt_iff_basis (basis := basis)]
  constructor
  · intro h j
    rw [← curvatureOperatorPairingAt_curvatureTwoFormBasisAt
      (I := I) g x basis horth A i j]
    exact h j
  · intro h j
    rw [curvatureOperatorPairingAt_curvatureTwoFormBasisAt
      (I := I) g x basis horth A i j]
    exact h j

end DifferentialGeometry.Geometry.Curvature
