module

public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
public import DifferentialGeometry.Geometry.Curvature.Riemann.Tensor
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def tensor02Product {x : M}
    (A B : DifferentialGeometry.Geometry.Curvature.Tensor02At (I := I) (M := M) x) :
    DifferentialGeometry.Geometry.Curvature.Tensor04At (I := I) (M := M) x :=
  (TensorField.tensor0SSpaceFiberContinuousLinearEquiv
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x).symm
    ((Bundle.continuousMultilinearMap.productFun
        (𝕜 := Real) (B := M) (F := E) (E := TangentSpace I)
        (s := 2) (q := 2) (x := x)
        (TensorField.tensor0SSpaceFiberContinuousLinearEquiv
          (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x A)
        (TensorField.tensor0SSpaceFiberContinuousLinearEquiv
          (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x B)).domDomCongr
      (Equiv.swap (1 : Fin 4) (2 : Fin 4)))

omit [FiniteDimensional Real E] in
@[simp] theorem tensor02Product_apply {x : M}
    (A B : DifferentialGeometry.Geometry.Curvature.Tensor02At (I := I) (M := M) x)
    (v : Fin 4 -> TangentSpace I x) :
    tensor02Product (I := I) A B v =
      A (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (v 0) (v 2)) *
        B (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (v 1) (v 3)) := by
  unfold tensor02Product
  change (ContinuousMultilinearMap.domDomCongr (Equiv.swap (1 : Fin 4) (2 : Fin 4))
      (Bundle.continuousMultilinearMap.productFun
        (TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x A)
        (TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x B))) v = _
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  rw [Bundle.continuousMultilinearMap.product_fun_apply]
  simp only [TensorField.tensor0SSpaceFiberContinuousLinearEquiv_apply_apply]
  have hswap0 : (Equiv.swap (1 : Fin 4) (2 : Fin 4)) 0 = 0 := by decide
  have hswap1 : (Equiv.swap (1 : Fin 4) (2 : Fin 4)) 1 = 2 := by decide
  have hswap2 : (Equiv.swap (1 : Fin 4) (2 : Fin 4)) 2 = 1 := by decide
  have hswap3 : (Equiv.swap (1 : Fin 4) (2 : Fin 4)) 3 = 3 := by decide
  congr 2 <;> funext a <;> fin_cases a <;>
    simp [hswap0, hswap1, hswap2, hswap3,
      DifferentialGeometry.Geometry.Curvature.vec2]

def slot4ikjl {Idx : Type*} (i j k l : Idx) : Fin 4 -> Idx :=
  fun a => if a = 0 then i else if a = 1 then k else if a = 2 then j else l

private def fin4ikjl {Idx : Type*} :
    (Fin 4 -> Idx) ≃ (((Idx × Idx) × Idx) × Idx) where
  toFun u := (((u 0, u 2), u 1), u 3)
  invFun p := slot4ikjl p.1.1.1 p.1.1.2 p.1.2 p.2
  left_inv u := by
    funext a
    fin_cases a <;> simp [slot4ikjl]
  right_inv p := by
    rcases p with ⟨⟨⟨i, j⟩, k⟩, l⟩
    simp [slot4ikjl]

private theorem sumFin4Slot {Idx α : Type*} [Fintype Idx] [AddCommMonoid α]
    (F : (Fin 4 -> Idx) -> α) :
    (∑ u : Fin 4 -> Idx, F u) =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        F (slot4ikjl i j k l) := by
  rw [Fintype.sum_equiv (fin4ikjl (Idx := Idx)) F
    (fun p : (((Idx × Idx) × Idx) × Idx) =>
      F (slot4ikjl p.1.1.1 p.1.1.2 p.1.2 p.2))]
  · repeat rw [Fintype.sum_prod_type]
  · intro u
    congr 1
    exact ((fin4ikjl (Idx := Idx)).left_inv u).symm

omit [FiniteDimensional Real E] in
theorem sum_tensor02Product_weight
    {Idx : Type*} [Fintype Idx] {x : M}
    (gInv : Idx -> Idx -> Real)
    (A B : DifferentialGeometry.Geometry.Curvature.Tensor02At (I := I) (M := M) x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (i j k l : Idx) :
    (∑ u : Fin 4 -> Idx,
      (∏ q : Fin 4, gInv (slot4ikjl i j k l q) (u q)) *
        tensor02Product (I := I) A B (fun q : Fin 4 => basis (u q))) =
      (∑ a : Idx, ∑ c : Idx,
        gInv i a * gInv j c *
          A (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis a) (basis c))) *
      (∑ b : Idx, ∑ d : Idx,
        gInv k b * gInv l d *
          B (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis b) (basis d))) := by
  classical
  rw [sumFin4Slot]
  trans
      ∑ a : Idx, ∑ c : Idx, ∑ b : Idx, ∑ d : Idx,
        (gInv i a * gInv j c *
          A (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis a) (basis c))) *
        (gInv k b * gInv l d *
          B (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis b) (basis d)))
  · refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [slot4ikjl, tensor02Product_apply, Fin.prod_univ_four]
    ring_nf
  · have hsum :
        (∑ a : Idx, ∑ c : Idx,
          gInv i a * gInv j c *
            A (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis a) (basis c))) *
        (∑ b : Idx, ∑ d : Idx,
          gInv k b * gInv l d *
            B (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis b) (basis d))) =
        ∑ a : Idx, ∑ c : Idx, ∑ b : Idx, ∑ d : Idx,
          (gInv i a * gInv j c *
            A (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis a) (basis c))) *
          (gInv k b * gInv l d *
            B (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis b) (basis d))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
    exact hsum.symm

omit [FiniteDimensional Real E] in
theorem coordInner0S_tensor02Product_eq_sum
    {Idx : Type*} [Fintype Idx] {x : M}
    (gInv : Idx -> Idx -> Real)
    (A B : DifferentialGeometry.Geometry.Curvature.Tensor02At (I := I) (M := M) x)
    (R : DifferentialGeometry.Geometry.Curvature.Tensor04At (I := I) (M := M) x)
    (basis : Module.Basis Idx Real (TangentSpace I x)) :
    FiberMetric.coordInner0S (I := I) (x := x) 4 gInv R (tensor02Product (I := I) A B) basis =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        R (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
            (basis i) (basis k) (basis j) (basis l)) *
          (∑ a : Idx, ∑ c : Idx,
            gInv i a * gInv j c *
              A (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis a) (basis c))) *
          (∑ b : Idx, ∑ d : Idx,
            gInv k b * gInv l d *
              B (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis b)
                (basis d))) := by
  classical
  unfold FiberMetric.coordInner0S FiberMetric.tensor0SComponent
  rw [sumFin4Slot]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  calc
    (∑ u : Fin 4 -> Idx,
        ((∏ q : Fin 4, gInv (slot4ikjl i j k l q) (u q)) *
            R (fun q : Fin 4 => basis (slot4ikjl i j k l q))) *
          tensor02Product (I := I) A B (fun q : Fin 4 => basis (u q)))
        =
        R (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
            (basis i) (basis k) (basis j) (basis l)) *
          (∑ u : Fin 4 -> Idx,
            (∏ q : Fin 4, gInv (slot4ikjl i j k l q) (u q)) *
              tensor02Product (I := I) A B (fun q : Fin 4 => basis (u q))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hRm :
              (fun q : Fin 4 => basis (slot4ikjl i j k l q)) =
                DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
                  (basis i) (basis k) (basis j) (basis l) := by
            funext q
            fin_cases q <;> simp [slot4ikjl,
              DifferentialGeometry.Geometry.Curvature.vec4]
          rw [hRm]
          ring
    _ =
        R (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
            (basis i) (basis k) (basis j) (basis l)) *
          ((∑ a : Idx, ∑ c : Idx,
              gInv i a * gInv j c *
                A (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis a) (basis c))) *
            (∑ b : Idx, ∑ d : Idx,
              gInv k b * gInv l d *
                B (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis b)
                  (basis d)))) := by
          rw [sum_tensor02Product_weight (I := I) gInv A B basis i j k l]
    _ =
        R (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
            (basis i) (basis k) (basis j) (basis l)) *
          (∑ a : Idx, ∑ c : Idx,
            gInv i a * gInv j c *
              A (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis a) (basis c))) *
          (∑ b : Idx, ∑ d : Idx,
            gInv k b * gInv l d *
              B (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (basis b)
                (basis d))) := by
          ring

end DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
