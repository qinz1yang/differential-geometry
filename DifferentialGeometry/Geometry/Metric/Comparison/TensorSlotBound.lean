module

public import DifferentialGeometry.Analysis.InnerProductSpace.TensorProduct
public import DifferentialGeometry.Geometry.Metric.Construction.TensorOpenExtension
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.CrossTensorPullback
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Opens
public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PartialPullback

@[expose] public section

noncomputable section

open scoped BigOperators RealInnerProductSpace Manifold ContDiff Topology

namespace DifferentialGeometry
namespace TensorMetric

open DifferentialGeometry.Analysis.InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private lemma sum_slot_insertNth {n s : ℕ} (j : Fin (s + 1))
    (f : (Fin (s + 1) → Fin n) → ℝ) :
    (∑ J : Fin (s + 1) → Fin n, f J) =
      ∑ a : Fin n, ∑ tail : Fin s → Fin n, f (Fin.insertNth j a tail) := by
  classical
  rw [← (Fin.insertNthEquiv (fun _ : Fin (s + 1) => Fin n) j).sum_comp f]
  rw [Fintype.sum_prod_type]
  rfl

theorem metricComparisonDifference_slot_le
    (A : V →L[ℝ] V)
    (hA : ∀ x y : V, ⟪A x, y⟫ = ⟪x, A y⟫)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hA_bound : ∀ v : V, ⟪A v, v⟫ ≤ δ * ⟪v, v⟫)
    {r : ℕ} (W : ContinuousMultilinearMap ℝ (fun _ : Fin r => V) ℝ)
    (j : Fin r) :
    tensorInner (tensorSlotMap A j W) W ≤
      (δ / (1 - δ)) * tensorInner W W := by
  classical
  cases r with
  | zero => exact Fin.elim0 j
  | succ s =>
      let b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V :=
        stdOrthonormalBasis ℝ V
      let n : ℕ := Module.finrank ℝ V
      have hL : tensorInner (tensorSlotMap A j W) W =
          ∑ J : Fin (s + 1) → Fin n,
            W (Function.update (fun k => b (J k)) j (A (b (J j)))) *
              W (fun k => b (J k)) := by
        rw [tensorInner, tensorInnerPointwise_eq_sum_apply_orthonormalBasis b]
        refine Finset.sum_congr rfl (fun J _ => ?_)
        rw [tensorSlotMap_apply]
      have hR : tensorInner W W =
          ∑ J : Fin (s + 1) → Fin n, W (fun k => b (J k)) ^ 2 := by
        rw [tensorInner, tensorInnerPointwise_eq_sum_apply_orthonormalBasis b]
        simp only [pow_two]
        rfl
      rw [hL, hR]
      rw [sum_slot_insertNth j
        (fun J : Fin (s + 1) → Fin n =>
          W (Function.update (fun k => b (J k)) j (A (b (J j)))) *
            W (fun k => b (J k)))]
      rw [sum_slot_insertNth j
        (fun J : Fin (s + 1) → Fin n => W (fun k => b (J k)) ^ 2)]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun tail _ => ?_)
      let f : Fin s → V := fun k => b (tail k)
      let z : Fin (s + 1) → V := Fin.insertNth j (0 : V) f
      have hz : ∀ a : Fin n,
          (fun k : Fin (s + 1) => b
            ((Fin.insertNth (α := fun _ : Fin (s + 1) => Fin n) j a tail) k)) =
            Fin.insertNth j (b a) f := by
        intro a
        funext k
        refine Fin.succAboveCases j ?_ ?_ k <;> simp [f]
      have hLtail :
          (∑ a : Fin n,
            W (Function.update
              (fun k : Fin (s + 1) => b
                ((Fin.insertNth (α := fun _ : Fin (s + 1) => Fin n) j a tail) k))
              j (A (b a))) *
              W (fun k : Fin (s + 1) => b
                ((Fin.insertNth (α := fun _ : Fin (s + 1) => Fin n) j a tail) k))) =
            ∑ a : Fin n,
              W (Function.update z j (A (b a))) * W (Function.update z j (b a)) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [hz a, Fin.update_insertNth]
        simp [z, f]
      have hRtail :
          (∑ a : Fin n,
            W (fun k : Fin (s + 1) => b
              ((Fin.insertNth (α := fun _ : Fin (s + 1) => Fin n) j a tail) k)) ^ 2) =
            ∑ a : Fin n, W (Function.update z j (b a)) ^ 2 := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [hz a, Fin.update_insertNth]
      simp only [Fin.insertNth_apply_same]
      rw [hLtail, hRtail]
      have hsum := tensorInner_slotMap_le A hA hA_bound W j b z
      have hsum' :
          (∑ a : Fin n,
            W (Function.update z j (A (b a))) * W (Function.update z j (b a))) ≤
            δ * ∑ a : Fin n, W (Function.update z j (b a)) ^ 2 := by
        simpa [mul_comm] using hsum
      have hWnonneg : 0 ≤ ∑ a : Fin n, W (Function.update z j (b a)) ^ 2 :=
        Finset.sum_nonneg (fun a _ => sq_nonneg _)
      have hfactor : δ ≤ δ / (1 - δ) := by
        rw [le_div_iff₀ (by linarith)]
        nlinarith
      exact hsum'.trans
        (mul_le_mul_of_nonneg_right hfactor hWnonneg)

end TensorMetric

end DifferentialGeometry
