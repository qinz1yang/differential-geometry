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

namespace Geometry.Metric.Comparison

open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {L : Type u} [TopologicalSpace L] [ChartedSpace ThreeSpace L] [IsManifold ThreeSpaceModel ∞ L]
  [T2Space L] [SigmaCompactSpace L]
  {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold ThreeSpaceModel ∞ P]
  [T2Space P] [SigmaCompactSpace P]

omit [SigmaCompactSpace L] [T2Space P] [SigmaCompactSpace P] in
theorem exists_tensor0SField_eq_partialPullback (G : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel L P ∞)
    {K : Set L} (hK : IsCompact K) (hKG : K ⊆ G.source)
    (A : Tensor0SField (I := ThreeSpaceModel) (M := P) (n := ∞) 2) :
    ∃ B : Tensor0SField (I := ThreeSpaceModel) (M := L) (n := ∞) 2, ∀ y ∈ K,
      ∀ v : Fin 2 → TangentSpace ThreeSpaceModel y,
        B y v = A (G y) (fun j => mfderiv ThreeSpaceModel ThreeSpaceModel G y (v j)) := by
  let U : TopologicalSpace.Opens L := ⟨G.source, G.open_source⟩
  let V : TopologicalSpace.Opens P :=
    ⟨G '' (U : Set L), DifferentialGeometry.image_opens_isOpen G (U := U) subset_rfl⟩
  let psi := DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo G (U := U) subset_rfl
  let C := Geometry.Metric.Convergence.pullbackTensor02FieldCross psi (restrictOpen0S (I := ThreeSpaceModel) 2 (V := V) A)
  obtain ⟨B, hB⟩ := DifferentialGeometry.exists_tensor0SField_eqOn_openSubtype 2 U hK hKG C
  refine ⟨B, fun y hy v => ?_⟩
  refine (hB ⟨y, hKG hy⟩ hy v).trans ?_
  refine (Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply psi _ ⟨y, hKG hy⟩ v).trans ?_
  change A (G y) (fun j => mfderiv ThreeSpaceModel ThreeSpaceModel psi ⟨y, hKG hy⟩ (v j)) = _
  congr 1
  funext j
  exact DifferentialGeometry.PartialDiffeomorph.mfderiv_toOpensDiffeo G subset_rfl _ (v j)

end Geometry.Metric.Comparison


end DifferentialGeometry
