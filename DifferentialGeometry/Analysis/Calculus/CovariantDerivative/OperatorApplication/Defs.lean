module

public import DifferentialGeometry.Geometry.Connection.OperatorField.NormalForm

open DifferentialGeometry.Analysis.Calculus.CovariantDerivative.BilinearLeibniz

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_nonneg riemannianFiberNormSq_sum_le_card_mul)

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Calculus.CovariantDerivative.OperatorApplication



open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

def slotExtendIter (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ) :
    ∀ (w : ℕ), SmoothCcTensor g b₀ s₀ → SmoothCcTensor g (b₀ + w) (s₀ + w)
  | 0, C => C
  | (w + 1), C =>
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g (b₀ + w) (s₀ + w) (slotExtendIter g b₀ s₀ w C)

def operatorFieldApplicationLeibnizTower (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ) (C : SmoothCcTensor g b₀ s₀) :
    ∀ (p w : ℕ), SmoothCcTensor g 0 (b₀ + w) → SmoothCcTensor g 0 ((s₀ + w) + p)
  | 0, w => fun W =>
      DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 (b₀ + w) (s₀ + w) (slotExtendIter g b₀ s₀ w C) W
  | (p + 1), w => fun W =>
      covGrad (I := I) (M := M) g 0 ((s₀ + w) + p)
          (operatorFieldApplicationLeibnizTower g b₀ s₀ C p w W) -
        castCcTensorRank g 0 (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
          (operatorFieldApplicationLeibnizTower g b₀ s₀ C p (w + 1) (covGrad (I := I) (M := M) g 0 (b₀ + w) W))

def DropTowerNormalForm (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w : ℕ) : Prop :=
  ∃ Ψ : (k : ℕ) → SmoothCcTensor g ((b₀ + w) + k) ((s₀ + w) + p),
    ∀ W : SmoothCcTensor g 0 (b₀ + w),
      operatorFieldApplicationLeibnizTower (I := I) (M := M) g b₀ s₀ C p w W =
        ∑ k ∈ Finset.range (p + 1),
          DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 ((b₀ + w) + k) ((s₀ + w) + p) (Ψ k)
            (iteratedCovGrad g 0 (b₀ + w) k W)

def dropTowerPsi (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) : (p w : ℕ) → (k : ℕ) → SmoothCcTensor g ((b₀ + w) + k)
      ((s₀ + w) + p)
  | 0, w => fun k => match k with
      | 0 => slotExtendIter (I := I) (M := M) g b₀ s₀ w C
      | (_ + 1) => 0
  | (p + 1), w => fun j => match j with
      | 0 => covGrad (I := I) (M := M) g ((b₀ + w) + 0) ((s₀ + w) + p)
          (dropTowerPsi g b₀ s₀ C p w 0)
      | (k + 1) =>
          (if k + 1 < p + 1 then
              covGrad (I := I) (M := M) g ((b₀ + w) + (k + 1)) ((s₀ + w) + p)
                (dropTowerPsi g b₀ s₀ C p w (k + 1))
            else 0)
          + (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p)
              (dropTowerPsi g b₀ s₀ C p w k) -
            DifferentialGeometry.Geometry.Connection.OperatorField.castCcTensorSourceRank g ((s₀ + w) + (p + 1))
              (by omega : (b₀ + (w + 1)) + k = (b₀ + w) + (k + 1))
              (castCcTensorRank g ((b₀ + (w + 1)) + k)
                (by omega : (s₀ + (w + 1)) + p = (s₀ + w) + (p + 1))
                (dropTowerPsi g b₀ s₀ C p (w + 1) k)))

def dropFibreSup (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ)
    (C : SmoothCcTensor g b₀ s₀) (p w k : ℕ) : ℝ :=
  ⨆ x : M, riemannianFiberNormSq (I := I) (M := M) g ((b₀ + w) + k) ((s₀ + w) + p) x
    ((dropTowerPsi (I := I) (M := M) g b₀ s₀ C p w k).toSection x)

def dropKappa (g : SmoothRiemannianMetric I M) (b₀ s₀ : ℕ) (C : SmoothCcTensor g b₀ s₀) :
    ℕ → ℕ → ℝ :=
  fun p w => (p + 1 : ℝ) * ∑ k ∈ Finset.range (p + 1), dropFibreSup (I := I) (M := M) g b₀ s₀ C p w
               k



end DifferentialGeometry.Analysis.Calculus.CovariantDerivative.OperatorApplication
