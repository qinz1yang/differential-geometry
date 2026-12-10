module

public import DifferentialGeometry.Geometry.Connection.OperatorField.NormalForm
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.TensorAction.Field
public import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.RicciTrace.Basic

open DifferentialGeometry.Analysis.Calculus.CovariantDerivative.BilinearLeibniz

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection.CovariantGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

def fixedCoeffTowerOp (g : SmoothRiemannianMetric I M)
    (Φ₀ : ∀ r : ℕ, SmoothCcTensor g (r + 0) (r + 0)) :
    ∀ (p r : ℕ), SmoothCcTensor g 0 r → SmoothCcTensor g 0 (r + p)
  | 0, r => fun W =>
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (r + 0) (r + 0) (Φ₀ r) W
  | (p + 1), r => fun W =>
      covGrad (I := I) (M := M) g 0 (r + p)
          (fixedCoeffTowerOp g Φ₀ p r W) -
        castCcTensorRank g 0 (by omega : (r + 1) + p = r + (p + 1))
          (fixedCoeffTowerOp g Φ₀ p (r + 1) (covGrad (I := I) (M := M) g 0 r W))

omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem fixedCoeffTower_covGrad_op (g : SmoothRiemannianMetric I M)
    (Φ₀ : ∀ r : ℕ, SmoothCcTensor g (r + 0) (r + 0))
    (p r : ℕ) (W : SmoothCcTensor g 0 r) :
    covGrad (I := I) (M := M) g 0 (r + p)
        (fixedCoeffTowerOp (I := I) (M := M) g Φ₀ p r W) =
      fixedCoeffTowerOp (I := I) (M := M) g Φ₀ (p + 1) r W +
        castCcTensorRank g 0 (by omega : (r + 1) + p = r + (p + 1))
          (fixedCoeffTowerOp (I := I) (M := M) g Φ₀ p (r + 1)
            (covGrad (I := I) (M := M) g 0 r W)) := by
  change _ = (covGrad (I := I) (M := M) g 0 (r + p)
      (fixedCoeffTowerOp (I := I) (M := M) g Φ₀ p r W) -
      castCcTensorRank g 0 (by omega : (r + 1) + p = r + (p + 1))
        (fixedCoeffTowerOp (I := I) (M := M) g Φ₀ p (r + 1)
          (covGrad (I := I) (M := M) g 0 r W))) + _
  rw [sub_add_cancel]

omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem fixedCoeffTower_base_operatorFieldApply (g : SmoothRiemannianMetric I M)
    (Φ₀ : ∀ r : ℕ, SmoothCcTensor g (r + 0) (r + 0))
    (r : ℕ) (W : SmoothCcTensor g 0 r) :
    fixedCoeffTowerOp (I := I) (M := M) g Φ₀ 0 r W =
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (r + 0) (r + 0) (Φ₀ r) W :=
  rfl

def fixedCoeffDiffOp (g : SmoothRiemannianMetric I M)
    (Φ₀ : ∀ r : ℕ, SmoothCcTensor g (r + 0) (r + 0)) :
    DiffBilinOp (I := I) (M := M) g :=
  let op := fixedCoeffTowerOp (I := I) (M := M) g Φ₀
  let covGrad_op := fixedCoeffTower_covGrad_op (I := I) (M := M) g Φ₀
  let hNF : ∀ (p r : ℕ), DifferentialGeometry.Geometry.Connection.OperatorField.IsIteratedCovGradNormalForm (I := I) (M := M) g op p r :=
    fun p => DifferentialGeometry.Geometry.Connection.OperatorField.normalForm_of_base (I := I) (M := M) g op covGrad_op Φ₀
      (fun r W => fixedCoeffTower_base_operatorFieldApply (I := I) (M := M) g Φ₀ r W) p
  { op := op
    covGrad_op := covGrad_op
    kappa := fun p r => Classical.choose
      (DifferentialGeometry.Geometry.Connection.OperatorField.exists_jet_bound_of_normalForm (I := I) (M := M) g op p r (hNF p r))
    kappa_nonneg := fun p r =>
      (Classical.choose_spec
        (DifferentialGeometry.Geometry.Connection.OperatorField.exists_jet_bound_of_normalForm (I := I) (M := M) g op p r (hNF p r))).1
    riemannianFiberNormSq_op_le := fun p r W x =>
      (Classical.choose_spec
        (DifferentialGeometry.Geometry.Connection.OperatorField.exists_jet_bound_of_normalForm (I := I) (M := M) g op p r (hNF p r))).2 W x }

omit [I.Boundaryless] [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
theorem fixedCoeffDiffOp_iteratedCovGrad_singleSum_le (g : SmoothRiemannianMetric I M)
    (Φ₀ : ∀ r : ℕ, SmoothCcTensor g (r + 0) (r + 0))
    (x₀ : M) (r : ℕ) (W : SmoothCcTensor g 0 r) (a : ℕ) :
    riemannianFiberNormSq (I := I) (M := M) g 0 (r + a) x₀
        ((iteratedCovGrad g 0 r a
          ((fixedCoeffDiffOp (I := I) (M := M) g Φ₀).op 0 r W)).toSection x₀) ≤
      ((4 : ℝ) ^ a * gridWindowSum (fixedCoeffDiffOp (I := I) (M := M) g Φ₀).kappa 0 r a) *
        ∑ q ∈ Finset.range (a + 1),
          riemannianFiberNormSq (I := I) (M := M) g 0 (r + q) x₀
            ((iteratedCovGrad g 0 r q W).toSection x₀) :=
  DiffBilinOp.exists_riemannianFiberNormSq_iteratedCovGrad_singleSum_le_at
    (fixedCoeffDiffOp (I := I) (M := M) g Φ₀).op
    (fixedCoeffDiffOp (I := I) (M := M) g Φ₀).covGrad_op
    (fixedCoeffDiffOp (I := I) (M := M) g Φ₀).kappa
    (fixedCoeffDiffOp (I := I) (M := M) g Φ₀).kappa_nonneg x₀
    (fun p r W => (fixedCoeffDiffOp (I := I) (M := M) g Φ₀).riemannianFiberNormSq_op_le p r W x₀) r W a

end Spectral
end Analysis
end DifferentialGeometry

end

section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection.CovariantGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

def ricBackgroundSlotCoeff (g₀ : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 2 2 where
  toSection :=
    { toFun := fun x : M =>
        TensorRSSpace.ofCLM
          (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) 2 0 x (ricEndoRaisedFib (I := I) g₀ x))
      contMDiff_toFun :=
        slotInsertEndoFib_contMDiff (I := I) (M := M) g₀ 2 0
          (fun x : M => ricEndoRaisedFib (I := I) g₀ x)
          (ricEndoRaisedFib_contMDiff (I := I) g₀) }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

def ricBackgroundTermCoeffField (g₀ : SmoothRiemannianMetric I M) :
    ∀ r : ℕ, SmoothCcTensor g₀ (r + 0) (r + 0) :=
  fun r => match r with
    | 2 => ricBackgroundSlotCoeff (I := I) g₀
    | _ => 0

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [I.Boundaryless] in
theorem ricBackgroundTerm_iteratedCovGrad_singleSum_le
    (g₀ : SmoothRiemannianMetric I M) (x₀ : M) (W : SmoothCcTensor g₀ 0 2) (a : ℕ) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + a) x₀
        ((iteratedCovGrad g₀ 0 2 a
          ((fixedCoeffDiffOp (I := I) (M := M) g₀
            (ricBackgroundTermCoeffField (I := I) g₀)).op 0 2 W)).toSection x₀) ≤
      ((4 : ℝ) ^ a * gridWindowSum
          (fixedCoeffDiffOp (I := I) (M := M) g₀
            (ricBackgroundTermCoeffField (I := I) g₀)).kappa 0 2 a) *
        ∑ q ∈ Finset.range (a + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + q) x₀
            ((iteratedCovGrad g₀ 0 2 q W).toSection x₀) :=
  fixedCoeffDiffOp_iteratedCovGrad_singleSum_le (I := I) (M := M) g₀
    (ricBackgroundTermCoeffField (I := I) g₀) x₀ 2 W a

end Spectral
end Analysis
end DifferentialGeometry

end

end
