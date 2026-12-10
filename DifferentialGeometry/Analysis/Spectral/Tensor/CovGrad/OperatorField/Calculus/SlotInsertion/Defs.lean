module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.TensorAction.Field

@[expose] public section

open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section
open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion


open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]
variable [CompleteSpace E]

def endoCovariantDerivative (g : SmoothRiemannianMetric I M) :
    CovariantDerivative I (E →L[ℝ] E)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) :=
  DifferentialGeometry.Geometry.Connection.HomBundle.Basic.homBundleCovariantDerivative I M
    E (fun x : M => TangentSpace I x) E (fun x : M => TangentSpace I x)
    (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)

instance endoCovariantDerivative_contMDiff (g : SmoothRiemannianMetric I M) :
    (endoCovariantDerivative (I := I) (M := M) g).ContMDiffCovariantDerivative ∞ :=
  DifferentialGeometry.Geometry.Connection.HomBundle.Basic.homBundleCovariantDerivative_contMDiff I M
    E (fun x : M => TangentSpace I x) E (fun x : M => TangentSpace I x)
    (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)

def endoSlotZeroCcTensor (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞ (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    SmoothCcTensor g (s + 1) (s + 1) where
  toSection :=
    { toFun := fun x : M =>
        TensorRSSpace.ofCLM (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) (s + 1) 0 x (Λ x))
      contMDiff_toFun :=
        slotInsertEndoFib_contMDiff (I := I) (M := M) g (s + 1) 0 (fun x : M => Λ x) Λ.contMDiff }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

abbrev slotInsertEndoCc (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    SmoothCcTensor g (s + 1) (s + 1) :=
  endoSlotZeroCcTensor g s Λ

def identityHomTensorRSField (r a : ℕ) :
    DifferentialGeometry.Geometry.Operator.TensorHom.HomTensorRSField (E := E) (M := M) r a a I where
  toFun := fun x : M => (ContinuousLinearMap.id ℝ (TensorRSSpace r a I x) :
    DifferentialGeometry.Geometry.Connection.HomTensorRSSpace r a a I x)
  contMDiff_toFun :=
    contMDiff_clm_section_of_pointwise (I := I) (M := M)
      (V₁ := fun x : M => TensorRSSpace r a I x)
      (V₂ := fun x : M => TensorRSSpace r a I x)
      (φ := fun x : M => ContinuousLinearMap.id ℝ (TensorRSSpace r a I x))
      (fun Y => Y.contMDiff)



end DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion
end
