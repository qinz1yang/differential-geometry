module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.TensorAction.Field

@[expose] public section

open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section
open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.TensorMultilinear
open DifferentialGeometry.TensorRSNabla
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
  HomConnection.homBundleCovariantDerivative I M
    E (fun x : M => TangentSpace I x) E (fun x : M => TangentSpace I x)
    (leviCivitaConnection (I := I) g) (leviCivitaConnection (I := I) g)

instance endoCovariantDerivative_contMDiff (g : SmoothRiemannianMetric I M) :
    (endoCovariantDerivative (I := I) (M := M) g).ContMDiffCovariantDerivative ∞ :=
  HomConnection.homBundleCovariantDerivative_contMDiff I M
    E (fun x : M => TangentSpace I x) E (fun x : M => TangentSpace I x)
    (leviCivitaConnection (I := I) g) (leviCivitaConnection (I := I) g)

def endoSlotZeroCcTensor (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞ (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    SmoothCcTensor g (s + 1) (s + 1) where
  toSection :=
    { toFun := fun x : M =>
        TensorRSSpace.ofCLM (slotInsertEndoFib (I := I) (M := M) (s + 1) 0 x (Λ x))
      contMDiff_toFun :=
        slotInsertEndoFib_contMDiff (I := I) (M := M) g (s + 1) 0 (fun x : M => Λ x) Λ.contMDiff }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

abbrev slotInsertEndoCc (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    SmoothCcTensor g (s + 1) (s + 1) :=
  endoSlotZeroCcTensor g s Λ

def identityHomTensorRSField (r a : ℕ) :
    HomTensorRSField (E := E) (M := M) r a a I where
  toFun := fun x : M => (ContinuousLinearMap.id ℝ (TensorRSSpace r a I x) :
    HomTensorRSSpace r a a I x)
  contMDiff_toFun :=
    contMDiff_clm_section_of_pointwise (I := I) (M := M)
      (V₁ := fun x : M => TensorRSSpace r a I x)
      (V₂ := fun x : M => TensorRSSpace r a I x)
      (φ := fun x : M => ContinuousLinearMap.id ℝ (TensorRSSpace r a I x))
      (fun Y => Y.contMDiff)

end Connection
end Geometry
end DifferentialGeometry
end
