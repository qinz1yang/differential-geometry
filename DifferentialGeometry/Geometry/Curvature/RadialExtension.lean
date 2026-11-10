module

public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial.TensorExtension
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RicciControlsRiemann

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle Set
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [NeZero (Module.finrank ℝ E)]
variable [T2Space (TangentBundle I M)]
variable [I.Boundaryless]

local instance instLC017_DifferentialGeometry_Geometry_Curvature_RadialExtension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative (leviCivitaConnection (I := I) g) ∞ :=
  LeviCivita_isContMDiff g

omit [IsManifold I 3 M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
theorem exists_radialExtension_algebraicCurvatureTensor
    (g : SmoothRiemannianMetric I M) (p : M)
    (hdim : Module.finrank Real (TangentSpace I p) = 3)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) p) :
    ∃ (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 4)
      (d : CanonicalSpatialDerivs0S (I := I) (M := M) (leviCivitaConnection (I := I) g) T),
      T p = (A : Tensor04At (I := I) (M := M) p) ∧
      d.nablaA p = 0 ∧
      metricTraceFirstTwo0STensor (I := I) g (d.nabla2A p) = 0 ∧
      ∀ y : M,
        inner0S (I := I) g y 4 (T y) (T y) ≤
          inner0S (I := I) g p 4
            (A : Tensor04At (I := I) (M := M) p)
            (A : Tensor04At (I := I) (M := M) p) := by
  classical
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I) g p hdim
  obtain ⟨χ, W, hsupport, hW, _⟩ :=
    exists_localized_radial_transport_sections (I := I) g p (fun i : Fin 3 => basis i)
  let T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4 :=
    radialTransportTensorExtension (I := I) g p basis
      (A : Tensor04At (I := I) (M := M) p) W
  have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (I := I) (E := E) (M := M) (leviCivitaConnection (I := I) g) (∞ : WithTop ℕ∞) := by
    simpa [metricCov] using metricCov_smooth (I := I) (M := M) g
  let d : CanonicalSpatialDerivs0S (I := I) (M := M) (leviCivitaConnection (I := I) g) T :=
    CanonicalSpatialDerivs0S.ofSmoothConnection (I := I) (M := M)
      (leviCivitaConnection (I := I) g) hcov T
  have hinv : MetricInverseInBasis (I := I) g p basis
      (identityInvMetric (Idx := Fin 3)) := by
    intro i j
    constructor <;> simp [identityInvMetric, diagonalInvMetric,
      show g.inner p (basis i) (basis j) = if i = j then 1 else 0 by
        simpa [OrthonormalBasisAt, delta3] using horth i j]
  refine ⟨T, d, ?_, ?_, ?_, ?_⟩
  · exact radialTransportTensorExtension_initial (I := I) g p basis horth
      (A : Tensor04At (I := I) (M := M) p) χ W hsupport hW
  · exact radialTransportTensorExtension_nabla_center_zero (I := I) g p basis horth
      (A : Tensor04At (I := I) (M := M) p) χ W hsupport hW d
  · have htrace := radialTransportTensorExtension_metricTrace_center_zero
      (I := I) g p basis horth (A : Tensor04At (I := I) (M := M) p) χ W hsupport hW d
    ext tail
    rw [metricTraceFirstTwo0STensor_apply]
    rw [← metricTrace0S2InBasis_eq_metricTrace (I := I) g basis
      (identityInvMetric (Idx := Fin 3)) hinv (d.nabla2A p) tail]
    rw [← metricTrace0S2TensorInBasis_apply]
    exact congrArg (fun F => F tail) htrace
  · intro y
    exact radialTransportTensorExtension_inner_self_le (I := I) g p hdim basis horth
      (A : Tensor04At (I := I) (M := M) p) χ W hsupport hW y

end DifferentialGeometry.Geometry.Curvature

end
