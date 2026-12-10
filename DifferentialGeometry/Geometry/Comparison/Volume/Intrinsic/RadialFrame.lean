module

public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Frame
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness

public section


noncomputable section

open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison.Volume.Intrinsic




open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)]
variable [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)]
  [ConnectedSpace M] in
lemma exists_intrFrame
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) {b : ℝ} (hb : 0 < b) :
    ∃ F : Fin (Module.finrank ℝ
        (TangentSpace I (intrinsicGeodesic (I := I) g hEnorm p v 0))) →
        ∀ t : ℝ, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm p v t),
      (∀ t ∈ Icc (0 : ℝ) b,
        Fintype.card (Fin (Module.finrank ℝ
            (TangentSpace I (intrinsicGeodesic (I := I) g hEnorm p v 0)))) =
          Module.finrank ℝ
            (TangentSpace I (intrinsicGeodesic (I := I) g hEnorm p v t))) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) b,
        DifferentiableAt ℝ
          (chartRepAt (I := I) (intrinsicGeodesic (I := I) g hEnorm p v)
            (F i) t) t) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) b,
        covDerivAlong (I := I) g (intrinsicGeodesic (I := I) g hEnorm p v)
          (F i) t = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
        g.inner (intrinsicGeodesic (I := I) g hEnorm p v t) (F i t) (F j t) =
          if i = j then (1 : ℝ) else 0) := by
  classical
  have hsm : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞)
      (intrinsicGeodesic (I := I) g hEnorm p v) :=
    (intrinsicGeodesic_contMDiff (I := I) g hEnorm p v).of_le
      (by exact_mod_cast le_top)
  obtain ⟨basis, hON0⟩ :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis
      (I := I) g (intrinsicGeodesic (I := I) g hEnorm p v 0)
  obtain ⟨F, _hF0, hFdiff, hFpar, hFON⟩ :=
    Connection.ParallelTransport.exists_parallel_orthonormal_frame_of_contMDiff (I := I) g (intrinsicGeodesic (I := I) g hEnorm p v)
      (N := 2) (by norm_num) hsm hb basis hON0
  refine ⟨F, ?_, hFdiff, hFpar, hFON⟩
  intro t ht
  simp only [Fintype.card_fin]
  rfl




end DifferentialGeometry.Geometry.Comparison.Volume.Intrinsic
