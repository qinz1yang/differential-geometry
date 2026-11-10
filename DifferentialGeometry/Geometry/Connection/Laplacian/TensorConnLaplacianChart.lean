module

public import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSSecondCovariantDerivative
public import DifferentialGeometry.Geometry.Connection.Laplacian.TensorConnLaplacian

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

local instance (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I) g) ∞ :=
  LeviCivita_isContMDiff (I := I) g

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

private noncomputable def smoothOrthoFrameAsSection
    (g : SmoothRiemannianMetric I M) (y : M) (i : Fin (Module.finrank ℝ E)) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ⟨smoothOrthoFrame (I := I) g y i, smoothOrthoFrame_smooth (I := I) g y i⟩

omit [CompleteSpace E] [SigmaCompactSpace M] [BoundarylessManifold I M] in
@[simp]
private lemma smoothOrthoFrameAsSection_toFun
    (g : SmoothRiemannianMetric I M) (y : M)
    (i : Fin (Module.finrank ℝ E)) :
    (smoothOrthoFrameAsSection (I := I) g y i).toFun =
      smoothOrthoFrame (I := I) g y i := rfl

omit [CompleteSpace E] in
omit [SigmaCompactSpace M] in
theorem rawTensorConnLap_eq_chart
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T :
      letI _h_top : TopologicalSpace
          (TotalSpace (TensorRSModel r s ℝ E)
            (fun x : M => TensorRSSpace r s I x)) :=
        tensorRSBundleTopology r s
      letI _h_fib : FiberBundle (TensorRSModel r s ℝ E)
          (fun x : M => TensorRSSpace r s I x) :=
        tensorRSBundleFiber r s
      Cₛ^∞⟮I; TensorRSModel r s ℝ E,
        fun b => TensorRSSpace r s I b⟯)
    {y : M} (hy : y ∈ chartLeviCivitaGoodSet (I := I) α) :
    rawTensorConnLap (I := I) g r s T.toFun y =
      ∑ i : Fin (Module.finrank ℝ E),
        (chartTensorRSCovariantDerivative (I := I) r s g α
            (covApply (TensorRSNabla.tensorRSCovariantDerivative I M r s
              (leviCivitaConnection (I := I) g))
              (smoothOrthoFrame (I := I) g y i) T.toFun)
            (smoothOrthoFrame (I := I) g y i) y -
          (TensorRSNabla.tensorRSCovariantDerivative I M r s
              (leviCivitaConnection (I := I) g)).toFun T.toFun y
            ((leviCivitaConnection (I := I) g).toFun
              (smoothOrthoFrame (I := I) g y i) y
              (smoothOrthoFrame (I := I) g y i y))) := by
  classical
  let _h_top : TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E)
        (fun x : M => TensorRSSpace r s I x)) :=
    tensorRSBundleTopology r s
  let _h_fib : FiberBundle (TensorRSModel r s ℝ E)
      (fun x : M => TensorRSSpace r s I x) :=
    tensorRSBundleFiber r s
  rw [rawTensorConnLap_def (I := I) g r s T.toFun y]
  refine Finset.sum_congr rfl ?_
  intro i _
  set Bi : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      smoothOrthoFrameAsSection (I := I) g y i with hBi_def
  have hSecond :=
    chartTensorRSSecondCovariantDerivative_eq_abstract
      (I := I) (M := M) g r s α T Bi Bi (y := y) hy
  have hBi_toFun : Bi.toFun = smoothOrthoFrame (I := I) g y i := by
    rw [hBi_def]
    rfl
  rw [hBi_toFun] at hSecond
  have hSecond' := hSecond
  simp only [LeviCivita_eq_leviCivitaConnection (I := I) g] at hSecond'
  rw [hSecond']

end Connection
end Geometry
end DifferentialGeometry

end
