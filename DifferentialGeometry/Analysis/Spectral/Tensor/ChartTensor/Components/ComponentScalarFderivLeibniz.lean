module

public import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Components.ChartAtlasPartitionOfUnityDerivativeBound
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentSobolevBound

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Components




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

abbrev ComponentScalarFderivLeibniz.EuclN (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] in
theorem fderiv_chartPushed_tensorChartComponentScalar_eq_leibniz_on_target
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : ComponentScalarFderivLeibniz.EuclN E} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    fderiv ℝ
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          (Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
            g r s S α Idx Jdx)) y =
      Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) y •
          fderiv ℝ
            (Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α
              (Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
                g r s S α Idx Jdx)) y +
        Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α
            (Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
              g r s S α Idx Jdx) y •
          fderiv ℝ
            (Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y := by
  classical
  exact fderiv_chartPushed_pou_eq_leibniz_on_target
    (I := I) (M := M) (α := α)
    (u := Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx)
    (Estimates.ChartComponent.tensorChartComponentScalar_contMDiff
      (I := I) (M := M) g r s S α Idx Jdx) hy

omit [NeZero (Module.finrank ℝ E)] in
theorem fderiv_chartPushed_tensorChartComponentScalar_eventuallyEq_leibniz
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : ComponentScalarFderivLeibniz.EuclN E} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    (fun z : ComponentScalarFderivLeibniz.EuclN E =>
        fderiv ℝ
          (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
            (Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
              g r s S α Idx Jdx)) z) =ᶠ[nhds y]
      (fun z : ComponentScalarFderivLeibniz.EuclN E =>
        Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) z •
            fderiv ℝ
              (Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α
                (Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
                  g r s S α Idx Jdx)) z +
          Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α
              (Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
                g r s S α Idx Jdx) z •
            fderiv ℝ
              (Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α
                ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) z) := by
  classical
  refine Filter.eventually_of_mem
    ((chartTargetEuclid_isOpen (I := I) (M := M) α).mem_nhds hy) ?_
  intro z hz
  exact fderiv_chartPushed_tensorChartComponentScalar_eq_leibniz_on_target
    (I := I) (M := M) g r s α S Idx Jdx hz

omit [NeZero (Module.finrank ℝ E)] in
theorem fderiv_chartPushed_tensorChartComponentPou_eq_leibniz_on_target
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : ComponentScalarFderivLeibniz.EuclN E} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    fderiv ℝ
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M)
            g r s S α Idx Jdx)) y =
      Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) y •
          fderiv ℝ
            (Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α
              (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M)
                g r s S α Idx Jdx)) y +
        Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α
            (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M)
              g r s S α Idx Jdx) y •
          fderiv ℝ
            (Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y := by
  exact fderiv_chartPushed_pou_eq_leibniz_on_target
    (I := I) (M := M) (α := α)
    (u := DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M) g r s S α Idx Jdx)
    (DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentPou_contMDiff
      (I := I) (M := M) g r s S α Idx Jdx) hy




end DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Components

end
