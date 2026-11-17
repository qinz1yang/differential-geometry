module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorVanishing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.CurvatureTrichotomy
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.SurfaceProductSplitting
public import DifferentialGeometry.Geometry.Metric.Pullback.Product
public import DifferentialGeometry.Topology.Manifold.ChartedSpaceTransportDiffeomorph
public import DifferentialGeometry.Topology.Manifold.SmoothModelTransport
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.ScalarPositiveSectional
public import DifferentialGeometry.Topology.Morse.EuclideanModel

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Curvature.DimensionThree

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover


section TerminalTrichotomyAssembly

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Connection

variable {H : Type} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ (MorseModel 3) H} [I.Boundaryless]
variable {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [Nonempty M]

theorem flat_or_curvatureSurfaceProductSplitting_or_operatorPositive_of_derived_data
    (g : SmoothRiemannianMetric I M)
    (hg : DifferentialGeometry.RiemannianMetricComplete (I := I) g)
    (hpositive : ∀ x,
      ∀ a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
        0 ≤ (twoFormMetricData (I := I) g x).inner
          (curvatureOperatorEndomorphismAt (I := I) g x
            ⟨metricRm04 (I := I) g x,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩ a) a)
    (hnull : ∀ x,
      ∀ a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
        curvatureOperatorEndomorphismAt (I := I) g x
            ⟨metricRm04 (I := I) g x,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩ a = 0 →
          curvatureOperatorReactionEndomorphism3
            (curvatureOperatorEndomorphismAt (I := I) g x
              ⟨metricRm04 (I := I) g x,
                metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩).toLinearMap a = 0)
    (hrank : ∀ x y,
      Module.finrank ℝ (curvatureOperatorImageAt (I := I) g x
        ⟨metricRm04 (I := I) g x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩) =
      Module.finrank ℝ (curvatureOperatorImageAt (I := I) g y
        ⟨metricRm04 (I := I) g y,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g y⟩))
    (hkernel : IsParallelContinuousAlternatingSubmoduleFamily g
      (fun x => curvatureOperatorKernelAt (I := I) g x
        ⟨metricRm04 (I := I) g x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩)) :
    (∀ x : M, metricRm04 (I := I) g x = 0) ∨
      DifferentialGeometry.Geometry.Curvature.DimensionThree.HasCurvatureSurfaceProductSplitting
        (I := I) (M := M) g ∨
      (∀ x, ∀ a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ, a ≠ 0 →
        0 < (twoFormMetricData (I := I) g x).inner
          (curvatureOperatorEndomorphismAt (I := I) g x
            ⟨metricRm04 (I := I) g x,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩ a) a) := by
  have hdim : Module.finrank ℝ (MorseModel 3) = 3 := by simp [MorseModel]
  rcases DifferentialGeometry.RicciFlow.DimensionThree.curvature_time_slice_global_trichotomy_of_derived_data
      (I := I) g hg hpositive hnull hrank hkernel with
    ⟨hzero, _⟩ | ⟨_, hproduct⟩ | ⟨_, hpositiveRank⟩
  · refine Or.inl ?_
    intro x
    rw [metricRm04_apply]
    have hsub : (⟨metricRm04At (I := I) g x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩ :
        algebraicCurvatureTensorSubmodule (I := I) (M := M) x) =
        ⟨metricRm04 (I := I) g x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩ :=
      Subtype.ext (metricRm04_apply (I := I) (M := M) g x).symm
    exact DifferentialGeometry.Geometry.Curvature.DimensionThree.metricRm04At_eq_zero_of_curvatureOperatorEndomorphismAt_eq_zero
      (I := I) g x hdim (by rw [hsub]; exact hzero x)
  · exact Or.inr (Or.inl hproduct)
  · exact Or.inr (Or.inr hpositiveRank)

end TerminalTrichotomyAssembly

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
