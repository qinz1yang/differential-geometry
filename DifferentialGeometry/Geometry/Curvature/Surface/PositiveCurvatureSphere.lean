import DifferentialGeometry.Topology.Morse.EuclideanModelReverse
import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetricA5Closure
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SimplyConnectedSpaceForm
import DifferentialGeometry.Geometry.Comparison.Synge.Even
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalSurfaceProductEuclidean

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Morse
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.ClosedSurface

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "MM2" => DifferentialGeometry.Topology.Morse.MorseModel 2

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace E2 Z] [IsManifold (𝓡 2) ∞ Z]
  [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]

theorem simplyConnectedSpace_of_scalar_pos (o : ManifoldOrientation (𝓡 2) Z 2)
    (h : SmoothRiemannianMetric (𝓡 2) Z) (hscal : ∀ x, 0 < metricScalarAt h x) :
    SimplyConnectedSpace Z :=
  synge_simplyConnected_of_even_dim (n := 2) (by simp) le_rfl even_two h
    (Riemannian.hasPositiveSectionalCurvature_of_forall_metricScalarAt_pos_of_finrank_eq_two h
      (by simp) hscal)
    ⟨o.orientation, DifferentialGeometry.Topology.Manifold.isCompatibleOrientation_of_manifoldOrientation o⟩

theorem nonempty_diffeomorph_sphere_of_simplyConnected_of_scalar_pos [SimplyConnectedSpace Z]
    (h : SmoothRiemannianMetric (𝓡 2) Z) (hscal : ∀ x, 0 < metricScalarAt h x) :
    Nonempty (Z ≃ₘ⟮𝓡 2, 𝓡 2⟯ Metric.sphere (0 : E3) 1) := by
  let _ := euclideanModelMorseModelChartedSpace 2 Z
  have := isManifold_euclideanModelMorseModel (n := 2) (M := Z)
  let Ψ : Z ≃ₘ⟮𝓘(ℝ, MM2), 𝓡 2⟯ Z := euclideanModelMorseModelDiffeomorph
  let h' : SmoothRiemannianMetric 𝓘(ℝ, MM2) Z := Diffeomorph.pullbackMetricCross h Ψ
  have hscal' : ∀ x, 0 < metricScalarAt h' x := fun x => by
    rw [DifferentialGeometry.CheegerGromovCompactness.metricScalar_cross h Ψ x]
    exact hscal _
  obtain ⟨h₁, hsec₁, -⟩ := DifferentialGeometry.Geometry.exists_isometryInvariant_roundMetric_proved h' hscal'
  obtain ⟨Φ, -⟩ := exists_isometry_round_sphere_of_constant_positive_sectional_curvature
    (I := 𝓘(ℝ, MM2)) (M := Z) (n := 2) (by norm_num) (by simp) h₁ 1 one_pos hsec₁
  exact ⟨Ψ.symm.trans Φ⟩

theorem nonempty_diffeomorph_sphere_of_scalar_pos (o : ManifoldOrientation (𝓡 2) Z 2)
    (h : SmoothRiemannianMetric (𝓡 2) Z) (hscal : ∀ x, 0 < metricScalarAt h x) :
    Nonempty (Z ≃ₘ⟮𝓡 2, 𝓡 2⟯ Metric.sphere (0 : E3) 1) := by
  have := simplyConnectedSpace_of_scalar_pos o h hscal
  exact nonempty_diffeomorph_sphere_of_simplyConnected_of_scalar_pos h hscal

end DifferentialGeometry.Geometry.ClosedSurface
