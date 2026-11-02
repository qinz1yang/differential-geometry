import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import DifferentialGeometry.Analysis.Elliptic.Planar.Conductivity.Univalent
import DifferentialGeometry.Geometry.Coordinates.Isothermal.PullbackConductivity
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Reparametrization.EnergyTransport
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothExtension
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Reparametrization.ConformalEnergy

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Manifold
open DifferentialGeometry.Topology
open scoped ContDiff Topology Manifold ENNReal

namespace DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem SmoothDiskExtension.exists_interior_reparametrization_energy_lt_area
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {q : C(closedDisk, M)} {Q : ℂ → M} (hQ : SmoothDiskExtension (E := E) q Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (W : ℂ → ℂ) (e f ψ : OpenPartialHomeomorph ℂ ℂ),
      1 < r ∧ ContDiffOn ℝ ∞ W (Metric.ball (0 : ℂ) r) ∧
      InjOn W (Metric.ball (0 : ℂ) r) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, 0 < (fderiv ℝ W z).toLinearMap.det) ∧
      e.source = Metric.ball (0 : ℂ) r ∧ e.target = W '' Metric.ball (0 : ℂ) r ∧
      (e : ℂ → ℂ) = W ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      f.source = W '' Metric.ball (0 : ℂ) 1 ∧ f.target = Metric.ball (0 : ℂ) 1 ∧
      DifferentiableOn ℂ f f.source ∧ DifferentiableOn ℂ f.symm f.target ∧
      (∀ z ∈ f.source, deriv f z ≠ 0) ∧
      ψ.source = Metric.ball (0 : ℂ) 1 ∧ ψ.target = Metric.ball (0 : ℂ) 1 ∧
      ψ 0 = 0 ∧ ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      (∀ z, ψ z = f (W z)) ∧ (∀ z, ψ.symm z = e.symm (f.symm z)) ∧
      IntegrableOn (diskMapEnergyDensity g (Q ∘ ψ.symm)) (Metric.closedBall (0 : ℂ) 1) ∧
      (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapEnergyDensity g (Q ∘ ψ.symm) z) <
        riemannianDiskArea g q + ε := by
  obtain ⟨hext, N, hN, hDN, hQs⟩ := hQ
  let Ω : TopologicalSpace.Opens ℂ := ⟨N, hN⟩
  exact exists_conformalReparametrization_energy_lt_area g Ω hDN hQs hext hε

end DifferentialGeometry.Geometry

end
