import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.Width
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.ObservedComparisonRecord
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.SurgeryWidthEvolution
import DifferentialGeometry.Geometry.Metric.SolutionBasic
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Width.SurgeryWidthEvolution

noncomputable section

open Set Filter
open Bundle Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Topology ENNReal Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Extinction.Width

universe u

end DifferentialGeometry.RicciFlow.Extinction.Width

namespace DifferentialGeometry.RicciFlow.Extinction.Families

open DifferentialGeometry.RicciFlow.Extinction.Width

universe u

theorem two_mul_le_componentHalfScalar (P : OrientedThreeStage.{u})
    (F : SolutionFamily (I := ThreeModel) (M := P.Carrier))
    (p : ConnectedComponents P.Carrier) (t a : ℝ)
    (h : ∀ x : (P.component p).Carrier, 2 * a ≤ F.scalar t x.1) :
    a ≤ componentHalfScalar P F p t := by
  let : ConnectedSpace (P.component p).Carrier := P.component_connected p
  have hle : 2 * a ≤ sInf (Set.range (fun x : (P.component p).Carrier => F.scalar t x.1)) :=
    le_csInf (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact h x)
  have h2 : a ≤ sInf (Set.range (fun x : (P.component p).Carrier => F.scalar t x.1)) / 2 := by
    linarith
  simpa only [componentHalfScalar] using h2

theorem componentHalfScalar_congr (P : OrientedThreeStage.{u})
    (p : ConnectedComponents P.Carrier) (t : ℝ)
    {F G : SolutionFamily (I := ThreeModel) (M := P.Carrier)}
    (h : ∀ s, F.metric s = G.metric s) :
    componentHalfScalar P F p t = componentHalfScalar P G p t := by
  simp only [componentHalfScalar, SolutionFamily.scalar, h t]

end DifferentialGeometry.RicciFlow.Extinction.Families

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Extinction.Families
open DifferentialGeometry.RicciFlow.Extinction.Width

universe u

theorem slopeBound_of_halfScalarBound {W : ℝ → ℝ} {t c ρ : ℝ} (hWt : 0 ≤ W t)
    (hρ : -3 / (4 * (t + c)) ≤ ρ)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ,
      (W (t + h) - W t) / h ≤ -2 * Real.pi - ρ * W t + ε) :
    ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ,
      (W (t + h) - W t) / h ≤ -2 * Real.pi - (-3 / (4 * (t + c))) * W t + ε := by
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := h ε hε
  refine ⟨δ, hδ, fun h hh => (hb h hh).trans ?_⟩
  have hmul : (-3 / (4 * (t + c))) * W t ≤ ρ * W t := mul_le_mul_of_nonneg_right hρ hWt
  linarith

end DifferentialGeometry.RicciFlow.Surgery.Topology
