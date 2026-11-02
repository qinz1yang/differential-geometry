import DifferentialGeometry.Topology.Manifold.ChartDisk.Construction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.ChartDisk

namespace DifferentialGeometry.Topology

open scoped Manifold ContDiff
open Metric Set _root_.Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

theorem exists_chartDisks_and_strip_supported [T2Space M] [IsManifold (𝓡 n) ∞ M]
    (hn : 1 ≤ n) {U : Set M} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (e₀ e₁ : Disk n → M) (f : M → ℝ),
      isChartDisk e₀ ∧ isChartDisk e₁ ∧ Disjoint (range e₀) (range e₁) ∧
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧
      f ⁻¹' Iic (-1/2) = range e₀ ∧ f ⁻¹' Ici (1/2) = range e₁ ∧
      f ⁻¹' Iio (-1/2) = e₀ '' diskInterior n ∧ f ⁻¹' Ioi (1/2) = e₁ '' diskInterior n ∧
      f ⁻¹' {-1/2} = e₀ '' diskSphere n ∧ f ⁻¹' {1/2} = e₁ '' diskSphere n ∧
      (∀ x, f x = -1/2 ∨ f x = 1/2 → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt (𝓡 n) f x) ∧
      tsupport f ⊆ U ∧ (∀ x, -1 ≤ f x ∧ f x ≤ 1) := by
  obtain ⟨e₀, e₁, f, he₀, he₁, hdisj, hsmooth, -, htsU, hbounds, hle, hge, hio, hioi,
    hneg, hpos, hcrit⟩ :=
    exists_chartDisks_and_separating_function (M := M) (n := n) hn (U := U) hU hne
  refine ⟨e₀, e₁, f, he₀, he₁, hdisj, hsmooth, hle, hge, hio, hioi, hneg, hpos, ?_, htsU,
    hbounds⟩
  intro x hx
  simpa only [DifferentialGeometry.Topology.Morse.IsCriticalPointAt] using hcrit x hx

end DifferentialGeometry.Topology
