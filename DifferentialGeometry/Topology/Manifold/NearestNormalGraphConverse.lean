import DifferentialGeometry.Analysis.InnerProductSpace.BufferedNormalGraph
import DifferentialGeometry.Analysis.InnerProductSpace.NearestNormalEquationAllJets
import DifferentialGeometry.Topology.Manifold.NearestNormalGraphStationarity
import DifferentialGeometry.Topology.Manifold.NearestPointStationarity
import DifferentialGeometry.Geometry.Metric.NearestPoint.NearestNormalGraphConverse

set_option autoImplicit false
noncomputable section
open Set Metric DifferentialGeometry.Analysis
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.MetricGeometry
universe u

theorem exists_uniform_normal_graph_nearest_converse
    (F : ℕ → ℝ) (hF : ∀ m, 0 ≤ F m) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (k : ℕ) (Z : Set H) [ChartedSpace (Fin k → ℝ) Z],
        _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞
          (Subtype.val : Z → H) →
        ∀ (L : Submodule ℝ H) [CompleteSpace L] (o : H) (g : L → Lᗮ) (R δ : ℝ),
        0 < R → 0 ≤ δ → δ ≤ δ₀ →
        ContDiffOn ℝ ∞ g (ball (0 : L) (4 * R)) →
        (∀ m i, i ≤ m → ∀ t ∈ ball (0 : L) (4 * R),
          ‖iteratedFDeriv ℝ i g t‖ ≤ F m * δ * R * (R⁻¹) ^ i) →
        (∀ t ∈ ball (0 : L) (4 * R),
          o + orthogonalCoordinateSum L (t, g t) ∈ Z) →
        (∀ y ∈ Z ∩ ball o (3 * R), ∃ t ∈ ball (0 : L) (4 * R),
          y = o + orthogonalCoordinateSum L (t, g t)) →
        let Ω : TopologicalSpace.Opens H := ⟨ball o R, isOpen_ball⟩
        ∀ (p : Ω → Z), (∀ z : Ω, IsMinOn (fun w => dist (z : H) w) Z (p z : H)) →
        ∀ (y : Z), (y : H) ∈ ball o (R / 4) →
        ∀ (n : H), ‖n‖ ≤ R / 4 → n ∈ (actualZeroSetTangentSpace k Z y)ᗮ →
        ∃ hz : (y : H) + n ∈ Ω, p ⟨(y : H) + n, hz⟩ = y := by
  obtain ⟨δ₀, hδ₀, h⟩ :=
    DifferentialGeometry.Geometry.Metric.NearestPoint.exists_uniform_normal_graph_nearest_converse
      F hF
  exact ⟨δ₀, hδ₀, h⟩

end DifferentialGeometry.MetricGeometry
