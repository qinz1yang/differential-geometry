import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import DifferentialGeometry.Topology.Ehresmann.FaceTransportField
import DifferentialGeometry.Topology.Ehresmann.FaceTransportInvariance
import DifferentialGeometry.Topology.Ehresmann.FaceTransportNeighborhoods
import DifferentialGeometry.Topology.Morse.FaceTransport

set_option autoImplicit false

noncomputable section

open Set Filter Function Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Ehresmann

variable {E F H Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  [I.Boundaryless] [T2Space Y] [SigmaCompactSpace Y]

theorem exists_diffeomorph_face_of_compact_transport
    (h : Y × ℝ → F) (T : Y × ℝ → ℝ)
    (hh : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ h)
    (hT : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ T) (a : F) (c : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hreg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a → T (y, τ) ≤ c + ε →
      Surjective (mfderiv I 𝓘(ℝ, F) (fun z => h (z, τ)) y))
    (hface : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a → |T (y, τ) - c| < ε →
      Surjective (mfderiv I 𝓘(ℝ, F × ℝ) (fun z => (h (z, τ), T (z, τ))) y))
    {Q : Set Y} (hQ : IsCompact Q)
    (hloc : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a → T (y, τ) ≤ c + ε → y ∈ Q) :
    ∃ Ψ : Y ≃ₘ⟮I, I⟯ Y,
      (∃ K : Set Y, IsCompact K ∧ ∀ y ∉ K, Ψ y = y) ∧
      Ψ '' {y | h (y, 0) = a ∧ T (y, 0) ≤ c} = {y | h (y, 1) = a ∧ T (y, 1) ≤ c} ∧
      Ψ '' {y | h (y, 0) = a ∧ T (y, 0) = c} = {y | h (y, 1) = a ∧ T (y, 1) = c} := by
  exact exists_ambientDiffeomorph_sublevel_of_compact_transport
    h T hh hT a c hε hreg hface hQ hloc
end DifferentialGeometry.Topology.Ehresmann
