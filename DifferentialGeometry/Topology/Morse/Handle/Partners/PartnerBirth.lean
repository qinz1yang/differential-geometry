import Mathlib.Geometry.Manifold.Instances.Icc
import DifferentialGeometry.Topology.Morse.Handle.Partners.PartnerPi1
import DifferentialGeometry.Topology.Morse.Handle.Partners.PartnerSard
import DifferentialGeometry.Topology.Morse.SeparableHessian
import DifferentialGeometry.Topology.Morse.TwoCriticalModel
import DifferentialGeometry.Topology.Morse.Chart
import DifferentialGeometry.Topology.Morse.FlowBox
import DifferentialGeometry.Topology.Morse.Handle.AttachingCircle
import DifferentialGeometry.Topology.Morse.LevelAnnulus
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.LocalInverse
import DifferentialGeometry.Geometry.Bundle.SectionExtension
import DifferentialGeometry.Topology.Morse.IsotopyExtension
import DifferentialGeometry.Topology.Morse.Handle.PairInsertion

set_option autoImplicit false

open Set Filter Function

namespace DifferentialGeometry.Topology

open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm negPart posPart)

namespace IndexOnePartner

noncomputable section

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

section Birth

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ} {a b : ℝ} {crit : Finset M}

theorem exists_local_param_retraction {A : ℝ → ℝ → M}
    (hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (uncurry A)) (hper : ∀ θ s, A (θ + 1) s = A θ s)
    (hinj : ∀ θ θ', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, A θ s = A θ' s' →
      s = s' ∧ ∃ k : ℤ, θ' = θ + k)
    (hrank : ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![(mfderiv 𝓘(ℝ, ℝ) I (fun θ' => A θ' s) θ (1 : ℝ) : Fin n → ℝ),
        (mfderiv 𝓘(ℝ, ℝ) I (fun s' => A θ s') s (1 : ℝ) : Fin n → ℝ)])
    {θ₀ s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    ∃ U : Set M, IsOpen U ∧ A θ₀ s₀ ∈ U ∧ ∃ Θ : M → ℝ × ℝ,
      ContMDiffOn I 𝓘(ℝ, ℝ × ℝ) ∞ Θ U ∧
      ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1, A θ s ∈ U → ∃ k : ℤ, Θ (A θ s) = (θ + k, s) := by
  exact DifferentialGeometry.Topology.Manifold.exists_local_param_retraction_periodic hA hper hinj hrank hs₀

end Birth

end

end IndexOnePartner

end DifferentialGeometry.Topology
