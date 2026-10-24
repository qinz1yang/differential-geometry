import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.ODE.Basic
import Mathlib.Dynamics.OmegaLimit
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import DifferentialGeometry.Topology.Morse.Strip.Foundations.GradientLike

open Set Filter

namespace DifferentialGeometry.Topology

open scoped _root_.Manifold ContDiff _root_.Topology

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

def isCrossingField (I : ModelWithCorners ℝ (Fin n → ℝ) H) [IsManifold I ∞ M] (f : M → ℝ)
    (a' b' : ℝ) (V' : (x : M) → TangentSpace I x) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ (fun x => (⟨x, V' x⟩ : TangentBundle I M)) ∧
    IsCompact (tsupport V') ∧
    ∃ η₀ : ℝ, 0 < η₀ ∧ 2 * η₀ < b' - a' ∧
      (∀ x, f x ∈ Icc a' (a' + η₀) ∪ Icc (b' - η₀) b' → dfV I f V' x = -1) ∧
      ∀ x, f x ∈ Icc a' b' → ∀ γ : ℝ → M, γ 0 = x → IsMIntegralCurve γ V' →
        ∃ t, 0 ≤ t ∧ f (γ t) ≤ a'

end DifferentialGeometry.Topology
