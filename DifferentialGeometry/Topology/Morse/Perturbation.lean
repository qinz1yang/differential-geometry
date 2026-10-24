import DifferentialGeometry.Analysis.Calculus.Sard
import DifferentialGeometry.Topology.Morse.CriticalPoints
import DifferentialGeometry.Topology.Morse.Generic

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Morse

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem dense_linear_perturbations_isNondegenerateCriticalPointAt
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Dense {a : E →L[ℝ] ℝ | ∀ x : E,
      IsCriticalPointAt 𝓘(ℝ, E) (fun z => f z - a z) x →
        IsNondegenerateCriticalPointAt 𝓘(ℝ, E) (fun z => f z - a z) x} := by
  simpa using dense_forall_isNondegenerateCriticalPointAt_sub (U := univ) isOpen_univ
    hf.contDiffOn

theorem exists_small_linear_perturbation_isNondegenerateCriticalPointAt
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : E →L[ℝ] ℝ, ‖a‖ < ε ∧ ∀ x : E,
      IsCriticalPointAt 𝓘(ℝ, E) (fun z => f z - a z) x →
        IsNondegenerateCriticalPointAt 𝓘(ℝ, E) (fun z => f z - a z) x := by
  obtain ⟨a, ha, hgood⟩ :=
    exists_norm_lt_forall_isNondegenerateCriticalPointAt_sub (U := univ) isOpen_univ
      hf.contDiffOn hε
  exact ⟨a, ha, by simpa using hgood⟩

end DifferentialGeometry.Topology.Morse
