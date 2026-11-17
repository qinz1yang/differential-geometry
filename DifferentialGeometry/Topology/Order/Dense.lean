module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Set Filter
open scoped Topology

namespace DifferentialGeometry

theorem exists_dense_ancient_time_seq :
    ∃ e : ℕ → ℝ, (∀ n : ℕ, e n ≤ 0) ∧
      ∀ t : ℝ, t ≤ 0 → ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, |t - e n| < δ := by
  classical
  let X := {t : ℝ // t ≤ 0}
  have hneX : Nonempty X := ⟨⟨0, le_rfl⟩⟩
  let eX : ℕ → X := TopologicalSpace.denseSeq X
  have hdenseX : DenseRange eX := TopologicalSpace.denseRange_denseSeq X
  refine ⟨fun n => (eX n).1, fun n => (eX n).2, ?_⟩
  intro t ht δ hδ
  let tx : X := ⟨t, ht⟩
  obtain ⟨n, hn⟩ := hdenseX.exists_dist_lt tx hδ
  refine ⟨n, ?_⟩
  simpa [tx, eX, X, Subtype.dist_eq, Real.dist_eq] using hn

end DifferentialGeometry
