module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Covering.Basic

@[expose] public section

noncomputable section

open scoped Manifold ContDiff
open Function

namespace IsometryEquiv

variable {E F V W H H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ V H} {J : ModelWithCorners ℝ W H'}
  {X Y M N : Type*}
  [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace M] [TopologicalSpace N]
  [PseudoEMetricSpace M] [PseudoEMetricSpace N]
  [ChartedSpace E X] [ChartedSpace F Y]
  [ChartedSpace H M] [ChartedSpace H' N]
  {n : ℕ∞ω}

theorem contMDiff_of_covering
    (q : X → M) (p : Y → N)
    (_hq : IsCoveringMap q) (_hp : IsCoveringMap p)
    (hqs : Surjective q)
    (hqd : IsLocalDiffeomorph 𝓘(ℝ, E) I n q)
    (hpd : ContMDiff 𝓘(ℝ, F) J n p)
    (a : M ≃ᵢ N) (f : X → Y)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) n f)
    (hfp : ∀ x, p (f x) = a (q x)) :
    ContMDiff I J n a := by
  intro x
  obtain ⟨x₀, rfl⟩ := hqs x
  let hlocal := hqd x₀
  have hcomp : ContMDiffAt I J n
      (fun y : M => p (f (hlocal.localInverse y))) (q x₀) :=
    (hpd.comp hf).contMDiffAt.comp (q x₀) hlocal.contMDiffAt_localInverse
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hlocal.localInverse_eventuallyEq_right] with y hy
  rw [hfp]
  exact congrArg a hy.symm

end IsometryEquiv
