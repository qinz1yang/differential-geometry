module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalToleranceMonotone
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false
open scoped ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] {D : Analysis.TimeInterval.RealTimeInterval}
  {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
  {eps C1 C2 alpha : ℝ} {x : M} {t : ℝ}

def CanonicalWitness.capTubeHasNeckChart
    (K : CanonicalWitness S D eps C1 C2 x t) (alpha : ℝ) : Prop :=
  ∀ (cap : LocalCap S D eps x t K.domain.carrier)
    (depth : ∀ y ∈ cap.tube,
      10000 / Real.sqrt (S.scalar t x) ≤ DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) x y),
    K.alternative = CanonicalAlternative.cap cap depth →
      ∃ (v : M) (nk : StrongNeck S D alpha v t), ∀ z, cap.tubeMap z = nk.map z

theorem CanonicalWitness.capTubeHasNeckChart.enlarge_constants
    {K : CanonicalWitness S D eps C1 C2 x t}
    (h : K.capTubeHasNeckChart alpha) {C1' C2' : ℝ}
    (hC1 : C1 ≤ C1') (hC2 : C2 ≤ C2') :
    (K.enlargeConstants hC1 hC2).capTubeHasNeckChart alpha := by
  intro cap depth heq
  change K.alternative.monoConstant
    (zero_lt_one.trans_le K.one_le_comparison_constant) hC2 K.Q_pos.le =
      CanonicalAlternative.cap cap depth at heq
  cases halt : K.alternative with
  | neck data =>
    rw [halt] at heq
    cases heq
  | cap data deep =>
    rw [halt] at heq
    change CanonicalAlternative.cap data deep = CanonicalAlternative.cap cap depth at heq
    cases heq
    exact h _ _ halt
  | positive whole data sec =>
    rw [halt] at heq
    cases heq
  | round whole data =>
    rw [halt] at heq
    cases heq

theorem CanonicalWitness.capTubeHasNeckChart.mono_eps
    {K : CanonicalWitness S D eps C1 C2 x t}
    (h : K.capTubeHasNeckChart alpha) {eps' : ℝ}
    (heps : eps ≤ eps') (hsmall : eps' < 1 / 11) :
    (K.monoEps heps hsmall).capTubeHasNeckChart alpha := by
  intro cap depth heq
  change K.alternative.monoEps K.eps_pos heps hsmall =
    CanonicalAlternative.cap cap depth at heq
  cases halt : K.alternative with
  | neck data =>
    rw [halt] at heq
    cases heq
  | cap data deep =>
    rw [halt] at heq
    change CanonicalAlternative.cap (data.monoEps heps hsmall) deep =
      CanonicalAlternative.cap cap depth at heq
    cases heq
    exact h _ _ halt
  | positive whole data sec =>
    rw [halt] at heq
    cases heq
  | round whole data =>
    rw [halt] at heq
    cases heq

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
