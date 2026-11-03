module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BackgroundJetTransfer
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold ThreeSpaceModel ∞ P]
  [T2Space P] [SigmaCompactSpace P]
  {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M]

local instance LocalComparisonComposition.localComparisonComplete : CompleteSpace E := FiniteDimensional.complete ℝ E


private theorem backgroundJetSmallness_eq (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (order : ℕ) :
    DifferentialGeometry.Geometry.Metric.backgroundJetSmallness E order =
      backgroundJetSmallness E order := by
  simp only [DifferentialGeometry.Geometry.Metric.backgroundJetSmallness,
    DifferentialGeometry.Geometry.Metric.backgroundJetBudget,
    backgroundJetSmallness, backgroundJetBudget]

private theorem backgroundJetConstant_eq (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (order : ℕ) :
    DifferentialGeometry.Geometry.Metric.backgroundJetConstant E order =
      backgroundJetConstant E order := by
  simp only [DifferentialGeometry.Geometry.Metric.backgroundJetConstant,
    backgroundJetConstant]

theorem MetricComparisonOn.exists_trans_on_compact
    {h : ℝ → SmoothRiemannianMetric I N} {k : ℝ → SmoothRiemannianMetric ThreeSpaceModel P}
    {g : ℝ → SmoothRiemannianMetric ThreeSpaceModel M}
    (Phi : PartialDiffeomorph I ThreeSpaceModel N P ∞) (F : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel P M ∞)
    (U : TopologicalSpace.Opens N) {V : Set P} {times : Set ℝ}
    (hU : (U : Set N) ⊆ Phi.source) (hV : V ⊆ F.source) (hUV : MapsTo Phi U V)
    {order order' : ℕ} {alpha eps : ℝ}
    (C : MetricComparisonOn h k Phi U times order alpha)
    (C' : MetricComparisonOn k g F V times order' eps)
    (horder : order ≤ order') (heps : 0 ≤ eps) (halpha : 0 < alpha)
    (hsmall : alpha ≤ backgroundJetSmallness E order)
    (hC : ∀ b s, s ∈ times → UniqueDiffWithinAt ℝ times s → ∀ y ∈ U,
      ∀ v : Fin 2 → TangentSpace I y,
        DifferentiableWithinAt ℝ (fun a => C.jet b a y v) times s)
    (hC' : ∀ b s, s ∈ times → ∀ z ∈ Phi '' (U : Set N),
      ∀ v : Fin 2 → TangentSpace ThreeSpaceModel z,
        DifferentiableWithinAt ℝ (fun a => C'.jet b a z v) times s)
    {K : Set N} (hK : IsCompact K) (hKU : K ⊆ U) :
    Nonempty (MetricComparisonOn h g (fun y => F (Phi y)) K times order
      (alpha + backgroundJetConstant E order * ((order : ℝ) + 1) * eps)) := by
  have hsmall' : alpha ≤ DifferentialGeometry.Geometry.Metric.backgroundJetSmallness E order := by
    rw [backgroundJetSmallness_eq]
    exact hsmall
  obtain ⟨T⟩ := DifferentialGeometry.MetricComparisonOn.exists_trans_on_compact
    Phi F U hU hV hUV C C' horder heps halpha hsmall' hC hC' hK hKU
  exact ⟨by simpa only [backgroundJetConstant_eq] using T⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
