module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.AdapterGood
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessMonotone
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Filter.AtTopBot.Basic
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped NNReal Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn (SpatialCanonicalWitness ThreeSpaceModel)

universe u

namespace ObservedHistory

theorem exists_witness_monoEps {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel M}
    {eps eps' C1 C2 : ℝ} {x : M} (heps : eps ≤ eps') (hsmall : eps' < 1 / 11)
    (h : ∃ W : SpatialCanonicalWitness g eps C1 C2 x, W.capTubeHasNeckChart eps) :
    ∃ W : SpatialCanonicalWitness g eps' C1 C2 x, W.capTubeHasNeckChart eps' :=
  let ⟨W, hW⟩ := h
  ⟨W.monoEps heps hsmall, hW.mono_eps heps hsmall heps hsmall⟩

theorem hasSpatialCanonicalTimeControl_mono_all {H : ObservedHistory.{u}}
    {eps eps' C1 C2 C1' C2' : ℝ} {Ctime Ctime' : ℝ≥0} (heps : eps ≤ eps')
    (hsmall : eps' < 1 / 11) (hC1 : C1 ≤ C1') (hC2 : C2 ≤ C2') (hCtime : Ctime ≤ Ctime')
    {v : Icc (0 : ℝ) H.horizon} {z : (H.stageAt v).Carrier}
    (h : H.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z) :
    H.HasSpatialCanonicalTimeControl eps' C1' C2' Ctime' v z :=
  hasSpatialCanonicalTimeControl_mono hC1 hC2 hCtime
    ⟨exists_witness_monoEps heps hsmall h.1, h.2⟩

theorem hasSpatialCanonicalTimeControl_monoEps {H : ObservedHistory.{u}}
    {eps eps' C1 C2 : ℝ} {Ctime : ℝ≥0} (heps : eps ≤ eps') (hsmall : eps' < 1 / 11)
    {v : Icc (0 : ℝ) H.horizon} {z : (H.stageAt v).Carrier}
    (h : H.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z) :
    H.HasSpatialCanonicalTimeControl eps' C1 C2 Ctime v z :=
  hasSpatialCanonicalTimeControl_mono_all heps hsmall le_rfl le_rfl le_rfl h

theorem false_of_not_good_of_eventually_good_decoupled {ηout εsel C C1' C2' : ℝ}
    {Ctime' : ℝ≥0} (hη : ηout ≤ εsel) (hsmall : εsel < 1 / 11) (hC1 : C ≤ C1') (hC2 : C ≤ C2')
    (hCt : C.toNNReal ≤ Ctime') (H : ℕ → ObservedHistory.{u})
    (t : ∀ n, Icc (0 : ℝ) (H n).horizon) (y : ∀ n, ((H n).stageAt (t n)).Carrier)
    (hbad : ∀ n, ¬ (H n).HasSpatialCanonicalTimeControl εsel C1' C2' Ctime' (t n) (y n))
    (hgood : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᶠ i in atTop,
      (H (ψ i)).HasSpatialCanonicalTimeControl ηout C C C.toNNReal (t (ψ i)) (y (ψ i))) :
    False := by
  obtain ⟨ψ, -, hev⟩ := hgood
  obtain ⟨i, hi⟩ := hev.exists
  exact hbad (ψ i) (hasSpatialCanonicalTimeControl_mono_all hη hsmall hC1 hC2 hCt hi)

theorem goodConstants_accommodate {C : ℝ} (hC : 1 ≤ C) (C1 C2 : ℝ) (Ctime : ℝ≥0)
    {ηout εsel : ℝ} (hη : ηout ≤ εsel) (hsmall : εsel < 1 / 11) :
    C1 ≤ max C1 C ∧ C2 ≤ max C2 C ∧ Ctime ≤ max Ctime C.toNNReal ∧
    C ≤ max C1 C ∧ C ≤ max C2 C ∧ C.toNNReal ≤ max Ctime C.toNNReal ∧
    1 ≤ max C1 C ∧ 1 ≤ max C2 C ∧
    (∀ (H : ObservedHistory.{u}) (v : Icc (0 : ℝ) H.horizon) (z : (H.stageAt v).Carrier),
      H.HasSpatialCanonicalTimeControl εsel C1 C2 Ctime v z →
      H.HasSpatialCanonicalTimeControl εsel (max C1 C) (max C2 C) (max Ctime C.toNNReal) v z) ∧
    (∀ (H : ℕ → ObservedHistory.{u}) (t : ∀ n, Icc (0 : ℝ) (H n).horizon)
      (y : ∀ n, ((H n).stageAt (t n)).Carrier),
      (∀ n, ¬ (H n).HasSpatialCanonicalTimeControl εsel (max C1 C) (max C2 C)
        (max Ctime C.toNNReal) (t n) (y n)) →
      (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᶠ i in atTop,
        (H (ψ i)).HasSpatialCanonicalTimeControl ηout C C C.toNNReal (t (ψ i)) (y (ψ i))) →
      False) :=
  ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_right _ _, le_max_right _ _,
    le_max_right _ _, hC.trans (le_max_right _ _), hC.trans (le_max_right _ _),
    fun _ _ _ h => hasSpatialCanonicalTimeControl_mono_all (le_refl εsel) hsmall
      (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) h,
    fun H t y hbad hgood => false_of_not_good_of_eventually_good_decoupled hη hsmall
      (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) H t y hbad hgood⟩

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
