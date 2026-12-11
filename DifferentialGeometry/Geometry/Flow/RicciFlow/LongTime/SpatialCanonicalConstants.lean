module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalTimeControlPointSelection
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

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped NNReal Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)
open DifferentialGeometry.Topology.ThreeManifold.CapCore (ThreeSpaceModel)

universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem hasSpatialCanonicalTimeControl_mono {H : ObservedHistory.{u}} {eps C1 C2 C1' C2' : ℝ}
    {Ctime Ctime' : ℝ≥0} (hC1 : C1 ≤ C1') (hC2 : C2 ≤ C2') (hCtime : Ctime ≤ Ctime')
    {v : Icc (0 : ℝ) H.horizon} {z : (H.stageAt v).Carrier}
    (h : H.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z) :
    H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z := by
  obtain ⟨⟨W, hW⟩, ht⟩ := h
  refine ⟨⟨W.enlargeConstants hC1 hC2, hW.enlarge_constants hC1 hC2⟩, fun hage htop => ?_⟩
  exact (ht hage htop).trans
    (mul_le_mul_of_nonneg_right (show (Ctime : ℝ) ≤ Ctime' from hCtime) (sq_nonneg _))

theorem false_of_not_good_of_eventually_good {eps C C1' C2' : ℝ} {Ctime' : ℝ≥0}
    (hC1 : C ≤ C1') (hC2 : C ≤ C2') (hCt : C.toNNReal ≤ Ctime')
    (H : ℕ → ObservedHistory.{u}) (t : ∀ n, Icc (0 : ℝ) (H n).horizon)
    (y : ∀ n, ((H n).stageAt (t n)).Carrier)
    (hbad : ∀ n, ¬ (H n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' (t n) (y n))
    (hgood : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᶠ i in atTop,
      (H (ψ i)).HasSpatialCanonicalTimeControl eps C C C.toNNReal (t (ψ i)) (y (ψ i))) :
    False := by
  obtain ⟨ψ, -, hev⟩ := hgood
  obtain ⟨i, hi⟩ := hev.exists
  exact hbad (ψ i) (hasSpatialCanonicalTimeControl_mono hC1 hC2 hCt hi)

theorem exists_witness_monoEps {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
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



end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
