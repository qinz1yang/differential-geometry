import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6AncientWitnessDecoupledP6P
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Local.AdapterGood_P6L
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessMonotone

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped NNReal Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn (SpatialCanonicalWitness I3)

universe u

namespace ObservedHistory

theorem exists_witness_monoEps_P6P {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I3 M}
    {eps eps' C1 C2 : ℝ} {x : M} (heps : eps ≤ eps') (hsmall : eps' < 1 / 11)
    (h : ∃ W : SpatialCanonicalWitness g eps C1 C2 x, W.capTubeHasNeckChart eps) :
    ∃ W : SpatialCanonicalWitness g eps' C1 C2 x, W.capTubeHasNeckChart eps' :=
  let ⟨W, hW⟩ := h
  ⟨W.monoEps heps hsmall, hW.mono_eps heps hsmall heps hsmall⟩

theorem hasSpatialCanonicalTimeControl_monoEps_P6P {H : ObservedHistory.{u}}
    {eps eps' C1 C2 : ℝ} {Ctime : ℝ≥0} (heps : eps ≤ eps') (hsmall : eps' < 1 / 11)
    {v : Icc (0 : ℝ) H.horizon} {z : (H.stageAt v).Carrier}
    (h : H.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z) :
    H.HasSpatialCanonicalTimeControl eps' C1 C2 Ctime v z := by
  obtain ⟨hw, ht⟩ := h
  exact ⟨exists_witness_monoEps_P6P heps hsmall hw, ht⟩

theorem hasSpatialCanonicalTimeControl_mono_all_P6P {H : ObservedHistory.{u}}
    {eps eps' C1 C2 C1' C2' : ℝ} {Ctime Ctime' : ℝ≥0} (heps : eps ≤ eps')
    (hsmall : eps' < 1 / 11) (hC1 : C1 ≤ C1') (hC2 : C2 ≤ C2') (hCtime : Ctime ≤ Ctime')
    {v : Icc (0 : ℝ) H.horizon} {z : (H.stageAt v).Carrier}
    (h : H.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z) :
    H.HasSpatialCanonicalTimeControl eps' C1' C2' Ctime' v z :=
  hasSpatialCanonicalTimeControl_mono_P6L hC1 hC2 hCtime
    (hasSpatialCanonicalTimeControl_monoEps_P6P heps hsmall h)

theorem false_of_not_good_of_eventually_good_decoupled_P6P {ηout εsel C C1' C2' : ℝ}
    {Ctime' : ℝ≥0} (hη : ηout ≤ εsel) (hsmall : εsel < 1 / 11) (hC1 : C ≤ C1') (hC2 : C ≤ C2')
    (hCt : C.toNNReal ≤ Ctime') (H : ℕ → ObservedHistory.{u})
    (t : ∀ n, Icc (0 : ℝ) (H n).horizon) (y : ∀ n, ((H n).stageAt (t n)).Carrier)
    (hbad : ∀ n, ¬ (H n).HasSpatialCanonicalTimeControl εsel C1' C2' Ctime' (t n) (y n))
    (hgood : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᶠ i in atTop,
      (H (ψ i)).HasSpatialCanonicalTimeControl ηout C C C.toNNReal (t (ψ i)) (y (ψ i))) :
    False := by
  obtain ⟨ψ, -, hev⟩ := hgood
  obtain ⟨i, hi⟩ := hev.exists
  exact hbad (ψ i) (hasSpatialCanonicalTimeControl_mono_all_P6P hη hsmall hC1 hC2 hCt hi)

theorem goodConstants_accommodate_P6P {C : ℝ} (hC : 1 ≤ C) (C1 C2 : ℝ) (Ctime : ℝ≥0)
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
    fun _ _ _ h => hasSpatialCanonicalTimeControl_mono_P6L (le_max_left _ _) (le_max_left _ _)
      (le_max_left _ _) h,
    fun H t y hbad hgood => false_of_not_good_of_eventually_good_decoupled_P6P hη hsmall
      (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) H t y hbad hgood⟩

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
