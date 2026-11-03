module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalTimeControlPointSelection

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped NNReal Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory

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

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
