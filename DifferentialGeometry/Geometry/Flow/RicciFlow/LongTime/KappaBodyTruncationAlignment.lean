module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.KappaBodyTruncation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.KernelTruncation

public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.LongTime (epsW epsW_pos p6CoarseC)

theorem exists_uniform_constants_of_coarse_body_exclusion (h : NotKKernelExpT.{u}) : NotKKernelT.{u} :=
  ⟨LongTime.epsW.{u}, LongTime.epsW_pos.{u}, fun ε hε hs hW hX hN hc =>
    ⟨LongTime.p6CoarseC.{u} ε, DifferentialGeometry.RicciFlow.LongTime.one_le_p6CoarseC.{u} ε,
      h ε hε hs hW hX hN hc⟩⟩

theorem exists_uniform_constants_of_last_slab_body_exclusion (h : KernelExpT.{u}) : KernelT.{u} :=
  ⟨LongTime.epsW.{u}, LongTime.epsW_pos.{u}, fun ε hε hs hW hX hN hc =>
    ⟨LongTime.p6CoarseC.{u} ε, DifferentialGeometry.RicciFlow.LongTime.one_le_p6CoarseC.{u} ε,
      h ε hε hs hW hX hN hc⟩⟩

theorem notKBodyT_mono {ε C C' : ℝ} (hCC : C' ≤ C)
    (h : NotKBodyT.{u} ε C') : NotKBodyT.{u} ε C := by
  unfold NotKBodyT at h ⊢
  intro C1' C2' Ctime' h1 h2 h3
  exact h (hCC.trans h1) (hCC.trans h2) ((Real.toNNReal_le_toNNReal hCC).trans h3)

theorem finalBodyT_mono {ε C C' : ℝ} (hCC : C' ≤ C)
    (h : BodyT.{u} ε C') : BodyT.{u} ε C := by
  unfold BodyT at h ⊢
  intro C1' C2' Ctime' h1 h2 h3
  exact h (hCC.trans h1) (hCC.trans h2) ((Real.toNNReal_le_toNNReal hCC).trans h3)

theorem notKKernelExpT_of_le
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 11 → ε ≤ LongTime.epsW.{u} →
      ε ≤ Surgery.Topology.crossingWindowNeckAccuracy.{u} → ε ≤ Surgery.Topology.crossingNeckAccuracy.{u} → ε ≤ Surgery.Topology.coneAccuracy →
      ∃ C : ℝ, C ≤ LongTime.p6CoarseC.{u} ε ∧ NotKBodyT.{u} ε C) :
    NotKKernelExpT.{u} := by
  intro ε hε hs hW hX hN hc
  obtain ⟨C, hC, hB⟩ := h ε hε hs hW hX hN hc
  exact notKBodyT_mono hC hB

theorem finalKernelExpT_of_le
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 11 → ε ≤ LongTime.epsW.{u} →
      ε ≤ Surgery.Topology.crossingWindowNeckAccuracy.{u} → ε ≤ Surgery.Topology.crossingNeckAccuracy.{u} → ε ≤ Surgery.Topology.coneAccuracy →
      ∃ C : ℝ, C ≤ LongTime.p6CoarseC.{u} ε ∧ BodyT.{u} ε C) :
    KernelExpT.{u} := by
  intro ε hε hs hW hX hN hc
  obtain ⟨C, hC, hB⟩ := h ε hε hs hW hX hN hc
  exact finalBodyT_mono hC hB



end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
