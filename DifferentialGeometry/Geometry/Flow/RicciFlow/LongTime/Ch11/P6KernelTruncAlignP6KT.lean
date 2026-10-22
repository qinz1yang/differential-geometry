import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6KernelBodyTruncP6KT
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6KernelPropsTruncP6KT2

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory

open DifferentialGeometry.RicciFlow.LongTime (epsW_CXOU2 epsW_CXOU2_pos p6CoarseC_C11GT6)

theorem notKKernelT_P6KT2_of_expT_P6KT (h : NotKKernelExpT_P6KT.{u}) : NotKKernelT_P6KT2.{u} :=
  ⟨epsW_CXOU2.{u}, epsW_CXOU2_pos.{u}, fun ε hε hs hW hX hN hc =>
    ⟨p6CoarseC_C11GT6.{u} ε, DifferentialGeometry.RicciFlow.LongTime.one_le_p6CoarseC_C11GT6.{u} ε,
      h ε hε hs hW hX hN hc⟩⟩

theorem finalKernelT_P6KT2_of_expT_P6KT (h : FinalKernelExpT_P6KT.{u}) : FinalKernelT_P6KT2.{u} :=
  ⟨epsW_CXOU2.{u}, epsW_CXOU2_pos.{u}, fun ε hε hs hW hX hN hc =>
    ⟨p6CoarseC_C11GT6.{u} ε, DifferentialGeometry.RicciFlow.LongTime.one_le_p6CoarseC_C11GT6.{u} ε,
      h ε hε hs hW hX hN hc⟩⟩

theorem notKBodyT_mono_P6KT {ε C C' : ℝ} (hCC : C' ≤ C)
    (h : NotKBodyT_P6KT.{u} ε C') : NotKBodyT_P6KT.{u} ε C := by
  unfold NotKBodyT_P6KT at h ⊢
  intro C1' C2' Ctime' h1 h2 h3
  exact h (hCC.trans h1) (hCC.trans h2) ((Real.toNNReal_le_toNNReal hCC).trans h3)

theorem finalBodyT_mono_P6KT {ε C C' : ℝ} (hCC : C' ≤ C)
    (h : FinalBodyT_P6KT.{u} ε C') : FinalBodyT_P6KT.{u} ε C := by
  unfold FinalBodyT_P6KT at h ⊢
  intro C1' C2' Ctime' h1 h2 h3
  exact h (hCC.trans h1) (hCC.trans h2) ((Real.toNNReal_le_toNNReal hCC).trans h3)

theorem notKKernelExpT_of_le_P6KT
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 11 → ε ≤ epsW_CXOU2.{u} →
      ε ≤ crossingWindowNeckAccuracy.{u} → ε ≤ crossingNeckAccuracy.{u} → ε ≤ coneAccuracy →
      ∃ C : ℝ, C ≤ p6CoarseC_C11GT6.{u} ε ∧ NotKBodyT_P6KT.{u} ε C) :
    NotKKernelExpT_P6KT.{u} := by
  intro ε hε hs hW hX hN hc
  obtain ⟨C, hC, hB⟩ := h ε hε hs hW hX hN hc
  exact notKBodyT_mono_P6KT hC hB

theorem finalKernelExpT_of_le_P6KT
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 11 → ε ≤ epsW_CXOU2.{u} →
      ε ≤ crossingWindowNeckAccuracy.{u} → ε ≤ crossingNeckAccuracy.{u} → ε ≤ coneAccuracy →
      ∃ C : ℝ, C ≤ p6CoarseC_C11GT6.{u} ε ∧ FinalBodyT_P6KT.{u} ε C) :
    FinalKernelExpT_P6KT.{u} := by
  intro ε hε hs hW hX hN hc
  obtain ⟨C, hC, hB⟩ := h ε hε hs hW hX hN hc
  exact finalBodyT_mono_P6KT hC hB

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
