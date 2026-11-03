module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorDomain

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

universe u

theorem isOpen_traceTube (H : ObservedHistory.{u}) (first j : Fin (H.eventCount + 1))
    {U : Set (H.stage first).Carrier} (hU : IsOpen U) :
    IsOpen {x : (H.stage j).Carrier |
      ∃ (hf : first ≤ j) (A : BackwardPointTrace H first j hf x), A.point first le_rfl hf ∈ U} := by
  by_cases hf : first ≤ j
  · have hset : {x : (H.stage j).Carrier |
        ∃ (hf : first ≤ j) (A : BackwardPointTrace H first j hf x), A.point first le_rfl hf ∈ U} =
        Subtype.val '' ((H.backwardSurvivorMap first j hf first le_rfl hf) ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨hf', A, hA⟩
        refine ⟨⟨x, ⟨A⟩⟩, ?_, rfl⟩
        change H.backwardSurvivorMap first j hf first le_rfl hf ⟨x, ⟨A⟩⟩ ∈ U
        rw [H.backwardSurvivorMap_eq_point first j hf first le_rfl hf ⟨x, ⟨A⟩⟩ A]
        exact hA
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hf, Classical.choice z.property, hz⟩
    rw [hset]
    exact (H.backwardSurvivorDomain first j hf).isOpen.isOpenMap_subtype_val _
      (hU.preimage
        (H.backwardSurvivorMap_isSmoothEmbedding first j hf first le_rfl hf).contMDiff.continuous)
  · have hset : {x : (H.stage j).Carrier |
        ∃ (hf : first ≤ j) (A : BackwardPointTrace H first j hf x), A.point first le_rfl hf ∈ U} =
        ∅ := by
      ext x
      exact ⟨fun ⟨hf', _⟩ => (hf hf').elim, fun h => h.elim⟩
    rw [hset]
    exact isOpen_empty

theorem tube_of_tracewise (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1))
    {U : Set (H.stage first).Carrier} (hU : IsOpen U) :
    let W : ∀ j : Fin (H.eventCount + 1), Set (H.stage j).Carrier := fun j =>
      {x | ∃ (hf : first ≤ j) (A : BackwardPointTrace H first j hf x), A.point first le_rfl hf ∈ U}
    (∀ j, IsOpen (W j)) ∧
    (∀ (j : Fin (H.eventCount + 1)) (hf : first ≤ j), j ≤ last →
      ∀ (x : (H.stage j).Carrier) (A : BackwardPointTrace H first j hf x),
        A.point first le_rfl hf ∈ U → x ∈ W j) ∧
    (∀ (j : Fin (H.eventCount + 1)) (x : (H.stage j).Carrier), x ∈ W j →
      ∃ (hf : first ≤ j) (A : BackwardPointTrace H first j hf x), A.point first le_rfl hf ∈ U) :=
  ⟨fun j => isOpen_traceTube H first j hU,
    fun _ hf _ _ A hA => ⟨hf, A, hA⟩, fun _ _ hx => hx⟩

theorem dt_on_traceTube_of_tracewise (H : ObservedHistory.{u})
    (first last : Fin (H.eventCount + 1)) {U : Set (H.stage first).Carrier} {q₀ : ℝ} {C : ℝ≥0}
    (hDt : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, j.succ ≤ last →
      ∀ (x : (H.stage j.castSucc).Carrier) (A : BackwardPointTrace H first j.castSucc hf x),
        A.point first le_rfl hf ∈ U →
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q₀ < (H.event j).incoming.flow.scalar t x →
        |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
          C * (H.event j).incoming.flow.scalar t x ^ 2) :
    ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      ∀ x : (H.stage j.castSucc).Carrier,
        x ∈ {x : (H.stage j.castSucc).Carrier | ∃ (hf : first ≤ j.castSucc)
          (A : BackwardPointTrace H first j.castSucc hf x), A.point first le_rfl hf ∈ U} →
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q₀ < (H.event j).incoming.flow.scalar t x →
        |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
          C * (H.event j).incoming.flow.scalar t x ^ 2 := by
  intro j _ hl x hx
  obtain ⟨hf, A, hA⟩ := hx
  exact hDt j hf hl x A hA

end DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory
