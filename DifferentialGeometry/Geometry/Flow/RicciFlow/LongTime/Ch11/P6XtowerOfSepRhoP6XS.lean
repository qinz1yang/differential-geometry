import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6NRPrimeTowerC11SP
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.TimeDerivativeC12X

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem xclauses_of_supply_sep_P6XS {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q params : CutoffParameters) (C : ℝ≥0)
    (hTD : TimeDerivativeSupply_C11E F q.neckRadius C) (hanti : AntitoneOn q.neckRadius (Ici 0))
    (records : ∀ n, ∀ e : Fin (F.tower.history n).eventCount,
      GeometricCutoffRecord (F.tower.history n).toHistory e params)
    (Cbirth Rmod : ℝ) (n : ℕ) (t : ℝ) (e₁ e₂ : Fin (F.tower.history n).eventCount)
    (b : ((F.tower.history n).toHistory.event e₁).RetainedBoundaryIndex)
    (he₂t : (F.tower.history n).time e₂.succ ≤ t)
    (hsep : (q.neckRadius t ^ 2)⁻¹ ≤ Cbirth * ((records n e₁).static b).neck.scale) :
    let H := (F.tower.history n).toHistory
      ∃ W : ∀ i : Fin (H.eventCount + 1), Set (H.stage i).Carrier, (∀ i, IsOpen (W i)) ∧
        (∀ (i : Fin (H.eventCount + 1)) (hf : e₁.succ ≤ i), i ≤ e₂.castSucc →
          ∀ (x' : (H.stage i).Carrier) (A' : BackwardPointTrace H e₁.succ i hf x'),
            A'.point e₁.succ le_rfl hf ∈
              ((records n e₁).static b).window '' {z | ‖z.val‖ < Rmod + 1} →
              x' ∈ W i) ∧
        (∀ i : Fin H.eventCount, e₁.succ ≤ i.castSucc → i.succ ≤ e₂.castSucc →
          ∀ x' : (H.stage i.castSucc).Carrier, x' ∈ W i.castSucc →
          ∀ τ ∈ Ioo (H.time i.castSucc) (H.time i.succ),
            Cbirth * ((records n e₁).static b).neck.scale < (H.event i).incoming.flow.scalar τ x' →
            |derivWithin (fun v => (H.event i).incoming.flow.scalar v x') (Iic τ) τ| ≤
              C * (H.event i).incoming.flow.scalar τ x' ^ 2) ∧
        (∀ x' : (H.stage e₂.castSucc).Carrier, x' ∈ W e₂.castSucc →
          ∀ τ ∈ Ioo (H.time e₂.castSucc) (H.time e₂.succ),
          Cbirth * ((records n e₁).static b).neck.scale < (H.event e₂).incoming.flow.scalar τ x' →
          |derivWithin (fun v => (H.event e₂).incoming.flow.scalar v x') (Iic τ) τ| ≤
            C * (H.event e₂).incoming.flow.scalar τ x' ^ 2) := by
  intro H
  have hthr : ∀ τ : ℝ, 0 ≤ τ → τ ≤ t →
      (q.neckRadius τ ^ 2)⁻¹ ≤ Cbirth * ((records n e₁).static b).neck.scale := by
    intro τ h0 hτt
    have ht0 : 0 ≤ t := h0.trans hτt
    have hpos : 0 < q.neckRadius t := q.neckRadius_pos t ht0
    have hle : q.neckRadius t ≤ q.neckRadius τ :=
      hanti (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr ht0) hτt
    exact (inv_anti₀ (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le hle 2)).trans hsep
  have htime0 : ∀ j : Fin ((F.tower.history n).eventCount + 1), 0 ≤ (F.tower.history n).time j :=
    fun j => H.time_nonneg j
  refine ⟨fun _ => univ, fun _ => isOpen_univ, fun _ _ _ _ _ _ => mem_univ _, ?_, ?_⟩
  · intro i _ hi2 x' _ τ hτ hR
    have hτt : τ ≤ t := by
      have h1 : (F.tower.history n).time i.succ ≤ (F.tower.history n).time e₂.castSucc :=
        (F.tower.history n).time_strictMono.monotone hi2
      have h2 : (F.tower.history n).time e₂.castSucc ≤ (F.tower.history n).time e₂.succ :=
        (F.tower.history n).time_strictMono.monotone Fin.castSucc_lt_succ.le
      linarith [hτ.2]
    exact hTD.1 n i x' τ hτ (lt_of_le_of_lt (hthr τ ((htime0 _).trans hτ.1.le) hτt) hR)
  · intro x' _ τ hτ hR
    exact hTD.1 n e₂ x' τ hτ
      (lt_of_le_of_lt (hthr τ ((htime0 _).trans hτ.1.le) (hτ.2.le.trans he₂t)) hR)

end DifferentialGeometry.RicciFlow.LongTime
