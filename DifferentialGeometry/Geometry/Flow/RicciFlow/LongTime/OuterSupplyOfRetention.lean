module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileDefs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.GapTopFwd
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OfNarrowTuple
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.BlockStepDefs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.RecordsCoarsen
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongUniformSupplies
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SurgerySupplies

public section

open DifferentialGeometry.CheegerGromovCompactness

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

open DifferentialGeometry.RicciFlow.Surgery.Topology

theorem historyCanonicalSupply_congr {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ ρ' : ℝ → ℝ} {ε C1 C2 : ℝ}
    (h : HistoryCanonicalSupply F ρ ε C1 C2) (hρ : ∀ t : ℝ, 0 ≤ t → ρ t = ρ' t) :
    HistoryCanonicalSupply F ρ' ε C1 C2 := by
  intro n t x hx
  rw [← hρ (t : ℝ) t.2.1] at hx
  exact h n t x hx

theorem timeDerivativeSupply_congr_mono {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ ρ' : ℝ → ℝ} {C C' : ℝ≥0}
    (h : TimeDerivativeSupply F ρ C) (hρ : ∀ t : ℝ, 0 ≤ t → ρ t = ρ' t) (hC : C ≤ C') :
    TimeDerivativeSupply F ρ' C' := by
  obtain ⟨h1, h2⟩ := h
  have hc : (C : ℝ) ≤ C' := NNReal.coe_le_coe.2 hC
  refine ⟨fun n j y t ht hy => ?_, fun n hh y t ht hy => ?_⟩
  · have ht0 : 0 ≤ t :=
      ((F.tower.history n).toHistory.time_nonneg j.castSucc).trans ht.1.le
    rw [← hρ t ht0] at hy
    exact (h1 n j y t ht hy).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  · have ht0 : 0 ≤ t :=
      ((F.tower.history n).toHistory.time_nonneg (Fin.last _)).trans ht.1.le
    rw [← hρ t ht0] at hy
    exact (h2 n hh y t ht hy).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

theorem outerSupply_of_scrsPlus {pB : CutoffParameters}
    {Γ : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric}
    {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    {T : BlockTower pB Γ P g Cdist cMax Dstar εReserve}
    (hS : SameConstructionRetentionSupplyPlus T)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (hF : F.tower = T.toChain.tower)
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
      q.neckRadius t = (chainDiagonal T.toChain).neckRadius t)
    {C1 C2 : ℝ} {Ctime : ℝ≥0} (hC1 : max Γ.C1s Γ.Cbirth ≤ C1)
    (hC2 : max Γ.C2s (max Γ.Cbirth (Γ.Cgrad : ℝ)) ≤ C2) (hCt : Γ.Ctime ≤ Ctime) :
    AntitoneOn q.neckRadius (Ici 0) ∧
      HistoryCanonicalSupply F q.neckRadius Γ.epsilon C1 C2 ∧
      TimeDerivativeSupply F q.neckRadius Ctime := by
  obtain ⟨F₀, q₀, κ, records, h1, -, -, h4, -, h6, h7, -, -, -⟩ := hS
  obtain rfl : F₀ = F := rawSurgery_ext (h1.1.trans hF.symm)
  have hnr : ∀ t : ℝ, 0 ≤ t → q₀.neckRadius t = q.neckRadius t := fun t ht =>
    ((h1.2.1 t ht).2).trans (hq t ht).2.symm
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb hab
    rw [← hnr a ha, ← hnr b hb]
    exact h4.2.1 ha hb hab
  · exact historyCanonicalSupply_congr (historyCanonicalSupply_mono h6 hC1 hC2) hnr
  · exact timeDerivativeSupply_congr_mono h7 hnr hCt


end DifferentialGeometry.RicciFlow.LongTime
