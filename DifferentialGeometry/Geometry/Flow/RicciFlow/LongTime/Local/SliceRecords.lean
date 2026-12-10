module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapWindows
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreHistoryPrefix.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff NNReal Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreHistory

variable (K : RetainedCoreHistory.{u})

def prefixLateRecords (k : Fin (K.eventCount + 1)) {p : CutoffParameters} {T₀ : ℝ}
    (records : ∀ i : Fin K.eventCount, T₀ ≤ K.time i.succ → GeometricCutoffRecord K.toHistory i p) :
    ∀ i : Fin (K.prefixAt k).eventCount, T₀ ≤ (K.prefixAt k).time i.succ →
      GeometricCutoffRecord (K.prefixAt k).toHistory i p :=
  fun i hi =>
    K.geometricCutoffRecordOfPrefix k (records (Fin.castLE (Nat.le_of_lt_succ k.isLt) i) hi)

theorem prefixLateRecords_static (k : Fin (K.eventCount + 1)) {p : CutoffParameters}
    {T₀ : ℝ}
    (records : ∀ i : Fin K.eventCount, T₀ ≤ K.time i.succ → GeometricCutoffRecord K.toHistory i p)
    (i : Fin (K.prefixAt k).eventCount) (hi : T₀ ≤ (K.prefixAt k).time i.succ) :
    (K.prefixLateRecords k records i hi).static =
      (records (Fin.castLE (Nat.le_of_lt_succ k.isLt) i) hi).static :=
  rfl

theorem prefixLateRecords_hcan (k : Fin (K.eventCount + 1)) {p : CutoffParameters} {T₀ : ℝ}
    (records : ∀ i : Fin K.eventCount, T₀ ≤ K.time i.succ → GeometricCutoffRecord K.toHistory i p)
    (hcan : ∀ i hi b, ((records i hi).static b).hasCanonicalWindow) :
    ∀ i hi b, ((K.prefixLateRecords k records i hi).static b).hasCanonicalWindow :=
  fun i hi b => hcan (Fin.castLE (Nat.le_of_lt_succ k.isLt) i) hi b

theorem not_capWindowPoint_prefix_of_late (k : Fin (K.eventCount + 1)) {p : CutoffParameters}
    {T₀ t Dcap θ : ℝ}
    (records : ∀ i : Fin K.eventCount, T₀ ≤ K.time i.succ → GeometricCutoffRecord K.toHistory i p)
    (y : (K.stage k).Carrier)
    (hnot : ¬ ∃ (j : Fin K.eventCount) (hT : T₀ ≤ K.time j.succ) (hl : j.succ ≤ k)
      (A : BackwardPointTrace K.toHistory j.succ k hl y)
      (b : (K.toHistory.event j).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
      A.point j.succ le_rfl hl = ((records j hT).static b).window x ∧ ‖x.val‖ < Dcap + 1 ∧
        t - K.time j.succ ≤ θ * (((records j hT).static b).neck.scale)⁻¹) :
    ¬ ∃ (j : Fin (K.prefixAt k).eventCount) (hT : T₀ ≤ (K.prefixAt k).time j.succ)
      (hl : j.succ ≤ Fin.last (K.prefixAt k).eventCount)
      (A : BackwardPointTrace (K.prefixAt k).toHistory j.succ
        (Fin.last (K.prefixAt k).eventCount) hl y)
      (b : ((K.prefixAt k).toHistory.event j).RetainedBoundaryIndex)
      (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
      A.point j.succ le_rfl hl = ((K.prefixLateRecords k records j hT).static b).window x ∧
        ‖x.val‖ < Dcap + 1 ∧
        t - (K.prefixAt k).time j.succ ≤
          θ * (((K.prefixLateRecords k records j hT).static b).neck.scale)⁻¹ := by
  rintro ⟨j, hT, hl, A, b, x, h1, h2, h3⟩
  exact hnot ⟨Fin.castLE (Nat.le_of_lt_succ k.isLt) j, hT,
    Fin.le_iff_val_le_val.mpr (by
      change j.val + 1 ≤ k.val
      exact j.isLt),
    K.backwardPointTraceOfPrefix k A, b, x, h1, h2, h3⟩

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
