module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.VariationalStrip
public import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction

@[expose] public section

section Realization

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.LGeometry
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def IsReducedLengthAttainment {H : EventData.ObservedHistory.{u}} (S : VariationalStrip H)
    (u : ℝ) : Prop :=
  ∀ x : (H.stage 0).Carrier,
    IsLeast (range fun y => S.reducedLength u y) (S.reducedLength u x) →
      (∃ γ : ℝ → (H.stage 0).Carrier,
        S.admissible γ ∧ γ 0 = S.pole ∧ γ (S.finish - u) = x) →
      ∃ γ : ℝ → (H.stage 0).Carrier,
        S.admissible γ ∧ γ 0 = S.pole ∧ γ (S.finish - u) = x ∧
          Perelman.LGeometry.Cost.reducedAction S.metricAt S.finish (S.finish - u) γ = S.reducedLength u x

def HasAdmissibleCurve {H : EventData.ObservedHistory.{u}} (S : VariationalStrip H) : Prop :=
  ∃ γ : ℝ → (H.stage 0).Carrier, S.admissible γ

def IsReducedLengthRealization {H : EventData.ObservedHistory.{u}} (S : VariationalStrip H) : Prop :=
  (∀ u ∈ Ioo S.start S.finish, IsReducedLengthAttainment S u) ∧
    (∀ u ∈ Ioo S.start S.finish,
      LowerSemicontinuousOn (fun x => S.reducedLength u x)
        (univ : Set (H.stage 0).Carrier)) ∧
    (∀ u ∈ Ioo S.start S.finish, ∃ x : (H.stage 0).Carrier,
      IsLeast (range fun y => S.reducedLength u y) (S.reducedLength u x) ∧
        ∃ γ : ℝ → (H.stage 0).Carrier,
          S.admissible γ ∧ γ 0 = S.pole ∧ γ (S.finish - u) = x) ∧
    (∀ u ∈ Ioo S.start S.finish, ∀ x : (H.stage 0).Carrier,
      IsLeast (range fun y => S.reducedLength u y) (S.reducedLength u x) →
      (∀ γ : ℝ → (H.stage 0).Carrier, S.admissible γ → γ 0 = S.pole →
        γ (S.finish - u) = x →
        Perelman.LGeometry.Cost.reducedAction S.metricAt S.finish (S.finish - u) γ = S.reducedLength u x →
        S.regular γ) →
      ∀ η : ℝ, 0 < η →
        ∃ (U : TopologicalSpace.Opens (H.stage 0).Carrier) (hxU : x ∈ U)
          (F : ℝ → ↥U → ℝ) (hF : ∀ σ : ℝ, ContMDiff DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ∞ (F σ)),
          F u ⟨x, hxU⟩ = S.reducedLength u x ∧
          (∀ y : ↥U, y ≠ ⟨x, hxU⟩ →
            F u y < S.reducedLength u (y : (H.stage 0).Carrier)) ∧
          deriv (fun σ : ℝ => F σ ⟨x, hxU⟩) u +
            DifferentialGeometry.Geometry.Operator.ΔG (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := ↥U)
              ((S.metricAt u).restrictOpen U) (⟨F u, hF u⟩ : C^∞⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, ↥U; ℝ⟯)
              ⟨x, hxU⟩ ≤ 6 + η ∧
          Real.sqrt (DifferentialGeometry.Geometry.Operator.normGradSqFun (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
            (M := ↥U) ((S.metricAt u).restrictOpen U) (F u) ⟨x, hxU⟩) ≤ η) ∧
    (∀ u ∈ Ioo S.start S.finish,
      LowerSemicontinuousWithinAt
        (fun τ : ℝ => sInf (range (fun x => S.reducedLength (S.finish - τ) x)) - 6 * τ)
        (Ioo S.start S.finish) (S.finish - u))

theorem not_isReducedLengthRealization_of_not_hasAdmissibleCurve {H : EventData.ObservedHistory.{u}}
    {S : VariationalStrip H} (h : ¬ HasAdmissibleCurve S) : ¬ IsReducedLengthRealization S := by
  intro hreal
  obtain ⟨-, -, hleast, -⟩ := hreal
  obtain ⟨x, -, γ, hγ, -, -⟩ :=
    hleast ((S.start + S.finish) / 2) (by constructor <;> linarith [S.start_lt_finish])
  exact h ⟨γ, hγ⟩

end DifferentialGeometry.RicciFlow.Surgery.LGeometry
end
end Realization

section EmptyAdmissiblePaths

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.LGeometry
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry (SmoothRiemannianMetric)

universe u

def emptyVariationalStrip (H : EventData.ObservedHistory.{u}) (hpos : 0 < H.horizon)
    (p : (H.stage 0).Carrier) : VariationalStrip H where
  pole := p
  start := 0
  finish := H.horizon
  start_nonneg := le_rfl
  finish_le_horizon := le_rfl
  start_lt_finish := hpos
  radius := 1
  radius_pos := one_pos
  metricAt := fun _ => H.initialMetric 0
  admissible := fun _ => False
  regular := fun _ => False
  regular_admissible := fun _ h => h

theorem emptyVariationalStrip_reducedLength (H : EventData.ObservedHistory.{u})
    (hpos : 0 < H.horizon) (p : (H.stage 0).Carrier) (u : ℝ)
    (x : (H.stage 0).Carrier) :
    (emptyVariationalStrip H hpos p).reducedLength u x = 0 := by
  have h : (emptyVariationalStrip H hpos p).reducedLength u x = sInf (∅ : Set ℝ) := by
    dsimp only [emptyVariationalStrip, VariationalStrip.reducedLength, Perelman.LGeometry.Cost.reducedLength]
    congr 1
    ext r
    simp
  rw [h]
  simp

theorem not_exists_emptyVariationalStrip_admissible (H : EventData.ObservedHistory.{u})
    (hpos : 0 < H.horizon) (p : (H.stage 0).Carrier) :
    ¬ ∃ γ : ℝ → (H.stage 0).Carrier, (emptyVariationalStrip H hpos p).admissible γ := by
  rintro ⟨γ, hγ⟩
  exact hγ

theorem forall_isLeast_emptyVariationalStrip (H : EventData.ObservedHistory.{u})
    (hpos : 0 < H.horizon) (p : (H.stage 0).Carrier) (u : ℝ)
    (x : (H.stage 0).Carrier) :
    IsLeast (range fun y => (emptyVariationalStrip H hpos p).reducedLength u y)
      ((emptyVariationalStrip H hpos p).reducedLength u x) := by
  refine ⟨⟨x, rfl⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact le_of_eq ((emptyVariationalStrip_reducedLength H hpos p u x).trans
    (emptyVariationalStrip_reducedLength H hpos p u z).symm)

theorem not_exists_reachable_emptyVariationalStrip (H : EventData.ObservedHistory.{u})
    (hpos : 0 < H.horizon) (p : (H.stage 0).Carrier) (u : ℝ)
    (x : (H.stage 0).Carrier) :
    ¬ ∃ γ : ℝ → (H.stage 0).Carrier,
      (emptyVariationalStrip H hpos p).admissible γ ∧ γ 0 = (emptyVariationalStrip H hpos p).pole ∧
        γ ((emptyVariationalStrip H hpos p).finish - u) = x := by
  rintro ⟨γ, hγ, -⟩
  exact hγ

theorem not_attainmentClause_emptyVariationalStrip (H : EventData.ObservedHistory.{u})
    (hpos : 0 < H.horizon) (p : (H.stage 0).Carrier) (u : ℝ) :
    ¬ (∀ x : (H.stage 0).Carrier,
        IsLeast (range fun y => (emptyVariationalStrip H hpos p).reducedLength u y)
          ((emptyVariationalStrip H hpos p).reducedLength u x) →
          ∃ γ : ℝ → (H.stage 0).Carrier,
            (emptyVariationalStrip H hpos p).admissible γ ∧
              γ 0 = (emptyVariationalStrip H hpos p).pole ∧
              γ ((emptyVariationalStrip H hpos p).finish - u) = x ∧
              Perelman.LGeometry.Cost.reducedAction (emptyVariationalStrip H hpos p).metricAt
                  (emptyVariationalStrip H hpos p).finish
                  ((emptyVariationalStrip H hpos p).finish - u) γ =
                (emptyVariationalStrip H hpos p).reducedLength u x) := by
  intro h
  obtain ⟨γ, hγ, -⟩ := h p (forall_isLeast_emptyVariationalStrip H hpos p u p)
  exact hγ

def HasNonemptyPositiveHorizonHistory : Prop :=
  ∃ H : EventData.ObservedHistory.{u}, 0 < H.horizon ∧ Nonempty (H.stage 0).Carrier

theorem isReducedLengthAttainment_emptyVariationalStrip (H : EventData.ObservedHistory.{u})
    (hpos : 0 < H.horizon) (p : (H.stage 0).Carrier) (u : ℝ) :
    IsReducedLengthAttainment (emptyVariationalStrip H hpos p) u := by
  intro x _ hreach
  obtain ⟨γ, hγ, -⟩ := hreach
  exact False.elim hγ

theorem not_hasAdmissibleCurve_emptyVariationalStrip (H : EventData.ObservedHistory.{u})
    (hpos : 0 < H.horizon) (p : (H.stage 0).Carrier) :
    ¬ HasAdmissibleCurve (emptyVariationalStrip H hpos p) :=
  not_exists_emptyVariationalStrip_admissible H hpos p

theorem lowerSemicontinuousOn_emptyVariationalStrip (H : EventData.ObservedHistory.{u})
    (hpos : 0 < H.horizon) (p : (H.stage 0).Carrier) (u : ℝ) :
    LowerSemicontinuousOn
      (fun x => (emptyVariationalStrip H hpos p).reducedLength u x)
      (univ : Set (H.stage 0).Carrier) := by
  have hconst : (fun x => (emptyVariationalStrip H hpos p).reducedLength u x) =
      fun _ : (H.stage 0).Carrier => (0 : ℝ) := by
    funext x
    exact emptyVariationalStrip_reducedLength H hpos p u x
  rw [hconst]
  exact lowerSemicontinuousOn_const

theorem not_isReducedLengthRealization_emptyVariationalStrip (H : EventData.ObservedHistory.{u})
    (hpos : 0 < H.horizon) (p : (H.stage 0).Carrier) :
    ¬ IsReducedLengthRealization (emptyVariationalStrip H hpos p) :=
  not_isReducedLengthRealization_of_not_hasAdmissibleCurve
    (not_hasAdmissibleCurve_emptyVariationalStrip H hpos p)

end DifferentialGeometry.RicciFlow.Surgery.LGeometry
end
end EmptyAdmissiblePaths

section HistoryPinning

open DifferentialGeometry.Geometry.Measure

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.LGeometry
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem stageMetric_eq_closedPrefixAt {H : EventData.ObservedHistory.{u}} (t : Icc (0 : ℝ) H.horizon)
    (h : H.time (H.activeStage t) < t.1) :
    H.stageMetric (H.activeStage t) = (H.closedPrefixAt t h).flow.metric := by
  funext τ
  exact (H.closedPrefixAt_metric t h τ).symm

def IsTowerAdmissiblePath {H : EventData.ObservedHistory.{u}} (p : (H.stage 0).Carrier) (τ : ℝ)
    (γ : ℝ → (H.stage 0).Carrier) : Prop :=
  ContinuousOn γ (Icc (0 : ℝ) τ) ∧ γ 0 = p

theorem isTowerAdmissiblePath_const {H : EventData.ObservedHistory.{u}} (p : (H.stage 0).Carrier)
    (τ : ℝ) : IsTowerAdmissiblePath p τ (fun _ => p) :=
  ⟨continuousOn_const, rfl⟩

def IsTowerPinnedStrip {H : EventData.ObservedHistory.{u}} (S : VariationalStrip H) : Prop :=
  S.metricAt = H.stageMetric 0 ∧
    S.admissible = IsTowerAdmissiblePath S.pole (S.finish - S.start)

theorem hasAdmissibleCurve_of_admissible_eq {H : EventData.ObservedHistory.{u}}
    {S : VariationalStrip H} {A : (ℝ → (H.stage 0).Carrier) → Prop} (h : S.admissible = A)
    (hA : A (fun _ => S.pole)) : HasAdmissibleCurve S :=
  ⟨fun _ => S.pole, by
    rw [h]
    exact hA⟩

theorem hasAdmissibleCurve_of_admissible_eq_tower {H : EventData.ObservedHistory.{u}}
    {S : VariationalStrip H}
    (h : S.admissible = IsTowerAdmissiblePath S.pole (S.finish - S.start)) :
    HasAdmissibleCurve S :=
  hasAdmissibleCurve_of_admissible_eq h (isTowerAdmissiblePath_const S.pole (S.finish - S.start))

theorem hasAdmissibleCurve_of_isTowerPinnedStrip {H : EventData.ObservedHistory.{u}}
    {S : VariationalStrip H} (h : IsTowerPinnedStrip S) : HasAdmissibleCurve S :=
  hasAdmissibleCurve_of_admissible_eq_tower h.2

theorem hasAdmissibleCurve_congr {H : EventData.ObservedHistory.{u}} {S T : VariationalStrip H}
    (h : S.admissible = T.admissible) : HasAdmissibleCurve S ↔ HasAdmissibleCurve T := by
  rw [HasAdmissibleCurve, HasAdmissibleCurve, h]

noncomputable def towerVariationalStrip (H : EventData.ObservedHistory.{u}) (hpos : 0 < H.horizon)
    (p : (H.stage 0).Carrier) : VariationalStrip H where
  pole := p
  start := 0
  finish := H.horizon
  start_nonneg := le_rfl
  finish_le_horizon := le_rfl
  start_lt_finish := hpos
  radius := 1
  radius_pos := one_pos
  metricAt := H.stageMetric 0
  admissible := IsTowerAdmissiblePath p (H.horizon - 0)
  regular := fun _ => False
  regular_admissible := fun _ h => h.elim

theorem isTowerPinnedStrip_towerVariationalStrip (H : EventData.ObservedHistory.{u}) (hpos : 0 < H.horizon)
    (p : (H.stage 0).Carrier) : IsTowerPinnedStrip (towerVariationalStrip H hpos p) :=
  ⟨rfl, rfl⟩

theorem nonempty_isTowerPinnedStrip (H : EventData.ObservedHistory.{u}) (hpos : 0 < H.horizon)
    (p : (H.stage 0).Carrier) : ∃ S : VariationalStrip H, IsTowerPinnedStrip S :=
  ⟨towerVariationalStrip H hpos p, isTowerPinnedStrip_towerVariationalStrip H hpos p⟩

theorem hasAdmissibleCurve_towerVariationalStrip (H : EventData.ObservedHistory.{u}) (hpos : 0 < H.horizon)
    (p : (H.stage 0).Carrier) : HasAdmissibleCurve (towerVariationalStrip H hpos p) :=
  hasAdmissibleCurve_of_isTowerPinnedStrip (isTowerPinnedStrip_towerVariationalStrip H hpos p)

theorem not_isTowerPinnedStrip_emptyVariationalStrip (H : EventData.ObservedHistory.{u})
    (hpos : 0 < H.horizon) (p : (H.stage 0).Carrier) :
    ¬ IsTowerPinnedStrip (emptyVariationalStrip H hpos p) :=
  fun h => not_hasAdmissibleCurve_emptyVariationalStrip H hpos p
    (hasAdmissibleCurve_of_isTowerPinnedStrip h)

theorem exists_isTowerPinnedStrip_of_hasNonemptyPositiveHorizonHistory
    (h : HasNonemptyPositiveHorizonHistory.{u}) :
    ∃ (H : EventData.ObservedHistory.{u}) (S : VariationalStrip H),
      0 < H.horizon ∧ IsTowerPinnedStrip S ∧ HasAdmissibleCurve S := by
  obtain ⟨H, hpos, ⟨p⟩⟩ := h
  exact ⟨H, towerVariationalStrip H hpos p, hpos, isTowerPinnedStrip_towerVariationalStrip H hpos p,
    hasAdmissibleCurve_towerVariationalStrip H hpos p⟩

def reducedActionValueSet {H : EventData.ObservedHistory.{u}} (S : VariationalStrip H) (u : ℝ)
    (x : (H.stage 0).Carrier) : Set ℝ :=
  {r : ℝ | ∃ γ : ℝ → (H.stage 0).Carrier,
    S.admissible γ ∧ γ 0 = S.pole ∧ γ (S.finish - u) = x ∧
      Perelman.LGeometry.Cost.reducedAction S.metricAt S.finish (S.finish - u) γ = r}

theorem reducedLength_eq_sInf_reducedActionValueSet {H : EventData.ObservedHistory.{u}}
    (S : VariationalStrip H) (u : ℝ) (x : (H.stage 0).Carrier) :
    S.reducedLength u x = sInf (reducedActionValueSet S u x) := rfl

theorem reducedActionValueSet_nonempty_of_admissible {H : EventData.ObservedHistory.{u}}
    {S : VariationalStrip H} {u : ℝ} {x : (H.stage 0).Carrier} (γ : ℝ → (H.stage 0).Carrier)
    (hγ : S.admissible γ) (h0 : γ 0 = S.pole) (hτ : γ (S.finish - u) = x) :
    (reducedActionValueSet S u x).Nonempty :=
  ⟨Perelman.LGeometry.Cost.reducedAction S.metricAt S.finish (S.finish - u) γ, γ, hγ, h0, hτ, rfl⟩

theorem reducedActionValueSet_eq_empty_of_not_hasAdmissibleCurve {H : EventData.ObservedHistory.{u}}
    {S : VariationalStrip H} (h : ¬ HasAdmissibleCurve S) (u : ℝ) (x : (H.stage 0).Carrier) :
    reducedActionValueSet S u x = ∅ := by
  ext r
  constructor
  · rintro ⟨γ, hγ, -⟩
    exact h ⟨γ, hγ⟩
  · intro hr
    exact absurd hr (Set.notMem_empty r)

theorem reducedActionValueSet_emptyVariationalStrip (H : EventData.ObservedHistory.{u})
    (hpos : 0 < H.horizon) (p : (H.stage 0).Carrier) (u : ℝ) :
    reducedActionValueSet (emptyVariationalStrip H hpos p) u p = ∅ :=
  reducedActionValueSet_eq_empty_of_not_hasAdmissibleCurve
    (not_hasAdmissibleCurve_emptyVariationalStrip H hpos p) u p

theorem reducedActionValueSet_towerVariationalStrip_nonempty (H : EventData.ObservedHistory.{u})
    (hpos : 0 < H.horizon) (p : (H.stage 0).Carrier) (u : ℝ) :
    (reducedActionValueSet (towerVariationalStrip H hpos p) u p).Nonempty :=
  reducedActionValueSet_nonempty_of_admissible (S := towerVariationalStrip H hpos p) (u := u)
    (x := p) (fun _ => p)
    (by
      rw [(isTowerPinnedStrip_towerVariationalStrip H hpos p).2]
      exact isTowerAdmissiblePath_const p (H.horizon - 0))
    rfl rfl

theorem reducedLength_le_reducedAction_of_bddBelow {H : EventData.ObservedHistory.{u}}
    (S : VariationalStrip H) (u : ℝ) (x : (H.stage 0).Carrier) (γ : ℝ → (H.stage 0).Carrier)
    (hγ : S.admissible γ) (h0 : γ 0 = S.pole) (hτ : γ (S.finish - u) = x)
    (hb : BddBelow (reducedActionValueSet S u x)) :
    S.reducedLength u x ≤ Perelman.LGeometry.Cost.reducedAction S.metricAt S.finish (S.finish - u) γ :=
  csInf_le hb ⟨γ, hγ, h0, hτ, rfl⟩

def IsTowerPinnedJacobianStrip {H : EventData.ObservedHistory.{u}} (S : JacobianStrip H) : Prop :=
  S.metricAt = H.stageMetric 0 ∧ S.poleTime = H.horizon

noncomputable def towerJacobianStrip (H : EventData.ObservedHistory.{u}) (hpos : 0 < H.horizon)
    (p : (H.stage 0).Carrier) : JacobianStrip H where
  pole := p
  start := 0
  poleTime := H.horizon
  start_nonneg := le_rfl
  start_lt := hpos
  poleTime_le_horizon := le_rfl
  radius := 1
  radius_pos := one_pos
  metricAt := H.stageMetric 0
  admissible := IsTowerAdmissiblePath p (H.horizon - 0)
  regular := fun _ => False
  regular_admissible := fun _ h => h.elim

theorem isTowerPinnedJacobianStrip_towerJacobianStrip (H : EventData.ObservedHistory.{u})
    (hpos : 0 < H.horizon) (p : (H.stage 0).Carrier) :
    IsTowerPinnedJacobianStrip (towerJacobianStrip H hpos p) :=
  ⟨rfl, rfl⟩

theorem exists_isTowerPinnedJacobianStrip (H : EventData.ObservedHistory.{u}) (hpos : 0 < H.horizon)
    (p : (H.stage 0).Carrier) : ∃ S : JacobianStrip H, IsTowerPinnedJacobianStrip S :=
  ⟨towerJacobianStrip H hpos p, isTowerPinnedJacobianStrip_towerJacobianStrip H hpos p⟩

theorem not_isTowerPinnedJacobianStrip_of_poleTime_ne {H : EventData.ObservedHistory.{u}}
    {S : JacobianStrip H} (h : S.poleTime ≠ H.horizon) : ¬ IsTowerPinnedJacobianStrip S :=
  fun hS => h hS.2

noncomputable def halfHorizonJacobianStrip (H : EventData.ObservedHistory.{u}) (hpos : 0 < H.horizon)
    (p : (H.stage 0).Carrier) : JacobianStrip H where
  pole := p
  start := 0
  poleTime := H.horizon / 2
  start_nonneg := le_rfl
  start_lt := by linarith
  poleTime_le_horizon := by linarith
  radius := 1
  radius_pos := one_pos
  metricAt := H.stageMetric 0
  admissible := IsTowerAdmissiblePath p (H.horizon / 2 - 0)
  regular := fun _ => False
  regular_admissible := fun _ h => h.elim

theorem not_isTowerPinnedJacobianStrip_halfHorizonJacobianStrip (H : EventData.ObservedHistory.{u})
    (hpos : 0 < H.horizon) (p : (H.stage 0).Carrier) :
    ¬ IsTowerPinnedJacobianStrip (halfHorizonJacobianStrip H hpos p) :=
  not_isTowerPinnedJacobianStrip_of_poleTime_ne (by
    simp only [halfHorizonJacobianStrip]
    linarith)

def isTowerPinnedJacobianInput : Prop :=
  ∀ _d : StandardCap.OldData, ∃ modul : ℝ → ℝ,
    (∀ v : ℝ, 0 < v → 0 < modul v) ∧ Monotone modul ∧
    (∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ v : ℝ, 0 < v → v < δ → modul v < ε) ∧
    ∀ (H : EventData.ObservedHistory.{u}) (S : JacobianStrip H) (s : ℝ),
      IsTowerPinnedJacobianStrip S → s ∈ Ioo S.start S.poleTime →
      S.radius ^ 2 < S.poleTime - s →
      letI : MeasurableSpace (H.stage 0).Carrier := borel (H.stage 0).Carrier
      ∀ (V : Set (H.stage 0).Carrier), MeasurableSet V →
      V ⊆ regularMinimizingSet S.metricAt S.poleTime S.admissible S.regular S.pole
        (S.poleTime - s) →
      ∀ v : ℝ, 0 < v →
        riemannianBallVolume (S.metricAt S.poleTime) S.pole S.radius < v * S.radius ^ 3 →
          Perelman.LGeometry.Cost.reducedVolume S.metricAt S.poleTime S.admissible S.pole (S.poleTime - s) V ≤
            ENNReal.ofReal (modul v)

theorem isTowerPinnedJacobianInput_of_isJacobianInput (h : isJacobianInput.{u}) :
    isTowerPinnedJacobianInput.{u} := by
  intro d
  obtain ⟨modul, hpos, hmono, hsmall, hmain⟩ := h d
  exact ⟨modul, hpos, hmono, hsmall, fun H S s _ hs hr => hmain H S s hs hr⟩

end DifferentialGeometry.RicciFlow.Surgery.LGeometry
end
end HistoryPinning

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.LGeometry
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry (SmoothRiemannianMetric)

universe u

def HasNontrivialPositiveHorizonHistory : Prop :=
  ∃ H : EventData.ObservedHistory.{u}, 0 < H.horizon ∧ ∃ p q : (H.stage 0).Carrier, p ≠ q

noncomputable def poleAvoidingVariationalStrip (H : EventData.ObservedHistory.{u})
    (hpos : 0 < H.horizon) (p q : (H.stage 0).Carrier) : VariationalStrip H where
  pole := p
  start := 0
  finish := H.horizon
  start_nonneg := le_rfl
  finish_le_horizon := le_rfl
  start_lt_finish := hpos
  radius := 1
  radius_pos := one_pos
  metricAt := H.stageMetric 0
  admissible := fun gamma => gamma = fun _ => q
  regular := fun _ => False
  regular_admissible := fun _ h => h.elim

theorem hasAdmissibleCurve_poleAvoidingVariationalStrip (H : EventData.ObservedHistory.{u})
    (hpos : 0 < H.horizon) (p q : (H.stage 0).Carrier) :
    HasAdmissibleCurve (poleAvoidingVariationalStrip H hpos p q) :=
  ⟨fun _ => q, rfl⟩

theorem admissible_poleAvoidingVariationalStrip {H : EventData.ObservedHistory.{u}}
    {hpos : 0 < H.horizon} {p q : (H.stage 0).Carrier}
    {gamma : ℝ → (H.stage 0).Carrier}
    (hgamma : (poleAvoidingVariationalStrip H hpos p q).admissible gamma) :
    gamma = fun _ => q :=
  hgamma

theorem reducedLength_poleAvoidingVariationalStrip (H : EventData.ObservedHistory.{u})
    (hpos : 0 < H.horizon) (p q : (H.stage 0).Carrier) (hpq : q ≠ p)
    (u : ℝ) (x : (H.stage 0).Carrier) :
    (poleAvoidingVariationalStrip H hpos p q).reducedLength u x = 0 := by
  simp [poleAvoidingVariationalStrip, VariationalStrip.reducedLength, Perelman.LGeometry.Cost.reducedLength, hpq]

theorem not_isReducedLengthRealization_poleAvoidingVariationalStrip
    (H : EventData.ObservedHistory.{u}) (hpos : 0 < H.horizon) (p q : (H.stage 0).Carrier)
    (hpq : q ≠ p) :
    ¬ IsReducedLengthRealization (poleAvoidingVariationalStrip H hpos p q) := by
  intro hreal
  obtain ⟨-, -, hattain, -, -⟩ := hreal
  have hu : H.horizon / 2 ∈ Ioo (0 : ℝ) H.horizon :=
    ⟨half_pos hpos, half_lt_self hpos⟩
  obtain ⟨x, -, gamma, hgamma, hgamma0, -⟩ := hattain (H.horizon / 2) hu
  have h0 : gamma 0 = q := congrFun (admissible_poleAvoidingVariationalStrip hgamma) 0
  have h1 : gamma 0 = p := by simpa [poleAvoidingVariationalStrip] using hgamma0
  exact hpq (h0.symm.trans h1)

theorem not_isTowerPinnedStrip_poleAvoidingVariationalStrip (H : EventData.ObservedHistory.{u})
    (hpos : 0 < H.horizon) (p q : (H.stage 0).Carrier) (hpq : p ≠ q) :
    ¬ IsTowerPinnedStrip (poleAvoidingVariationalStrip H hpos p q) := by
  intro hpinned
  have hadmis : (poleAvoidingVariationalStrip H hpos p q).admissible (fun _ => q) := rfl
  rw [hpinned.2] at hadmis
  exact hpq (by simpa [poleAvoidingVariationalStrip] using hadmis.2.symm)

theorem
    exists_isTowerPinnedStrip_hasAdmissibleCurve_of_hasNontrivialPositiveHorizonHistory
    (h : HasNontrivialPositiveHorizonHistory.{u}) :
    ∃ (H : EventData.ObservedHistory.{u}) (S : VariationalStrip H),
      0 < H.horizon ∧ IsTowerPinnedStrip S ∧ HasAdmissibleCurve S := by
  obtain ⟨H, hpos, p, -, -⟩ := h
  exact ⟨H, towerVariationalStrip H hpos p, hpos,
    isTowerPinnedStrip_towerVariationalStrip H hpos p,
    hasAdmissibleCurve_towerVariationalStrip H hpos p⟩

end DifferentialGeometry.RicciFlow.Surgery.LGeometry
