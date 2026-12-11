module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryPresentation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySlices
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalTimeControlPointSelection

@[expose] public section

section RestrictionIdentities

noncomputable section
open Set

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : ObservedHistory.{u})
theorem stageDomain_of_le (j : Fin (H.eventCount + 1))
    {a τ : ℝ} (ha : a ∈ H.stageDomain j) (hleft : H.time j ≤ τ) (hright : τ ≤ a) :
    τ ∈ H.stageDomain j := by
  cases j using Fin.lastCases with
  | last =>
    simp only [stageDomain, Fin.lastCases_last, Set.mem_Icc] at ha ⊢
    exact ⟨hleft, hright.trans ha.2⟩
  | cast i =>
    simp only [stageDomain, Fin.lastCases_castSucc, Set.mem_Ico] at ha ⊢
    exact ⟨hleft, hright.trans_lt ha.2⟩

theorem restrict_stageDomain_subset (a : Icc (0 : ℝ) H.horizon)
    (j : Fin ((H.restrict a).eventCount + 1)) :
    (H.restrict a).stageDomain j ⊆
      H.stageDomain
        (Fin.castLE (Nat.add_le_add_right (Nat.le_of_lt_succ (H.activeStage a).isLt) 1) j) := by
  cases j using Fin.lastCases with
  | cast i =>
    change (H.restrict a).stageDomain i.castSucc ⊆
      H.stageDomain (Fin.castLE (Nat.le_of_lt_succ (H.activeStage a).isLt) i).castSucc
    simp only [stageDomain, Fin.lastCases_castSucc]
    exact Subset.rfl
  | last =>
    intro τ hτ
    simp only [stageDomain, Fin.lastCases_last, Set.mem_Icc] at hτ
    exact H.stageDomain_of_le (H.activeStage a) (H.activeStage_mem a) hτ.1 hτ.2
private theorem stageDomain_eq_of_data (K : ObservedHistory.{u})
    (hc : H.eventCount = K.eventCount) (hh : H.horizon = K.horizon)
    (ht : ∀ j : Fin (H.eventCount + 1),
      H.time j = K.time (Fin.cast (congrArg (· + 1) hc) j))
    (j : Fin (H.eventCount + 1)) :
    H.stageDomain j = K.stageDomain (Fin.cast (congrArg (· + 1) hc) j) := by
  cases j using Fin.lastCases with
  | last =>
    have hj : Fin.cast (congrArg (· + 1) hc) (Fin.last H.eventCount) =
        Fin.last K.eventCount := Fin.ext hc
    have he := ht (Fin.last H.eventCount)
    rw [hj] at he ⊢
    simp only [stageDomain, Fin.lastCases_last]
    exact congrArg₂ Icc he hh
  | cast i =>
    have hj : Fin.cast (congrArg (· + 1) hc) i.castSucc =
        (Fin.cast hc i).castSucc := Fin.ext rfl
    have hs : Fin.cast (congrArg (· + 1) hc) i.succ =
        (Fin.cast hc i).succ := Fin.ext rfl
    have hl := ht i.castSucc
    have hu := ht i.succ
    rw [hj] at hl ⊢
    rw [hs] at hu
    simp only [stageDomain, Fin.lastCases_castSucc]
    exact congrArg₂ Ico hl hu

theorem restrict_restrict (a : Icc (0 : ℝ) H.horizon)
    (t : Icc (0 : ℝ) (H.restrict a).horizon) :
    ((H.restrict a).restrict t).SamePresentation
      (H.restrict ⟨t.1, t.2.1, t.2.2.trans a.2.2⟩) := by
  let S := H.restrict a
  let T := S.restrict t
  let U := H.restrict ⟨t.1, t.2.1, t.2.2.trans a.2.2⟩
  have hc : T.eventCount = U.eventCount := H.restrict_restrict_eventCount a t
  have htime (j : Fin (T.eventCount + 1)) :
      T.time j = U.time (Fin.cast (congrArg (· + 1) hc) j) := rfl
  refine {
    horizon_eq := rfl
    count_eq := hc
    time_eq := htime
    stage_eq := fun _ => rfl
    initialMetric_heq := fun _ => HEq.rfl
    event_eq := fun i => MetricCutCapEvent.SamePresentation.refl _
    metric_heq := ?_ }
  intro j τ hτ
  have hdom := T.stageDomain_eq_of_data U hc rfl htime j
  have hu : τ ∈ U.stageDomain (Fin.cast (congrArg (· + 1) hc) j) := by
    rw [← hdom]
    exact hτ
  have hs := S.restrict_stageDomain_subset t j hτ
  have hm₁ := S.restrict_stageMetric t j τ hτ
  have hm₂ := H.restrict_stageMetric a _ τ hs
  have hm₃ := H.restrict_stageMetric
    ⟨t.1, t.2.1, t.2.2.trans a.2.2⟩ (Fin.cast (congrArg (· + 1) hc) j) τ hu
  exact (hm₁.trans hm₂).trans hm₃.symm

theorem restrict_self :
    (H.restrict ⟨H.horizon, H.horizon_nonneg, le_rfl⟩).SamePresentation H := by
  have hc := H.restrict_horizon_eventCount
  refine {
    horizon_eq := rfl
    count_eq := hc
    time_eq := fun _ => rfl
    stage_eq := fun _ => rfl
    initialMetric_heq := fun _ => HEq.rfl
    event_eq := fun i => MetricCutCapEvent.SamePresentation.refl _
    metric_heq := ?_ }
  intro j τ hτ
  exact H.restrict_stageMetric ⟨H.horizon, H.horizon_nonneg, le_rfl⟩ j τ hτ
end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
end RestrictionIdentities

section CompatibilityChain

noncomputable section
open Set

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : ObservedHistory.{u})

theorem SamePresentation.activeStage {K : ObservedHistory.{u}}
    (R : H.SamePresentation K) (t : Icc (0 : ℝ) H.horizon) :
    Fin.cast (congrArg (· + 1) R.count_eq) (H.activeStage t) =
      K.activeStage ⟨t.1, t.2.1, by rw [← R.horizon_eq]; exact t.2.2⟩ := by
  symm
  apply K.activeStage_eq_of_maximal
  · rw [← R.time_eq]
    exact H.activeStage_time_le t
  · intro k hk
    let j : Fin (H.eventCount + 1) := Fin.cast (congrArg (· + 1) R.count_eq.symm) k
    have hj : Fin.cast (congrArg (· + 1) R.count_eq) j = k := Fin.ext rfl
    have he := R.time_eq j
    rw [hj] at he
    have hle := H.le_activeStage t j (he.trans_le hk)
    exact hle

theorem SamePresentation.restrict {K : ObservedHistory.{u}}
    (R : H.SamePresentation K) (t : Icc (0 : ℝ) H.horizon) :
    (H.restrict t).SamePresentation
      (K.restrict ⟨t.1, t.2.1, by rw [← R.horizon_eq]; exact t.2.2⟩) := by
  let tK : Icc (0 : ℝ) K.horizon :=
    ⟨t.1, t.2.1, by rw [← R.horizon_eq]; exact t.2.2⟩
  let S := H.restrict t
  let T := K.restrict tK
  have hc : S.eventCount = T.eventCount := congrArg Fin.val (SamePresentation.activeStage H R t)
  have htime (j : Fin (S.eventCount + 1)) :
      S.time j = T.time (Fin.cast (congrArg (· + 1) hc) j) := R.time_eq _
  refine {
    horizon_eq := rfl
    count_eq := hc
    time_eq := htime
    stage_eq := fun j => R.stage_eq _
    initialMetric_heq := fun j => R.initialMetric_heq _
    event_eq := fun i => R.event_eq _
    metric_heq := ?_ }
  intro j τ hτ
  have hdom : S.stageDomain j = T.stageDomain (Fin.cast (congrArg (· + 1) hc) j) := by
    cases j using Fin.lastCases with
    | last =>
      have hj : Fin.cast (congrArg (· + 1) hc) (Fin.last S.eventCount) =
          Fin.last T.eventCount := Fin.ext hc
      have he := htime (Fin.last S.eventCount)
      rw [hj] at he ⊢
      dsimp only [S, T] at he ⊢
      simp only [stageDomain, Fin.lastCases_last]
      exact congrArg₂ Icc he rfl
    | cast i =>
      have hj : Fin.cast (congrArg (· + 1) hc) i.castSucc =
          (Fin.cast hc i).castSucc := Fin.ext rfl
      have hs : Fin.cast (congrArg (· + 1) hc) i.succ =
          (Fin.cast hc i).succ := Fin.ext rfl
      have hl := htime i.castSucc
      have hu := htime i.succ
      rw [hj] at hl ⊢
      rw [hs] at hu
      simp only [stageDomain, Fin.lastCases_castSucc]
      exact congrArg₂ Ico hl hu
  have hτK : τ ∈ T.stageDomain (Fin.cast (congrArg (· + 1) hc) j) := by
    rw [← hdom]
    exact hτ
  have hτH := H.restrict_stageDomain_subset t j hτ
  have hm₁ := H.restrict_stageMetric t j τ hτ
  have hm₂ := R.metric_heq _ τ hτH
  have hm₃ := K.restrict_stageMetric tK
    (Fin.cast (congrArg (· + 1) hc) j) τ hτK
  exact (hm₁.trans hm₂).trans hm₃.symm
end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.InitialIdentification

universe u
variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {H K : EventData.ObservedHistory.{u}}

theorem restrict_heq (A : InitialIdentification P g H)
    (B : InitialIdentification P g K) (hmap : HEq A.map B.map)
    (t : Icc (0 : ℝ) H.horizon) (s : Icc (0 : ℝ) K.horizon) :
    HEq (A.restrict t).map (B.restrict s).map := hmap

theorem restrict_restrict_map (A : InitialIdentification P g H)
    (a : Icc (0 : ℝ) H.horizon) (t : Icc (0 : ℝ) (H.restrict a).horizon) :
    ((A.restrict a).restrict t).map =
      (A.restrict ⟨t.1, t.2.1, t.2.2.trans a.2.2⟩).map := rfl

end DifferentialGeometry.RicciFlow.Surgery.Topology.InitialIdentification

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open Filter
open scoped NNReal _root_.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)

variable {K K' : ObservedHistory.{u}} {a : Icc (0 : ℝ) K'.horizon}

private theorem scalar_congr_heq {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (hPQ : P = Q) {g : P.Metric}
    {g' : Q.Metric} (hg : HEq g g') {x : P.Carrier} {x' : Q.Carrier} (hx : HEq x x') :
    metricScalarAt g x = metricScalarAt g' x' := by
  subst hPQ
  cases eq_of_heq hg
  cases eq_of_heq hx
  rfl

private theorem spatial_iff_heq {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (hPQ : P = Q) {g : P.Metric}
    {g' : Q.Metric} (hg : HEq g g') {x : P.Carrier} {x' : Q.Carrier} (hx : HEq x x')
    {eps C1 C2 : ℝ} :
    (∃ W : SpatialCanonicalWitness g eps C1 C2 x, W.capTubeHasNeckChart eps) ↔
      ∃ W : SpatialCanonicalWitness g' eps C1 C2 x', W.capTubeHasNeckChart eps := by
  subst hPQ
  cases eq_of_heq hg
  cases eq_of_heq hx
  exact Iff.rfl

private theorem mem_stageDomain_of_le (H : ObservedHistory.{u}) (k : Fin (H.eventCount + 1))
    {τ v : ℝ} (hv : v ∈ H.stageDomain k) (h1 : H.time k ≤ τ) (h2 : τ ≤ v) :
    τ ∈ H.stageDomain k := by
  cases k using Fin.lastCases with
  | last =>
    simp only [stageDomain, Fin.lastCases_last, Set.mem_Icc] at hv ⊢
    exact ⟨h1, h2.trans hv.2⟩
  | cast i =>
    simp only [stageDomain, Fin.lastCases_castSucc, Set.mem_Ico] at hv ⊢
    exact ⟨h1, h2.trans_lt hv.2⟩

private theorem stageMetric_heq_of_idx (H : ObservedHistory.{u}) {i i' : Fin (H.eventCount + 1)}
    (h : i = i') (τ : ℝ) : HEq (H.stageMetric i τ) (H.stageMetric i' τ) := by
  subst h
  rfl

theorem activeStage_restrict_eq (R : (K'.restrict a).SamePresentation K)
    (v : Icc (0 : ℝ) K.horizon) (t : Icc (0 : ℝ) (K'.restrict a).horizon)
    (hvt : (t : ℝ) = v) :
    Fin.cast (congrArg (· + 1) R.count_eq) ((K'.restrict a).activeStage t) = K.activeStage v := by
  have h := SamePresentation.activeStage (K'.restrict a) R t
  rw [h]
  congr 1
  exact Subtype.ext hvt

theorem activeStage_restrict_eq_castLE (t : Icc (0 : ℝ) (K'.restrict a).horizon)
    (v' : Icc (0 : ℝ) K'.horizon) (hvt : (t : ℝ) = v') :
    Fin.castLE (Nat.add_le_add_right (Nat.le_of_lt_succ (K'.activeStage a).isLt) 1)
      ((K'.restrict a).activeStage t) = K'.activeStage v' := by
  rw [K'.restrict_activeStage a t]
  congr 1
  exact Subtype.ext hvt

theorem stageAt_restrict_eq (R : (K'.restrict a).SamePresentation K)
    (v : Icc (0 : ℝ) K.horizon) (v' : Icc (0 : ℝ) K'.horizon) (hvv : (v' : ℝ) = v) :
    K.stageAt v = K'.stageAt v' := by
  let t : Icc (0 : ℝ) (K'.restrict a).horizon := ⟨v, v.2.1, v.2.2.trans R.horizon_eq.symm.le⟩
  have h1 := K'.restrict_stageAt a t
  have h2 := R.stage_eq ((K'.restrict a).activeStage t)
  have h3 := congrArg K.stage (activeStage_restrict_eq R v t rfl)
  have h4 : K'.stageAt ⟨t.1, t.2.1, t.2.2.trans a.2.2⟩ = K'.stageAt v' :=
    congrArg K'.stageAt (Subtype.ext hvv.symm)
  exact (h3.symm.trans h2.symm).trans (h1.trans h4)

theorem stageMetric_restrict_heq (R : (K'.restrict a).SamePresentation K)
    (v : Icc (0 : ℝ) K.horizon) (v' : Icc (0 : ℝ) K'.horizon) (hvv : (v' : ℝ) = v) {τ : ℝ}
    (hτ1 : K.time (K.activeStage v) ≤ τ) (hτ2 : τ ≤ v) :
    HEq (K.stageMetric (K.activeStage v) τ) (K'.stageMetric (K'.activeStage v') τ) := by
  let t : Icc (0 : ℝ) (K'.restrict a).horizon := ⟨v, v.2.1, v.2.2.trans R.horizon_eq.symm.le⟩
  have htime : (K'.restrict a).time ((K'.restrict a).activeStage t) = K.time (K.activeStage v) := by
    rw [R.time_eq, activeStage_restrict_eq R v t rfl]
  have hdom : τ ∈ (K'.restrict a).stageDomain ((K'.restrict a).activeStage t) :=
    mem_stageDomain_of_le _ _ ((K'.restrict a).activeStage_mem t) (htime ▸ hτ1) hτ2
  have h1 := R.metric_heq _ τ hdom
  have h2 := K'.restrict_stageMetric a _ τ hdom
  have h3 := stageMetric_heq_of_idx K (activeStage_restrict_eq R v t rfl) τ
  have h4 := stageMetric_heq_of_idx K' (activeStage_restrict_eq_castLE (a := a) t v' hvv.symm) τ
  exact (h3.symm.trans (h1.symm.trans h2)).trans h4

theorem time_activeStage_restrict_eq (R : (K'.restrict a).SamePresentation K)
    (v : Icc (0 : ℝ) K.horizon) (v' : Icc (0 : ℝ) K'.horizon) (hvv : (v' : ℝ) = v) :
    K.time (K.activeStage v) = K'.time (K'.activeStage v') := by
  let t : Icc (0 : ℝ) (K'.restrict a).horizon := ⟨v, v.2.1, v.2.2.trans R.horizon_eq.symm.le⟩
  have h1 := R.time_eq ((K'.restrict a).activeStage t)
  rw [activeStage_restrict_eq R v t rfl] at h1
  rw [← activeStage_restrict_eq_castLE (a := a) t v' hvv.symm]
  exact h1.symm

theorem metricScalarAt_restrict_eq (R : (K'.restrict a).SamePresentation K)
    (v : Icc (0 : ℝ) K.horizon) (v' : Icc (0 : ℝ) K'.horizon) (hvv : (v' : ℝ) = v) {τ : ℝ}
    (hτ1 : K.time (K.activeStage v) ≤ τ) (hτ2 : τ ≤ v)
    {z : (K.stageAt v).Carrier} {z' : (K'.stageAt v').Carrier} (hz : HEq z z') :
    metricScalarAt (K.stageMetric (K.activeStage v) τ) z =
      metricScalarAt (K'.stageMetric (K'.activeStage v') τ) z' :=
  scalar_congr_heq (stageAt_restrict_eq R v v' hvv)
    (stageMetric_restrict_heq R v v' hvv hτ1 hτ2) hz

theorem derivWithin_restrict_eq (R : (K'.restrict a).SamePresentation K)
    (v : Icc (0 : ℝ) K.horizon) (v' : Icc (0 : ℝ) K'.horizon) (hvv : (v' : ℝ) = v)
    (hage : K.time (K.activeStage v) < v)
    {z : (K.stageAt v).Carrier} {z' : (K'.stageAt v').Carrier} (hz : HEq z z') :
    derivWithin (fun τ => metricScalarAt (K.stageMetric (K.activeStage v) τ) z)
        (Iic (v : ℝ)) v =
      derivWithin (fun τ => metricScalarAt (K'.stageMetric (K'.activeStage v') τ) z')
        (Iic (v' : ℝ)) v' := by
  rw [hvv]
  have hev : (fun τ => metricScalarAt (K.stageMetric (K.activeStage v) τ) z) =ᶠ[𝓝[≤] (v : ℝ)]
      (fun τ => metricScalarAt (K'.stageMetric (K'.activeStage v') τ) z') := by
    filter_upwards [Ioc_mem_nhdsLE hage] with τ hτ
    exact metricScalarAt_restrict_eq R v v' hvv hτ.1.le hτ.2 hz
  exact hev.derivWithin_eq (metricScalarAt_restrict_eq R v v' hvv hage.le le_rfl hz)

theorem exists_spatialCanonicalWitness_restrict_iff (R : (K'.restrict a).SamePresentation K)
    (v : Icc (0 : ℝ) K.horizon) (v' : Icc (0 : ℝ) K'.horizon) (hvv : (v' : ℝ) = v)
    {z : (K.stageAt v).Carrier} {z' : (K'.stageAt v').Carrier} (hz : HEq z z')
    {eps C1 C2 : ℝ} :
    (∃ W : SpatialCanonicalWitness (K.stageMetric (K.activeStage v) v) eps C1 C2 z,
        W.capTubeHasNeckChart eps) ↔
      ∃ W : SpatialCanonicalWitness (K'.stageMetric (K'.activeStage v') v') eps C1 C2 z',
        W.capTubeHasNeckChart eps := by
  rw [hvv]
  exact spatial_iff_heq (stageAt_restrict_eq R v v' hvv)
    (stageMetric_restrict_heq R v v' hvv (K.activeStage_time_le v) le_rfl) hz

theorem horizon_le_of_samePresentation_restrict (R : (K'.restrict a).SamePresentation K) :
    K.horizon ≤ K'.horizon :=
  R.horizon_eq.symm.le.trans a.2.2

theorem hasSpatialCanonicalTimeControl_of_samePresentation_restrict
    (R : (K'.restrict a).SamePresentation K)
    {v : Icc (0 : ℝ) K.horizon} {v' : Icc (0 : ℝ) K'.horizon} (hvv : (v' : ℝ) = v)
    {z : (K.stageAt v).Carrier} {z' : (K'.stageAt v').Carrier} (hz : HEq z z')
    {eps C1 C2 : ℝ} {Ctime : ℝ≥0}
    (h : K'.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v' z') :
    K.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z := by
  refine ⟨(exists_spatialCanonicalWitness_restrict_iff R v v' hvv hz).mpr h.1, fun hage hlt => ?_⟩
  have hlt' : (v' : ℝ) < K'.horizon := by
    rw [hvv]
    exact hlt.trans_le (horizon_le_of_samePresentation_restrict R)
  have h2 := h.2 (by rw [hvv, ← time_activeStage_restrict_eq R v v' hvv]; exact hage) hlt'
  rw [hvv] at h2
  rw [derivWithin_restrict_eq R v v' hvv hage hz, metricScalarAt_restrict_eq R v v' hvv hage.le le_rfl hz]
  rw [hvv]
  exact h2

theorem hasSpatialCanonicalTimeControl_restrict_iff
    (R : (K'.restrict a).SamePresentation K)
    {v : Icc (0 : ℝ) K.horizon} {v' : Icc (0 : ℝ) K'.horizon} (hvv : (v' : ℝ) = v)
    {z : (K.stageAt v).Carrier} {z' : (K'.stageAt v').Carrier} (hz : HEq z z')
    (hv : (v : ℝ) < K.horizon) {eps C1 C2 : ℝ} {Ctime : ℝ≥0} :
    K.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v z ↔
      K'.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v' z' := by
  refine ⟨fun h => ?_,
    fun h => hasSpatialCanonicalTimeControl_of_samePresentation_restrict R hvv hz h⟩
  refine ⟨(exists_spatialCanonicalWitness_restrict_iff R v v' hvv hz).mp h.1, fun hage _ => ?_⟩
  have hage' : K.time (K.activeStage v) < v := by
    rw [time_activeStage_restrict_eq R v v' hvv]
    rw [hvv] at hage
    exact hage
  have h2 := h.2 hage' hv
  have e1 := derivWithin_restrict_eq R v v' hvv hage' hz
  rw [hvv] at e1
  have e2 := metricScalarAt_restrict_eq R v v' hvv hage'.le le_rfl hz
  rw [hvv, ← e1, ← e2]
  exact h2

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
end CompatibilityChain

noncomputable section
open Set

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory

variable {H K L : EventData.ObservedHistory.{u}}

def _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.IsPrefixOf (H K : EventData.ObservedHistory.{u}) : Prop :=
  ∃ h : H.horizon ≤ K.horizon,
    (K.restrict ⟨H.horizon, H.horizon_nonneg, h⟩).SamePresentation H

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.IsPrefixOf.horizon_le (h : H.IsPrefixOf K) : H.horizon ≤ K.horizon := h.choose

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.IsPrefixOf.presentation (h : H.IsPrefixOf K) :
    (K.restrict ⟨H.horizon, H.horizon_nonneg, h.horizon_le⟩).SamePresentation H :=
  h.choose_spec

@[refl] protected theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.IsPrefixOf.refl (H : EventData.ObservedHistory.{u}) : H.IsPrefixOf H :=
  ⟨le_rfl, H.restrict_self⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.restrict_isPrefixOf (H : EventData.ObservedHistory.{u})
    (t : Icc (0 : ℝ) H.horizon) : (H.restrict t).IsPrefixOf H :=
  ⟨t.2.2, EventData.ObservedHistory.SamePresentation.refl _⟩

@[trans] protected theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.IsPrefixOf.trans (h : H.IsPrefixOf K) (k : K.IsPrefixOf L) :
    H.IsPrefixOf L := by
  rcases h with ⟨hHK, R⟩
  rcases k with ⟨hKL, S⟩
  let b : Icc (0 : ℝ) L.horizon := ⟨K.horizon, K.horizon_nonneg, hKL⟩
  let a : Icc (0 : ℝ) (L.restrict b).horizon :=
    ⟨H.horizon, H.horizon_nonneg, hHK⟩
  refine ⟨hHK.trans hKL, ?_⟩
  exact ((L.restrict_restrict b a).symm.trans
    (EventData.ObservedHistory.SamePresentation.restrict (L.restrict b) S a)).trans R

protected theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.IsPrefixOf.antisymm (h : H.IsPrefixOf K) (k : K.IsPrefixOf H) :
    H.SamePresentation K := by
  have he : H.horizon = K.horizon := le_antisymm h.horizon_le k.horizon_le
  have ht : (⟨H.horizon, H.horizon_nonneg, h.horizon_le⟩ : Icc (0 : ℝ) K.horizon) =
      ⟨K.horizon, K.horizon_nonneg, le_rfl⟩ := Subtype.ext he
  have R := h.presentation
  rw [ht] at R
  exact R.symm.trans K.restrict_self

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.SamePresentation.eventTimes_eq (R : H.SamePresentation K) :
    H.eventTimes = K.eventTimes := by
  ext t
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨Fin.cast R.count_eq i, ?_⟩
    exact (R.time_eq i.succ).symm
  · rintro ⟨i, rfl⟩
    refine ⟨Fin.cast R.count_eq.symm i, ?_⟩
    exact (R.symm.time_eq i.succ).symm

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.IsPrefixOf.eventTimes (h : H.IsPrefixOf K) :
    H.eventTimes = K.eventTimes ∩ Ioc 0 H.horizon :=
  h.presentation.eventTimes_eq.symm.trans (K.restrict_eventTimes _)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.SamePresentation.stageAt_eq (R : H.SamePresentation K)
    (t : Icc (0 : ℝ) H.horizon) :
    H.stageAt t = K.stageAt
      ⟨t.1, t.2.1, by rw [← R.horizon_eq]; exact t.2.2⟩ := by
  have hstage := R.stage_eq (H.activeStage t)
  rw [EventData.ObservedHistory.SamePresentation.activeStage H R t] at hstage
  exact hstage

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.IsPrefixOf.stageAt_eq (h : H.IsPrefixOf K)
    (t : Icc (0 : ℝ) H.horizon) :
    H.stageAt t = K.stageAt ⟨t.1, t.2.1, t.2.2.trans h.horizon_le⟩ := by
  let b : Icc (0 : ℝ) K.horizon := ⟨H.horizon, H.horizon_nonneg, h.horizon_le⟩
  exact (EventData.ObservedHistory.SamePresentation.stageAt_eq h.presentation.symm t).trans
    (K.restrict_stageAt b ⟨t.1, t.2⟩)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.SamePresentation.sliceMetric_heq (R : H.SamePresentation K)
    (t : Icc (0 : ℝ) H.horizon) :
    HEq (H.stageMetric (H.activeStage t) t.1)
      (K.stageMetric (K.activeStage
        ⟨t.1, t.2.1, by rw [← R.horizon_eq]; exact t.2.2⟩) t.1) := by
  have hm := R.metric_heq (H.activeStage t) t.1 (H.activeStage_mem t)
  rw [EventData.ObservedHistory.SamePresentation.activeStage H R t] at hm
  exact hm

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.IsPrefixOf.sliceMetric_heq (h : H.IsPrefixOf K)
    (t : Icc (0 : ℝ) H.horizon) :
    HEq (H.stageMetric (H.activeStage t) t.1)
      (K.stageMetric (K.activeStage ⟨t.1, t.2.1, t.2.2.trans h.horizon_le⟩) t.1) := by
  let b : Icc (0 : ℝ) K.horizon := ⟨H.horizon, H.horizon_nonneg, h.horizon_le⟩
  exact (EventData.ObservedHistory.SamePresentation.sliceMetric_heq h.presentation.symm t).trans
    (K.restrict_sliceMetric b ⟨t.1, t.2⟩)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.empty_absorbing (H : EventData.ObservedHistory.{u})
    (a b : Icc (0 : ℝ) H.horizon) (hab : a.1 ≤ b.1)
    [IsEmpty (H.stageAt a).Carrier] : IsEmpty (H.stageAt b).Carrier := by
  have ha := H.empty_stage_is_last (H.activeStage a)
  have hab' : H.activeStage a ≤ H.activeStage b := H.activeStage_mono hab
  have hb : H.activeStage b = Fin.last H.eventCount := by
    apply le_antisymm (Fin.le_last _)
    simpa only [ha] using hab'
  change IsEmpty (H.stage (H.activeStage b)).Carrier
  rw [hb, ← ha]
  exact inferInstanceAs (IsEmpty (H.stageAt a).Carrier)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.no_event_after_empty (H : EventData.ObservedHistory.{u})
    (a : Icc (0 : ℝ) H.horizon) [IsEmpty (H.stageAt a).Carrier]
    {s : ℝ} (hs : s ∈ H.eventTimes) : s ≤ a.1 := by
  obtain ⟨i, rfl⟩ := hs
  have ha := H.empty_stage_is_last (H.activeStage a)
  have ht := H.activeStage_time_le a
  rw [ha] at ht
  exact (H.time_strictMono.monotone (Fin.le_last i.succ)).trans ht

end ObservedHistory

namespace InitialIdentification

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
variable {H K L : EventData.ObservedHistory.{u}}

def IsPrefixOf (A : InitialIdentification P g H) (B : InitialIdentification P g K) : Prop :=
  H.IsPrefixOf K ∧ HEq A.map B.map

@[refl] protected theorem IsPrefixOf.refl (A : InitialIdentification P g H) : A.IsPrefixOf A :=
  ⟨EventData.ObservedHistory.IsPrefixOf.refl H, HEq.rfl⟩

@[trans] protected theorem IsPrefixOf.trans
    {A : InitialIdentification P g H} {B : InitialIdentification P g K}
    {C : InitialIdentification P g L} (h : A.IsPrefixOf B) (k : B.IsPrefixOf C) :
    A.IsPrefixOf C := ⟨h.1.trans k.1, h.2.trans k.2⟩

protected theorem IsPrefixOf.antisymm
    {A : InitialIdentification P g H} {B : InitialIdentification P g K}
    (h : A.IsPrefixOf B) (k : B.IsPrefixOf A) :
    H.SamePresentation K ∧ HEq A.map B.map := ⟨h.1.antisymm k.1, h.2⟩

theorem restrict_isPrefixOf (A : InitialIdentification P g H)
    (t : Icc (0 : ℝ) H.horizon) : (A.restrict t).IsPrefixOf A :=
  ⟨H.restrict_isPrefixOf t, HEq.rfl⟩

end InitialIdentification

end DifferentialGeometry.RicciFlow.Surgery.Topology
