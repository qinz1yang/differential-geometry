import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryIdentities
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalTimeControlPointSelection

noncomputable section
open Set

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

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
end DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.InitialIdentification

universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {H K : ObservedHistory.{u}}

theorem restrict_heq (A : InitialIdentification P g H)
    (B : InitialIdentification P g K) (hmap : HEq A.map B.map)
    (t : Icc (0 : ℝ) H.horizon) (s : Icc (0 : ℝ) K.horizon) :
    HEq (A.restrict t).map (B.restrict s).map := hmap

theorem restrict_restrict_map (A : InitialIdentification P g H)
    (a : Icc (0 : ℝ) H.horizon) (t : Icc (0 : ℝ) (H.restrict a).horizon) :
    ((A.restrict a).restrict t).map =
      (A.restrict ⟨t.1, t.2.1, t.2.2.trans a.2.2⟩).map := rfl

end DifferentialGeometry.RicciFlow.Surgery.Topology.InitialIdentification

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

universe u

open Filter
open scoped NNReal _root_.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn (SpatialCanonicalWitness)

variable {K K' : ObservedHistory.{u}} {a : Icc (0 : ℝ) K'.horizon}

private theorem scalar_congr_heq {P Q : OrientedThreeStage.{u}} (hPQ : P = Q) {g : P.Metric}
    {g' : Q.Metric} (hg : HEq g g') {x : P.Carrier} {x' : Q.Carrier} (hx : HEq x x') :
    metricScalarAt g x = metricScalarAt g' x' := by
  subst hPQ
  cases eq_of_heq hg
  cases eq_of_heq hx
  rfl

private theorem spatial_iff_heq {P Q : OrientedThreeStage.{u}} (hPQ : P = Q) {g : P.Metric}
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

end DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory
