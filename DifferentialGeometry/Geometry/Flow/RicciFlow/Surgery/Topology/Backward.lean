module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction

@[expose] public section

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

structure BackwardPointTrace (H : ObservedHistory.{u})
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (endpoint : (H.stage last).Carrier) where
  point : (j : Fin (H.eventCount + 1)) → first ≤ j → j ≤ last → (H.stage j).Carrier
  endpoint_eq : point last hle le_rfl = endpoint
  crossing : ∀ i : Fin H.eventCount, ∀ hf : first ≤ i.castSucc, ∀ hl : i.succ ≤ last,
    (H.event i).RegularCrossing
      (point i.castSucc hf ((Fin.castSucc_lt_succ (i := i)).le.trans hl))
      (point i.succ (hf.trans (Fin.castSucc_lt_succ (i := i)).le) hl)

namespace BackwardPointTrace

variable {H : ObservedHistory.{u}} {first last : Fin (H.eventCount + 1)}
    {hle : first ≤ last} {endpoint : (H.stage last).Carrier}

theorem point_unique (A B : BackwardPointTrace H first last hle endpoint) :
    ∀ j : Fin (H.eventCount + 1), ∀ hf : first ≤ j, ∀ hl : j ≤ last,
      A.point j hf hl = B.point j hf hl := by
  intro j
  induction j using Fin.reverseInduction with
  | last =>
    intro hf hl
    have he : last = Fin.last H.eventCount := le_antisymm (Fin.le_last _) hl
    subst last
    exact A.endpoint_eq.trans B.endpoint_eq.symm
  | cast i ih =>
    intro hf hl
    by_cases he : i.castSucc = last
    · subst last
      exact A.endpoint_eq.trans B.endpoint_eq.symm
    · have hs : i.succ ≤ last := by
        apply Fin.le_iff_val_le_val.mpr
        have hlt : i.castSucc < last := lt_of_le_of_ne hl he
        exact Nat.succ_le_iff.mpr hlt
      have hp := A.crossing i hf hs
      have hq := B.crossing i hf hs
      have hn := ih (hf.trans (Fin.castSucc_lt_succ (i := i)).le) hs
      rw [hn] at hp
      exact (H.event i).regularCrossing_left_unique hp hq

instance : Subsingleton (BackwardPointTrace H first last hle endpoint) := by
  constructor
  intro A B
  have hp : A.point = B.point := by
    funext j hf hl
    exact point_unique A B j hf hl
  cases A
  cases B
  cases hp
  rfl

def singleton (H : ObservedHistory.{u}) (j : Fin (H.eventCount + 1))
    (endpoint : (H.stage j).Carrier) : BackwardPointTrace H j j le_rfl endpoint where
  point k hk hk' := (congrArg (fun i => (H.stage i).Carrier) (le_antisymm hk' hk).symm) ▸ endpoint
  endpoint_eq := rfl
  crossing i hf hl := by
    have hlt := Fin.castSucc_lt_succ (i := i)
    exact False.elim ((not_lt_of_ge (hl.trans hf)) hlt)

theorem exists_restrict {a T tau : Icc (0 : ℝ) H.horizon} (haT : a ≤ T) (hatau : a ≤ tau)
    (htauT : tau ≤ T) {p : (H.stageAt T).Carrier}
    (tr : BackwardPointTrace H (H.activeStage a) (H.activeStage T)
      (H.activeStage_mono haT) p) :
    ∃ p' : (H.stageAt tau).Carrier,
      HEq p' (tr.point (H.activeStage tau) (H.activeStage_mono hatau)
        (H.activeStage_mono htauT)) ∧
      ∃ tr' : BackwardPointTrace H (H.activeStage a) (H.activeStage tau)
        (H.activeStage_mono hatau) p',
        ∀ (v : Icc (0 : ℝ) H.horizon) (hav : H.activeStage a ≤ H.activeStage v)
          (hvtau : H.activeStage v ≤ H.activeStage tau),
          HEq (tr'.point (H.activeStage v) hav hvtau)
            (tr.point (H.activeStage v) hav (hvtau.trans (H.activeStage_mono htauT))) := by
  refine ⟨tr.point (H.activeStage tau) (H.activeStage_mono hatau)
    (H.activeStage_mono htauT), ?_⟩
  refine ⟨HEq.rfl, ?_⟩
  let tr' : BackwardPointTrace H (H.activeStage a) (H.activeStage tau)
      (H.activeStage_mono hatau) (tr.point (H.activeStage tau) (H.activeStage_mono hatau)
        (H.activeStage_mono htauT)) :=
    { point := fun (j : Fin (H.eventCount + 1))
          (hf : H.activeStage a ≤ j) (hl : j ≤ H.activeStage tau) =>
        tr.point j hf (hl.trans (H.activeStage_mono htauT))
      endpoint_eq := by rfl
      crossing := fun (i : Fin H.eventCount)
          (hf : H.activeStage a ≤ i.castSucc) (hl : i.succ ≤ H.activeStage tau) =>
        tr.crossing i hf (hl.trans (H.activeStage_mono htauT)) }
  refine ⟨tr', ?_⟩
  intro v hav hvtau
  exact HEq.rfl

theorem rmNormSq_eq_of_stage_eq
    (A : BackwardPointTrace H first last hle endpoint) {j k : Fin (H.eventCount + 1)}
    (hjk : j = k) (hf : first ≤ j) (hl : j ≤ last) (hf' : first ≤ k) (hl' : k ≤ last)
    (v : ℝ) :
    Tensor0SBundle.normSq0S (H.stageMetric j v) (A.point j hf hl) 4
      (Geometry.Curvature.metricRm04At (H.stageMetric j v) (A.point j hf hl)) =
    Tensor0SBundle.normSq0S (H.stageMetric k v) (A.point k hf' hl') 4
      (Geometry.Curvature.metricRm04At (H.stageMetric k v) (A.point k hf' hl')) := by
  subst hjk
  rfl

end BackwardPointTrace

end DifferentialGeometry.RicciFlow.Surgery.Topology
