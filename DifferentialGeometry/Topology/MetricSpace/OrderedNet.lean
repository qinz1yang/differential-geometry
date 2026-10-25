import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.ProperSpace

set_option autoImplicit false

noncomputable section

open Metric Set

namespace Metric
namespace OrderedNet

variable {M : Type*} [MetricSpace M] [ProperSpace M]

def availSet (O : M) (lam : ℝ → ℝ) (U : Set M) : Set M :=
  {x | Disjoint (Metric.ball x (lam (dist x O))) U}

omit [ProperSpace M] in
theorem isClosed_availSet (O : M) {lam : ℝ → ℝ} (hlam : Continuous lam) (U : Set M) :
    IsClosed (availSet O lam U) := by
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · have : availSet O lam (∅ : Set M) = Set.univ := by ext x; simp [availSet]
    rw [this]; exact isClosed_univ
  have hset : availSet O lam U = {x | lam (dist x O) ≤ Metric.infDist x U} := by
    ext x
    simp only [availSet, Set.mem_ofPred_eq, Set.disjoint_left, Metric.mem_ball]
    constructor
    · intro h
      rw [Metric.le_infDist hUne]
      intro y hy
      rw [dist_comm x y]
      exact not_lt.mp (fun hlt => h hlt hy)
    · intro hle a ha haU
      have hax : Metric.infDist x U ≤ dist a x := by
        rw [dist_comm a x]; exact Metric.infDist_le_dist_of_mem haU
      linarith [le_trans hle hax]
  rw [hset]
  exact isClosed_le (hlam.comp (continuous_id.dist continuous_const))
    (Metric.continuous_infDist_pt U)

theorem exists_min_dist_base (O : M) {S : Set M} (hScl : IsClosed S) (hSne : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, dist x O ≤ dist y O := by
  obtain ⟨s₀, hs₀⟩ := hSne
  have hcpt : IsCompact (S ∩ Metric.closedBall O (dist s₀ O)) :=
    (isCompact_closedBall O (dist s₀ O)).inter_left hScl
  have hne : (S ∩ Metric.closedBall O (dist s₀ O)).Nonempty :=
    ⟨s₀, hs₀, Metric.mem_closedBall.mpr le_rfl⟩
  obtain ⟨x, ⟨hxS, hxball⟩, hxmin⟩ :=
    hcpt.exists_isMinOn hne ((continuous_id.dist continuous_const).continuousOn)
  refine ⟨x, hxS, fun y hyS => ?_⟩
  by_cases hy : y ∈ Metric.closedBall O (dist s₀ O)
  · exact hxmin ⟨hyS, hy⟩
  · rw [Metric.mem_closedBall, not_le] at hy
    have hx_le : dist x O ≤ dist s₀ O := Metric.mem_closedBall.mp hxball
    linarith

def forbidden (O : M) (lam : ℝ → ℝ) (prior : List M) : Set M :=
  ⋃ c ∈ prior, Metric.ball c (lam (dist c O))

open Classical in
def netList (O : M) (lam : ℝ → ℝ) (hlam : Continuous lam) : ℕ → List M
  | 0 => [O]
  | (α + 1) =>
      if h : (availSet O lam (forbidden O lam (netList O lam hlam α))).Nonempty then
        netList O lam hlam α ++
          [(exists_min_dist_base O
              (isClosed_availSet O hlam (forbidden O lam (netList O lam hlam α))) h).choose]
      else netList O lam hlam α

def ballsDisjoint (O : M) (lam : ℝ → ℝ) (l : List M) : Prop :=
  l.Pairwise fun a b =>
    Disjoint (Metric.ball a (lam (dist a O))) (Metric.ball b (lam (dist b O)))

noncomputable def netCenter (O : M) (lam : ℝ → ℝ) (hlam : Continuous lam) (α : ℕ) :
    Option M :=
  (netList O lam hlam α)[α]?

noncomputable def netRadius (O : M) (lam : ℝ → ℝ) (hlam : Continuous lam) (α : ℕ) : ℝ :=
  match netCenter O lam hlam α with
  | some x => dist x O
  | none => 0

end OrderedNet
end Metric
