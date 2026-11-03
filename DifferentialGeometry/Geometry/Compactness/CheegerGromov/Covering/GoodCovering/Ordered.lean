module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.ProperSpace
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Basic
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.Proper
public import DifferentialGeometry.Topology.MetricSpace.OrderedNet

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry
namespace CheegerGromovCompactness
namespace OrderedNet

open Metric Set
open scoped Bundle _root_.Manifold ContDiff

variable {M : Type*} [MetricSpace M] [ProperSpace M]

omit [ProperSpace M] in
theorem isClosed_availSet (O : M) {lam : ℝ → ℝ} (hlam : Continuous lam) (U : Set M) :
    IsClosed (Metric.OrderedNet.availSet O lam U) :=
  Metric.OrderedNet.isClosed_availSet O hlam U

theorem exists_min_dist_base (O : M) {S : Set M} (hScl : IsClosed S) (hSne : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, dist x O ≤ dist y O :=
  Metric.OrderedNet.exists_min_dist_base O hScl hSne

theorem O_mem_netList (O : M) (lam : ℝ → ℝ) (hlam : Continuous lam) (α : ℕ) :
    O ∈ Metric.OrderedNet.netList O lam hlam α := by
  apply Metric.OrderedNet.O_mem_netList

theorem netList_succ_spec (O : M) (lam : ℝ → ℝ) (hlam : Continuous lam) (α : ℕ)
    (h : (Metric.OrderedNet.availSet O lam (Metric.OrderedNet.forbidden O lam (Metric.OrderedNet.netList O lam hlam α))).Nonempty) :
    ∃ x, Metric.OrderedNet.netList O lam hlam (α + 1) = Metric.OrderedNet.netList O lam hlam α ++ [x] ∧
      x ∈ Metric.OrderedNet.availSet O lam (Metric.OrderedNet.forbidden O lam (Metric.OrderedNet.netList O lam hlam α)) ∧
      (∀ y ∈ Metric.OrderedNet.availSet O lam (Metric.OrderedNet.forbidden O lam (Metric.OrderedNet.netList O lam hlam α)), dist x O ≤ dist y O) := by
  apply Metric.OrderedNet.netList_succ_spec
  all_goals assumption

theorem netList_ballsDisjoint (O : M) (lam : ℝ → ℝ) (hlam : Continuous lam) (α : ℕ) :
    Metric.OrderedNet.ballsDisjoint O lam (Metric.OrderedNet.netList O lam hlam α) := by
  apply Metric.OrderedNet.netList_ballsDisjoint

@[simp] theorem netList_zero (O : M) (lam : ℝ → ℝ) (hlam : Continuous lam) :
    Metric.OrderedNet.netList O lam hlam 0 = [O] := rfl

theorem netList_succ_stop (O : M) (lam : ℝ → ℝ) (hlam : Continuous lam) (α : ℕ)
    (h : ¬ (Metric.OrderedNet.availSet O lam (Metric.OrderedNet.forbidden O lam (Metric.OrderedNet.netList O lam hlam α))).Nonempty) :
    Metric.OrderedNet.netList O lam hlam (α + 1) = Metric.OrderedNet.netList O lam hlam α := by
  apply Metric.OrderedNet.netList_succ_stop
  all_goals assumption

theorem mem_netList_succ (O : M) (lam : ℝ → ℝ) (hlam : Continuous lam) (α : ℕ)
    {a : M} (ha : a ∈ Metric.OrderedNet.netList O lam hlam α) : a ∈ Metric.OrderedNet.netList O lam hlam (α + 1) := by
  apply Metric.OrderedNet.mem_netList_succ
  all_goals assumption

omit [ProperSpace M] in
theorem meets_of_not_avail (O : M) (lam : ℝ → ℝ) {l : List M} {p : M}
    (hp : p ∉ Metric.OrderedNet.availSet O lam (Metric.OrderedNet.forbidden O lam l)) :
    ∃ c ∈ l,
      ¬ Disjoint (Metric.ball p (lam (dist p O))) (Metric.ball c (lam (dist c O))) := by
  apply Metric.OrderedNet.meets_of_not_avail
  all_goals assumption

omit [ProperSpace M] in
theorem dist_lt_two_lam {lam : ℝ → ℝ} (hanti : Antitone lam) {O p c : M}
    (hcd : dist c O ≤ dist p O)
    (hmeet : ¬ Disjoint (Metric.ball p (lam (dist p O))) (Metric.ball c (lam (dist c O)))) :
    dist p c < 2 * lam (dist c O) := by
  apply Metric.OrderedNet.dist_lt_two_lam
  all_goals assumption

theorem netList_cover (O : M) {lam : ℝ → ℝ} (hlam : Continuous lam) (hanti : Antitone lam)
    (p : M) :
    ∀ α : ℕ,
      (Metric.OrderedNet.availSet O lam (Metric.OrderedNet.forbidden O lam (Metric.OrderedNet.netList O lam hlam α)) = ∅ ∨
        ∃ c ∈ Metric.OrderedNet.netList O lam hlam α, dist p O < dist c O) →
      ∃ c ∈ Metric.OrderedNet.netList O lam hlam α,
        dist c O ≤ dist p O ∧ dist p c < 2 * lam (dist c O) := by
  apply Metric.OrderedNet.netList_cover
  all_goals assumption

omit [ProperSpace M] in
theorem availSet_antitone (O : M) (lam : ℝ → ℝ) {U V : Set M} (hUV : U ⊆ V) :
    Metric.OrderedNet.availSet O lam V ⊆ Metric.OrderedNet.availSet O lam U := by
  apply Metric.OrderedNet.availSet_antitone
  all_goals assumption

omit [ProperSpace M] in
theorem forbidden_mono (O : M) (lam : ℝ → ℝ) {l l' : List M} (h : ∀ a ∈ l, a ∈ l') :
    Metric.OrderedNet.forbidden O lam l ⊆ Metric.OrderedNet.forbidden O lam l' := by
  apply Metric.OrderedNet.forbidden_mono
  all_goals assumption

theorem availSet_succ_subset (O : M) (lam : ℝ → ℝ) (hlam : Continuous lam) (α : ℕ) :
    Metric.OrderedNet.availSet O lam (Metric.OrderedNet.forbidden O lam (Metric.OrderedNet.netList O lam hlam (α + 1))) ⊆
      Metric.OrderedNet.availSet O lam (Metric.OrderedNet.forbidden O lam (Metric.OrderedNet.netList O lam hlam α)) := by
  apply Metric.OrderedNet.availSet_succ_subset

theorem netList_dist_le_avail (O : M) (lam : ℝ → ℝ) (hlam : Continuous lam) (α : ℕ) :
    ∀ c ∈ Metric.OrderedNet.netList O lam hlam α,
      ∀ y ∈ Metric.OrderedNet.availSet O lam (Metric.OrderedNet.forbidden O lam (Metric.OrderedNet.netList O lam hlam α)),
        dist c O ≤ dist y O := by
  apply Metric.OrderedNet.netList_dist_le_avail

theorem netList_sorted (O : M) (lam : ℝ → ℝ) (hlam : Continuous lam) (α : ℕ) :
    (Metric.OrderedNet.netList O lam hlam α).Pairwise fun a b => dist a O ≤ dist b O := by
  apply Metric.OrderedNet.netList_sorted

theorem netList_separated (O : M) {lam : ℝ → ℝ} (hlam : Continuous lam)
    (hanti : Antitone lam) (hpos : ∀ s : ℝ, 0 < lam s) (α : ℕ)
    {x y : M} (hx : x ∈ Metric.OrderedNet.netList O lam hlam α) (hy : y ∈ Metric.OrderedNet.netList O lam hlam α)
    (hxy : x ≠ y) {r : ℝ} (hxr : dist x O ≤ r) :
    lam r ≤ dist x y := by
  apply Metric.OrderedNet.netList_separated
  all_goals assumption

theorem netList_count_le (O : M) {lam : ℝ → ℝ} (hlam : Continuous lam)
    (hanti : Antitone lam) (hpos : ∀ s : ℝ, 0 < lam s) {A : ℝ → ℕ}
    (pack : ∀ (r : ℝ) (J : Finset M), (∀ x ∈ J, dist x O ≤ r) →
      (∀ x ∈ J, ∀ y ∈ J, x ≠ y → lam r ≤ dist x y) → J.card ≤ A r)
    (α : ℕ) (r : ℝ) (J : Finset M)
    (hJl : ∀ x ∈ J, x ∈ Metric.OrderedNet.netList O lam hlam α)
    (hJr : ∀ x ∈ J, dist x O ≤ r) :
    J.card ≤ A r := by
  apply Metric.OrderedNet.netList_count_le
  all_goals assumption

theorem netList_dist_ge (O : M) {lam : ℝ → ℝ} (hlam : Continuous lam)
    (hanti : Antitone lam) (hpos : ∀ s : ℝ, 0 < lam s) (α : ℕ)
    {c : M} (hc : c ∈ Metric.OrderedNet.netList O lam hlam α) (hcO : c ≠ O) :
    lam 0 ≤ dist c O := by
  apply Metric.OrderedNet.netList_dist_ge
  all_goals assumption

theorem netList_dist_le (O : M) {lam : ℝ → ℝ} (hlam : Continuous lam)
    (hanti : Antitone lam) (hpos : ∀ s : ℝ, 0 < lam s)
    (hint : ∀ p : M, ∀ t : ℝ, 0 ≤ t → t ≤ dist p O → ∃ q : M, dist q O = t)
    (α : ℕ) : ∀ c ∈ Metric.OrderedNet.netList O lam hlam α, dist c O ≤ 2 * lam 0 * (α : ℝ) := by
  apply Metric.OrderedNet.netList_dist_le
  all_goals assumption

theorem netList_disjoint_of_le (O : M) {lam lam' : ℝ → ℝ} (hlam : Continuous lam)
    (hle : ∀ s : ℝ, lam' s ≤ lam s) (α : ℕ) :
    (Metric.OrderedNet.netList O lam hlam α).Pairwise fun a b =>
      Disjoint (Metric.ball a (lam' (dist a O))) (Metric.ball b (lam' (dist b O))) := by
  apply Metric.OrderedNet.netList_disjoint_of_le
  all_goals assumption

theorem netList_prefix (O : M) (lam : ℝ → ℝ) (hlam : Continuous lam) {α β : ℕ}
    (h : α ≤ β) : Metric.OrderedNet.netList O lam hlam α <+: Metric.OrderedNet.netList O lam hlam β := by
  apply Metric.OrderedNet.netList_prefix
  all_goals assumption

theorem netList_stall (O : M) (lam : ℝ → ℝ) (hlam : Continuous lam) {α β : ℕ} (h : α ≤ β)
    (hav : ¬ (Metric.OrderedNet.availSet O lam (Metric.OrderedNet.forbidden O lam (Metric.OrderedNet.netList O lam hlam α))).Nonempty) :
    Metric.OrderedNet.netList O lam hlam β = Metric.OrderedNet.netList O lam hlam α := by
  apply Metric.OrderedNet.netList_stall
  all_goals assumption

theorem netList_length_le (O : M) (lam : ℝ → ℝ) (hlam : Continuous lam) (α : ℕ) :
    (Metric.OrderedNet.netList O lam hlam α).length ≤ α + 1 := by
  apply Metric.OrderedNet.netList_length_le

theorem netList_length_eq_of_available (O : M) (lam : ℝ → ℝ) (hlam : Continuous lam) (α : ℕ)
    (h : ∀ γ < α, (Metric.OrderedNet.availSet O lam (Metric.OrderedNet.forbidden O lam (Metric.OrderedNet.netList O lam hlam γ))).Nonempty) :
    (Metric.OrderedNet.netList O lam hlam α).length = α + 1 := by
  apply Metric.OrderedNet.netList_length_eq_of_available
  all_goals assumption

theorem netList_alive_of_le (O : M) (lam : ℝ → ℝ) (hlam : Continuous lam) {γ β : ℕ}
    (h : γ ≤ β) (hβ : γ < (Metric.OrderedNet.netList O lam hlam β).length) :
    γ < (Metric.OrderedNet.netList O lam hlam γ).length := by
  apply Metric.OrderedNet.netList_alive_of_le
  all_goals assumption

theorem netList_nodup (O : M) {lam : ℝ → ℝ} (hlam : Continuous lam)
    (hpos : ∀ s : ℝ, 0 < lam s) (α : ℕ) : (Metric.OrderedNet.netList O lam hlam α).Nodup := by
  apply Metric.OrderedNet.netList_nodup
  all_goals assumption

theorem netCenter_eq (O : M) (lam : ℝ → ℝ) (hlam : Continuous lam) (α : ℕ) :
    Metric.OrderedNet.netCenter O lam hlam α = (Metric.OrderedNet.netList O lam hlam α)[α]? := rfl

theorem netCenter_zero (O : M) (lam : ℝ → ℝ) (hlam : Continuous lam) :
    Metric.OrderedNet.netCenter O lam hlam 0 = some O := rfl

theorem netCenter_lt_length (O : M) (lam : ℝ → ℝ) (hlam : Continuous lam) {α : ℕ}
    {x : M} (hx : Metric.OrderedNet.netCenter O lam hlam α = some x) :
    α < (Metric.OrderedNet.netList O lam hlam α).length := by
  apply Metric.OrderedNet.netCenter_lt_length
  all_goals assumption

theorem netRadius_of_center (O : M) (lam : ℝ → ℝ) (hlam : Continuous lam) (α : ℕ)
    {x : M} (hx : Metric.OrderedNet.netCenter O lam hlam α = some x) :
    Metric.OrderedNet.netRadius O lam hlam α = dist x O := by
  apply Metric.OrderedNet.netRadius_of_center
  all_goals assumption

theorem netCenter_mem (O : M) (lam : ℝ → ℝ) (hlam : Continuous lam) (α : ℕ) {x : M}
    (hx : Metric.OrderedNet.netCenter O lam hlam α = some x) : x ∈ Metric.OrderedNet.netList O lam hlam α := by
  apply Metric.OrderedNet.netCenter_mem
  all_goals assumption

theorem netRadius_mem (O : M) {lam : ℝ → ℝ} (hlam : Continuous lam)
    (hanti : Antitone lam) (hpos : ∀ s : ℝ, 0 < lam s)
    (hint : ∀ p : M, ∀ t : ℝ, 0 ≤ t → t ≤ dist p O → ∃ q : M, dist q O = t) (α : ℕ) :
    Metric.OrderedNet.netRadius O lam hlam α ∈ Set.Icc (0 : ℝ) (2 * lam 0 * (α : ℝ)) := by
  apply Metric.OrderedNet.netRadius_mem
  all_goals assumption

theorem netCenter_of_stage (O : M) (lam : ℝ → ℝ) (hlam : Continuous lam) {γ β : ℕ}
    (h : γ ≤ β) (hβ : γ < (Metric.OrderedNet.netList O lam hlam β).length) :
    Metric.OrderedNet.netCenter O lam hlam γ = (Metric.OrderedNet.netList O lam hlam β)[γ]? := by
  apply Metric.OrderedNet.netCenter_of_stage
  all_goals assumption

theorem netCenter_stable (O : M) (lam : ℝ → ℝ) (hlam : Continuous lam) {α β : ℕ}
    (h : α ≤ β) {x : M} (hx : Metric.OrderedNet.netCenter O lam hlam α = some x) :
    (Metric.OrderedNet.netList O lam hlam β)[α]? = some x := by
  apply Metric.OrderedNet.netCenter_stable
  all_goals assumption

theorem netCenter_ne (O : M) {lam : ℝ → ℝ} (hlam : Continuous lam)
    (hpos : ∀ s : ℝ, 0 < lam s) {α β : ℕ} (hαβ : α ≠ β) {x y : M}
    (hx : Metric.OrderedNet.netCenter O lam hlam α = some x) (hy : Metric.OrderedNet.netCenter O lam hlam β = some y) :
    x ≠ y := by
  apply Metric.OrderedNet.netCenter_ne
  all_goals assumption

theorem netCenter_disjoint (O : M) {lam : ℝ → ℝ} (hlam : Continuous lam)
    (hpos : ∀ s : ℝ, 0 < lam s) {α β : ℕ} (hαβ : α ≠ β) {x y : M}
    (hx : Metric.OrderedNet.netCenter O lam hlam α = some x) (hy : Metric.OrderedNet.netCenter O lam hlam β = some y) :
    Disjoint (Metric.ball x (lam (dist x O))) (Metric.ball y (lam (dist y O))) := by
  apply Metric.OrderedNet.netCenter_disjoint
  all_goals assumption

theorem netCenter_index_lt (O : M) {lam : ℝ → ℝ} (hlam : Continuous lam)
    (hanti : Antitone lam) (hpos : ∀ s : ℝ, 0 < lam s) {A : ℝ → ℕ}
    (pack : ∀ (r : ℝ) (J : Finset M), (∀ x ∈ J, dist x O ≤ r) →
      (∀ x ∈ J, ∀ y ∈ J, x ≠ y → lam r ≤ dist x y) → J.card ≤ A r)
    (α : ℕ) {x : M} (hx : Metric.OrderedNet.netCenter O lam hlam α = some x) {r : ℝ}
    (hxr : dist x O ≤ r) :
    α < A r := by
  exact Metric.OrderedNet.netCenter_index_lt O hlam hanti hpos pack α hx hxr

theorem netList_passes (O : M) {lam : ℝ → ℝ} (hlam : Continuous lam)
    (hanti : Antitone lam) (hpos : ∀ s : ℝ, 0 < lam s) {A : ℝ → ℕ}
    (pack : ∀ (r : ℝ) (J : Finset M), (∀ x ∈ J, dist x O ≤ r) →
      (∀ x ∈ J, ∀ y ∈ J, x ≠ y → lam r ≤ dist x y) → J.card ≤ A r)
    (r : ℝ) :
    ∃ α : ℕ, Metric.OrderedNet.availSet O lam (Metric.OrderedNet.forbidden O lam (Metric.OrderedNet.netList O lam hlam α)) = ∅ ∨
      ∃ c ∈ Metric.OrderedNet.netList O lam hlam α, r < dist c O := by
  apply Metric.OrderedNet.netList_passes
  all_goals assumption

end OrderedNet

section SeqInstantiation

universe u' uE' uH'

variable {E : Type uE'} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH'} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]
variable {X : PointedRiemannianSeq.{u', uE', uH'} (I := I)}

noncomputable def orderedNet (hd : InjectivityRadiusDecay (I := I) X) (D : Real)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k)) (k α : Nat) :
    List ((X.obj k).M) :=
  letI : MetricSpace (X.obj k).M := (P k).ms
  haveI : ProperSpace (X.obj k).M := (P k).proper
  Metric.OrderedNet.netList (X.obj k).basepoint (hd.lambda D) (hd.lambda_continuous D) α

omit [CompleteSpace E] in
theorem ProperMetricOn.dist_eq (hd : InjectivityRadiusDecay (I := I) X)
    (hre : hd.RealizesDistance) (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (k : Nat) (x y : (X.obj k).M) :
    (letI : MetricSpace (X.obj k).M := (P k).ms
     dist x y) = hd.dist k x y := by
  have h1 := (P k).realizes x y
  have h2 := hre.edist_eq k x y
  rw [h1] at h2
  exact (ENNReal.ofReal_eq_ofReal_iff
    (letI : MetricSpace (X.obj k).M := (P k).ms
     dist_nonneg) (hre.dist_nonneg k x y)).mp h2

omit [CompleteSpace E] in
theorem packingBound_pack (hd : InjectivityRadiusDecay (I := I) X)
    (hre : hd.RealizesDistance) {D : Real} (pb : hd.PackingBound D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k)) (k : Nat) :
    letI : MetricSpace (X.obj k).M := (P k).ms
    ∀ (r : Real) (J : Finset ((X.obj k).M)),
      (∀ x ∈ J, dist x (X.obj k).basepoint ≤ r) →
      (∀ x ∈ J, ∀ y ∈ J, x ≠ y → hd.lambda D r ≤ dist x y) → J.card ≤ pb.A r := by
  let : MetricSpace (X.obj k).M := (P k).ms
  intro r J hJr hJsep
  refine pb.card_le k r J (fun x hx => ?_) (fun x hx y hy hxy => ?_)
  · rw [← ProperMetricOn.dist_eq hd hre P k]
    exact hJr x hx
  · rw [← ProperMetricOn.dist_eq hd hre P k]
    exact hJsep x hx y hy hxy

end SeqInstantiation

end CheegerGromovCompactness
end DifferentialGeometry
