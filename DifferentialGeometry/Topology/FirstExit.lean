module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace DifferentialGeometry

theorem exists_first_exit_frontier_of_not_mem_interior
    {X : Type*} [TopologicalSpace X] {K : Set X}
    {γ : Real → X} {b : Real} (hb : 0 < b)
    (hγ : ContinuousOn γ (Set.Icc 0 b))
    (hzero : γ 0 ∈ interior K) (hbK : γ b ∉ interior K) :
    ∃ t : Real, t ∈ Set.Ioc 0 b ∧
      (∀ s ∈ Set.Ico 0 t, γ s ∈ interior K) ∧ γ t ∈ frontier K := by
  let T := Set.Icc (0 : Real) b
  let : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
  let γT : T → X := fun t => γ t
  let B : Set T := γT ⁻¹' (interior K)ᶜ
  have hγT : Continuous γT := hγ.domRestrict
  have hBclosed : IsClosed B :=
    isOpen_interior.isClosed_compl.preimage hγT
  have hbB : (⟨b, by simp [T, hb.le]⟩ : T) ∈ B := by
    change γ b ∉ interior K
    exact hbK
  have hBne : B.Nonempty := ⟨⟨b, by simp [T, hb.le]⟩, hbB⟩
  obtain ⟨t, htB, htmin⟩ :=
    hBclosed.isCompact.exists_isMinOn hBne continuous_subtype_val.continuousOn
  have htNot : γ (t : Real) ∉ interior K := by
    simpa only [B, γT, Set.mem_preimage, Set.mem_compl_iff] using htB
  have htne : (t : Real) ≠ 0 := by
    intro ht
    apply htNot
    simpa only [ht] using hzero
  have htpos : (0 : Real) < t := lt_of_le_of_ne t.property.1 (Ne.symm htne)
  have hbefore : ∀ s ∈ Set.Ico (0 : Real) t, γ s ∈ interior K := by
    intro s hs
    by_contra hsNot
    let sT : T := ⟨s, hs.1, (le_of_lt hs.2).trans t.property.2⟩
    have hsB : sT ∈ B := by
      change γ s ∉ interior K
      exact hsNot
    exact (not_le_of_gt hs.2) (htmin hsB)
  have htClosure : (t : Real) ∈ closure (Set.Ico (0 : Real) t) := by
    rw [closure_Ico (Ne.symm htne)]
    exact ⟨htpos.le, le_rfl⟩
  have hcont : ContinuousWithinAt γ (Set.Ico (0 : Real) t) t :=
    (hγ t t.property).mono fun s hs =>
      ⟨hs.1, (le_of_lt hs.2).trans t.property.2⟩
  have htKclosure : γ t ∈ closure K :=
    hcont.mem_closure htClosure fun s hs => interior_subset (hbefore s hs)
  refine ⟨t, ⟨htpos, t.property.2⟩, hbefore, ?_⟩
  exact ⟨htKclosure, htNot⟩

theorem exists_first_exit_frontier
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsClosed K)
    {γ : Real → X} {b : Real} (hb : 0 < b)
    (hγ : ContinuousOn γ (Set.Icc 0 b))
    (hzero : γ 0 ∈ interior K) (hbK : γ b ∉ K) :
    ∃ t : Real, t ∈ Set.Ioc 0 b ∧
      (∀ s ∈ Set.Icc 0 t, γ s ∈ K) ∧ γ t ∈ frontier K := by
  obtain ⟨t, ht, hbefore, hfront⟩ :=
    exists_first_exit_frontier_of_not_mem_interior hb hγ hzero
      (fun h ↦ hbK (interior_subset h))
  refine ⟨t, ht, ?_, hfront⟩
  intro s hs
  by_cases hst : s = t
  · subst s
    exact hK.closure_eq ▸ frontier_subset_closure hfront
  · exact interior_subset (hbefore s ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩)

theorem exists_first_exit_edist_ge
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsClosed K)
    {p : X} {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (edist : X → X → ℝ≥0∞)
    (hball : {x : X | edist p x < ENNReal.ofReal R} ⊆ interior K)
    (htri : ∀ x y z : X, edist x z ≤ edist x y + edist y z)
    {γ : ℝ → X} (hγ : ContinuousOn γ (Set.Icc 0 T))
    (hstart : edist p (γ 0) < ENNReal.ofReal (R / 2))
    (hexit : γ T ∉ K) :
    ∃ τ ∈ Set.Ioc 0 T, (∀ t ∈ Set.Icc 0 τ, γ t ∈ K) ∧
      γ τ ∈ frontier K ∧ ENNReal.ofReal (R / 2) ≤ edist (γ 0) (γ τ) := by
  have hstartR : edist p (γ 0) < ENNReal.ofReal R :=
    hstart.trans_le (ENNReal.ofReal_le_ofReal (half_le_self hR.le))
  obtain ⟨τ, hτ, hstay, hfront⟩ :=
    exists_first_exit_frontier hK hT hγ (hball hstartR) hexit
  refine ⟨τ, hτ, hstay, hfront, ?_⟩
  apply le_of_not_gt
  intro hdist
  have hnear : edist p (γ τ) < ENNReal.ofReal R := by
    calc
      edist p (γ τ) ≤ edist p (γ 0) + edist (γ 0) (γ τ) := htri p (γ 0) (γ τ)
      _ < ENNReal.ofReal (R / 2) + ENNReal.ofReal (R / 2) :=
        ENNReal.add_lt_add hstart hdist
      _ = ENNReal.ofReal R := by
        rw [← ENNReal.ofReal_add (half_pos hR).le (half_pos hR).le, add_halves]
  exact hfront.2 (hball hnear)

theorem exists_first_exit_dist_ge
    {X : Type*} [PseudoMetricSpace X] {K : Set X} (hK : IsClosed K)
    {p : X} {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hball : Metric.ball p R ⊆ K)
    {γ : ℝ → X} (hγ : ContinuousOn γ (Set.Icc 0 T))
    (hstart : γ 0 ∈ Metric.ball p (R / 2)) (hexit : γ T ∉ K) :
    ∃ τ ∈ Set.Ioc 0 T, (∀ t ∈ Set.Icc 0 τ, γ t ∈ K) ∧
      γ τ ∈ frontier K ∧ R / 2 ≤ dist (γ 0) (γ τ) := by
  have hballInt : {x : X | ENNReal.ofReal (dist p x) < ENNReal.ofReal R} ⊆ interior K := by
    intro x hx
    exact interior_maximal hball Metric.isOpen_ball
      (Metric.mem_ball'.mpr ((ENNReal.ofReal_lt_ofReal_iff hR).mp hx))
  have htri : ∀ x y z : X, ENNReal.ofReal (dist x z) ≤
      ENNReal.ofReal (dist x y) + ENNReal.ofReal (dist y z) := by
    intro x y z
    rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg]
    exact ENNReal.ofReal_le_ofReal (dist_triangle x y z)
  have hstart' : ENNReal.ofReal (dist p (γ 0)) < ENNReal.ofReal (R / 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (half_pos hR)).mpr (Metric.mem_ball'.mp hstart)
  obtain ⟨τ, hτ, hstay, hfront, hdist⟩ :=
    exists_first_exit_edist_ge hK hR hT (fun x y => ENNReal.ofReal (dist x y))
      hballInt htri hγ hstart' hexit
  have hdistReal := hdist
  rw [ENNReal.ofReal_le_ofReal_iff (dist_nonneg)] at hdistReal
  exact ⟨τ, hτ, hstay, hfront, hdistReal⟩

open Set

theorem exists_first_exit_frontier_of_mem
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsClosed K)
    {γ : ℝ → X} {b : ℝ} (hb : 0 < b)
    (hγ : ContinuousOn γ (Icc 0 b)) (hzero : γ 0 ∈ K) (hbK : γ b ∉ K) :
    ∃ t : ℝ, t ∈ Ico 0 b ∧ (∀ s ∈ Icc 0 t, γ s ∈ K) ∧ γ t ∈ frontier K := by
  by_cases hzeroInt : γ 0 ∈ interior K
  · obtain ⟨t, ht, hbefore, hfront⟩ := exists_first_exit_frontier hK hb hγ hzeroInt hbK
    have htb : t < b := lt_of_le_of_ne ht.2 (by
      intro h
      subst t
      exact hbK (hbefore b ⟨hb.le, le_rfl⟩))
    exact ⟨t, ⟨ht.1.le, htb⟩, hbefore, hfront⟩
  · refine ⟨0, ⟨le_rfl, hb⟩, ?_, ⟨subset_closure hzero, hzeroInt⟩⟩
    intro s hs
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    simpa only [hs0] using hzero

theorem exists_frontier_pair_of_not_mem
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsClosed K)
    {γ : ℝ → X} {a b c : ℝ} (hγ : ContinuousOn γ (Icc a b))
    (haK : γ a ∈ K) (hbK : γ b ∈ K) (hc : c ∈ Icc a b) (hcK : γ c ∉ K) :
    ∃ s t : ℝ, s ∈ Ico a c ∧ t ∈ Ioc c b ∧ γ s ∈ frontier K ∧
      γ t ∈ frontier K ∧ (∀ u ∈ Icc a s, γ u ∈ K) ∧
        ∀ u ∈ Icc t b, γ u ∈ K := by
  have hac : a < c := lt_of_le_of_ne hc.1 (by
    intro h
    exact hcK (h ▸ haK))
  have hcb : c < b := lt_of_le_of_ne hc.2 (by
    intro h
    exact hcK (h.symm ▸ hbK))
  have hleft : ContinuousOn (fun u : ℝ => γ (a + u)) (Icc 0 (c - a)) :=
    hγ.comp (continuous_const.add continuous_id).continuousOn (by
      intro u hu
      constructor <;> linarith [hu.1, hu.2, hc.2])
  have hright : ContinuousOn (fun u : ℝ => γ (b - u)) (Icc 0 (b - c)) :=
    hγ.comp (continuous_const.sub continuous_id).continuousOn (by
      intro u hu
      constructor <;> linarith [hu.1, hu.2, hc.1])
  obtain ⟨s, hs, hbefore, hsfront⟩ := exists_first_exit_frontier_of_mem hK
    (sub_pos.mpr hac) hleft (by simpa using haK) (by simpa using hcK)
  obtain ⟨t, ht, hafter, htfront⟩ := exists_first_exit_frontier_of_mem hK
    (sub_pos.mpr hcb) hright (by simpa using hbK) (by simpa using hcK)
  refine ⟨a + s, b - t, ⟨by linarith [hs.1], by linarith [hs.2]⟩,
    ⟨by linarith [ht.2], by linarith [ht.1]⟩, hsfront, htfront, ?_, ?_⟩
  · intro u hu
    have hu' : u - a ∈ Icc 0 s := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simpa using hbefore (u - a) hu'
  · intro u hu
    have hu' : b - u ∈ Icc 0 t := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    simpa using hafter (b - u) hu'

theorem mapsTo_or_exists_frontier_pair
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsClosed K)
    {γ : ℝ → X} {a b : ℝ} (hγ : ContinuousOn γ (Icc a b))
    (haK : γ a ∈ K) (hbK : γ b ∈ K) :
    MapsTo γ (Icc a b) K ∨
      ∃ s t : ℝ, s ∈ Icc a b ∧ t ∈ Icc a b ∧ s < t ∧
        γ s ∈ frontier K ∧ γ t ∈ frontier K ∧
          MapsTo γ (Icc a s) K ∧ MapsTo γ (Icc t b) K := by
  classical
  by_cases hmaps : MapsTo γ (Icc a b) K
  · exact Or.inl hmaps
  · right
    obtain ⟨c, hc, hcK⟩ : ∃ c ∈ Icc a b, γ c ∉ K := by
      simpa only [MapsTo, not_forall, exists_prop] using hmaps
    obtain ⟨s, t, hs, ht, hsfront, htfront, hbefore, hafter⟩ :=
      exists_frontier_pair_of_not_mem hK hγ haK hbK hc hcK
    exact ⟨s, t, ⟨hs.1, hs.2.le.trans hc.2⟩,
      ⟨hc.1.trans ht.1.le, ht.2⟩, hs.2.trans ht.1, hsfront, htfront, hbefore, hafter⟩

end DifferentialGeometry

set_option autoImplicit false
open Set

namespace DifferentialGeometry

theorem exists_first_exit_frontier_Icc_of_not_mapsTo
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsClosed K)
    {γ : ℝ → X} {a b : ℝ} (hγ : ContinuousOn γ (Icc a b))
    (haK : γ a ∈ interior K) (hexit : ¬ MapsTo γ (Icc a b) K) :
    ∃ t ∈ Ioo a b, MapsTo γ (Icc a t) K ∧ γ t ∈ frontier K := by
  obtain ⟨c, hc, hcK⟩ : ∃ c ∈ Icc a b, γ c ∉ K := by
    simpa only [MapsTo, not_forall, exists_prop] using hexit
  have hac : a < c := lt_of_le_of_ne hc.1 (by
    intro heq
    exact hcK (heq ▸ interior_subset haK))
  have hleft : ContinuousOn (fun u : ℝ => γ (a + u)) (Icc 0 (c - a)) :=
    hγ.comp (continuous_const.add continuous_id).continuousOn (by
      intro u hu
      constructor <;> linarith [hu.1, hu.2, hc.2])
  obtain ⟨t, ht, hstay, hfront⟩ := exists_first_exit_frontier hK (sub_pos.mpr hac) hleft
    (by simpa using haK) (by simpa using hcK)
  have htc : t < c - a := lt_of_le_of_ne ht.2 (by
    intro heq
    have hh := hstay t ⟨ht.1.le, le_rfl⟩
    rw [heq, add_sub_cancel] at hh
    exact hcK hh)
  refine ⟨a + t, ⟨by linarith [ht.1], by linarith [htc, hc.2]⟩, ?_, hfront⟩
  intro u hu
  have hu' : u - a ∈ Icc 0 t := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  simpa using hstay (u - a) hu'

theorem exists_last_entry_frontier_Icc_of_not_mapsTo
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsClosed K)
    {γ : ℝ → X} {a b : ℝ} (hγ : ContinuousOn γ (Icc a b))
    (hbK : γ b ∈ interior K) (hexit : ¬ MapsTo γ (Icc a b) K) :
    ∃ t ∈ Ioo a b, MapsTo γ (Icc t b) K ∧ γ t ∈ frontier K := by
  obtain ⟨c, hc, hcK⟩ : ∃ c ∈ Icc a b, γ c ∉ K := by
    simpa only [MapsTo, not_forall, exists_prop] using hexit
  have hcb : c < b := lt_of_le_of_ne hc.2 (by
    intro heq
    exact hcK (heq.symm ▸ interior_subset hbK))
  have hright : ContinuousOn (fun u : ℝ => γ (b - u)) (Icc 0 (b - c)) :=
    hγ.comp (continuous_const.sub continuous_id).continuousOn (by
      intro u hu
      constructor <;> linarith [hu.1, hu.2, hc.1])
  obtain ⟨t, ht, hstay, hfront⟩ := exists_first_exit_frontier hK (sub_pos.mpr hcb) hright
    (by simpa using hbK) (by simpa using hcK)
  have htc : t < b - c := lt_of_le_of_ne ht.2 (by
    intro heq
    have hh := hstay t ⟨ht.1.le, le_rfl⟩
    rw [heq, sub_sub_cancel] at hh
    exact hcK hh)
  refine ⟨b - t, ⟨by linarith [htc, hc.1], by linarith [ht.1]⟩, ?_, hfront⟩
  intro u hu
  have hu' : b - u ∈ Icc 0 t := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  simpa using hstay (b - u) hu'

end DifferentialGeometry

section

namespace DifferentialGeometry

theorem exists_first_exit_frontier_Icc_of_mem_of_not_mapsTo
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsClosed K)
    {γ : ℝ → X} {a b : ℝ} (hγ : ContinuousOn γ (Icc a b))
    (haK : γ a ∈ K) (hexit : ¬ MapsTo γ (Icc a b) K) :
    ∃ t ∈ Ico a b, MapsTo γ (Icc a t) K ∧ MapsTo γ (Ico a t) (interior K) ∧
      γ t ∈ frontier K ∧ (γ a ∈ interior K → a < t) := by
  obtain ⟨c, hc, hcK⟩ : ∃ c ∈ Icc a b, γ c ∉ K := by
    simpa only [MapsTo, not_forall, exists_prop] using hexit
  have hac : a < c := lt_of_le_of_ne hc.1 (by
    intro h
    exact hcK (h ▸ haK))
  by_cases haInt : γ a ∈ interior K
  · have hleft : ContinuousOn (fun u : ℝ => γ (a + u)) (Icc 0 (c - a)) :=
      hγ.comp (continuous_const.add continuous_id).continuousOn (by
        intro u hu
        constructor <;> linarith [hu.1, hu.2, hc.2])
    obtain ⟨t, ht, hbefore, hfront⟩ := exists_first_exit_frontier_of_not_mem_interior
      (sub_pos.mpr hac) hleft (by simpa using haInt)
      (by simpa using fun h => hcK (interior_subset h))
    have htK : γ (a + t) ∈ K := hK.closure_eq ▸ frontier_subset_closure hfront
    have htc : t < c - a := lt_of_le_of_ne ht.2 (by
      intro heq
      apply hcK
      simpa only [heq, add_sub_cancel] using htK)
    have hbefore' : MapsTo γ (Ico a (a + t)) (interior K) := by
      intro u hu
      have hu' : u - a ∈ Ico 0 t := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      simpa using hbefore (u - a) hu'
    refine ⟨a + t, ⟨by linarith [ht.1], by linarith [htc, hc.2]⟩, ?_,
      hbefore', hfront, fun _ => by linarith [ht.1]⟩
    intro u hu
    rcases hu.2.lt_or_eq with hlt | heq
    · exact interior_subset (hbefore' ⟨hu.1, hlt⟩)
    · exact heq ▸ htK
  · refine ⟨a, ⟨le_rfl, hac.trans_le hc.2⟩, ?_, ?_,
      ⟨subset_closure haK, haInt⟩, fun h => False.elim (haInt h)⟩
    · intro u hu
      have hu' : u = a := le_antisymm hu.2 hu.1
      exact hu'.symm ▸ haK
    · intro u hu
      exact False.elim ((not_lt_of_ge hu.1) hu.2)

end DifferentialGeometry

end

section

open Set

namespace DifferentialGeometry

theorem exists_last_entry_frontier_Icc_of_mem_of_not_mapsTo
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsClosed K)
    {γ : ℝ → X} {a b : ℝ} (hγ : ContinuousOn γ (Icc a b))
    (hbK : γ b ∈ K) (hexit : ¬ MapsTo γ (Icc a b) K) :
    ∃ t ∈ Ioc a b, MapsTo γ (Icc t b) K ∧ γ t ∈ frontier K := by
  obtain ⟨c, hc, hcK⟩ : ∃ c ∈ Icc a b, γ c ∉ K := by
    simpa only [MapsTo, not_forall, exists_prop] using hexit
  have hcb : c < b := lt_of_le_of_ne hc.2 (by
    intro heq
    exact hcK (heq.symm ▸ hbK))
  have hright : ContinuousOn (fun u : ℝ => γ (b - u)) (Icc 0 (b - c)) :=
    hγ.comp (continuous_const.sub continuous_id).continuousOn (by
      intro u hu
      constructor <;> linarith [hu.1, hu.2, hc.1])
  obtain ⟨t, ht, hstay, hfront⟩ := exists_first_exit_frontier_of_mem hK
    (sub_pos.mpr hcb) hright (by simpa using hbK) (by simpa using hcK)
  refine ⟨b - t, ⟨by linarith [ht.2, hc.1], by linarith [ht.1]⟩, ?_, hfront⟩
  intro u hu
  have hu' : b - u ∈ Icc 0 t := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  simpa using hstay (b - u) hu'

end DifferentialGeometry

end
