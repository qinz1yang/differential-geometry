module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

def IsTwoSidedFace {M : Type*} [TopologicalSpace M] (Nb : Set M) (R : M → M) (O : Set M)
    (sd : Bool → Set M) : Prop :=
  Disjoint (sd true) (sd false) ∧ sd true ∪ sd false = frontier Nb ∩ R ⁻¹' O ∧
  ∀ b, IsPreconnected (sd b) ∧ InjOn R (sd b) ∧ R '' sd b = O ∧
    ∃ sec : M → M, ContinuousOn sec O ∧ ∀ y ∈ O, sec y ∈ sd b ∧ R (sec y) = y

def sideSection {X : Type*} (τ : X → ℝ) (b : Bool) (p : X × ℝ) : X × ℝ :=
  (p.1, p.2 + (if b then 1 else -1) * τ p.1)

theorem isTwoSidedFace_of_sections {M : Type*} [TopologicalSpace M]
    {Nb : Set M} {R : M → M} {O : Set M}
    (sec : Bool → M → M) (hO : IsPreconnected O) (hcont : ∀ b, ContinuousOn (sec b) O)
    (hfr : ∀ b, ∀ y ∈ O, sec b y ∈ frontier Nb) (hR : ∀ b, ∀ y ∈ O, R (sec b y) = y)
    (hdisj : ∀ y ∈ O, ∀ y' ∈ O, sec true y ≠ sec false y')
    (hcover : frontier Nb ∩ R ⁻¹' O ⊆ sec true '' O ∪ sec false '' O) :
    IsTwoSidedFace Nb R O (fun b => sec b '' O) := by
  refine ⟨?_, ?_, fun b => ⟨hO.image _ (hcont b), ?_, ?_, sec b, hcont b,
    fun y hy => ⟨⟨y, hy, rfl⟩, hR b y hy⟩⟩⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', hyy⟩
    exact hdisj y hy y' hy' hyy.symm
  · refine Subset.antisymm ?_ hcover
    rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · refine ⟨hfr true y hy, ?_⟩
      change R (sec true y) ∈ O
      rw [hR true y hy]
      exact hy
    · refine ⟨hfr false y hy, ?_⟩
      change R (sec false y) ∈ O
      rw [hR false y hy]
      exact hy
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ hyy
    rw [hR b y hy, hR b y' hy'] at hyy
    rw [hyy]
  · ext y
    constructor
    · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
      rw [hR b y' hy']
      exact hy'
    · intro hy
      exact ⟨sec b y, ⟨y, hy, rfl⟩, hR b y hy⟩

theorem isTwoSidedFace_graph_of_thicknessRule {X : Type*} [TopologicalSpace X] {ι : Type*}
    [Finite ι] {g τ : ι → X → ℝ} {W : Set X} {Nb : Set (X × ℝ)} {R : X × ℝ → X × ℝ}
    (hW : IsOpen W) (hg : ∀ j, ContinuousOn (g j) W) (hτ : ∀ j, ContinuousOn (τ j) W)
    (hrule : ∀ x ∈ W, (∀ j, 0 < τ j x) ∧
      ∀ j k, j ≠ k → τ j x + τ k x < |g j x - g k x|)
    (hNb : IsClosed Nb)
    (hface : Nb ∩ (W ×ˢ univ) =
      (⋃ j, {q : X × ℝ | |q.2 - g j q.1| ≤ τ j q.1}) ∩ (W ×ˢ univ))
    (hR : ∀ j q, q ∈ {q : X × ℝ | |q.2 - g j q.1| ≤ τ j q.1} → q.1 ∈ W →
      R q = (q.1, g j q.1))
    (hRbase : ∀ q ∈ frontier Nb, (R q).1 ∈ W → q.1 ∈ W)
    {j : ι} {V : Set X} (hVW : V ⊆ W) (hV : IsPreconnected V) :
    IsTwoSidedFace Nb R (Set.graphOn (g j) V)
      (fun b => sideSection (τ j) b '' Set.graphOn (g j) V) := by
  have hmem : ∀ {j : ι} {q : X × ℝ},
      q ∈ {q : X × ℝ | |q.2 - g j q.1| ≤ τ j q.1} → q.1 ∈ W → q ∈ Nb := by
    intro j q hq hqW
    have hq' : q ∈ (⋃ j, {q : X × ℝ | |q.2 - g j q.1| ≤ τ j q.1}) ∩ (W ×ˢ univ) :=
      ⟨mem_iUnion.mpr ⟨j, hq⟩, hqW, mem_univ _⟩
    rw [← hface] at hq'
    exact hq'.1
  have hex : ∀ {q : X × ℝ}, q ∈ Nb → q.1 ∈ W →
      ∃ j, q ∈ {q : X × ℝ | |q.2 - g j q.1| ≤ τ j q.1} := by
    intro q hq hqW
    have hq' : q ∈ Nb ∩ (W ×ˢ univ) := ⟨hq, hqW, mem_univ _⟩
    rw [hface] at hq'
    exact mem_iUnion.mp hq'.1
  have hinterior : ∀ {j : ι} {q : X × ℝ}, q.1 ∈ W →
      |q.2 - g j q.1| < τ j q.1 → q ∈ interior Nb := by
    intro j q hqW hlt
    have hopen : IsOpen {p : X × ℝ | p.1 ∈ W ∧ |p.2 - g j p.1| < τ j p.1} := by
      rw [isOpen_iff_mem_nhds]
      rintro p ⟨hpW, hp⟩
      have hgAt : ContinuousAt (g j) p.1 := (hg j).continuousAt (hW.mem_nhds hpW)
      have hτAt : ContinuousAt (τ j) p.1 := (hτ j).continuousAt (hW.mem_nhds hpW)
      have h1 : ContinuousAt (fun p : X × ℝ => |p.2 - g j p.1|) p :=
        (continuousAt_snd.sub (hgAt.comp continuousAt_fst)).abs
      have h2 : ContinuousAt (fun p : X × ℝ => τ j p.1) p :=
        hτAt.comp continuousAt_fst
      have hWp : {p : X × ℝ | p.1 ∈ W} ∈ 𝓝 p :=
        (hW.preimage continuous_fst).mem_nhds hpW
      filter_upwards [hWp, h1.eventually_lt h2 hp] with p hpW' hp'
      exact ⟨hpW', hp'⟩
    refine interior_maximal ?_ hopen ⟨hqW, hlt⟩
    rintro p ⟨hpW, hp⟩
    exact hmem (j := j) hp.le hpW
  have hfront : ∀ (j : ι) (b : Bool) {u : X}, u ∈ W →
      ((u, g j u + (if b then 1 else -1) * τ j u) : X × ℝ) ∈ frontier Nb := by
    intro j b u hu
    obtain ⟨hpos, hsep⟩ := hrule u hu
    have hs : |(if b then 1 else -1 : ℝ)| = 1 := by cases b <;> norm_num
    have hqslab : ((u, g j u + (if b then 1 else -1) * τ j u) : X × ℝ) ∈
        {q : X × ℝ | |q.2 - g j q.1| ≤ τ j q.1} := by
      change |g j u + (if b then 1 else -1) * τ j u - g j u| ≤ τ j u
      rw [add_sub_cancel_left, abs_mul, hs, one_mul, abs_of_pos (hpos j)]
    have hqN := hmem (j := j) hqslab hu
    change ((u, g j u + (if b then 1 else -1) * τ j u) : X × ℝ) ∈
      closure Nb \ interior Nb
    refine ⟨subset_closure hqN, fun hint => ?_⟩
    set c : ℝ → X × ℝ := fun δ => (u, g j u + (if b then 1 else -1) * (τ j u + δ))
      with hc_def
    have hc : Continuous c :=
      continuous_const.prodMk (continuous_const.add
        (continuous_const.mul (continuous_const.add continuous_id)))
    have hc0 : c 0 = (u, g j u + (if b then 1 else -1) * τ j u) := by
      change (u, g j u + (if b then 1 else -1) * (τ j u + 0)) = _
      rw [add_zero]
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), c δ ∈ interior Nb := by
      have ht := hc.tendsto 0
      rw [hc0] at ht
      exact (ht.mono_left nhdsWithin_le_nhds).eventually (isOpen_interior.mem_nhds hint)
    have hgap : ∀ k, ∀ᶠ δ in 𝓝[>] (0 : ℝ), k ≠ j →
        δ < |g j u - g k u| - τ j u - τ k u := by
      intro k
      by_cases hk : k = j
      · exact Filter.Eventually.of_forall fun _ h => absurd hk h
      · have hgp : 0 < |g j u - g k u| - τ j u - τ k u := by
          have := hsep j k (Ne.symm hk)
          linarith
        exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hgp)).mono
          fun _ h _ => h
    have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), c δ ∉ Nb := by
      filter_upwards [Filter.eventually_all.2 hgap, self_mem_nhdsWithin] with δ hδ hδpos
      have hδpos' : 0 < δ := hδpos
      intro hcN
      obtain ⟨k, hk⟩ := hex hcN hu
      change |g j u + (if b then 1 else -1) * (τ j u + δ) - g k u| ≤ τ k u at hk
      by_cases hkj : k = j
      · rw [hkj, add_sub_cancel_left, abs_mul, hs, one_mul,
          abs_of_pos (by linarith [hpos j] : 0 < τ j u + δ)] at hk
        linarith
      · have hδk := hδ k hkj
        have htri := abs_sub_abs_le_abs_sub (g j u - g k u)
          (-((if b then 1 else -1) * (τ j u + δ)))
        have heq : g j u - g k u - -((if b then 1 else -1) * (τ j u + δ)) =
            g j u + (if b then 1 else -1) * (τ j u + δ) - g k u := by ring
        rw [heq, abs_neg, abs_mul, hs, one_mul,
          abs_of_pos (by linarith [hpos j] : 0 < τ j u + δ)] at htri
        linarith
    obtain ⟨δ, hδ1, hδ2⟩ := (h1.and h2).exists
    exact hδ2 (interior_subset hδ1)
  have hgraph : IsPreconnected (Set.graphOn (g j) V) := by
    change IsPreconnected ((fun x : X => (x, g j x)) '' V)
    exact hV.image _ (continuous_id.continuousOn.prodMk ((hg j).mono hVW))
  have hτgraph : ContinuousOn (fun p : X × ℝ => τ j p.1) (Set.graphOn (g j) V) :=
    (hτ j).comp' continuous_fst.continuousOn (by
      rintro p hp
      obtain ⟨x, hx, rfl⟩ := hp
      exact hVW hx)
  have hcont : ∀ b, ContinuousOn (sideSection (τ j) b) (Set.graphOn (g j) V) := by
    intro b
    exact continuous_fst.continuousOn.prodMk
      (continuous_snd.continuousOn.add (continuous_const.continuousOn.mul hτgraph))
  refine isTwoSidedFace_of_sections (fun b => sideSection (τ j) b) hgraph hcont ?_ ?_ ?_ ?_
  · rintro b _ ⟨u, hu, rfl⟩
    have hs : |(if b then 1 else -1 : ℝ)| = 1 := by cases b <;> norm_num
    have hslab : ((u, g j u + (if b then 1 else -1) * τ j u) : X × ℝ) ∈
        {q : X × ℝ | |q.2 - g j q.1| ≤ τ j q.1} := by
      change |g j u + (if b then 1 else -1) * τ j u - g j u| ≤ τ j u
      rw [add_sub_cancel_left, abs_mul, hs, one_mul, abs_of_pos ((hrule u (hVW hu)).1 j)]
    exact hfront j b (hVW hu)
  · rintro b _ ⟨u, hu, rfl⟩
    have hs : |(if b then 1 else -1 : ℝ)| = 1 := by cases b <;> norm_num
    have hslab : ((u, g j u + (if b then 1 else -1) * τ j u) : X × ℝ) ∈
        {q : X × ℝ | |q.2 - g j q.1| ≤ τ j q.1} := by
      change |g j u + (if b then 1 else -1) * τ j u - g j u| ≤ τ j u
      rw [add_sub_cancel_left, abs_mul, hs, one_mul, abs_of_pos ((hrule u (hVW hu)).1 j)]
    exact hR j _ hslab (hVW hu)
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩ heq
    have h1 : u = u' := congrArg Prod.fst heq
    subst h1
    have h2 := congrArg Prod.snd heq
    simp [sideSection] at h2
    have hpos := (hrule u (hVW hu)).1 j
    linarith
  · rintro q ⟨hqfr, v, hv, hRq⟩
    have hqW : q.1 ∈ W := by
      refine hRbase q hqfr ?_
      rw [← hRq]
      exact hVW hv
    have hqfr' : q ∈ closure Nb \ interior Nb := hqfr
    have hqN : q ∈ Nb := hNb.closure_subset hqfr'.1
    obtain ⟨k, hk⟩ := hex hqN hqW
    rw [hR k q hk hqW] at hRq
    have hv1 : v = q.1 := congrArg Prod.fst hRq
    have hv2 : g j v = g k q.1 := congrArg Prod.snd hRq
    rw [hv1] at hv2 hv
    obtain ⟨hpos, hsep⟩ := hrule q.1 hqW
    have hkj : k = j := by
      by_contra hne
      have := hsep k j hne
      rw [← hv2, sub_self, abs_zero] at this
      linarith [hpos k, hpos j]
    rw [hkj] at hk
    have hk' : |q.2 - g j q.1| ≤ τ j q.1 := hk
    have habs : |q.2 - g j q.1| = τ j q.1 := by
      rcases hk'.lt_or_eq with hlt | heq
      · exact absurd (hinterior hqW hlt) hqfr'.2
      · exact heq
    rcases (abs_eq (hpos j).le).mp habs with h | h
    · refine Or.inl ⟨(q.1, g j q.1), ⟨q.1, hv, rfl⟩, ?_⟩
      rw [show sideSection (τ j) true (q.1, g j q.1) =
        (q.1, g j q.1 + τ j q.1) by simp [sideSection]]
      exact Prod.ext rfl (by linarith)
    · refine Or.inr ⟨(q.1, g j q.1), ⟨q.1, hv, rfl⟩, ?_⟩
      rw [show sideSection (τ j) false (q.1, g j q.1) =
        (q.1, g j q.1 - τ j q.1) by simp [sideSection]; ring]
      exact Prod.ext rfl (by linarith)

end DifferentialGeometry.Topology
