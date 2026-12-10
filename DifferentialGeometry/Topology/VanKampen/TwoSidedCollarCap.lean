module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Topology.VanKampen.TwoSidedCollarCover

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Topology
open DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation

namespace DifferentialGeometry.Topology

def capRegion {n : ℕ} {M : Type*} (B : Set M)
    (C : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → M) (s : ℝ) : Set M :=
  B ∪ C '' {p | 0 ≤ p.2 ∧ p.2 < s}

def capRegionClosed {n : ℕ} {M : Type*} (B : Set M)
    (C : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → M) (s : ℝ) : Set M :=
  B ∪ C '' {p | 0 ≤ p.2 ∧ p.2 ≤ s}

private theorem closure_negativeSide_subset {n : ℕ} {M : Type*} [TopologicalSpace M]
    [Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)]
    {C : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → M}
    (h : TwoSidedCollar (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => C (z, 0))) :
    closure h.negativeSide ⊆
      h.negativeSide ∪ range (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => C (z, 0)) := by
  intro x hx
  by_cases hxU : x ∈ ((Set.range (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => C (z, 0)))ᶜ : Set M)
  · left
    have hxK : (⟨x, hxU⟩ : ((Set.range (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => C (z, 0)))ᶜ : Set M)) ∈ closure (connectedComponent h.negativePoint) := by
      rw [closure_subtype]
      exact hx
    have hxK' : (⟨x, hxU⟩ : ((Set.range (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => C (z, 0)))ᶜ : Set M)) ∈ connectedComponent h.negativePoint := by
      rwa [isClosed_connectedComponent.closure_eq] at hxK
    exact ⟨_, hxK', rfl⟩
  · right
    have hxrange : x ∈ range (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => C (z, 0)) := by
      simpa using hxU
    obtain ⟨z, rfl⟩ := hxrange
    exact ⟨z, rfl⟩

theorem isOpen_capRegion {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [LocallyPathConnectedSpace M] [Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)]
    [ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)]
    {B : Set M} {C : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → M}
    (h : TwoSidedCollar (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => C (z, 0)))
    (hC : C = h.toFun)
    (hB : B = closure h.negativeSide) {s : ℝ} (h0 : 0 < s) :
    IsOpen (capRegion B C s) := by
  rw [hC]
  have hcap : capRegion B h.toFun s =
      h.negativeSide ∪ h.toFun '' {p | -1 < p.2 ∧ p.2 < s} := by
    ext x
    constructor
    · rintro (hxB | ⟨p, hp, rfl⟩)
      · rw [hB] at hxB
        rcases closure_negativeSide_subset h hxB with hxneg | ⟨z, hz⟩
        · exact Or.inl hxneg
        · refine Or.inr ⟨(z, 0), ⟨by norm_num, h0⟩, ?_⟩
          exact (h.zero_eq z).trans hz
      · refine Or.inr ⟨p, ⟨by linarith [hp.1], hp.2⟩, rfl⟩
    · rintro (hxneg | ⟨p, hp, rfl⟩)
      · exact Or.inl (hB ▸ subset_closure hxneg)
      · by_cases ht : p.2 < 0
        · exact Or.inl (hB ▸ subset_closure (h.toFun_mem_negativeSide_of_neg p.1 ht))
        · exact Or.inr ⟨p, ⟨le_of_not_gt ht, hp.2⟩, rfl⟩
  rw [hcap]
  rw [show {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ |
      -1 < p.2 ∧ p.2 < s} = univ ×ˢ Ioo (-1 : ℝ) s by
    ext p
    simp]
  exact h.isOpen_negativeSide.union
    (h.isOpenEmbedding_toFun.isOpenMap _ (isOpen_univ.prod (isOpen_Ioo (a := (-1 : ℝ)) (b := s))))

private theorem closure_collarSlice {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)]
    {C : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → M}
    (h : TwoSidedCollar (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => C (z, 0)))
    {s : ℝ} (h0 : 0 < s) :
    closure (h.toFun '' {p | 0 ≤ p.2 ∧ p.2 < s}) =
      h.toFun '' {p | 0 ≤ p.2 ∧ p.2 ≤ s} := by
  apply Subset.antisymm
  · apply closure_minimal
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨p, ⟨hp.1, hp.2.le⟩, rfl⟩
    · rw [show {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ |
          0 ≤ p.2 ∧ p.2 ≤ s} = univ ×ˢ Icc (0 : ℝ) s by
        ext p
        simp]
      exact (isCompact_univ.prod isCompact_Icc).image h.isOpenEmbedding_toFun.continuous |>.isClosed
  · rintro _ ⟨p, hp, rfl⟩
    by_cases hlt : p.2 < s
    · exact subset_closure ⟨p, ⟨hp.1, hlt⟩, rfl⟩
    · have hps : p.2 = s := le_antisymm hp.2 (le_of_not_gt hlt)
      have hpcl : p ∈ closure {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ |
          0 ≤ q.2 ∧ q.2 < s} := by
        rw [show {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ |
            0 ≤ q.2 ∧ q.2 < s} = univ ×ˢ Ico (0 : ℝ) s by
          ext q
          simp]
        rw [closure_prod_eq, closure_univ, closure_Ico h0.ne]
        exact ⟨mem_univ _, hp.1, by rw [hps]⟩
      exact mem_closure_image (h.isOpenEmbedding_toFun.continuous.continuousAt) hpcl

theorem closure_capRegion {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)]
    [Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)]
    {B : Set M} {C : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → M}
    (h : TwoSidedCollar (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => C (z, 0)))
    (hC : C = h.toFun) (hB : B = closure h.negativeSide)
    {s : ℝ} (h0 : 0 < s) :
    closure (capRegion B C s) = capRegionClosed B C s := by
  rw [hC]
  have hBclosed : IsClosed B := by
    rw [hB]
    exact isClosed_closure
  rw [capRegion, capRegionClosed, closure_union, hBclosed.closure_eq,
    closure_collarSlice h h0]

theorem frontier_capRegion {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [LocallyPathConnectedSpace M] [CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)]
    [Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)]
    [ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)]
    {B : Set M} {C : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → M}
    (h : TwoSidedCollar (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => C (z, 0)))
    (hC : C = h.toFun) (hB : B = closure h.negativeSide)
    (hdisj : Disjoint h.negativeSide h.positiveSide)
    {s : ℝ} (h0 : 0 < s) :
    frontier (capRegion B C s) = C '' {p | p.2 = s} := by
  rw [frontier, closure_capRegion h hC hB h0,
    (isOpen_capRegion h hC hB h0).interior_eq]
  ext x
  constructor
  · rintro ⟨hxcl, hxnot⟩
    rcases hxcl with hxB | ⟨p, hp, rfl⟩
    · exact absurd (Or.inl hxB) hxnot
    · have hps : p.2 = s := by
        by_contra hne
        exact hxnot (Or.inr ⟨p, ⟨hp.1, lt_of_le_of_ne hp.2 hne⟩, rfl⟩)
      exact ⟨p, hps, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨Or.inr ⟨p, ⟨by rw [hp]; exact h0.le, hp.le⟩, rfl⟩, ?_⟩
    intro hmem
    rcases hmem with hx | ⟨q, hq, heq⟩
    · rw [hB] at hx
      have hxC : C p = h.toFun p := congrFun hC p
      rw [hxC] at hx
      rcases closure_negativeSide_subset h hx with hxneg | ⟨z, hz⟩
      · have hxpos : h.toFun p ∈ h.positiveSide :=
          h.toFun_mem_positiveSide_of_pos p.1 (by rw [hp]; exact h0)
        exact Set.disjoint_left.mp hdisj hxneg hxpos
      · have hz' : h.toFun (z, 0) = h.toFun p := by
          rw [← congrFun hC (z, 0)]
          exact hz
        have hpairs := h.isOpenEmbedding_toFun.injective hz'
        have hzero : p.2 = 0 := (congrArg Prod.snd hpairs).symm
        have hp2 : p.2 = s := hp
        linarith
    · have heq' : h.toFun q = h.toFun p := by
        calc
          h.toFun q = C q := (congrFun hC q).symm
          _ = C p := heq
          _ = h.toFun p := congrFun hC p
      have hpairs := h.isOpenEmbedding_toFun.injective heq'
      have hq2 : q.2 = p.2 := congrArg Prod.snd hpairs
      have hp2 : p.2 = s := hp
      linarith [hq.2, hq2, hp2]

theorem isPreconnected_capRegion {n : ℕ} {M : Type*} [TopologicalSpace M]
    [Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)]
    [ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)]
    {B : Set M} {C : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → M}
    (h : TwoSidedCollar (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => C (z, 0)))
    (hC : C = h.toFun) (hB : B = closure h.negativeSide)
    {s : ℝ} (h0 : 0 < s) :
    IsPreconnected (capRegion B C s) := by
  rw [hC]
  have hpreNeg : IsPreconnected h.negativeSide := by
    change IsPreconnected (Subtype.val '' connectedComponent h.negativePoint)
    exact isPreconnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
  have hpreB : IsPreconnected B := by
    rw [hB]
    exact hpreNeg.closure
  have hpreSlice : IsPreconnected (h.toFun '' {p | 0 ≤ p.2 ∧ p.2 < s}) := by
    rw [show {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ |
        0 ≤ p.2 ∧ p.2 < s} = univ ×ˢ Ico (0 : ℝ) s by
      ext p
      simp]
    exact (isPreconnected_univ.prod isPreconnected_Ico).image h.toFun
      h.isOpenEmbedding_toFun.continuous.continuousOn
  obtain ⟨z⟩ := (inferInstance : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
  refine hpreB.union' ⟨h.toFun (z, 0), ?_, ?_⟩ hpreSlice
  · rw [hB]
    exact h.range_e_subset_closure_negativeSide ⟨z, congrFun hC (z, 0)⟩
  · exact ⟨(z, 0), ⟨le_rfl, h0⟩, rfl⟩

end DifferentialGeometry.Topology
