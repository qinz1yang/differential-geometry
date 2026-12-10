module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopRimProduct
public import DifferentialGeometry.Topology.Manifold.Corner.Corner

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Metric Manifold DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def loopRawPieces : Set SphereCarrier.{0} :=
  (⋃ k, Set.range (standardLoopBallHandleCycle.ball k).map) ∪
    ⋃ k, Set.range (standardLoopBallHandleCycle.handle k).map

theorem standardLoopBallHandleCycle_fin_eq_zero (k : Fin standardLoopBallHandleCycle.len) :
    k = ⟨0, standardLoopBallHandleCycle.len_pos⟩ := by
  apply Fin.ext
  have hbound : standardLoopBallHandleCycle.len ≤ 1 := by
    rw [standardLoopBallHandleCycle_len]
  have hlt := lt_of_lt_of_le k.isLt hbound
  change k.val = 0
  omega

private theorem rawRim_image (b : Bool) : (standardLoopBallHandleCycle.rimChart
    ⟨0, standardLoopBallHandleCycle.len_pos⟩ b).toOpenPartialHomeomorph.IsImage
    (Set.univ ×ˢ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))ᶜ) loopRawPieces := by
  rintro ⟨θ,v⟩ hs
  change (θ,v) ∈ (standardLoopBallHandleCycle.rimChart
    ⟨0, standardLoopBallHandleCycle.len_pos⟩ b).source at hs
  have hball := standardLoopBallHandleCycle.rim_ball
    ⟨0, standardLoopBallHandleCycle.len_pos⟩ b hs
  have hh := standardLoopBallHandleCycle.rim_handle
    ⟨0, standardLoopBallHandleCycle.len_pos⟩ b hs
  have hr : rimBall standardLoopBallHandleCycle.len
      ⟨0, standardLoopBallHandleCycle.len_pos⟩ b =
      ⟨0, standardLoopBallHandleCycle.len_pos⟩ := standardLoopBallHandleCycle_fin_eq_zero _
  rw [hr] at hball
  change _ ∈ loopRawPieces ↔ (θ,v) ∈
    (Set.univ ×ˢ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))ᶜ)
  constructor
  · intro hp
    change (_ ∈ ⋃ k, Set.range (standardLoopBallHandleCycle.ball k).map) ∨
      (_ ∈ ⋃ k, Set.range (standardLoopBallHandleCycle.handle k).map) at hp
    simp only [mem_prod,mem_univ,true_and,mem_compl_iff,mem_Ioi]
    rcases hp with hb | hhandle
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hb
      rw [standardLoopBallHandleCycle_fin_eq_zero k] at hk
      have hn := hball.mp hk
      rintro ⟨_,hy⟩
      linarith
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hhandle
      rw [standardLoopBallHandleCycle_fin_eq_zero k] at hk
      have hn := hh.mp hk
      rintro ⟨hx,_⟩
      linarith [hn.2]
  · intro hp
    simp only [mem_prod,mem_univ,true_and,mem_compl_iff,mem_Ioi] at hp
    change (_ ∈ ⋃ k, Set.range (standardLoopBallHandleCycle.ball k).map) ∨
      (_ ∈ ⋃ k, Set.range (standardLoopBallHandleCycle.handle k).map)
    by_cases hy : v.2 ≤ 0
    · left
      exact mem_iUnion.mpr ⟨⟨0, standardLoopBallHandleCycle.len_pos⟩,hball.mpr hy⟩
    · right
      have hx : v.1 ≤ 0 := by
        by_contra hn
        exact hp ⟨lt_of_not_ge hn,lt_of_not_ge hy⟩
      exact mem_iUnion.mpr ⟨⟨0, standardLoopBallHandleCycle.len_pos⟩,
        hh.mpr ⟨(lt_of_not_ge hy).le,hx⟩⟩

theorem loopRaw_rimCenter_notInterior (b : Bool) (θ : Circle) :
    standardLoopBallHandleCycle.rimChart ⟨0, standardLoopBallHandleCycle.len_pos⟩ b (θ,(0,0))
      ∉ interior loopRawPieces := by
  intro hp
  have hs : (θ,(0,0)) ∈ (standardLoopBallHandleCycle.rimChart
      ⟨0, standardLoopBallHandleCycle.len_pos⟩ b).source := by
    apply (standardLoopBallHandleCycle.rim_source _ b).mpr
    constructor <;> norm_num
  have hnot : ((0 : ℝ), (0 : ℝ)) ∉
      interior ({v : ℝ × ℝ | (ContinuousLinearMap.fst ℝ ℝ ℝ) v ≤ 0} ∪
        {v : ℝ × ℝ | (ContinuousLinearMap.snd ℝ ℝ ℝ) v ≤ 0}) := by
    rw [DifferentialGeometry.Topology.Manifold.Corner.interior_union_setOf_le_eq
      (l1 := ContinuousLinearMap.fst ℝ ℝ ℝ)
      (l2 := ContinuousLinearMap.snd ℝ ℝ ℝ)
      (hpos := ⟨(1, 1), by norm_num, by norm_num⟩)]
    simp
  have heq : ((Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))ᶜ : Set (ℝ × ℝ)) =
      {v : ℝ × ℝ | (ContinuousLinearMap.fst ℝ ℝ ℝ) v ≤ 0} ∪
        {v : ℝ × ℝ | (ContinuousLinearMap.snd ℝ ℝ ℝ) v ≤ 0} := by
    ext v
    simp only [mem_compl_iff, mem_prod, mem_Ioi, mem_union, mem_ofPred_eq, not_and_or, not_lt,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have hi := ((rawRim_image b).interior hs).mp hp
  rw [interior_prod_eq, interior_univ] at hi
  exact hnot (heq ▸ hi.2)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
