module

public import DifferentialGeometry.Topology.PiecewiseLinear.CylinderSplice
public import DifferentialGeometry.Topology.PiecewiseLinear.FourSpokeDisk
public import DifferentialGeometry.Topology.PiecewiseLinear.PLFourSpokeTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchModels

@[expose] public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.fixes_model_leaves_of_spoke_images
    {u : ℝ × ℝ → ℝ × ℝ} (hu : IsPLHomeomorphOn u spliceSquare spliceSquare)
    (hspokes : ∀ i, u '' segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) =
      segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i)) :
    ∀ i, u (fourSpokeModelLeaf i) = fourSpokeModelLeaf i := by
  have hclosed := isHPolytope_spliceSquare.isPolyhedron.isClosed
  have hfront := hu.image_frontier rfl hclosed hclosed
  intro i
  have hmem : u (fourSpokeModelLeaf i) ∈
      segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ∩ frontier spliceSquare := by
    refine ⟨?_, ?_⟩
    · rw [← hspokes i]
      exact mem_image_of_mem u (right_mem_segment ℝ _ _)
    · rw [← hfront]
      exact mem_image_of_mem u (by
        rw [← spliceSquareBoundary_eq_frontier]
        exact fourSpokeModelLeaf_mem_spliceSquareBoundary i)
  exact (segment_zero_fourSpokeModelLeaf_inter_frontier i).subset hmem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_splice_square_transition_of_arms {G G' : (ℝ × ℝ) × ℝ → E} {B B' : Set E}
    (hG : IsPLHomeomorphOn G (spliceSquare ×ˢ Icc (0 : ℝ) 1) B)
    (hG' : IsPLHomeomorphOn G' (spliceSquare ×ˢ Icc (0 : ℝ) 1) B')
    (hcap : G '' (spliceSquare ×ˢ ({1} : Set ℝ)) = G' '' (spliceSquare ×ˢ ({0} : Set ℝ)))
    (harm : ∀ i, G '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({1} : Set ℝ)) =
      G' '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({0} : Set ℝ))) :
    ∃ h : ℝ × ℝ → ℝ × ℝ, IsPLHomeomorphOn h spliceSquare spliceSquare ∧
      (∀ x ∈ spliceSquare, G' (h x, 0) = G (x, 1)) ∧
      (∀ i, h '' segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) =
        segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i)) ∧
      ∀ i, h (fourSpokeModelLeaf i) = fourSpokeModelLeaf i := by
  have hsq : IsPolyhedron spliceSquare := isHPolytope_spliceSquare.isPolyhedron
  have hsub : ∀ a ∈ Icc (0 : ℝ) 1,
      spliceSquare ×ˢ ({a} : Set ℝ) ⊆ spliceSquare ×ˢ Icc (0 : ℝ) 1 :=
    fun a ha => prod_mono subset_rfl (singleton_subset_iff.mpr ha)
  have htop : IsPLHomeomorphOn G (spliceSquare ×ˢ ({1} : Set ℝ))
      (G '' (spliceSquare ×ˢ ({1} : Set ℝ))) :=
    hG.restrict (isPolyhedron_prod_singleton hsq 1) (hsub 1 ⟨zero_le_one, le_rfl⟩)
  have hbot : IsPLHomeomorphOn G' (spliceSquare ×ˢ ({0} : Set ℝ))
      (G' '' (spliceSquare ×ˢ ({0} : Set ℝ))) :=
    hG'.restrict (isPolyhedron_prod_singleton hsq 0) (hsub 0 ⟨le_rfl, zero_le_one⟩)
  have hbot' : IsPLHomeomorphOn (Function.invFunOn G' (spliceSquare ×ˢ ({0} : Set ℝ)))
      (G '' (spliceSquare ×ˢ ({1} : Set ℝ))) (spliceSquare ×ˢ ({0} : Set ℝ)) := by
    rw [hcap]
    exact hbot.symm
  obtain ⟨h, hh, hhG, hhseg⟩ : ∃ h : ℝ × ℝ → ℝ × ℝ,
      IsPLHomeomorphOn h spliceSquare spliceSquare ∧
        (∀ x ∈ spliceSquare, G' (h x, 0) = G (x, 1)) ∧
        ∀ i, h '' segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) =
          segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) := by
    refine ⟨Prod.fst ∘ Function.invFunOn G' (spliceSquare ×ˢ ({0} : Set ℝ)) ∘ G ∘
      fun x => (x, (1 : ℝ)), (((hsq.isPLHomeomorphOn_prod_const 1).trans htop).trans
        hbot').trans (hsq.isPLHomeomorphOn_fst_prod_const 0), fun x hx => ?_, fun i => ?_⟩
    · have hmem : G (x, 1) ∈ G' '' (spliceSquare ×ˢ ({0} : Set ℝ)) := by
        rw [← hcap]
        exact mem_image_of_mem G ⟨hx, mem_singleton _⟩
      have hw := hbot.bijOn.invOn_invFunOn.2 hmem
      have hw2 : (Function.invFunOn G' (spliceSquare ×ˢ ({0} : Set ℝ)) (G (x, 1))).2 = 0 :=
        (hbot.symm.bijOn.mapsTo hmem).2
      have hpair : ((Function.invFunOn G' (spliceSquare ×ˢ ({0} : Set ℝ)) (G (x, 1))).1,
          (0 : ℝ)) = Function.invFunOn G' (spliceSquare ×ˢ ({0} : Set ℝ)) (G (x, 1)) :=
        Prod.ext rfl hw2.symm
      change G' ((Function.invFunOn G' (spliceSquare ×ˢ ({0} : Set ℝ)) (G (x, 1))).1, 0) =
        G (x, 1)
      rw [hpair]
      exact hw
    · rw [image_comp, image_comp, image_comp, ← prod_singleton, harm i,
        ((hbot.bijOn.invOn_invFunOn.1).mono
          (prod_mono (segment_zero_fourSpokeModelLeaf_subset i) subset_rfl)).image_image,
        fst_image_prod _ (singleton_nonempty 0)]
  exact ⟨h, hh, hhG, hhseg, hh.fixes_model_leaves_of_spoke_images hhseg⟩

theorem splice_cap_leaf_eq_of_arm_eq {G G' : (ℝ × ℝ) × ℝ → E} {B B' : Set E}
    (hG : IsPLHomeomorphOn G (spliceSquare ×ˢ Icc (0 : ℝ) 1) B)
    (hG' : IsPLHomeomorphOn G' (spliceSquare ×ˢ Icc (0 : ℝ) 1) B')
    (hcap : G '' (spliceSquare ×ˢ ({1} : Set ℝ)) = G' '' (spliceSquare ×ˢ ({0} : Set ℝ)))
    (harm : ∀ i, G '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({1} : Set ℝ)) =
      G' '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({0} : Set ℝ))) :
    ∀ i, G (fourSpokeModelLeaf i, 1) = G' (fourSpokeModelLeaf i, 0) := by
  obtain ⟨h, -, heq, -, hfix⟩ := exists_splice_square_transition_of_arms hG hG' hcap harm
  intro i
  have h := heq _ (fourSpokeModelLeaf_mem_spliceSquareBoundary i).1
  rw [hfix i] at h
  exact h.symm

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem IsPLHomeomorphOn.cap_trace_of_spoke_ribbon
    {G : (ℝ × ℝ) × ℝ → E} {B P : Set E}
    (hG : IsPLHomeomorphOn G (spliceSquare ×ˢ Icc (0 : ℝ) 1) B)
    (i : Fin 4) (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
    (hstrip : G '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1) =
      B ∩ P) :
    G '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({a} : Set ℝ)) =
      (G '' (spliceSquare ×ˢ ({a} : Set ℝ))) ∩ P := by
  have hsub := segment_zero_fourSpokeModelLeaf_subset i
  have hcap : G '' (spliceSquare ×ˢ ({a} : Set ℝ)) ⊆ B := by
    rintro _ ⟨x, hx, rfl⟩
    exact hG.bijOn.mapsTo ⟨hx.1, hx.2.symm ▸ ha⟩
  have hprod : segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({a} : Set ℝ) =
      (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1) ∩
        (spliceSquare ×ˢ ({a} : Set ℝ)) := by
    rw [prod_inter_prod, inter_eq_left.mpr hsub,
      inter_eq_right.mpr (singleton_subset_iff.mpr ha)]
  rw [hprod, hG.bijOn.injOn.image_inter (prod_mono hsub Subset.rfl)
    (prod_mono Subset.rfl (singleton_subset_iff.mpr ha)), hstrip]
  ext x
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hcap h.1, h.2⟩, h.1⟩⟩

theorem splice_cap_arms_match_of_page_traces
    {G G' : (ℝ × ℝ) × ℝ → E} {B B' : Set E} {P : Fin 4 → Set E}
    (hG : IsPLHomeomorphOn G (spliceSquare ×ˢ Icc (0 : ℝ) 1) B)
    (hG' : IsPLHomeomorphOn G' (spliceSquare ×ˢ Icc (0 : ℝ) 1) B')
    (hcap : G '' (spliceSquare ×ˢ ({1} : Set ℝ)) = G' '' (spliceSquare ×ˢ ({0} : Set ℝ)))
    (hstrip : ∀ i,
      G '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1) = B ∩ P i)
    (hstrip' : ∀ i,
      G' '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1) = B' ∩ P i) :
    (∀ i, G '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({1} : Set ℝ)) =
      G' '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({0} : Set ℝ))) ∧
      ∀ i, G (fourSpokeModelLeaf i, 1) = G' (fourSpokeModelLeaf i, 0) := by
  have harmeq (i : Fin 4) :
      G '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({1} : Set ℝ)) =
        G' '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({0} : Set ℝ)) := by
    rw [hG.cap_trace_of_spoke_ribbon i 1 (by norm_num) (hstrip i),
      hG'.cap_trace_of_spoke_ribbon i 0 (by norm_num) (hstrip' i), hcap]
  exact ⟨harmeq, splice_cap_leaf_eq_of_arm_eq hG hG' hcap harmeq⟩

end DifferentialGeometry.Topology.PiecewiseLinear
