import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RealCutDecomposition
import DifferentialGeometry.Topology.ThreeManifold.TorusCut.PieceLift
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutShellCollar
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Function Manifold TopologicalSpace DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.Topology
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

section Generic

variable {M : ConnectedClosedOrientedManifold.{u} 3} (F : CollaredTorusFamily M.Carrier)

theorem mem_signedSource {s : ℝ} (p : Torus) (h1 : -1 < s) (h2 : s < 1) :
    (p, s) ∈ signedCollarSource := by
  simp only [signedCollarSource, Set.mem_ofPred_eq]; exact ⟨h1, h2⟩

theorem collar_eq_zero {k i : Fin F.count} {p t' : Torus} {s : ℝ} (h1 : -1 < s) (h2 : s < 1)
    (h : F.collar k (p, 0) = F.collar i (t', s)) : k = i ∧ s = 0 := by
  have hs0 : (p, (0 : ℝ)) ∈ (F.collar k).source := by
    rw [F.source_eq]; exact mem_signedSource p (by norm_num) (by norm_num)
  have hs1 : (t', s) ∈ (F.collar i).source := by
    rw [F.source_eq]; exact mem_signedSource t' h1 h2
  by_cases hki : k = i
  · subst hki
    have := (F.collar k).toPartialEquiv.injOn hs0 hs1 h
    exact ⟨rfl, (congrArg Prod.snd this).symm⟩
  · exact absurd h (fun h' => Set.disjoint_left.mp (F.disjoint hki) ((F.collar k).map_source hs0)
      (h' ▸ (F.collar i).map_source hs1))

theorem exists_left_interior_pt (i : Fin F.count) (t : Torus)
    {U : Set (cutCarrier F).Carrier} (hU : IsOpen U)
    (hx : sideTorus F i neg_one_eq_one_or_eq_neg_one t ∈ U) :
    ∃ y : ℝ, 0 < y ∧ y < 1 ∧ ∃ z ∈ U, z ∈ (cutCarrier F).interior ∧
      rmapK F z = F.collar i (t, -y) := by
  have hcoord : ∀ y : ℝ, 0 ≤ y → (halfSpaceOneLift y).val 0 = y := fun y hy => DifferentialGeometry.Topology.Manifold.lift_val_of_nonneg hy
  have hcont : ContinuousOn
      (fun y : ℝ => smoothSideCollar F i neg_one_eq_one_or_eq_neg_one (t, halfSpaceOneLift y)) (Iio 1) := by
    refine (smoothSideCollar F i neg_one_eq_one_or_eq_neg_one).contMDiffOn.continuousOn.comp
      (Continuous.continuousOn (continuous_const.prodMk DifferentialGeometry.Topology.Manifold.continuous_lift)) ?_
    intro y hy
    change max y 0 < 1
    exact max_lt hy one_pos
  have hzero : halfSpaceOneLift 0 = halfZero := Geometry.Collapse.halfSpaceOneLift_val_zero_self halfZero
  have hg0 : smoothSideCollar F i neg_one_eq_one_or_eq_neg_one (t, halfSpaceOneLift 0) ∈ U := by
    rw [hzero, smoothSideCollar_zero]; exact hx
  have hca : ContinuousAt (fun y : ℝ => smoothSideCollar F i neg_one_eq_one_or_eq_neg_one (t, halfSpaceOneLift y)) 0 :=
    hcont.continuousAt (Iio_mem_nhds one_pos)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hca.preimage_mem_nhds (hU.mem_nhds hg0))
  set y : ℝ := min (ε / 2) (1 / 2) with hy
  have hy0 : 0 < y := lt_min (half_pos hε) (by norm_num)
  have hy1 : y < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hyb : y ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy0]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hsrc : ((t, halfSpaceOneLift y) : Torus × EuclideanHalfSpace 1) ∈ halfCollarSource := by
    change (halfSpaceOneLift y).val 0 < 1
    rw [hcoord y hy0.le]; exact hy1
  have hval := smoothSideCollar_val F i neg_one_eq_one_or_eq_neg_one hsrc
  have hpsi : 1 / 2 < collarStretch y := by
    have := strictMono_psi hy0
    rwa [psi_zero] at this
  have hpsi1 : collarStretch y < 1 := psi_lt_one hy1
  refine ⟨y, hy0, hy1, _, hball hyb, ?_, ?_⟩
  · rw [mem_cutCarrier_interior_iff]
    intro k
    have hz : (smoothSideCollar F i neg_one_eq_one_or_eq_neg_one (t, halfSpaceOneLift y)).1 =
        F.collar i (t, -1 * collarStretch y) := by
      rw [hval]; simp only [hcoord y hy0.le]
    have hne : ∀ (s : ℝ) (t'' : Torus), |s| = 1 / 2 → F.collar k (t'', s) ≠ F.collar i (t, -1 * collarStretch y) := by
      intro s t'' hs heq
      have hs1 : (t'', s) ∈ (F.collar k).source := by
        rw [F.source_eq]
        have := abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp hs
        exact mem_signedSource t'' (by rcases this with h | h <;> rw [h] <;> norm_num)
          (by rcases this with h | h <;> rw [h] <;> norm_num)
      have hs2 : (t, -1 * collarStretch y) ∈ (F.collar i).source := by
        rw [F.source_eq]
        exact mem_signedSource t (by linarith) (by linarith)
      by_cases hki : k = i
      · subst hki
        have this := (F.collar k).toPartialEquiv.injOn hs1 hs2 heq
        have h2 := congrArg Prod.snd this
        simp only at h2
        have := abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp hs
        rcases this with h | h <;> rw [h] at h2 <;> linarith
      · exact Set.disjoint_left.mp (F.disjoint hki) ((F.collar k).map_source hs1)
          (heq ▸ (F.collar i).map_source hs2)
    rw [hz]
    exact ⟨fun t'' h => hne (1 / 2) t'' (by norm_num) h.symm,
      fun t'' h => hne (-1 / 2) t'' (by norm_num) h.symm⟩
  · rw [rmapK_leftCollar F i hsrc]
    simp only [hcoord y hy0.le]

end Generic

section Slice

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K} {t : ℝ}
  (D : TruncatedCutData cores t) (ht : cores.start ≤ t)
  (hdom : ∀ i, range (D.truncation i).inclusion ⊆ (cores.domain i t : Set (cores.model i).Carrier))

omit hdom in
theorem corePhi_mem_zeroSet
    (C : ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier)
    (hdom : ∀ i, range (D.truncation i).inclusion ⊆ (cores.domain i t : Set (cores.model i).Carrier))
    (c : Fin cores.count) (hc : coreComp D ht c = C)
    {y : (D.truncation c).core.Carrier}
    (hy : y ∈ (D.truncation c).core.model.boundary (D.truncation c).core.Carrier)
    (z : (sliceM C).Carrier) (hz : z.1 = corePhi D ht c y) :
    z ∈ zeroSet (componentFamily D ht C) := by
  subst hc
  have h := corePhi_boundary_zeroSet D ht hdom c hy
  have hzz : z = corePhiComp D ht hdom c y := Subtype.ext hz
  rw [hzz]; exact h

include hdom in
theorem noleft_of_noncore
    (C : ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier)
    (j : Fin (sliceDec D ht C).components.count)
    (hj : ∀ c : Fin cores.count, coreComp D ht c = C →
      blockImage D ht C j ≠ corePhi D ht c '' ((D.truncation c).core.interior : Set _)) :
    ∀ x : ((sliceDec D ht C).component j).Carrier,
      ∀ (i : Fin (componentFamily D ht C).count) (t' : Torus),
        x.val.1 ≠ (componentFamily D ht C).collar i (t', -1 / 2) := by
  intro x i t' hx
  have hxs : x.val = sideTorus (componentFamily D ht C) i neg_one_eq_one_or_eq_neg_one t' :=
    Subtype.ext (hx.trans (sideTorus_val_left _ i t').symm)
  have hxU : sideTorus (componentFamily D ht C) i neg_one_eq_one_or_eq_neg_one t' ∈
      (sliceDec D ht C).components.piece j := hxs ▸ x.2
  obtain ⟨y, hy0, hy1, z, hzU, hzint, hzr⟩ := exists_left_interior_pt
    (componentFamily D ht C) i t' ((sliceDec D ht C).components.piece j).isOpen hxU
  have hzB : (rmapK (componentFamily D ht C) z).1 ∈ blockImage D ht C j :=
    ⟨z, ⟨hzU, hzint⟩, rfl⟩
  set idx := (cidxEquiv D ht C).symm i with hidx
  have hsrc : (t', -y) ∈ (stageCollar D ht idx.1).source := by
    rw [stageCollar_source]; exact mem_signedSource t' (by linarith) (by linarith)
  have hcol : (((componentFamily D ht C).collar i (t', -y)).val :
      (postStage F.observation t).Carrier) = stageCollar D ht idx.1 (t', -y) :=
    restrictCollar_apply _ _ _ (cidx_target_subset D ht _) (t', -y) hsrc
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := stageCollar_neg_mem_core D ht idx.1 t' (-y) (by linarith)
    (by linarith)
  have hc : coreComp D ht idx.1.1 = C := by
    have hmem := stageCollar_target_subset_comp D ht idx.1
      ((stageCollar D ht idx.1).map_source hsrc)
    rw [← hw] at hmem
    exact (corePhi_comp D ht hdom idx.1.1 w).symm.trans (hmem.trans idx.2)
  have hwcore : corePhi D ht idx.1.1 w =
      (((componentFamily D ht C).collar i (t', -y)).val : (postStage F.observation t).Carrier) :=
    hw.trans hcol.symm
  have hwint : w ∈ ((D.truncation idx.1.1).core.interior : Set _) := by
    by_contra hwi
    have hbd : w ∈ (D.truncation idx.1.1).core.model.boundary (D.truncation idx.1.1).core.Carrier := by
      rw [← ModelWithCorners.compl_interior]; exact hwi
    have hzs := corePhi_mem_zeroSet D ht C hdom idx.1.1 hc hbd
      ((componentFamily D ht C).collar i (t', -y)) hwcore.symm
    obtain ⟨k, ⟨⟨p, s⟩, ⟨-, hs⟩, hq⟩⟩ := mem_iUnion.mp hzs
    have hs0 : s = 0 := hs
    subst hs0
    obtain ⟨-, h0⟩ := collar_eq_zero (componentFamily D ht C) (by linarith) (by linarith)
      (congrArg Subtype.val hq |> fun h => Subtype.ext h)
    linarith
  have hdisj := blockCore_complement D ht hdom C j hj idx.1.1 hc
  refine Set.disjoint_left.mp hdisj hzB ⟨w, hwint, ?_⟩
  rw [hzr]; exact hwcore

end Slice

end DifferentialGeometry.RicciFlow.LongTime
