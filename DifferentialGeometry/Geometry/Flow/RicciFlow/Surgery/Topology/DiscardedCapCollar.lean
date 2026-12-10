module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.DiscardedCapMaps
public import DifferentialGeometry.Topology.Manifold.SmoothTwoSidedCollarRestriction
public import DifferentialGeometry.Topology.Manifold.HalfCollarExtension
public import DifferentialGeometry.Topology.Collar.Complement
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord

universe u

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)

theorem discardedCoreCollar_mfderiv_bijective
    (b : (H.event i).transition.trace.tubes.Boundary)
    (hb : (H.event i).transition.trace.capDiscarded b)
    (q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Ico (0 : ℝ) (cuttingCollarWidth (G.delta b.1))) :
    let : ChartedSpace (EuclideanHalfSpace 1)
        (Ico (0 : ℝ) (cuttingCollarWidth (G.delta b.1))) :=
      DifferentialGeometry.Topology.Manifold.halfClosedIntervalChartedSpace
        (cuttingCollarWidth_pos (G.delta_pos b.1))
    Function.Bijective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (G.discardedCoreCollar b hb) q) := by
  let : ChartedSpace (EuclideanHalfSpace 1)
      (Ico (0 : ℝ) (cuttingCollarWidth (G.delta b.1))) :=
    DifferentialGeometry.Topology.Manifold.halfClosedIntervalChartedSpace
      (cuttingCollarWidth_pos (G.delta_pos b.1))
  let T := (H.event i).transition
  let : ChartedSpace (EuclideanHalfSpace 3) T.trace.tubes.core := T.coreCharts
  let c := G.coreCollar b
  let j := T.trace.capping.coreInclusion
  let p := T.presentation
  have hc : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) (𝓡∂ 3) ∞ c := G.coreCollar_contMDiff b
  have hj : ContMDiff (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ j := T.core_inclusion_smooth.contMDiff
  have hcB : Function.Bijective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) (𝓡∂ 3) c q) :=
    ((G.coreCollar_isLocalDiffeomorph b q).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hjB : Function.Bijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel j (c q)) :=
    DifferentialGeometry.Topology.Manifold.bijective_mfderiv_of_isImmersionAt
      (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel j (c q)
      (T.core_inclusion_smooth.isImmersion.isImmersionAt (c q)) (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])
  have hpB : Function.Bijective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel p (j (c q))) :=
    (p.mfderivToContinuousLinearEquiv (by simp) (j (c q))).bijective
  have heq : (Sum.inr : (H.event i).discarded.Carrier →
        (H.stage i.succ).Carrier ⊕ (H.event i).discarded.Carrier) ∘ G.discardedCoreCollar b hb =
      p ∘ j ∘ c := by
    funext z
    simp only [Function.comp_apply]
    rw [G.inr_discardedCoreCollar, T.presentation_eq]
  have hB : Function.Bijective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      ((Sum.inr : (H.event i).discarded.Carrier →
        (H.stage i.succ).Carrier ⊕ (H.event i).discarded.Carrier) ∘
        G.discardedCoreCollar b hb) q) := by
    rw [heq, mfderiv_comp q (p.contMDiff.mdifferentiable (by simp) _)
      ((hj.comp hc).mdifferentiable (by simp) q),
      mfderiv_comp q (hj.mdifferentiable (by simp) _) (hc.mdifferentiable (by simp) q)]
    exact hpB.comp (hjB.comp hcB)
  rw [mfderiv_comp q ((ContMDiff.inr (n := ∞)).mdifferentiable (by simp) _)
    ((G.discardedCoreCollar_contMDiff b hb).mdifferentiable (by simp) q), mfderiv_sumInr] at hB
  exact hB

theorem exists_discardedTwoSidedCollar
    (b : (H.event i).transition.trace.tubes.Boundary)
    (hb : (H.event i).transition.trace.capDiscarded b) :
    ∃ c : DifferentialGeometry.Topology.SmoothTwoSidedCollar (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (H.event i).transition.trace.discardedCap b hb (Topology.Manifold.sphereToThreeBall y)),
      ∃ hwidth : c.radius ≤ cuttingCollarWidth (G.delta b.1),
        ∀ q (hq : 0 ≤ q.2.val), c.toFun q = G.discardedCoreCollar b hb
          ((H.event i).transition.trace.capping.attaching b q.1,
            ⟨q.2.val, hq, q.2.property.2.trans_le hwidth⟩) := by
  have hw := cuttingCollarWidth_pos (G.delta_pos b.1)
  have hinj : Function.Injective (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 =>
      G.discardedCoreCollar b hb (y, ⟨0, le_rfl, hw⟩)) := by
    intro x y hxy
    exact congrArg Prod.fst ((G.discardedCoreCollar_isEmbedding b hb).injective hxy)
  obtain ⟨d, hdwidth, hd⟩ :=
    DifferentialGeometry.Topology.exists_smoothTwoSidedCollar_of_halfClosedInterval
      hw (G.discardedCoreCollar b hb) (G.discardedCoreCollar_contMDiff b hb) hinj
      (fun s => G.discardedCoreCollar_mfderiv_bijective b hb (s, ⟨0, le_rfl, hw⟩))
  let c : DifferentialGeometry.Topology.SmoothTwoSidedCollar (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (H.event i).transition.trace.discardedCap b hb (Topology.Manifold.sphereToThreeBall y)) := {
    radius := d.radius
    radius_pos := d.radius_pos
    neighborhood := d.neighborhood
    toDiffeomorph := (d.reparametrize ((H.event i).transition.attaching b)).toDiffeomorph
    zero_eq := by
      intro y
      change d.toFun ((H.event i).transition.attaching b y,
        ⟨0, neg_lt_zero.mpr d.radius_pos, d.radius_pos⟩) = _
      rw [d.toFun_zero, (H.event i).transition.attaching_eq,
        ← G.discardedCap_eq_discardedCoreCollar_zero] }
  refine ⟨c, hdwidth, ?_⟩
  intro q hq
  change d.toFun ((H.event i).transition.attaching b q.1, q.2) = _
  simpa only [(H.event i).transition.attaching_eq] using
    hd ((H.event i).transition.attaching b q.1, q.2) hq

theorem exists_pos_negative_half_collar_mem_discardedCap
    (b : (H.event i).transition.trace.tubes.Boundary)
    (hb : (H.event i).transition.trace.capDiscarded b) {r : ℝ} (hr : 0 < r)
    {f : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Ioo (-r) r → (H.event i).discarded.Carrier}
    (hf : Continuous f) (hinj : Injective f)
    (hmatch : ∀ (s : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (t : Ioo (-r) r) (ht : 0 ≤ t.val)
      (htw : t.val < cuttingCollarWidth (G.delta b.1)),
      f (s, t) = G.discardedCoreCollar b hb (s, ⟨t.val, ht, htw⟩)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ r ∧
      ∀ (s : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (t : Ioo (-r) r), -ε < t.val → t.val < 0 →
        f (s, t) ∈ range ((H.event i).transition.trace.discardedCap b hb) \
          range (H.event i).transition.trace.discardedCoreInclusion := by
  classical
  let E := (H.event i).transition.trace
  have hcore : IsCompact E.tubes.core := by
    rw [← G.cutCore_ambientNeckMap]
    exact isCompact_cutCore G.ambientNeckMap G.ambientNeckMap_isOpenEmbedding
  let : CompactSpace E.tubes.core := isCompact_iff_compactSpace.mp hcore
  let : CompactSpace {x : E.tubes.core // x ∉ E.retainedCore} :=
    isCompact_iff_compactSpace.mp E.isClopen_retainedCore.isOpen.isClosed_compl.isCompact
  have hk : _root_.Topology.IsClosedEmbedding E.discardedCoreInclusion :=
    E.discardedCoreInclusion.continuous.isClosedEmbedding
      E.discardedCoreInclusion_isEmbedding.injective
  let c : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Ico (0 : ℝ) (cuttingCollarWidth (G.delta b.1)) →
      {x : E.tubes.core // x ∉ E.retainedCore} := fun q =>
    ⟨G.coreCollar b q, G.coreCollar_not_mem_retainedCore_of_capDiscarded b hb Topology.SphericalCapping.sphereNorth q⟩
  have hc : IsOpenMap c := by
    intro V hV
    have himage : c '' V = Subtype.val ⁻¹' (G.coreCollar b '' V) := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, hq, rfl⟩
      · rintro ⟨q, hq, hx⟩
        exact ⟨q, hq, Subtype.ext hx⟩
    rw [himage]
    exact ((G.coreCollar_isOpenEmbedding b).isOpenMap V hV).preimage continuous_subtype_val
  let B := {d : {d : E.tubes.Boundary // E.capDiscarded d} // d ≠ ⟨b, hb⟩}
  let T : Set (H.event i).discarded.Carrier :=
    ⋃ d : B, range (E.discardedCap d.1.1 d.1.2)
  have hT : IsClosed T := isClosed_iUnion_of_finite fun d =>
    (isCompact_range (E.discardedCap d.1.1 d.1.2).continuous).isClosed
  have hzero (s : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) : f (s, ⟨0, neg_lt_zero.mpr hr, hr⟩) ∉ T := by
    intro hx
    obtain ⟨d, hd⟩ := mem_iUnion.mp hx
    have hselected : f (s, ⟨0, neg_lt_zero.mpr hr, hr⟩) ∈
        range (E.discardedCap b hb) := by
      refine ⟨Topology.Manifold.sphereToThreeBall ((E.capping.attaching b).symm s), ?_⟩
      rw [G.discardedCap_eq_discardedCoreCollar_zero,
        (E.capping.attaching b).apply_symm_apply]
      exact (hmatch s ⟨0, neg_lt_zero.mpr hr, hr⟩ le_rfl
        (cuttingCollarWidth_pos (G.delta_pos b.1))).symm
    exact disjoint_left.mp (E.pairwise_disjoint_discardedCaps d.2) hd hselected
  obtain ⟨ε, hε, hεr, havoid⟩ :=
    DifferentialGeometry.Topology.Collar.exists_pos_negative_half_collar_subset_compl
      hr (cuttingCollarWidth_pos (G.delta_pos b.1)) hk hc hf hinj hmatch hT hzero
  refine ⟨ε, hε, hεr, ?_⟩
  intro s t ht htn
  have hnot := havoid s t ht htn
  have hcover : f (s, t) ∈ range E.discardedCoreInclusion ∪
      (⋃ d : {d : E.tubes.Boundary // E.capDiscarded d},
        range (E.discardedCap d.1 d.2)) := by
    rw [E.discardedCoreInclusion_union_discardedCaps]
    exact mem_univ _
  refine ⟨?_, fun hx => hnot (Or.inl hx)⟩
  rcases hcover with hx | hx
  · exact (hnot (Or.inl hx)).elim
  · obtain ⟨d, hd⟩ := mem_iUnion.mp hx
    by_cases hdb : d = ⟨b, hb⟩
    · simpa only [hdb] using hd
    · exact (hnot (Or.inr (mem_iUnion.mpr ⟨⟨d, hdb⟩, hd⟩))).elim

theorem exists_discardedCapCollar
    (b : (H.event i).transition.trace.tubes.Boundary)
    (hb : (H.event i).transition.trace.capDiscarded b) :
    ∃ c : DifferentialGeometry.Topology.SmoothTwoSidedCollar (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (H.event i).transition.trace.discardedCap b hb (Topology.Manifold.sphereToThreeBall y)),
      ∃ hwidth : c.radius ≤ cuttingCollarWidth (G.delta b.1),
      ∃ capSide : C({q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × DifferentialGeometry.Topology.symmetricOpenInterval c.radius //
          q.2.val ≤ 0}, Topology.Manifold.ThreeBall),
        (∀ q (hq : 0 ≤ q.2.val), c.toFun q = G.discardedCoreCollar b hb
          ((H.event i).transition.trace.capping.attaching b q.1,
            ⟨q.2.val, hq, q.2.property.2.trans_le hwidth⟩)) ∧
        (∀ q (hq : q.2.val ≤ 0), c.toFun q =
          (H.event i).transition.trace.discardedCap b hb (capSide ⟨q, hq⟩)) := by
  classical
  obtain ⟨d, hdwidth, hd⟩ := G.exists_discardedTwoSidedCollar b hb
  let a := (H.event i).transition.trace.capping.attaching b
  let A := a.symm.prodCongr (Homeomorph.refl (Ioo (-d.radius) d.radius))
  let f := d.toFun ∘ A
  have hmatch : ∀ (s : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (t : Ioo (-d.radius) d.radius) (ht : 0 ≤ t.val)
      (htw : t.val < cuttingCollarWidth (G.delta b.1)),
      f (s, t) = G.discardedCoreCollar b hb (s, ⟨t.val, ht, htw⟩) := by
    intro s t ht htw
    have h := hd (a.symm s, t) ht
    change d.toFun (a.symm s, t) = _
    change d.toFun (a.symm s, t) = G.discardedCoreCollar b hb
      (a (a.symm s), ⟨t.val, ht, t.property.2.trans_le hdwidth⟩) at h
    simpa only [a.apply_symm_apply] using h
  obtain ⟨ε, hε, hεr, hside⟩ := G.exists_pos_negative_half_collar_mem_discardedCap b hb
    d.radius_pos (d.isOpenEmbedding_toFun.continuous.comp A.continuous)
    (d.isOpenEmbedding_toFun.injective.comp A.injective) hmatch
  let c := d.restrictRadius ε hε hεr
  have hwidth : c.radius ≤ cuttingCollarWidth (G.delta b.1) := hεr.trans hdwidth
  have hcore : ∀ q (hq : 0 ≤ q.2.val), c.toFun q = G.discardedCoreCollar b hb
      ((H.event i).transition.trace.capping.attaching b q.1,
        ⟨q.2.val, hq, q.2.property.2.trans_le hwidth⟩) := by
    intro q hq
    change d.toFun (q.1, ⟨q.2.val,
      (Ioo_subset_Ioo (neg_le_neg hεr) hεr) q.2.property⟩) = _
    exact hd _ hq
  have hcap : ∀ q : {q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × DifferentialGeometry.Topology.symmetricOpenInterval c.radius //
      q.2.val ≤ 0}, c.toFun q.val ∈ range ((H.event i).transition.trace.discardedCap b hb) := by
    rintro ⟨q, hq⟩
    by_cases ht : q.2.val = 0
    · have hqt : q.2 = ⟨0, neg_lt_zero.mpr c.radius_pos, c.radius_pos⟩ := Subtype.ext ht
      refine ⟨Topology.Manifold.sphereToThreeBall q.1, ?_⟩
      change (H.event i).transition.trace.discardedCap b hb (Topology.Manifold.sphereToThreeBall q.1) = c.toFun q
      rw [show q = (q.1, ⟨0, neg_lt_zero.mpr c.radius_pos, c.radius_pos⟩) from Prod.ext rfl hqt,
        c.toFun_zero]
    · have htn : q.2.val < 0 := lt_of_le_of_ne hq ht
      let t : Ioo (-d.radius) d.radius :=
        ⟨q.2.val, (Ioo_subset_Ioo (neg_le_neg hεr) hεr) q.2.property⟩
      have h := (hside (a q.1) t q.2.property.1 htn).1
      change d.toFun (a.symm (a q.1), t) ∈ _ at h
      have hdmem : d.toFun (q.1, t) ∈
          range ((H.event i).transition.trace.discardedCap b hb) := by
        simpa only [a.symm_apply_apply] using h
      exact hdmem
  let g : {q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × DifferentialGeometry.Topology.symmetricOpenInterval c.radius //
      q.2.val ≤ 0} → Topology.Manifold.ThreeBall := fun q => Classical.choose (hcap q)
  have hg : ∀ q, (H.event i).transition.trace.discardedCap b hb (g q) = c.toFun q.val :=
    fun q => Classical.choose_spec (hcap q)
  have hgcont : Continuous g := by
    apply ((H.event i).transition.trace.discardedCap_isEmbedding b hb).isInducing.continuous_iff.mpr
    exact (c.isOpenEmbedding_toFun.continuous.comp continuous_subtype_val).congr
      fun q => (hg q).symm
  refine ⟨c, hwidth, ⟨g, hgcont⟩, hcore, ?_⟩
  intro q hq
  exact (hg ⟨q, hq⟩).symm

theorem exists_discardedCapCollars :
    ∃ c : ∀ b : {b : (H.event i).transition.trace.tubes.Boundary //
        (H.event i).transition.trace.capDiscarded b},
      DifferentialGeometry.Topology.SmoothTwoSidedCollar (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (H.event i).transition.trace.discardedCap b.1 b.2
          (Topology.Manifold.sphereToThreeBall y)),
      ∃ hwidth : ∀ b, (c b).radius ≤ cuttingCollarWidth (G.delta b.1.1),
      ∃ capSide : ∀ b, C({q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × DifferentialGeometry.Topology.symmetricOpenInterval
          (c b).radius // q.2.val ≤ 0}, Topology.Manifold.ThreeBall),
        (∀ b q (hq : 0 ≤ q.2.val), (c b).toFun q = G.discardedCoreCollar b.1 b.2
          ((H.event i).transition.trace.capping.attaching b.1 q.1,
            ⟨q.2.val, hq, q.2.property.2.trans_le (hwidth b)⟩)) ∧
        (∀ b q (hq : q.2.val ≤ 0), (c b).toFun q =
          (H.event i).transition.trace.discardedCap b.1 b.2 (capSide b ⟨q, hq⟩)) := by
  classical
  choose c hwidth capSide hcore hcap using fun b : {b : (H.event i).transition.trace.tubes.Boundary //
      (H.event i).transition.trace.capDiscarded b} =>
    G.exists_discardedCapCollar b.1 b.2
  exact ⟨c, hwidth, capSide, hcore, hcap⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord
