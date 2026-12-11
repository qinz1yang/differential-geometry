module

public import DifferentialGeometry.Geometry.Neck.SpatialFiniteFrontier
public import DifferentialGeometry.Geometry.Neck.SpatialFreshBand
public import DifferentialGeometry.Geometry.Neck.SpatialFrontierOrientation
public import DifferentialGeometry.Geometry.Neck.SpatialLevelGraph
public import DifferentialGeometry.Topology.ThreeManifold.CapCoreAbsorption

@[expose] public section
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.Manifold

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ}

private theorem _root_.DifferentialGeometry.Topology.ThreeManifold.CapCore.exists_extension_of_spatial_neck_frontier
    {W : Set M} (cap : DifferentialGeometry.Topology.ThreeManifold.CapCore W)
    {x : M} (old : SpatialNeck g eps x) (a : ℝ) (ha : |a| ≤ 4)
    (hfront : frontier W = range (fun q : Sphere 2 => old.map (q, a)))
    (heps : eps ≤ Classical.choose (Geometry.Neck.exists_spatial_neck_level_graph_tolerance.{u}))
    (hepsstep : eps ≤ Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, 0}))
    (hneck : Nonempty (SpatialNeck g eps (old.map (old.center, a)))) :
    ∃ (V : Set M) (p : M) (nk : SpatialNeck g eps p)
      (A : PartialDiffeomorph Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Cylinder M ∞),
      Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore V) ∧ W ⊆ V ∧ closure (interior V) = V ∧
      frontier V = range (fun q : Sphere 2 => nk.map (q, 3)) ∧
      p ∈ frontier W ∧
      univ ×ˢ Icc (0 : ℝ) 1 ⊆ A.source ∧
      V = W ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
      frontier W = range (fun q : Sphere 2 => A (q, 0)) ∧
      (∀ q : Sphere 2, A (q, 1) = nk.map (q, 3)) ∧
      A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ W = frontier W ∧
      nk.map '' (univ ×ˢ Icc (1 : ℝ) 2) ⊆ V \ W ∧
      V \ W ⊆ nk.map '' (univ ×ˢ Icc (-4 : ℝ) 4) := by
  classical
  have hW := cap.closure_interior_carrier
  let y := old.map (old.center, a)
  obtain ⟨nk₀⟩ := hneck
  have hgraph := (Classical.choose_spec (Geometry.Neck.exists_spatial_neck_level_graph_tolerance.{u})).2
  obtain ⟨eta, f, hf, hfsmall, hfzero, _, heq⟩ :=
    hgraph eps heps M g x y old nk₀ old.center nk₀.center a 0 ha (by norm_num) nk₀.center_eq.symm
  simp only [sub_zero] at hfsmall
  have hactive : range (fun q => nk₀.map (q, f q)) = frontier W := by
    rw [hfront]
    ext y
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨eta q, (heq q).symm.trans hq⟩
    · rintro ⟨q, hq⟩
      refine ⟨eta.symm q, (heq _).trans ?_⟩
      exact (congrArg (fun z => old.map (z, a)) (eta.apply_symm_apply q)).trans hq
  have hfront₀ : frontier W = range (fun q => nk₀.map (q, f q)) ∪ (∅ : Set M) := by
    simpa only [union_empty] using hactive.symm
  obtain ⟨nk, h, _, hh, hhsmall, hhzero, hgraph_eq, hout⟩ :=
    nk₀.exists_outward_graph_orientation f hf hfsmall hfzero hW isClosed_empty hfront₀
      (disjoint_empty _)
  have hactive' : range (fun q => nk.map (q, h q)) = frontier W := by
    rw [← hactive]
    ext y
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨q, (hgraph_eq q).symm.trans hq⟩
    · rintro ⟨q, hq⟩
      exact ⟨q, (hgraph_eq q).trans hq⟩
  have hpfront : y ∈ frontier W := by
    rw [← hactive']
    exact ⟨nk.center, by simpa only [hhzero] using nk.center_eq⟩
  have hstep :=
    (Classical.choose_spec (exists_spatial_neck_finite_frontier_step_tolerance.{u, 0})).2
  have hfront' : frontier W = range (fun q => nk.map (q, h q)) ∪
      ⋃ i : PEmpty, range (fun q : Sphere 2 => (PEmpty.elim i : SpatialNeck g eps y).map (q, 0)) := by
    simpa only [iUnion_of_empty, union_empty] using hactive'.symm
  rcases hstep eps hepsstep M g y nk PEmpty (fun _ => y) (fun i => PEmpty.elim i)
    (fun _ => 0) (fun i => PEmpty.elim i) (fun i => PEmpty.elim i)
    h hh hhsmall hhzero W hW hfront' (fun i => PEmpty.elim i) hout with ho | hr
  · obtain ⟨A, hA, hformula, hzero, hone, hcompact, hinter, hregular, hfrontV, hfresh⟩ := ho
    have hfrontA : frontier W = range (fun q : Sphere 2 => A (q, 0)) := by
      rw [← hactive']
      congr 1
      exact (funext hzero).symm
    have hside (q : Sphere 2) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
        (hxW : A (q, t) ∈ W) : t = 0 := by
      have hxF : A (q, t) ∈ range (fun q => nk.map (q, h q)) :=
        hinter ▸ (show A (q, t) ∈ A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ W from
          ⟨⟨(q, t), ⟨mem_univ _, ht⟩, rfl⟩, hxW⟩)
      obtain ⟨r, hr⟩ := hxF
      have he : A (q, t) = A (r, 0) := hr.symm.trans (hzero r).symm
      exact congrArg Prod.snd (A.injOn (hA ⟨mem_univ _, ht⟩)
        (hA ⟨mem_univ _, by norm_num⟩) he)
    let V := W ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1)
    refine ⟨V, y, nk, A,
      DifferentialGeometry.Topology.ThreeManifold.CapCore.nonempty_union_cylinder cap A hA hfrontA hside,
      subset_union_left, hregular, ?_, hpfront, hA, rfl, hfrontA, hone,
      hinter.trans hactive', ?_, ?_⟩
    · simpa only [iUnion_of_empty, empty_union] using hfrontV
    · intro y hy
      exact ⟨Or.inr (hfresh hy).1, (hfresh hy).2⟩
    · rintro y ⟨hyV, hyW⟩
      rcases hyV with hyW' | ⟨⟨q, t⟩, ht, hty⟩
      · exact (hyW hyW').elim
      · refine ⟨(q, h q + (3 - h q) * t), ⟨mem_univ _, ?_⟩,
          (hformula q t).symm.trans hty⟩
        constructor <;> nlinarith [ht.2.1, ht.2.2, (abs_lt.mp (hhsmall q)).1,
          (abs_lt.mp (hhsmall q)).2]
  · obtain ⟨i, _⟩ := hr
    exact PEmpty.elim i

private structure _root_.DifferentialGeometry.Geometry.Neck.CapNeckRegion where
  region : Set M
  cap : DifferentialGeometry.Topology.ThreeManifold.CapCore region
  point : M
  neck : SpatialNeck g eps point
  level : ℝ
  level_bound : |level| ≤ 4
  frontier_eq : frontier region = range (fun q : Sphere 2 => neck.map (q, level))

theorem _root_.DifferentialGeometry.Geometry.Neck.exists_spatial_neck_cap_frontier_non_neck_tolerance :
    ∃ eta : ℝ, 0 < eta ∧ ∀ eps : ℝ, eps ≤ eta →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M]
        (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (W : Set M),
        DifferentialGeometry.Topology.ThreeManifold.CapCore W →
        ∀ (x : M) (initial : SpatialNeck g eps x) (a : ℝ), |a| ≤ 4 →
          frontier W = range (fun q : Sphere 2 => initial.map (q, a)) →
          ∃ (K : Set M) (p : M) (neck : SpatialNeck g eps p) (level : ℝ),
            Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K) ∧ W ⊆ K ∧ closure (interior K) = K ∧
            |level| ≤ 4 ∧ frontier K = range (fun q : Sphere 2 => neck.map (q, level)) ∧
            ¬ Nonempty (SpatialNeck g eps (neck.map (neck.center, level))) := by
  classical
  let eta₁ := Classical.choose (Geometry.Neck.exists_spatial_neck_level_graph_tolerance.{u})
  let eta₂ := Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, 0})
  have hη₁ : 0 < eta₁ :=
    (Classical.choose_spec (Geometry.Neck.exists_spatial_neck_level_graph_tolerance.{u})).1
  have hη₂ : 0 < eta₂ :=
    (Classical.choose_spec (exists_spatial_neck_finite_frontier_step_tolerance.{u, 0})).1
  refine ⟨min eta₁ (min eta₂ (1 / 156000)), lt_min hη₁ (lt_min hη₂ (by norm_num)), ?_⟩
  intro eps heps M _ _ _ _ _ g W cap x initial a ha hfront
  have heps₁ : eps ≤ eta₁ := heps.trans (min_le_left _ _)
  have heps₂ : eps ≤ eta₂ := heps.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hepsrec : eps ≤ 1 / 156000 := heps.trans ((min_le_right _ _).trans (min_le_right _ _))
  let S₀ : CapNeckRegion (g := g) (eps := eps) :=
    ⟨W, cap, x, initial, a, ha, hfront⟩
  by_contra hstop
  have hneck (T : CapNeckRegion (g := g) (eps := eps)) (hWT : W ⊆ T.region) :
      Nonempty (SpatialNeck g eps (T.neck.map (T.neck.center, T.level))) := by
    by_contra hn
    exact hstop ⟨T.region, T.point, T.neck, T.level, ⟨T.cap⟩, hWT, T.cap.closure_interior_carrier,
      T.level_bound, T.frontier_eq, hn⟩
  let State := {T : CapNeckRegion (g := g) (eps := eps) // W ⊆ T.region}
  have hnext (T : State) :
      ∃ U : State, T.val.region ⊆ U.val.region ∧
        ∃ (p : M) (nk : SpatialNeck g eps p),
          nk.map '' (univ ×ˢ Icc (1 : ℝ) 2) ⊆ U.val.region \ T.val.region := by
    obtain ⟨V, p, nk, A, hcap, hsub, hregular, hfrontier, _, _, _, _, _, _, hband, _⟩ :=
      (DifferentialGeometry.Topology.ThreeManifold.CapCore.exists_extension_of_spatial_neck_frontier T.val.cap) T.val.neck
        T.val.level T.val.level_bound T.val.frontier_eq heps₁ heps₂ (hneck T.val T.property)
    let U : CapNeckRegion (g := g) (eps := eps) :=
      ⟨V, hcap.some, p, nk, 3, by norm_num, hfrontier⟩
    exact ⟨⟨U, T.property.trans hsub⟩, hsub, p, nk, hband⟩
  choose next hstep using hnext
  let seq : ℕ → State := fun n => next^[n] ⟨S₀, subset_rfl⟩
  have hseq (n : ℕ) : seq (n + 1) = next (seq n) := Function.iterate_succ_apply' _ _ _
  have hmono : Monotone (fun n => (seq n).val.region) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hseq]
    exact (hstep (seq n)).1
  have hband (n : ℕ) : ∃ (p : M) (nk : SpatialNeck g eps p),
      nk.map '' (univ ×ˢ Icc (1 : ℝ) 2) ⊆ (seq (n + 1)).val.region \ (seq n).val.region := by
    rw [hseq]
    exact (hstep (seq n)).2
  choose point neck hfresh using hband
  exact Geometry.Neck.not_forall_spatial_neck_unit_band_subset_sdiff g isCompact_univ hepsrec point neck
    (fun _ => mem_univ _) (fun n => (seq n).val.region) hmono hfresh

end DifferentialGeometry.Geometry.Neck
