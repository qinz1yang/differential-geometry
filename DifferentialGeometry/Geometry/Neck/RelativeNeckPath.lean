module

public import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
public import DifferentialGeometry.Geometry.Metric.Collar.TransverseShortcuts
public import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
public import DifferentialGeometry.Geometry.Neck.CollarMetricControl
public import DifferentialGeometry.Geometry.Neck.SpatialFiniteFrontier
public import DifferentialGeometry.Geometry.Neck.SpatialFreshBand
public import DifferentialGeometry.Geometry.Neck.SpatialFrontierOrientation
public import DifferentialGeometry.Topology.Manifold.CylinderCollar.SlabGluing
public import DifferentialGeometry.Geometry.Metric.Pullback.LocalDistance
public import DifferentialGeometry.Geometry.Comparison.BallCapture
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.PartialDiffeomorph
public import DifferentialGeometry.Geometry.Metric.Isometry.PartialDiffeomorph
public import DifferentialGeometry.Geometry.Neck.SpatialTransport
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

noncomputable section

open Set Function Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Neck

universe u v

section RelativeNeckPath

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) {eps : ℝ}
  {ι : Type v} [Finite ι] (point : ι → M) (savedNeck : ∀ i, SpatialNeck g eps (point i))
  (savedLevel : ι → ℝ) (W : Set M) (lower : Sphere 2 → M)

private structure RelativeNeckPath where
  map : PartialDiffeomorph CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Cylinder M ∞
  source : univ ×ˢ Icc (0 : ℝ) 1 ⊆ map.source
  lower_eq : ∀ q, map (q, 0) = lower q
  point : M
  neck : SpatialNeck g eps point
  level : ℝ
  bound : |level| ≤ 4
  upperParam : Sphere 2 ≃ₘ⟮SphereModel, SphereModel⟯ Sphere 2
  upper_eq : ∀ q, map (q, 1) = neck.map (upperParam q, level)
  inter_base : map '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ W = range lower
  upper_outside : Disjoint (range (fun q : Sphere 2 => neck.map (q, level))) W
  regular : closure (interior (W ∪ map '' (univ ×ˢ Icc (0 : ℝ) 1))) =
    W ∪ map '' (univ ×ˢ Icc (0 : ℝ) 1)
  frontier : frontier (W ∪ map '' (univ ×ˢ Icc (0 : ℝ) 1)) =
    range (fun q : Sphere 2 => neck.map (q, level)) ∪
      ⋃ i, range (fun q : Sphere 2 => (savedNeck i).map (q, savedLevel i))

private def RelativeNeckPath.region
    (T : RelativeNeckPath g point savedNeck savedLevel W lower) : Set M :=
  W ∪ T.map '' (univ ×ˢ Icc (0 : ℝ) 1)

private theorem RelativeNeckPath.outward_graph
    (T : RelativeNeckPath g point savedNeck savedLevel W lower)
    (hlevel : ∀ i, |savedLevel i| ≤ 4)
    (hsaved : ∀ i, range (fun q : Sphere 2 => (savedNeck i).map (q, savedLevel i)) ⊆ W)
    (heps : eps ≤ Classical.choose (Geometry.Neck.exists_spatial_neck_level_graph_tolerance.{u}))
    (hneck : Nonempty (SpatialNeck g eps (T.neck.map (T.neck.center, T.level)))) :
    ∃ (p : M) (nk : SpatialNeck g eps p) (f : Sphere 2 → ℝ)
      (κ : Sphere 2 ≃ₘ⟮SphereModel, SphereModel⟯ Sphere 2),
      ContMDiff SphereModel 𝓘(ℝ) ∞ f ∧ (∀ q, |f q| < 1 / 10) ∧ f nk.center = 0 ∧
      (∀ q, nk.map (q, f q) = T.map (κ q, 1)) ∧
      _root_.frontier T.region = range (fun q => nk.map (q, f q)) ∪
        ⋃ i, range (fun q : Sphere 2 => (savedNeck i).map (q, savedLevel i)) ∧
      (∀ i, Disjoint (range (fun q => nk.map (q, f q)))
        (range (fun q : Sphere 2 => (savedNeck i).map (q, savedLevel i)))) ∧
      (∃ r > 0, ∀ t, 0 < t → t < r → nk.map (nk.center, t) ∉ T.region) := by
  let x := T.neck.map (T.neck.center, T.level)
  obtain ⟨nk₀⟩ := hneck
  obtain ⟨η, h, hh, hsmall, hzero, _, heq⟩ :=
    (Classical.choose_spec (Geometry.Neck.exists_spatial_neck_level_graph_tolerance.{u})).2
      eps heps M g T.point x T.neck nk₀ T.neck.center nk₀.center T.level 0
      T.bound (by norm_num) nk₀.center_eq.symm
  simp only [sub_zero] at hsmall
  have hrange : range (fun q => nk₀.map (q, h q)) =
      range (fun q : Sphere 2 => T.neck.map (q, T.level)) := by
    ext y
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨η q, (heq q).symm.trans hq⟩
    · rintro ⟨q, hq⟩
      refine ⟨η.symm q, (heq _).trans ?_⟩
      rw [η.apply_symm_apply]
      exact hq
  let S := ⋃ i, range (fun q : Sphere 2 => (savedNeck i).map (q, savedLevel i))
  have hfront : _root_.frontier T.region = range (fun q => nk₀.map (q, h q)) ∪ S := by
    rw [hrange]
    exact T.frontier
  have hsub : S ⊆ W := iUnion_subset hsaved
  have hdis : Disjoint (range (fun q => nk₀.map (q, h q))) S := by
    rw [hrange]
    exact T.upper_outside.mono_right hsub
  have hclosed : IsClosed S := by
    apply isClosed_iUnion_of_finite
    intro i
    have hlen : (4 : ℝ) < eps⁻¹ :=
      (lt_inv_comm₀ (by norm_num) (savedNeck i).eps_pos).mpr
        (by linarith [(savedNeck i).eps_small])
    exact (isCompact_range ((savedNeck i).map.contMDiffOn_toFun.continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) (fun q => (savedNeck i).domain
        ⟨mem_univ _, by constructor <;> linarith [(abs_le.mp (hlevel i)).1,
          (abs_le.mp (hlevel i)).2]⟩))).isClosed
  obtain ⟨nk, f, _, hf, hfsmall, hfzero, hphysical, hout⟩ :=
    nk₀.exists_outward_graph_orientation h hh hsmall hzero T.regular hclosed hfront hdis
  let κ := η.trans T.upperParam.symm
  have hmap (q : Sphere 2) : nk.map (q, f q) = T.map (κ q, 1) := by
    rw [hphysical, heq, T.upper_eq]
    exact congrArg (fun z => T.neck.map (z, T.level))
      (T.upperParam.apply_symm_apply (η q)).symm
  have hequal : (fun q => nk.map (q, f q)) = (fun q => nk₀.map (q, h q)) := funext hphysical
  refine ⟨x, nk, f, κ, hf, hfsmall, hfzero, hmap, ?_, ?_, hout⟩
  · rw [hequal]
    exact hfront
  · intro i
    rw [hequal, hrange]
    exact T.upper_outside.mono_right (hsaved i)

private def RelativeNeckPath.returned
    (T : RelativeNeckPath g point savedNeck savedLevel W lower) : Prop :=
  ∃ (i : ι) (ρ : Sphere 2 ≃ₘ⟮SphereModel, SphereModel⟯ Sphere 2)
    (R : PartialDiffeomorph CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Cylinder M ∞),
    univ ×ˢ Icc (0 : ℝ) 1 ⊆ R.source ∧
    (∀ q, R (q, 0) = lower q) ∧
    (∀ q, R (q, 1) = (savedNeck i).map (ρ q, savedLevel i)) ∧
    T.region ⊆ W ∪ R '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
    R '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ W =
      range lower ∪ range (fun q : Sphere 2 => (savedNeck i).map (q, savedLevel i)) ∧
    closure (interior (W ∪ R '' (univ ×ˢ Icc (0 : ℝ) 1))) =
      W ∪ R '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
    _root_.frontier (W ∪ R '' (univ ×ˢ Icc (0 : ℝ) 1)) =
      ⋃ j : {j // j ≠ i}, range (fun q : Sphere 2 => (savedNeck j.val).map (q, savedLevel j.val))

private theorem RelativeNeckPath.advance_or_return
    (T : RelativeNeckPath g point savedNeck savedLevel W lower)
    (hlevel : ∀ i, |savedLevel i| ≤ 4)
    (hsaved : ∀ i, range (fun q : Sphere 2 => (savedNeck i).map (q, savedLevel i)) ⊆ W)
    (hpair : Pairwise fun i j =>
      Disjoint (range (fun q : Sphere 2 => (savedNeck i).map (q, savedLevel i)))
        (range (fun q : Sphere 2 => (savedNeck j).map (q, savedLevel j))))
    (hlower : ∀ i, Disjoint (range lower)
      (range (fun q : Sphere 2 => (savedNeck i).map (q, savedLevel i))))
    (heps : eps ≤ Classical.choose (Geometry.Neck.exists_spatial_neck_level_graph_tolerance.{u}))
    (hepsstep : eps ≤ Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, v}))
    (hneck : Nonempty (SpatialNeck g eps (T.neck.map (T.neck.center, T.level)))) :
    T.returned ∨ ∃ U : RelativeNeckPath g point savedNeck savedLevel W lower,
      T.region ⊆ U.region ∧ ∃ (p : M) (nk : SpatialNeck g eps p),
        nk.map '' (univ ×ˢ Icc (1 : ℝ) 2) ⊆ U.region \ T.region := by
  classical
  obtain ⟨p, nk, f, κ, hf, hsmall, hzero, hmap, hfront, hdis, hout⟩ :=
    RelativeNeckPath.outward_graph g point savedNeck savedLevel W lower T hlevel hsaved heps hneck
  have hstep := (Classical.choose_spec (exists_spatial_neck_finite_frontier_step_tolerance.{u, v})).2
  have hupper : range (fun q : Sphere 2 => nk.map (q, f q)) =
      T.map '' (univ ×ˢ ({1} : Set ℝ)) := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨(κ q, 1), ⟨mem_univ _, rfl⟩, (hmap q).symm⟩
    · rintro ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
      have ht : t = 1 := ht
      subst t
      refine ⟨κ.symm q, ?_⟩
      change nk.map (κ.symm q, f (κ.symm q)) = T.map (q, 1)
      rw [hmap, κ.apply_symm_apply]
  have hupperT : T.map '' (univ ×ˢ ({1} : Set ℝ)) ⊆
      T.map '' (univ ×ˢ Icc (0 : ℝ) 1) := image_mono (by
    rintro ⟨q,t⟩ ⟨hq,ht⟩
    have ht : t = 1 := ht
    exact ⟨hq, ht ▸ (by norm_num : (1 : ℝ) ∈ Icc 0 1)⟩)
  have hupperW : Disjoint (range (fun q : Sphere 2 => nk.map (q, f q))) W := by
    rw [hupper]
    rw [disjoint_left]
    rintro y ⟨⟨q,t⟩,⟨_,ht⟩,rfl⟩ hy
    have ht : t = 1 := ht
    subst t
    exact disjoint_left.mp T.upper_outside
      ⟨T.upperParam q, (T.upper_eq q).symm⟩ hy
  rcases hstep eps hepsstep M g p nk ι point savedNeck savedLevel hlevel hpair f hf hsmall hzero
      T.region T.regular hfront hdis hout with hadvance | hreturn
  · right
    obtain ⟨A, hA, _, hA0, hA1, _, hinter, hregular, hnewfront, hfresh⟩ := hadvance
    have hmeet : T.map '' (univ ×ˢ Icc (0 : ℝ) 1) ∩
        A '' (univ ×ˢ Icc (0 : ℝ) 1) = T.map '' (univ ×ˢ ({1} : Set ℝ)) := by
      apply Subset.antisymm
      · intro y hy
        have hh := hinter ▸ (show y ∈ A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ T.region from
          ⟨hy.2, Or.inr hy.1⟩)
        exact hupper ▸ hh
      · intro y hy
        have hh := hinter.symm ▸ (hupper.symm ▸ hy)
        exact ⟨hupperT hy, hh.1⟩
    obtain ⟨R, hR, hRi, hR0, hR1, _, _⟩ :=
      DifferentialGeometry.Topology.Manifold.exists_unit_slab_concatenation T.map A κ
        T.source hA (fun q => (hA0 q).trans (hmap q)) hmeet
    have hregion : W ∪ R '' (univ ×ˢ Icc (0 : ℝ) 1) =
        T.region ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1) := by rw [hRi, ← union_assoc]; rfl
    have hbase : R '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ W = range lower := by
      rw [hRi, union_inter_distrib_right, T.inter_base]
      have hAW : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ W = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        have hu := hinter ▸ (show y ∈ A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ T.region from
          ⟨hy.1, Or.inl hy.2⟩)
        exact disjoint_left.mp hupperW hu hy.2
      rw [hAW, union_empty]
    have hnewoutside : Disjoint (range (fun q : Sphere 2 => nk.map (q, (3 : ℝ)))) W := by
      rw [disjoint_left]
      rintro y ⟨q,rfl⟩ hy
      have hu := hinter ▸ (show A (q,1) ∈ A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ T.region from
        ⟨⟨(q,1), ⟨mem_univ _, by norm_num⟩, rfl⟩, Or.inl ((hA1 q).symm ▸ hy)⟩)
      obtain ⟨z,hz⟩ := hu
      have hh : A (z,0) = A (q,1) := (hA0 z).trans hz
      have hc := congrArg Prod.snd (A.injOn (hA ⟨mem_univ _, by norm_num⟩)
        (hA ⟨mem_univ _, by norm_num⟩) hh)
      norm_num at hc
    let U : RelativeNeckPath g point savedNeck savedLevel W lower :=
      ⟨R,hR,(fun q => (hR0 q).trans (T.lower_eq q)),p,nk,3,by norm_num,κ.symm,
        (fun q => (hR1 q).trans (hA1 (κ.symm q))),hbase,hnewoutside,
        (by rw [hregion]; exact hregular), (by rw [hregion]; simpa only [union_comm] using hnewfront)⟩
    refine ⟨U, ?_, p, nk, ?_⟩
    · change T.region ⊆ W ∪ R '' (univ ×ˢ Icc (0 : ℝ) 1)
      rw [hregion]
      exact subset_union_left
    · intro y hy
      change y ∈ (W ∪ R '' (univ ×ˢ Icc (0 : ℝ) 1)) \ T.region
      rw [hregion]
      exact ⟨Or.inr (hfresh hy).1, (hfresh hy).2⟩
  · left
    obtain ⟨i,η,A,hA,hA0,hA1,_,hinter,hregular,hnewfront⟩ := hreturn
    have hsavedDisjoint : Disjoint
        (T.map '' (univ ×ˢ Icc (0 : ℝ) 1))
        (range (fun q : Sphere 2 => (savedNeck i).map (q, savedLevel i))) := by
      rw [disjoint_left]
      intro y hyR hyS
      have hyL : y ∈ range lower := T.inter_base ▸ ⟨hyR, hsaved i hyS⟩
      exact disjoint_left.mp (hlower i) hyL hyS
    have hmeet : T.map '' (univ ×ˢ Icc (0 : ℝ) 1) ∩
        A '' (univ ×ˢ Icc (0 : ℝ) 1) = T.map '' (univ ×ˢ ({1} : Set ℝ)) := by
      apply Subset.antisymm
      · intro y hy
        have hh := hinter ▸ (show y ∈ A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ T.region from
          ⟨hy.2, Or.inr hy.1⟩)
        exact hh.elim (fun h => hupper ▸ h)
          (fun h => False.elim (disjoint_left.mp hsavedDisjoint hy.1 h))
      · intro y hy
        have hh : y ∈ A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ T.region :=
          hinter.symm ▸ (show y ∈ range (fun q => nk.map (q, f q)) ∪
            range (fun q : Sphere 2 => (savedNeck i).map (q, savedLevel i)) from
              Or.inl (hupper.symm ▸ hy))
        exact ⟨hupperT hy, hh.1⟩
    obtain ⟨R,hR,hRi,hR0,hR1,_,_⟩ :=
      DifferentialGeometry.Topology.Manifold.exists_unit_slab_concatenation T.map A κ
        T.source hA (fun q => (hA0 q).trans (hmap q)) hmeet
    have hregion : W ∪ R '' (univ ×ˢ Icc (0 : ℝ) 1) =
        T.region ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1) := by rw [hRi, ← union_assoc]; rfl
    refine ⟨i, κ.symm.trans η, R,hR,fun q => (hR0 q).trans (T.lower_eq q),
      fun q => (hR1 q).trans (hA1 (κ.symm q)), ?_, ?_, ?_, ?_⟩
    · rw [hregion]
      exact subset_union_left
    · rw [hRi, union_inter_distrib_right, T.inter_base]
      congr 1
      apply Subset.antisymm
      · intro y hy
        have hh := hinter ▸ (show y ∈ A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ T.region from
          ⟨hy.1, Or.inl hy.2⟩)
        exact hh.elim (fun h => False.elim (disjoint_left.mp hupperW h hy.2)) id
      · intro y hy
        have hh : y ∈ A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ T.region :=
          hinter.symm ▸ (show y ∈ range (fun q => nk.map (q, f q)) ∪
            range (fun q : Sphere 2 => (savedNeck i).map (q, savedLevel i)) from Or.inr hy)
        exact ⟨hh.1, hsaved i hy⟩
    · rw [hregion]
      exact hregular
    · rw [hregion]
      exact hnewfront

private theorem RelativeNeckPath.exists_stopped_or_returned
    (hcompact : IsCompact (closure Wᶜ))
    (T₀ : RelativeNeckPath g point savedNeck savedLevel W lower)
    (hlevel : ∀ i, |savedLevel i| ≤ 4)
    (hsaved : ∀ i, range (fun q : Sphere 2 => (savedNeck i).map (q, savedLevel i)) ⊆ W)
    (hpair : Pairwise fun i j =>
      Disjoint (range (fun q : Sphere 2 => (savedNeck i).map (q, savedLevel i)))
        (range (fun q : Sphere 2 => (savedNeck j).map (q, savedLevel j))))
    (hlower : ∀ i, Disjoint (range lower)
      (range (fun q : Sphere 2 => (savedNeck i).map (q, savedLevel i))))
    (heps : eps ≤ Classical.choose (Geometry.Neck.exists_spatial_neck_level_graph_tolerance.{u}))
    (hepsstep : eps ≤ Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u, v}))
    (hepsrec : eps ≤ 1 / 156000) :
    ∃ T : RelativeNeckPath g point savedNeck savedLevel W lower,
      T₀.region ⊆ T.region ∧
        (¬ Nonempty (SpatialNeck g eps (T.neck.map (T.neck.center, T.level))) ∨ T.returned) := by
  classical
  by_contra hstop
  let State := {T : RelativeNeckPath g point savedNeck savedLevel W lower // T₀.region ⊆ T.region}
  have hnecks (T : State) : Nonempty (SpatialNeck g eps (T.val.neck.map (T.val.neck.center,T.val.level))) := by
    by_contra hn
    exact hstop ⟨T.val,T.property,Or.inl hn⟩
  have hnext (T : State) :
      ∃ U : State, T.val.region ⊆ U.val.region ∧
        ∃ (p : M) (nk : SpatialNeck g eps p),
          nk.map '' (univ ×ˢ Icc (1 : ℝ) 2) ⊆ U.val.region \ T.val.region := by
    rcases RelativeNeckPath.advance_or_return g point savedNeck savedLevel W lower T.val hlevel hsaved hpair hlower heps hepsstep (hnecks T) with hr | ha
    · exact (hstop ⟨T.val,T.property,Or.inr hr⟩).elim
    · obtain ⟨U,hsub,p,nk,hfresh⟩ := ha
      exact ⟨⟨U,T.property.trans hsub⟩,hsub,p,nk,hfresh⟩
  choose next hstep using hnext
  let seq : ℕ → State := fun n => next^[n] ⟨T₀,subset_rfl⟩
  have hseq (n : ℕ) : seq (n+1) = next (seq n) := Function.iterate_succ_apply' _ _ _
  have hmono : Monotone (fun n => (seq n).val.region) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hseq]
    exact (hstep (seq n)).1
  have hband (n : ℕ) : ∃ (p : M) (nk : SpatialNeck g eps p),
      nk.map '' (univ ×ˢ Icc (1 : ℝ) 2) ⊆ (seq (n+1)).val.region \ (seq n).val.region := by
    rw [hseq]
    exact (hstep (seq n)).2
  choose p nk hband using hband
  have hp (n : ℕ) : (nk n).map ((nk n).center, 3/2) ∈ closure Wᶜ := by
    apply subset_closure
    intro hw
    exact (hband n ⟨((nk n).center,3/2),⟨mem_univ _,by norm_num⟩,rfl⟩).2 (Or.inl hw)
  exact not_forall_spatial_neck_unit_band_subset_sdiff g hcompact hepsrec p nk
    hp (fun n => (seq n).val.region) hmono hband

omit [Finite ι] in
theorem exists_spatial_neck_cylinder_stop_or_return_tolerance :
    ∃ eta : ℝ, 0 < eta ∧ ∀ eps : ℝ, eps ≤ eta →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
        (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
        (ι : Type v) [Finite ι] (point : ι → M)
        (saved : ∀ i, SpatialNeck g eps (point i)) (level : ι → ℝ) (W : Set M),
        IsCompact (closure Wᶜ) →
        (∀ i, |level i| ≤ 4) →
        (∀ i, range (fun q : Sphere 2 => (saved i).map (q, level i)) ⊆ W) →
        Pairwise (fun i j => Disjoint
          (range (fun q : Sphere 2 => (saved i).map (q, level i)))
          (range (fun q : Sphere 2 => (saved j).map (q, level j)))) →
        ∀ (A : PartialDiffeomorph CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Cylinder M ∞),
          univ ×ˢ Icc (0 : ℝ) 1 ⊆ A.source →
          (∀ i, Disjoint (range (fun q : Sphere 2 => A (q,0)))
            (range (fun q : Sphere 2 => (saved i).map (q,level i)))) →
          ∀ (p : M) (nk : SpatialNeck g eps p) (a : ℝ)
            (κ : Sphere 2 ≃ₘ⟮SphereModel,SphereModel⟯ Sphere 2), |a| ≤ 4 →
            (∀ q : Sphere 2, A (q,1) = nk.map (κ q,a)) →
            A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ W = range (fun q : Sphere 2 => A (q,0)) →
            Disjoint (range (fun q : Sphere 2 => nk.map (q,a))) W →
            closure (interior (W ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1))) =
              W ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1) →
            frontier (W ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1)) =
              range (fun q : Sphere 2 => nk.map (q,a)) ∪
                ⋃ i, range (fun q : Sphere 2 => (saved i).map (q,level i)) →
            (∃ (R : PartialDiffeomorph CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Cylinder M ∞) (p' : M)
              (nk' : SpatialNeck g eps p') (a' : ℝ) (κ' : Sphere 2 ≃ₘ⟮SphereModel,SphereModel⟯ Sphere 2),
              univ ×ˢ Icc (0 : ℝ) 1 ⊆ R.source ∧ |a'| ≤ 4 ∧
              (∀ q : Sphere 2, R (q,0) = A (q,0)) ∧
              (∀ q : Sphere 2, R (q,1) = nk'.map (κ' q,a')) ∧
              W ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ W ∪ R '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
              R '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ W = range (fun q : Sphere 2 => A (q,0)) ∧
              Disjoint (range (fun q : Sphere 2 => nk'.map (q,a'))) W ∧
              closure (interior (W ∪ R '' (univ ×ˢ Icc (0 : ℝ) 1))) =
                W ∪ R '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
              frontier (W ∪ R '' (univ ×ˢ Icc (0 : ℝ) 1)) =
                range (fun q : Sphere 2 => nk'.map (q,a')) ∪
                  ⋃ i, range (fun q : Sphere 2 => (saved i).map (q,level i)) ∧
              ¬ Nonempty (SpatialNeck g eps (nk'.map (nk'.center,a')))) ∨
            (∃ (i : ι) (ρ : Sphere 2 ≃ₘ⟮SphereModel,SphereModel⟯ Sphere 2)
              (R : PartialDiffeomorph CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Cylinder M ∞),
              univ ×ˢ Icc (0 : ℝ) 1 ⊆ R.source ∧
              (∀ q : Sphere 2, R (q,0) = A (q,0)) ∧
              (∀ q : Sphere 2, R (q,1) = (saved i).map (ρ q,level i)) ∧
              W ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ W ∪ R '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
              R '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ W =
                range (fun q : Sphere 2 => A (q,0)) ∪
                  range (fun q : Sphere 2 => (saved i).map (q,level i)) ∧
              closure (interior (W ∪ R '' (univ ×ˢ Icc (0 : ℝ) 1))) =
                W ∪ R '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
              frontier (W ∪ R '' (univ ×ˢ Icc (0 : ℝ) 1)) =
                ⋃ j : {j // j ≠ i}, range (fun q : Sphere 2 => (saved j.val).map (q,level j.val))) := by
  let η₁ := Classical.choose (Geometry.Neck.exists_spatial_neck_level_graph_tolerance.{u})
  have hη₁ : 0 < η₁ := (Classical.choose_spec (Geometry.Neck.exists_spatial_neck_level_graph_tolerance.{u})).1
  let η₂ := Classical.choose (exists_spatial_neck_finite_frontier_step_tolerance.{u,v})
  have hη₂ : 0 < η₂ := (Classical.choose_spec (exists_spatial_neck_finite_frontier_step_tolerance.{u,v})).1
  refine ⟨min η₁ (min η₂ (1/156000)),lt_min hη₁ (lt_min hη₂ (by norm_num)),?_⟩
  intro eps heps M _ _ _ _ g ι _ point saved level W hcompact hlevel hsaved hpair A hA hlower
    p nk a κ ha hupper hinter hout hregular hfront
  let T₀ : RelativeNeckPath g point saved level W (fun q => A (q,0)) :=
    ⟨A,hA,(fun _ => rfl),p,nk,a,ha,κ,hupper,hinter,hout,hregular,hfront⟩
  obtain ⟨T,hsub,hstop | hreturn⟩ := RelativeNeckPath.exists_stopped_or_returned
    g point saved level W (fun q => A (q,0)) hcompact T₀ hlevel hsaved hpair hlower
    (heps.trans (min_le_left _ _))
    (heps.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (heps.trans ((min_le_right _ _).trans (min_le_right _ _)))
  · exact Or.inl ⟨T.map,T.point,T.neck,T.level,T.upperParam,T.source,T.bound,T.lower_eq,
      T.upper_eq,hsub,T.inter_base,T.upper_outside,T.regular,T.frontier,hstop⟩
  · obtain ⟨i,ρ,R,hR,hR0,hR1,hTR,hRW,hregular,hfront⟩ := hreturn
    exact Or.inr ⟨i,ρ,R,hR,hR0,hR1,hsub.trans hTR,hRW,hregular,hfront⟩

end RelativeNeckPath

theorem exists_spatialNeck_window_edist_le :
    ∃ D : ℝ, 0 < D ∧ ∀ {M : Type v} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) {eps : ℝ} {p : M}
      (nk : SpatialNeck g eps p), ∀ y ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹,
        riemannianEDistOf g p (nk.map y) ≤
          ENNReal.ofReal ((D + 2 * eps⁻¹) / Real.sqrt (metricScalarAt g p)) := by
  obtain ⟨D, hD, hsh⟩ := Geometry.Metric.exists_transverse_shortcuts_uniform_in_manifold.{v}
  refine ⟨D, hD, ?_⟩
  intro M _ _ _ g eps p nk y hy
  obtain ⟨σ, z⟩ := y
  have hz : z ∈ Ioo (-eps⁻¹) eps⁻¹ := hy.2
  have heps0 : 0 < eps := nk.eps_pos
  have heps1 : eps ≤ 1 := by linarith [nk.eps_small]
  set Q := metricScalarAt g p
  have hQ : 0 < Q := nk.Q_pos
  let sg := scaleMetric Q hQ g
  let U : Set Cylinder := univ ×ˢ Ioo (-eps⁻¹) eps⁻¹
  have hlevel : ∀ w : Sphere 2, ((w, (0 : ℝ)) : Cylinder) ∈ U :=
    fun w => ⟨trivial, neg_neg_of_pos (inv_pos.mpr heps0), inv_pos.mpr heps0⟩
  obtain ⟨gamma, hstart, hend, hgamma, -, hlen⟩ := hsh M nk.cylinder
    (fun _ => nk.cylinder.metric 0) (fun _ => sg) nk.map U {0} ⌈eps⁻¹⌉₊ eps 0
    nk.comparison rfl heps0.le heps1 (mem_singleton 0) nk.domain hlevel nk.center σ
  have h1 : riemannianEDistOf sg (nk.map (nk.center, 0)) (nk.map (σ, 0)) ≤ ENNReal.ofReal D := by
    have hd := edistOf_le_metricPathELength sg (by norm_num : (0 : ℝ) ≤ 1) hgamma
    rw [hstart, hend] at hd
    exact hd.trans hlen
  have hzlt : |z| < eps⁻¹ := abs_lt.mpr ⟨hz.1, hz.2⟩
  have hslab : univ ×ˢ Icc (-|z|) |z| ⊆ U := fun w hw =>
    ⟨trivial, by linarith [hw.2.1], by linarith [hw.2.2]⟩
  have h2 := Geometry.Neck.collar_axial_edist_le nk.cylinder (fun _ => sg) nk.map nk.comparison rfl heps0.le
    (mem_singleton 0) nk.domain hslab σ ⟨neg_abs_le z, le_abs_self z⟩
  have hzabs : |z| ≤ eps⁻¹ := hzlt.le
  have hsq : Real.sqrt (1 + eps) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have h2' : riemannianEDistOf sg (nk.map (σ, 0)) (nk.map (σ, z)) ≤
      ENNReal.ofReal (2 * eps⁻¹) := by
    rw [DifferentialGeometry.riemannianEDistOf_comm]
    exact h2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul hsq hzabs (abs_nonneg z)
      (by norm_num)))
  have htri := (DifferentialGeometry.riemannianEDistOf_triangle sg (nk.map (nk.center, 0))
    (nk.map (σ, 0))
    (nk.map (σ, z))).trans (add_le_add h1 h2')
  rw [← ENNReal.ofReal_add hD.le (by positivity), nk.center_eq] at htri
  change riemannianEDistOf (scaleMetric Q hQ g) p (nk.map (σ, z)) ≤ _ at htri
  rw [edistOf_scale] at htri
  have hs : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  rw [ENNReal.ofReal_div_of_pos hs, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hs))
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact htri

section LocalTransport

variable {N M : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N] [SigmaCompactSpace N]
  [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {h : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N} {eps : ℝ}

private def mapIsometryLocal {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [CompleteSpace E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {Z : Type*} [TopologicalSpace Z] [ChartedSpace H' Z]
    [IsManifold J ∞ Z] [T2Space Z]
    {k : ℝ → SmoothRiemannianMetric J Z} {g₁ : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N}
    {g₂ : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {F : Z → N} {V : Set Z} {times : Set ℝ}
    {order : ℕ} {eps : ℝ} (C : MetricComparisonOn k g₁ F V times order eps)
    (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞)
    (hiso : ∀ s, ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      (g₂ s).inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) = (g₁ s).inner z v w)
    (hF : ∀ y ∈ V, MDifferentiableAt J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y) (hV : ∀ y ∈ V, F y ∈ e.source) :
    MetricComparisonOn k g₂ (fun y => e (F y)) V times order eps where
  pullback := C.pullback
  pullback_eq s y hy v := by
    have hc : mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun y => e (F y)) y =
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e (F y)).comp (mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y) :=
      mfderiv_comp y (e.mdifferentiableAt (by decide) (hV y hy)) (hF y hy)
    rw [C.pullback_eq s y hy v, hc, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hiso s (F y) (hV y hy)]
  jet := C.jet
  jet_zero := C.jet_zero
  jet_succ := C.jet_succ
  equivalence := C.equivalence
  close := C.close

private def spatialNeckPushforwardLocal {p : N} (nk : SpatialNeck h eps p) (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      g.inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) = h.inner z v w)
    (hwin : ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, nk.map z ∈ e.source) :
    SpatialNeck g eps (e p) := by
  have hp : p ∈ e.source := by
    have h0 := hwin _ (center_mem_neckWindow nk.eps_pos nk.center)
    rwa [nk.center_eq] at h0
  have hQ : 0 < metricScalarAt g (e p) := by
    rw [metricScalarAt_eq_of_isometryOn e hiso hp]
    exact nk.Q_pos
  have hscale : ∀ (_ : ℝ), ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      (DifferentialGeometry.scaleMetric (metricScalarAt g (e p)) hQ g).inner (e z)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) =
        (DifferentialGeometry.scaleMetric (metricScalarAt h p) nk.Q_pos h).inner z v w := by
    intro _ z hz v w
    rw [scaleMetric_inner, scaleMetric_inner,
      metricScalarAt_eq_of_isometryOn e hiso hp, hiso z hz v w]
  exact {
    eps_pos := nk.eps_pos
    eps_small := nk.eps_small
    Q_pos := hQ
    cylinder := nk.cylinder
    map := nk.map.trans e
    center := nk.center
    center_eq := by
      change e (nk.map (nk.center, 0)) = e p
      rw [nk.center_eq]
    domain := fun z hz => ⟨nk.domain hz, hwin z hz⟩
    comparison := (mapIsometryLocal nk.comparison) e
      hscale
      (fun y hy => nk.map.mdifferentiableAt (by decide) (nk.domain hy)) hwin }

theorem exists_neckAlternatives_localPull_of_metric_lower :
    ∃ D : ℝ, 0 < D ∧ ∀ {M N : Type v} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [TopologicalSpace N]
      [ChartedSpace ThreeSpace N] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N]
      (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (h0 : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N) {f : N → M}
      (hf : IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ f), Injective f → ∀ (z : N) {r L eps C : ℝ},
      0 < r → 0 < L → 1 ≤ C → IsCompact (riemannianClosedBallOf h0 z r) →
      (∀ y ∈ riemannianClosedBallOf h0 z r, ∀ u : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
        h0.inner y u u ≤ L ^ 2 * (localPullMetric g f hf).inner y u u) →
      0 < metricScalarAt g (f z) →
      L * (C + (D + 2 * eps⁻¹) * Real.sqrt C) < r * Real.sqrt (metricScalarAt g (f z)) →
      (Nonempty (SpatialNeck g eps (f z)) ∨
        (∃ w : M, Nonempty (SpatialNeck g eps w) ∧
          metricScalarAt g (f z) ≤ C * metricScalarAt g w ∧
          metricScalarAt g w ≤ C * metricScalarAt g (f z) ∧
          riemannianEDistOf g (f z) w < ENNReal.ofReal (C / Real.sqrt (metricScalarAt g (f z)))) ∨
        ∀ y ∈ connectedComponent (f z), metricScalarAt g y ≤ C * metricScalarAt g (f z)) →
      Nonempty (SpatialNeck (localPullMetric g f hf) eps z) ∨
        (∃ w : N, Nonempty (SpatialNeck (localPullMetric g f hf) eps w) ∧
          metricScalarAt (localPullMetric g f hf) z ≤
            C * metricScalarAt (localPullMetric g f hf) w ∧
          metricScalarAt (localPullMetric g f hf) w ≤
            C * metricScalarAt (localPullMetric g f hf) z ∧
          riemannianEDistOf (localPullMetric g f hf) z w <
            ENNReal.ofReal (C / Real.sqrt (metricScalarAt (localPullMetric g f hf) z))) ∨
        ∀ y ∈ connectedComponent z, metricScalarAt (localPullMetric g f hf) y ≤
          C * metricScalarAt (localPullMetric g f hf) z := by
  obtain ⟨D, hD, hwin⟩ := exists_spatialNeck_window_edist_le.{v}
  refine ⟨D, hD, ?_⟩
  intro M N _ _ _ _ _ _ _ _ g h0 f hf hinj z r L eps C hr hL hC hcpt hlower hQ hsmall halt
  set gp := localPullMetric g f hf with hgp
  set Q := metricScalarAt g (f z) with hQdef
  obtain ⟨Φ, hs, ht, hΦ⟩ := LocalDiffeomorph.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
    (hf.isLocalDiffeomorphOn univ) isOpen_univ ⟨z, trivial⟩ hinj.injOn
  have hΦf : (Φ : N → M) = f := hΦ
  have hsrc : Φ.source = univ := hs
  have htgt : Φ.target = range f := by rw [← image_univ]; exact ht
  have hiso : ∀ y ∈ Φ.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
      g.inner (Φ y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ y w) = gp.inner y v w := by
    intro y _ v w
    rw [hgp, localPullMetric_inner, hΦf]
  have hisoS := Metric.isometryOn_symm_of_isometryOn Φ hiso
  have hleft : ∀ y : N, (Φ.symm : M → N) (f y) = y := fun y => by
    rw [← hΦf]
    exact Φ.left_inv' (by rw [hsrc]; exact mem_univ y)
  have hsc : ∀ y : N, metricScalarAt gp y = metricScalarAt g (f y) := fun y =>
    metricScalarAt_localPull g f hf y
  have hcap : riemannianBallOf g (f z) (r / L) ⊆ range f := by
    have h1 := Comparison.PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower h0 g Φ z hr hL hcpt
      (by rw [hsrc]; exact subset_univ _) (fun y hy u => by
        rw [hΦf]
        have h2 := hlower y hy u
        rwa [localPullMetric_inner] at h2)
    rw [hΦf] at h1
    exact h1.trans (image_subset_range _ _)
  have hpull : ∀ {p : M} (nk : SpatialNeck g eps p),
      (∀ y ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, nk.map y ∈ range f) →
        Nonempty (SpatialNeck gp eps ((Φ.symm : M → N) p)) := fun nk hw =>
    ⟨spatialNeckPushforwardLocal nk Φ.symm hisoS (fun y hy => by
      change _ ∈ Φ.target
      rw [htgt]
      exact hw y hy)⟩
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hsC : 1 ≤ Real.sqrt C := Real.one_le_sqrt.mpr hC
  have hρ : (C + (D + 2 * eps⁻¹) * Real.sqrt C) / Real.sqrt Q < r / L := by
    rw [div_lt_div_iff₀ hsQ hL]
    simpa only [mul_comm] using hsmall
  have hrL : 0 < r / L := div_pos hr hL
  rcases halt with hnk | ⟨w, ⟨nk⟩, hQw, hwQ, hd⟩ | hall
  · obtain ⟨nk⟩ := hnk
    have he : 0 < eps := nk.eps_pos
    have hA : 0 < D + 2 * eps⁻¹ :=
      add_pos hD (mul_pos (by norm_num) (inv_pos.mpr he))
    have hin : ∀ y ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, nk.map y ∈ range f := by
      intro y hy
      apply hcap
      refine lt_of_le_of_lt (hwin g nk y hy) ((ENNReal.ofReal_lt_ofReal_iff hrL).mpr ?_)
      refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ hsQ.le) hρ
      exact le_trans (le_mul_of_one_le_right hA.le hsC)
        (le_add_of_nonneg_left (le_trans zero_le_one hC))
    have hn := hpull nk hin
    rw [hleft z] at hn
    exact Or.inl hn
  · have he : 0 < eps := nk.eps_pos
    have hA : 0 < D + 2 * eps⁻¹ :=
      add_pos hD (mul_pos (by norm_num) (inv_pos.mpr he))
    have hRw : 0 < metricScalarAt g w := nk.Q_pos
    have hsRw : 0 < Real.sqrt (metricScalarAt g w) := Real.sqrt_pos.mpr hRw
    have hsq : Real.sqrt Q ≤ Real.sqrt C * Real.sqrt (metricScalarAt g w) := by
      rw [← Real.sqrt_mul (le_trans zero_le_one hC)]
      exact Real.sqrt_le_sqrt hQw
    have hwb : (D + 2 * eps⁻¹) / Real.sqrt (metricScalarAt g w) ≤
        (D + 2 * eps⁻¹) * Real.sqrt C / Real.sqrt Q := by
      rw [div_le_div_iff₀ hsRw hsQ]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsq hA.le
    have hC0 : 0 ≤ C / Real.sqrt Q :=
      div_nonneg (le_trans zero_le_one hC) hsQ.le
    have hsum : C / Real.sqrt Q + (D + 2 * eps⁻¹) / Real.sqrt (metricScalarAt g w) ≤
        (C + (D + 2 * eps⁻¹) * Real.sqrt C) / Real.sqrt Q := by
      rw [add_div C]
      linarith only [hwb]
    have hin : ∀ y ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, nk.map y ∈ range f := by
      intro y hy
      apply hcap
      have h1 := hwin g nk y hy
      change riemannianEDistOf g (f z) (nk.map y) < ENNReal.ofReal (r / L)
      calc riemannianEDistOf g (f z) (nk.map y)
          ≤ riemannianEDistOf g (f z) w + riemannianEDistOf g w (nk.map y) :=
            DifferentialGeometry.riemannianEDistOf_triangle _ _ _ _
        _ < ENNReal.ofReal (C / Real.sqrt Q) +
              ENNReal.ofReal ((D + 2 * eps⁻¹) / Real.sqrt (metricScalarAt g w)) :=
            ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1) hd h1
        _ = ENNReal.ofReal (C / Real.sqrt Q +
              (D + 2 * eps⁻¹) / Real.sqrt (metricScalarAt g w)) :=
            (ENNReal.ofReal_add hC0 (div_nonneg hA.le hsRw.le)).symm
        _ < ENNReal.ofReal (r / L) :=
            (ENNReal.ofReal_lt_ofReal_iff hrL).mpr (lt_of_le_of_lt hsum hρ)
    have hwball : riemannianEDistOf g (f z) w < ENNReal.ofReal (r / L) := by
      refine lt_of_lt_of_le hd (ENNReal.ofReal_le_ofReal ?_)
      refine le_trans ?_ hρ.le
      exact div_le_div_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg hA.le (le_trans zero_le_one hsC))) hsQ.le
    obtain ⟨w', hw', hdist⟩ :=
      exists_riemannianEDistOf_localPullMetric_eq_of_ball_subset_range g hf hinj z hcap hwball
    have hn := hpull nk hin
    rw [← hw', hleft w'] at hn
    refine Or.inr (Or.inl ⟨w', hn, ?_, ?_, ?_⟩)
    · rw [hsc, hsc, hw']
      exact hQw
    · rw [hsc, hsc, hw']
      exact hwQ
    · rw [hdist, hsc]
      exact hd
  · refine Or.inr (Or.inr fun y hy => ?_)
    rw [hsc, hsc]
    exact hall (f y) (hf.contMDiff.continuous.image_connectedComponent_subset z ⟨y, hy, rfl⟩)

end LocalTransport

end DifferentialGeometry.Geometry.Neck
