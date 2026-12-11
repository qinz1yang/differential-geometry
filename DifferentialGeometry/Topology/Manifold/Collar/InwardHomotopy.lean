module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation
open scoped Manifold ContDiff Topology ContinuousMap unitInterval

universe u

namespace DifferentialGeometry.Topology.Manifold

private theorem halfPoint_eq_self_of_height (h : EuclideanHalfSpace 1) {s : ℝ} (hs : 0 ≤ s)
    (e : s = h.val 0) : halfSpacePoint s hs = h := by
  subst e
  refine Subtype.ext (PiLp.ext fun j => ?_)
  rw [Subsingleton.elim j 0]
  rfl

private theorem collarZero_mem_source (t : Torus) : (t, halfZero) ∈ halfCollarSource := by
  change (0 : ℝ) < 1
  norm_num

def collarPushHeight (τ a : ℝ) : ℝ := a + τ * max 0 (1 / 2 - a)

private theorem continuous_collarPushHeight : Continuous fun p : ℝ × ℝ => collarPushHeight p.1 p.2 := by
  unfold collarPushHeight
  fun_prop

def collarHalfPoint (s : ℝ) : EuclideanHalfSpace 1 := halfSpacePoint (max s 0) (le_max_right s 0)

private theorem continuous_collarHalfPoint : Continuous collarHalfPoint :=
  Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ => continuous_id.max continuous_const)) _

private theorem collarHalfPoint_val (s : ℝ) : (collarHalfPoint s).val 0 = max s 0 := rfl

def collarPush (τ : ℝ) (q : Torus × EuclideanHalfSpace 1) : Torus × EuclideanHalfSpace 1 :=
  (q.1, collarHalfPoint (collarPushHeight τ (q.2.val 0)))

private theorem continuous_collarPush :
    Continuous fun p : ℝ × (Torus × EuclideanHalfSpace 1) => collarPush p.1 p.2 := by
  unfold collarPush
  refine continuous_snd.fst.prodMk (continuous_collarHalfPoint.comp
    (continuous_collarPushHeight.comp (continuous_fst.prodMk ?_)))
  exact (EuclideanSpace.proj (0 : Fin 1)).continuous.comp
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))

private theorem collarPush_height {τ : ℝ} (q : Torus × EuclideanHalfSpace 1) :
    (collarPush τ q).2.val 0 = max (collarPushHeight τ (q.2.val 0)) 0 := rfl

private theorem collarPushHeight_lt {τ a : ℝ} (hτ1 : τ ≤ 1) (ha : a < 1) :
    collarPushHeight τ a < 1 := by
  unfold collarPushHeight
  rcases le_total a (1 / 2) with h | h
  · rw [max_eq_right (by linarith)]
    nlinarith
  · rw [max_eq_left (by linarith)]
    linarith

private theorem collarPushHeight_zero (a : ℝ) : collarPushHeight 0 a = a := by
  simp [collarPushHeight]

private theorem collarPushHeight_of_half_le {τ a : ℝ} (h : 1 / 2 ≤ a) : collarPushHeight τ a = a := by
  unfold collarPushHeight
  rw [max_eq_left (by linarith)]
  ring

private theorem collarPushHeight_one (a : ℝ) : collarPushHeight 1 a = max a (1 / 2) := by
  unfold collarPushHeight
  rcases le_total a (1 / 2) with h | h
  · rw [max_eq_right (by linarith), max_eq_right h]; ring
  · rw [max_eq_left (by linarith), max_eq_left h]; ring

private theorem collarPush_zero (q : Torus × EuclideanHalfSpace 1) : collarPush 0 q = q := by
  refine Prod.ext rfl ?_
  refine Subtype.ext (PiLp.ext fun j => ?_)
  rw [Subsingleton.elim j 0]
  change max (collarPushHeight 0 (q.2.val 0)) 0 = q.2.val 0
  rw [collarPushHeight_zero]
  exact max_eq_left q.2.property

private theorem collarPush_of_half_le (τ : ℝ) {q : Torus × EuclideanHalfSpace 1}
    (h : 1 / 2 ≤ q.2.val 0) : collarPush τ q = q := by
  refine Prod.ext rfl ?_
  refine Subtype.ext (PiLp.ext fun j => ?_)
  rw [Subsingleton.elim j 0]
  change max (collarPushHeight τ (q.2.val 0)) 0 = q.2.val 0
  rw [collarPushHeight_of_half_le h]
  exact max_eq_left q.2.property

private theorem collarPush_mem_source {τ : ℝ} (hτ1 : τ ≤ 1)
    {q : Torus × EuclideanHalfSpace 1} (hq : q ∈ halfCollarSource) :
    collarPush τ q ∈ halfCollarSource := by
  change (collarPush τ q).2.val 0 < 1
  rw [collarPush_height]
  exact max_lt (collarPushHeight_lt hτ1 hq) one_pos

section Push
variable {C : CompactCarrier.{u}} {n : ℕ} (T : BoundaryTori C n)

open Classical in
def collarPushMap (τ : ℝ) (p : C.Carrier) : C.Carrier :=
  if h : ∃ j, p ∈ (T.collar j).target then
    T.collar (Classical.choose h) (collarPush τ ((T.collar (Classical.choose h)).symm p))
  else p

private theorem collarPushMap_of_mem (τ : ℝ) {j : Fin n} {p : C.Carrier} (hp : p ∈ (T.collar j).target) :
    collarPushMap T τ p = T.collar j (collarPush τ ((T.collar j).symm p)) := by
  classical
  have h : ∃ j, p ∈ (T.collar j).target := ⟨j, hp⟩
  rw [collarPushMap, dite_eq_left h]
  have hj : Classical.choose h = j := by
    by_contra hne
    exact (T.disjoint hne).le_bot ⟨Classical.choose_spec h, hp⟩
  rw [hj]

private theorem collarPushMap_of_not_mem (τ : ℝ) {p : C.Carrier} (hp : ∀ j, p ∉ (T.collar j).target) :
    collarPushMap T τ p = p := by
  rw [collarPushMap, dite_eq_right (fun ⟨j, hj⟩ => hp j hj)]

private def collarShell (j : Fin n) : Set C.Carrier :=
  (T.collar j) '' ((fun p : Torus × ℝ => (p.1, collarHalfPoint p.2)) '' (Set.univ ×ˢ Set.Icc 0 (1 / 2)))

private theorem collarShell_subset_source (j : Fin n) :
    ((fun p : Torus × ℝ => (p.1, collarHalfPoint p.2)) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) (1 / 2))) ⊆
      (T.collar j).source := by
  rintro _ ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩
  rw [T.source_eq]
  change (collarHalfPoint s).val 0 < 1
  rw [collarHalfPoint_val, max_eq_left hs.1]
  linarith [hs.2]

private theorem isCompact_collarShell (j : Fin n) : IsCompact (collarShell T j) := by
  refine IsCompact.image_of_continuousOn ?_ ((T.collar j).contMDiffOn.continuousOn.mono
    (collarShell_subset_source T j))
  exact (isCompact_univ.prod isCompact_Icc).image
    (continuous_fst.prodMk (continuous_collarHalfPoint.comp continuous_snd))

private theorem collarShell_subset_target (j : Fin n) : collarShell T j ⊆ (T.collar j).target := by
  rintro _ ⟨q, hq, rfl⟩
  exact (T.collar j).map_source' (collarShell_subset_source T j hq)

private theorem half_lt_of_not_mem_collarShell {j : Fin n} {p : C.Carrier} (hp : p ∈ (T.collar j).target)
    (hnot : p ∉ collarShell T j) : 1 / 2 < ((T.collar j).symm p).2.val 0 := by
  by_contra hle
  push Not at hle
  apply hnot
  set q := (T.collar j).symm p with hq
  refine ⟨q, ⟨(q.1, (q.2.val 0)), ⟨Set.mem_univ _, q.2.property, hle⟩, ?_⟩, ?_⟩
  · refine Prod.ext rfl ?_
    change collarHalfPoint (q.2.val 0) = q.2
    rw [collarHalfPoint]
    exact halfPoint_eq_self_of_height q.2 (le_max_right _ _) (max_eq_left q.2.property)
  · exact (T.collar j).right_inv' hp

theorem continuous_collarPushMap :
    Continuous fun x : I × C.Carrier => collarPushMap T (x.1 : ℝ) x.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨τ, p⟩
  by_cases hp : ∃ j, p ∈ (T.collar j).target
  · obtain ⟨j, hj⟩ := hp
    have hopen : IsOpen ((Set.univ : Set I) ×ˢ (T.collar j).target) :=
      isOpen_univ.prod (T.collar j).open_target
    have hcont : ContinuousOn (fun x : I × C.Carrier =>
        T.collar j (collarPush (x.1 : ℝ) ((T.collar j).symm x.2)))
        ((Set.univ : Set I) ×ˢ (T.collar j).target) := by
      refine ContinuousOn.comp (g := T.collar j) (T.collar j).contMDiffOn.continuousOn
        (continuous_collarPush.comp_continuousOn
          ((continuous_subtype_val.comp continuous_fst).continuousOn.prodMk ?_)) ?_
      · exact ((T.collar j).toOpenPartialHomeomorph.continuousOn_symm).comp continuous_snd.continuousOn
          fun x hx => hx.2
      · intro x hx
        rw [T.source_eq j]
        exact collarPush_mem_source x.1.2.2 (by
          rw [← T.source_eq j]
          exact (T.collar j).map_target' hx.2)
    exact (hcont.congr fun x hx => collarPushMap_of_mem T (x.1 : ℝ) hx.2).continuousAt
      (hopen.mem_nhds ⟨Set.mem_univ _, hj⟩)
  · push Not at hp
    have hK : IsClosed (⋃ j, collarShell T j) :=
      isClosed_iUnion_of_finite fun j => (isCompact_collarShell T j).isClosed
    have hpK : p ∈ (⋃ j, collarShell T j)ᶜ := fun h =>
      let ⟨j, hj⟩ := Set.mem_iUnion.mp h
      hp j (collarShell_subset_target T j hj)
    have hopen : IsOpen ((Set.univ : Set I) ×ˢ (⋃ j, collarShell T j)ᶜ) :=
      isOpen_univ.prod hK.isOpen_compl
    have hcont : ContinuousOn (fun x : I × C.Carrier => x.2)
        ((Set.univ : Set I) ×ˢ (⋃ j, collarShell T j)ᶜ) := continuous_snd.continuousOn
    refine (hcont.congr fun x hx => ?_).continuousAt (hopen.mem_nhds ⟨Set.mem_univ _, hpK⟩)
    by_cases hx2 : ∃ j, x.2 ∈ (T.collar j).target
    · obtain ⟨j, hj⟩ := hx2
      have hn : x.2 ∉ collarShell T j := fun h => hx.2 (Set.mem_iUnion.mpr ⟨j, h⟩)
      rw [collarPushMap_of_mem T (x.1 : ℝ) hj, collarPush_of_half_le _
        (half_lt_of_not_mem_collarShell T hj hn).le]
      exact (T.collar j).right_inv' hj
    · push Not at hx2
      exact collarPushMap_of_not_mem T (x.1 : ℝ) hx2

private theorem collarPushMap_zero (p : C.Carrier) : collarPushMap T 0 p = p := by
  by_cases hp : ∃ j, p ∈ (T.collar j).target
  · obtain ⟨j, hj⟩ := hp
    rw [collarPushMap_of_mem T 0 hj, collarPush_zero]
    exact (T.collar j).right_inv' hj
  · push Not at hp
    exact collarPushMap_of_not_mem T 0 hp

def collarPushOne : C(C.Carrier, C.Carrier) :=
  ⟨fun p => collarPushMap T 1 p,
    (continuous_collarPushMap T).comp
      ((continuous_const : Continuous fun _ : C.Carrier => (1 : I)).prodMk continuous_id)⟩

def collarPushHomotopy : (ContinuousMap.id C.Carrier).Homotopy (collarPushOne T) where
  toFun x := collarPushMap T (x.1 : ℝ) x.2
  continuous_toFun := continuous_collarPushMap T
  map_zero_left p := by
    change collarPushMap T 0 p = p
    exact collarPushMap_zero T p
  map_one_left p := rfl

private theorem collar_zero_mem_target (j : Fin n) (t : Torus) :
    T.collar j (t, halfZero) ∈ (T.collar j).target :=
  (T.collar j).map_source' (by rw [T.source_eq]; exact collarZero_mem_source t)

private theorem image_subset_targets {p : C.Carrier} (hp : p ∈ T.image) : ∃ j, p ∈ (T.collar j).target := by
  obtain ⟨j, t, rfl⟩ := Set.mem_iUnion.mp hp
  exact ⟨j, collar_zero_mem_target T j t⟩

theorem isInteriorPoint_collarPushOne (hbd : C.model.boundary C.Carrier = T.image) (p : C.Carrier) :
    C.model.IsInteriorPoint (collarPushOne T p) := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  have hb' : collarPushOne T p ∈ T.image := hbd ▸ hb
  by_cases hp : ∃ j, p ∈ (T.collar j).target
  · obtain ⟨j, hj⟩ := hp
    change collarPushMap T 1 p ∈ T.image at hb'
    rw [collarPushMap_of_mem T 1 hj] at hb'
    obtain ⟨j', t, ht⟩ := Set.mem_iUnion.mp hb'
    set q := (T.collar j).symm p
    have hq : q ∈ halfCollarSource := by
      rw [← T.source_eq j]; exact (T.collar j).map_target' hj
    have hq' := collarPush_mem_source (τ := 1) le_rfl hq
    have hz : (t, halfZero) ∈ halfCollarSource := collarZero_mem_source t
    have h1 : T.collar j (collarPush 1 q) ∈ (T.collar j).target :=
      (T.collar j).map_source' (by rw [T.source_eq]; exact hq')
    have h2 : T.collar j' (t, halfZero) ∈ (T.collar j').target := collar_zero_mem_target T j' t
    have hjj : j' = j := by
      by_contra hne
      exact (T.disjoint hne).le_bot ⟨h2, by
        rw [show T.collar j' (t, halfZero) = T.collar j (collarPush 1 q) from ht]
        exact h1⟩
    subst hjj
    have heq := (T.collar j').toOpenPartialHomeomorph.injOn
      (by change _ ∈ (T.collar j').source; rw [T.source_eq]; exact hz)
      (by change _ ∈ (T.collar j').source; rw [T.source_eq]; exact hq') ht
    have h0 : (collarPush 1 q).2.val 0 = 0 := by rw [← heq]; rfl
    rw [collarPush_height, collarPushHeight_one] at h0
    have := le_max_left (q.2.val 0) (1 / 2)
    have := le_max_right (q.2.val 0) (1 / 2)
    have := le_max_left (max (q.2.val 0) (1 / 2)) 0
    linarith
  · push Not at hp
    change collarPushMap T 1 p ∈ T.image at hb'
    rw [collarPushMap_of_not_mem T 1 hp] at hb'
    obtain ⟨j, hj⟩ := image_subset_targets T hb'
    exact hp j hj

theorem exists_inward_homotopy (hbd : C.model.boundary C.Carrier = T.image) :
    ∃ r : C(C.Carrier, C.Carrier), (∀ p, C.model.IsInteriorPoint (r p)) ∧
      Nonempty ((ContinuousMap.id C.Carrier).Homotopy r) :=
  ⟨collarPushOne T, isInteriorPoint_collarPushOne T hbd, ⟨collarPushHomotopy T⟩⟩

end Push


end DifferentialGeometry.Topology.Manifold
