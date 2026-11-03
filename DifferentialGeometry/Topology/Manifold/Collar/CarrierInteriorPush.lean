module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.GroupTheory.HNNExtension
public import Mathlib.GroupTheory.PushoutI
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Piece
public import DifferentialGeometry.Topology.Manifold.Collar.InwardHomotopy

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology ContinuousMap unitInterval

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

def pushHeight (τ a : ℝ) : ℝ := a + τ * max 0 (1 / 2 - a)

theorem continuous_pushHeight : Continuous fun p : ℝ × ℝ => pushHeight p.1 p.2 := by
  unfold pushHeight
  fun_prop

def halfSpacePosPart (s : ℝ) : EuclideanHalfSpace 1 := halfSpacePoint (max s 0) (le_max_right s 0)

theorem continuous_halfSpacePosPart : Continuous halfSpacePosPart :=
  Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ => continuous_id.max continuous_const)) _

theorem halfSpacePosPart_val (s : ℝ) : (halfSpacePosPart s).val 0 = max s 0 := rfl

def pushColl (τ : ℝ) (q : Torus × EuclideanHalfSpace 1) : Torus × EuclideanHalfSpace 1 :=
  (q.1, halfSpacePosPart (pushHeight τ (q.2.val 0)))

theorem continuous_pushColl :
    Continuous fun p : ℝ × (Torus × EuclideanHalfSpace 1) => pushColl p.1 p.2 := by
  unfold pushColl
  refine continuous_snd.fst.prodMk (continuous_halfSpacePosPart.comp
    (continuous_pushHeight.comp (continuous_fst.prodMk ?_)))
  exact (EuclideanSpace.proj (0 : Fin 1)).continuous.comp
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))

theorem pushColl_height {τ : ℝ} (q : Torus × EuclideanHalfSpace 1) :
    (pushColl τ q).2.val 0 = max (pushHeight τ (q.2.val 0)) 0 := rfl

theorem pushHeight_lt {τ a : ℝ} (hτ1 : τ ≤ 1) (ha : a < 1) :
    pushHeight τ a < 1 := by
  unfold pushHeight
  rcases le_total a (1 / 2) with h | h
  · rw [max_eq_right (by linarith)]
    nlinarith
  · rw [max_eq_left (by linarith)]
    linarith

theorem pushHeight_zero (a : ℝ) : pushHeight 0 a = a := by
  simp [pushHeight]

theorem pushHeight_of_half_le {τ a : ℝ} (h : 1 / 2 ≤ a) : pushHeight τ a = a := by
  unfold pushHeight
  rw [max_eq_left (by linarith)]
  ring

theorem pushHeight_one (a : ℝ) : pushHeight 1 a = max a (1 / 2) := by
  unfold pushHeight
  rcases le_total a (1 / 2) with h | h
  · rw [max_eq_right (by linarith), max_eq_right h]; ring
  · rw [max_eq_left (by linarith), max_eq_left h]; ring

theorem pushColl_zero (q : Torus × EuclideanHalfSpace 1) : pushColl 0 q = q := by
  refine Prod.ext rfl ?_
  refine Subtype.ext (PiLp.ext fun j => ?_)
  rw [Subsingleton.elim j 0]
  change max (pushHeight 0 (q.2.val 0)) 0 = q.2.val 0
  rw [pushHeight_zero]
  exact max_eq_left q.2.property

theorem pushColl_of_half_le (τ : ℝ) {q : Torus × EuclideanHalfSpace 1}
    (h : 1 / 2 ≤ q.2.val 0) : pushColl τ q = q := by
  refine Prod.ext rfl ?_
  refine Subtype.ext (PiLp.ext fun j => ?_)
  rw [Subsingleton.elim j 0]
  change max (pushHeight τ (q.2.val 0)) 0 = q.2.val 0
  rw [pushHeight_of_half_le h]
  exact max_eq_left q.2.property

theorem pushColl_mem_source {τ : ℝ} (hτ1 : τ ≤ 1)
    {q : Torus × EuclideanHalfSpace 1} (hq : q ∈ halfCollarSource) :
    pushColl τ q ∈ halfCollarSource := by
  change (pushColl τ q).2.val 0 < 1
  rw [pushColl_height]
  exact max_lt (pushHeight_lt hτ1 hq) one_pos

section Push
variable {C : CompactCarrier.{u}} {n : ℕ} (T : BoundaryTori C n)

open Classical in
def pushMap (τ : ℝ) (p : C.Carrier) : C.Carrier :=
  if h : ∃ j, p ∈ (T.collar j).target then
    T.collar (Classical.choose h) (pushColl τ ((T.collar (Classical.choose h)).symm p))
  else p

theorem pushMap_of_mem (τ : ℝ) {j : Fin n} {p : C.Carrier} (hp : p ∈ (T.collar j).target) :
    pushMap T τ p = T.collar j (pushColl τ ((T.collar j).symm p)) := by
  classical
  have h : ∃ j, p ∈ (T.collar j).target := ⟨j, hp⟩
  rw [pushMap, dite_eq_left h]
  have hj : Classical.choose h = j := by
    by_contra hne
    exact (T.disjoint hne).le_bot ⟨Classical.choose_spec h, hp⟩
  rw [hj]

theorem pushMap_of_not_mem (τ : ℝ) {p : C.Carrier} (hp : ∀ j, p ∉ (T.collar j).target) :
    pushMap T τ p = p := by
  rw [pushMap, dite_eq_right (fun ⟨j, hj⟩ => hp j hj)]

def shell (j : Fin n) : Set C.Carrier :=
  (T.collar j) '' ((fun p : Torus × ℝ => (p.1, halfSpacePosPart p.2)) '' (Set.univ ×ˢ Set.Icc 0 (1 / 2)))

theorem shell_subset_source (j : Fin n) :
    ((fun p : Torus × ℝ => (p.1, halfSpacePosPart p.2)) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) (1 / 2))) ⊆
      (T.collar j).source := by
  rintro _ ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩
  rw [T.source_eq]
  change (halfSpacePosPart s).val 0 < 1
  rw [halfSpacePosPart_val, max_eq_left hs.1]
  linarith [hs.2]

theorem isCompact_shell (j : Fin n) : IsCompact (shell T j) := by
  refine IsCompact.image_of_continuousOn ?_ ((T.collar j).contMDiffOn.continuousOn.mono
    (shell_subset_source T j))
  exact (isCompact_univ.prod isCompact_Icc).image
    (continuous_fst.prodMk (continuous_halfSpacePosPart.comp continuous_snd))

theorem shell_subset_target (j : Fin n) : shell T j ⊆ (T.collar j).target := by
  rintro _ ⟨q, hq, rfl⟩
  exact (T.collar j).map_source' (shell_subset_source T j hq)

theorem half_lt_of_not_mem_shell {j : Fin n} {p : C.Carrier} (hp : p ∈ (T.collar j).target)
    (hnot : p ∉ shell T j) : 1 / 2 < ((T.collar j).symm p).2.val 0 := by
  by_contra hle
  push Not at hle
  apply hnot
  set q := (T.collar j).symm p with hq
  refine ⟨q, ⟨(q.1, (q.2.val 0)), ⟨Set.mem_univ _, q.2.property, hle⟩, ?_⟩, ?_⟩
  · refine Prod.ext rfl ?_
    change halfSpacePosPart (q.2.val 0) = q.2
    rw [halfSpacePosPart]
    exact halfPoint_eq_self q.2 (le_max_right _ _) (max_eq_left q.2.property)
  · exact (T.collar j).right_inv' hp

theorem continuous_pushMap :
    Continuous fun x : I × C.Carrier => pushMap T (x.1 : ℝ) x.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨τ, p⟩
  by_cases hp : ∃ j, p ∈ (T.collar j).target
  · obtain ⟨j, hj⟩ := hp
    have hopen : IsOpen ((Set.univ : Set I) ×ˢ (T.collar j).target) :=
      isOpen_univ.prod (T.collar j).open_target
    have hcont : ContinuousOn (fun x : I × C.Carrier =>
        T.collar j (pushColl (x.1 : ℝ) ((T.collar j).symm x.2)))
        ((Set.univ : Set I) ×ˢ (T.collar j).target) := by
      refine ContinuousOn.comp (g := T.collar j) (T.collar j).contMDiffOn.continuousOn
        (continuous_pushColl.comp_continuousOn
          ((continuous_subtype_val.comp continuous_fst).continuousOn.prodMk ?_)) ?_
      · exact ((T.collar j).toOpenPartialHomeomorph.continuousOn_symm).comp continuous_snd.continuousOn
          fun x hx => hx.2
      · intro x hx
        rw [T.source_eq j]
        exact pushColl_mem_source x.1.2.2 (by
          rw [← T.source_eq j]
          exact (T.collar j).map_target' hx.2)
    exact (hcont.congr fun x hx => pushMap_of_mem T (x.1 : ℝ) hx.2).continuousAt
      (hopen.mem_nhds ⟨Set.mem_univ _, hj⟩)
  · push Not at hp
    have hK : IsClosed (⋃ j, shell T j) :=
      isClosed_iUnion_of_finite fun j => (isCompact_shell T j).isClosed
    have hpK : p ∈ (⋃ j, shell T j)ᶜ := fun h =>
      let ⟨j, hj⟩ := Set.mem_iUnion.mp h
      hp j (shell_subset_target T j hj)
    have hopen : IsOpen ((Set.univ : Set I) ×ˢ (⋃ j, shell T j)ᶜ) :=
      isOpen_univ.prod hK.isOpen_compl
    have hcont : ContinuousOn (fun x : I × C.Carrier => x.2)
        ((Set.univ : Set I) ×ˢ (⋃ j, shell T j)ᶜ) := continuous_snd.continuousOn
    refine (hcont.congr fun x hx => ?_).continuousAt (hopen.mem_nhds ⟨Set.mem_univ _, hpK⟩)
    by_cases hx2 : ∃ j, x.2 ∈ (T.collar j).target
    · obtain ⟨j, hj⟩ := hx2
      have hn : x.2 ∉ shell T j := fun h => hx.2 (Set.mem_iUnion.mpr ⟨j, h⟩)
      rw [pushMap_of_mem T (x.1 : ℝ) hj, pushColl_of_half_le _
        (half_lt_of_not_mem_shell T hj hn).le]
      exact (T.collar j).right_inv' hj
    · push Not at hx2
      exact pushMap_of_not_mem T (x.1 : ℝ) hx2

theorem pushMap_zero (p : C.Carrier) : pushMap T 0 p = p := by
  by_cases hp : ∃ j, p ∈ (T.collar j).target
  · obtain ⟨j, hj⟩ := hp
    rw [pushMap_of_mem T 0 hj, pushColl_zero]
    exact (T.collar j).right_inv' hj
  · push Not at hp
    exact pushMap_of_not_mem T 0 hp

def pushOne : C(C.Carrier, C.Carrier) :=
  DifferentialGeometry.Topology.Manifold.collarPushOne T

def pushHomotopy : (ContinuousMap.id C.Carrier).Homotopy (pushOne T) :=
  DifferentialGeometry.Topology.Manifold.collarPushHomotopy T

theorem pushOne_eq_collarPushOne :
    pushOne T = DifferentialGeometry.Topology.Manifold.collarPushOne T := rfl

theorem pushHomotopy_eq_collarPushHomotopy :
    pushHomotopy T = DifferentialGeometry.Topology.Manifold.collarPushHomotopy T := rfl

theorem collar_zero_mem_target (j : Fin n) (t : Torus) :
    T.collar j (t, halfZero) ∈ (T.collar j).target :=
  (T.collar j).map_source' (by rw [T.source_eq]; exact zero_mem_halfCollarSource t)

theorem image_subset_targets {p : C.Carrier} (hp : p ∈ T.image) : ∃ j, p ∈ (T.collar j).target := by
  obtain ⟨j, t, rfl⟩ := Set.mem_iUnion.mp hp
  exact ⟨j, collar_zero_mem_target T j t⟩

theorem isInteriorPoint_pushOne (hbd : C.model.boundary C.Carrier = T.image) (p : C.Carrier) :
    C.model.IsInteriorPoint (pushOne T p) :=
  DifferentialGeometry.Topology.Manifold.isInteriorPoint_collarPushOne T hbd p

theorem exists_inward_homotopy (hbd : C.model.boundary C.Carrier = T.image) :
    ∃ r : C(C.Carrier, C.Carrier), (∀ p, C.model.IsInteriorPoint (r p)) ∧
      Nonempty ((ContinuousMap.id C.Carrier).Homotopy r) :=
  DifferentialGeometry.Topology.Manifold.exists_inward_homotopy T hbd

end Push

end DifferentialGeometry.RicciFlow.LongTime
