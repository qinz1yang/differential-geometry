import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ShortGeodesicClosedRange
import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortGeodesicDeepCollar
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutShellCollar
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MergedSolidTorus

set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
  DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

def cutoff (b : ℝ) (q : CuspHalfSpace) : CuspHalfSpace :=
  (q.1, halfSpaceOneLift (max (q.2.val 0) b))

theorem continuous_cutoff (b : ℝ) : Continuous (cutoff b) := by
  refine continuous_fst.prodMk ?_
  have h1 : Continuous (fun q : CuspHalfSpace => max (q.2.val 0) b) :=
    ((EuclideanSpace.proj 0).continuous.comp (continuous_subtype_val.comp continuous_snd)).max
      continuous_const
  exact Topology.Manifold.continuous_lift.comp h1

theorem cutoff_height {b : ℝ} (hb : 0 ≤ b) (q : CuspHalfSpace) :
    (cutoff b q).2.val 0 = max (q.2.val 0) b :=
  DifferentialGeometry.Topology.Manifold.lift_val_of_nonneg (le_max_of_le_right hb)

theorem cutoff_eq_self {b : ℝ} (q : CuspHalfSpace) (h : b ≤ q.2.val 0) :
    cutoff b q = q := by
  refine Prod.ext rfl ?_
  change halfSpaceOneLift (max (q.2.val 0) b) = q.2
  rw [max_eq_left h]
  exact Geometry.Collapse.halfSpaceOneLift_val_zero_self q.2

variable {H : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation H)

theorem cuspMap_eq {q q' : Fin T.count} {c c' : CuspHalfSpace}
    (h : T.cuspMap q c = T.cuspMap q' c') : q = q' ∧ c = c' := by
  have hq : q = q' := by
    by_contra hne
    exact Set.disjoint_left.mp (T.cusp_disjoint hne) ⟨c, rfl⟩ ⟨c', h.symm⟩
  subst hq
  exact ⟨rfl, (T.cuspEmbedding q).isEmbedding.injective h⟩

def extSet : Set H.Carrier := ⋃ q, range (T.cuspMap q)

def rho (b : ℝ) (p : H.Carrier) : H.Carrier :=
  open Classical in
  if h : ∃ (q : Fin T.count) (c : CuspHalfSpace), T.cuspMap q c = p then
    T.cuspMap h.choose (cutoff b h.choose_spec.choose)
  else p

theorem rho_cuspMap (b : ℝ) (q : Fin T.count) (c : CuspHalfSpace) :
    rho T b (T.cuspMap q c) = T.cuspMap q (cutoff b c) := by
  classical
  have h : ∃ (q' : Fin T.count) (c' : CuspHalfSpace), T.cuspMap q' c' = T.cuspMap q c :=
    ⟨q, c, rfl⟩
  rw [rho, dif_pos h]
  have key : ∀ (a : Fin T.count) (d : CuspHalfSpace), T.cuspMap a d = T.cuspMap q c →
      T.cuspMap a (cutoff b d) = T.cuspMap q (cutoff b c) := by
    intro a d hd
    obtain ⟨rfl, rfl⟩ := DifferentialGeometry.RicciFlow.LongTime.cuspMap_eq T hd
    rfl
  exact key _ _ h.choose_spec.choose_spec

theorem continuousOn_rho_range (b : ℝ) (q : Fin T.count) :
    ContinuousOn (rho T b) (range (T.cuspMap q)) := by
  have hemb := (T.cuspEmbedding q).isEmbedding
  let e := hemb.toHomeomorph
  rw [continuousOn_iff_continuous_domRestrict]
  have : (range (T.cuspMap q)).domRestrict (rho T b) =
      fun y => T.cuspMap q (cutoff b (e.symm y)) := by
    ext ⟨p, hp⟩
    obtain ⟨c, rfl⟩ := hp
    have : e.symm ⟨T.cuspMap q c, c, rfl⟩ = c := by
      have h2 := e.symm_apply_apply c
      exact h2
    simp only [domRestrict_apply, this]
    exact rho_cuspMap T b q c
  rw [this]
  exact (T.cuspEmbedding q).contMDiff.continuous.comp
    ((continuous_cutoff b).comp e.symm.continuous)

theorem continuousOn_rho_ext (b : ℝ) : ContinuousOn (rho T b) (extSet T) := by
  have hcl : ∀ q, IsClosed (range (T.cuspMap q)) := isClosed_range_cuspMap T
  exact LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _) hcl
    (continuousOn_rho_range T b)

theorem cuspMap_not_mem_cuspW_of_height_zero (q : Fin T.count) {c : CuspHalfSpace}
    (hc : ¬ 0 < c.2.val 0) (j : Fin T.count) : T.cuspMap q c ∉ cuspW T j := by
  rintro ⟨c', hc', h⟩
  obtain ⟨-, rfl⟩ := DifferentialGeometry.RicciFlow.LongTime.cuspMap_eq T h
  exact hc hc'

theorem deepHeight_cuspMap_of_height_zero (b : ℝ) (q : Fin T.count) {c : CuspHalfSpace}
    (hc : ¬ 0 < c.2.val 0) : deepHeight T b (T.cuspMap q c) = -b :=
  deepHeight_of_forall_not_mem T b (cuspMap_not_mem_cuspW_of_height_zero T q hc)

theorem deepHeight_rho_nonneg {b : ℝ} (hb : 2 ≤ b) (q : Fin T.count) (c : CuspHalfSpace) :
    0 ≤ deepHeight T b (rho T b (T.cuspMap q c)) := by
  rw [rho_cuspMap]
  have h0 : 0 < (cutoff b c).2.val 0 := by
    rw [cutoff_height (by linarith)]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  rw [deepHeight_cuspMap T b q h0, cutoff_height (by linarith)]
  have h1 : (1 : ℝ) ≤ max (c.2.val 0) b := le_trans (by linarith) (le_max_right _ _)
  rw [lam_eq h1]
  linarith [le_max_right (c.2.val 0) b]

theorem height_ge_of_deepHeight_nonneg {b : ℝ} (hb : 2 ≤ b) (q : Fin T.count)
    (c : CuspHalfSpace) (h : 0 ≤ deepHeight T b (T.cuspMap q c)) : b ≤ c.2.val 0 := by
  by_cases hc : 0 < c.2.val 0
  · rw [deepHeight_cuspMap T b q hc] at h
    by_cases h1 : 1 ≤ c.2.val 0
    · rw [lam_eq h1] at h
      linarith
    · have := lam_lt_one (not_le.mp h1)
      linarith
  · rw [deepHeight_cuspMap_of_height_zero T b q hc] at h
    linarith

theorem rho_eq_self_of_deepHeight_nonneg {b : ℝ} (hb : 2 ≤ b) (q : Fin T.count)
    (c : CuspHalfSpace) (h : 0 ≤ deepHeight T b (T.cuspMap q c)) :
    rho T b (T.cuspMap q c) = T.cuspMap q c := by
  rw [rho_cuspMap, cutoff_eq_self _ (height_ge_of_deepHeight_nonneg T hb q c h)]

theorem rho_eq_or_mem_deepSet {b : ℝ} (hb : 2 ≤ b) (q : Fin T.count) (c : CuspHalfSpace) :
    rho T b (T.cuspMap q c) = T.cuspMap q c ∨
      rho T b (T.cuspMap q c) ∈ deepSet T b := by
  by_cases h : b ≤ c.2.val 0
  · left
    rw [rho_cuspMap, cutoff_eq_self _ h]
  · right
    rw [rho_cuspMap]
    change deepHeight T b _ ≤ 0
    have h0 : 0 < (cutoff b c).2.val 0 := by
      rw [cutoff_height (by linarith)]
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rw [deepHeight_cuspMap T b q h0, cutoff_height (by linarith),
      max_eq_right (not_le.mp h).le, lam_eq (by linarith)]
    linarith

theorem exists_collar_of_rho_ne {b : ℝ} (q : Fin T.count) (c : CuspHalfSpace)
    (h : rho T b (T.cuspMap q c) ≠ T.cuspMap q c) : c.2.val 0 < b := by
  by_contra hb
  apply h
  rw [rho_cuspMap, cutoff_eq_self _ (not_lt.mp hb)]

theorem not_mem_interior_core_iff_mem_cuspExterior (p : H.Carrier) :
    p ∉ T.inclusion '' (T.core.interior : Set T.core.Carrier) ↔ p ∈ extSet T := by
  constructor
  · intro hp
    have hex : p ∈ range T.inclusion ∪ ⋃ k, range (T.cuspMap k) := by rw [T.exhausts]; trivial
    rcases hex with ⟨c, rfl⟩ | hk
    · by_cases hc : T.core.model.IsInteriorPoint c
      · exact absurd ⟨c, hc, rfl⟩ hp
      · have hbd : T.core.model.IsBoundaryPoint c :=
          (T.core.model.isInteriorPoint_or_isBoundaryPoint c).resolve_left hc
        have hb : c ∈ T.boundary.image := by
          rw [← T.boundary_exhausted]; exact hbd
        obtain ⟨k, x, rfl⟩ := mem_iUnion.mp hb
        exact mem_iUnion.mpr ⟨k, (x, halfZero), (T.cusp_zero k x)⟩
    · exact hk
  · intro hp
    rintro ⟨c, hc, rfl⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hp
    exact inclusion_not_mem_range_of_interior T k hc hk

theorem interior_image_subset_neg {b : ℝ} (hb : 0 < b) :
    T.inclusion '' (T.core.interior : Set T.core.Carrier) ⊆ {p | deepHeight T b p < 0} := by
  rintro _ ⟨c, hc, rfl⟩
  have : ∀ i, T.inclusion c ∉ cuspW T i := by
    intro i hi
    obtain ⟨q, -, hq⟩ := hi
    exact inclusion_not_mem_range_of_interior T i hc ⟨q, hq⟩
  change deepHeight T b _ < 0
  rw [deepHeight_of_forall_not_mem T b this]
  linarith

end DifferentialGeometry.RicciFlow.LongTime
