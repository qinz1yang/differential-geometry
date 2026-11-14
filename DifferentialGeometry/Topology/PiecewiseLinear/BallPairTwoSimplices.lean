module

public import DifferentialGeometry.Topology.PiecewiseLinear.BallPair
public import DifferentialGeometry.Topology.PiecewiseLinear.SimplexPush
public import DifferentialGeometry.Analysis.Convex.SimplexCut

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem coneSet_empty (p : E) : coneSet p (∅ : Set E) = {p} := by
  ext x
  constructor
  · intro hx
    rcases mem_coneSet_iff.mp hx with rfl | ⟨z, hz, -⟩
    · rfl
    · exact absurd hz (notMem_empty z)
  · intro hx
    rw [mem_singleton_iff.mp hx]
    exact apex_mem_coneSet p ∅

theorem isPLBall_zero_singleton (z : E) : IsPLBall 0 ({z} : Set E) := by
  classical
  have h := isPLBall_convexHull_of_affineIndependent ({z} : Finset E)
    (affineIndependent_of_subsingleton ℝ _) (by simp : ({z} : Finset E).card = 0 + 1)
  rwa [Finset.coe_singleton, convexHull_singleton] at h

theorem isPLBallPair_convexHull_singleton_of_mem_openSimplex {n : ℕ} {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : T.card = n + 2) {p : E}
    (hp : p ∈ Analysis.Convex.openSimplex T) :
    IsPLBallPair n 0 (convexHull ℝ (T : Set E)) {p} := by
  classical
  have h2 : 2 ≤ T.card := by omega
  have hfin : Finite (simplexBoundary T hT).faces := (simplexBoundary_faces_finite T hT).to_subtype
  have hL : IsConeBase p (simplexBoundary T hT) := isConeBase_simplexBoundary hT h2 hp
  have hsph : IsPLSphere n (simplexBoundary T hT).space := by
    rw [simplexBoundary_space T hT h2]
    exact isPLSphere_biUnion_erase T hT hcard
  have hball : IsPLBall 0 (coneSet p (∅ : Set E)) := by
    rw [coneSet_empty]
    exact isPLBall_zero_singleton p
  have hpair := isPLBallPair_coneSet hL (Set.empty_subset _) hsph hball
  rwa [coneSet_empty, ← coneComplex_space_eq_coneSet hL,
    coneComplex_simplexBoundary_space hT h2 hp] at hpair

omit [FiniteDimensional ℝ E] in
theorem convexHull_insert_inter_hyperplane [DecidableEq E] {F : Finset E} {a : E} {r : ℝ}
    (ℓ : E →ₗ[ℝ] ℝ) (hF : ∀ v ∈ F, ℓ v = r) (ha : ℓ a ≠ r) :
    convexHull ℝ ((insert a F : Finset E) : Set E) ∩ {x : E | ℓ x = r} =
      convexHull ℝ (F : Set E) := by
  simpa only [Finset.coe_insert] using
    DifferentialGeometry.Analysis.Convex.convexHull_insert_inter_hyperplane
      (s := (F : Set E)) hF ha

omit [FiniteDimensional ℝ E] in
theorem convexHull_insert_subset_halfSpace_le [DecidableEq E] {F : Finset E} {a : E} {r : ℝ}
    (ℓ : E →ₗ[ℝ] ℝ) (hF : ∀ v ∈ F, ℓ v = r) (ha : ℓ a ≤ r) :
    convexHull ℝ ((insert a F : Finset E) : Set E) ⊆ {x : E | ℓ x ≤ r} := by
  refine convexHull_min ?_ (convex_halfSpace_le ℓ.isLinear r)
  intro v hv
  rw [Finset.coe_insert, Set.mem_insert_iff] at hv
  rcases hv with rfl | hv
  · exact ha
  · exact (hF v hv).le

omit [FiniteDimensional ℝ E] in
theorem convexHull_insert_subset_halfSpace_ge [DecidableEq E] {F : Finset E} {b : E} {r : ℝ}
    (ℓ : E →ₗ[ℝ] ℝ) (hF : ∀ v ∈ F, ℓ v = r) (hb : r ≤ ℓ b) :
    convexHull ℝ ((insert b F : Finset E) : Set E) ⊆ {x : E | r ≤ ℓ x} := by
  refine convexHull_min ?_ (convex_halfSpace_ge ℓ.isLinear r)
  intro v hv
  rw [Finset.coe_insert, Set.mem_insert_iff] at hv
  rcases hv with rfl | hv
  · exact hb
  · exact (hF v hv).ge

omit [FiniteDimensional ℝ E] in
theorem convexHull_insert_inter_convexHull_insert_of_separating [DecidableEq E] {F : Finset E}
    {a b : E} {r : ℝ} (ℓ : E →ₗ[ℝ] ℝ) (hF : ∀ v ∈ F, ℓ v = r) (ha : ℓ a < r) (hb : r < ℓ b) :
    convexHull ℝ ((insert a F : Finset E) : Set E) ∩
        convexHull ℝ ((insert b F : Finset E) : Set E) = convexHull ℝ (F : Set E) := by
  apply Subset.antisymm
  · rintro x ⟨hxa, hxb⟩
    have hx0 : ℓ x = r :=
      le_antisymm (convexHull_insert_subset_halfSpace_le ℓ hF ha.le hxa)
        (convexHull_insert_subset_halfSpace_ge ℓ hF hb.le hxb)
    exact (convexHull_insert_inter_hyperplane ℓ hF (ne_of_lt ha)).subset ⟨hxa, hx0⟩
  · exact subset_inter (convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert a F)))
      (convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert b F)))

omit [FiniteDimensional ℝ E] in
theorem convexHull_insert_union_convexHull_insert_of_midpoint [DecidableEq E] {F : Finset E}
    {c d m : E} (hm : c + d = m + m) (hcF : c ∉ F) (hdF : d ∉ F) (hmF : m ∉ F) (hcm : c ≠ m)
    (hdm : d ≠ m) (hcd : c ≠ d) :
    convexHull ℝ ((insert c (insert m F) : Finset E) : Set E) ∪
        convexHull ℝ ((insert d (insert m F) : Finset E) : Set E) =
      convexHull ℝ ((insert c (insert d F) : Finset E) : Set E) := by
  have _ : c ≠ m := hcm
  have _ : d ≠ m := hdm
  have _ : c ≠ d := hcd
  simpa only [Finset.coe_insert] using
    DifferentialGeometry.Analysis.Convex.convexHull_insert_union_convexHull_insert_of_midpoint
      (s := (F : Set E)) hm (by simpa using hcF) (by simpa using hdF) (by simpa using hmF)

end DifferentialGeometry.Topology.PiecewiseLinear
