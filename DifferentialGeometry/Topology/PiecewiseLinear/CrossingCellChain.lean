module

public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedCrossingArcs
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchTubeDerivedCells
public import Mathlib.Topology.LocalAtTarget
public import DifferentialGeometry.Topology.PiecewiseLinear.CrossHalfPlaneRectangle
public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedCellSurfaceTrace
public import DifferentialGeometry.Topology.PiecewiseLinear.IntervalHomeomorph
public import DifferentialGeometry.Topology.PiecewiseLinear.SphericalDiskComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.BallPairModel
public import DifferentialGeometry.Topology.PiecewiseLinear.ConeSphereBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedCellSubcomplex
public import DifferentialGeometry.Topology.PiecewiseLinear.UpperLinkBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.UpperLinkSubcomplex
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchTubeMarkedCell

@[expose] public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_interior_circle_cell_chain (R Γc : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    [Finite Γc.faces] (hR : IsCombinatorialManifoldWithBoundary 3 R)
    (hdim : Module.finrank ℝ E = 3) (hΓint : Γc.space ⊆ interior R.space)
    (hΓR : Γc.faces ⊆ R.faces)
    (hΓ : IsCombinatorialManifold 1 Γc) (hconn : IsConnected Γc.space) {s₀ : Finset E}
    (hs₀ : s₀ ∈ Γc.faces) :
    ∃ (m : ℕ) (s : ℕ → Finset E) (D₀ D₁ : ℕ → Set E) (q₀ q₁ : ℕ → (Fin 3 → ℝ) → E)
      (y₀ y₁ : ℕ → E), 2 ≤ m ∧ s 0 = s₀ ∧ (∀ k, s k ∈ Γc.faces) ∧
      (∀ k, (upperLink (barycentricSubdivision R) {(s k).centroid ℝ id}).faces.Finite) ∧
      (∀ k, IsConeBase ((s k).centroid ℝ id)
        (upperLink (barycentricSubdivision R) {(s k).centroid ℝ id})) ∧
      (∀ k, IsPLSphere 2 (upperLink (barycentricSubdivision R) {(s k).centroid ℝ id}).space) ∧
      (∀ k, IsPLHomeomorphOn (q₀ k) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D₀ k)) ∧
      (∀ k, IsPLHomeomorphOn (q₁ k) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D₁ k)) ∧
      (∀ k, D₀ k ⊆ (upperLink (barycentricSubdivision R) {(s k).centroid ℝ id}).space) ∧
      (∀ k, D₁ k ⊆ (upperLink (barycentricSubdivision R) {(s k).centroid ℝ id}).space) ∧
      (∀ k, Disjoint (D₀ k) (D₁ k)) ∧ (∀ k < m, D₁ k = D₀ (k + 1)) ∧ D₁ m = D₀ 0 ∧
      (∀ k < m, (derivedNeighborhoodCell R (s k)).space ∩
        (derivedNeighborhoodCell R (s (k + 1))).space = D₁ k) ∧
      (derivedNeighborhoodCell R (s m)).space ∩ (derivedNeighborhoodCell R (s 0)).space = D₀ 0 ∧
      (∀ j k, j + 1 < k → k ≤ m → (j ≠ 0 ∨ k ≠ m) →
        Disjoint (derivedNeighborhoodCell R (s j)).space (derivedNeighborhoodCell R (s k)).space) ∧
      (⋃ k ≤ m, (derivedNeighborhoodCell R (s k)).space) = (derivedNeighborhood R Γc).space ∧
      (∀ k, y₀ k ∈ D₀ k) ∧ (∀ k, y₁ k ∈ D₁ k) ∧
      (∀ k, Γc.space ∩ (upperLink (barycentricSubdivision R) {(s k).centroid ℝ id}).space =
        {y₀ k, y₁ k}) ∧
      (⋃ k ≤ m, coneSet ((s k).centroid ℝ id) {y₀ k, y₁ k}) = Γc.space ∧
      ∃ t : ℕ → Fin 2 → Finset E,
        (∀ k j, t k j ∈ Γc.faces) ∧ (∀ k j, s k ≠ t k j) ∧
        (∀ k j, s k ⊆ t k j ∨ t k j ⊆ s k) ∧
        (∀ k, D₀ k = (derivedNeighborhoodCell R (s k)).space ∩
          (derivedNeighborhoodCell R (t k 0)).space) ∧
        (∀ k, D₁ k = (derivedNeighborhoodCell R (s k)).space ∩
          (derivedNeighborhoodCell R (t k 1)).space) ∧
        (∀ k, y₀ k = ({(s k).centroid ℝ id, (t k 0).centroid ℝ id} : Finset E).centroid ℝ id) ∧
        ∀ k, y₁ k = ({(s k).centroid ℝ id, (t k 1).centroid ℝ id} : Finset E).centroid ℝ id := by
  obtain ⟨m, s, hm, hs0, hsΓ, hcons, hclose, hdist, hfarF, hsurj⟩ :=
    exists_faceChain_of_isCombinatorialManifold_one Γc hΓ hconn hs₀
  have hRb : IsCombinatorialManifoldWithBoundary (1 + 2) R := hR
  have hΓbd : Disjoint Γc.space (boundaryComplex 3 R).space := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim R hR]
    exact disjoint_interior_frontier.mono_left hΓint
  have hsB : ∀ f ∈ Γc.faces, f ∉ (boundaryComplex 3 R).faces := by
    intro f hf hfb
    obtain ⟨x, hx⟩ := Γc.nonempty_of_mem_faces hf
    exact disjoint_left.mp hΓbd (Γc.subset_space hf hx)
      ((boundaryComplex 3 R).subset_space hfb hx)
  have hcard : ∀ f ∈ Γc.faces, Finset.card f ≤ 2 := fun f hf => hΓ.card_le Γc hf
  let ν : ℕ → ℕ := fun k => if k ≤ m then k else 0
  let prv : ℕ → ℕ := fun k => if k = 0 then m else k - 1
  let nxt : ℕ → ℕ := fun k => if k = m then 0 else k + 1
  have hν : ∀ k ≤ m, ν k = k := fun k hk => ite_eq_left hk
  have hνle : ∀ k, ν k ≤ m := by
    intro k
    change (if k ≤ m then k else 0) ≤ m
    split_ifs with h
    · exact h
    · exact Nat.zero_le m
  have hprv0 : prv 0 = m := ite_eq_left rfl
  have hprvS : ∀ k, prv (k + 1) = k := fun k => by
    change (if k + 1 = 0 then m else k + 1 - 1) = k
    rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]
  have hnxtm : nxt m = 0 := ite_eq_left rfl
  have hnxtlt : ∀ k < m, nxt k = k + 1 := fun k hk => ite_eq_right hk.ne
  have hprvle : ∀ a ≤ m, prv a ≤ m := by
    intro a ha
    rcases Nat.eq_zero_or_pos a with rfl | h
    · rw [hprv0]
    · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      rw [hprvS]
      omega
  have hnxtle : ∀ a ≤ m, nxt a ≤ m := by
    intro a ha
    rcases eq_or_lt_of_le ha with rfl | h
    · rw [hnxtm]
      exact Nat.zero_le _
    · rw [hnxtlt a h]
      omega
  have hne : ∀ i j, i ≤ m → j ≤ m → i ≠ j → s i ≠ s j := by
    intro i j hi hj hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdist i j h hj
    · exact (hdist j i h hi).symm
  have hcompP : ∀ a ≤ m, s (prv a) ≠ s a ∧ (s (prv a) ⊆ s a ∨ s a ⊆ s (prv a)) := by
    intro a ha
    rcases Nat.eq_zero_or_pos a with rfl | h
    · rw [hprv0]
      exact hclose
    · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      rw [hprvS]
      exact hcons b (by omega)
  have hcompN : ∀ a ≤ m, s a ≠ s (nxt a) ∧ (s a ⊆ s (nxt a) ∨ s (nxt a) ⊆ s a) := by
    intro a ha
    rcases eq_or_lt_of_le ha with rfl | h
    · rw [hnxtm]
      exact ⟨hclose.1, hclose.2⟩
    · rw [hnxtlt a h]
      exact hcons a h
  have hPN : ∀ a ≤ m, s (prv a) ≠ s (nxt a) := by
    intro a ha
    apply hne _ _ (hprvle a ha) (hnxtle a ha)
    rcases Nat.eq_zero_or_pos a with rfl | h
    · rw [hprv0, hnxtlt 0 (by omega)]
      omega
    · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      rw [hprvS]
      rcases eq_or_lt_of_le ha with h' | h'
      · rw [h', hnxtm]
        omega
      · rw [hnxtlt _ h']
        omega
  have hR' : ∀ k, s k ∈ R.faces := fun k => hΓR (hsΓ k)
  have hcellcone : ∀ f ∈ R.faces, (derivedNeighborhoodCell R f).space =
      coneSet (f.centroid ℝ id) (upperLink (barycentricSubdivision R) {f.centroid ℝ id}).space :=
    fun f hf => derivedNeighborhoodCell_space_eq_coneSet R hf
  have hball : ∀ i j, i ≤ m → j ≤ m → s i ≠ s j → (s i ⊆ s j ∨ s j ⊆ s i) →
      IsPLBall 2 ((derivedNeighborhoodCell R (s i)).space ∩
        (derivedNeighborhoodCell R (s j)).space) :=
    fun i j _ _ hij hc => hRb.isPLBall_derivedNeighborhoodCell_inter (hR' i) (hR' j) hij hc
  have hball₀ : ∀ k, IsPLBall 2 ((derivedNeighborhoodCell R (s (prv (ν k)))).space ∩
      (derivedNeighborhoodCell R (s (ν k))).space) := fun k =>
    hball _ _ (hprvle _ (hνle k)) (hνle k) (hcompP _ (hνle k)).1 (hcompP _ (hνle k)).2
  have hball₁ : ∀ k, IsPLBall 2 ((derivedNeighborhoodCell R (s (ν k))).space ∩
      (derivedNeighborhoodCell R (s (nxt (ν k)))).space) := fun k =>
    hball _ _ (hνle k) (hnxtle _ (hνle k)) (hcompN _ (hνle k)).1 (hcompN _ (hνle k)).2
  choose q₀ hq₀ using hball₀
  choose q₁ hq₁ using hball₁
  have hcapP : ∀ a ≤ m, (derivedNeighborhoodCell R (s (prv a))).space ∩
      (derivedNeighborhoodCell R (s a)).space =
        coneSet (({(s (prv a)).centroid ℝ id, (s a).centroid ℝ id} : Finset E).centroid ℝ id)
          (upperLink (barycentricSubdivision R)
            {(s (prv a)).centroid ℝ id, (s a).centroid ℝ id}).space :=
    fun a ha => derivedNeighborhoodCell_inter_eq_coneSet R (hR' _) (hR' _) (hcompP a ha).2
  have hcapN : ∀ a ≤ m, (derivedNeighborhoodCell R (s a)).space ∩
      (derivedNeighborhoodCell R (s (nxt a))).space =
        coneSet (({(s a).centroid ℝ id, (s (nxt a)).centroid ℝ id} : Finset E).centroid ℝ id)
          (upperLink (barycentricSubdivision R)
            {(s a).centroid ℝ id, (s (nxt a)).centroid ℝ id}).space :=
    fun a ha => derivedNeighborhoodCell_inter_eq_coneSet R (hR' _) (hR' _) (hcompN a ha).2
  have hD₀S' : ∀ a ≤ m, (derivedNeighborhoodCell R (s (prv a))).space ∩
      (derivedNeighborhoodCell R (s a)).space ⊆
        (upperLink (barycentricSubdivision R) {(s a).centroid ℝ id}).space := by
    intro a ha
    rw [hcapP a ha]
    exact coneSet_pair_centroid_subset_upperLink_right R (hR' _) (hR' _) (hcompP a ha).1
      (hcompP a ha).2
  have hD₁S' : ∀ a ≤ m, (derivedNeighborhoodCell R (s a)).space ∩
      (derivedNeighborhoodCell R (s (nxt a))).space ⊆
        (upperLink (barycentricSubdivision R) {(s a).centroid ℝ id}).space := by
    intro a ha
    rw [hcapN a ha]
    exact coneSet_pair_centroid_subset_upperLink R (hR' _) (hR' _) (hcompN a ha).1
      (hcompN a ha).2
  have hdis' : ∀ a ≤ m, Disjoint ((derivedNeighborhoodCell R (s (prv a))).space ∩
      (derivedNeighborhoodCell R (s a)).space) ((derivedNeighborhoodCell R (s a)).space ∩
        (derivedNeighborhoodCell R (s (nxt a))).space) := fun a ha =>
    (disjoint_derivedNeighborhoodCell_inter_of_card_le_two R Γc hΓR hcard (hsΓ _) (hsΓ _)
      (hsΓ _) (hcompP a ha).1 (hPN a ha) (hcompN a ha).1).mono_right inter_subset_right
  have hy₀' : ∀ a ≤ m,
      ({(s (prv a)).centroid ℝ id, (s a).centroid ℝ id} : Finset E).centroid ℝ id ∈
        (derivedNeighborhoodCell R (s (prv a))).space ∩ (derivedNeighborhoodCell R (s a)).space :=
    fun a ha => by
      rw [hcapP a ha]
      exact apex_mem_coneSet _ _
  have hy₁' : ∀ a ≤ m,
      ({(s a).centroid ℝ id, (s (nxt a)).centroid ℝ id} : Finset E).centroid ℝ id ∈
        (derivedNeighborhoodCell R (s a)).space ∩ (derivedNeighborhoodCell R (s (nxt a))).space :=
    fun a ha => by
      rw [hcapN a ha]
      exact apex_mem_coneSet _ _
  have hΓS : ∀ f ∈ Γc.faces, Γc.space ∩
      (upperLink (barycentricSubdivision R) {f.centroid ℝ id}).space =
        (upperLink (barycentricSubdivision Γc) {f.centroid ℝ id}).space := by
    intro f hf
    have hcone := coneSet_upperLink_inter_subcomplex R Γc hΓR hf
    have hYS := upperLink_space_subset_of_faces_subset hΓR {f.centroid ℝ id}
    have hK := isConeBase_centroid_upperLink R (hΓR hf)
    apply Subset.antisymm
    · rintro x ⟨hxΓ, hxS⟩
      have hx : x ∈ coneSet (f.centroid ℝ id)
          (upperLink (barycentricSubdivision Γc) {f.centroid ℝ id}).space ∩
            (upperLink (barycentricSubdivision R) {f.centroid ℝ id}).space := by
        rw [← hcone]
        exact ⟨⟨subset_coneSet _ _ hxS, hxΓ⟩, hxS⟩
      rw [coneSet_inter_of_isRadiallyInjective hK.radial hK.notMem_space hYS subset_rfl] at hx
      exact hx.1
    · intro x hx
      refine ⟨?_, hYS hx⟩
      have hx' : x ∈ coneSet (f.centroid ℝ id)
          (upperLink (barycentricSubdivision Γc) {f.centroid ℝ id}).space :=
        subset_coneSet _ _ hx
      rw [← hcone] at hx'
      exact hx'.2
  have hpoles : ∀ a ≤ m, Γc.space ∩
      (upperLink (barycentricSubdivision R) {(s a).centroid ℝ id}).space =
        {({(s (prv a)).centroid ℝ id, (s a).centroid ℝ id} : Finset E).centroid ℝ id,
          ({(s a).centroid ℝ id, (s (nxt a)).centroid ℝ id} : Finset E).centroid ℝ id} := by
    intro a ha
    have hY0 : IsPLSphere (0 - 0)
        (upperLink (barycentricSubdivision Γc) {(s a).centroid ℝ id}).space :=
      hΓ.barycentricSubdivision.isPLSphere_upperLink _
        (singleton_centroid_mem_barycentricSubdivision Γc (hsΓ a)) (k := 0)
        (Finset.card_singleton _) le_rfl
    obtain ⟨u, v, huv, hY⟩ := isPLSphere_zero_iff.mp hY0
    rw [hΓS _ (hsΓ a), hY]
    have hmem₀ : ({(s (prv a)).centroid ℝ id, (s a).centroid ℝ id} : Finset E).centroid ℝ id ∈
        ({u, v} : Set E) := by
      rw [← hY, ← hΓS _ (hsΓ a)]
      exact ⟨pair_centroid_mem_space_of_subset (hsΓ _) (hsΓ _) (hcompP a ha).2,
        hD₀S' a ha (hy₀' a ha)⟩
    have hmem₁ : ({(s a).centroid ℝ id, (s (nxt a)).centroid ℝ id} : Finset E).centroid ℝ id ∈
        ({u, v} : Set E) := by
      rw [← hY, ← hΓS _ (hsΓ a)]
      exact ⟨pair_centroid_mem_space_of_subset (hsΓ _) (hsΓ _) (hcompN a ha).2,
        hD₁S' a ha (hy₁' a ha)⟩
    have hne₀₁ : ({(s (prv a)).centroid ℝ id, (s a).centroid ℝ id} : Finset E).centroid ℝ id ≠
        ({(s a).centroid ℝ id, (s (nxt a)).centroid ℝ id} : Finset E).centroid ℝ id :=
      fun h => disjoint_left.mp (hdis' a ha) (hy₀' a ha) (h ▸ hy₁' a ha)
    rcases hmem₀ with h₀ | h₀ <;> rcases hmem₁ with h₁ | h₁
    · exact absurd (h₀.trans h₁.symm) hne₀₁
    · rw [h₀, h₁]
    · rw [h₀, h₁, pair_comm]
    · exact absurd (h₀.trans h₁.symm) hne₀₁
  refine ⟨m, fun k => s (ν k),
    fun k => (derivedNeighborhoodCell R (s (prv (ν k)))).space ∩
      (derivedNeighborhoodCell R (s (ν k))).space,
    fun k => (derivedNeighborhoodCell R (s (ν k))).space ∩
      (derivedNeighborhoodCell R (s (nxt (ν k)))).space, q₀, q₁,
    fun k => ({(s (prv (ν k))).centroid ℝ id, (s (ν k)).centroid ℝ id} : Finset E).centroid ℝ id,
    fun k => ({(s (ν k)).centroid ℝ id, (s (nxt (ν k))).centroid ℝ id} : Finset E).centroid ℝ id,
    hm, ?_, fun k => hsΓ _, fun k => upperLink_faces_finite _ _,
    fun k => isConeBase_centroid_upperLink R (hR' _),
    fun k => hR.isPLSphere_upperLink_centroid_of_not_mem_boundaryComplex
      (hR' _) (hsB _ (hsΓ _)), hq₀, hq₁,
    fun k => hD₀S' _ (hνle k), fun k => hD₁S' _ (hνle k), fun k => hdis' _ (hνle k), ?_, ?_, ?_,
    ?_, ?_, ?_, fun k => hy₀' _ (hνle k), fun k => hy₁' _ (hνle k),
    fun k => hpoles _ (hνle k), ?_, ?_⟩
  · change s (ν 0) = s₀
    rw [hν 0 (Nat.zero_le m), hs0]
  · intro k hk
    change (derivedNeighborhoodCell R (s (ν k))).space ∩
        (derivedNeighborhoodCell R (s (nxt (ν k)))).space =
      (derivedNeighborhoodCell R (s (prv (ν (k + 1))))).space ∩
        (derivedNeighborhoodCell R (s (ν (k + 1)))).space
    rw [hν k hk.le, hν (k + 1) hk, hnxtlt k hk, hprvS]
  · change (derivedNeighborhoodCell R (s (ν m))).space ∩
        (derivedNeighborhoodCell R (s (nxt (ν m)))).space =
      (derivedNeighborhoodCell R (s (prv (ν 0)))).space ∩
        (derivedNeighborhoodCell R (s (ν 0))).space
    rw [hν m le_rfl, hnxtm, hν 0 (Nat.zero_le m), hprv0]
  · intro k hk
    change (derivedNeighborhoodCell R (s (ν k))).space ∩
        (derivedNeighborhoodCell R (s (ν (k + 1)))).space =
      (derivedNeighborhoodCell R (s (ν k))).space ∩
        (derivedNeighborhoodCell R (s (nxt (ν k)))).space
    rw [hν k hk.le, hν (k + 1) hk, hnxtlt k hk]
  · change (derivedNeighborhoodCell R (s (ν m))).space ∩
        (derivedNeighborhoodCell R (s (ν 0))).space =
      (derivedNeighborhoodCell R (s (prv (ν 0)))).space ∩
        (derivedNeighborhoodCell R (s (ν 0))).space
    rw [hν m le_rfl, hν 0 (Nat.zero_le m), hprv0]
  · intro j k hjk hk hjm
    change Disjoint (derivedNeighborhoodCell R (s (ν j))).space
      (derivedNeighborhoodCell R (s (ν k))).space
    rw [hν j (by omega), hν k hk]
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne'
    exact hfarF j k hjk hk hjm (subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter R
      (hR' j) (hR' k) (nonempty_iff_ne_empty.mpr hne'))
  · rw [← iUnion_derivedNeighborhoodCell_space R Γc hΓR]
    apply Subset.antisymm
    · intro x hx
      obtain ⟨k, -, hxk⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨s (ν k), hsΓ _, hxk⟩
    · intro x hx
      obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx
      obtain ⟨k, hk, rfl⟩ := hsurj f hf
      refine mem_iUnion₂.mpr ⟨k, hk, ?_⟩
      change x ∈ (derivedNeighborhoodCell R (s (ν k))).space
      rw [hν k hk]
      exact hxf
  · apply Subset.antisymm
    · intro x hx
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
      change x ∈ coneSet ((s (ν k)).centroid ℝ id)
        {({(s (prv (ν k))).centroid ℝ id, (s (ν k)).centroid ℝ id} : Finset E).centroid ℝ id,
          ({(s (ν k)).centroid ℝ id, (s (nxt (ν k))).centroid ℝ id} : Finset E).centroid ℝ id}
        at hxk
      rw [← hpoles _ (hνle k), hΓS _ (hsΓ _), ← coneSet_upperLink_inter_subcomplex R Γc hΓR
        (hsΓ _)] at hxk
      exact hxk.2
    · intro x hx
      have hxN := subcomplex_space_subset_derivedNeighborhood hΓR hx
      rw [← iUnion_derivedNeighborhoodCell_space R Γc hΓR] at hxN
      obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hxN
      obtain ⟨k, hk, rfl⟩ := hsurj f hf
      refine mem_iUnion₂.mpr ⟨k, hk, ?_⟩
      change x ∈ coneSet ((s (ν k)).centroid ℝ id)
        {({(s (prv (ν k))).centroid ℝ id, (s (ν k)).centroid ℝ id} : Finset E).centroid ℝ id,
          ({(s (ν k)).centroid ℝ id, (s (nxt (ν k))).centroid ℝ id} : Finset E).centroid ℝ id}
      rw [← hpoles _ (hνle k), hΓS _ (hsΓ _), ← coneSet_upperLink_inter_subcomplex R Γc hΓR
        (hsΓ _), hν k hk, ← hcellcone _ (hR' k)]
      exact ⟨hxf, hx⟩
  · refine ⟨fun k j => if j = 0 then s (prv (ν k)) else s (nxt (ν k)),
      fun k j => ?_, fun k j => ?_, fun k j => ?_, fun k => ?_, fun k => ?_,
      fun k => ?_, fun k => ?_⟩
    · dsimp only
      split_ifs <;> exact hsΓ _
    · dsimp only
      split_ifs
      · exact (hcompP _ (hνle k)).1.symm
      · exact (hcompN _ (hνle k)).1
    · dsimp only
      split_ifs
      · exact (hcompP _ (hνle k)).2.symm
      · exact (hcompN _ (hνle k)).2
    · simp [inter_comm]
    · simp
    · simp [Finset.pair_comm]
    · simp

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem even_half_planes (p : (ℝ × ℝ) × ℝ) :
    p ∈ crossHalfPlane 0 ∪ crossHalfPlane 2 ↔ p.1.2 = 0 := by
  constructor
  · rintro (⟨a, -, ha⟩ | ⟨a, -, ha⟩) <;>
      simp [ha, fourSpokeModelLeaf]
  · intro hp
    by_cases ha : 0 ≤ p.1.1
    · exact Or.inl ⟨p.1.1, ha, by ext <;> simp [fourSpokeModelLeaf, hp]⟩
    · exact Or.inr ⟨-p.1.1, neg_nonneg.mpr (not_le.mp ha).le,
        by ext <;> simp [fourSpokeModelLeaf, hp]⟩

private theorem odd_half_planes (p : (ℝ × ℝ) × ℝ) :
    p ∈ crossHalfPlane 1 ∪ crossHalfPlane 3 ↔ p.1.1 = 0 := by
  constructor
  · rintro (⟨a, -, ha⟩ | ⟨a, -, ha⟩) <;>
      simp [ha, fourSpokeModelLeaf]
  · intro hp
    by_cases ha : 0 ≤ p.1.2
    · exact Or.inl ⟨p.1.2, ha, by ext <;> simp [fourSpokeModelLeaf, hp]⟩
    · exact Or.inr ⟨-p.1.2, neg_nonneg.mpr (not_le.mp ha).le,
        by ext <;> simp [fourSpokeModelLeaf, hp]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem coneSet_union (p : E) (X Y : Set E) :
    coneSet p (X ∪ Y) = coneSet p X ∪ coneSet p Y := by
  ext x
  simp only [mem_coneSet_iff, mem_union, exists_or, or_and_right]
  aesop

open Classical in
theorem derived_cell_inter_crossing_sheets_eq_cones
    (R Γ : Geometry.SimplicialComplex ℝ E) (hΓR : Γ.faces ⊆ R.faces)
    {s : Finset E} (hs : s ∈ Γ.faces) {A B Ω W : Set E}
    {ψ : (ℝ × ℝ) × ℝ → E} {V : Set ((ℝ × ℝ) × ℝ)}
    (hψ : IsPLHomeomorphOn ψ V (R.space ∩ Ω)) (hWΩ : W ⊆ Ω)
    (haxis : ∀ p ∈ V, ψ p ∈ Γ.space ↔ p.1 = 0)
    (hsheets : ∀ p ∈ V, (ψ p ∈ A ↔ p.1.2 = 0) ∧ (ψ p ∈ B ↔ p.1.1 = 0))
    {P : Fin 4 → Set E} (hPR : ∀ i, (PiecewiseLinear.restrict R (P i)).space = P i)
    (hread : ∀ x ∈ R.space ∩ W, ∀ i,
      x ∈ P i ↔ Function.invFunOn ψ V x ∈ crossHalfPlane i)
    (hcell : (derivedNeighborhoodCell R s).space ⊆ W) :
    (derivedNeighborhoodCell R s).space ∩ A =
      coneSet (s.centroid ℝ id)
        (((derivedNeighborhoodCellBase R s).space ∩ P 0) ∪
          ((derivedNeighborhoodCellBase R s).space ∩ P 2)) ∧
    (derivedNeighborhoodCell R s).space ∩ B =
      coneSet (s.centroid ℝ id)
        (((derivedNeighborhoodCellBase R s).space ∩ P 1) ∪
          ((derivedNeighborhoodCellBase R s).space ∩ P 3)) := by
  let χ := Function.invFunOn ψ V
  have hCW : (derivedNeighborhoodCell R s).space ⊆ R.space ∩ W :=
    fun _ hx => ⟨derivedNeighborhoodCell_space_subset R s hx, hcell hx⟩
  have hCΩ : (derivedNeighborhoodCell R s).space ⊆ R.space ∩ Ω :=
    fun _ hx => ⟨(hCW hx).1, hWΩ (hCW hx).2⟩
  have hχV : ∀ x ∈ (derivedNeighborhoodCell R s).space, χ x ∈ V :=
    fun _ hx => hψ.symm.bijOn.mapsTo (hCΩ hx)
  have hψχ : ∀ x ∈ (derivedNeighborhoodCell R s).space, ψ (χ x) = x :=
    fun _ hx => hψ.bijOn.invOn_invFunOn.2 (hCΩ hx)
  have hcC : s.centroid ℝ id ∈ (derivedNeighborhoodCell R s).space := by
    rw [derivedNeighborhoodCell_space_eq_coneSet R (hΓR hs)]
    exact apex_mem_coneSet _ _
  have hcΓ : s.centroid ℝ id ∈ Γ.space :=
    Γ.convexHull_subset_space hs (s.centroid_mem_convexHull (Γ.nonempty_of_mem_faces hs))
  have hcχ : (χ (s.centroid ℝ id)).1 = 0 :=
    (haxis _ (hχV _ hcC)).mp ((hψχ _ hcC).symm ▸ hcΓ)
  have hcone (i : Fin 4) : (derivedNeighborhoodCell R s).space ∩ P i =
      coneSet (s.centroid ℝ id) ((derivedNeighborhoodCellBase R s).space ∩ P i) := by
    let L := PiecewiseLinear.restrict R (P i)
    have hLR : L.faces ⊆ R.faces := restrict_faces_subset R (P i)
    have hsL : s ∈ L.faces := by
      apply mem_faces_of_mem_openSimplex_of_mem_space hLR (hΓR hs)
        (centroid_mem_openSimplex_of_mem_faces R s (hΓR hs))
      rw [show L.space = P i from hPR i]
      exact (hread _ (hCW hcC) i).mpr ⟨0, le_rfl, by rw [zero_smul]; exact hcχ⟩
    rw [← hPR i, derivedNeighborhoodCell_inter_subcomplex R L hLR hsL,
      derivedNeighborhoodCellBase_inter_subcomplex R L hLR hsL]
    exact derivedNeighborhoodCell_space_eq_coneSet L hsL
  have hlocal (x : E) (hx : x ∈ (derivedNeighborhoodCell R s).space) :
      (x ∈ A ↔ x ∈ P 0 ∪ P 2) ∧ (x ∈ B ↔ x ∈ P 1 ∪ P 3) := by
    have hh := hsheets (χ x) (hχV x hx)
    rw [hψχ x hx] at hh
    simp only [mem_union, hread x (hCW hx)]
    exact ⟨hh.1.trans (even_half_planes _).symm, hh.2.trans (odd_half_planes _).symm⟩
  constructor
  · rw [coneSet_union, ← hcone 0, ← hcone 2, ← inter_union_distrib_left]
    ext x
    exact ⟨fun h => ⟨h.1, (hlocal x h.1).1.mp h.2⟩,
      fun h => ⟨h.1, (hlocal x h.1).1.mpr h.2⟩⟩
  · rw [coneSet_union, ← hcone 1, ← hcone 3, ← inter_union_distrib_left]
    ext x
    exact ⟨fun h => ⟨h.1, (hlocal x h.1).2.mp h.2⟩,
      fun h => ⟨h.1, (hlocal x h.1).2.mpr h.2⟩⟩

open Classical in
theorem comparable_circle_face_mem_page_boundary [FiniteDimensional ℝ E]
    (R Γ : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hΓR : Γ.faces ⊆ R.faces) {s : Finset E} (hs : s ∈ Γ.faces)
    {W : Set E} {P : Fin 4 → Set E} {q : Fin 4 → (Fin 3 → ℝ) → E}
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (P i))
    (hPR : ∀ i, (PiecewiseLinear.restrict R (P i)).space = P i)
    (hbd : ∀ x ∈ R.space ∩ W, ∀ i, x ∈ q i '' stdSimplexBoundary 2 ↔ x ∈ Γ.space)
    (hstar : (⋃ v ∈ s, closedStar R v) ⊆ W)
    {t : Finset E} (ht : t ∈ Γ.faces) (hcomp : s ⊆ t ∨ t ⊆ s) (i : Fin 4) :
    t ∈ (boundaryComplex 2 (PiecewiseLinear.restrict R (P i))).faces := by
  let L := PiecewiseLinear.restrict R (P i)
  let _ : Finite L.faces := (restrict_faces_finite R _).to_subtype
  have hLsp : L.space = P i := hPR i
  have hLbd := (hq i).image_stdSimplexBoundary_eq_boundaryComplex L hLsp
  obtain ⟨v, hvs, hvt⟩ : ∃ v, v ∈ s ∧ v ∈ t := by
    rcases hcomp with h | h
    · obtain ⟨v, hv⟩ := Γ.nonempty_of_mem_faces hs
      exact ⟨v, hv, h hv⟩
    · obtain ⟨v, hv⟩ := Γ.nonempty_of_mem_faces ht
      exact ⟨v, h hv, hv⟩
  have hc : t.centroid ℝ id ∈ convexHull ℝ (t : Set E) :=
    t.centroid_mem_convexHull (Γ.nonempty_of_mem_faces ht)
  have hcW : t.centroid ℝ id ∈ W :=
    hstar (mem_iUnion₂.mpr ⟨v, hvs, mem_iUnion₂.mpr
      ⟨t, ⟨hΓR ht, subset_convexHull ℝ _ hvt⟩, hc⟩⟩)
  apply mem_faces_of_mem_openSimplex_of_mem_space
    ((boundaryComplex_faces_subset 2 L).trans (restrict_faces_subset R _)) (hΓR ht)
    (centroid_mem_openSimplex_of_mem_faces R t (hΓR ht))
  rw [← hLbd]
  exact (hbd _ ⟨R.convexHull_subset_space (hΓR ht) hc, hcW⟩ i).mpr
    (Γ.convexHull_subset_space ht hc)

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem interval_marking {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < 1) :
    ∃ f : ℝ → ℝ, IsPLHomeomorphOn f (Icc 0 1) (Icc 0 1) ∧
      f 0 = 0 ∧ f 1 = 1 ∧ f (1 / 4) = s ∧ f (3 / 4) = t := by
  obtain ⟨f, hf, hf0, hf1, hfI⟩ := exists_isPLHomeomorphOn_Icc_map_Icc
    (a₀ := 0) (a₁ := 1 / 4) (a₂ := 3 / 4) (a₃ := 1)
    (by norm_num) (by norm_num) (by norm_num) hs hst ht
  have hmono := ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one
    (by rw [hf0, hf1]; exact zero_le_one) hf.isPiecewiseAffineOn.continuousOn hf.bijOn.injOn
  have hsub : Icc (1 / 4 : ℝ) (3 / 4) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  have hs' : f (1 / 4) ∈ Icc s t := hfI ▸ mem_image_of_mem f
    (show (1 / 4 : ℝ) ∈ Icc (1 / 4) (3 / 4) by norm_num)
  have ht' : f (3 / 4) ∈ Icc s t := hfI ▸ mem_image_of_mem f
    (show (3 / 4 : ℝ) ∈ Icc (1 / 4) (3 / 4) by norm_num)
  obtain ⟨u, hu, hfu⟩ : s ∈ f '' Icc (1 / 4) (3 / 4) := hfI.symm ▸ ⟨le_rfl, hst.le⟩
  obtain ⟨v, hv, hfv⟩ : t ∈ f '' Icc (1 / 4) (3 / 4) := hfI.symm ▸ ⟨hst.le, le_rfl⟩
  refine ⟨f, hf, hf0, hf1, le_antisymm ?_ hs'.1, le_antisymm ht'.2 ?_⟩
  · rw [← hfu]
    exact hmono.monotoneOn (by norm_num) (hsub hu) hu.1
  · rw [← hfv]
    exact hmono.monotoneOn (hsub hv) (by norm_num) hv.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_arc_parametrization_marking_disjoint_caps
    {S D₀ D₁ T : Set E} {γ : ℝ → E} {q₀ q₁ : (Fin 3 → ℝ) → E} {x₀ x₁ : E}
    (hS : IsPLSphere 2 S) (hγ : IsPLHomeomorphOn γ (Icc 0 1) T) (hTS : T ⊆ S)
    (hq₀ : IsPLHomeomorphOn q₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hq₁ : IsPLHomeomorphOn q₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁)
    (hD₀S : D₀ ⊆ S) (hdis : Disjoint D₀ D₁)
    (hzero : γ 0 ∈ D₀)
    (hzeroB : γ 0 ∉ q₀ '' stdSimplexBoundary 2)
    (honeB : γ 1 ∉ q₁ '' stdSimplexBoundary 2)
    (hb₀ : q₀ '' stdSimplexBoundary 2 ∩ T = {x₀})
    (hb₁ : q₁ '' stdSimplexBoundary 2 ∩ T = {x₁}) :
    ∃ δ : ℝ → E, IsPLHomeomorphOn δ (Icc 0 1) T ∧
      δ 0 = γ 0 ∧ δ 1 = γ 1 ∧ δ (1 / 4) = x₀ ∧ δ (3 / 4) = x₁ := by
  have hx₀ : x₀ ∈ q₀ '' stdSimplexBoundary 2 ∩ T := hb₀.symm ▸ mem_singleton x₀
  have hx₁ : x₁ ∈ q₁ '' stdSimplexBoundary 2 ∩ T := hb₁.symm ▸ mem_singleton x₁
  have hbd₀ : q₀ '' stdSimplexBoundary 2 ⊆ D₀ := by
    rw [← hq₀.image_eq]
    exact image_mono (fun _ h => h.1)
  have hbd₁ : q₁ '' stdSimplexBoundary 2 ⊆ D₁ := by
    rw [← hq₁.image_eq]
    exact image_mono (fun _ h => h.1)
  have hxne : x₀ ≠ x₁ := fun h =>
    disjoint_left.mp hdis (hbd₀ hx₀.1) (h ▸ hbd₁ hx₁.1)
  obtain ⟨s, hs, hγs⟩ := hγ.bijOn.surjOn hx₀.2
  obtain ⟨t, ht, hγt⟩ := hγ.bijOn.surjOn hx₁.2
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun h => hzeroB (h.symm ▸ hγs.symm ▸ hx₀.1)
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h => honeB (h ▸ hγt.symm ▸ hx₁.1)
  have hst : s < t := by
    have hU : IsPreconnected (γ '' Icc 0 t) := isPreconnected_Icc.image γ
      (hγ.isPiecewiseAffineOn.continuousOn.mono (Icc_subset_Icc le_rfl ht.2))
    have hUS : γ '' Icc 0 t ⊆ S :=
      (image_subset_iff.mpr (hγ.bijOn.mapsTo.mono_left (Icc_subset_Icc le_rfl ht.2))).trans hTS
    have hcover : γ '' Icc 0 t ⊆ D₀ ∪ closure (S \ D₀) := by
      intro y hy
      by_cases hyD : y ∈ D₀
      · exact Or.inl hyD
      · exact Or.inr (subset_closure ⟨hUS hy, hyD⟩)
    obtain ⟨y, hyU, hyD, hyC⟩ := isPreconnected_closed_iff.mp hU D₀ (closure (S \ D₀))
      (show IsPLBall 2 D₀ from ⟨q₀, hq₀⟩).isPolyhedron.isClosed isClosed_closure hcover
      ⟨γ 0, ⟨0, ⟨le_rfl, ht.1⟩, rfl⟩, hzero⟩
      ⟨x₁, ⟨t, ⟨ht.1, le_rfl⟩, hγt⟩,
        subset_closure ⟨hTS hx₁.2, fun h => disjoint_left.mp hdis h (hbd₁ hx₁.1)⟩⟩
    have hyB : y ∈ q₀ '' stdSimplexBoundary 2 :=
      hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hq₀ hD₀S ▸ ⟨hyD, hyC⟩
    obtain ⟨r, hr, hγr⟩ := hyU
    have hyT : y ∈ T := hγr ▸ hγ.bijOn.mapsTo ⟨hr.1, hr.2.trans ht.2⟩
    have hyx : y = x₀ := mem_singleton_iff.mp (hb₀ ▸ ⟨hyB, hyT⟩)
    have hrs : r = s := hγ.bijOn.injOn ⟨hr.1, hr.2.trans ht.2⟩ hs
      (hγr.trans (hyx.trans hγs.symm))
    apply lt_of_le_of_ne (hrs ▸ hr.2)
    intro heq
    exact hxne (hγs.symm.trans (heq ▸ hγt))
  obtain ⟨f, hf, hf0, hf1, hfs, hft⟩ := interval_marking hs0 hst ht1
  exact ⟨γ ∘ f, hf.trans hγ, by simp [hf0], by simp [hf1],
    by change γ (f (1 / 4)) = x₀; rw [hfs, hγs],
    by change γ (f (3 / 4)) = x₁; rw [hft, hγt]⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_singleton_interior_cap_boundary_inter_surface
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifoldWithBoundary 2 L)
    (hLK : L.faces ⊆ K.faces) {s t : Finset E}
    (hs : s ∈ (boundaryComplex 2 L).faces) (ht : t ∈ (boundaryComplex 2 L).faces)
    (hsB : s ∉ (boundaryComplex 3 K).faces)
    (hne : s ≠ t) (hcomp : s ⊆ t ∨ t ⊆ s) {q : (Fin 3 → ℝ) → E}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
      ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space)) :
    ∃ x : E, q '' stdSimplexBoundary 2 ∩
      ((derivedNeighborhoodCellBase K s).space ∩ L.space) = {x} ∧
      ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space) ∩ L.space =
        segment ℝ (({s.centroid ℝ id, t.centroid ℝ id} : Finset E).centroid ℝ id) x := by
  have hsL := boundaryComplex_faces_subset 2 L hs
  have htL := boundaryComplex_faces_subset 2 L ht
  have hsK := hLK hsL
  have htK := hLK htL
  let e : Finset E := {s.centroid ℝ id, t.centroid ℝ id}
  have he : e ∈ (barycentricSubdivision K).faces :=
    pair_centroid_mem_barycentricSubdivision_of_subset_or_subset K hsK htK hcomp
  let A := dualCell (barycentricSubdivision K) e he
  let _ : Finite A.faces := (dualCell_faces_finite _ he).to_subtype
  let _ : Finite (upperLink (barycentricSubdivision K) e).faces :=
    (upperLink_faces_finite _ _).to_subtype
  have hAspace : A.space =
      (derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space :=
    (derivedNeighborhoodCell_space_inter K hsK htK hcomp).symm
  have hqb := hq.image_stdSimplexBoundary_eq_boundaryComplex A hAspace
  have hS : IsPLSphere 1 (upperLink (barycentricSubdivision K) e).space :=
    hK.isPLSphere_upperLink_pair_centroid_of_interior_face hsK htK hsB hne hcomp
  have hAb : (boundaryComplex 2 A).space =
      (upperLink (barycentricSubdivision K) e).space :=
    (isConeBase_upperLink (barycentricSubdivision K) he).boundaryComplex_space_of_isPLSphere hS
  let _ : Finite (boundaryComplex 2 L).faces := (boundaryComplex_faces_finite 2 L).to_subtype
  have heB : e ∈ (boundaryComplex 2 (barycentricSubdivision L)).faces := by
    rw [boundaryComplex_barycentricSubdivision L hL]
    exact pair_centroid_mem_barycentricSubdivision_of_subset_or_subset _ hs ht hcomp
  have hecard : e.card = 1 + 1 :=
    Finset.card_pair (centroid_ne_centroid_of_ne K hsK htK hne)
  have hball : IsPLBall 0 (upperLink (barycentricSubdivision L) e).space :=
    hL.barycentricSubdivision.isPLBall_upperLink_of_mem_boundaryComplex _ heB hecard
  obtain ⟨x, hx⟩ := isPLBall_zero_iff.mp hball
  have hsub : (upperLink (barycentricSubdivision K) e).space ⊆
      (derivedNeighborhoodCellBase K s).space := by
    apply space_mono_of_faces_subset
    rintro u ⟨d, hd, hdne, hlt, rfl⟩
    refine ⟨d, hd, hdne, fun f hf => ?_, rfl⟩
    exact (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)).trans_ssubset
      (hlt f hf)
  refine ⟨x, ?_, ?_⟩
  · rw [hqb, hAb]
    calc
      (upperLink (barycentricSubdivision K) e).space ∩
          ((derivedNeighborhoodCellBase K s).space ∩ L.space) =
          (upperLink (barycentricSubdivision K) e).space ∩ L.space := by
        ext y
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hsub h.1, h.2⟩⟩
      _ = (upperLink (barycentricSubdivision L) e).space := by
        rw [← (barycentricSubdivision_isSubdivision L).space_eq]
        exact upperLink_space_inter_subcomplex _ _ (barycentricSubdivision_faces_subset hLK) e
      _ = {x} := hx
  · calc
      ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space) ∩ L.space =
          ((derivedNeighborhoodCell K s).space ∩ L.space) ∩
            ((derivedNeighborhoodCell K t).space ∩ L.space) := by
        ext y
        simp only [mem_inter_iff]
        tauto
      _ = (derivedNeighborhoodCell L s).space ∩ (derivedNeighborhoodCell L t).space := by
        rw [derivedNeighborhoodCell_inter_subcomplex K L hLK hsL,
          derivedNeighborhoodCell_inter_subcomplex K L hLK htL]
      _ = coneSet (e.centroid ℝ id) (upperLink (barycentricSubdivision L) e).space :=
        derivedNeighborhoodCell_inter_eq_coneSet L hsL htL hcomp
      _ = segment ℝ (e.centroid ℝ id) x := by
        rw [hx, coneSet_eq_iUnion_segment (singleton_nonempty x), biUnion_singleton]

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem interior_derived_cap_center_not_mem_rim
    (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R) {s t : Finset E}
    (hs : s ∈ R.faces) (ht : t ∈ R.faces) (hsB : s ∉ (boundaryComplex 3 R).faces)
    (hne : s ≠ t) (hcomp : s ⊆ t ∨ t ⊆ s) {q : (Fin 3 → ℝ) → E}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
      ((derivedNeighborhoodCell R s).space ∩ (derivedNeighborhoodCell R t).space)) :
    ({s.centroid ℝ id, t.centroid ℝ id} : Finset E).centroid ℝ id ∉
      q '' stdSimplexBoundary 2 := by
  let e : Finset E := {s.centroid ℝ id, t.centroid ℝ id}
  have he : e ∈ (barycentricSubdivision R).faces :=
    pair_centroid_mem_barycentricSubdivision_of_subset_or_subset R hs ht hcomp
  let C := dualCell (barycentricSubdivision R) e he
  let _ : Finite C.faces := (dualCell_faces_finite _ he).to_subtype
  let _ : Finite (upperLink (barycentricSubdivision R) e).faces :=
    (upperLink_faces_finite _ _).to_subtype
  have hC : C.space =
      (derivedNeighborhoodCell R s).space ∩ (derivedNeighborhoodCell R t).space :=
    (derivedNeighborhoodCell_space_inter R hs ht hcomp).symm
  have hqb := hq.image_stdSimplexBoundary_eq_boundaryComplex C hC
  have hS : IsPLSphere 1 (upperLink (barycentricSubdivision R) e).space :=
    hR.isPLSphere_upperLink_pair_centroid_of_interior_face hs ht hsB hne hcomp
  have hCb : (boundaryComplex 2 C).space =
      (upperLink (barycentricSubdivision R) e).space :=
    (isConeBase_upperLink (barycentricSubdivision R) he).boundaryComplex_space_of_isPLSphere hS
  rw [hqb, hCb]
  exact (isConeBase_upperLink (barycentricSubdivision R) he).notMem_space

open Classical in
theorem exists_marked_arcs_of_interior_derived_cell
    (R Γ : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R) (hΓR : Γ.faces ⊆ R.faces)
    {s : Finset E} (hs : s ∈ Γ.faces) (hsB : s ∉ (boundaryComplex 3 R).faces)
    {t : Fin 2 → Finset E} (ht : ∀ j, t j ∈ Γ.faces)
    (hne : ∀ j, s ≠ t j) (hcomp : ∀ j, s ⊆ t j ∨ t j ⊆ s)
    {D : Fin 2 → Set E} (hD : ∀ j, D j =
      (derivedNeighborhoodCell R s).space ∩ (derivedNeighborhoodCell R (t j)).space)
    {qcap : Fin 2 → (Fin 3 → ℝ) → E}
    (hcap : ∀ j, IsPLHomeomorphOn (qcap j) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D j))
    (hDS : ∀ j, D j ⊆ (derivedNeighborhoodCellBase R s).space)
    (hdis : Disjoint (D 0) (D 1)) {y : Fin 2 → E}
    (hy : ∀ j, y j = ({s.centroid ℝ id, (t j).centroid ℝ id} : Finset E).centroid ℝ id)
    {P : Fin 4 → Set E} {q : Fin 4 → (Fin 3 → ℝ) → E}
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (P i))
    (hPR : ∀ i, (PiecewiseLinear.restrict R (P i)).space = P i)
    {W : Set E} (hbd : ∀ x ∈ R.space ∩ W, ∀ i,
      x ∈ q i '' stdSimplexBoundary 2 ↔ x ∈ Γ.space)
    (hstar : (⋃ v ∈ s, closedStar R v) ⊆ W) {γ : Fin 4 → ℝ → E}
    (hγ : ∀ i, IsPLHomeomorphOn (γ i) (Icc 0 1)
      ((derivedNeighborhoodCellBase R s).space ∩ P i))
    (hzero : ∀ i, γ i 0 = y 0) (hone : ∀ i, γ i 1 = y 1) :
    ∃ δ : Fin 4 → ℝ → E,
      (∀ i, IsPLHomeomorphOn (δ i) (Icc 0 1)
        ((derivedNeighborhoodCellBase R s).space ∩ P i)) ∧
      (∀ i, δ i 0 = y 0) ∧ (∀ i, δ i 1 = y 1) ∧
      (∀ i, qcap 0 '' stdSimplexBoundary 2 ∩
        ((derivedNeighborhoodCellBase R s).space ∩ P i) = {δ i (1 / 4)}) ∧
      (∀ i, qcap 1 '' stdSimplexBoundary 2 ∩
        ((derivedNeighborhoodCellBase R s).space ∩ P i) = {δ i (3 / 4)}) ∧
      (∀ i, D 0 ∩ P i = segment ℝ (y 0) (δ i (1 / 4))) ∧
      ∀ i, D 1 ∩ P i = segment ℝ (y 1) (δ i (3 / 4)) := by
  have hsP (i : Fin 4) := comparable_circle_face_mem_page_boundary R Γ hΓR hs
    hq hPR hbd hstar hs (Or.inl Finset.Subset.rfl) i
  have htP (j : Fin 2) (i : Fin 4) := comparable_circle_face_mem_page_boundary R Γ hΓR hs
    hq hPR hbd hstar (ht j) (hcomp j) i
  have hraw : ∀ j i, ∃ x : E, qcap j '' stdSimplexBoundary 2 ∩
      ((derivedNeighborhoodCellBase R s).space ∩ P i) = {x} ∧
      D j ∩ P i = segment ℝ (y j) x := by
    intro j i
    let L := PiecewiseLinear.restrict R (P i)
    let _ : Finite L.faces := (restrict_faces_finite R _).to_subtype
    have hLsp : L.space = P i := hPR i
    have hL : IsPLBall 2 L.space := hLsp.symm ▸ ⟨q i, hq i⟩
    obtain ⟨x, hx, harm⟩ := exists_singleton_interior_cap_boundary_inter_surface R L hR
      hL.isCombinatorialManifoldWithBoundary (restrict_faces_subset R _) (hsP i) (htP j i)
      hsB (hne j) (hcomp j) ((hD j) ▸ hcap j)
    exact ⟨x, by simpa only [hLsp] using hx,
      by simpa only [← hD j, ← hy j, hLsp] using harm⟩
  choose x hx harm using hraw
  have hnot (j : Fin 2) : y j ∉ qcap j '' stdSimplexBoundary 2 := by
    rw [hy j]
    exact interior_derived_cap_center_not_mem_rim R hR (hΓR hs) (hΓR (ht j)) hsB
      (hne j) (hcomp j) ((hD j) ▸ hcap j)
  have hyD (j : Fin 2) : y j ∈ D j := by
    rw [hD j, hy j, derivedNeighborhoodCell_inter_eq_coneSet R
      (hΓR hs) (hΓR (ht j)) (hcomp j)]
    exact apex_mem_coneSet _ _
  have hS := hR.isPLSphere_upperLink_centroid_of_not_mem_boundaryComplex (hΓR hs) hsB
  choose δ hδ hδ0 hδ1 hδq hδt using fun i =>
    exists_arc_parametrization_marking_disjoint_caps hS (hγ i) inter_subset_left
      (hcap 0) (hcap 1) (hDS 0) hdis (hzero i ▸ hyD 0)
      (hzero i ▸ hnot 0) (hone i ▸ hnot 1) (hx 0 i) (hx 1 i)
  exact ⟨δ, hδ, fun i => (hδ0 i).trans (hzero i), fun i => (hδ1 i).trans (hone i),
    fun i => by rw [hx 0 i, hδq i], fun i => by rw [hx 1 i, hδt i],
    fun i => by rw [harm 0 i, hδq i], fun i => by rw [harm 1 i, hδt i]⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_marked_derived_crossing_cell
    (R Γ : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R) (hΓR : Γ.faces ⊆ R.faces)
    {s : Finset E} (hs : s ∈ Γ.faces) (hsB : s ∉ (boundaryComplex 3 R).faces)
    {t : Fin 2 → Finset E} (ht : ∀ j, t j ∈ Γ.faces)
    (hne : ∀ j, s ≠ t j) (hcomp : ∀ j, s ⊆ t j ∨ t j ⊆ s)
    {D : Fin 2 → Set E} (hD : ∀ j, D j =
      (derivedNeighborhoodCell R s).space ∩ (derivedNeighborhoodCell R (t j)).space)
    {qcap : Fin 2 → (Fin 3 → ℝ) → E}
    (hcap : ∀ j, IsPLHomeomorphOn (qcap j) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D j))
    (hDS : ∀ j, D j ⊆ (derivedNeighborhoodCellBase R s).space)
    (hdis : Disjoint (D 0) (D 1)) {y : Fin 2 → E}
    (hy : ∀ j, y j = ({s.centroid ℝ id, (t j).centroid ℝ id} : Finset E).centroid ℝ id)
    {P : Fin 4 → Set E} {q : Fin 4 → (Fin 3 → ℝ) → E}
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (P i))
    (hPR : ∀ i, (PiecewiseLinear.restrict R (P i)).space = P i)
    {W : Set E} (hbd : ∀ x ∈ R.space ∩ W, ∀ i,
      x ∈ q i '' stdSimplexBoundary 2 ↔ x ∈ Γ.space)
    (hstar : (⋃ v ∈ s, closedStar R v) ⊆ W) {γ : Fin 4 → ℝ → E}
    (hγ : ∀ i, IsPLHomeomorphOn (γ i) (Icc 0 1)
      ((derivedNeighborhoodCellBase R s).space ∩ P i))
    (hzero : ∀ i, γ i 0 = y 0) (hone : ∀ i, γ i 1 = y 1)
    (hpoles : Γ.space ∩ (derivedNeighborhoodCellBase R s).space = {y 0, y 1})
    (hTT : ∀ i j, i ≠ j →
      ((derivedNeighborhoodCellBase R s).space ∩ P i) ∩
        ((derivedNeighborhoodCellBase R s).space ∩ P j) = {y 0, y 1})
    (hsep : ∀ i : Fin 4, ∀ U ⊆ (derivedNeighborhoodCellBase R s).space \
      (((derivedNeighborhoodCellBase R s).space ∩ P i) ∪
        ((derivedNeighborhoodCellBase R s).space ∩ P (i + 2))),
      IsPreconnected U →
      (U ∩ ((derivedNeighborhoodCellBase R s).space ∩ P (i + 1))).Nonempty →
      (U ∩ ((derivedNeighborhoodCellBase R s).space ∩ P (i + 3))).Nonempty → False)
    {A B Ω : Set E} {ψ : (ℝ × ℝ) × ℝ → E} {V : Set ((ℝ × ℝ) × ℝ)}
    (hψ : IsPLHomeomorphOn ψ V (R.space ∩ Ω)) (hWΩ : W ⊆ Ω)
    (haxis : ∀ p ∈ V, ψ p ∈ Γ.space ↔ p.1 = 0)
    (hsheets : ∀ p ∈ V, (ψ p ∈ A ↔ p.1.2 = 0) ∧ (ψ p ∈ B ↔ p.1.1 = 0))
    (hread : ∀ x ∈ R.space ∩ W, ∀ i,
      x ∈ P i ↔ Function.invFunOn ψ V x ∈ crossHalfPlane i)
    (hcell : (derivedNeighborhoodCell R s).space ⊆ W) :
    ∃ G : (ℝ × ℝ) × ℝ → E,
      IsPLHomeomorphOn G spliceCylinder (derivedNeighborhoodCell R s).space ∧
      G (0, 1 / 2) = s.centroid ℝ id ∧
      (∀ j : Fin 2, G (0, (j : ℝ)) = y j) ∧
      (∀ i, G '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1) =
        (derivedNeighborhoodCell R s).space ∩ P i) ∧
      G '' (({0} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1) =
        (derivedNeighborhoodCell R s).space ∩ Γ.space ∧
      (∀ j : Fin 2, G '' (spliceSquare ×ˢ ({(j : ℝ)} : Set ℝ)) = D j) ∧
      (∀ j : Fin 2, ∀ i, G '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ
        ({(j : ℝ)} : Set ℝ)) = D j ∩ P i) ∧
      (∀ j : Fin 2, ∀ i, D j ∩ P i =
        segment ℝ (y j) (G (fourSpokeModelLeaf i, (j : ℝ)))) ∧
      (∀ j : Fin 2, ∀ i, qcap j '' stdSimplexBoundary 2 ∩
        ((derivedNeighborhoodCellBase R s).space ∩ P i) =
          {G (fourSpokeModelLeaf i, (j : ℝ))}) ∧
      G '' ((segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf 0) ×ˢ Icc (0 : ℝ) 1) ∪
        (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf 2) ×ˢ Icc (0 : ℝ) 1)) =
          (derivedNeighborhoodCell R s).space ∩ A ∧
      G '' ((segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf 1) ×ˢ Icc (0 : ℝ) 1) ∪
        (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf 3) ×ˢ Icc (0 : ℝ) 1)) =
          (derivedNeighborhoodCell R s).space ∩ B := by
  obtain ⟨δ, hδ, hδ0, hδ1, hb0, hb1, ha0, ha1⟩ :=
    exists_marked_arcs_of_interior_derived_cell R Γ hR hΓR hs hsB ht hne hcomp hD hcap
      hDS hdis hy hq hPR hbd hstar hγ hzero hone
  let K := derivedNeighborhoodCellBase R s
  let _ : Finite K.faces := (upperLink_faces_finite _ _).to_subtype
  have hK : IsConeBase (s.centroid ℝ id) K := isConeBase_centroid_upperLink R (hΓR hs)
  have hS : IsPLSphere 2 K.space :=
    hR.isPLSphere_upperLink_centroid_of_not_mem_boundaryComplex (hΓR hs) hsB
  have hyD (j : Fin 2) : y j ∈ D j := by
    rw [hD j, hy j, derivedNeighborhoodCell_inter_eq_coneSet R
      (hΓR hs) (hΓR (ht j)) (hcomp j)]
    exact apex_mem_coneSet _ _
  obtain ⟨G, hG, hGc, hGδ, hGr, hGa, hG0, hG1, -⟩ :=
    exists_isPLHomeomorphOn_spliceCylinder_of_marked hK hS hδ hδ0 hδ1
      (fun _ => inter_subset_left) hTT hsep (hcap 0) (hcap 1) (hDS 0) (hDS 1)
      hdis hb0 hb1 (hyD 0) (hyD 1)
  have hG' : IsPLHomeomorphOn G spliceCylinder (derivedNeighborhoodCell R s).space := by
    rw [derivedNeighborhoodCell_space_eq_coneSet R (hΓR hs)]
    exact hG
  have hcone (L : Geometry.SimplicialComplex ℝ E) (hLR : L.faces ⊆ R.faces)
      (hsL : s ∈ L.faces) : (derivedNeighborhoodCell R s).space ∩ L.space =
      coneSet (s.centroid ℝ id) ((derivedNeighborhoodCellBase R s).space ∩ L.space) := by
    rw [derivedNeighborhoodCell_inter_subcomplex R L hLR hsL,
      derivedNeighborhoodCellBase_inter_subcomplex R L hLR hsL]
    exact derivedNeighborhoodCell_space_eq_coneSet L hsL
  have hpage (i : Fin 4) : (derivedNeighborhoodCell R s).space ∩ P i =
      coneSet (s.centroid ℝ id) ((derivedNeighborhoodCellBase R s).space ∩ P i) := by
    have hsP := comparable_circle_face_mem_page_boundary R Γ hΓR hs hq hPR hbd hstar hs
      (Or.inl Finset.Subset.rfl) i
    simpa only [hPR i] using hcone (PiecewiseLinear.restrict R (P i))
      (restrict_faces_subset R _) (boundaryComplex_faces_subset 2 _ hsP)
  have hGr' (i : Fin 4) :
      G '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1) =
        (derivedNeighborhoodCell R s).space ∩ P i := (hGr i).trans (hpage i).symm
  have hleaf0 (i : Fin 4) : G (fourSpokeModelLeaf i, 0) = δ i (1 / 4) := by
    simpa only [tubeMeridianParam_quarter] using hGδ i (1 / 4) (by norm_num)
  have hleaf1 (i : Fin 4) : G (fourSpokeModelLeaf i, 1) = δ i (3 / 4) := by
    simpa only [tubeMeridianParam_threeQuarter] using hGδ i (3 / 4) (by norm_num)
  have hfaces (j : Fin 2) : G '' (spliceSquare ×ˢ ({(j : ℝ)} : Set ℝ)) = D j := by
    fin_cases j
    · simpa using hG0
    · simpa using hG1
  have hjI (j : Fin 2) : (j : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases j <;> norm_num
  have harms (j : Fin 2) (i : Fin 4) :
      G '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({(j : ℝ)} : Set ℝ)) =
        D j ∩ P i := by
    have hrib : segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1 ⊆
        spliceCylinder := prod_mono (segment_zero_fourSpokeModelLeaf_subset i) subset_rfl
    have hface : spliceSquare ×ˢ ({(j : ℝ)} : Set ℝ) ⊆ spliceCylinder :=
      prod_mono subset_rfl (singleton_subset_iff.mpr (hjI j))
    have heq : (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1) ∩
        (spliceSquare ×ˢ ({(j : ℝ)} : Set ℝ)) =
          segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({(j : ℝ)} : Set ℝ) := by
      ext p
      exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h =>
        ⟨⟨h.1, h.2 ▸ hjI j⟩, segment_zero_fourSpokeModelLeaf_subset i h.1, h.2⟩⟩
    rw [← heq, hG'.bijOn.injOn.image_inter hrib hface, hGr', hfaces]
    ext p
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨(hD j ▸ h.1).1, h.2⟩, h.1⟩⟩
  have hwhole := derived_cell_inter_crossing_sheets_eq_cones R Γ hΓR hs hψ hWΩ haxis
    hsheets hPR hread hcell
  refine ⟨G, hG', hGc, ?_, hGr', ?_, hfaces, harms, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · have hh := hGδ 0 0 (by norm_num)
      rw [tubeMeridianParam_zero, hδ0] at hh
      simpa using hh
    · have hh := hGδ 0 1 (by norm_num)
      rw [tubeMeridianParam_one, hδ1] at hh
      simpa using hh
  · rw [hGa, hcone Γ hΓR hs, inter_comm, hpoles]
  · intro j i
    fin_cases j
    · have hh := ha0 i
      rw [← hleaf0 i] at hh
      simpa using hh
    · have hh := ha1 i
      rw [← hleaf1 i] at hh
      simpa using hh
  · intro j i
    fin_cases j
    · have hh := hb0 i
      rw [← hleaf0 i] at hh
      simpa using hh
    · have hh := hb1 i
      rw [← hleaf1 i] at hh
      simpa using hh
  · rw [image_union, hGr 0, hGr 2, ← coneSet_union]
    exact hwhole.1.symm
  · rw [image_union, hGr 1, hGr 3, ← coneSet_union]
    exact hwhole.2.symm

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
structure CrossingCellChain (R Γ : Geometry.SimplicialComplex ℝ E) (A B N : Set E) where
  count : ℕ
  countGe : 2 ≤ count
  face : ℕ → Finset E
  faceMem : ∀ k, face k ∈ Γ.faces
  cellMap : ℕ → (ℝ × ℝ) × ℝ → E
  cellChart : ∀ k, IsPLHomeomorphOn (cellMap k) spliceCylinder
    (derivedNeighborhoodCell R (face k)).space
  centerValue : ∀ k, cellMap k (0, 1 / 2) = (face k).centroid ℝ id
  centerInterior : ∀ k, (face k).centroid ℝ id ∈
    interior (derivedNeighborhoodCell R (face k)).space
  cellInside : ∀ k, (derivedNeighborhoodCell R (face k)).space ⊆ N
  capMatch : ∀ k < count, cellMap k '' (spliceSquare ×ˢ ({1} : Set ℝ)) =
    cellMap (k + 1) '' (spliceSquare ×ˢ ({0} : Set ℝ))
  capClose : cellMap count '' (spliceSquare ×ˢ ({1} : Set ℝ)) =
    cellMap 0 '' (spliceSquare ×ˢ ({0} : Set ℝ))
  adjacent : ∀ k < count, (derivedNeighborhoodCell R (face k)).space ∩
    (derivedNeighborhoodCell R (face (k + 1))).space =
      cellMap k '' (spliceSquare ×ˢ ({1} : Set ℝ))
  closing : (derivedNeighborhoodCell R (face count)).space ∩
    (derivedNeighborhoodCell R (face 0)).space =
      cellMap 0 '' (spliceSquare ×ˢ ({0} : Set ℝ))
  farDisjoint : ∀ j k, j + 1 < k → k ≤ count → (j ≠ 0 ∨ k ≠ count) →
    Disjoint (derivedNeighborhoodCell R (face j)).space (derivedNeighborhoodCell R (face k)).space
  cellCover : (⋃ k ≤ count, (derivedNeighborhoodCell R (face k)).space) =
    (derivedNeighborhood R Γ).space
  coreTrace : ∀ k, cellMap k '' (({0} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1) =
    (derivedNeighborhoodCell R (face k)).space ∩ Γ.space
  firstSheet : ∀ k, cellMap k ''
    ((segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf 0) ×ˢ Icc (0 : ℝ) 1) ∪
      (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf 2) ×ˢ Icc (0 : ℝ) 1)) =
        (derivedNeighborhoodCell R (face k)).space ∩ A
  secondSheet : ∀ k, cellMap k ''
    ((segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf 1) ×ˢ Icc (0 : ℝ) 1) ∪
      (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf 3) ×ˢ Icc (0 : ℝ) 1)) =
        (derivedNeighborhoodCell R (face k)).space ∩ B

open Classical in
theorem exists_crossing_cell_chain_of_chart_cover [FiniteDimensional ℝ E]
    (R Γ : Geometry.SimplicialComplex ℝ E) [Finite R.faces] [Finite Γ.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R) (hdim : Module.finrank ℝ E = 3)
    (hΓ : IsPLSphere 1 Γ.space) (hΓR : Γ.faces ⊆ R.faces)
    (hΓint : Γ.space ⊆ interior R.space)
    {ι : Type*} {A B N : Set E}
    {ψ : ι → (ℝ × ℝ) × ℝ → E} {V : ι → Set ((ℝ × ℝ) × ℝ)} {Ω W : ι → Set E}
    {P : ι → Fin 4 → Set E} {q : ι → Fin 4 → (Fin 3 → ℝ) → E}
    (hcharts : ∀ j, W j ⊆ Ω j ∧ Ω j ⊆ N ∧
      IsPLHomeomorphOn (ψ j) (V j) (R.space ∩ Ω j) ∧
      (∀ p ∈ V j, (ψ j p ∈ A ↔ p.1.2 = 0) ∧ (ψ j p ∈ B ↔ p.1.1 = 0)) ∧
      (∀ p ∈ V j, ψ j p ∈ Γ.space ↔ p.1 = 0) ∧
      ∀ i, IsPLHomeomorphOn (q j i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (P j i) ∧
        (PiecewiseLinear.restrict R (P j i)).space = P j i ∧
        ∀ x ∈ R.space ∩ W j,
          (x ∈ P j i ↔ Function.invFunOn (ψ j) (V j) x ∈ crossHalfPlane i) ∧
          (x ∈ q j i '' stdSimplexBoundary 2 ↔ x ∈ Γ.space))
    (hcover : ∀ s ∈ Γ.faces, ∃ j, (⋃ v ∈ s, closedStar R v) ⊆ W j ∧
      (derivedNeighborhoodCell R s).space ⊆ W j) :
    Nonempty (CrossingCellChain R Γ A B N) := by
  obtain ⟨x, hx⟩ := hΓ.nonempty
  obtain ⟨s₀, hs₀, -⟩ := Γ.mem_space_iff.mp hx
  obtain ⟨m, s, D₀, D₁, q₀, q₁, y₀, y₁, hm, -, hs, -, -, -, hq₀, hq₁,
      hD₀S, hD₁S, hdis, hcap, hcapc, hadj, hadjc, hfar, hN,
      -, -, hpoles, -, t, ht, hne, hcomp, hD₀, hD₁, hy₀, hy₁⟩ :=
    exists_interior_circle_cell_chain R Γ hR hdim hΓint hΓR
      hΓ.isCombinatorialManifold hΓ.isConnected hs₀
  have hΓbd : Disjoint Γ.space (boundaryComplex 3 R).space := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim R hR]
    exact disjoint_interior_frontier.mono_left hΓint
  have hsB (k : ℕ) : s k ∉ (boundaryComplex 3 R).faces := by
    intro hb
    obtain ⟨v, hv⟩ := Γ.nonempty_of_mem_faces (hs k)
    exact disjoint_left.mp hΓbd (Γ.subset_space (hs k) hv)
      ((boundaryComplex 3 R).subset_space hb hv)
  choose j hstar hcell using fun k => hcover (s k) (hs k)
  have hdata (k : ℕ) : ∃ G : (ℝ × ℝ) × ℝ → E,
      IsPLHomeomorphOn G spliceCylinder (derivedNeighborhoodCell R (s k)).space ∧
      G (0, 1 / 2) = (s k).centroid ℝ id ∧
      G '' (({0} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1) =
        (derivedNeighborhoodCell R (s k)).space ∩ Γ.space ∧
      G '' (spliceSquare ×ˢ ({0} : Set ℝ)) = D₀ k ∧
      G '' (spliceSquare ×ˢ ({1} : Set ℝ)) = D₁ k ∧
      G '' ((segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf 0) ×ˢ Icc (0 : ℝ) 1) ∪
        (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf 2) ×ˢ Icc (0 : ℝ) 1)) =
          (derivedNeighborhoodCell R (s k)).space ∩ A ∧
      G '' ((segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf 1) ×ˢ Icc (0 : ℝ) 1) ∪
        (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf 3) ×ˢ Icc (0 : ℝ) 1)) =
          (derivedNeighborhoodCell R (s k)).space ∩ B := by
    obtain ⟨hWΩ, -, hψ, hsheets, haxis, hP⟩ := hcharts (j k)
    have hread := fun x hx i => ((hP i).2.2 x hx).1
    have hbd := fun x hx i => ((hP i).2.2 x hx).2
    obtain ⟨γ, hγ, hzero, hone, hTT, hsep⟩ :=
      exists_fourArcTrace_of_crossHalfPlane_disks R Γ hΓR (hs k) hψ hWΩ haxis
        (fun i => (hP i).1) (fun i => (hP i).2.1) hread hbd (hcell k) (hpoles k)
    let D : Fin 2 → Set E := ![D₀ k, D₁ k]
    let qcap : Fin 2 → (Fin 3 → ℝ) → E := ![q₀ k, q₁ k]
    let y : Fin 2 → E := ![y₀ k, y₁ k]
    obtain ⟨G, hG, hGc, -, -, hGcore, hGcap, -, -, -, hGA, hGB⟩ :=
      exists_marked_derived_crossing_cell R Γ hR hΓR (hs k) (hsB k)
        (ht k) (hne k) (hcomp k)
        (D := D) (fun l => by fin_cases l <;> simp [D, hD₀, hD₁])
        (qcap := qcap) (fun l => by
          fin_cases l
          · exact hq₀ k
          · exact hq₁ k)
        (fun l => by
          fin_cases l
          · exact hD₀S k
          · exact hD₁S k) (hdis k)
        (y := y) (fun l => by fin_cases l <;> simp [y, hy₀, hy₁])
        (fun i => (hP i).1) (fun i => (hP i).2.1) hbd (hstar k)
        hγ hzero hone (hpoles k) hTT hsep hψ hWΩ haxis hsheets hread (hcell k)
    exact ⟨G, hG, hGc, hGcore, by simpa [D] using hGcap 0,
      by simpa [D] using hGcap 1, hGA, hGB⟩
  choose G hG hGc hGcore hG0 hG1 hGA hGB using hdata
  refine ⟨{
    count := m
    countGe := hm
    face := s
    faceMem := hs
    cellMap := G
    cellChart := hG
    centerValue := hGc
    centerInterior := fun k => ?_
    cellInside := fun k => (hcell k).trans ((hcharts (j k)).1.trans (hcharts (j k)).2.1)
    capMatch := fun k hk => (hG1 k).trans ((hcap k hk).trans (hG0 (k + 1)).symm)
    capClose := (hG1 m).trans (hcapc.trans (hG0 0).symm)
    adjacent := fun k hk => (hadj k hk).trans (hG1 k).symm
    closing := hadjc.trans (hG0 0).symm
    farDisjoint := hfar
    cellCover := hN
    coreTrace := hGcore
    firstSheet := hGA
    secondSheet := hGB }⟩
  exact (hG k).image_interior_subset (by simp [hdim])
    ⟨(0, 1 / 2), tubeCellCentre_mem_interior, hGc k⟩

end DifferentialGeometry.Topology.PiecewiseLinear
