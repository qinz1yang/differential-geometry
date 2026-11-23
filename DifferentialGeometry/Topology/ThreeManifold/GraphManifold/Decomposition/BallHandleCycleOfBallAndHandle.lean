module

public import DifferentialGeometry.Topology.Connected.ProductBoundary
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimRounding

@[expose] public section
section BallHandleCycleDonor

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance BallHandleCycle.ballCharts : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance BallHandleCycle.ballSmooth : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 2

local instance BallHandleCycle.diskCharts : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance BallHandleCycle.diskSmooth : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

structure BallHandleCycle (W : CompactCarrier.{u}) where
  len : ℕ
  len_pos : 0 < len
  ball : Fin len → PieceEmbedding W
  ballModel : ∀ k, (ball k).Piece ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3
  handle : Fin len → EdgeHandle W
  start_face : ∀ k, (handle k).endDisk false ⊆ (ball k).map '' (𝓡∂ 3).boundary (ball k).Piece
  end_face : ∀ k, (handle k).endDisk true ⊆
    (ball (finRotate len k)).map '' (𝓡∂ 3).boundary (ball (finRotate len k)).Piece
  handle_ball_inter : ∀ k j, range (handle k).map ∩ range (ball j).map =
    (if j = k then (handle k).endDisk false else ∅) ∪
      (if j = finRotate len k then (handle k).endDisk true else ∅)
  ball_disjoint : Pairwise fun k k' => Disjoint (range (ball k).map) (range (ball k').map)
  handle_disjoint : Pairwise fun k k' => Disjoint (range (handle k).map) (range (handle k').map)
  rimChart : Fin len → Bool →
    PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) W.model (Circle × (ℝ × ℝ)) W.Carrier ∞
  rim_source : ∀ k b {p}, p ∈ (rimChart k b).source ↔ p.2 ∈ rimBox 2
  rim_ball : ∀ k b {p}, p ∈ (rimChart k b).source →
    (rimChart k b p ∈ range (ball (rimBall len k b)).map ↔ p.2.2 ≤ 0)
  rim_handle : ∀ k b {p}, p ∈ (rimChart k b).source →
    (rimChart k b p ∈ range (handle k).map ↔ (0 ≤ p.2.2 ∧ p.2.1 ≤ 0))
  rim_quadrant : ∀ k b p, p ∈ (rimChart k b).source → 0 < p.2.1 → 0 < p.2.2 →
    rimChart k b p ∉ (⋃ j, range (ball j).map) ∪ ⋃ j, range (handle j).map
  rim_label : ∀ k b, rimChart k b '' {p | p.2 = (0, 0)} =
    (fun x : ClosedCell 2 => (handle k).map (x, iccEnd b)) '' diskRim
  rim_disjoint : ∀ k b k' b', (k, b) ≠ (k', b') →
    Disjoint (rimChart k b).target (rimChart k' b').target
  roundingFn : W.Carrier → ℝ
  rimScale : Fin len → Bool → ℝ
  rimScale_pos : ∀ k b, 0 < rimScale k b
  rim_pullback : ∀ k b p, p ∈ (rimChart k b).source →
    roundingFn (rimChart k b p) = rimScale k b * standardRimRounding p.2
  union : PieceEmbedding W
  union_rim : ∀ k b {p}, p ∈ (rimChart k b).source →
    (rimChart k b p ∈ range union.map ↔ standardRimRounding p.2 ≤ 0)
  union_away : range union.map \ (⋃ k, ⋃ b, (rimChart k b).target) =
    ((⋃ k, range (ball k).map) ∪ ⋃ k, range (handle k).map) \
      (⋃ k, ⋃ b, (rimChart k b).target)

namespace BallHandleCycle

variable {W : CompactCarrier.{u}} (C : BallHandleCycle W)

def fillet (k : Fin C.len) (b : Bool) : Set W.Carrier :=
  C.rimChart k b '' {p | 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2 ∈ rimBox 1 ∧ standardRimRounding p.2 ≤ 0}

theorem mem_target_of_mem_source {k : Fin C.len} {b : Bool} {p : Circle × (ℝ × ℝ)}
    (hp : p ∈ (C.rimChart k b).source) : C.rimChart k b p ∈ (C.rimChart k b).target :=
  (C.rimChart k b).map_source hp

theorem exists_source_of_mem_target {k : Fin C.len} {b : Bool} {z : W.Carrier}
    (hz : z ∈ (C.rimChart k b).target) :
    ∃ p, p ∈ (C.rimChart k b).source ∧ C.rimChart k b p = z :=
  ⟨(C.rimChart k b).symm z, (C.rimChart k b).map_target hz, (C.rimChart k b).right_inv hz⟩

theorem isOpen_target (k : Fin C.len) (b : Bool) : IsOpen (C.rimChart k b).target :=
  (C.rimChart k b).open_target

theorem handle_inter_ball_subset (k j : Fin C.len) :
    range (C.handle k).map ∩ range (C.ball j).map ⊆
      (C.ball j).map '' (𝓡∂ 3).boundary (C.ball j).Piece := by
  rw [C.handle_ball_inter k j]
  rintro z (hz | hz)
  · split_ifs at hz with hj
    · subst hj
      exact C.start_face j hz
    · exact hz.elim
  · split_ifs at hz with hj
    · subst hj
      exact C.end_face k hz
    · exact hz.elim

theorem exists_interior_mem_of_isOpen {P : PieceEmbedding W} {U : Set P.Piece} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ q ∈ U, (𝓡∂ 3).IsInteriorPoint q := by
  obtain ⟨q, hq⟩ := (ModelWithCorners.dense_interior (𝓡∂ 3) (M := P.Piece)).inter_open_nonempty
    U hU hne
  exact ⟨q, hq.1, hq.2⟩

theorem disjoint_ball_target (k : Fin C.len) (b : Bool) (j : Fin C.len)
    (hj : j ≠ rimBall C.len k b) :
    Disjoint (range (C.ball j).map) (C.rimChart k b).target := by
  rw [Set.disjoint_left]
  rintro z ⟨q₀, rfl⟩ hz₀
  let U : Set (C.ball j).Piece := (C.ball j).map ⁻¹' (C.rimChart k b).target
  have hU : IsOpen U := (C.isOpen_target k b).preimage (C.ball j).continuous_map
  obtain ⟨q, hqU, hqint⟩ := exists_interior_mem_of_isOpen hU ⟨q₀, hz₀⟩
  obtain ⟨p, hp, hpq⟩ := C.exists_source_of_mem_target hqU
  have hnot : (C.ball j).map q ∉ range (C.ball (rimBall C.len k b)).map :=
    fun hmem => Set.disjoint_left.mp (C.ball_disjoint hj) ⟨q, rfl⟩ hmem
  have hy : 0 < p.2.2 := by
    by_contra hy
    exact hnot (hpq ▸ (C.rim_ball k b hp).mpr (not_lt.mp hy))
  have hx : p.2.1 ≤ 0 := by
    by_contra hx
    exact C.rim_quadrant k b p hp (not_le.mp hx) hy
      (Or.inl (Set.mem_iUnion.mpr ⟨j, hpq ▸ ⟨q, rfl⟩⟩))
  have hH : (C.ball j).map q ∈ range (C.handle k).map :=
    hpq ▸ (C.rim_handle k b hp).mpr ⟨hy.le, hx⟩
  obtain ⟨q', hq', hqq'⟩ := C.handle_inter_ball_subset k j ⟨hH, ⟨q, rfl⟩⟩
  have hqb : q' = q := (C.ball j).injective hqq'
  subst hqb
  exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q').mp hqint hq'

theorem disjoint_handle_target (k : Fin C.len) (b : Bool) (k' : Fin C.len) (hk : k' ≠ k) :
    Disjoint (range (C.handle k').map) (C.rimChart k b).target := by
  rw [Set.disjoint_left]
  rintro z ⟨q₀, rfl⟩ hz₀
  let U : Set (ClosedCell 2 × Icc (0 : ℝ) 1) := (C.handle k').map ⁻¹' (C.rimChart k b).target
  have hU : IsOpen U := (C.isOpen_target k b).preimage (C.handle k').smooth.continuous
  obtain ⟨s, hsU, hs0, hs1⟩ := DifferentialGeometry.Topology.exists_mem_Ioo_of_isOpen_prod_Icc hU (x := q₀.1) (t := q₀.2) hz₀
  obtain ⟨p, hp, hpq⟩ := C.exists_source_of_mem_target hsU
  have hnot : (C.handle k').map (q₀.1, s) ∉ range (C.handle k).map :=
    fun hmem => Set.disjoint_left.mp (C.handle_disjoint hk) ⟨_, rfl⟩ hmem
  have hy : p.2.2 ≤ 0 := by
    by_contra hy
    have hy' : 0 < p.2.2 := not_le.mp hy
    by_cases hx : p.2.1 ≤ 0
    · exact hnot (hpq ▸ (C.rim_handle k b hp).mpr ⟨hy'.le, hx⟩)
    · exact C.rim_quadrant k b p hp (not_le.mp hx) hy'
        (Or.inr (Set.mem_iUnion.mpr ⟨k', hpq ▸ ⟨_, rfl⟩⟩))
  have hB : (C.handle k').map (q₀.1, s) ∈ range (C.ball (rimBall C.len k b)).map :=
    hpq ▸ (C.rim_ball k b hp).mpr hy
  have hmem := (C.handle_ball_inter k' (rimBall C.len k b)).subset ⟨⟨_, rfl⟩, hB⟩
  have hend : ∀ e : Bool, (C.handle k').map (q₀.1, s) ∉ (C.handle k').endDisk e := by
    rintro e ⟨x', hx'⟩
    have h := congrArg (fun q : ClosedCell 2 × Icc (0 : ℝ) 1 => (q.2 : ℝ))
      ((C.handle k').injective hx')
    simp only at h
    cases e <;> simp [iccEnd] at h <;> linarith
  rcases hmem with h | h
  · split_ifs at h
    · exact hend false h
    · exact h
  · split_ifs at h
    · exact hend true h
    · exact h

theorem target_inter_pieces (k : Fin C.len) (b : Bool) :
    (C.rimChart k b).target ∩ ((⋃ j, range (C.ball j).map) ∪ ⋃ j, range (C.handle j).map) =
      (C.rimChart k b).target ∩
        (range (C.ball (rimBall C.len k b)).map ∪ range (C.handle k).map) := by
  apply Subset.antisymm
  · rintro z ⟨hzT, hz | hz⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
      by_cases hjk : j = rimBall C.len k b
      · exact ⟨hzT, Or.inl (hjk ▸ hj)⟩
      · exact (Set.disjoint_left.mp (C.disjoint_ball_target k b j hjk) hj hzT).elim
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
      by_cases hjk : j = k
      · exact ⟨hzT, Or.inr (hjk ▸ hj)⟩
      · exact (Set.disjoint_left.mp (C.disjoint_handle_target k b j hjk) hj hzT).elim
  · rintro z ⟨hzT, hz | hz⟩
    · exact ⟨hzT, Or.inl (Set.mem_iUnion.mpr ⟨_, hz⟩)⟩
    · exact ⟨hzT, Or.inr (Set.mem_iUnion.mpr ⟨_, hz⟩)⟩

theorem fillet_subset_target (k : Fin C.len) (b : Bool) :
    C.fillet k b ⊆ (C.rimChart k b).target := by
  rintro z ⟨p, hp, rfl⟩
  exact C.mem_target_of_mem_source ((C.rim_source k b).mpr (rimBox_mono (by norm_num) hp.2.2.1))

theorem range_union_eq :
    range C.union.map = ((⋃ k, range (C.ball k).map) ∪ ⋃ k, range (C.handle k).map) ∪
      ⋃ k, ⋃ b, C.fillet k b := by
  apply Subset.antisymm
  · intro z hz
    by_cases hT : z ∈ ⋃ k, ⋃ b, (C.rimChart k b).target
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hT
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hk
      obtain ⟨p, hp, rfl⟩ := C.exists_source_of_mem_target hb
      have hψ : standardRimRounding p.2 ≤ 0 := (C.union_rim k b hp).mp hz
      rcases standardRimRounding_nonpos_iff_or_fillet.mp hψ with hy | hx | hf
      · exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨_, (C.rim_ball k b hp).mpr hy⟩))
      · by_cases hy : 0 ≤ p.2.2
        · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, (C.rim_handle k b hp).mpr ⟨hy, hx⟩⟩))
        · exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨_, (C.rim_ball k b hp).mpr (le_of_not_ge hy)⟩))
      · exact Or.inr (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨b, ⟨p, hf, rfl⟩⟩⟩)
    · have h : z ∈ range C.union.map \ (⋃ k, ⋃ b, (C.rimChart k b).target) := ⟨hz, hT⟩
      rw [C.union_away] at h
      exact Or.inl h.1
  · intro z hz
    rcases hz with hz | hz
    · by_cases hT : z ∈ ⋃ k, ⋃ b, (C.rimChart k b).target
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hT
        obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hk
        have hz' := (C.target_inter_pieces k b).subset ⟨hb, hz⟩
        obtain ⟨p, hp, rfl⟩ := C.exists_source_of_mem_target hb
        apply (C.union_rim k b hp).mpr
        rcases hz'.2 with h | h
        · exact standardRimRounding_nonpos_of p.2 (Or.inl ((C.rim_ball k b hp).mp h))
        · exact standardRimRounding_nonpos_of p.2 (Or.inr ((C.rim_handle k b hp).mp h).2)
      · have h : z ∈ ((⋃ k, range (C.ball k).map) ∪ ⋃ k, range (C.handle k).map) \
            (⋃ k, ⋃ b, (C.rimChart k b).target) := ⟨hz, hT⟩
        rw [← C.union_away] at h
        exact h.1
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
      obtain ⟨b, ⟨p, hp, rfl⟩⟩ := Set.mem_iUnion.mp hk
      exact (C.union_rim k b ((C.rim_source k b).mpr (rimBox_mono (by norm_num) hp.2.2.1))).mpr
        hp.2.2.2

theorem ball_subset_union (k : Fin C.len) : range (C.ball k).map ⊆ range C.union.map := by
  rw [C.range_union_eq]
  exact fun z hz => Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨k, hz⟩))

theorem handle_subset_union (k : Fin C.len) : range (C.handle k).map ⊆ range C.union.map := by
  rw [C.range_union_eq]
  exact fun z hz => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hz⟩))

end BallHandleCycle

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
end
end BallHandleCycleDonor

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace BallHandleCycle

attribute [local instance] ballCharts ballSmooth diskCharts

variable {W : CompactCarrier.{u}}

def ofLoop (ball : PieceEmbedding W) (ballModel : ball.Piece ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3)
    (handle : EdgeHandle W)
    (start_face : handle.endDisk false ⊆ ball.map '' (𝓡∂ 3).boundary ball.Piece)
    (end_face : handle.endDisk true ⊆ ball.map '' (𝓡∂ 3).boundary ball.Piece)
    (inter : range handle.map ∩ range ball.map = handle.endDisk false ∪ handle.endDisk true)
    (rimChart : Bool →
      PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) W.model (Circle × (ℝ × ℝ)) W.Carrier ∞)
    (rim_source : ∀ b {p}, p ∈ (rimChart b).source ↔ p.2 ∈ rimBox 2)
    (rim_ball : ∀ b {p}, p ∈ (rimChart b).source → (rimChart b p ∈ range ball.map ↔ p.2.2 ≤ 0))
    (rim_handle : ∀ b {p}, p ∈ (rimChart b).source →
      (rimChart b p ∈ range handle.map ↔ (0 ≤ p.2.2 ∧ p.2.1 ≤ 0)))
    (rim_label : ∀ b, rimChart b '' {p | p.2 = (0, 0)} =
      (fun x : ClosedCell 2 => handle.map (x, iccEnd b)) '' diskRim)
    (rim_disjoint : Disjoint (rimChart false).target (rimChart true).target)
    (roundingFn : W.Carrier → ℝ) (rimScale : Bool → ℝ) (rimScale_pos : ∀ b, 0 < rimScale b)
    (rim_pullback : ∀ b p, p ∈ (rimChart b).source →
      roundingFn (rimChart b p) = rimScale b * standardRimRounding p.2)
    (union : PieceEmbedding W)
    (union_rim : ∀ b {p}, p ∈ (rimChart b).source →
      (rimChart b p ∈ range union.map ↔ standardRimRounding p.2 ≤ 0))
    (union_away : range union.map \ (⋃ b, (rimChart b).target) =
      (range ball.map ∪ range handle.map) \ (⋃ b, (rimChart b).target)) :
    BallHandleCycle W where
  len := 1
  len_pos := Nat.one_pos
  ball _ := ball
  ballModel _ := ballModel
  handle _ := handle
  start_face _ := start_face
  end_face _ := end_face
  handle_ball_inter k j := by
    rw [ite_eq_left (Subsingleton.elim j k), ite_eq_left (Subsingleton.elim j (finRotate 1 k))]
    exact inter
  ball_disjoint k k' hk := (hk (Subsingleton.elim k k')).elim
  handle_disjoint k k' hk := (hk (Subsingleton.elim k k')).elim
  rimChart _ b := rimChart b
  rim_source _ b := rim_source b
  rim_ball _ b _ hp := rim_ball b hp
  rim_handle _ b _ hp := rim_handle b hp
  rim_quadrant _ b p hp hx hy := by
    rintro (hz | hz)
    · obtain ⟨_, hj⟩ := Set.mem_iUnion.mp hz
      exact absurd ((rim_ball b hp).mp hj) (not_le.mpr hy)
    · obtain ⟨_, hj⟩ := Set.mem_iUnion.mp hz
      exact absurd ((rim_handle b hp).mp hj).2 (not_le.mpr hx)
  rim_label _ b := rim_label b
  rim_disjoint k b k' b' hne := by
    have hkk : k = k' := Subsingleton.elim k k'
    subst hkk
    have hb : b ≠ b' := fun h => hne (by rw [h])
    cases b <;> cases b'
    · exact (hb rfl).elim
    · exact rim_disjoint
    · exact rim_disjoint.symm
    · exact (hb rfl).elim
  roundingFn := roundingFn
  rimScale _ b := rimScale b
  rimScale_pos _ b := rimScale_pos b
  rim_pullback _ b := rim_pullback b
  union := union
  union_rim _ b _ hp := union_rim b hp
  union_away := by
    simp only [iUnion_const]
    exact union_away

theorem ofLoop_range_union (ball : PieceEmbedding W)
    (ballModel : ball.Piece ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3) (handle : EdgeHandle W)
    (start_face : handle.endDisk false ⊆ ball.map '' (𝓡∂ 3).boundary ball.Piece)
    (end_face : handle.endDisk true ⊆ ball.map '' (𝓡∂ 3).boundary ball.Piece)
    (inter : range handle.map ∩ range ball.map = handle.endDisk false ∪ handle.endDisk true)
    (rimChart : Bool →
      PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) W.model (Circle × (ℝ × ℝ)) W.Carrier ∞)
    (rim_source : ∀ b {p}, p ∈ (rimChart b).source ↔ p.2 ∈ rimBox 2)
    (rim_ball : ∀ b {p}, p ∈ (rimChart b).source → (rimChart b p ∈ range ball.map ↔ p.2.2 ≤ 0))
    (rim_handle : ∀ b {p}, p ∈ (rimChart b).source →
      (rimChart b p ∈ range handle.map ↔ (0 ≤ p.2.2 ∧ p.2.1 ≤ 0)))
    (rim_label : ∀ b, rimChart b '' {p | p.2 = (0, 0)} =
      (fun x : ClosedCell 2 => handle.map (x, iccEnd b)) '' diskRim)
    (rim_disjoint : Disjoint (rimChart false).target (rimChart true).target)
    (roundingFn : W.Carrier → ℝ) (rimScale : Bool → ℝ) (rimScale_pos : ∀ b, 0 < rimScale b)
    (rim_pullback : ∀ b p, p ∈ (rimChart b).source →
      roundingFn (rimChart b p) = rimScale b * standardRimRounding p.2)
    (union : PieceEmbedding W)
    (union_rim : ∀ b {p}, p ∈ (rimChart b).source →
      (rimChart b p ∈ range union.map ↔ standardRimRounding p.2 ≤ 0))
    (union_away : range union.map \ (⋃ b, (rimChart b).target) =
      (range ball.map ∪ range handle.map) \ (⋃ b, (rimChart b).target)) :
    range union.map = (range ball.map ∪ range handle.map) ∪
      ⋃ b, rimChart b '' {p | 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2 ∈ rimBox 1 ∧
        standardRimRounding p.2 ≤ 0} := by
  have h := (ofLoop ball ballModel handle start_face end_face inter rimChart rim_source rim_ball
    rim_handle rim_label rim_disjoint roundingFn rimScale rimScale_pos rim_pullback union union_rim
    union_away).range_union_eq
  simp only [ofLoop, fillet, iUnion_const] at h
  exact h

end BallHandleCycle

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
