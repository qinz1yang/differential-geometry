module

public import DifferentialGeometry.Topology.PiecewiseLinear.CapPreservingCylinderUntwisting
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleAnnulusIsotopy
public import DifferentialGeometry.Topology.PiecewiseLinear.CrossingCellChain
public import DifferentialGeometry.Topology.PiecewiseLinear.CyclicCellGluing
public import DifferentialGeometry.Topology.PiecewiseLinear.BallStarring
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBoundaryBallTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.BallReplacement
public import DifferentialGeometry.Topology.PiecewiseLinear.CylinderEndMap
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskPseudoIsotopy
public import DifferentialGeometry.Topology.PiecewiseLinear.FiniteGluing
public import DifferentialGeometry.Topology.PiecewiseLinear.FourSpokeSectorFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.CylinderSplice
public import DifferentialGeometry.Topology.PiecewiseLinear.FourSpokeDisk
public import DifferentialGeometry.Topology.PiecewiseLinear.PLFourSpokeTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.InteriorCrossingCellChain
public import DifferentialGeometry.Topology.PiecewiseLinear.InteriorCrossingCircleSidePages
public import DifferentialGeometry.Topology.PiecewiseLinear.MarkedCellCapTrace
public import DifferentialGeometry.Topology.PiecewiseLinear.MarkedCellPageAlignment

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section ArcFamilyPseudoIsotopy

theorem exists_PL_arc_family_pseudoisotopy
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Finite ι] {A : ι → Set E} {γ : ι → ℝ → E}
    (hγ : ∀ i, IsPLHomeomorphOn (γ i) (Icc 0 1) (A i))
    (hinter : ∀ i j, i ≠ j → A i ∩ A j ⊆ {γ i 0, γ i 1})
    {u : E → E} (hu : ∀ i, IsPLHomeomorphOn u (A i) (A i))
    (hzero : ∀ i, u (γ i 0) = γ i 0) (hone : ∀ i, u (γ i 1) = γ i 1) :
    ∃ Φ : E × ℝ → E × ℝ,
      IsPLHomeomorphOn Φ ((⋃ i, A i) ×ˢ Icc (0 : ℝ) 1)
        ((⋃ i, A i) ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ ⋃ i, A i, Φ (x, 0) = (x, 0)) ∧
      (∀ x ∈ ⋃ i, A i, Φ (x, 1) = (u x, 1)) ∧
      (∀ i, Φ '' (A i ×ˢ Icc (0 : ℝ) 1) = A i ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
        Φ (γ i 0, t) = (γ i 0, t) ∧ Φ (γ i 1, t) = (γ i 1, t) := by
  choose Ψ hΨ hΨ0 hΨ1 hΨleft hΨright using fun i =>
    exists_isPLHomeomorphOn_arc_prod_of_fixed_endpoints (hγ i) (hu i) (hzero i) (hone i)
  have hpoly (i : ι) : IsPolyhedron (A i ×ˢ Icc (0 : ℝ) 1) :=
    ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn (hγ i)).isPolyhedron.prod
      isHPolytope_Icc.isPolyhedron
  have hfix (i j : ι) (hij : i ≠ j) : EqOn (Ψ i) id
      ((A i ×ˢ Icc (0 : ℝ) 1) ∩ (A j ×ˢ Icc (0 : ℝ) 1)) := by
    rintro ⟨x, t⟩ ⟨⟨hxi, ht⟩, hxj, -⟩
    rcases hinter i j hij ⟨hxi, hxj⟩ with hx | hx
    · change x = γ i 0 at hx
      simpa only [hx, id_eq] using hΨleft i t ht
    · change x = γ i 1 at hx
      simpa only [hx, id_eq] using hΨright i t ht
  have hcompat (i j : ι) : EqOn (Ψ i) (Ψ j)
      ((A i ×ˢ Icc (0 : ℝ) 1) ∩ (A j ×ˢ Icc (0 : ℝ) 1)) := by
    rcases eq_or_ne i j with rfl | hij
    · exact fun _ _ => rfl
    · exact fun _ hx => (hfix i j hij hx).trans (hfix j i hij.symm ⟨hx.2, hx.1⟩).symm
  have hmeet (i j : ι) :
      Ψ i '' ((A i ×ˢ Icc (0 : ℝ) 1) ∩ (A j ×ˢ Icc (0 : ℝ) 1)) =
        (A i ×ˢ Icc (0 : ℝ) 1) ∩ (A j ×ˢ Icc (0 : ℝ) 1) := by
    rcases eq_or_ne i j with rfl | hij
    · rw [inter_self]
      exact (hΨ i).image_eq
    · exact (hfix i j hij).image_eq.trans (image_id _)
  obtain ⟨Φ, hΦ, hΦi⟩ := exists_isPLHomeomorphOn_iUnion hpoly hΨ hcompat hmeet
  rw [← iUnion_prod_const] at hΦ
  refine ⟨Φ, hΦ, ?_, ?_, fun i => (hΦi i).image_eq.trans (hΨ i).image_eq, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (hΦi i ⟨hi, by norm_num⟩).trans (hΨ0 i x hi)
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (hΦi i ⟨hi, by norm_num⟩).trans (hΨ1 i x hi)
  · intro i t ht
    exact ⟨(hΦi i ⟨(hγ i).bijOn.mapsTo (by norm_num), ht⟩).trans (hΨleft i t ht),
      (hΦi i ⟨(hγ i).bijOn.mapsTo (by norm_num), ht⟩).trans (hΨright i t ht)⟩

end ArcFamilyPseudoIsotopy

section CellularDiskPseudoIsotopy

theorem exists_PL_cellular_disk_pseudoisotopy
    {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Finite ι] [Finite κ] {D : ι → Set E} {r : ι → (Fin 3 → ℝ) → E}
    (hr : ∀ i, IsPLHomeomorphOn (r i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hinter : ∀ i j, i ≠ j → D i ∩ D j ⊆ r i '' stdSimplexBoundary 2)
    {A : κ → Set E} {γ : κ → ℝ → E}
    (hγ : ∀ e, IsPLHomeomorphOn (γ e) (Icc 0 1) (A e))
    (hAinter : ∀ e f, e ≠ f → A e ∩ A f ⊆ {γ e 0, γ e 1})
    (edges : ι → Finset κ)
    (hboundary : ∀ i, r i '' stdSimplexBoundary 2 = ⋃ e ∈ edges i, A e)
    (hincident : ∀ e, ∃ i, e ∈ edges i)
    {u : E → E} (hu : ∀ i, IsPLHomeomorphOn u (D i) (D i))
    (huA : ∀ e, IsPLHomeomorphOn u (A e) (A e))
    (hzero : ∀ e, u (γ e 0) = γ e 0) (hone : ∀ e, u (γ e 1) = γ e 1) :
    ∃ Φ : E × ℝ → E × ℝ,
      IsPLHomeomorphOn Φ ((⋃ i, D i) ×ˢ Icc (0 : ℝ) 1)
        ((⋃ i, D i) ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ ⋃ i, D i, Φ (x, 0) = (x, 0)) ∧
      (∀ x ∈ ⋃ i, D i, Φ (x, 1) = (u x, 1)) ∧
      (∀ i, Φ '' (D i ×ˢ Icc (0 : ℝ) 1) = D i ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ e, Φ '' (A e ×ˢ Icc (0 : ℝ) 1) = A e ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ e, ∀ t ∈ Icc (0 : ℝ) 1,
        Φ (γ e 0, t) = (γ e 0, t) ∧ Φ (γ e 1, t) = (γ e 1, t) := by
  have hgraph : (⋃ i, r i '' stdSimplexBoundary 2) = ⋃ e, A e := by
    apply Subset.antisymm
    · refine iUnion_subset fun i => ?_
      rw [hboundary i]
      exact iUnion₂_subset fun e _ => subset_iUnion A e
    · refine iUnion_subset fun e => ?_
      obtain ⟨i, hi⟩ := hincident e
      intro x hx
      apply mem_iUnion.mpr
      exact ⟨i, (hboundary i).symm.subset (mem_iUnion₂.mpr ⟨e, hi, hx⟩)⟩
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, hΨA, hΨends⟩ :=
    exists_PL_arc_family_pseudoisotopy hγ hAinter huA hzero hone
  have hΨrim (i : ι) : Ψ '' ((r i '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1) =
      (r i '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1 := by
    rw [hboundary i]
    simp only [iUnion_prod_const, image_iUnion, hΨA]
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, hΦΨ, hΦD⟩ :=
    exists_PL_disk_family_pseudoisotopy_with_prescribed_sides hr hinter hu
      (hgraph.symm ▸ hΨ) hΨrim (hgraph.symm ▸ hΨ0) (hgraph.symm ▸ hΨ1)
  rw [hgraph] at hΦΨ
  refine ⟨Φ, hΦ, hΦ0, hΦ1, hΦD, ?_, ?_⟩
  · intro e
    exact (hΦΨ.mono (prod_mono (subset_iUnion A e) Subset.rfl)).image_eq.trans (hΨA e)
  · intro e t ht
    exact ⟨(hΦΨ ⟨mem_iUnion.mpr ⟨e, (hγ e).bijOn.mapsTo (by norm_num)⟩, ht⟩).trans
      (hΨends e t ht).1,
      (hΦΨ ⟨mem_iUnion.mpr ⟨e, (hγ e).bijOn.mapsTo (by norm_num)⟩, ht⟩).trans
        (hΨends e t ht).2⟩

end CellularDiskPseudoIsotopy

section FourSpokePseudoIsotopy

open _root_.Schoenflies

private theorem image_arc_eq_of_preserves_fixed_pairs
    {S A : Set Plane} (hS : IsPLSphere 1 S) {p q : Plane}
    (hA : IsArcBetween A p q) (hAS : A ⊆ S) {u : Plane → Plane}
    (hu : PreservesArcsAtFixedPairs S u) (hp : u p = p) (hq : u q = q) :
    u '' A = A := by
  obtain ⟨B, hcut, hAb, hBb⟩ :=
    exists_isCutPair_of_isArcBetween_subset_isPLSphere hS hA hAS
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := exists_isPLHomeomorphOn_Icc_of_isArcBetween hAb hA
  obtain ⟨δ, hδ, hδ0, hδ1⟩ := exists_isPLHomeomorphOn_Icc_of_isArcBetween hBb hcut.snd
  exact hu A B γ δ hγ hδ (hδ0.trans hγ0.symm) (hδ1.trans hγ1.symm)
    hcut.union_eq (by simpa only [hγ0, hγ1] using hcut.inter_eq)
    (by simpa only [hγ0] using hp) (by simpa only [hγ1] using hq)

private theorem image_disk_eq_of_preserves_frontier
    {D S : Set Plane} {u : Plane → Plane} (hu : IsPLHomeomorphOn u D D)
    (hS : IsPLBall 2 S) (hSD : S ⊆ D) (hfront : u '' frontier S = frontier S) :
    u '' S = S := by
  obtain ⟨r, hr⟩ := hS
  have hru := hr.trans (hu.restrict (IsPLBall.isPolyhedron ⟨r, hr⟩) hSD)
  have himage : IsPLBall 2 (u '' S) := ⟨u ∘ r, hru⟩
  have hfr : frontier (u '' S) = frontier S := by
    rw [← hru.image_stdSimplexBoundary, image_comp,
      hr.image_stdSimplexBoundary, hfront]
  calc
    u '' S = closure (inside (frontier (u '' S))) := by
      rw [← himage.interior_eq_inside_frontier, himage.closure_interior]
    _ = S := by
      rw [hfr, ← (show IsPLBall 2 S from ⟨r, hr⟩).interior_eq_inside_frontier,
        (show IsPLBall 2 S from ⟨r, hr⟩).closure_interior]

private theorem four_boundary_arcs_inter
    {D A₁ A₂ : Set Plane} {v : Fin 4 → Plane} {α : Fin 4 → Set Plane}
    (hcut : IsCutPair (frontier D) (v 0) (v 2) A₁ A₂)
    (hα : ∀ i, IsArcBetween (α i) (v i) (v (i + 1)))
    (h01 : α 0 ∪ α 1 = A₁) (h01i : α 0 ∩ α 1 = {v 1})
    (h23 : α 2 ∪ α 3 = A₂) (h23i : α 2 ∩ α 3 = {v 3}) :
    ∀ i j, i ≠ j → α i ∩ α j ⊆ {v i, v (i + 1)} := by
  have hcross : (α 0 ∪ α 1) ∩ (α 2 ∪ α 3) = {v 0, v 2} := by
    rw [h01, h23, hcut.inter_eq]
  have h0 : v 0 ∈ α 0 := (hα 0).left_mem
  have h1 : v 1 ∈ α 0 := (hα 0).right_mem
  have h2 : v 2 ∈ α 1 := (hα 1).right_mem
  have h2' : v 2 ∈ α 2 := (hα 2).left_mem
  have h3 : v 3 ∈ α 2 := (hα 2).right_mem
  have h4 : v 0 ∈ α 3 := (hα 3).right_mem
  intro i j hij x hx
  have h01x : x ∈ α 0 → x ∈ α 1 → x = v 1 := fun h k => h01i.subset ⟨h, k⟩
  have h23x : x ∈ α 2 → x ∈ α 3 → x = v 3 := fun h k => h23i.subset ⟨h, k⟩
  have hcx : (x ∈ α 0 ∨ x ∈ α 1) → (x ∈ α 2 ∨ x ∈ α 3) →
      x = v 0 ∨ x = v 2 := fun h k => hcross.subset ⟨h, k⟩
  fin_cases i <;> fin_cases j
  all_goals try contradiction
  all_goals norm_num only [Fin.reduceAdd, mem_insert_iff, mem_singleton_iff]
  all_goals
    simp only [mem_inter_iff] at hx
    aesop

theorem exists_PL_four_spoke_disk_pseudoisotopy
    {D A₁ A₂ : Set Plane} {c : Plane} {T : Fin 4 → Set Plane} {v : Fin 4 → Plane}
    (hD : IsPLBall 2 D) (hT : ∀ i, IsPLBall 1 (T i))
    (harc : ∀ i, IsArcBetween (T i) c (v i)) (hTD : ∀ i, T i ⊆ D)
    (hTf : ∀ i, T i ∩ frontier D = {v i})
    (hTT : ∀ i j, i ≠ j → T i ∩ T j = {c})
    (hcut : IsCutPair (frontier D) (v 0) (v 2) A₁ A₂)
    (hv1 : v 1 ∈ A₁) (hv3 : v 3 ∈ A₂)
    {u : Plane → Plane} (hu : IsPLHomeomorphOn u D D)
    (huT : ∀ i, u '' T i = T i) (huv : ∀ i, u (v i) = v i) :
    ∃ Φ : Plane × ℝ → Plane × ℝ,
      IsPLHomeomorphOn Φ (D ×ˢ Icc (0 : ℝ) 1) (D ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ D, Φ (x, 0) = (x, 0)) ∧
      (∀ x ∈ D, Φ (x, 1) = (u x, 1)) ∧
      (∀ i, Φ '' (T i ×ˢ Icc (0 : ℝ) 1) = T i ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Φ (c, t) = (c, t)) ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Φ (v i, t) = (v i, t) := by
  classical
  have hvne : ∀ i j : Fin 4, i ≠ j → v i ≠ v j := by
    intro i j hij heq
    have hm : v i ∈ T i ∩ T j :=
      ⟨(harc i).right_mem, heq ▸ (harc j).right_mem⟩
    exact ne_of_isArcBetween (harc i) ((hTT i j hij).subset hm).symm
  have huc : u c = c := by
    apply (hTT 0 1 (by decide)).subset
    exact ⟨(huT 0).subset ⟨c, (harc 0).left_mem, rfl⟩,
      (huT 1).subset ⟨c, (harc 1).left_mem, rfl⟩⟩
  have hvf (i : Fin 4) : v i ∈ frontier D := ((hTf i).symm.subset rfl).2
  have huf : u '' frontier D = frontier D := by
    obtain ⟨r, hr⟩ := hD
    rw [← hr.image_stdSimplexBoundary, ← image_comp]
    exact (hr.trans hu).image_stdSimplexBoundary_congr hr
  have hpres : PreservesArcsAtFixedPairs (frontier D) u :=
    preservesArcsAtFixedPairs_of_three_fixed
      (by
        simpa only [huf] using hu.restrict hD.isPLSphere_frontier.isPolyhedron
          hD.isPolyhedron.isCompact.isClosed.frontier_subset)
      (hvf 0) (hvf 1) (hvf 2) (hvne 0 1 (by decide))
      (hvne 0 2 (by decide)) (hvne 1 2 (by decide)) (huv 0) (huv 1) (huv 2)
  obtain ⟨α, hα, h01, h01i, h23, h23i⟩ :=
    exists_boundary_arcs_of_isCutPair hcut hv1 hv3 hvne
  have hαf (i : Fin 4) : α i ⊆ frontier D := by
    fin_cases i
    · exact (h01 ▸ subset_union_left).trans hcut.fst_subset
    · exact (h01 ▸ subset_union_right).trans hcut.fst_subset
    · exact (h23 ▸ subset_union_left).trans hcut.snd_subset
    · exact (h23 ▸ subset_union_right).trans hcut.snd_subset
  have hαb (i : Fin 4) : IsPLBall 1 (α i) :=
    isPLBall_of_isArc_subset_isPLSphere hD.isPLSphere_frontier (hα i).isArc (hαf i)
  have huα (i : Fin 4) : u '' α i = α i :=
    image_arc_eq_of_preserves_fixed_pairs hD.isPLSphere_frontier (hα i) (hαf i)
      hpres (huv i) (huv (i + 1))
  obtain ⟨hS, hcover, hinter⟩ := fourSpokeSector_spec hD hT harc hTD hTf hTT
    hcut hv1 hv3 hα h01 h01i h23 h23i
  have hfour (B : Fin 4 → Set Plane) : (⋃ i, B i) = B 0 ∪ B 1 ∪ (B 2 ∪ B 3) := by
    ext x
    simp [Fin.exists_fin_succ, or_assoc]
  have hSD : (⋃ i, fourSpokeSector T α i) = D := (hfour _).trans hcover
  have hsub (i : Fin 4) : fourSpokeSector T α i ⊆ D :=
    hSD ▸ subset_iUnion (fourSpokeSector T α) i
  have huS (i : Fin 4) : u '' fourSpokeSector T α i = fourSpokeSector T α i := by
    apply image_disk_eq_of_preserves_frontier hu (hS i).1 (hsub i)
    rw [(hS i).2, image_union, image_union, huT, huT, huα]
  have hthin : interior (⋃ i, T i) = ∅ :=
    interior_iUnion_eq_empty_of_finite (fun i => (hT i).isPolyhedron.isClosed)
      fun i => (hT i).interior_eq_empty_of_lt_finrank (by simp)
  have hSinter (i j : Fin 4) (hij : i ≠ j) :
      fourSpokeSector T α i ∩ fourSpokeSector T α j ⊆ frontier (fourSpokeSector T α i) := by
    have hempty : interior (fourSpokeSector T α i) ∩
        interior (fourSpokeSector T α j) = ∅ := by
      rw [← interior_inter]
      exact subset_empty_iff.mp (hthin ▸ interior_mono (hinter i j hij))
    intro x hx
    refine ⟨subset_closure hx.1, fun hxi => ?_⟩
    have hxcl := isOpen_interior.inter_closure
      ⟨hxi, (hS j).1.closure_interior.symm ▸ hx.2⟩
    simp only [hempty, closure_empty, mem_empty_iff_false] at hxcl
  choose r hr using fun i => (hS i).1
  choose γ hγ hγ0 hγ1 using fun i =>
    exists_isPLHomeomorphOn_Icc_of_isArcBetween (hT i) (harc i)
  choose δ hδ hδ0 hδ1 using fun i =>
    exists_isPLHomeomorphOn_Icc_of_isArcBetween (hαb i) (hα i)
  let A : Fin 4 ⊕ Fin 4 → Set Plane := Sum.elim T α
  let ε : Fin 4 ⊕ Fin 4 → ℝ → Plane := Sum.elim γ δ
  have hε : ∀ e, IsPLHomeomorphOn (ε e) (Icc 0 1) (A e) := by
    intro e
    cases e with
    | inl i => exact hγ i
    | inr i => exact hδ i
  have hAf (i j : Fin 4) : T i ∩ α j ⊆ {v i} := by
    intro x hx
    exact (hTf i).subset ⟨hx.1, hαf j hx.2⟩
  have hαinter := four_boundary_arcs_inter hcut hα h01 h01i h23 h23i
  have hAinter : ∀ e f, e ≠ f → A e ∩ A f ⊆ {ε e 0, ε e 1} := by
    intro e f hef
    cases e with
    | inl i =>
      cases f with
      | inl j =>
        change T i ∩ T j ⊆ {γ i 0, γ i 1}
        rw [hγ0, hγ1, hTT i j (fun h => hef (congrArg Sum.inl h))]
        exact singleton_subset_iff.mpr (by simp)
      | inr j =>
        change T i ∩ α j ⊆ {γ i 0, γ i 1}
        rw [hγ0, hγ1]
        exact (hAf i j).trans (singleton_subset_iff.mpr (by simp))
    | inr i =>
      cases f with
      | inl j =>
        change α i ∩ T j ⊆ {δ i 0, δ i 1}
        rw [hδ0, hδ1]
        intro x hx
        have hxv : x = v j := hAf j i ⟨hx.2, hx.1⟩
        by_cases hij : i = j
        · exact Or.inl (hxv.trans (congrArg v hij.symm))
        · have hxαj : x ∈ α j := hxv ▸ (hα j).left_mem
          exact hαinter i j hij ⟨hx.1, hxαj⟩
      | inr j =>
        change α i ∩ α j ⊆ {δ i 0, δ i 1}
        rw [hδ0, hδ1]
        exact hαinter i j (fun h => hef (congrArg Sum.inr h))
  let edges (i : Fin 4) : Finset (Fin 4 ⊕ Fin 4) :=
    {Sum.inl i, Sum.inr i, Sum.inl (i + 1)}
  have hboundary (i : Fin 4) :
      r i '' stdSimplexBoundary 2 = ⋃ e ∈ edges i, A e := by
    rw [(hr i).image_stdSimplexBoundary, (hS i).2]
    simp only [edges, Finset.set_biUnion_insert, Finset.set_biUnion_singleton,
      A, Sum.elim_inl, Sum.elim_inr, union_assoc]
  have hincident (e : Fin 4 ⊕ Fin 4) : ∃ i, e ∈ edges i := by
    cases e with
    | inl i => exact ⟨i, by simp [edges]⟩
    | inr i => exact ⟨i, by simp [edges]⟩
  have huA (e : Fin 4 ⊕ Fin 4) : IsPLHomeomorphOn u (A e) (A e) := by
    cases e with
    | inl i => simpa only [A, Sum.elim_inl, huT] using hu.restrict (hT i).isPolyhedron (hTD i)
    | inr i =>
      simpa only [A, Sum.elim_inr, huα] using hu.restrict (hαb i).isPolyhedron
        ((hαf i).trans hD.isPolyhedron.isClosed.frontier_subset)
  have hzero (e : Fin 4 ⊕ Fin 4) : u (ε e 0) = ε e 0 := by
    cases e with
    | inl i => simpa only [ε, Sum.elim_inl, hγ0] using huc
    | inr i => simpa only [ε, Sum.elim_inr, hδ0] using huv i
  have hone (e : Fin 4 ⊕ Fin 4) : u (ε e 1) = ε e 1 := by
    cases e with
    | inl i => simpa only [ε, Sum.elim_inl, hγ1] using huv i
    | inr i => simpa only [ε, Sum.elim_inr, hδ1] using huv (i + 1)
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, -, hΦA, hΦends⟩ :=
    exists_PL_cellular_disk_pseudoisotopy hr
      (fun i j hij => (hr i).image_stdSimplexBoundary.symm ▸ hSinter i j hij)
      hε hAinter edges hboundary hincident
      (fun i => by simpa only [huS] using hu.restrict (hS i).1.isPolyhedron (hsub i))
      huA hzero hone
  rw [hSD] at hΦ hΦ0 hΦ1
  refine ⟨Φ, hΦ, hΦ0, hΦ1, fun i => hΦA (Sum.inl i), ?_, ?_⟩
  · intro t ht
    simpa only [ε, Sum.elim_inl, hγ0] using (hΦends (Sum.inl 0) t ht).1
  · intro i t ht
    simpa only [ε, Sum.elim_inl, hγ1] using (hΦends (Sum.inl i) t ht).2

end FourSpokePseudoIsotopy

section FourSpokePseudoIsotopySquare

theorem exists_PL_splice_square_pseudoisotopy_of_preserves_spokes
    {u : ℝ × ℝ → ℝ × ℝ} (hu : IsPLHomeomorphOn u spliceSquare spliceSquare)
    (huT : ∀ i, u '' segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) =
      segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i))
    (huv : ∀ i, u (fourSpokeModelLeaf i) = fourSpokeModelLeaf i) :
    ∃ Φ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ,
      IsPLHomeomorphOn Φ (spliceSquare ×ˢ Icc (0 : ℝ) 1)
        (spliceSquare ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ spliceSquare, Φ (x, 0) = (x, 0)) ∧
      (∀ x ∈ spliceSquare, Φ (x, 1) = (u x, 1)) ∧
      (∀ i, Φ '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1) =
        segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Φ (0, t) = (0, t)) ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
        Φ (fourSpokeModelLeaf i, t) = (fourSpokeModelLeaf i, t) := by
  let e := fourSpokePlaneEquiv
  have he : IsPLHomeomorphOn e spliceSquare fourSpokeSquare :=
    isPLHomeomorphOn_fourSpokePlaneEquiv isPLBall_spliceSquare.isPolyhedron
  have hei : IsPLHomeomorphOn e.symm fourSpokeSquare spliceSquare := by
    apply he.symm.congr
    intro x hx
    have h := congrArg e.symm (he.bijOn.invOn_invFunOn.2 hx)
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h.symm
  have hback (S : Set (ℝ × ℝ)) : e.symm '' (e '' S) = S := by
    ext x
    simp only [mem_image]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, hxy⟩
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hxy ▸ hz
    · intro hx
      exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  let v := e ∘ u ∘ e.symm
  have hv : IsPLHomeomorphOn v fourSpokeSquare fourSpokeSquare :=
    (hei.trans hu).trans he
  have hvT (i : Fin 4) : v '' fourSpokeArm i = fourSpokeArm i := by
    rw [fourSpokeArm_eq_image]
    change (e ∘ u ∘ e.symm) '' (e '' _) = e '' _
    rw [image_comp, image_comp, hback, huT]
  have hvv (i : Fin 4) : v (fourSpokeLeaf i) = fourSpokeLeaf i := by
    change e (u (e.symm (e (fourSpokeModelLeaf i)))) = e (fourSpokeModelLeaf i)
    rw [e.symm_apply_apply, huv]
  obtain ⟨A₁, A₂, hcut, hv1, hv3⟩ := exists_isCutPair_fourSpokeSquare
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, hΨT, hΨc, hΨv⟩ :=
    exists_PL_four_spoke_disk_pseudoisotopy isPLBall_fourSpokeSquare isPLBall_fourSpokeArm
      isArcBetween_fourSpokeArm fourSpokeArm_subset fourSpokeArm_inter_frontier
      (fun _ _ h => fourSpokeArm_inter h) hcut hv1 hv3 hv hvT hvv
  have hI : IsPLHomeomorphOn (id : ℝ → ℝ) (Icc 0 1) (Icc 0 1) :=
    isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id
  let Φ := Prod.map e.symm id ∘ Ψ ∘ Prod.map e id
  have hΦ : IsPLHomeomorphOn Φ (spliceSquare ×ˢ Icc (0 : ℝ) 1)
      (spliceSquare ×ˢ Icc (0 : ℝ) 1) :=
    ((he.prodMap hI).trans hΨ).trans (hei.prodMap hI)
  refine ⟨Φ, hΦ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    change Prod.map e.symm id (Ψ (e x, 0)) = (x, 0)
    rw [hΨ0 (e x) (he.bijOn.mapsTo hx)]
    simp only [Prod.map_apply, id_eq, ContinuousLinearEquiv.symm_apply_apply]
  · intro x hx
    change Prod.map e.symm id (Ψ (e x, 1)) = (u x, 1)
    rw [hΨ1 (e x) (he.bijOn.mapsTo hx)]
    simp only [Prod.map_apply, id_eq, v, Function.comp_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  · intro i
    change (Prod.map e.symm id ∘ Ψ ∘ Prod.map e id) '' _ = _
    rw [image_comp, image_comp, prodMap_image_prod, image_id]
    change Prod.map e.symm id '' (Ψ ''
      ((fourSpokePlaneEquiv '' segment ℝ 0 (fourSpokeModelLeaf i)) ×ˢ Icc 0 1)) = _
    rw [← fourSpokeArm_eq_image, hΨT, prodMap_image_prod, image_id, fourSpokeArm_eq_image]
    exact congrArg (· ×ˢ Icc (0 : ℝ) 1) (hback _)
  · intro t ht
    change Prod.map e.symm id (Ψ (fourSpokeCentre, t)) = (0, t)
    rw [hΨc t ht]
    simp only [Prod.map_apply, id_eq, fourSpokeCentre, e,
      ContinuousLinearEquiv.symm_apply_apply]
  · intro i t ht
    change Prod.map e.symm id (Ψ (fourSpokeLeaf i, t)) = (fourSpokeModelLeaf i, t)
    rw [hΨv i t ht]
    simp only [Prod.map_apply, id_eq, fourSpokeLeaf, e,
      ContinuousLinearEquiv.symm_apply_apply]

end FourSpokePseudoIsotopySquare

section UntwistedCrossingDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsCylindricalDiagram.exists_untwisted_four_spoke_diagram
    {g : (ℝ × ℝ) × ℝ → E} {S : Set E} (hg : IsCylindricalDiagram g spliceSquare S)
    {u : ℝ × ℝ → ℝ × ℝ} (hu : IsPLHomeomorphOn u spliceSquare spliceSquare)
    (hends : ∀ x ∈ spliceSquare, g (x, 0) = g (u x, 1))
    (hspokes : ∀ i, u '' segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) =
      segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i))
    (hleaves : ∀ i, u (fourSpokeModelLeaf i) = fourSpokeModelLeaf i) :
    ∃ f : (ℝ × ℝ) × ℝ → E, IsCylindricalDiagram f spliceSquare S ∧
      (∀ x ∈ spliceSquare, f (x, 0) = f (x, 1)) ∧
      (∀ x ∈ spliceSquare, f (x, 0) = g (x, 0)) ∧
      (∀ i, f '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1) =
        g '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, f (0, t) = g (0, t)) ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, f (fourSpokeModelLeaf i, t) = g (fourSpokeModelLeaf i, t) := by
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, hΦT, hΦc, hΦv⟩ :=
    exists_PL_splice_square_pseudoisotopy_of_preserves_spokes hu hspokes hleaves
  obtain ⟨hnew, hnewends, hnew0, hnewimages⟩ :=
    hg.untwist_with_marked_pseudoisotopy hu hends hΦ hΦ0 hΦ1
  exact ⟨g ∘ Φ, hnew, hnewends, hnew0,
    fun i => hnewimages _ (hΦT i), fun t ht => congrArg g (hΦc t ht),
    fun i t ht => congrArg g (hΦv i t ht)⟩

end UntwistedCrossingDiagram

section UntwistedCircleCellGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_untwisted_diagram_of_ordered_cyclic_cells
    {G : ℕ → (ℝ × ℝ) × ℝ → E} {B : ℕ → Set E} {m : ℕ} (hm : 2 ≤ m)
    (hG : ∀ k ≤ m, IsPLHomeomorphOn (G k) (spliceSquare ×ˢ Icc (0 : ℝ) 1) (B k))
    (hcap : ∀ k < m, G k '' (spliceSquare ×ˢ ({1} : Set ℝ)) =
      G (k + 1) '' (spliceSquare ×ˢ ({0} : Set ℝ)))
    (harm : ∀ k < m, ∀ i,
      G k '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({1} : Set ℝ)) =
        G (k + 1) '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({0} : Set ℝ)))
    (hpt : ∀ k < m, ∀ i, G k (fourSpokeModelLeaf i, 1) = G (k + 1) (fourSpokeModelLeaf i, 0))
    (hadj : ∀ k < m, B k ∩ B (k + 1) = G k '' (spliceSquare ×ˢ ({1} : Set ℝ)))
    (hadjc : B m ∩ B 0 = G 0 '' (spliceSquare ×ˢ ({0} : Set ℝ)))
    (hfar : ∀ j k, j + 1 < k → k ≤ m → (j ≠ 0 ∨ k ≠ m) → Disjoint (B j) (B k))
    (hclose : G m '' (spliceSquare ×ˢ ({1} : Set ℝ)) =
      G 0 '' (spliceSquare ×ˢ ({0} : Set ℝ)))
    (harmclose : ∀ i,
      G m '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({1} : Set ℝ)) =
        G 0 '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({0} : Set ℝ)))
    (hptclose : ∀ i, G m (fourSpokeModelLeaf i, 1) = G 0 (fourSpokeModelLeaf i, 0)) :
    ∃ f : (ℝ × ℝ) × ℝ → E,
      IsCylindricalDiagram f spliceSquare (⋃ k ≤ m, B k) ∧
      (∀ x ∈ spliceSquare, f (x, 0) = f (x, 1)) ∧
      (∀ x ∈ spliceSquare, f (x, 0) = G 0 (x, 0)) ∧
      (∀ i, f '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1) =
        ⋃ k ≤ m, G k '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1)) ∧
      f '' (({0} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1) =
        ⋃ k ≤ m, G k '' (({0} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨g, u, hg, hu, hends, -, hleaves, hspokes, hg0, hgT, hgcore⟩ :=
    exists_marked_cylindrical_diagram_of_cyclic_cells hm hG hcap harm hpt hadj hadjc hfar
      hclose harmclose hptclose
  obtain ⟨f, hf, hfends, hf0, hfT, hfcore, -⟩ :=
    hg.exists_untwisted_four_spoke_diagram hu hends hspokes hleaves
  refine ⟨f, hf, hfends, fun x hx => (hf0 x hx).trans (hg0 x hx),
    fun i => (hfT i).trans (hgT i), ?_⟩
  have heq : EqOn f g (({0} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1) := by
    rintro ⟨x, t⟩ ⟨rfl, ht⟩
    exact hfcore t ht
  exact heq.image_eq.trans hgcore

end UntwistedCircleCellGluing

section PageCellGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_untwisted_diagram_of_cyclic_page_cells
    {G : ℕ → (ℝ × ℝ) × ℝ → E} {B : ℕ → Set E} {P : Fin 4 → Set E} {J : Set E}
    {m : ℕ} (hm : 2 ≤ m)
    (hG : ∀ k ≤ m, IsPLHomeomorphOn (G k) (spliceSquare ×ˢ Icc (0 : ℝ) 1) (B k))
    (hcap : ∀ k < m, G k '' (spliceSquare ×ˢ ({1} : Set ℝ)) =
      G (k + 1) '' (spliceSquare ×ˢ ({0} : Set ℝ)))
    (hadj : ∀ k < m, B k ∩ B (k + 1) = G k '' (spliceSquare ×ˢ ({1} : Set ℝ)))
    (hadjc : B m ∩ B 0 = G 0 '' (spliceSquare ×ˢ ({0} : Set ℝ)))
    (hfar : ∀ j k, j + 1 < k → k ≤ m → (j ≠ 0 ∨ k ≠ m) → Disjoint (B j) (B k))
    (hclose : G m '' (spliceSquare ×ˢ ({1} : Set ℝ)) =
      G 0 '' (spliceSquare ×ˢ ({0} : Set ℝ)))
    (hpages : ∀ k ≤ m, ∀ i,
      G k '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1) = B k ∩ P i)
    (hcore : ∀ k ≤ m, G k '' (({0} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1) = B k ∩ J) :
    ∃ f : (ℝ × ℝ) × ℝ → E,
      IsCylindricalDiagram f spliceSquare (⋃ k ≤ m, B k) ∧
      (∀ x ∈ spliceSquare, f (x, 0) = f (x, 1)) ∧
      (∀ x ∈ spliceSquare, f (x, 0) = G 0 (x, 0)) ∧
      (∀ i, f '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1) =
        (⋃ k ≤ m, B k) ∩ P i) ∧
      f '' (({0} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1) = (⋃ k ≤ m, B k) ∩ J := by
  have hadjdata (k : ℕ) (hk : k < m) :=
    splice_cap_arms_match_of_page_traces (hG k hk.le) (hG (k + 1) hk) (hcap k hk)
      (hpages k hk.le) (hpages (k + 1) hk)
  have hclosedata := splice_cap_arms_match_of_page_traces (hG m le_rfl)
    (hG 0 (Nat.zero_le m)) hclose (hpages m le_rfl) (hpages 0 (Nat.zero_le m))
  obtain ⟨f, hf, hends, hzero, hstrips, haxis⟩ :=
    exists_untwisted_diagram_of_ordered_cyclic_cells hm hG hcap
      (fun k hk => (hadjdata k hk).1) (fun k hk => (hadjdata k hk).2)
      hadj hadjc hfar hclose hclosedata.1 hclosedata.2
  refine ⟨f, hf, hends, hzero, ?_, ?_⟩
  · intro i
    rw [hstrips i]
    simp_rw [iUnion_inter]
    apply iUnion_congr
    intro k
    apply iUnion_congr
    intro hk
    exact hpages k hk i
  · rw [haxis]
    simp_rw [iUnion_inter]
    apply iUnion_congr
    intro k
    apply iUnion_congr
    intro hk
    exact hcore k hk

end PageCellGluing

section CrossingChainDiagram

theorem inter_eq_of_subset_of_inter_eq {E : Type*} {C N A B : Set E}
    (hCN : C ⊆ N) (hN : N ∩ A = N ∩ B) : C ∩ A = C ∩ B := by
  have h := congrArg (fun S => C ∩ S) hN
  rwa [← inter_assoc, inter_eq_left.mpr hCN, ← inter_assoc, inter_eq_left.mpr hCN] at h

open Classical in
theorem CrossingCellChain.exists_untwisted_page_diagram
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {R Γ : Geometry.SimplicialComplex ℝ E} [Finite R.faces]
    {S₀ S₁ N X Y W₀ W₁ : Set E} {P : Fin 4 → Set E}
    (chain : CrossingCellChain R Γ S₀ S₁ N)
    (hΓR : Γ.faces ⊆ R.faces) (hΓint : Γ.space ⊆ interior R.space)
    (hNX : N ∩ S₀ = N ∩ frontier X) (hNY : N ∩ S₁ = N ∩ frontier Y)
    (hNW₀ : N ∩ S₀ = N ∩ W₀) (hNW₁ : N ∩ S₁ = N ∩ W₁)
    (hP₀ : P 0 = W₀ ∩ Y) (hP₂ : P 2 = W₀ \ interior Y)
    (hP₁ : P 1 = W₁ ∩ X) (hP₃ : P 3 = W₁ \ interior X)
    (hcross : ∀ x ∈ Γ.space, HasPLCrossingAt S₀ S₁ x)
    (hball₀ : ∀ x ∈ Γ.space, ∀ O ∈ 𝓝 x,
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (g : EuclideanSpace ℝ (Fin 2) → E),
        0 < r ∧ ContinuousOn g (Metric.ball c r) ∧ InjOn g (Metric.ball c r) ∧
          MapsTo g (Metric.ball c r) (S₀ ∩ O) ∧ g c = x)
    (hball₁ : ∀ x ∈ Γ.space, ∀ O ∈ 𝓝 x,
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (g : EuclideanSpace ℝ (Fin 2) → E),
        0 < r ∧ ContinuousOn g (Metric.ball c r) ∧ InjOn g (Metric.ball c r) ∧
          MapsTo g (Metric.ball c r) (S₁ ∩ O) ∧ g c = x)
    (hX : IsClosed X) (hY : IsClosed Y)
    (hregX : closure (interior X) = X) (hregY : closure (interior Y) = Y) :
    ∃ f : (ℝ × ℝ) × ℝ → E,
      IsCylindricalDiagram f spliceSquare (derivedNeighborhood R Γ).space ∧
      (∀ x ∈ spliceSquare, f (x, 0) = f (x, 1)) ∧
      (∀ i, f '' markedRibbon i = (derivedNeighborhood R Γ).space ∩ P i) ∧
      f '' markedAxis = Γ.space ∧
      f '' (markedRibbon 0 ∪ markedRibbon 2) =
        (derivedNeighborhood R Γ).space ∩ S₀ ∧
      f '' (markedRibbon 1 ∪ markedRibbon 3) =
        (derivedNeighborhood R Γ).space ∩ S₁ ∧
      (derivedNeighborhood R Γ).space ⊆ N ∧
      Γ.space ⊆ interior (derivedNeighborhood R Γ).space := by
  have hcenter (k : ℕ) : chain.cellMap k (0, 1 / 2) ∈ Γ.space := by
    rw [chain.centerValue]
    exact Γ.convexHull_subset_space (chain.faceMem k)
      ((chain.face k).centroid_mem_convexHull (Γ.nonempty_of_mem_faces (chain.faceMem k)))
  have hlocal (k : ℕ) : ∃ H : (ℝ × ℝ) × ℝ → E,
      IsPLHomeomorphOn H spliceCylinder (derivedNeighborhoodCell R (chain.face k)).space ∧
      (∀ t, H (0, t) = chain.cellMap k (0, t)) ∧
      (∀ T : Set ℝ, H '' (spliceSquare ×ˢ T) = chain.cellMap k '' (spliceSquare ×ˢ T)) ∧
      ∀ i, H '' markedRibbon i =
        (derivedNeighborhoodCell R (chain.face k)).space ∩ P i := by
    exact exists_marked_cell_page_alignment (chain.cellChart k)
      (chain.firstSheet k) (chain.secondSheet k)
      (inter_eq_of_subset_of_inter_eq (chain.cellInside k) hNX)
      (inter_eq_of_subset_of_inter_eq (chain.cellInside k) hNY)
      (chain.centerValue k ▸ chain.centerInterior k) (hcross _ (hcenter k))
      (hball₀ _ (hcenter k)) (hball₁ _ (hcenter k)) hX hY hregX hregY
      (chain.cellInside k) hNW₀ hNW₁ hP₀ hP₂ hP₁ hP₃
  choose H hH haxis hfaces hpages using hlocal
  have hcore (k : ℕ) : H k '' markedAxis =
      (derivedNeighborhoodCell R (chain.face k)).space ∩ Γ.space := by
    rw [← chain.coreTrace]
    apply image_congr
    rintro ⟨v, t⟩ ⟨hv, -⟩
    have hv0 : v = 0 := hv
    subst v
    exact haxis k t
  obtain ⟨f, hf, hends, -, hstrips, hcoref⟩ :=
    exists_untwisted_diagram_of_cyclic_page_cells chain.countGe
      (fun k _ => hH k)
      (fun k hk => (hfaces k {1}).trans
        ((chain.capMatch k hk).trans (hfaces (k + 1) {0}).symm))
      (fun k hk => (chain.adjacent k hk).trans (hfaces k {1}).symm)
      (chain.closing.trans (hfaces 0 {0}).symm) chain.farDisjoint
      ((hfaces chain.count {1}).trans (chain.capClose.trans (hfaces 0 {0}).symm))
      (fun k _ => hpages k) (fun k _ => hcore k)
  have hRN : (derivedNeighborhood R Γ).space ⊆ N := by
    rw [← chain.cellCover]
    exact iUnion₂_subset fun k _ => chain.cellInside k
  have hΓRN : Γ.space ⊆ interior (derivedNeighborhood R Γ).space := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    have h := derivedNeighborhood_mem_nhdsWithin hΓR hx
    rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp (hΓint hx))] at h
  have hW₀ : P 0 ∪ P 2 = W₀ := by
    rw [hP₀, hP₂]
    ext x
    simp only [mem_union, mem_inter_iff, mem_sdiff]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hx
      by_cases hxi : x ∈ interior Y
      · exact Or.inl ⟨hx, interior_subset hxi⟩
      · exact Or.inr ⟨hx, hxi⟩
  have hW₁ : P 1 ∪ P 3 = W₁ := by
    rw [hP₁, hP₃]
    ext x
    simp only [mem_union, mem_inter_iff, mem_sdiff]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hx
      by_cases hxi : x ∈ interior X
      · exact Or.inl ⟨hx, interior_subset hxi⟩
      · exact Or.inr ⟨hx, hxi⟩
  rw [chain.cellCover] at hf hcoref
  have hstrips' (i : Fin 4) : f '' markedRibbon i =
      (derivedNeighborhood R Γ).space ∩ P i := by
    simpa only [markedRibbon, chain.cellCover] using hstrips i
  refine ⟨f, hf, hends, hstrips', ?_, ?_, ?_, hRN, hΓRN⟩
  · exact hcoref.trans (inter_eq_right.mpr (hΓRN.trans interior_subset))
  · rw [image_union, hstrips' 0, hstrips' 2, ← inter_union_distrib_left, hW₀]
    exact (inter_eq_of_subset_of_inter_eq hRN hNW₀).symm
  · rw [image_union, hstrips' 1, hstrips' 3, ← inter_union_distrib_left, hW₁]
    exact (inter_eq_of_subset_of_inter_eq hRN hNW₁).symm

end CrossingChainDiagram

open Classical in
theorem exists_interior_crossing_circle_neighborhood
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K K₀ K₁ : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] [Finite K₀.faces] [Finite K₁.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hdim : Module.finrank ℝ E = 3)
    (hK₀ : IsCombinatorialManifoldWithBoundary 2 K₀)
    (hK₁ : IsCombinatorialManifoldWithBoundary 2 K₁)
    (hor₀ : IsOrientable 2 K₀) (hor₁ : IsOrientable 2 K₁)
    {X Y J U : Set E} (hX : IsClosed X) (hY : IsClosed Y)
    (hregX : closure (interior X) = X) (hregY : closure (interior Y) = Y)
    (hfrontX : U ∩ K₀.space = U ∩ frontier X)
    (hfrontY : U ∩ K₁.space = U ∩ frontier Y)
    (hJ : IsPLSphere 1 J) (hJ₀ : J ⊆ K₀.space) (hJ₁ : J ⊆ K₁.space)
    (hBd₀ : Disjoint J (boundaryComplex 2 K₀).space)
    (hBd₁ : Disjoint J (boundaryComplex 2 K₁).space)
    (hJK : J ⊆ interior K.space) (hU : IsOpen U) (hJU : J ⊆ U)
    (htrace : (K₀.space ∩ K₁.space) ∩ U ⊆ J)
    (hcross : ∀ x ∈ J, HasPLCrossingAt K₀.space K₁.space x) :
    ∃ (R : Geometry.SimplicialComplex ℝ E) (f : (ℝ × ℝ) × ℝ → E),
      IsSubdivision R K ∧ R.faces.Finite ∧
      (PiecewiseLinear.restrict R J).space = J ∧
      let C := (derivedNeighborhood R (PiecewiseLinear.restrict R J)).space
      IsCylindricalDiagram f spliceSquare C ∧
      (∀ x ∈ spliceSquare, f (x, 0) = f (x, 1)) ∧
      f '' markedAxis = J ∧
      f '' (markedRibbon 0 ∪ markedRibbon 2) = C ∩ frontier X ∧
      f '' (markedRibbon 1 ∪ markedRibbon 3) = C ∩ frontier Y ∧
      (∀ i, f '' markedRibbon i = C ∩
        ![frontier X ∩ Y, frontier Y ∩ X, frontier X \ interior Y, frontier Y \ interior X] i) ∧
      C ⊆ U ∧ J ⊆ interior C := by
  obtain ⟨N, W₀, W₁, P, hN, hJN, hNU, -, -, -, -, -, -, -, hNW₀, hNW₁,
      -, -, -, -, -, hP₀, hP₂, hP₁, hP₃, -⟩ :=
    exists_interior_crossing_circle_side_pages K₀ K₁ hK₀ hK₁ hor₀ hor₁ hX hY
      hregX hregY hfrontX hfrontY hJ hJ₀ hJ₁ hBd₀ hBd₁ hU hJU htrace hcross
  have hball₀ : ∀ x ∈ J, ∀ O ∈ 𝓝 x,
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (g : EuclideanSpace ℝ (Fin 2) → E),
        0 < r ∧ ContinuousOn g (Metric.ball c r) ∧ InjOn g (Metric.ball c r) ∧
          MapsTo g (Metric.ball c r) (K₀.space ∩ O) ∧ g c = x := by
    intro x hx O hO
    exact hK₀.exists_surface_ball_chart_of_notMem_boundaryComplex
      (hJ₀ hx) (fun hb => disjoint_left.mp hBd₀ hx hb) hO
  have hball₁ : ∀ x ∈ J, ∀ O ∈ 𝓝 x,
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (g : EuclideanSpace ℝ (Fin 2) → E),
        0 < r ∧ ContinuousOn g (Metric.ball c r) ∧ InjOn g (Metric.ball c r) ∧
          MapsTo g (Metric.ball c r) (K₁.space ∩ O) ∧ g c = x := by
    intro x hx O hO
    exact hK₁.exists_surface_ball_chart_of_notMem_boundaryComplex
      (hJ₁ hx) (fun hb => disjoint_left.mp hBd₁ hx hb) hO
  obtain ⟨R, hRK, hRfin, hJR, ⟨chain⟩⟩ :=
    exists_interior_crossing_cell_chain K hK hdim hJ (subset_inter hJ₀ hJ₁) hJK
      hcross hball₀ hball₁ hN hJN (fun _ hx => htrace ⟨hx.1, hNU hx.2⟩)
  let := hRfin.to_subtype
  have hΓint : (PiecewiseLinear.restrict R J).space ⊆ interior R.space := by
    rw [hJR, hRK.space_eq]
    exact hJK
  have hNX := inter_eq_of_subset_of_inter_eq hNU hfrontX
  have hNY := inter_eq_of_subset_of_inter_eq hNU hfrontY
  obtain ⟨f, hf, hends, hpages, haxis, hfirst, hsecond, hCN, hJint⟩ :=
    chain.exists_untwisted_page_diagram (restrict_faces_subset R J) hΓint
      hNX hNY hNW₀ hNW₁ hP₀ hP₂ hP₁ hP₃
      (fun x hx => hcross x (hJR.subset hx))
      (fun x hx => hball₀ x (hJR.subset hx))
      (fun x hx => hball₁ x (hJR.subset hx)) hX hY hregX hregY
  let C := (derivedNeighborhood R (PiecewiseLinear.restrict R J)).space
  have hCW₀ : C ∩ W₀ = C ∩ frontier X :=
    (inter_eq_of_subset_of_inter_eq hCN hNW₀).symm.trans (inter_eq_of_subset_of_inter_eq hCN hNX)
  have hCW₁ : C ∩ W₁ = C ∩ frontier Y :=
    (inter_eq_of_subset_of_inter_eq hCN hNW₁).symm.trans (inter_eq_of_subset_of_inter_eq hCN hNY)
  refine ⟨R, f, hRK, hRfin, hJR, hf, hends, haxis.trans hJR,
    hfirst.trans (inter_eq_of_subset_of_inter_eq hCN hNX),
    hsecond.trans (inter_eq_of_subset_of_inter_eq hCN hNY), ?_, hCN.trans hNU, hJR.symm.subset.trans hJint⟩
  intro i
  rw [hpages i]
  change C ∩ P i = C ∩
    ![frontier X ∩ Y, frontier Y ∩ X, frontier X \ interior Y, frontier Y \ interior X] i
  fin_cases i
  · change C ∩ P 0 = C ∩ (frontier X ∩ Y)
    rw [hP₀, ← inter_assoc, hCW₀, inter_assoc]
  · change C ∩ P 1 = C ∩ (frontier Y ∩ X)
    rw [hP₁, ← inter_assoc, hCW₁, inter_assoc]
  · change C ∩ P 2 = C ∩ (frontier X \ interior Y)
    rw [hP₂, ← inter_sdiff_assoc, hCW₀, inter_sdiff_assoc]
  · change C ∩ P 3 = C ∩ (frontier Y \ interior X)
    rw [hP₃, ← inter_sdiff_assoc, hCW₁, inter_sdiff_assoc]

end DifferentialGeometry.Topology.PiecewiseLinear
