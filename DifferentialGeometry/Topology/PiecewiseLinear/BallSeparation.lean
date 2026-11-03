module

public import DifferentialGeometry.Topology.BicollarLocalSide
public import DifferentialGeometry.Topology.ClosedBallImage
public import DifferentialGeometry.Topology.Connected.CompactRegion
public import DifferentialGeometry.Topology.PiecewiseLinear.BallComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.BallRegularClosed
public import DifferentialGeometry.Topology.PiecewiseLinear.BallUnionFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedronLocalConnectedness

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem IsPLBall.isConnected_compl_of_finrank {n : ℕ}
    (hn : 1 ≤ n) (hdim : Module.finrank ℝ E = n + 1) {B : Set E} (hB : IsPLBall (n + 1) B)
    (hBbi : IsBicollared (frontier B)) : IsConnected Bᶜ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hdim]; omega)
  have hSph : IsPLSphere (m + 1) (frontier B) := hB.isPLSphere_frontier_of_finrank hdim
  have hfrconn : IsConnected (frontier B) := hSph.isConnected
  have hfrcompact : IsCompact (frontier B) :=
    hB.isPolyhedron.isCompact.of_isClosed_subset isClosed_frontier
      hB.isPolyhedron.isClosed.frontier_subset
  have hint : (interior B).Nonempty := (hB.isConnected_interior_of_finrank hdim).nonempty
  have hcompl : Bᶜ.Nonempty :=
    DifferentialGeometry.Topology.compl_nonempty_of_isCompact hB.isPolyhedron.isCompact
  exact DifferentialGeometry.Topology.isConnected_compl_of_isBicollared_frontier
    hB.isPolyhedron.isClosed hfrcompact hfrconn hint hcompl hBbi

private theorem IsPLBall.subset_of_disjoint_interior_frontier_of_finrank {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) {A B : Set E} (hB : IsPLBall (n + 1) B)
    (hA : IsClosed A) (hfr : Disjoint (interior B) (frontier A))
    (hne : (interior B ∩ A).Nonempty) : B ⊆ A := by
  have hsub : interior B ⊆ A :=
    IsPreconnected.subset_of_disjoint_frontier
      (hB.isConnected_interior_of_finrank hdim).isPreconnected hne hfr
  rw [← hB.closure_interior_of_finrank hdim]
  exact closure_minimal hsub hA

private theorem frontier_union_subset_of_frontier_eq_union {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1)
    {P D Ea Eb Ya J : Set E} (hP : IsPLBall (n + 1) P) (hYa : IsPLBall (n + 1) Ya)
    (hPb : IsBicollared (frontier P))
    (hE : Ea ∪ Eb = frontier P) (hEab : Ea ∩ Eb = J) (hDP : D ∩ P = J)
    (hYaf : frontier Ya = D ∪ Ea) (hEbc : IsClosed Eb) (hDc : IsClosed D)
    (hPa : Disjoint (interior P) Ya) : frontier (P ∪ Ya) ⊆ D ∪ Eb := by
  have hPc : IsClosed P := hP.isPolyhedron.isClosed
  have hYac : IsClosed Ya := hYa.isPolyhedron.isClosed
  have hPreg : P ⊆ closure (interior P) := by
    rw [hP.closure_interior_of_finrank hdim]
  have hYareg : Ya ⊆ closure (interior Ya) := by
    rw [hYa.closure_interior_of_finrank hdim]
  have hSph : IsPLSphere n (frontier P) := hP.isPLSphere_frontier_of_finrank hdim
  let _ : LocallyConnectedSpace (frontier P) := IsPolyhedron.locallyConnectedSpace hSph.isPolyhedron
  have hEaP : Ea ⊆ P := fun z hz => hPc.frontier_subset (hE ▸ Or.inl hz)
  have hside : ∀ z ∈ Ea, z ∉ J → z ∈ interior (P ∪ Ya) := by
    intro z hz hzJ
    have hO : IsOpen (D ∪ Eb)ᶜ := (hDc.union hEbc).isOpen_compl
    have hzO : z ∈ (D ∪ Eb)ᶜ := by
      rintro (hzD | hzE)
      · exact hzJ (hDP ▸ ⟨hzD, hEaP hz⟩)
      · exact hzJ (hEab ▸ ⟨hz, hzE⟩)
    have hfr : (D ∪ Eb)ᶜ ∩ frontier P = (D ∪ Eb)ᶜ ∩ frontier Ya := by
      rw [← hE, hYaf]
      ext x
      simp only [mem_inter_iff, mem_compl_iff, mem_union]
      tauto
    exact DifferentialGeometry.Topology.mem_interior_union_of_inter_frontier_eq
      hPb hPc hYac hPreg hYareg hO hfr (hPa.mono_right interior_subset) hzO
      (hE ▸ Or.inl hz)
  intro z hz
  have hzU : z ∈ P ∪ Ya := (hPc.union hYac).frontier_subset hz
  have hzJ : ∀ w ∈ J, w ∈ D ∪ Eb := fun w hw => Or.inr (hEab ▸ hw).2
  have hEa : z ∈ Ea → z ∈ D ∪ Eb := by
    intro hzE
    by_cases hzJ' : z ∈ J
    · exact hzJ z hzJ'
    · exact absurd (hside z hzE hzJ') hz.2
  rcases hzU with hzP | hzY
  · have hzf : z ∈ frontier P := by
      refine ⟨subset_closure hzP, fun hzi => hz.2 ?_⟩
      exact interior_mono subset_union_left hzi
    rw [← hE] at hzf
    rcases hzf with h | h
    · exact hEa h
    · exact Or.inr h
  · have hzf : z ∈ frontier Ya := by
      refine ⟨subset_closure hzY, fun hzi => hz.2 ?_⟩
      exact interior_mono subset_union_right hzi
    rw [hYaf] at hzf
    rcases hzf with h | h
    · exact Or.inl h
    · exact hEa h

theorem isPLBall_union_eq_or_of_frontier_eq_union {n : ℕ} (hn : 2 ≤ n)
    (hdim : Module.finrank ℝ E = n)
    {P Y₁ Y₂ D E₁ E₂ J : Set E}
    (hP : IsPLBall n P) (hY₁ : IsPLBall n Y₁) (hY₂ : IsPLBall n Y₂)
    (hPb : IsBicollared (frontier P)) (hY₁b : IsBicollared (frontier Y₁))
    (hY₂b : IsBicollared (frontier Y₂))
    (hE : E₁ ∪ E₂ = frontier P) (hE₁₂ : E₁ ∩ E₂ = J) (hDP : D ∩ P = J)
    (hY₁f : frontier Y₁ = D ∪ E₁) (hY₂f : frontier Y₂ = D ∪ E₂)
    (hE₁c : IsClosed E₁) (hE₂c : IsClosed E₂) (hDc : IsClosed D)
    (hE₁J : (E₁ \ J).Nonempty) :
    (P ∪ Y₁ = Y₂ ∧ Disjoint (interior P) Y₁) ∨
      (P ∪ Y₂ = Y₁ ∧ Disjoint (interior P) Y₂) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hdim]; omega)
  have hPc : IsClosed P := hP.isPolyhedron.isClosed
  have hY₁c : IsClosed Y₁ := hY₁.isPolyhedron.isClosed
  have hY₂c : IsClosed Y₂ := hY₂.isPolyhedron.isClosed
  have hPreg : closure (interior P) = P := hP.closure_interior_of_finrank hdim
  have hPi : IsConnected (interior P) := hP.isConnected_interior_of_finrank hdim
  have hE₁P : E₁ ⊆ P := fun z hz => hPc.frontier_subset (hE ▸ Or.inl hz)
  have hJD : J ⊆ D := fun z hz => (hDP ▸ hz : z ∈ D ∩ P).1
  have hdz : ∀ Ei : Set E, Ei ⊆ frontier P → Disjoint (interior P) (D ∪ Ei) := by
    intro Ei hEi
    refine Set.disjoint_left.mpr fun z hzi hz => ?_
    rcases hz with hzD | hzE
    · have hzJ : z ∈ J := hDP ▸ ⟨hzD, interior_subset hzi⟩
      have hzfr : z ∈ frontier P := hE ▸ Or.inl (hE₁₂ ▸ hzJ : z ∈ E₁ ∩ E₂).1
      exact hzfr.2 hzi
    · exact (hEi hzE).2 hzi
  have hcase : ∀ Yi : Set E, IsClosed Yi → ∀ Ei : Set E, Ei ⊆ frontier P →
      frontier Yi = D ∪ Ei → interior P ⊆ Yi ∨ Disjoint (interior P) Yi := by
    intro Yi hYi Ei hEi hYif
    rcases subset_interior_or_subset_compl_of_disjoint_frontier hYi hPi.isPreconnected
      (hYif ▸ hdz Ei hEi) with h | h
    · exact Or.inl (h.trans interior_subset)
    · exact Or.inr (Set.disjoint_left.mpr fun z hz hzY => h hz hzY)
  have hfill : ∀ (Ea Eb Ya Yb : Set E), IsPLBall (m + 1) Ya → IsPLBall (m + 1) Yb →
      IsBicollared (frontier Yb) →
      Ea ∪ Eb = frontier P → Ea ∩ Eb = J → frontier Ya = D ∪ Ea →
      frontier Yb = D ∪ Eb → IsClosed Eb → Disjoint (interior P) Ya →
      P ∪ Ya ⊆ Yb ∧ (interior P ⊆ Yb → Yb ⊆ P ∪ Ya) := by
    intro Ea Eb Ya Yb hYa hYb hYbb hEab hEabJ hYaf hYbf hEbc hPa
    have hfr := frontier_union_subset_of_frontier_eq_union hdim hP hYa hPb hEab hEabJ
      hDP hYaf hEbc hDc hPa
    have hYbcomp : IsConnected Ybᶜ := hYb.isConnected_compl_of_finrank (by omega) hdim hYbb
    refine ⟨?_, ?_⟩
    · have hfrYb : frontier Yb ⊆ Yb := hYb.isPolyhedron.isClosed.frontier_subset
      exact DifferentialGeometry.Topology.subset_of_isCompact_of_frontier_subset_of_isPreconnected_compl
        (hP.isPolyhedron.isCompact.union hYa.isPolyhedron.isCompact)
        hYb.isPolyhedron.isCompact hYbcomp.isPreconnected
        ((hfr.trans hYbf.symm.subset).trans hfrYb)
    · intro hPYb
      have hAc : IsClosed (P ∪ Ya) := hPc.union hYa.isPolyhedron.isClosed
      have hfr' : Disjoint (interior Yb) (frontier (P ∪ Ya)) :=
        disjoint_interior_frontier.mono_right (hfr.trans hYbf.symm.subset)
      have hne : (interior Yb ∩ (P ∪ Ya)).Nonempty := by
        obtain ⟨z, hz⟩ := hPi.nonempty
        exact ⟨z, interior_maximal hPYb isOpen_interior hz, Or.inl (interior_subset hz)⟩
      exact hYb.subset_of_disjoint_interior_frontier_of_finrank hdim hAc hfr' hne
  have hE₁fr : E₁ ⊆ frontier P := hE ▸ subset_union_left
  have hE₂fr : E₂ ⊆ frontier P := hE ▸ subset_union_right
  rcases hcase Y₁ hY₁c E₁ hE₁fr hY₁f with h1 | h1 <;>
  rcases hcase Y₂ hY₂c E₂ hE₂fr hY₂f with h2 | h2
  · exfalso
    have hPY₁ : P ⊆ Y₁ := hPreg ▸ closure_minimal h1 hY₁c
    have hPY₂ : P ⊆ Y₂ := hPreg ▸ closure_minimal h2 hY₂c
    have hin : ∀ (Ea Eb Ya : Set E), frontier Ya = D ∪ Ea → P ⊆ Ya → Ea ∩ Eb = J →
        Eb ⊆ frontier P → ∀ z ∈ Eb, z ∉ J → z ∈ interior Ya := by
      intro Ea Eb Ya hYaf hPYa hEabJ hEb z hz hzJ
      have hzP : z ∈ P := hPc.frontier_subset (hEb hz)
      refine (mem_interior_iff_notMem_frontier (hPYa hzP)).mpr ?_
      rw [hYaf]
      rintro (hzD | hzE)
      · exact hzJ (hDP ▸ ⟨hzD, hzP⟩)
      · exact hzJ (hEabJ ▸ ⟨hzE, hz⟩)
    have h21 := hin E₁ E₂ Y₁ hY₁f hPY₁ hE₁₂ hE₂fr
    have h12 := hin E₂ E₁ Y₂ hY₂f hPY₂ (by rw [inter_comm]; exact hE₁₂) hE₁fr
    have hfrD : frontier (Y₁ ∪ Y₂) ⊆ D := by
      intro z hz
      have hzU : z ∈ Y₁ ∪ Y₂ := (hY₁c.union hY₂c).frontier_subset hz
      have hnot1 : z ∉ interior Y₁ := fun h => hz.2 (interior_mono subset_union_left h)
      have hnot2 : z ∉ interior Y₂ := fun h => hz.2 (interior_mono subset_union_right h)
      rcases hzU with hzY | hzY
      · have hzf : z ∈ D ∪ E₁ := hY₁f ▸ ⟨subset_closure hzY, hnot1⟩
        rcases hzf with hzD | hzE
        · exact hzD
        · by_cases hzJ : z ∈ J
          · exact hJD hzJ
          · exact absurd (h12 z hzE hzJ) hnot2
      · have hzf : z ∈ D ∪ E₂ := hY₂f ▸ ⟨subset_closure hzY, hnot2⟩
        rcases hzf with hzD | hzE
        · exact hzD
        · by_cases hzJ : z ∈ J
          · exact hJD hzJ
          · exact absurd (h21 z hzE hzJ) hnot1
    have hcomp : IsCompact (Y₁ ∪ Y₂) :=
      hY₁.isPolyhedron.isCompact.union hY₂.isPolyhedron.isCompact
    have hDY₁ : D ⊆ Y₁ := fun w hw => hY₁c.frontier_subset (hY₁f ▸ Or.inl hw)
    have hDY₂ : D ⊆ Y₂ := fun w hw => hY₂c.frontier_subset (hY₂f ▸ Or.inl hw)
    have hs1 := DifferentialGeometry.Topology.subset_of_isCompact_of_frontier_subset_of_isPreconnected_compl
      hcomp hY₁.isPolyhedron.isCompact
      (hY₁.isConnected_compl_of_finrank (by omega) hdim hY₁b).isPreconnected (hfrD.trans hDY₁)
    have hs2 := DifferentialGeometry.Topology.subset_of_isCompact_of_frontier_subset_of_isPreconnected_compl
      hcomp hY₂.isPolyhedron.isCompact
      (hY₂.isConnected_compl_of_finrank (by omega) hdim hY₂b).isPreconnected (hfrD.trans hDY₂)
    have heq : Y₁ = Y₂ :=
      subset_antisymm (subset_union_left.trans hs2) (subset_union_right.trans hs1)
    obtain ⟨e, heE, heJ⟩ := hE₁J
    have he : e ∈ D ∪ E₂ := by
      rw [← hY₂f, ← heq, hY₁f]
      exact Or.inr heE
    rcases he with heD | heE2
    · exact heJ (hDP ▸ ⟨heD, hE₁P heE⟩)
    · exact heJ (hE₁₂ ▸ ⟨heE, heE2⟩)
  · exact Or.inr ⟨subset_antisymm
      (hfill E₂ E₁ Y₂ Y₁ hY₂ hY₁ hY₁b (by rw [union_comm]; exact hE) (by rw [inter_comm]; exact hE₁₂)
        hY₂f hY₁f hE₁c h2).1
      ((hfill E₂ E₁ Y₂ Y₁ hY₂ hY₁ hY₁b (by rw [union_comm]; exact hE)
        (by rw [inter_comm]; exact hE₁₂) hY₂f hY₁f hE₁c h2).2 h1), h2⟩
  · exact Or.inl ⟨subset_antisymm
      (hfill E₁ E₂ Y₁ Y₂ hY₁ hY₂ hY₂b hE hE₁₂ hY₁f hY₂f hE₂c h1).1
      ((hfill E₁ E₂ Y₁ Y₂ hY₁ hY₂ hY₂b hE hE₁₂ hY₁f hY₂f hE₂c h1).2 h2), h1⟩
  · exfalso
    obtain ⟨z, hz⟩ := hPi.nonempty
    have hsub := (hfill E₁ E₂ Y₁ Y₂ hY₁ hY₂ hY₂b hE hE₁₂ hY₁f hY₂f hE₂c h1).1
    exact Set.disjoint_left.mp h2 hz (hsub (Or.inl (interior_subset hz)))

end DifferentialGeometry.Topology.PiecewiseLinear
