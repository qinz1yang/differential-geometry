module

public import DifferentialGeometry.Topology.PiecewiseLinear.AnnulusCarrierRims
public import DifferentialGeometry.Topology.PiecewiseLinear.ContactSupport
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskFillingForeignSupport
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskTraceDeletion
public import DifferentialGeometry.Topology.PiecewiseLinear.InteriorDiskRemoval
public import DifferentialGeometry.Topology.PiecewiseLinear.InteriorInnermostDisk

public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.exists_annular_disk_of_disk_in_solid_torus {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B A A₀ A₁ D J T : Set M} (hS : IsPLCellOn 3 S B)
    (hA : IsAnnulusOn A A₀ A₁) (hAB : A ⊆ B) (hAT : A ⊆ T)
    (hJ : IsPolyhedralSphere (n := 3) 1 J) (hJA : J ⊆ A)
    (hends : Disjoint J (A₀ ∪ A₁)) (hT : IsTopologicalSolidTorus T)
    (hcarry : DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto A₀ T) (hD : IsPLCellOn 2 D J) (hDT : D ⊆ T) :
    ∃ F : Set M, IsPLCellOn 2 F J ∧ F ⊆ A := by
  rcases hS.exists_disk_in_annulus_or_separating_ends hA hAB hJ hJA hends with h | h
  · exact h
  · obtain ⟨D₀, D₁, hcover, hmeet, hD₀, -, h₀, h₁⟩ := h
    have hD₁ : Disjoint D₀ A₁ := by
      refine disjoint_left.mpr fun x hxD hx₁ => ?_
      exact disjoint_left.mp hends (hmeet.subset ⟨hxD, h₁ hx₁⟩) (Or.inr hx₁)
    have hgen := hS.carriesFundamentalGroupOnto_boundary_of_annulus_end hD₀ hA hAB
      (hcover ▸ subset_union_left) hJA h₀ (hends.mono_right subset_union_left).symm
      hD₁ hAT hcarry
    have hne : J.Nonempty := by
      obtain ⟨P, hP⟩ := hJ
      exact P.piece.bijOn.image_eq ▸ hP.nonempty.image P.piece.map
    exact (hT.not_carriesFundamentalGroupOnto_of_subset_isPLCellOn hD hDT hne
      hD.boundary_subset hgen).elim

theorem IsPLHomeomorphInto.exists_interior_filling_of_annular_disk {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKP : K.space ⊆ P)
    (hT : IsTopologicalSolidTorus K.space) {S B A A₀ A₁ D J : Set M}
    (hS : IsPLCellOn 3 S B) (hA : IsAnnulusOn A A₀ A₁) (hAB : A ⊆ B)
    (hAT : A ⊆ interior (u '' K.space)) (hJ : IsPolyhedralSphere (n := 3) 1 J)
    (hJA : J ⊆ A) (hends : Disjoint J (A₀ ∪ A₁))
    (hcarry : DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto A₀ (u '' K.space))
    (hD : IsPLCellOn 2 D J) (hDT : D ⊆ interior (u '' K.space)) (htrace : D ∩ B = J) :
    ∃ F C : Set M, IsPLCellOn 2 F J ∧ F ⊆ A ∧ IsPLCellOn 3 C (D ∪ F) ∧
      C ⊆ interior (u '' K.space) ∧ D ∩ F = J := by
  have hT' := hT.image_of_continuousOn_injOn (hu.continuousOn.mono hKP)
    (hu.injOn.mono hKP)
  obtain ⟨F, hF, hFA⟩ := hS.exists_annular_disk_of_disk_in_solid_torus hA hAB
    (hAT.trans interior_subset) hJ hJA hends hT' hcarry hD (hDT.trans interior_subset)
  have hDF : D ∩ F = J := by
    apply Subset.antisymm
    · exact fun x hx => htrace.subset ⟨hx.1, hAB (hFA hx.2)⟩
    · exact subset_inter hD.boundary_subset hF.boundary_subset
  obtain ⟨C, hC, hCT⟩ := hu.exists_filling_of_disk_pair_in_torus K hK hKP hT hD hF
    (hDT.trans interior_subset) ((hFA.trans hAT).trans interior_subset) hDF
  exact ⟨F, C, hF, hFA, hC,
    hC.subset_interior_of_boundary_subset hCT (union_subset hDT (hFA.trans hAT)), hDF⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.exists_strict_trace_subfamily_retaining_carrier {M ι : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Finite ι]
    {S B D T : Set M} {J : ι → Set M} (hS : IsPLCellOn 3 S B)
    (hT : IsTopologicalSolidTorus T) (i k : ι) (hD : IsPLCellOn 2 D (J i))
    (hDB : D ⊆ B) (hDT : D ⊆ T) (hJ : ∀ j, IsConnected (J j))
    (hJB : ∀ j, J j ⊆ B) (hclosed : ∀ j, IsClosed (J j))
    (hdis : Pairwise fun j l => Disjoint (J j) (J l))
    (hcarry : DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto (J k) T) :
    ∃ I : Set ι, k ∈ I ∧ Nat.card I < Nat.card ι ∧
      ((⋃ j, J j) \ D) = ⋃ j : I, J j.1 ∧
      (∀ j : I, Disjoint D (J j.1)) ∧ IsClosed ((⋃ j, J j) \ D) ∧
      ∀ j, DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto (J j) T → j ∈ I := by
  obtain ⟨I, hcard, htrace, hsep, hclose⟩ :=
    hS.exists_strict_trace_subfamily_after_disk i hD hDB hJ hJB hclosed hdis
  have hkeep (j : ι) (hj : DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto (J j) T) : j ∈ I := by
    have hnot : ¬ J j ⊆ D := fun hsub =>
      hT.not_carriesFundamentalGroupOnto_of_subset_isPLCellOn hD hDT
        (hJ j).nonempty hsub hj
    obtain ⟨x, hxj, hxD⟩ := not_subset.mp hnot
    obtain ⟨l, hxl⟩ := mem_iUnion.mp
      (htrace.subset ⟨mem_iUnion.mpr ⟨j, hxj⟩, hxD⟩)
    have hlj : l.1 = j := by
      by_contra hne
      exact disjoint_left.mp (hdis hne) hxl hxj
    exact hlj ▸ l.2
  exact ⟨I, hkeep k hcarry, hcard, htrace, hsep, hclose, hkeep⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.disjoint_closure_sdiff_of_annular_contact {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B A A₀ A₁ C : Set M} (hS : IsPLCellOn 3 S B) (hA : IsAnnulusOn A A₀ A₁)
    (hAB : A ⊆ B) (hcontact : C ∩ B ⊆ A) (hends : Disjoint C (A₀ ∪ A₁)) :
    Disjoint C (closure (B \ A)) := by
  obtain ⟨_hchart⟩ := hS.nonempty_chartedSpace_boundary
  let A' := (Subtype.val : B → M) ⁻¹' A
  have hB : IsClosed B := hS.boundary_eq_frontier ▸ isClosed_frontier
  have himage : (Subtype.val : B → M) '' A'ᶜ = B \ A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hxB, hxA⟩
      exact ⟨⟨x, hxB⟩, hxA, rfl⟩
  have hfront := (hA.preimage_subtype hAB).frontier_eq_ends
  refine disjoint_left.mpr fun x hxC hx => ?_
  have hx' : x ∈ (Subtype.val : B → M) '' closure A'ᶜ := by
    rw [← hB.isClosedEmbedding_subtypeVal.closure_image_eq, himage]
    exact hx
  obtain ⟨y, hy, rfl⟩ := hx'
  have hyfront : y ∈ frontier A' := by
    refine ⟨subset_closure (hcontact ⟨hxC, y.2⟩), ?_⟩
    simpa only [closure_compl, mem_compl_iff] using hy
  exact disjoint_left.mp hends hxC (hfront.subset hyfront)

theorem IsPLHomeomorphInto.exists_innermost_disk_cancellation_retaining_carrier
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Finite ι]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) (hP : IsPLBall 3 P)
    (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite L.faces]
    (hL : IsCombinatorialManifoldWithBoundary 3 L) (hLP : L.space ⊆ P)
    (hT : IsTopologicalSolidTorus L.space)
    {A Ab B Bb Aa Aa₀ Aa₁ Ba Ba₀ Ba₁ : Set M} {J : ι → Set M}
    (hA : IsPLCellOn 3 A Ab) (hAP : A ⊆ u '' P) (hB : IsPLCellOn 3 B Bb)
    (hAa : IsAnnulusOn Aa Aa₀ Aa₁) (hAaB : Aa ⊆ Ab)
    (hAaT : Aa ⊆ interior (u '' L.space))
    (hBa : IsAnnulusOn Ba Ba₀ Ba₁) (hBaB : Ba ⊆ Bb)
    (hBaT : Ba ⊆ interior (u '' L.space))
    (hJ : ∀ j, IsPolyhedralSphere (n := 3) 1 (J j))
    (hJA : ∀ j, J j ⊆ Aa) (hJB : ∀ j, J j ⊆ Ba)
    (hendsA : ∀ j, Disjoint (J j) (Aa₀ ∪ Aa₁))
    (hendsB : ∀ j, Disjoint (J j) (Ba₀ ∪ Ba₁))
    (hdis : Pairwise fun j k => Disjoint (J j) (J k)) (htrace : Ab ∩ Bb = ⋃ j, J j)
    (k : ι) (hcarry : DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto (J k) (u '' L.space))
    (hdisk : ∃ (i : ι) (D : Set M), IsPLCellOn 2 D (J i) ∧ D ⊆ Ba) :
    ∃ I : Set ι, k ∈ I ∧ Nat.card I < Nat.card ι ∧
      (∀ j, DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto (J j) (u '' L.space) → j ∈ I) ∧
      ∃ (C K : Set M) (ψ : M ≃ₜ M), IsCompact C ∧ C ⊆ interior (u '' L.space) ∧
        C ∩ Bb ⊆ Ba ∧ IsCompact K ∧ K ⊆ interior (u '' L.space) ∧ EqOn ψ id Kᶜ ∧
        IsPLOn 3 3 ψ (interior (u '' P)) ∧ Disjoint K (Aa₀ ∪ Aa₁) ∧
        Disjoint K (Ba₀ ∪ Ba₁) ∧ Disjoint K (closure (Bb \ Ba)) ∧
        (∀ j : I, Disjoint K (J j.1)) ∧
        (∀ j : I, ∀ x ∈ J j.1, ψ =ᶠ[𝓝 x] id) ∧ Ab ∩ ψ '' Bb = ⋃ j : I, J j.1 := by
  have hT' := hT.image_of_continuousOn_injOn (hu.continuousOn.mono hLP)
    (hu.injOn.mono hLP)
  have hconn (j : ι) : IsConnected (J j) := by
    obtain ⟨Q, hQ⟩ := hJ j
    exact Q.piece.bijOn.image_eq ▸ hQ.isConnected.image _ Q.piece.continuousOn
  have hclosed (j : ι) : IsClosed (J j) := by
    obtain ⟨Q, -⟩ := hJ j
    exact Q.piece.isCompact.isClosed
  have hgen := hAa.carriesFundamentalGroupOnto_first_of_subset
    (hAaT.trans interior_subset) (hJA k) (hconn k).nonempty hcarry
  obtain ⟨i, D, hD, hDBa, -, hDj⟩ := hB.exists_innermost_boundary_disk_subset hBaB hJ
    (fun j => (hJB j).trans hBaB) hdis hdisk
  have hDtrace : D ∩ Ab = J i := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨j, hxj⟩ := mem_iUnion.mp (htrace.subset ⟨hx.2, hBaB (hDBa hx.1)⟩)
      by_cases hji : j = i
      · exact hji ▸ hxj
      · exact (disjoint_left.mp (hDj j hji) hx.1 hxj).elim
    · exact subset_inter hD.boundary_subset ((hJA i).trans hAaB)
  obtain ⟨F, C, hF, hFA, hC, hCT, -⟩ := hu.exists_interior_filling_of_annular_disk
    L hL hLP hT hA hAa hAaB hAaT (hJ i) (hJA i) (hendsA i) hgen hD
    (hDBa.trans hBaT) hDtrace
  have hFAb := hFA.trans hAaB
  have hnot : ¬ J k ⊆ C := fun hsub =>
    hT'.not_carriesFundamentalGroupOnto_of_subset_isPLCellOn hC (hCT.trans interior_subset)
      (hconn k).nonempty hsub hcarry
  obtain ⟨z, hzJ, hzC⟩ := not_subset.mp hnot
  have hfrontA : frontier C ∩ Ab ⊆ F := by
    rw [← hC.boundary_eq_frontier]
    rintro x ⟨hxD | hxF, hxA⟩
    · exact hF.boundary_subset (hDtrace.subset ⟨hxD, hxA⟩)
    · exact hxF
  have hmeet := hA.inter_eq_disk_of_frontier_inter_subset hF hFAb
    (subset_union_right.trans hC.boundary_subset) hfrontA ⟨z, hAaB (hJA k hzJ), hzC⟩
  have hFrim := hA.disjoint_annulus_ends_of_disk_subset hAa hAaB hF hFA (hendsA i)
  have hDrim := hB.disjoint_annulus_ends_of_disk_subset hBa hBaB hD hDBa (hendsB i)
  have hBrim : Disjoint (D ∪ F) (Ba₀ ∪ Ba₁) := by
    refine disjoint_left.mpr ?_
    rintro x (hxD | hxF) hxrim
    · exact disjoint_left.mp hDrim hxD hxrim
    · have hxB := hBaB ((union_subset hBa.first_subset hBa.second_subset) hxrim)
      obtain ⟨j, hxj⟩ := mem_iUnion.mp (htrace.subset ⟨hFAb hxF, hxB⟩)
      exact disjoint_left.mp (hendsB j) hxj hxrim
  have hCBends := hBa.disjoint_ends_of_cell_in_solid_torus (hBaT.trans interior_subset)
    (hJB k) (hconn k).nonempty hcarry hT' hC (hCT.trans interior_subset) hBrim
  have hfrontB : frontier C ∩ Bb ⊆ Ba := by
    rw [← hC.boundary_eq_frontier]
    rintro x ⟨hxD | hxF, hxB⟩
    · exact hDBa hxD
    · obtain ⟨j, hxj⟩ := mem_iUnion.mp (htrace.subset ⟨hFAb hxF, hxB⟩)
      exact hJB j hxj
  have hCB := hB.inter_subset_annulus_of_frontier_inter_subset hBa hBaB
    hC.isCompact.isClosed hfrontB hCBends
  have hCoutside := hB.disjoint_closure_sdiff_of_annular_contact hBa hBaB hCB hCBends
  obtain ⟨I, hkI, hcard, hsubtrace, -, hclose, hkeep⟩ :=
    hA.exists_strict_trace_subfamily_retaining_carrier hT' i k hF hFAb
      ((hFA.trans hAaT).trans interior_subset) hconn (fun j => (hJA j).trans hAaB)
      hclosed hdis hcarry
  have hR : (Ab \ C) ∩ Bb = (⋃ j, J j) \ F := by
    rw [← htrace, ← hmeet]
    ext x
    simp only [mem_inter_iff, mem_sdiff]
    tauto
  let Ω := interior (u '' L.space) \
    (((Aa₀ ∪ Aa₁) ∪ (Ba₀ ∪ Ba₁)) ∪ closure (Bb \ Ba))
  have hΩ : IsOpen Ω := isOpen_interior.sdiff
    (((hAa.ends_isCompact.1.union hAa.ends_isCompact.2).union
      (hBa.ends_isCompact.1.union hBa.ends_isCompact.2)).isClosed.union isClosed_closure)
  have hCΩ : C ⊆ Ω := by
    intro x hx
    refine ⟨hCT hx, ?_⟩
    rintro ((hxa | hxb) | hxout)
    · have hxA := hAaB ((union_subset hAa.first_subset hAa.second_subset) hxa)
      exact disjoint_left.mp hFrim (hmeet.subset ⟨hxA, hx⟩) hxa
    · exact disjoint_left.mp hCBends hx hxb
    · exact disjoint_left.mp hCoutside hx hxout
  obtain ⟨K, ψ, hK, hKΩ, hfix, hψ, hKrest, hnear, hcancel⟩ :=
    hu.exists_relative_second_disk_cancellation hP hA hAP hB hC hD hF hmeet hDtrace
      (hDBa.trans hBaB) (hR ▸ hclose) hΩ hCΩ
      (sdiff_subset.trans (interior_mono (image_mono hLP)))
  rw [hR, hsubtrace] at hKrest hnear hcancel
  refine ⟨I, hkI, hcard, hkeep, C, K, ψ, hC.isCompact, hCT, hCB, hK,
    hKΩ.trans sdiff_subset, hfix, hψ, ?_, ?_, ?_, ?_, ?_, hcancel⟩
  · exact disjoint_left.mpr fun x hx hxR => (hKΩ hx).2 (Or.inl (Or.inl hxR))
  · exact disjoint_left.mpr fun x hx hxR => (hKΩ hx).2 (Or.inl (Or.inr hxR))
  · exact disjoint_left.mpr fun x hx hxR => (hKΩ hx).2 (Or.inr hxR)
  · exact fun j => hKrest.mono_right (subset_iUnion (fun l : I => J l.1) j)
  · exact fun j x hx => hnear x (mem_iUnion.mpr ⟨j, hx⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
