/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.ArcPatternEnds
public import DifferentialGeometry.Topology.PiecewiseLinear.ArcPatternStripCollar
public import DifferentialGeometry.Topology.PiecewiseLinear.BridgeDiskLocalChartsComparison
public import DifferentialGeometry.Topology.PiecewiseLinear.StandardBoxBridgeDisk
public import DifferentialGeometry.Topology.PiecewiseLinear.PLDiskChartTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.CollarNeighborhood

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section BoundaryDiskCollarExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_collar_eqOn_boundary_disk
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hB : IsPLSphere 2 (boundaryComplex 3 K).space)
    {P W : Set E} (hP : IsPLBall 2 P) {a b : ℝ} (hab : a < b)
    {ρ : E × ℝ → E} (hρ : IsPLHomeomorphOn ρ (P ×ˢ Icc a b) W)
    (hWK : W ⊆ K.space) (hbottom : ∀ x ∈ P, ρ (x, a) = x)
    (hWB : W ∩ (boundaryComplex 3 K).space = P) :
    ∃ (W' : Set E) (σ : E × ℝ → E),
      IsPolyhedron W' ∧ W' ⊆ K.space ∧
      W' ∈ 𝓝ˢ[K.space] (boundaryComplex 3 K).space ∧
      IsPLHomeomorphOn σ ((boundaryComplex 3 K).space ×ˢ Icc a b) W' ∧
      EqOn σ ρ (P ×ˢ Icc a b) ∧
      (∀ x ∈ (boundaryComplex 3 K).space, σ (x, a) = x) ∧
      W' ∩ (boundaryComplex 3 K).space = (boundaryComplex 3 K).space ∧
      MapsTo σ ((boundaryComplex 3 K).space ×ˢ Ioc a b)
        (K.space \ (boundaryComplex 3 K).space) := by
  classical
  let B := (boundaryComplex 3 K).space
  have hPB : P ⊆ B := hWB.symm.subset.trans inter_subset_right
  have hW : IsPLBall 3 W :=
    (isPLBall_three_prod hP (isPLBall_Icc hab)).of_isPLHomeomorphOn hρ
  obtain ⟨D, hDfin, hDspace⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite D.faces := hDfin.to_subtype
  have hD : IsPLBall 2 D.space := hDspace.symm ▸ hP
  let Q := closure (B \ P)
  have hQ : IsPLBall 2 Q := hB.isPLBall_closure_sdiff hP hPB
  have hQB : Q ⊆ B := closure_minimal sdiff_subset hB.isPolyhedron.isClosed
  obtain ⟨J, hJfin, hJspace⟩ := hQ.isPolyhedron.exists_simplicialComplex
  let _ : Finite J.faces := hJfin.to_subtype
  have hJ : IsPLBall 2 J.space := hJspace.symm ▸ hQ
  have hJB : J.space ⊆ B := hJspace.subset.trans hQB
  have hmeet : J.space ∩ P = (boundaryComplex 2 J).space := by
    obtain ⟨q, hq⟩ := hQ
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex J (hJspace.symm ▸ hq),
      simplexBoundary_stdVertices_space, hJspace]
    exact (hB.image_stdSimplexBoundary_complement hP hPB hq).symm
  have hsideD : J.space ∩ P ⊆ (boundaryComplex 2 D).space := by
    obtain ⟨p, hp⟩ := hP
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex D (hDspace.symm ▸ hp),
      simplexBoundary_stdVertices_space, hJspace, inter_comm]
    exact (hB.inter_closure_sdiff_eq_image_stdSimplexBoundary hp hPB).subset
  have hcover : P ∪ J.space = B := by
    apply Subset.antisymm (union_subset hPB hJB)
    intro x hx
    by_cases hxP : x ∈ P
    · exact Or.inl hxP
    · exact Or.inr (hJspace.symm.subset (subset_closure ⟨hx, hxP⟩))
  obtain ⟨L, hLfin, hLspace⟩ := hW.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  have hL : IsPLBall 3 L.space := hLspace.symm ▸ hW
  have hLK : L.space ⊆ K.space := hLspace.subset.trans hWK
  have hρL : IsPLHomeomorphOn ρ (D.space ×ˢ Icc a b) L.space := by
    rw [hDspace, hLspace]
    exact hρ
  obtain ⟨R, hRfin, hR, hRspace⟩ :=
    hK.exists_isCombinatorialManifoldWithBoundary_closure_sdiff hW hWK (hWB.symm ▸ hP)
  let _ : Finite R.faces := hRfin.to_subtype
  have hRspaceL : R.space = closure (K.space \ L.space) := by rwa [hLspace]
  have hRK : R.space ⊆ K.space := by
    rw [hRspace]
    exact closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  have hWR : W ∩ R.space ⊆ (boundaryComplex 3 R).space := by
    rw [← hLspace]
    exact inter_space_complement_subset_boundaryComplex K L R hK
      hL.isCombinatorialManifoldWithBoundary hLK hR hRspaceL
  have hBR : B ∩ R.space ⊆ (boundaryComplex 3 R).space := by
    rw [inter_comm]
    exact inter_boundaryComplex_space_subset_of_subset K R hK hR hRK
  have hboundaryR := boundaryComplex_space_of_closure_sdiff K L R hK
    hL.isCombinatorialManifoldWithBoundary hLK hR hRspaceL
  have hbase : J.space ⊆ (boundaryComplex 3 R).space := by
    rw [hboundaryR]
    apply Subset.trans _ subset_union_left
    rw [hJspace]
    apply closure_mono
    rintro x ⟨hxB, hxP⟩
    exact ⟨hxB, fun hxL => hxP (hWB.subset ⟨hLspace.subset hxL, hxB⟩)⟩
  have hside : ρ '' ((J.space ∩ P) ×ˢ Icc a b) ⊆ (boundaryComplex 3 L).space :=
    image_prism_side_subset_boundaryComplex D L hD hab hρL hsideD
  have hpositive : ρ '' ((J.space ∩ P) ×ˢ Ioc a b) ⊆
      (boundaryComplex 3 L).space \ B := by
    rintro x ⟨z, hz, rfl⟩
    refine ⟨hside ⟨z, ⟨hz.1, Ioc_subset_Icc_self hz.2⟩, rfl⟩, ?_⟩
    intro hzB
    have hzρ := hρ.bijOn.mapsTo ⟨hz.1.2, Ioc_subset_Icc_self hz.2⟩
    have hzP := hWB.subset ⟨hzρ, hzB⟩
    have heq := hρ.bijOn.injOn ⟨hz.1.2, Ioc_subset_Icc_self hz.2⟩
      ⟨hzP, le_rfl, hab.le⟩ (hbottom (ρ z) hzP).symm
    exact hz.2.1.ne' (congrArg Prod.snd heq)
  have hclosure : closure (ρ '' ((J.space ∩ P) ×ˢ Ioc a b)) =
      ρ '' ((J.space ∩ P) ×ˢ Icc a b) := by
    rw [← hρ.image_closure (hP.isPolyhedron.isCompact.prod isCompact_Icc)
      (prod_mono inter_subset_right Ioc_subset_Icc_self), closure_prod_eq,
      ((isPolyhedron_space J).isClosed.inter hP.isPolyhedron.isClosed).closure_eq,
      closure_Ioc hab.ne]
  have hsideR : ρ '' ((J.space ∩ P) ×ˢ Icc a b) ⊆ (boundaryComplex 3 R).space := by
    rw [hboundaryR, ← hclosure]
    exact (closure_mono hpositive).trans subset_union_right
  obtain ⟨C, σ, -, hC, hCR, -, hσ, hσρ, hσbottom, hσB, hσpositive, -⟩ :=
    exists_collar_extension_of_boundary J R hJ hR hP.isPolyhedron hJB hab hρ
      hbottom hWB hmeet (union_subset hbase hsideR) hWR hBR (U := univ) Filter.univ_mem
  rw [hcover] at hσ hσbottom hσB hσpositive
  have hsub : W ∪ C ⊆ K.space := union_subset hWK (hCR.trans hRK)
  refine ⟨W ∪ C, σ, hW.isPolyhedron.union hC.isPolyhedron, hsub,
    hσ.mem_nhdsSetWithin_boundaryComplex K hK hab hsub hσbottom,
    hσ, hσρ, hσbottom, hσB, ?_⟩
  exact hσpositive.mono_right (sdiff_subset_sdiff_left hsub)

end BoundaryDiskCollarExtension

section BoundaryDiskPairCollarExtension

open Set Topology Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_collar_eqOn_boundary_disk_with_trace
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hF : IsPLSphere 2 (boundaryComplex 3 K).space)
    {B β P W : Set E} (hB : IsClosed B)
    (hBF : B ∩ (boundaryComplex 3 K).space = β) (hP : IsPLBall 2 P)
    (hPnhds : P ∈ 𝓝ˢ[(boundaryComplex 3 K).space] β)
    {ρ : E × ℝ → E} (hρ : IsPLHomeomorphOn ρ (P ×ˢ Icc (0 : ℝ) 1) W)
    (hWK : W ⊆ K.space) (hbottom : ∀ x ∈ P, ρ (x, 0) = x)
    (hWF : W ∩ (boundaryComplex 3 K).space = P)
    (hWB : W ∩ B = ρ '' (β ×ˢ Icc (0 : ℝ) 1)) :
    ∃ (ε : ℝ) (W' : Set E) (σ : E × ℝ → E),
      0 < ε ∧ ε ≤ 1 ∧ IsPolyhedron W' ∧ W' ⊆ K.space ∧
      W' ∈ 𝓝ˢ[K.space] (boundaryComplex 3 K).space ∧
      IsPLHomeomorphOn σ ((boundaryComplex 3 K).space ×ˢ Icc (0 : ℝ) ε) W' ∧
      EqOn σ ρ (P ×ˢ Icc (0 : ℝ) ε) ∧
      (∀ x ∈ (boundaryComplex 3 K).space, σ (x, 0) = x) ∧
      W' ∩ (boundaryComplex 3 K).space = (boundaryComplex 3 K).space ∧
      W' ∩ B = σ '' (β ×ˢ Icc (0 : ℝ) ε) := by
  classical
  let F := (boundaryComplex 3 K).space
  obtain ⟨W₀, σ, -, hW₀K, -, hσ, hσρ, hbase, -, -⟩ :=
    hK.exists_collar_eqOn_boundary_disk K hF hP zero_lt_one hρ hWK hbottom hWF
  have hβF : β ⊆ F := hBF.symm.subset.trans inter_subset_right
  obtain ⟨U, hU, hβU, hUP⟩ := mem_nhdsSetWithin.mp hPnhds
  have hβP : β ⊆ P := fun x hx => hUP ⟨hβU hx, hβF hx⟩
  let Q := closure (F \ P)
  have hQF : Q ⊆ F := closure_minimal sdiff_subset hF.isPolyhedron.isClosed
  have hQ : IsCompact Q := hF.isPolyhedron.isCompact.of_isClosed_subset isClosed_closure hQF
  have hQβ : Disjoint Q β := by
    apply disjoint_left.mpr
    intro x hxQ hxβ
    obtain ⟨y, hy, hyU⟩ := ((mem_closure_iff_frequently.mp hxQ).and_eventually
      (hU.mem_nhds (hβU hxβ))).exists
    exact hy.2 (hUP ⟨hyU, hy.1⟩)
  have hQB : Disjoint Q B := by
    apply disjoint_left.mpr
    intro x hxQ hxB
    exact disjoint_left.mp hQβ hxQ (hBF.subset ⟨hxB, hQF hxQ⟩)
  obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.mp hσ.isPiecewiseAffineOn.continuousOn
    Bᶜ hB.isOpen_compl
  have hQO : Q ×ˢ {(0 : ℝ)} ⊆ O := by
    rintro q ⟨hqQ, hq0⟩
    have hq0' : q.2 = 0 := hq0
    have hqdom : q ∈ F ×ˢ Icc (0 : ℝ) 1 := by
      exact ⟨hQF hqQ, by rw [hq0']; exact ⟨le_rfl, zero_le_one⟩⟩
    have hqB : σ q ∉ B := by
      have heq : q = (q.1, 0) := Prod.ext rfl hq0'
      rw [heq, hbase q.1 (hQF hqQ)]
      exact fun hx => disjoint_left.mp hQB hqQ hx
    exact (hOeq.subset ⟨hqB, hqdom⟩).1
  obtain ⟨U₀, V₀, -, hV₀, hQU₀, h0V₀, hUV⟩ :=
    generalized_tube_lemma hQ isCompact_singleton hO hQO
  obtain ⟨r, hr, hrV₀⟩ := Metric.isOpen_iff.mp hV₀ 0 (h0V₀ (mem_singleton 0))
  let ε := min 1 (r / 2)
  have hε : 0 < ε := lt_min zero_lt_one (half_pos hr)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have havoid : ∀ x ∈ Q, ∀ t ∈ Icc (0 : ℝ) ε, σ (x, t) ∉ B := by
    intro x hx t ht
    have htV : t ∈ V₀ := hrV₀ (by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (ht.2.trans (min_le_right _ _)) (half_lt_self hr))
    have hmem : (x, t) ∈ O ∩ (F ×ˢ Icc (0 : ℝ) 1) :=
      ⟨hUV ⟨hQU₀ hx, htV⟩, hQF hx, ht.1, ht.2.trans hε1⟩
    exact (hOeq.symm.subset hmem).1
  have hdom : F ×ˢ Icc (0 : ℝ) ε ⊆ F ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono Subset.rfl (Icc_subset_Icc le_rfl hε1)
  have hdompoly := hF.isPolyhedron.prod (isPLBall_Icc hε).isPolyhedron
  let W' := σ '' (F ×ˢ Icc (0 : ℝ) ε)
  have hσ' : IsPLHomeomorphOn σ (F ×ˢ Icc (0 : ℝ) ε) W' := hσ.restrict hdompoly hdom
  have hW' : IsPolyhedron W' :=
    hdompoly.image_of_isPiecewiseAffineOn hσ'.isPiecewiseAffineOn hσ'.bijOn.injOn
  have hW'K : W' ⊆ K.space := ((image_mono hdom).trans hσ.image_eq.subset).trans hW₀K
  have hfix : EqOn σ ρ (P ×ˢ Icc (0 : ℝ) ε) :=
    hσρ.mono (prod_mono Subset.rfl (Icc_subset_Icc le_rfl hε1))
  have htrace : W' ∩ F = F := by
    apply Subset.antisymm inter_subset_right
    intro x hx
    exact ⟨⟨(x, 0), ⟨hx, le_rfl, hε.le⟩, hbase x hx⟩, hx⟩
  have hpair : W' ∩ B = σ '' (β ×ˢ Icc (0 : ℝ) ε) := by
    apply Subset.antisymm
    · rintro x ⟨⟨q, hq, rfl⟩, hxB⟩
      have hqP : q.1 ∈ P := by
        by_contra hnP
        exact havoid q.1 (subset_closure ⟨hq.1, hnP⟩) q.2 hq.2 hxB
      have hqρ : q ∈ P ×ˢ Icc (0 : ℝ) 1 := ⟨hqP, hq.2.1, hq.2.2.trans hε1⟩
      have hρB : ρ q ∈ B := (hσρ hqρ) ▸ hxB
      obtain ⟨z, hz, hzq⟩ := hWB.subset ⟨hρ.bijOn.mapsTo hqρ, hρB⟩
      have heq : z = q := hρ.bijOn.injOn ⟨hβP hz.1, hz.2⟩ hqρ hzq
      exact ⟨q, ⟨heq ▸ hz.1, hq.2⟩, rfl⟩
    · rintro x ⟨q, hq, rfl⟩
      refine ⟨⟨q, ⟨hβF hq.1, hq.2⟩, rfl⟩, ?_⟩
      rw [hfix ⟨hβP hq.1, hq.2⟩]
      exact (hWB.symm.subset ⟨q, ⟨hq.1, hq.2.1, hq.2.2.trans hε1⟩, rfl⟩).2
  exact ⟨ε, W', σ, hε, hε1, hW', hW'K,
    hσ'.mem_nhdsSetWithin_boundaryComplex K hK hε hW'K hbase,
    hσ', hfix, hbase, htrace, hpair⟩

end BoundaryDiskPairCollarExtension

section ArcPatternBoundaryCollar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_collar_with_trace_of_arcPatternChart
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hF : IsPLSphere 2 (boundaryComplex 3 K).space)
    {S B β A : Set E} (hFS : (boundaryComplex 3 K).space ⊆ S) (hB : IsClosed B)
    (hBF : B ∩ (boundaryComplex 3 K).space = β)
    {Φ : (ℝ × ℝ) × ℝ → E} {N : Set ((ℝ × ℝ) × ℝ)} {Ω : Set E} {τ : ℝ}
    (hN : IsOpen N) (hΩ : IsOpen Ω) (hΦ : IsPLHomeomorphOn Φ N (S ∩ Ω))
    (hτ : 0 < τ) (hcore : coreSegment τ ⊆ N) (hβ : Φ '' coreSegment τ = β)
    (hΦK : ∀ p ∈ N, Φ p ∈ K.space ↔ 0 ≤ p.1.2)
    (hΦF : ∀ p ∈ N, Φ p ∈ (boundaryComplex 3 K).space ↔ p.1.2 = 0)
    (hΦB : ∀ p ∈ N, Φ p ∈ B ↔ p.1.1 = 0 ∧ 0 ≤ p.1.2 ∧ 0 ≤ p.2 ∧ p.2 ≤ τ)
    (hΦA : ∀ p ∈ N, p.1.1 = 0 → 0 ≤ p.1.2 → p.2 = 0 ∨ p.2 = τ → Φ p ∈ A) :
    ∃ (ε : ℝ) (W : Set E) (ρ : E × ℝ → E),
      0 < ε ∧ IsPolyhedron W ∧ W ⊆ K.space ∧
      W ∈ 𝓝ˢ[K.space] (boundaryComplex 3 K).space ∧
      IsPLHomeomorphOn ρ ((boundaryComplex 3 K).space ×ˢ Icc (0 : ℝ) ε) W ∧
      (∀ x ∈ (boundaryComplex 3 K).space, ρ (x, 0) = x) ∧
      W ∩ (boundaryComplex 3 K).space = (boundaryComplex 3 K).space ∧
      W ∩ B = ρ '' (β ×ˢ Icc (0 : ℝ) ε) ∧
      ρ '' ({Φ 0, Φ ((0, 0), τ)} ×ˢ Icc (0 : ℝ) ε) ⊆ A := by
  obtain ⟨P, W₀, ρ₀, hP, -, hPnhds, hW₀K, hρ₀, hbase₀, hW₀F, hW₀B, hends₀⟩ :=
    exists_disk_collar_of_arcPatternChart hFS hN hΩ hΦ hτ hcore hβ hΦK hΦF hΦB hΦA
  obtain ⟨ε, W, ρ, hε, hε1, hW, hWK, hWnhds, hρ, hfix, hbase, hWF, hWB⟩ :=
    hK.exists_collar_eqOn_boundary_disk_with_trace K hF hB hBF hP hPnhds
      hρ₀ hW₀K hbase₀ hW₀F hW₀B
  have hβF : β ⊆ (boundaryComplex 3 K).space := hBF.symm.subset.trans inter_subset_right
  obtain ⟨U, -, hβU, hUP⟩ := mem_nhdsSetWithin.mp hPnhds
  have hβP : β ⊆ P := fun x hx => hUP ⟨hβU hx, hβF hx⟩
  have hendsβ : {Φ 0, Φ ((0, 0), τ)} ⊆ β := by
    rw [← hβ]
    intro x hx
    rcases hx with hx | hx
    · exact ⟨0, ⟨rfl, le_rfl, hτ.le⟩, hx.symm⟩
    · exact ⟨((0, 0), τ), ⟨rfl, hτ.le, le_rfl⟩, hx.symm⟩
  refine ⟨ε, W, ρ, hε, hW, hWK, hWnhds, hρ, hbase, hWF, hWB, ?_⟩
  rintro x ⟨q, hq, rfl⟩
  rw [hfix ⟨hβP (hendsβ hq.1), hq.2⟩]
  exact hends₀ ⟨q, ⟨hq.1, hq.2.1, hq.2.2.trans hε1⟩, rfl⟩

end ArcPatternBoundaryCollar

section BridgeDiskBoundaryCollar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsBridgeDisk.exists_arcPatternChart
    {C A B : Set E} {a b : E} (h : IsBridgeDisk C A B a b)
    (hdim : Module.finrank ℝ E = 3) (hC : IsPLBall 3 C) :
    ∃ (Φ : (ℝ × ℝ) × ℝ → E) (N : Set ((ℝ × ℝ) × ℝ)) (Ω : Set E) (τ : ℝ),
      IsOpen N ∧ IsOpen Ω ∧ IsPLHomeomorphOn Φ N Ω ∧ 0 < τ ∧
      coreSegment τ ⊆ N ∧ Φ '' coreSegment τ = B ∩ frontier C ∧
      Φ 0 = a ∧ Φ ((0, 0), τ) = b ∧
      (∀ p ∈ N, Φ p ∈ C ↔ 0 ≤ p.1.2) ∧
      (∀ p ∈ N, Φ p ∈ frontier C ↔ p.1.2 = 0) ∧
      (∀ p ∈ N, Φ p ∈ B ↔ p.1.1 = 0 ∧ 0 ≤ p.1.2 ∧ 0 ≤ p.2 ∧ p.2 ≤ τ) ∧
      (∀ p ∈ N, Φ p ∈ B ∩ frontier C ↔ p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ τ) ∧
      ∀ p ∈ N, Φ p ∈ A ↔ p.1.1 = 0 ∧ 0 ≤ p.1.2 ∧ (p.2 = 0 ∨ p.2 = τ) := by
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := h.exists_frontier_parametrization
  obtain ⟨U₀, V₀, f₀, hU₀, hV₀, haU₀, h0V₀, hf₀, hf₀a, hflags₀⟩ :=
    h.exists_left_endpoint_chart hdim hC
  obtain ⟨U₁, V₁, f₁, hU₁, hV₁, hbU₁, h0V₁, hf₁, hf₁b, hflags₁⟩ :=
    h.exists_right_endpoint_chart hdim hC
  let ψ₀ := Function.invFunOn f₀ U₀
  let ψ₁ := Function.invFunOn f₁ U₁
  have hψ₀ : IsPLHomeomorphOn ψ₀ V₀ (univ ∩ U₀) := by
    simpa only [univ_inter] using hf₀.symm
  have hψ₁ : IsPLHomeomorphOn ψ₁ V₁ (univ ∩ U₁) := by
    simpa only [univ_inter] using hf₁.symm
  have hleft : ∀ p ∈ V₀,
      (ψ₀ p ∈ C ↔ 0 ≤ p.1.2) ∧ (ψ₀ p ∈ frontier C ↔ p.1.2 = 0) ∧
      (ψ₀ p ∈ B ↔ p.1.1 = 0 ∧ 0 ≤ p.1.2 ∧ 0 ≤ p.2) ∧
      (ψ₀ p ∈ B ∩ frontier C ↔ p.1.1 = 0 ∧ p.1.2 = 0 ∧ 0 ≤ p.2) ∧
      (ψ₀ p ∈ A ↔ p.1.1 = 0 ∧ 0 ≤ p.1.2 ∧ p.2 = 0) := by
    intro p hp
    have hflags := hflags₀ (ψ₀ p) (hf₀.bijOn.surjOn.mapsTo_invFunOn hp)
    have heq : f₀ (ψ₀ p) = p := hf₀.bijOn.invOn_invFunOn.2 hp
    simpa only [heq] using hflags
  have hright : ∀ p ∈ V₁,
      (ψ₁ p ∈ C ↔ 0 ≤ p.1.2) ∧ (ψ₁ p ∈ frontier C ↔ p.1.2 = 0) ∧
      (ψ₁ p ∈ B ↔ p.1.1 = 0 ∧ 0 ≤ p.1.2 ∧ p.2 ≤ 0) ∧
      (ψ₁ p ∈ B ∩ frontier C ↔ p.1.1 = 0 ∧ p.1.2 = 0 ∧ p.2 ≤ 0) ∧
      (ψ₁ p ∈ A ↔ p.1.1 = 0 ∧ 0 ≤ p.1.2 ∧ p.2 = 0) := by
    intro p hp
    have hflags := hflags₁ (ψ₁ p) (hf₁.bijOn.surjOn.mapsTo_invFunOn hp)
    have heq : f₁ (ψ₁ p) = p := hf₁.bijOn.invOn_invFunOn.2 hp
    simpa only [heq] using hflags
  have hψ₀0 : ψ₀ 0 = γ 0 := by
    rw [hγ0, ← hf₀a]
    exact hf₀.bijOn.invOn_invFunOn.1 haU₀
  let P : Bool → Set (ℝ × ℝ) := fun i => if i then {p | p.2 = 0} else {p | 0 ≤ p.2}
  let Z : Bool → Set E := fun i => if i then frontier C else C
  let H : Set (ℝ × ℝ) := {p | p.1 = 0 ∧ 0 ≤ p.2}
  have hP : ∀ i v (t : ℝ), 0 < t → (t • v ∈ P i ↔ v ∈ P i) := by
    intro i v t ht
    cases i
    · exact mul_nonneg_iff_of_pos_left ht
    · change t * v.2 = 0 ↔ v.2 = 0
      simp only [mul_eq_zero, ht.ne', false_or]
  have hH : ∀ v (t : ℝ), 0 < t → (t • v ∈ H ↔ v ∈ H) := by
    intro v t ht
    change t * v.1 = 0 ∧ 0 ≤ t * v.2 ↔ v.1 = 0 ∧ 0 ≤ v.2
    rw [mul_eq_zero, or_iff_right ht.ne', mul_nonneg_iff_of_pos_left ht]
  have hγA : γ 1 ∈ A := by
    rw [hγ1]
    exact (h.inter_frontier.symm.subset (mem_insert_of_mem a (mem_singleton b))).1
  have hleftD (p : (ℝ × ℝ) × ℝ) (hp : p ∈ V₀) :
      ψ₀ p ∈ B ∩ frontier C ↔ p.1 = 0 ∧ 0 ≤ p.2 := by
    simpa only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, and_assoc] using
      (hleft p hp).2.2.2.1
  have hrightD (p : (ℝ × ℝ) × ℝ) (hp : p ∈ V₁) :
      ψ₁ p ∈ B ∩ frontier C ↔ p.1 = 0 ∧ p.2 ≤ 0 := by
    simpa only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, and_assoc] using
      (hright p hp).2.2.2.1
  have hint : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ (ψ : (ℝ × ℝ) × ℝ → E)
      (V : Set ((ℝ × ℝ) × ℝ)) (U : Set E),
      IsOpen V ∧ IsOpen U ∧ IsPLHomeomorphOn ψ V (univ ∩ U) ∧ γ r ∈ U ∧
      (∀ p ∈ V, ψ p ∈ B ↔ p.1 ∈ H) ∧
      (∀ p ∈ V, ψ p ∈ B ∩ frontier C ↔ p.1 = 0) ∧
      (∀ i p, p ∈ V → (ψ p ∈ Z i ↔ p.1 ∈ P i)) ∧ ∀ p ∈ V, ψ p ∉ A := by
    intro r hr
    have hrI := Ioo_subset_Icc_self hr
    have hnot : γ r ∉ ({a, b} : Set E) := by
      intro hx
      rcases hx with hx | hx
      · exact hr.1.ne' (hγ.bijOn.injOn hrI ⟨le_rfl, zero_le_one⟩ (hx.trans hγ0.symm))
      · exact hr.2.ne (hγ.bijOn.injOn hrI ⟨zero_le_one, le_rfl⟩ (hx.trans hγ1.symm))
    obtain ⟨U, V, f, hU, hV, hxU, h0V, hf, hfx, hflags⟩ :=
      h.exists_frontier_chart hdim hC (hγ.bijOn.mapsTo hrI) hnot
    let ψ := Function.invFunOn f U
    have hlocal (p : (ℝ × ℝ) × ℝ) (hp : p ∈ V) :
        (ψ p ∈ C ↔ 0 ≤ p.1.2) ∧ (ψ p ∈ frontier C ↔ p.1.2 = 0) ∧
        (ψ p ∈ B ↔ p.1.1 = 0 ∧ 0 ≤ p.1.2) ∧
        (ψ p ∈ B ∩ frontier C ↔ p.1.1 = 0 ∧ p.1.2 = 0) ∧ ψ p ∉ A := by
      have hg := hflags (ψ p) (hf.bijOn.surjOn.mapsTo_invFunOn hp)
      have heq : f (ψ p) = p := hf.bijOn.invOn_invFunOn.2 hp
      simpa only [heq] using hg
    refine ⟨ψ, V, U, hV, hU, by simpa only [univ_inter] using hf.symm, hxU,
      fun p hp => (hlocal p hp).2.2.1, ?_, ?_, fun p hp => (hlocal p hp).2.2.2.2⟩
    · intro p hp
      simpa only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] using
        (hlocal p hp).2.2.2.1
    · intro i p hp
      cases i
      · exact (hlocal p hp).1
      · exact (hlocal p hp).2.1
  obtain ⟨Φ, N, Ω, τ, hN, hΩ, hΦ, hτ, hcore, hcoreimg, hB, hD, hZ, hA, hstart, hend⟩ :=
    exists_arcPatternStraightening_with_ends P hP H hH hγ.isPiecewiseAffineOn.continuousOn
      hγ.bijOn.injOn (fun _ _ => mem_univ _) (fun _ hr => hγ.bijOn.mapsTo hr) hγA
      hV₀ hU₀ hψ₀ h0V₀ hψ₀0 (fun p hp => by simpa only [H, mem_ofPred_eq, and_assoc]
        using (hleft p hp).2.2.1) hleftD
      (fun i p hp => by
        cases i with
        | false => exact (hleft p hp).1
        | true => exact (hleft p hp).2.1)
      (fun p hp => by simpa only [H, mem_ofPred_eq, and_assoc] using (hleft p hp).2.2.2.2)
      hV₁ hU₁ hψ₁ (hγ1.symm ▸ hbU₁)
      (fun p hp => by simpa only [H, mem_ofPred_eq, and_assoc] using (hright p hp).2.2.1)
      hrightD
      (fun i p hp => by
        cases i with
        | false => exact (hright p hp).1
        | true => exact (hright p hp).2.1)
      (fun p hp => by simpa only [H, mem_ofPred_eq, and_assoc] using (hright p hp).2.2.2.2) hint
  refine ⟨Φ, N, Ω, τ, hN, hΩ, by simpa only [univ_inter] using hΦ, hτ, hcore,
    hcoreimg.trans hγ.image_eq, hstart.trans hγ0, hend.trans hγ1,
    hZ false, hZ true, ?_, hD, ?_⟩
  · simpa only [H, mem_ofPred_eq, and_assoc] using hB
  · simpa only [H, mem_ofPred_eq, and_assoc] using hA

theorem IsBridgeDisk.exists_boundary_collar
    {C A B : Set E} {a b : E} (h : IsBridgeDisk C A B a b)
    (hdim : Module.finrank ℝ E = 3) (hC : IsPLBall 3 C) :
    ∃ (W : Set E) (c : E × ℝ → E), IsPolyhedron W ∧ W ⊆ C ∧
      W ∈ 𝓝ˢ[C] (frontier C) ∧
      IsPLHomeomorphOn c (frontier C ×ˢ Icc (0 : ℝ) 2) W ∧
      (∀ x ∈ frontier C, c (x, 0) = x) ∧ W ∩ frontier C = frontier C ∧
      B ∩ W = c '' ((B ∩ frontier C) ×ˢ Icc (0 : ℝ) 2) ∧
      c '' ({a, b} ×ˢ Icc (0 : ℝ) 2) ⊆ A := by
  classical
  obtain ⟨Φ, N, Ω, τ, hN, hΩ, hΦ, hτ, hcore, hβ, hstart, hend,
    hΦC, hΦF, hΦB, -, hΦA⟩ := h.exists_arcPatternChart hdim hC
  obtain ⟨K, hKfin, hKspace⟩ := hC.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLBall 3 K.space := hKspace.symm ▸ hC
  have hfront : (boundaryComplex 3 K).space = frontier C := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim K
      hK.isCombinatorialManifoldWithBoundary, hKspace]
  obtain ⟨q, hq, -, -, -, -, -⟩ := h
  have hB : IsPLBall 2 B := ⟨q, hq⟩
  obtain ⟨ε, W, ρ, hε, hW, hWK, hWnhds, hρ, hbase, hWF, hWB, hends⟩ :=
    hK.isCombinatorialManifoldWithBoundary.exists_collar_with_trace_of_arcPatternChart K
      (isPLSphere_boundaryComplex_space_of_isPLBall K hK) (subset_univ _)
      hB.isPolyhedron.isClosed (by rw [hfront]) hN hΩ
      (by simpa only [univ_inter] using hΦ) hτ hcore hβ
      (by simpa only [hKspace] using hΦC) (by simpa only [hfront] using hΦF) hΦB
      (fun p hp hu hv hz => (hΦA p hp).mpr ⟨hu, hv, hz⟩)
  simp only [hfront, hKspace] at hWK hWnhds hρ hbase hWF hWB
  rw [hstart, hend] at hends
  let u : ℝ → ℝ := fun t => (ε / 2) * t
  have hu : IsPLHomeomorphOn u (Icc (0 : ℝ) 2) (Icc (0 : ℝ) ε) := by
    simpa only [add_zero] using isPLHomeomorphOn_mul_add_Icc (half_pos hε)
      (a := 0) (b := 2) (c := 0) (a' := 0) (b' := ε) (by ring) (by ring)
  have hFpoly : IsPolyhedron (frontier C) := by
    rw [← hfront]
    exact isPolyhedron_space _
  let c : E × ℝ → E := ρ ∘ Prod.map id u
  have hc : IsPLHomeomorphOn c (frontier C ×ˢ Icc (0 : ℝ) 2) W :=
    (hFpoly.isPLHomeomorphOn_id.prodMap hu).trans hρ
  have himage (P : Set E) : c '' (P ×ˢ Icc (0 : ℝ) 2) = ρ '' (P ×ˢ Icc (0 : ℝ) ε) := by
    change (ρ ∘ Prod.map id u) '' (P ×ˢ Icc (0 : ℝ) 2) = _
    rw [image_comp, prodMap_image_prod, image_id, hu.image_eq]
  refine ⟨W, c, hW, hWK, hWnhds, hc, ?_, hWF, ?_, ?_⟩
  · intro x hx
    simpa only [c, Function.comp_apply, Prod.map_apply, id_eq, u, mul_zero] using hbase x hx
  · rw [inter_comm, himage]
    exact hWB
  · rw [himage]
    exact hends

end BridgeDiskBoundaryCollar

end DifferentialGeometry.Topology.PiecewiseLinear
