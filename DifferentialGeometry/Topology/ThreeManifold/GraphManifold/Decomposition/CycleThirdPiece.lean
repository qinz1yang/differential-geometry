module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CertificateSides
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CycleHalfSpace
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimQuadrant
public import DifferentialGeometry.Topology.Manifold.BallComplement
public import DifferentialGeometry.Analysis.LinearAlgebra.Rank

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

section Germ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {W : CompactCarrier.{u}} {F : M → W.Carrier}

theorem false_of_two_entering_and_piece (hdim : Module.finrank ℝ E = 3)
    (hF : ContMDiff I W.model ∞ F) (hbij : ∀ q, Bijective (mfderiv I W.model F q)) (q : M)
    {A B : Set W.Carrier}
    (hA : ∃ κ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, κ ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ y in 𝓝 (extChartAt W.model (F q) (F q)),
        ε * ‖y - extChartAt W.model (F q) (F q)‖ < κ (y - extChartAt W.model (F q) (F q)) →
          (extChartAt W.model (F q)).symm y ∈ interior A)
    (hB : ∃ κ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, κ ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ y in 𝓝 (extChartAt W.model (F q) (F q)),
        ε * ‖y - extChartAt W.model (F q) (F q)‖ < κ (y - extChartAt W.model (F q) (F q)) →
          (extChartAt W.model (F q)).symm y ∈ interior B)
    (hAB : Disjoint (interior A) (interior B)) (hAF : Disjoint (interior A) (interior (range F)))
    (hBF : Disjoint (interior B) (interior (range F))) : False := by
  obtain ⟨κA, hκA, hA⟩ := hA
  obtain ⟨κB, hκB, hB⟩ := hB
  exact DifferentialGeometry.Topology.Manifold.false_of_entering_entering_frequently
    (SA := (extChartAt W.model (F q)).symm ⁻¹' interior A)
    (SB := (extChartAt W.model (F q)).symm ⁻¹' interior B)
    (SC := (extChartAt W.model (F q)).symm ⁻¹' interior (range F)) hκA hκB hA hB
    (DifferentialGeometry.Topology.Manifold.exists_frequently_mem_interior_range hdim hF hbij q hκA)
    (hAB.preimage _) (hAF.preimage _) (hBF.preimage _)

end Germ

section Reach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {W : CompactCarrier.{u}} {F : M → W.Carrier}

theorem inter_interior_range_nonempty (hdim : Module.finrank ℝ E = 3)
    (hF : ContMDiff I W.model ∞ F) (hbij : ∀ q, Bijective (mfderiv I W.model F q))
    {O : Set W.Carrier} (hO : IsOpen O) (hne : (O ∩ range F).Nonempty) :
    (O ∩ interior (range F)).Nonempty := by
  obtain ⟨_, hxO, ⟨x, rfl⟩⟩ := hne
  exact exists_mem_inter_interior_range hdim hF hbij hO hxO

end Reach

namespace CircleRegion

variable {W : CompactCarrier.{u}} (R : CircleRegion W)

theorem isOpen_negPart :
    IsOpen (Subtype.val '' (R.proj ⁻¹' {b | ∀ l, R.defining l b < 0})) := by
  apply R.domain.isOpen.isOpenMap_subtype_val
  apply R.proj.continuous.isOpen_preimage
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun l =>
    isOpen_lt (R.defining_smooth l).continuous continuous_const

theorem negPart_subset_region :
    Subtype.val '' (R.proj ⁻¹' {b | ∀ l, R.defining l b < 0}) ⊆ R.region := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨z, ?_, rfl⟩
  change R.proj z ∈ R.cornerBase
  rw [R.cornerBase_eq]
  exact fun l => (hz l).le

theorem mem_interior_region_of_defining_neg {x : W.Carrier} (hx : x ∈ R.domain)
    (h : ∀ l, R.defining l (R.proj ⟨x, hx⟩) < 0) : x ∈ interior R.region :=
  interior_maximal R.negPart_subset_region R.isOpen_negPart ⟨⟨x, hx⟩, h, rfl⟩

theorem depth_cases {b : R.Base} (hb : b ∈ R.cornerBase) :
    (∀ l, R.defining l b < 0) ∨
      (∃ l, R.defining l b = 0 ∧ ∀ l', l' ≠ l → R.defining l' b < 0) ∨
        ∃ k, b = R.cornerChart k (0, 0) := by
  rw [R.cornerBase_eq] at hb
  by_cases h0 : ∃ l, R.defining l b = 0
  · obtain ⟨l, hl⟩ := h0
    by_cases h1 : ∃ l', l' ≠ l ∧ R.defining l' b = 0
    · obtain ⟨l', hne, hl'⟩ := h1
      exact Or.inr (Or.inr (R.corner_center b l' l hne hl' hl))
    · exact Or.inr (Or.inl ⟨l, hl, fun l' hne =>
        lt_of_le_of_ne (hb l') fun h => h1 ⟨l', hne, h⟩⟩)
  · exact Or.inl fun l => lt_of_le_of_ne (hb l) fun h => h0 ⟨l, h⟩

theorem exists_entering {x : W.Carrier} (hx : x ∈ R.domain) {l : Fin R.definingCount}
    (hl : R.defining l (R.proj ⟨x, hx⟩) = 0)
    (hother : ∀ l', l' ≠ l → R.defining l' (R.proj ⟨x, hx⟩) < 0) :
    ∃ κ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, κ ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ y in 𝓝 (extChartAt W.model x x),
        ε * ‖y - extChartAt W.model x x‖ < κ (y - extChartAt W.model x x) →
          (extChartAt W.model x).symm y ∈ interior R.region := by
  set ψ := extChartAt W.model x with hψ
  set y₀ := ψ x with hy₀
  set G : W.Carrier → ℝ := Function.extend (Subtype.val : R.domain → W.Carrier)
    (fun z => R.defining l (R.proj z)) 0 with hG
  have hGval : ∀ z : R.domain, G z = R.defining l (R.proj z) := fun z =>
    Subtype.val_injective.extend_apply _ _ z
  have hsm : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (fun z : R.domain => R.defining l (R.proj z)) :=
    (R.defining_smooth l).comp R.proj_smooth
  have hGfun : (fun z : R.domain => G z) = fun z => R.defining l (R.proj z) := funext hGval
  have hGat : ContMDiffAt W.model 𝓘(ℝ, ℝ) ∞ G x := by
    have h1 : ContMDiffAt W.model 𝓘(ℝ, ℝ) ∞ (fun z : R.domain => G z) ⟨x, hx⟩ := by
      rw [hGfun]
      exact hsm _
    exact contMDiffAt_subtype_iff.mp h1
  have hMD : MDifferentiableAt W.model 𝓘(ℝ, ℝ) G x := hGat.mdifferentiableAt (by simp)
  have hL : mfderiv W.model 𝓘(ℝ, ℝ) G x ≠ 0 := by
    intro h0
    have hval : MDifferentiableAt W.model W.model (Subtype.val : R.domain → W.Carrier) ⟨x, hx⟩ :=
      (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
    have hc1 := mfderiv_comp (I := W.model) (I' := W.model) (I'' := 𝓘(ℝ, ℝ))
      (x := (⟨x, hx⟩ : R.domain))
      hMD hval
    have hfun : G ∘ (Subtype.val : R.domain → W.Carrier) = fun z => R.defining l (R.proj z) :=
      hGfun
    have hdl : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (R.defining l) (R.proj ⟨x, hx⟩) :=
      (R.defining_smooth l).mdifferentiableAt (by simp)
    have hpr : MDifferentiableAt W.model (𝓡 2) R.proj ⟨x, hx⟩ :=
      R.proj_smooth.mdifferentiableAt (by simp)
    have hc2 := mfderiv_comp (I := W.model) (I' := 𝓡 2) (I'' := 𝓘(ℝ, ℝ))
      (x := (⟨x, hx⟩ : R.domain)) hdl hpr
    apply R.defining_regular l _ hl
    ext w
    obtain ⟨v, hv⟩ := R.proj_submersion ⟨x, hx⟩ w
    have e1 : (mfderiv W.model 𝓘(ℝ, ℝ) (G ∘ Subtype.val) ⟨x, hx⟩) v = 0 := by
      rw [hc1, DifferentialGeometry.mfderiv_subtype_val, h0]
      rfl
    have e2 : (mfderiv W.model 𝓘(ℝ, ℝ) (G ∘ Subtype.val) ⟨x, hx⟩) v =
        mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (R.defining l) (R.proj ⟨x, hx⟩) w := by
      rw [hfun]
      change (mfderiv W.model 𝓘(ℝ, ℝ) (R.defining l ∘ R.proj) ⟨x, hx⟩) v = _
      rw [hc2, ContinuousLinearMap.comp_apply, hv]
    rw [← e2, e1]
    rfl
  have hint : W.model.IsInteriorPoint x := R.domain_interior hx
  have hFW : HasFDerivWithinAt (writtenInExtChartAt W.model 𝓘(ℝ, ℝ) x G)
      (mfderiv W.model 𝓘(ℝ, ℝ) G x) (range W.model) y₀ := by
    rw [hMD.mfderiv_abuse]
    exact hMD.differentiableWithinAt_writtenInExtChartAt.hasFDerivWithinAt
  have hFD := hFW.hasFDerivAt (range_mem_nhds_isInteriorPoint hint)
  have hwr : ∀ y, writtenInExtChartAt W.model 𝓘(ℝ, ℝ) x G y = G (ψ.symm y) := fun y => by
    simp [writtenInExtChartAt, ψ]
  have hGx : G (ψ.symm y₀) = 0 := by
    rw [hy₀, hψ, extChartAt_to_inv, show x = ((⟨x, hx⟩ : R.domain) : W.Carrier) from rfl,
      hGval, hl]
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv W.model 𝓘(ℝ, ℝ) G x with hLdef
  refine ⟨-L, neg_ne_zero.mpr hL, fun ε hε => ?_⟩
  have hlo := hFD.isLittleO.def hε
  have hN : Subtype.val '' (R.proj ⁻¹' {b | ∀ l', l' ≠ l → R.defining l' b < 0}) ∈ 𝓝 x := by
    refine IsOpen.mem_nhds ?_ ⟨⟨x, hx⟩, hother, rfl⟩
    apply R.domain.isOpen.isOpenMap_subtype_val
    apply R.proj.continuous.isOpen_preimage
    rw [ofPred_forall]
    refine isOpen_iInter_of_finite fun l' => ?_
    by_cases hl' : l' = l
    · simp [hl']
    · simpa [hl'] using isOpen_lt (R.defining_smooth l').continuous continuous_const
  filter_upwards [hlo, extChartAt_preimage_mem_nhds hN] with y hy hyN hcone
  obtain ⟨z, hz, hzy⟩ := hyN
  rw [hwr, hwr, hGx] at hy
  have hneg : G (ψ.symm y) < 0 := by
    have h1 : G (ψ.symm y) - L (y - y₀) ≤ ε * ‖y - y₀‖ := by
      have := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans hy)
      simpa using this
    change ε * ‖y - y₀‖ < -(L (y - y₀)) at hcone
    linarith
  rw [← hzy, hGval] at hneg
  refine interior_maximal R.negPart_subset_region R.isOpen_negPart ⟨z, fun l'' => ?_, hzy⟩
  by_cases hl'' : l'' = l
  · rw [hl'']
    exact hneg
  · exact hz l'' hl''

end CircleRegion

namespace DecompositionCertificate

local instance diskChartsG2 : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance diskSmoothG2 : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} (D : DecompositionCertificate W E)

theorem rimChart_target_eq (h : Fin D.handleCount) (b : Bool) :
    (D.rimChart h b).target =
      Subtype.val '' (D.circ.proj ⁻¹' (D.circ.cornerChart (D.handleCorner h b)).target) :=
  (D.roundingSupport_handleCorner h b).symm

theorem rimChart_mem_interior {h : Fin D.handleCount} {b : Bool} {T : Set W.Carrier}
    {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hT : ∀ q, q ∈ (D.rimChart h b).source → q.2 ∈ O → D.rimChart h b q ∈ T)
    {p : Circle × (ℝ × ℝ)} (hp : p ∈ (D.rimChart h b).source) (hpO : p.2 ∈ O) :
    D.rimChart h b p ∈ interior T := by
  refine interior_maximal (t := D.rimChart h b '' ((D.rimChart h b).source ∩ Prod.snd ⁻¹' O)) ?_
    ?_ ⟨p, ⟨hp, hpO⟩, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact hT q hq.1 hq.2
  · exact (D.rimChart h b).toOpenPartialHomeomorph.isOpen_image_of_subset_source
      ((D.rimChart h b).open_source.inter (hO.preimage continuous_snd)) inter_subset_left

theorem disjoint_rimChart_target_of_interior {S : Set W.Carrier}
    (hS : ∀ O : Set W.Carrier, IsOpen O → (O ∩ S).Nonempty → (O ∩ interior S).Nonempty)
    (h : Fin D.handleCount) (b : Bool)
    (hV : Disjoint (interior S) (interior (D.vertex (D.handleEnd h b)).image))
    (hH : Disjoint (interior S) (interior (range (D.handle h).map)))
    (hR : Disjoint (interior S) (interior D.circ.region)) :
    Disjoint S (D.rimChart h b).target := by
  rw [Set.disjoint_left]
  intro z hzS hzT
  obtain ⟨z', hz'T, hz'S⟩ := hS _ (D.rimChart h b).open_target ⟨z, hzT, hzS⟩
  set U := (D.rimChart h b).source ∩ (D.rimChart h b) ⁻¹' interior S with hU
  have hUo : IsOpen U :=
    (D.rimChart h b).toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
      (D.rimChart h b).open_source isOpen_interior
  have hUne : U.Nonempty := by
    refine ⟨(D.rimChart h b).symm z', (D.rimChart h b).map_target hz'T, ?_⟩
    have hri := (D.rimChart h b).right_inv hz'T
    simp only [mem_preimage]
    convert hz'S using 1
    exact hri
  have hdense : Dense {p : Circle × (ℝ × ℝ) | p.2.1 ≠ 0 ∧ p.2.2 ≠ 0} := by
    have h0 : Dense ((univ : Set Circle) ×ˢ (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ))) :=
      dense_univ.prod ((dense_compl_singleton 0).prod (dense_compl_singleton 0))
    convert h0 using 1
    ext p
    simp
  obtain ⟨p, ⟨hpsrc, hpS⟩, hp1, hp2⟩ := hdense.inter_open_nonempty U hUo hUne
  rcases lt_or_gt_of_ne hp2 with hy | hy
  · have hmem := D.rimChart_mem_interior (T := (D.vertex (D.handleEnd h b)).image)
      (O := {v | v.2 < 0}) (isOpen_lt continuous_snd continuous_const)
      (fun q hq hqO => (D.rim_vertex h b hq).mpr (le_of_lt hqO)) hpsrc hy
    exact Set.disjoint_left.mp hV hpS hmem
  · rcases lt_or_gt_of_ne hp1 with hx | hx
    · have hmem := D.rimChart_mem_interior (T := range (D.handle h).map)
        (O := {v | 0 < v.2 ∧ v.1 < 0})
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_fst continuous_const))
        (fun q hq hqO => (D.rim_handle h b hq).mpr ⟨hqO.1.le, hqO.2.le⟩) hpsrc ⟨hy, hx⟩
      exact Set.disjoint_left.mp hH hpS hmem
    · have hmem := D.rimChart_mem_interior (T := D.circ.region)
        (O := {v | 0 < v.1 ∧ 0 < v.2})
        ((isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_const continuous_snd))
        (fun q hq hqO => (D.rim_region h b hq).mpr ⟨hqO.1.le, hqO.2.le⟩) hpsrc ⟨hx, hy⟩
      exact Set.disjoint_left.mp hR hpS hmem

theorem disjoint_vertex_rimChart_target (h : Fin D.handleCount) (b : Bool) (k : Fin D.vertexCount)
    (hk : k ≠ D.handleEnd h b) : Disjoint (D.vertex k).image (D.rimChart h b).target := by
  have hreach : ∀ O : Set W.Carrier, IsOpen O → (O ∩ (D.vertex k).image).Nonempty →
      (O ∩ interior (D.vertex k).image).Nonempty := by
    intro O hO hne
    rw [Vertex.image_eq_range_piece] at hne ⊢
    exact inter_interior_range_nonempty finrank_euclideanSpace_fin (D.vertex k).piece.smooth
      (D.vertex k).piece.mfderiv_bijective hO hne
  exact D.disjoint_rimChart_target_of_interior hreach h b (D.vertex_disjoint hk)
    (D.vertex_handle_disjoint k h) (D.circ_vertex_disjoint k).symm

theorem disjoint_handle_rimChart_target (h : Fin D.handleCount) (b : Bool) (h' : Fin D.handleCount)
    (hh' : h' ≠ h) : Disjoint (range (D.handle h').map) (D.rimChart h b).target := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = 3 :=
    DifferentialGeometry.Analysis.finrank_euclideanTwo_prod_euclideanOne
  exact D.disjoint_rimChart_target_of_interior
    (fun _ hO hne => inter_interior_range_nonempty hdim (D.handle h').smooth
      (D.handle h').mfderiv_bijective hO hne) h b
    (D.vertex_handle_disjoint (D.handleEnd h b) h').symm (D.handle_disjoint hh')
    (D.circ_handle_disjoint h').symm

theorem disjoint_edgeCircle_rimChart_target (h : Fin D.handleCount) (b : Bool)
    (e : Fin D.edgeCircleCount) :
    Disjoint (range (D.edgeCircle e).piece.map) (D.rimChart h b).target :=
  D.disjoint_rimChart_target_of_interior
    (fun _ hO hne => inter_interior_range_nonempty finrank_euclideanSpace_fin
      (D.edgeCircle e).piece.smooth (D.edgeCircle e).piece.mfderiv_bijective hO hne) h b
    (D.edgeCircle_vertex_disjoint e _) (D.edgeCircle_handle_disjoint e h)
    (D.circ_edgeCircle_disjoint e).symm

theorem exists_rimCircle_of_proj_eq_corner {x : W.Carrier} (hx : x ∈ D.circ.domain)
    {k : Fin D.circ.cornerCount} (hk : D.circ.proj ⟨x, hx⟩ = D.circ.cornerChart k (0, 0)) :
    ∃ h b, D.handleCorner h b = k ∧
      x ∈ (fun z : ClosedCell 2 => (D.handle h).map (z, iccEnd b)) '' diskRim ∧
        x ∈ (D.rimChart h b).target := by
  obtain ⟨⟨h, b⟩, hhb⟩ := D.handleCorner_bijective.2 k
  change D.handleCorner h b = k at hhb
  obtain ⟨b₀, hb₀⟩ := D.vertical_fibre h (iccEnd b)
  set p : Circle × (ℝ × ℝ) := (1, (0, 0)) with hpdef
  have hp : p ∈ (D.rimChart h b).source := (D.rim_source h b).mpr (by simp [p, rimBox])
  have hpr : D.rimChart h b p ∈
      (fun z : ClosedCell 2 => (D.handle h).map (z, iccEnd b)) '' diskRim := by
    rw [← D.rim_label h b]
    exact ⟨p, rfl, rfl⟩
  rw [hb₀] at hpr
  obtain ⟨w, hw, hwp⟩ := hpr
  obtain ⟨hxd, hproj⟩ := D.rim_proj h b p hp
  have hwe : w = ⟨D.rimChart h b p, hxd⟩ := Subtype.ext hwp
  have hb₀eq : b₀ = D.circ.cornerChart k (0, 0) := by
    have hw' : D.circ.proj w = b₀ := hw
    rw [← hw', hwe, hproj, hhb]
  have hxc : x ∈ Subtype.val '' (D.circ.proj ⁻¹' {b₀}) := by
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    change D.circ.proj ⟨x, hx⟩ = b₀
    rw [hk, hb₀eq]
  rw [← hb₀] at hxc
  refine ⟨h, b, hhb, hxc, ?_⟩
  rw [← D.rim_label h b] at hxc
  obtain ⟨q, hq, rfl⟩ := hxc
  exact (D.rimChart h b).map_source ((D.rim_source h b).mpr (by
    rw [show q.2 = (0, 0) from hq]
    simp [rimBox]))

end DecompositionCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
