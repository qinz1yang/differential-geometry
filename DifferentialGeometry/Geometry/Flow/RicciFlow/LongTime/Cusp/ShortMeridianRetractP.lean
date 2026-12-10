module

public import DifferentialGeometry.Geometry.Hyperbolic.CuspMeridianRetraction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ShortGeodesicDeepMain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspExterior
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortMeridianRetractH
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortGeodesicDeepCarrier
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortGeodesicDeepHeight
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspExteriorRegion

@[expose] public section
section x_descaf_design_110_28

set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.RicciFlow.LongTime

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

def intImg {H : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation H) : Set H.Carrier :=
  T.inclusion '' (T.core.interior : Set T.core.Carrier)

theorem isOpen_image_domain (i : Fin cores.count) (t : ℝ) (hc : cores.start ≤ t) :
    IsOpen (cores.map i t hc '' (cores.domain i t : Set (cores.model i).Carrier)) := by
  have := (cores.isOpenEmbedding_domainMap i t hc).isOpen_range
  rw [image_eq_range (cores.map i t hc) (cores.domain i t : Set (cores.model i).Carrier)]
  exact this

theorem continuousOn_map (i : Fin cores.count) (t : ℝ) (hc : cores.start ≤ t) :
    ContinuousOn (cores.map i t hc) (cores.domain i t : Set (cores.model i).Carrier) :=
  (cores.smooth i t hc).continuousOn

theorem region_eq (E : PersistentCuspExterior cores) {t : ℝ} (ht : E.start ≤ t) :
    E.region t = (⋃ i, cores.map i t (E.after_cores.trans ht) '' intImg (E.truncation i))ᶜ := by
  unfold PersistentCuspExterior.region
  rw [dite_eq_left ht]
  rfl

theorem intImg_subset_domain (E : PersistentCuspExterior cores) {t : ℝ}
    (ht : E.start ≤ t) (i : Fin cores.count) :
    intImg (E.truncation i) ⊆ (cores.domain i t : Set (cores.model i).Carrier) := by
  rintro _ ⟨c, -, rfl⟩
  exact E.truncation_range_subset_domain i ht ⟨c, rfl⟩

theorem mem_region_image_iff (E : PersistentCuspExterior cores) {t : ℝ} (ht : E.start ≤ t)
    (i : Fin cores.count) {x : (cores.model i).Carrier}
    (hx : x ∈ (cores.domain i t : Set (cores.model i).Carrier)) :
    cores.map i t (E.after_cores.trans ht) x ∈ E.region t ↔ x ∉ intImg (E.truncation i) := by
  have hc := E.after_cores.trans ht
  rw [region_eq E ht, mem_compl_iff, not_iff_not, mem_iUnion]
  constructor
  · rintro ⟨j, y, hy, hyx⟩
    by_cases hji : j = i
    · subst hji
      have hinj := (cores.embedding j t hc).isEmbedding.injective
      have := @hinj ⟨y, intImg_subset_domain E ht j hy⟩ ⟨x, hx⟩ hyx
      have h2 : y = x := congrArg Subtype.val this
      rw [← h2]; exact hy
    · exfalso
      have hdis := cores.disjoint t hc hji
      exact Set.disjoint_left.mp hdis ⟨y, intImg_subset_domain E ht j hy, hyx⟩ ⟨x, hx, rfl⟩
  · intro hxi
    exact ⟨i, x, hxi, rfl⟩

theorem not_mem_region_of_mem_image (E : PersistentCuspExterior cores) {t : ℝ}
    (ht : E.start ≤ t) {p : (postStage F.observation t).Carrier}
    (hp : p ∈ E.region t) (j : Fin cores.count) (y : (cores.model j).Carrier)
    (hy : y ∈ intImg (E.truncation j)) :
    p ≠ cores.map j t (E.after_cores.trans ht) y := by
  intro h
  rw [region_eq E ht] at hp
  exact hp (mem_iUnion.mpr ⟨j, y, hy, h.symm⟩)

end DifferentialGeometry.RicciFlow.LongTime
end
end x_descaf_design_110_28

set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.RicciFlow.LongTime

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

theorem intImg_deepen {H : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation H)
    {b : ℝ} (hb : 2 ≤ b) :
    intImg (deepenTruncationOf T hb) = {p | deepHeight T b p < 0} :=
  HyperbolicTruncation.deepCarrier_interior_image T (Truncation.isClosed_range_cuspMap T) hb

theorem deepSet_subset_domain (E : PersistentCuspExterior cores) {b : ℝ} (hb : 2 ≤ b) {t : ℝ}
    (ht : (deepExteriorOf E hb).start ≤ t) (i : Fin cores.count) :
    deepSet (E.truncation i) b ⊆ (cores.domain i t : Set (cores.model i).Carrier) :=
  fun p hp => (deepExteriorOf E hb).truncation_range_subset_domain i ht ⟨⟨p, hp⟩, rfl⟩

theorem start_le_of_deep (E : PersistentCuspExterior cores) {b : ℝ} (hb : 2 ≤ b) {t : ℝ}
    (ht : (deepExteriorOf E hb).start ≤ t) : E.start ≤ t :=
  (deepExterior_start E (fun i q => Truncation.isClosed_range_cuspMap (E.truncation i) q) hb).trans ht

theorem hc_of_deep (E : PersistentCuspExterior cores) {b : ℝ} (hb : 2 ≤ b) {t : ℝ}
    (ht : (deepExteriorOf E hb).start ≤ t) : cores.start ≤ t :=
  E.after_cores.trans (start_le_of_deep E hb ht)

theorem region_deep_subset (E : PersistentCuspExterior cores) {b : ℝ} (hb : 2 ≤ b) {t : ℝ}
    (ht : (deepExteriorOf E hb).start ≤ t) :
    (deepExteriorOf E hb).region t ⊆ E.region t := by
  intro p hp
  rw [region_eq _ ht] at hp
  rw [region_eq E (start_le_of_deep E hb ht)]
  intro hmem
  obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hmem
  apply hp
  refine mem_iUnion.mpr ⟨i, y, ?_, rfl⟩
  change y ∈ intImg (deepenTruncationOf (E.truncation i) hb)
  rw [intImg_deepen]
  exact HyperbolicTruncation.interior_image_subset_deepHeight_neg (E.truncation i) (by linarith) hy

section Retr

def retr (E : PersistentCuspExterior cores) (b : ℝ) (t : ℝ) (hc : cores.start ≤ t)
    (p : (postStage F.observation t).Carrier) : (postStage F.observation t).Carrier :=
  open Classical in
  if h : ∃ (i : Fin cores.count) (x : (cores.model i).Carrier),
      x ∈ (cores.domain i t : Set (cores.model i).Carrier) ∧ cores.map i t hc x = p then
    cores.map h.choose t hc (Truncation.rho (E.truncation h.choose) b h.choose_spec.choose)
  else p

theorem retr_apply (E : PersistentCuspExterior cores) (b : ℝ) {t : ℝ}
    (hc : cores.start ≤ t) (i : Fin cores.count) {x : (cores.model i).Carrier}
    (hx : x ∈ (cores.domain i t : Set (cores.model i).Carrier)) :
    retr E b t hc (cores.map i t hc x) =
      cores.map i t hc (Truncation.rho (E.truncation i) b x) := by
  classical
  have h : ∃ (i' : Fin cores.count) (x' : (cores.model i').Carrier),
      x' ∈ (cores.domain i' t : Set (cores.model i').Carrier) ∧
        cores.map i' t hc x' = cores.map i t hc x := ⟨i, x, hx, rfl⟩
  rw [retr, dite_eq_left h]
  have key : ∀ (j : Fin cores.count) (y : (cores.model j).Carrier),
      y ∈ (cores.domain j t : Set (cores.model j).Carrier) →
      cores.map j t hc y = cores.map i t hc x →
      cores.map j t hc (Truncation.rho (E.truncation j) b y) =
        cores.map i t hc (Truncation.rho (E.truncation i) b x) := by
    intro j y hy hyx
    by_cases hji : j = i
    · subst hji
      have hinj := (cores.embedding j t hc).isEmbedding.injective
      have := @hinj ⟨y, hy⟩ ⟨x, hx⟩ hyx
      have h2 : y = x := congrArg Subtype.val this
      rw [h2]
    · exfalso
      exact Set.disjoint_left.mp (cores.disjoint t hc hji) ⟨y, hy, hyx⟩ ⟨x, hx, rfl⟩
  exact key _ _ h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2

theorem retr_apply_out (E : PersistentCuspExterior cores) (b : ℝ) {t : ℝ}
    (hc : cores.start ≤ t) {p : (postStage F.observation t).Carrier}
    (hout : ∀ (i : Fin cores.count) (x : (cores.model i).Carrier),
      x ∈ (cores.domain i t : Set (cores.model i).Carrier) → cores.map i t hc x ≠ p) :
    retr E b t hc p = p := by
  classical
  rw [retr, dite_eq_right]
  rintro ⟨i, x, hx, hxp⟩
  exact hout i x hx hxp

theorem rho_mem_domain (E : PersistentCuspExterior cores) {b : ℝ} (hb : 2 ≤ b) {t : ℝ}
    (ht : (deepExteriorOf E hb).start ≤ t) (i : Fin cores.count)
    {x : (cores.model i).Carrier} (hx : x ∈ (cores.domain i t : Set (cores.model i).Carrier))
    (hxe : x ∈ Truncation.extSet (E.truncation i)) :
    Truncation.rho (E.truncation i) b x ∈ (cores.domain i t : Set (cores.model i).Carrier) := by
  obtain ⟨q, c, rfl⟩ := mem_iUnion.mp hxe
  rcases Truncation.rho_eq_or_mem_deepSet (E.truncation i) hb q c with h | h
  · rw [h]; exact hx
  · exact deepSet_subset_domain E hb ht i h

def collarSet (E : PersistentCuspExterior cores) (b : ℝ) (t : ℝ) (hc : cores.start ≤ t) :
    Set (postStage F.observation t).Carrier :=
  ⋃ i, cores.map i t hc '' (⋃ q, cuspCollar (E.truncation i) q b)

theorem collar_subset_domain (E : PersistentCuspExterior cores) {b : ℝ} (hb : 2 ≤ b) {t : ℝ}
    (ht : (deepExteriorOf E hb).start ≤ t) (i : Fin cores.count) :
    (⋃ q, cuspCollar (E.truncation i) q b) ⊆ (cores.domain i t : Set (cores.model i).Carrier) := by
  intro p hp
  apply deepSet_subset_domain E hb ht i
  rw [show deepSet (E.truncation i) b = _ from deepSet_eq (E.truncation i) (by linarith)]
  exact Or.inr hp

theorem isCompact_collarSet (E : PersistentCuspExterior cores) {b : ℝ} (hb : 2 ≤ b) {t : ℝ}
    (ht : (deepExteriorOf E hb).start ≤ t) :
    IsCompact (collarSet E b t (hc_of_deep E hb ht)) := by
  refine isCompact_iUnion fun i => ?_
  refine IsCompact.image_of_continuousOn ?_
    ((continuousOn_map i t (hc_of_deep E hb ht)).mono (collar_subset_domain E hb ht i))
  exact isCompact_iUnion fun q => isCompact_cuspCollar (E.truncation i) q

theorem retr_ne_mem_collarSet (E : PersistentCuspExterior cores) {b : ℝ} (hb : 2 ≤ b) {t : ℝ}
    (ht : (deepExteriorOf E hb).start ≤ t) {p : (postStage F.observation t).Carrier}
    (hne : retr E b t (hc_of_deep E hb ht) p ≠ p) :
    p ∈ collarSet E b t (hc_of_deep E hb ht) := by
  classical
  by_contra hp
  by_cases hout : ∀ (i : Fin cores.count) (x : (cores.model i).Carrier),
      x ∈ (cores.domain i t : Set (cores.model i).Carrier) →
        cores.map i t (hc_of_deep E hb ht) x ≠ p
  · exact hne (retr_apply_out E b _ hout)
  · push Not at hout
    obtain ⟨i, x, hx, rfl⟩ := hout
    rw [retr_apply E b _ i hx] at hne
    have hρ : Truncation.rho (E.truncation i) b x ≠ x := fun h => hne (by rw [h])
    by_cases hxe : x ∈ Truncation.extSet (E.truncation i)
    · obtain ⟨q, c, rfl⟩ := mem_iUnion.mp hxe
      have hc := Truncation.exists_collar_of_rho_ne (E.truncation i) q c hρ
      exact hp (mem_iUnion.mpr ⟨i, _, mem_iUnion.mpr ⟨q, c, ⟨trivial, hc.le⟩, rfl⟩, rfl⟩)
    · exact hρ (rho_of_not_mem_ext _ b hxe)

theorem region_inter_image (E : PersistentCuspExterior cores) {b : ℝ} (hb : 2 ≤ b) {t : ℝ}
    (ht : (deepExteriorOf E hb).start ≤ t) (i : Fin cores.count) :
    E.region t ∩ cores.map i t (hc_of_deep E hb ht) '' (cores.domain i t : Set (cores.model i).Carrier) =
      (fun y : ↥(cores.domain i t) => cores.map i t (hc_of_deep E hb ht) y.1) ''
        {y | y.1 ∈ Truncation.extSet (E.truncation i)} := by
  have hEt := start_le_of_deep E hb ht
  ext p
  constructor
  · rintro ⟨hp, y, hy, rfl⟩
    refine ⟨⟨y, hy⟩, ?_, rfl⟩
    have := (mem_region_image_iff E hEt i hy).mp hp
    exact (Truncation.not_mem_interior_core_iff_mem_cuspExterior (E.truncation i) y).mp this
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, y.1, y.2, rfl⟩
    exact (mem_region_image_iff E hEt i y.2).mpr
      ((Truncation.not_mem_interior_core_iff_mem_cuspExterior (E.truncation i) y.1).mpr hy)

theorem continuousOn_retr (E : PersistentCuspExterior cores) {b : ℝ} (hb : 2 ≤ b) {t : ℝ}
    (ht : (deepExteriorOf E hb).start ≤ t) :
    ContinuousOn (retr E b t (hc_of_deep E hb ht)) (E.region t) := by
  have hc := hc_of_deep E hb ht
  intro p hp
  by_cases hpK : p ∈ collarSet E b t hc
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hpK
    obtain ⟨x, hxcol, rfl⟩ := hi
    have hxD := collar_subset_domain E hb ht i hxcol
    have hMopen := isOpen_image_domain (cores := cores) i t hc
    have hmem : cores.map i t hc x ∈ cores.map i t hc '' (cores.domain i t : Set _) :=
      ⟨x, hxD, rfl⟩
    rw [← continuousWithinAt_inter (hMopen.mem_nhds hmem), region_inter_image E hb ht i]
    have hind : _root_.Topology.IsInducing
        (fun y : ↥(cores.domain i t) => cores.map i t hc y.1) :=
      (cores.isOpenEmbedding_domainMap i t hc).isEmbedding.isInducing
    have hco : ContinuousOn (retr E b t hc)
        ((fun y : ↥(cores.domain i t) => cores.map i t hc y.1) ''
          {y | y.1 ∈ Truncation.extSet (E.truncation i)}) := by
      rw [hind.continuousOn_image_iff]
      have hfun : (retr E b t hc ∘ fun y : ↥(cores.domain i t) => cores.map i t hc y.1) =
          fun y : ↥(cores.domain i t) =>
            cores.map i t hc (Truncation.rho (E.truncation i) b y.1) :=
        funext fun y => retr_apply E b hc i y.2
      rw [hfun]
      refine (continuousOn_map (cores := cores) i t hc).comp
        ((Truncation.continuousOn_rho_ext (E.truncation i) b).comp continuous_subtype_val.continuousOn
          (fun y hy => hy)) ?_
      intro y hy
      exact rho_mem_domain E hb ht i y.2 hy
    have hxe : x ∈ Truncation.extSet (E.truncation i) := by
      have := (mem_region_image_iff E (start_le_of_deep E hb ht) i hxD).mp hp
      exact (Truncation.not_mem_interior_core_iff_mem_cuspExterior (E.truncation i) x).mp this
    exact hco _ ⟨⟨x, hxD⟩, hxe, rfl⟩
  · have hopen : IsOpen (collarSet E b t hc)ᶜ :=
      (isCompact_collarSet E hb ht).isClosed.isOpen_compl
    have hev : retr E b t hc =ᶠ[𝓝 p] id := by
      filter_upwards [hopen.mem_nhds hpK] with y hy
      by_contra hne
      exact hy (retr_ne_mem_collarSet E hb ht hne)
    have hpp : retr E b t hc p = p := by
      by_contra hne
      exact hpK (retr_ne_mem_collarSet E hb ht hne)
    exact (continuousWithinAt_id (s := E.region t) (x := p)).congr_of_eventuallyEq
      (hev.filter_mono nhdsWithin_le_nhds) hpp

theorem not_mem_intImg_deep_iff (E : PersistentCuspExterior cores) {b : ℝ} (hb : 2 ≤ b)
    (i : Fin cores.count) (x : (cores.model i).Carrier) :
    x ∉ intImg ((deepExteriorOf E hb).truncation i) ↔
      0 ≤ deepHeight (E.truncation i) b x := by
  change x ∉ intImg (deepenTruncationOf (E.truncation i) hb) ↔ _
  rw [intImg_deepen]
  simp

theorem retr_mem_region_deep (E : PersistentCuspExterior cores) {b : ℝ} (hb : 2 ≤ b) {t : ℝ}
    (ht : (deepExteriorOf E hb).start ≤ t) {p : (postStage F.observation t).Carrier}
    (hp : p ∈ E.region t) :
    retr E b t (hc_of_deep E hb ht) p ∈ (deepExteriorOf E hb).region t := by
  classical
  have hc := hc_of_deep E hb ht
  by_cases hout : ∀ (i : Fin cores.count) (x : (cores.model i).Carrier),
      x ∈ (cores.domain i t : Set (cores.model i).Carrier) → cores.map i t hc x ≠ p
  · rw [retr_apply_out E b hc hout, region_eq _ ht]
    intro hmem
    obtain ⟨i, y, hy, hyp⟩ := mem_iUnion.mp hmem
    exact hout i y (intImg_subset_domain _ ht i hy) hyp
  · push Not at hout
    obtain ⟨i, x, hx, rfl⟩ := hout
    rw [retr_apply E b hc i hx]
    have hxe : x ∈ Truncation.extSet (E.truncation i) := by
      have := (mem_region_image_iff E (start_le_of_deep E hb ht) i hx).mp hp
      exact (Truncation.not_mem_interior_core_iff_mem_cuspExterior (E.truncation i) x).mp this
    have hρD := rho_mem_domain E hb ht i hx hxe
    refine (mem_region_image_iff (deepExteriorOf E hb) ht i hρD).mpr ?_
    rw [not_mem_intImg_deep_iff]
    obtain ⟨q, c, rfl⟩ := mem_iUnion.mp hxe
    exact Truncation.deepHeight_rho_nonneg (E.truncation i) hb q c

theorem retr_eq_of_mem_region_deep (E : PersistentCuspExterior cores) {b : ℝ} (hb : 2 ≤ b)
    {t : ℝ} (ht : (deepExteriorOf E hb).start ≤ t) {p : (postStage F.observation t).Carrier}
    (hp : p ∈ (deepExteriorOf E hb).region t) :
    retr E b t (hc_of_deep E hb ht) p = p := by
  classical
  have hc := hc_of_deep E hb ht
  by_cases hout : ∀ (i : Fin cores.count) (x : (cores.model i).Carrier),
      x ∈ (cores.domain i t : Set (cores.model i).Carrier) → cores.map i t hc x ≠ p
  · exact retr_apply_out E b hc hout
  · push Not at hout
    obtain ⟨i, x, hx, rfl⟩ := hout
    rw [retr_apply E b hc i hx]
    have hxE : x ∈ Truncation.extSet (E.truncation i) := by
      have := (mem_region_image_iff E (start_le_of_deep E hb ht) i hx).mp
        (region_deep_subset E hb ht hp)
      exact (Truncation.not_mem_interior_core_iff_mem_cuspExterior (E.truncation i) x).mp this
    have h0 := (not_mem_intImg_deep_iff E hb i x).mp
      ((mem_region_image_iff (deepExteriorOf E hb) ht i hx).mp hp)
    obtain ⟨q, c, rfl⟩ := mem_iUnion.mp hxE
    rw [Truncation.rho_eq_self_of_deepHeight_nonneg (E.truncation i) hb q c h0]

def retrMap (E : PersistentCuspExterior cores) {b : ℝ} (hb : 2 ≤ b) {t : ℝ}
    (ht : (deepExteriorOf E hb).start ≤ t) :
    C(↥(E.region t), ↥((deepExteriorOf E hb).region t)) :=
  ⟨fun p => ⟨retr E b t (hc_of_deep E hb ht) p.1, retr_mem_region_deep E hb ht p.2⟩,
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_retr E hb ht)).subtype_mk _⟩

def inclMap (E : PersistentCuspExterior cores) {b : ℝ} (hb : 2 ≤ b) {t : ℝ}
    (ht : (deepExteriorOf E hb).start ≤ t) :
    C(↥((deepExteriorOf E hb).region t), ↥(E.region t)) :=
  ⟨fun p => ⟨p.1, region_deep_subset E hb ht p.2⟩,
    continuous_subtype_val.subtype_mk _⟩

theorem retrMap_comp_inclMap (E : PersistentCuspExterior cores) {b : ℝ} (hb : 2 ≤ b) {t : ℝ}
    (ht : (deepExteriorOf E hb).start ≤ t) :
    (retrMap E hb ht).comp (inclMap E hb ht) = ContinuousMap.id _ := by
  refine ContinuousMap.ext fun p => Subtype.ext ?_
  exact retr_eq_of_mem_region_deep E hb ht p.2

end Retr

end DifferentialGeometry.RicciFlow.LongTime
