module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.TraceRows
public import DifferentialGeometry.Topology.Manifold.Corner
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SeamCollar
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SeamFacesBase
public import DifferentialGeometry.Topology.Manifold.EndSliceEmbedding

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

namespace CircleBundle

variable (R : CircleBundle W)

theorem fibre_subset_iff {c : R.Base} {S : Set W.Carrier} {P : Prop}
    (h : ∀ y : R.domain, R.proj y = c → ((y : W.Carrier) ∈ S ↔ P)) : R.fibre c ⊆ S ↔ P := by
  obtain ⟨_, ⟨y, hy, rfl⟩⟩ := R.fibre_nonempty c
  constructor
  · intro hsub
    exact (h y hy).1 (hsub ⟨y, hy, rfl⟩)
  · rintro hP _ ⟨z, hz, rfl⟩
    exact (h z hz).2 hP

variable {R} in
theorem mem_cbase_iff_fibre_subset_region {c : R.Base} :
    c ∈ R.cbase ↔ R.fibre c ⊆ R.region := by
  refine ⟨R.fibre_subset_region, fun h => ?_⟩
  obtain ⟨x, hx⟩ := R.fibre_nonempty c
  exact R.mem_cbase_of_mem_fibre_region hx (h hx)

end CircleBundle

namespace Rows

variable (Rw : Rows W E)

theorem exists_open_avoid (c : Rw.circle.Base) :
    ∃ V : Set Rw.circle.Base, IsOpen V ∧ c ∈ V ∧
      ∀ f : Rw.CircleFace, c ∉ Rw.baseTrace f → Disjoint (Rw.baseTrace f) V := by
  classical
  have hfin : (Set.univ : Set Rw.CircleFace).Finite :=
    @Set.finite_univ Rw.CircleFace Rw.finite_circleFace
  have hchoose : ∀ f : Rw.CircleFace, ∃ V : Set Rw.circle.Base, IsOpen V ∧ c ∈ V ∧
      (c ∉ Rw.baseTrace f → Disjoint (Rw.baseTrace f) V) := by
    intro f
    by_cases hf : c ∉ Rw.baseTrace f
    · obtain ⟨U, V, hU, hV, hsub, hcV, hdisj⟩ :=
        (Rw.isCompact_baseTrace f).separation_of_notMem hf
      exact ⟨V, hV, hcV, fun _ => hdisj.mono_left hsub⟩
    · exact ⟨Set.univ, isOpen_univ, Set.mem_univ c, fun h => (hf h).elim⟩
  choose V hV hcV hdisj using hchoose
  refine ⟨⋂ f, V f, ?_, mem_iInter.2 hcV, ?_⟩
  · simpa using hfin.isOpen_biInter (fun i _ => hV i)
  intro f hf
  exact (hdisj f hf).mono_right (Set.iInter_subset V f)

variable {Rw} in
theorem mem_cbase_iff_of_mem_base {e : Rw.edge.EdgeEnd} {c : Rw.circle.Base}
    (hc : c ∈ Rw.labelledTubes.base e) :
    c ∈ Rw.circle.cbase ↔
      0 ≤ (Rw.labelledTubes.chart e c).1 ∧ 0 ≤ (Rw.labelledTubes.chart e c).2 := by
  rw [CircleBundle.mem_cbase_iff_fibre_subset_region]
  apply Rw.circle.fibre_subset_iff
  intro y hy
  subst hy
  exact Rw.labelledTubes.region_side hc

variable {Rw} in
theorem mem_baseTrace_vertical_iff {e : Rw.edge.EdgeEnd} {c : Rw.circle.Base}
    (hc : c ∈ Rw.labelledTubes.base e) :
    c ∈ Rw.baseTrace (.vertical e.component) ↔
      (Rw.labelledTubes.chart e c).1 = 0 ∧ 0 ≤ (Rw.labelledTubes.chart e c).2 := by
  have key : Rw.circle.fibre c ⊆ circleFaceSet Rw.slim Rw.edge (.vertical e.component) ↔
      (0 ≤ (Rw.labelledTubes.chart e c).2 ∧ (Rw.labelledTubes.chart e c).1 ≤ 0) ∧
        (0 ≤ (Rw.labelledTubes.chart e c).1 ∧ 0 ≤ (Rw.labelledTubes.chart e c).2) := by
    apply Rw.circle.fibre_subset_iff
    intro y hy
    subst hy
    change (y : W.Carrier) ∈ Rw.edge.wholeVertical e.component ↔ _
    rw [Rw.wholeVertical_eq, mem_inter_iff, Rw.labelledTubes.edge_side hc,
      Rw.labelledTubes.region_side hc]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨⟨h1, h2⟩, h3, -⟩ := key.1 h
    exact ⟨le_antisymm h2 h3, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(mem_cbase_iff_of_mem_base hc).2 ⟨h1.ge, h2⟩,
      key.2 ⟨⟨h2, h1.le⟩, h1.ge, h2⟩⟩

theorem snd_eq_zero_of_mem_baseTrace_horizontal {e : Rw.edge.EdgeEnd} {c : Rw.circle.Base}
    (hc : c ∈ Rw.labelledTubes.base e)
    (hcH : c ∈ Rw.baseTrace (.horizontal (Rw.junctions.horizontal e))) :
    (Rw.labelledTubes.chart e c).2 = 0 := by
  obtain ⟨_, ⟨y, hy, rfl⟩⟩ := Rw.circle.fibre_nonempty c
  have hyc : Rw.circle.proj y = c := hy
  have hyF := hcH.2 ⟨y, hy, rfl⟩
  have h0 := (Rw.residualSet_subset _ hyF).2
  subst hyc
  rw [Rw.labelledTubes.face_eq e y hc]
  exact h0

theorem mem_frontier_of_snd_eq_zero {e : Rw.edge.EdgeEnd} {c : Rw.circle.Base}
    (hc : c ∈ Rw.labelledTubes.base e) (hX : 0 ≤ (Rw.labelledTubes.chart e c).1)
    (hY : (Rw.labelledTubes.chart e c).2 = 0) : c ∈ frontier Rw.circle.cbase := by
  set κ := Rw.labelledTubes.chart e with hκ
  let K := κ.toOpenPartialHomeomorph
  have hsrc : c ∈ K.source := by
    change c ∈ κ.source
    rw [Rw.labelledTubes.chart_source e]
    exact hc
  have hcc : c ∈ Rw.circle.cbase := (mem_cbase_iff_of_mem_base hc).2 ⟨hX, hY.ge⟩
  refine ⟨subset_closure hcc, fun hint => ?_⟩
  have htgt : K c ∈ K.target := K.map_source hsrc
  have hline : Tendsto (fun s : ℝ => K c + ((0 : ℝ), -s)) (𝓝[>] 0) (𝓝 (K c)) := by
    have h : Tendsto (fun s : ℝ => K c + ((0 : ℝ), -s)) (𝓝 0) (𝓝 (K c + ((0 : ℝ), -0))) :=
      ((continuous_const.add (continuous_const.prodMk continuous_neg))).tendsto 0
    simp only [neg_zero, Prod.mk_zero_zero, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hsymm : Tendsto K.symm (𝓝 (K c)) (𝓝 c) := by
    have h := K.continuousAt_symm htgt
    rwa [ContinuousAt, K.left_inv hsrc] at h
  have hev1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), K c + ((0 : ℝ), -s) ∈ K.target :=
    hline.eventually (K.open_target.mem_nhds htgt)
  have hev2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), K.symm (K c + ((0 : ℝ), -s)) ∈
      interior Rw.circle.cbase ∩ K.source :=
    (hsymm.comp hline).eventually ((isOpen_interior.inter K.open_source).mem_nhds ⟨hint, hsrc⟩)
  obtain ⟨s, h1, h2, hs⟩ := (hev1.and (hev2.and self_mem_nhdsWithin)).exists
  have hspos : (0 : ℝ) < s := hs
  have hsb : K.symm (K c + ((0 : ℝ), -s)) ∈ Rw.labelledTubes.base e := by
    have h := h2.2
    change _ ∈ κ.source at h
    rw [Rw.labelledTubes.chart_source e] at h
    exact h
  have hq := ((mem_cbase_iff_of_mem_base hsb).1 (interior_subset h2.1)).2
  have hr : κ (K.symm (K c + ((0 : ℝ), -s))) = K c + ((0 : ℝ), -s) := K.right_inv h1
  rw [hr] at hq
  have : (K c).2 = 0 := hY
  simp only [Prod.snd_add, this, zero_add] at hq
  linarith

theorem exists_corner_atlas (e : Rw.edge.EdgeEnd) :
    ∃ V : TopologicalSpace.Opens Rw.circle.Base, Rw.junctions.rimBase e.1 ∈ V ∧
      (V : Set Rw.circle.Base) ⊆ Rw.labelledTubes.base e ∧
      (∀ c ∈ V, c ∈ Rw.circle.cbase ↔
        0 ≤ (Rw.labelledTubes.chart e c).1 ∧ 0 ≤ (Rw.labelledTubes.chart e c).2) ∧
      (∀ c ∈ V, c ∈ Rw.baseTrace (.vertical e.component) ↔
        c ∈ Rw.circle.cbase ∧ (Rw.labelledTubes.chart e c).1 = 0) ∧
      (∀ c ∈ V, c ∈ Rw.baseTrace (.horizontal (Rw.junctions.horizontal e)) ↔
        c ∈ Rw.circle.cbase ∧ (Rw.labelledTubes.chart e c).2 = 0) ∧
      ∀ f : Rw.CircleFace, f ≠ .vertical e.component →
        f ≠ .horizontal (Rw.junctions.horizontal e) →
        Disjoint (Rw.baseTrace f) (V : Set Rw.circle.Base) := by
  obtain ⟨V₀, hV₀, hcV₀, havoid⟩ := Rw.exists_open_avoid (Rw.junctions.rimBase e.1)
  refine ⟨⟨V₀ ∩ Rw.labelledTubes.base e, hV₀.inter (Rw.labelledTubes.base e).isOpen⟩,
    ⟨hcV₀, Rw.labelledTubes.rimBase_mem e⟩, inter_subset_right, ?_, ?_, ?_, ?_⟩
  · exact fun c hc => mem_cbase_iff_of_mem_base hc.2
  · intro c hc
    rw [mem_baseTrace_vertical_iff hc.2, mem_cbase_iff_of_mem_base hc.2]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1.ge, h2⟩, h1⟩
    · rintro ⟨⟨-, h2⟩, h1⟩
      exact ⟨h1, h2⟩
  · intro c hc
    constructor
    · intro hcH
      exact ⟨hcH.1, Rw.snd_eq_zero_of_mem_baseTrace_horizontal hc.2 hcH⟩
    · rintro ⟨hcc, hY⟩
      have hX := ((mem_cbase_iff_of_mem_base hc.2).1 hcc).1
      rcases hX.lt_or_eq with hX | hX
      · obtain ⟨g, hg⟩ := Rw.exists_mem_baseTrace
          (Rw.mem_frontier_of_snd_eq_zero hc.2 hX.le hY)
        by_cases hg0 : Rw.junctions.rimBase e.1 ∈ Rw.baseTrace g
        · have hg' : g ∈ ({.vertical e.component, .horizontal (Rw.junctions.horizontal e)} :
              Set Rw.CircleFace) := by
            rw [← Rw.labels_rimBase_eq e]
            exact hg0
          rcases hg' with rfl | rfl
          · exact absurd ((mem_baseTrace_vertical_iff hc.2).1 hg).1 hX.ne'
          · exact hg
        · exact absurd hc.1 (Set.disjoint_left.1 (havoid g hg0) hg)
      · have hκ : Rw.labelledTubes.chart e c =
            Rw.labelledTubes.chart e (Rw.junctions.rimBase e.1) := by
          rw [Rw.labelledTubes.chart_center e]
          exact Prod.ext hX.symm hY
        have hsrc : ∀ c' ∈ Rw.labelledTubes.base e, c' ∈ (Rw.labelledTubes.chart e).source :=
          fun c' hc' => by rw [Rw.labelledTubes.chart_source e]; exact hc'
        have hceq : c = Rw.junctions.rimBase e.1 :=
          (Rw.labelledTubes.chart e).toPartialEquiv.injOn (hsrc c hc.2)
            (hsrc _ (Rw.labelledTubes.rimBase_mem e)) hκ
        rw [hceq]
        exact Rw.rimBase_mem_baseTrace_horizontal e
  · intro f hfV hfH
    refine (havoid f fun h0 => ?_).mono_right inter_subset_left
    have hf' : f ∈ ({.vertical e.component, .horizontal (Rw.junctions.horizontal e)} :
        Set Rw.CircleFace) := by
      rw [← Rw.labels_rimBase_eq e]
      exact h0
    rcases hf' with h | h
    · exact hfV h
    · exact hfH h

theorem ncard_labels_rimBase (e : Rw.edge.EdgeEnd) :
    {f : Rw.CircleFace | Rw.junctions.rimBase e.1 ∈ Rw.baseTrace f}.ncard = 2 := by
  rw [Rw.labels_rimBase_eq e, ncard_pair (by simp)]

theorem false_of_single_label_at_corner (e : Rw.edge.EdgeEnd)
    {U : TopologicalSpace.Opens Rw.circle.Base} (hcU : Rw.junctions.rimBase e.1 ∈ U)
    {φ : Rw.circle.Base → ℝ} (hφ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ φ U)
    (hφ0 : φ (Rw.junctions.rimBase e.1) = 0)
    (hdφ : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) φ (Rw.junctions.rimBase e.1) ≠ 0)
    (hcb : ∀ c ∈ U, c ∈ Rw.circle.cbase ↔ φ c ≤ 0) : False := by
  exact DifferentialGeometry.Topology.Manifold.false_of_single_label_at_corner hcU hφ hφ0 hdφ hcb
    (by rw [Rw.labelledTubes.chart_source e]; exact Rw.labelledTubes.rimBase_mem e)
    (Rw.labelledTubes.chart_center e)
    (fun y hy => by
      rw [Rw.labelledTubes.chart_source e] at hy
      exact mem_cbase_iff_of_mem_base hy)

variable {Rw} in
theorem mem_localFaces_iff_mem_baseTrace {c : Rw.circle.Base} (hc : c ∈ frontier Rw.circle.cbase)
    {U : TopologicalSpace.Opens Rw.circle.Base} (hcU : c ∈ U) {L : Finset Rw.CircleFace}
    {φ : Rw.CircleFace → Rw.circle.Base → ℝ} (hL1 : 1 ≤ L.card)
    (hφ : ∀ f ∈ L, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (φ f) U ∧ φ f c = 0 ∧
      {c' | c' ∈ U ∧ c' ∈ Rw.circle.cbase ∧ φ f c' = 0} =
        {c' | c' ∈ U ∧ c' ∈ Rw.circle.cbase ∧
          Rw.circle.fibre c' ⊆ circleFaceSet Rw.slim Rw.edge f})
    (hsurj : Surjective fun w : TangentSpace (𝓡 2) c =>
      fun f : L => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (φ f) c w)
    (hcb : Rw.circle.cbase ∩ U = {c' | c' ∈ U ∧ ∀ f ∈ L, φ f c' ≤ 0}) {f : Rw.CircleFace} :
    f ∈ L ↔ c ∈ Rw.baseTrace f := by
  refine ⟨fun hf => Rw.mem_baseTrace_of_localFace hc hcU (hφ f hf).2.1 (hφ f hf).2.2, ?_⟩
  intro hcf
  by_contra hfL
  obtain ⟨g, hg⟩ := Finset.card_pos.1 (by omega : 0 < L.card)
  have hcg : c ∈ Rw.baseTrace g :=
    Rw.mem_baseTrace_of_localFace hc hcU (hφ g hg).2.1 (hφ g hg).2.2
  have hfg : f ≠ g := fun h => hfL (h ▸ hg)
  obtain ⟨e, rfl, -⟩ := Rw.label_classification hcf hcg hfg
  have hlab : ∀ h ∈ L, h = g := by
    intro h hh
    by_contra hhg
    have hch := Rw.mem_baseTrace_of_localFace hc hcU (hφ h hh).2.1 (hφ h hh).2.2
    have hfh : f ≠ h := fun h' => hfL (h' ▸ hh)
    have hs : ({f, g, h} : Set Rw.CircleFace) ⊆
        {.vertical e.component, .horizontal (Rw.junctions.horizontal e)} := by
      rw [← Rw.labels_rimBase_eq e]
      rintro x (rfl | rfl | rfl)
      · exact hcf
      · exact hcg
      · exact hch
    have hcard := ncard_le_ncard hs (toFinite _)
    rw [ncard_insert_of_notMem (by simp [hfg, hfh]), ncard_pair (Ne.symm hhg)] at hcard
    have := ncard_insert_le (CircleFaceLabel.vertical e.component : Rw.CircleFace)
      {(.horizontal (Rw.junctions.horizontal e) : Rw.CircleFace)}
    rw [ncard_singleton] at this
    omega
  have hdφ : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (φ g) (Rw.junctions.rimBase e.1) ≠ 0 := by
    intro h0
    obtain ⟨w, hw⟩ := hsurj (fun _ => 1)
    have h1 := congrFun hw ⟨g, hg⟩
    simp only [h0, zero_apply] at h1
    have h1' : (0 : ℝ) = 1 := h1
    norm_num at h1'
  refine Rw.false_of_single_label_at_corner e hcU (hφ g hg).1 (hφ g hg).2.1 hdφ ?_
  intro c' hc'
  constructor
  · intro hc'c
    have h : c' ∈ {c' | c' ∈ U ∧ ∀ f ∈ L, φ f c' ≤ 0} := by
      rw [← hcb]
      exact ⟨hc'c, hc'⟩
    exact h.2 g hg
  · intro hle
    have h : c' ∈ {c' | c' ∈ U ∧ ∀ f ∈ L, φ f c' ≤ 0} :=
      ⟨hc', fun h hh => (hlab h hh) ▸ hle⟩
    rw [← hcb] at h
    exact h.1

theorem labelled_baseTrace_atlas {c : Rw.circle.Base} (hc : c ∈ frontier Rw.circle.cbase) :
    ∃ U : TopologicalSpace.Opens Rw.circle.Base, c ∈ U ∧
      ∃ (L : Finset Rw.CircleFace) (φ : Rw.CircleFace → Rw.circle.Base → ℝ),
        (∀ f, f ∈ L ↔ c ∈ Rw.baseTrace f) ∧ 1 ≤ L.card ∧ L.card ≤ 2 ∧
        (∀ f ∈ L, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (φ f) U ∧ φ f c = 0 ∧
          Rw.baseTrace f ∩ U = {c' | c' ∈ U ∧ c' ∈ Rw.circle.cbase ∧ φ f c' = 0}) ∧
        (Surjective fun w : TangentSpace (𝓡 2) c =>
          fun f : L => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (φ f) c w) ∧
        Rw.circle.cbase ∩ U = {c' | c' ∈ U ∧ ∀ f ∈ L, φ f c' ≤ 0} ∧
        ∀ f, f ∉ L → Disjoint (Rw.baseTrace f) (U : Set Rw.circle.Base) := by
  obtain ⟨U, hcU, L, φ, hL1, hL2, hφ, hsurj, hcb⟩ := Rw.junctions.local_faces c hc
  have hmem : ∀ f, f ∈ L ↔ c ∈ Rw.baseTrace f := fun _ =>
    mem_localFaces_iff_mem_baseTrace hc hcU hL1 hφ hsurj hcb
  obtain ⟨V, hV, hcV, havoid⟩ := Rw.exists_open_avoid c
  refine ⟨⟨U ∩ V, U.isOpen.inter hV⟩, ⟨hcU, hcV⟩, L, φ, hmem, hL1, hL2, ?_, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨hsm, h0, heq⟩ := hφ f hf
    refine ⟨hsm.mono inter_subset_left, h0, ?_⟩
    ext c'
    constructor
    · rintro ⟨⟨hc'c, hc'S⟩, hc'U, hc'V⟩
      have h : c' ∈ {c' | c' ∈ U ∧ c' ∈ Rw.circle.cbase ∧
          Rw.circle.fibre c' ⊆ circleFaceSet Rw.slim Rw.edge f} := ⟨hc'U, hc'c, hc'S⟩
      rw [← heq] at h
      exact ⟨⟨hc'U, hc'V⟩, hc'c, h.2.2⟩
    · rintro ⟨⟨hc'U, hc'V⟩, hc'c, h0'⟩
      have h : c' ∈ {c' | c' ∈ U ∧ c' ∈ Rw.circle.cbase ∧ φ f c' = 0} := ⟨hc'U, hc'c, h0'⟩
      rw [heq] at h
      exact ⟨⟨hc'c, h.2.2⟩, hc'U, hc'V⟩
  · exact hsurj
  · ext c'
    constructor
    · rintro ⟨hc'c, hc'U, hc'V⟩
      have h : c' ∈ Rw.circle.cbase ∩ U := ⟨hc'c, hc'U⟩
      rw [hcb] at h
      exact ⟨⟨hc'U, hc'V⟩, h.2⟩
    · rintro ⟨⟨hc'U, hc'V⟩, hle⟩
      have h : c' ∈ {c' | c' ∈ U ∧ ∀ f ∈ L, φ f c' ≤ 0} := ⟨hc'U, hle⟩
      rw [← hcb] at h
      exact ⟨h.1, hc'U, hc'V⟩
  · intro f hf
    exact (havoid f fun h => hf ((hmem f).2 h)).mono_right inter_subset_right

theorem baseTrace_inter_eq_zero_of_single {U : TopologicalSpace.Opens Rw.circle.Base} {f : Rw.CircleFace}
    {φ : Rw.circle.Base → ℝ}
    (hcb : Rw.circle.cbase ∩ U = {c' | c' ∈ U ∧ φ c' ≤ 0})
    (heq : Rw.baseTrace f ∩ U = {c' | c' ∈ U ∧ c' ∈ Rw.circle.cbase ∧ φ c' = 0}) :
    Rw.baseTrace f ∩ U = {c' | c' ∈ U ∧ φ c' = 0} := by
  rw [heq]
  ext c'
  constructor
  · rintro ⟨hU, -, h0⟩
    exact ⟨hU, h0⟩
  · rintro ⟨hU, h0⟩
    have h : c' ∈ {c' | c' ∈ U ∧ φ c' ≤ 0} := ⟨hU, h0.le⟩
    rw [← hcb] at h
    exact ⟨hU, h.1, h0⟩

end Rows

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

section SeamFacesSeams

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology


namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

theorem exists_endSliceParam_sphere (P : PieceEmbedding W) (m : SlimModel P) (b : Bool)
    (hm : slimModelIsInterval m) (hshape : slimModelEndShape m = .sphere)
    (hsub : P.map '' slimModelEnd m b ⊆ W.interior) :
    ∃ g : ClosureSphere.{u} → W.Carrier, IsSmoothEmbedding (𝓡 2) W.model ∞ g ∧
      range g = P.map '' slimModelEnd m b := by
  cases m with
  | sphereInterval e =>
    have hrange : (range fun z => P.map (e (z, iccEnd b))) =
        P.map '' slimModelEnd (SlimModel.sphereInterval e) b := by
      change _ = P.map '' range fun z => e (z, iccEnd b)
      rw [← range_comp]
      rfl
    refine ⟨_, DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_endSlice P e b fun z => hsub ?_, hrange⟩
    rw [← hrange]
    exact ⟨z, rfl⟩
  | torusInterval e => cases hshape
  | overCircle p hp hsub' fib hcl => exact hm.elim

theorem exists_endSliceParam_torus (P : PieceEmbedding W) (m : SlimModel P) (b : Bool)
    (hm : slimModelIsInterval m) (hshape : slimModelEndShape m = .torus)
    (hsub : P.map '' slimModelEnd m b ⊆ W.interior) :
    ∃ g : Torus → W.Carrier, IsSmoothEmbedding torusModel W.model ∞ g ∧
      range g = P.map '' slimModelEnd m b := by
  cases m with
  | sphereInterval e => cases hshape
  | torusInterval e =>
    have hrange : (range fun t => P.map (e (t, iccEnd b))) =
        P.map '' slimModelEnd (SlimModel.torusInterval e) b := by
      change _ = P.map '' range fun t => e (t, iccEnd b)
      rw [← range_comp]
      rfl
    refine ⟨_, DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_endSlice P e b fun z => hsub ?_, hrange⟩
    rw [← hrange]
    exact ⟨z, rfl⟩
  | overCircle p hp hsub' fib hcl => cases hshape

namespace Rows

variable (Rw : Rows W E)

theorem exists_sharedParam_sphere (σ : Rw.SharedFace) (hσ : Rw.sharedShape σ = .sphere) :
    ∃ g : ClosureSphere.{u} → W.Carrier, IsSmoothEmbedding (𝓡 2) W.model ∞ g ∧
      range g = Rw.sharedSet σ :=
  exists_endSliceParam_sphere (Rw.slim.piece σ.1.1.1) (Rw.slim.model σ.1.1.1) σ.1.1.2 σ.1.2
    hσ (Rw.sharedSet_subset_interior σ)

theorem exists_sharedParam_torus (σ : Rw.SharedFace) (hσ : Rw.sharedShape σ = .torus) :
    ∃ g : Torus → W.Carrier, IsSmoothEmbedding torusModel W.model ∞ g ∧
      range g = Rw.sharedSet σ :=
  exists_endSliceParam_torus (Rw.slim.piece σ.1.1.1) (Rw.slim.model σ.1.1.1) σ.1.1.2 σ.1.2
    hσ (Rw.sharedSet_subset_interior σ)

theorem exists_neighbourFn (σ : Rw.SharedFace) :
    ∃ (U : TopologicalSpace.Opens W.Carrier) (f : W.Carrier → ℝ),
      (U : Set W.Carrier) ⊆ W.interior ∧ ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ f U ∧
      Rw.sharedSet σ ⊆ U ∧ (∀ x ∈ Rw.sharedSet σ, f x = 0) ∧
      (∀ x ∈ Rw.sharedSet σ, mfderiv W.model 𝓘(ℝ, ℝ) f x ≠ 0) ∧
      ∀ x ∈ (U : Set W.Carrier),
        (x ∈ Rw.slim.rowSet (Rw.neighbourIndex (Rw.sharedNeighbour σ)) ↔ f x ≤ 0) := by
  rw [Rw.sharedSet_eq_neighbourSet σ]
  rcases Rw.sharedNeighbour σ with ⟨i, A⟩ | ⟨b, A, hA⟩
  · have hlev : ∀ x ∈ neighbourSet (Sum.inl ⟨i, A⟩ : NeighbourFace Rw.zero Rw.cusp),
        Rw.zero.ratio i x = 0 := by
      intro x hx
      have hb : x ∈ pieceBoundary (Rw.zero.piece i) := image_mono A.subset hx
      rw [Rw.zero.boundary_eq i] at hb
      exact hb
    refine ⟨Rw.zero.near i, Rw.zero.ratio i, Rw.zero.near_interior i,
      (Rw.zero.ratio_smooth i).contMDiffOn, fun x hx => Rw.zero.zero_subset_near i (hlev x hx),
      hlev, fun x hx => Rw.zero.ratio_regular i x (hlev x hx), fun x _ => ?_⟩
    change x ∈ range (Rw.zero.piece i).map ↔ _
    rw [Rw.zero.range_eq i]
    rfl
  · have hset : neighbourSet (Sum.inr ⟨b, A, hA⟩ : NeighbourFace Rw.zero Rw.cusp) =
        {x | x ∈ Rw.cusp.near b ∧ Rw.cusp.cuspFn b x = 0} := by
      change (Rw.cusp.piece b).map '' A.1 = _
      rw [hA, Rw.cusp.internalModelFace_eq b, ← Rw.cusp.internal_eq b, ← range_comp]
      rfl
    rw [hset]
    refine ⟨Rw.cusp.near b, Rw.cusp.cuspFn b, Rw.cusp.near_interior b, Rw.cusp.fn_smooth b,
      fun x hx => hx.1, fun x hx => hx.2, fun x hx => Rw.cusp.fn_regular b x hx.1 hx.2,
      fun x hx => ?_⟩
    change x ∈ range (Rw.cusp.piece b).map ↔ _
    have h := Set.ext_iff.mp (Rw.cusp.near_eq b) x
    constructor
    · intro hx'
      exact (h.mp ⟨hx', hx⟩).2
    · intro hx'
      exact (h.mpr ⟨hx, hx'⟩).1

theorem sharedSet_disjoint_rowSet (σ : Rw.SharedFace) (a : Rw.slim.RowIndex)
    (h1 : a ≠ Rw.slimIndex σ) (h2 : a ≠ Rw.neighbourIndex (Rw.sharedNeighbour σ)) :
    Disjoint (Rw.sharedSet σ) (Rw.slim.rowSet a) := by
  have hslim : Rw.sharedSet σ ⊆ range (Rw.slim.piece σ.1.1.1).map :=
    Rw.slim.endSet_subset σ.1
  have hnb : Rw.sharedSet σ ⊆ Rw.slim.rowSet (Rw.neighbourIndex (Rw.sharedNeighbour σ)) := by
    rw [Rw.sharedSet_eq_neighbourSet σ]
    exact Rw.neighbourSet_subset _
  rcases a with i' | b' | j'
  · revert hnb h2
    rcases Rw.sharedNeighbour σ with ⟨i, A⟩ | ⟨b, A, hA⟩ <;> intro hnb h2
    · have hii : i ≠ i' := fun h => h2 (by subst h; rfl)
      exact Disjoint.mono_left hnb (Rw.zero.disjoint hii)
    · exact Disjoint.mono_left hnb (Rw.junctions.zero_cusp_disjoint i' b).symm
  · revert hnb h2
    rcases Rw.sharedNeighbour σ with ⟨i, A⟩ | ⟨b, A, hA⟩ <;> intro hnb h2
    · exact Disjoint.mono_left hnb (Rw.junctions.zero_cusp_disjoint i b')
    · have hbb : b ≠ b' := fun h => h2 (by subst h; rfl)
      exact Disjoint.mono_left hnb (Rw.cusp.disjoint hbb)
  · have hjj : σ.1.1.1 ≠ j' := fun h => h1 (by rw [← h]; rfl)
    exact (Rw.slim.disjoint hjj).mono_left hslim

theorem exists_safeOpen (σ : Rw.SharedFace) (Nσ : TopologicalSpace.Opens W.Carrier)
    (hσN : Rw.sharedSet σ ⊆ Nσ) :
    ∃ V : Set W.Carrier, IsOpen V ∧ Rw.sharedSet σ ⊆ V ∧ closure V ⊆ Nσ ∧
      ∀ a, a ≠ Rw.slimIndex σ → a ≠ Rw.neighbourIndex (Rw.sharedNeighbour σ) →
        Disjoint V (Rw.slim.rowSet a) := by
  classical
  let K : Set W.Carrier := ⋃ (a : Rw.slim.RowIndex)
    (_ : a ≠ Rw.slimIndex σ ∧ a ≠ Rw.neighbourIndex (Rw.sharedNeighbour σ)), Rw.slim.rowSet a
  have hrow : ∀ a, IsClosed (Rw.slim.rowSet a) := by
    rintro (i | b | j)
    · exact (Rw.zero.piece i).isClosed_range
    · exact (Rw.cusp.piece b).isClosed_range
    · exact (Rw.slim.piece j).isClosed_range
  have hK : IsClosed K := isClosed_iUnion_of_finite fun a => isClosed_iUnion_of_finite fun _ => hrow a
  have hσK : Disjoint (Rw.sharedSet σ) K :=
    disjoint_iUnion_right.2 fun a => disjoint_iUnion_right.2 fun ha =>
      Rw.sharedSet_disjoint_rowSet σ a ha.1 ha.2
  have hO : IsOpen ((Nσ : Set W.Carrier) ∩ Kᶜ) := Nσ.isOpen.inter hK.isOpen_compl
  have hsub : Rw.sharedSet σ ⊆ (Nσ : Set W.Carrier) ∩ Kᶜ :=
    fun x hx => ⟨hσN hx, fun hxK => Set.disjoint_left.1 hσK hx hxK⟩
  obtain ⟨V, hV, hσV, hcl⟩ := normal_exists_closure_subset
    (Rw.isCompact_sharedSet σ).isClosed hO hsub
  refine ⟨V, hV, hσV, hcl.trans inter_subset_left, fun a h1 h2 => Set.disjoint_left.2 ?_⟩
  intro x hxV hxa
  exact (hcl (subset_closure hxV)).2 (mem_iUnion₂.2 ⟨a, ⟨h1, h2⟩, hxa⟩)

theorem mem_slimRow_of_pos (σ : Rw.SharedFace) {N : Rw.SharedFace → TopologicalSpace.Opens W.Carrier}
    (hN : SharedSafe Rw N) {V : Set W.Carrier} (hVN : closure V ⊆ N σ)
    (hVrow : ∀ a, a ≠ Rw.slimIndex σ → a ≠ Rw.neighbourIndex (Rw.sharedNeighbour σ) →
      Disjoint V (Rw.slim.rowSet a))
    {x : W.Carrier} (hxV : x ∈ V)
    (hxnb : x ∉ Rw.slim.rowSet (Rw.neighbourIndex (Rw.sharedNeighbour σ))) :
    x ∈ Rw.slim.rowSet (Rw.slimIndex σ) := by
  have hcov : x ∈ ⋃ a, allPieces Rw.slim Rw.edge Rw.circle a := by
    rw [Rw.junctions.cover]
    exact mem_univ x
  obtain ⟨a, ha⟩ := mem_iUnion.1 hcov
  have hxN : x ∈ closure (N σ : Set W.Carrier) := subset_closure (hVN (subset_closure hxV))
  rcases a with r | _ | _
  · by_cases h1 : r = Rw.slimIndex σ
    · rw [← h1]
      exact ha
    · by_cases h2 : r = Rw.neighbourIndex (Rw.sharedNeighbour σ)
      · rw [h2] at ha
        exact (hxnb ha).elim
      · exact (Set.disjoint_left.1 (hVrow r h1 h2) hxV ha).elim
  · exact (Set.disjoint_left.1 (hN.off_region σ) hxN ha).elim
  · exact (Set.disjoint_left.1 (hN.off_edge σ) hxN ha).elim

theorem exists_sphereSeam (N : Rw.SharedFace → TopologicalSpace.Opens W.Carrier)
    (hN : SharedSafe Rw N) (σ : Rw.SharedFace) (hσ : Rw.sharedShape σ = .sphere) :
    ∃ (Sm : SphereSeam W) (g : ClosureSphere.{u} → W.Carrier),
      IsSmoothEmbedding (𝓡 2) W.model ∞ g ∧ (∀ z, Sm.collar (z, 0) = g z) ∧
      range g = Rw.sharedSet σ ∧
      (∀ z s, s ≤ 0 → -1 < s →
        Sm.collar (z, s) ∈ Rw.slim.rowSet (Rw.neighbourIndex (Rw.sharedNeighbour σ))) ∧
      (∀ z s, 0 ≤ s → s < 1 → Sm.collar (z, s) ∈ Rw.slim.rowSet (Rw.slimIndex σ)) ∧
      closure Sm.collar.target ⊆ (N σ : Set W.Carrier) := by
  obtain ⟨g, hg, hgr⟩ := Rw.exists_sharedParam_sphere σ hσ
  obtain ⟨U, f, hU, hf, hσU, hlev, hreg, hside⟩ := Rw.exists_neighbourFn σ
  obtain ⟨V, hV, hσV, hVN, hVrow⟩ := Rw.exists_safeOpen σ (N σ) (hN.face_subset σ)
  obtain ⟨δ, hδ, Sm, htgt, hzero, hval⟩ := exists_sphereSeam_of_regular_level W U hU f 0 hf g hg
    (hgr ▸ hσU) (fun z => hlev _ (hgr ▸ mem_range_self z))
    (fun z => hreg _ (hgr ▸ mem_range_self z)) V hV (hgr ▸ hσV)
  have hsrc : ∀ z (s : ℝ), -1 < s → s < 1 → (z, s) ∈ Sm.collar.source := by
    intro z s h1 h2
    rw [Sm.source_eq]
    exact ⟨mem_univ _, h1, h2⟩
  refine ⟨Sm, g, hg, hzero, hgr, fun z s hs0 hs1 => ?_, fun z s hs0 hs1 => ?_, ?_⟩
  · have hmem := Sm.collar.map_source (hsrc z s hs1 (by linarith))
    refine (hside _ (htgt hmem).2).2 ?_
    rw [hval _ (Sm.source_eq ▸ hsrc z s hs1 (by linarith))]
    nlinarith
  · rcases hs0.eq_or_lt with rfl | hpos
    · rw [hzero]
      have hgz : g z ∈ Rw.sharedSet σ := hgr ▸ mem_range_self z
      exact Rw.slim.endSet_subset σ.1 hgz
    · have hmem := Sm.collar.map_source (hsrc z s (by linarith) hs1)
      refine mem_slimRow_of_pos Rw σ hN hVN hVrow (htgt hmem).1 fun hnb => ?_
      have hle := (hside _ (htgt hmem).2).1 hnb
      rw [hval _ (Sm.source_eq ▸ hsrc z s (by linarith) hs1)] at hle
      nlinarith
  · exact (closure_mono fun y hy => (htgt hy).1).trans hVN

theorem exists_torusSeam (N : Rw.SharedFace → TopologicalSpace.Opens W.Carrier)
    (hN : SharedSafe Rw N) (σ : Rw.SharedFace) (hσ : Rw.sharedShape σ = .torus) :
    ∃ (Sm : TorusSeam W) (g : Torus → W.Carrier),
      IsSmoothEmbedding torusModel W.model ∞ g ∧ (∀ t, Sm.collar (t, 0) = g t) ∧
      range g = Rw.sharedSet σ ∧
      (∀ t s, -1 < s → s ≤ 0 →
        Sm.collar (t, s) ∈ Rw.slim.rowSet (Rw.neighbourIndex (Rw.sharedNeighbour σ))) ∧
      (∀ t s, 0 ≤ s → s < 1 → Sm.collar (t, s) ∈ Rw.slim.rowSet (Rw.slimIndex σ)) ∧
      closure Sm.collar.target ⊆ (N σ : Set W.Carrier) := by
  obtain ⟨g, hg, hgr⟩ := Rw.exists_sharedParam_torus σ hσ
  obtain ⟨U, f, hU, hf, hσU, hlev, hreg, hside⟩ := Rw.exists_neighbourFn σ
  obtain ⟨V, hV, hσV, hVN, hVrow⟩ := Rw.exists_safeOpen σ (N σ) (hN.face_subset σ)
  have hgU : range g ⊆ U := hgr ▸ hσU
  have hU' : (W.pieceInterior U : Set W.Carrier) = U := Set.inter_eq_left.mpr hU
  obtain ⟨V₀, hV₀, hgV₀, hiso⟩ := exists_isolating_open_of_regular_level (by simp) W U f 0
    (hf.mono fun x hx => hx.1) g hg (fun x hx => ⟨hgU hx, hU (hgU hx)⟩)
    (fun t => hlev _ (hgr ▸ mem_range_self t)) (fun t => hreg _ (hgr ▸ mem_range_self t))
  obtain ⟨δ, hδ, Sm, htgt, hzero, hval⟩ := exists_torusSeam_of_regular_level W U hU f 0 hf g hg
    hgU (fun t => hlev _ (hgr ▸ mem_range_self t)) (fun t => hreg _ (hgr ▸ mem_range_self t))
    ⟨V₀, hV₀, hgV₀, fun x hx hfx => hiso x ⟨hx.1, hU'.symm ▸ hx.2⟩ hfx⟩ V hV (hgr ▸ hσV)
  have hsrc : ∀ t (s : ℝ), -1 < s → s < 1 → (t, s) ∈ Sm.collar.source := by
    intro t s h1 h2
    rw [Sm.source_eq]
    exact ⟨h1, h2⟩
  refine ⟨Sm, g, hg, hzero, hgr, fun t s hs1 hs0 => ?_, fun t s hs0 hs1 => ?_, ?_⟩
  · have hmem := Sm.collar.map_source (hsrc t s hs1 (by linarith))
    refine (hside _ (htgt hmem).2).2 ?_
    rw [hval _ (Sm.source_eq ▸ hsrc t s hs1 (by linarith))]
    nlinarith
  · rcases hs0.eq_or_lt with rfl | hpos
    · rw [hzero]
      have hgt : g t ∈ Rw.sharedSet σ := hgr ▸ mem_range_self t
      exact Rw.slim.endSet_subset σ.1 hgt
    · have hmem := Sm.collar.map_source (hsrc t s (by linarith) hs1)
      refine mem_slimRow_of_pos Rw σ hN hVN hVrow (htgt hmem).1 fun hnb => ?_
      have hle := (hside _ (htgt hmem).2).1 hnb
      rw [hval _ (Sm.source_eq ▸ hsrc t s (by linarith) hs1)] at hle
      nlinarith
  · exact (closure_mono fun y hy => (htgt hy).1).trans hVN

end Rows

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

end

end SeamFacesSeams
