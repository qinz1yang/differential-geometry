module

public import Mathlib.Order.Interval.Set.OrdConnected
public import DifferentialGeometry.Topology.Connected.TerminalCollarStrip
public import DifferentialGeometry.Topology.Embedding.GraphCollarCover
public import DifferentialGeometry.Topology.Embedding.ProductChartInwardSegment

@[expose] public section

noncomputable section
open Set Topology

namespace DifferentialGeometry.Topology.GraphCollar

private theorem signed_interval_mem {B : Set ℝ} (hB : B.OrdConnected)
    (sigma : ℝ) (hsigma : sigma = 1 ∨ sigma = -1) {a b t : ℝ}
    (ha : sigma * a ∈ B) (hb : sigma * b ∈ B) (ht : a ≤ t ∧ t ≤ b) :
    sigma * t ∈ B := by
  rcases hsigma with rfl | rfl
  · simp only [one_mul] at *
    exact hB.out ha hb ht
  · apply hB.out hb ha
    constructor <;> linarith only [ht.1, ht.2]

theorem between_subset_controlled_of_graph_collars
    {X Y N : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace N] [CompactSpace N] [Nonempty N]
    (f : X → Y) (hf : Continuous f) (hinj : Function.Injective f)
    (P0 K0 Q0 P1 K1 Q1 : Set X)
    (hP0 : IsClosed P0) (hK0 : IsClosed K0) (hQ0 : IsClosed Q0)
    (hP1 : IsClosed P1) (hK1 : IsClosed K1) (hQ1 : IsClosed Q1)
    (hcover0 : P0 ∪ K0 ∪ Q0 = univ) (hcover1 : P1 ∪ K1 ∪ Q1 = univ)
    (hdisj0 : Disjoint P0 Q0) (hdisj1 : Disjoint P1 Q1)
    (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens Y)
    (Phi : O ≃ₜ V)
    (sigma : ℝ) (hsigma : sigma = 1 ∨ sigma = -1)
    (a b c d : N → ℝ) (ha : Continuous a) (hd : Continuous d)
    (hab : ∀ p, a p < b p) (hbc : ∀ p, b p < c p) (hcd : ∀ p, c p < d p)
    (B : Set ℝ) (hB : B.OrdConnected)
    (hBa : ∀ p, sigma * a p ∈ B) (hBd : ∀ p, sigma * d p ∈ B)
    (hsource : ∀ p : N, ∀ t ∈ B, (p, sigma * t) ∈ O)
    (himage0 : f '' K0 = (fun x : O => (Phi x : Y)) ''
      ((Subtype.val : O → N × ℝ) ⁻¹' {x : N × ℝ | a x.1 ≤ x.2 ∧ x.2 ≤ b x.1}))
    (himage1 : f '' K1 = (fun x : O => (Phi x : Y)) ''
      ((Subtype.val : O → N × ℝ) ⁻¹' {x : N × ℝ | c x.1 ≤ x.2 ∧ x.2 ≤ d x.1}))
    (hleft : (fun x : O => (Phi x : Y)) ''
      ((Subtype.val : O → N × ℝ) ⁻¹' range (fun p : N => (p, a p))) ⊆ f '' (P0 ∩ K0))
    (hright : (fun x : O => (Phi x : Y)) ''
      ((Subtype.val : O → N × ℝ) ⁻¹' range (fun p : N => (p, d p))) ⊆ f '' (K1 ∩ Q1)) :
    (interior P0)ᶜ ∩ (interior Q1)ᶜ ⊆
      f ⁻¹' ((fun x : O => (Phi x : Y)) ''
        ((Subtype.val : O → N × ℝ) ⁻¹' {x : N × ℝ | sigma * x.2 ∈ B})) := by
  obtain ⟨p0, _, hmin⟩ := isCompact_univ.exists_isMinOn
    (univ_nonempty : (univ : Set N).Nonempty) ha.continuousOn
  obtain ⟨p1, _, hmax⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty : (univ : Set N).Nonempty) hd.continuousOn
  have hsig : sigma * sigma = 1 := by
    rcases hsigma with rfl | rfl <;> norm_num
  have htrunc : (univ : Set N) ×ˢ Icc (a p0) (d p1) ⊆ O := by
    rintro x ⟨_, hx⟩
    have hs : sigma * x.2 ∈ B :=
      signed_interval_mem hB sigma hsigma (hBa p0) (hBd p1) hx
    have hpoint := hsource x.1 (sigma * x.2) hs
    have heq : sigma * (sigma * x.2) = x.2 := by
      rw [← mul_assoc, hsig, one_mul]
    simpa [heq] using hpoint
  have hbetween :=
    (DifferentialGeometry.Topology.Embedding.cover_and_between_subset_of_chart_graph_collars
      f hf hinj P0 K0 Q0 P1 K1 Q1 hP0 hK0 hQ0 hP1 hK1 hQ1 hcover0 hcover1
      hdisj0 hdisj1 O V Phi a b c d ha hd hab hbc hcd (a p0) (d p1)
      (fun p => hmin (mem_univ p)) (fun p => hmax (mem_univ p)) htrunc
      himage0 himage1 hleft hright).2.1
  intro w hw
  have hw' : f w ∈ (fun x : O => (Phi x : Y)) ''
      ((Subtype.val : O → N × ℝ) ⁻¹' {x : N × ℝ | a x.1 ≤ x.2 ∧ x.2 ≤ d x.1}) :=
    hbetween hw
  rw [mem_preimage]
  obtain ⟨x, hx, hfx⟩ := hw'
  exact ⟨x, signed_interval_mem hB sigma hsigma (hBa (x : N × ℝ).1)
    (hBd (x : N × ℝ).1) hx, hfx⟩

private theorem full_graph_image_eq_range
    {N Y : Type*} [TopologicalSpace N] [TopologicalSpace Y]
    (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens Y)
    (Phi : O ≃ₜ V) (a : N → ℝ) (hmem : ∀ p, (p, a p) ∈ O) :
    (fun x : O => (Phi x : Y)) ''
      ((Subtype.val : O → N × ℝ) ⁻¹' {x | x.2 = a x.1}) =
        range (fun p => (Phi ⟨(p, a p), hmem p⟩ : Y)) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(x : N × ℝ).1, ?_⟩
    apply congrArg (fun z : O => (Phi z : Y))
    exact Subtype.ext (Prod.ext rfl hx.symm)
  · rintro ⟨p, rfl⟩
    exact ⟨⟨(p, a p), hmem p⟩, rfl, rfl⟩

private theorem endpoint_graph_wedge
    {W Y N : Type*} [TopologicalSpace W] [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace N] [CompactSpace N] [Nonempty N]
    (f : W → Y) (hf : _root_.Topology.IsClosedEmbedding f)
    (hregular : closure (interior (range f)) = range f)
    (hconnected : IsPreconnected (interior (range f)))
    (P K Q : Set W) (hP : IsClosed P) (hK : IsClosed K) (hQ : IsClosed Q)
    (hcover : P ∪ K ∪ Q = univ) (hdisj : Disjoint P Q)
    (hinternal : f '' K ⊆ interior (range f))
    (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens Y) (Phi : O ≃ₜ V)
    (t0 : ℝ) (a b : N → ℝ) (hb : Continuous b)
    (h0a : ∀ p, t0 < a p) (hab : ∀ p, a p < b p)
    (hstrip : {x : N × ℝ | t0 ≤ x.2 ∧ x.2 ≤ b x.1} ⊆ O)
    (hcenter : range (fun p =>
      (Phi ⟨(p, t0), hstrip ⟨le_rfl, ((h0a p).trans (hab p)).le⟩⟩ : Y)) ⊆ frontier (range f))
    (hcollar : f '' K = (fun x : O => (Phi x : Y)) ''
      ((Subtype.val : O → N × ℝ) ⁻¹' {x | a x.1 ≤ x.2 ∧ x.2 ≤ b x.1}))
    (hfar : range (fun p =>
      (Phi ⟨(p, b p), hstrip ⟨((h0a p).trans (hab p)).le, le_rfl⟩⟩ : Y)) ⊆ f '' (K ∩ Q)) :
    (interior Q)ᶜ ⊆ f ⁻¹' ((fun x : O => (Phi x : Y)) ''
      ((Subtype.val : O → N × ℝ) ⁻¹' {x | t0 ≤ x.2 ∧ x.2 ≤ b x.1})) := by
  let A : Set (N × ℝ) := {x | t0 ≤ x.2 ∧ x.2 ≤ b x.1}
  let D := (fun x : O => (Phi x : Y)) '' ((Subtype.val : O → N × ℝ) ⁻¹' A)
  have hAc : IsCompact A := isCompact_graphBand (fun _ => t0) b
    continuous_const hb (fun p => (h0a p).trans (hab p))
  have hDc : IsClosed D :=
    ((_root_.Topology.IsInducing.subtypeVal.isCompact_preimage' hAc
      (fun x hx => ⟨⟨x, hstrip hx⟩, rfl⟩)).image
        (continuous_subtype_val.comp Phi.continuous)).isClosed
  have hKD : f '' K ⊆ D := by
    rw [hcollar]
    apply image_mono
    intro x hx
    exact ⟨(h0a (x : N × ℝ).1).le.trans hx.1, hx.2⟩
  have hfront : frontier D ⊆ frontier (range f) ∪ f '' (K ∩ Q) := by
    rw [frontier_graphBand_of_opens_product_chart O V Phi (fun _ => t0) b
      continuous_const hb (fun p => (h0a p).trans (hab p)) hstrip]
    exact union_subset_union hcenter hfar
  have hne : (K ∩ Q).Nonempty := by
    let p : N := Classical.choice inferInstance
    obtain ⟨w, hw, _⟩ := hfar ⟨p, rfl⟩
    exact ⟨w, hw⟩
  exact (DifferentialGeometry.Topology.cover_and_endpoint_subset_of_embedded_collar f hf
    hregular hconnected P K Q D hP hK hQ hcover hdisj hDc hKD hinternal hfront hne).2

theorem graph_collar_separation
    {W M N : Type*} [TopologicalSpace W] [TopologicalSpace M] [T2Space M]
    [TopologicalSpace N] [CompactSpace N] [PreconnectedSpace N] [Nonempty N]
    (f : W → M) (hf : _root_.Topology.IsClosedEmbedding f)
    (hregular : closure (interior (range f)) = range f)
    (hconnected : IsPreconnected (interior (range f)))
    (P K Q : Set W) (hP : IsClosed P) (hK : IsClosed K) (hQ : IsClosed Q)
    (hcover : P ∪ K ∪ Q = univ) (hdisj : Disjoint P Q)
    (Sminus Splus : Set W)
    (hboundary : frontier (range f) = f '' Sminus ∪ f '' Splus)
    (hplusQ : Splus ⊆ Q) (hinternal : f '' K ⊆ interior (range f))
    (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens M) (Phi : O ≃ₜ V)
    (sigma : ℝ) (hsigma : sigma = 1 ∨ sigma = -1)
    (t0 : ℝ) (a b : N → ℝ) (ha : Continuous a) (hb : Continuous b)
    (h0a : ∀ p, t0 < a p) (hab : ∀ p, a p < b p)
    (B : Set ℝ) (hB : B.OrdConnected)
    (hB0 : sigma * t0 ∈ B) (hBb : ∀ p, sigma * b p ∈ B)
    (hsource : ∀ p : N, ∀ t ∈ B, (p, sigma * t) ∈ O)
    (hminus : f '' Sminus = (fun x : O => (Phi x : M)) ''
      ((Subtype.val : O → N × ℝ) ⁻¹' {x : N × ℝ | x.2 = t0}))
    (hcollar : f '' K = (fun x : O => (Phi x : M)) ''
      ((Subtype.val : O → N × ℝ) ⁻¹' {x : N × ℝ | a x.1 ≤ x.2 ∧ x.2 ≤ b x.1}))
    (hfar : f '' (K ∩ Q) = (fun x : O => (Phi x : M)) ''
      ((Subtype.val : O → N × ℝ) ⁻¹' {x : N × ℝ | x.2 = b x.1})) :
    (interior Q)ᶜ ⊆ f ⁻¹' ((fun x : O => (Phi x : M)) ''
      ((Subtype.val : O → N × ℝ) ⁻¹' {x : N × ℝ | sigma * x.2 ∈ B})) ∧
      ∃ r : ℝ, 0 < r ∧
        ∃ hsegment : ∀ p : N, ∀ t ∈ Icc (0 : ℝ) r, (p, t0 + t) ∈ O,
          ∀ p t (ht : t ∈ Icc (0 : ℝ) r),
            (Phi ⟨(p, t0 + t), hsegment p t ht⟩ : M) ∈ range f := by
  have hsig : sigma * sigma = 1 := by
    rcases hsigma with rfl | rfl <;> norm_num
  have hstrip : {x : N × ℝ | t0 ≤ x.2 ∧ x.2 ≤ b x.1} ⊆ O := by
    intro x hx
    have hs : sigma * x.2 ∈ B :=
      signed_interval_mem hB sigma hsigma hB0 (hBb x.1) hx
    have hpoint := hsource x.1 (sigma * x.2) hs
    have heq : sigma * (sigma * x.2) = x.2 := by
      rw [← mul_assoc, hsig, one_mul]
    simpa [heq] using hpoint
  have hcenter : range (fun p =>
      (Phi ⟨(p, t0), hstrip ⟨le_rfl, ((h0a p).trans (hab p)).le⟩⟩ : M)) ⊆
        frontier (range f) := by
    have hface := full_graph_image_eq_range O V Phi (fun _ : N => t0)
      (fun p => hstrip ⟨le_rfl, ((h0a p).trans (hab p)).le⟩)
    rw [← hface, ← hminus, hboundary]
    exact subset_union_left
  have hfaceB := full_graph_image_eq_range O V Phi b
    (fun p => hstrip ⟨((h0a p).trans (hab p)).le, le_rfl⟩)
  have hfarLevel : f '' (K ∩ Q) = range (fun p =>
      (Phi ⟨(p, b p), hstrip ⟨((h0a p).trans (hab p)).le, le_rfl⟩⟩ : M)) :=
    hfar.trans hfaceB
  have hfarRange : range (fun p =>
      (Phi ⟨(p, b p), hstrip ⟨((h0a p).trans (hab p)).le, le_rfl⟩⟩ : M)) ⊆
        f '' (K ∩ Q) :=
    hfarLevel.symm.le
  have hwedge := endpoint_graph_wedge f hf hregular hconnected P K Q hP hK hQ hcover hdisj
    hinternal O V Phi t0 a b hb h0a hab hstrip hcenter hcollar hfarRange
  constructor
  · intro w hw
    have hw' : f w ∈ (fun x : O => (Phi x : M)) ''
        ((Subtype.val : O → N × ℝ) ⁻¹' {x : N × ℝ | t0 ≤ x.2 ∧ x.2 ≤ b x.1}) :=
      hwedge hw
    rw [mem_preimage]
    obtain ⟨x, hx, hfx⟩ := hw'
    exact ⟨x, signed_interval_mem hB sigma hsigma hB0 (hBb (x : N × ℝ).1) hx, hfx⟩
  · have hminusRange : f '' Sminus = range (fun p =>
        (Phi ⟨(p, t0), hstrip ⟨le_rfl, ((h0a p).trans (hab p)).le⟩⟩ : M)) :=
      hminus.trans (full_graph_image_eq_range O V Phi (fun _ : N => t0)
        (fun p => hstrip ⟨le_rfl, ((h0a p).trans (hab p)).le⟩))
    obtain ⟨r, hr, hseg, hin⟩ :=
      DifferentialGeometry.Topology.Embedding.exists_inward_segment_of_graph_chart_endpoint
        f hf P K Q hP hK hQ hcover hdisj Sminus Splus hboundary hplusQ hinternal
        O V Phi t0 a b ha hb h0a hab hstrip hminusRange hcollar hfarLevel.le
    refine ⟨r, hr, ?_, ?_⟩
    · intro p t ht
      exact hseg ⟨mem_univ p, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    · intro p t ht
      exact hin p (t0 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩

end DifferentialGeometry.Topology.GraphCollar
