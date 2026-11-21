/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PlanarJordan.ArcAccess
public import DifferentialGeometry.Topology.PlanarJordan.GraphSubdivision

@[expose] public section

open Set Schoenflies
open DifferentialGeometry.Topology.PlanarJordan DifferentialGeometry.Topology.PiecewiseLinear
open scoped Graph

section EndpointStraightening
open Set Topology

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies

theorem exists_homeomorph_radial_initial_arc
    {A : Set Plane} {v w : Plane} (hA : IsArcBetween A v w)
    {N : Set Plane} (hN : N ∈ 𝓝 v) :
    ∃ (r : ℝ) (B : Set Plane) (p : Plane) (e : Plane ≃ₜ Plane),
      0 < r ∧ Plane.closedSquare v r ⊆ N ∧ B ⊆ A ∧ IsArcBetween B v p ∧
      p ∈ frontier (Plane.closedSquare v r) ∧ B \ {p} ⊆ Plane.openSquare v r ∧
      e '' B = segment ℝ v p ∧ e v = v ∧ EqOn e id (Plane.openSquare v r)ᶜ ∧
      ∀ x, dist (e x) x ≤ Metric.diam (Plane.closedSquare v r) := by
  obtain ⟨C, z, hC, _, hCA⟩ := hA.exists_isArcBetween_inter_eq_singleton (U := univ) Filter.univ_mem
  have hZ : IsClosed ({w, z} : Set Plane) := ((finite_singleton z).insert w).isClosed
  have hvZ : v ∉ ({w, z} : Set Plane) := by
    rintro (hv | hv)
    · exact hA.ne hv
    · exact hC.ne hv
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hN (hZ.isOpen_compl.mem_nhds hvZ))
  let r := ρ / 2
  have hr : 0 < r := half_pos hρ
  have hsub : Plane.closedSquare v r ⊆ N \ {w, z} :=
    (Plane.closedSquare_subset_ball hρ).trans hball
  have hv : v ∈ Plane.openSquare v r := by
    change Plane.supDist v v < r
    simpa only [Plane.supDist_self] using hr
  have hw : w ∉ Plane.openSquare v r := fun hx =>
    (hsub (Plane.openSquare_subset_closedSquare _ _ hx)).2 (Or.inl rfl)
  have hz : z ∉ Plane.openSquare v r := fun hx =>
    (hsub (Plane.openSquare_subset_closedSquare _ _ hx)).2 (Or.inr rfl)
  obtain ⟨B, hBA, p, hp, hB, hBI⟩ :=
    exists_initial_arc_to_frontier hA (Plane.isOpen_openSquare _ _) hv hw
  obtain ⟨D, hDC, q, hq, hD, hDI⟩ :=
    exists_initial_arc_to_frontier hC (Plane.isOpen_openSquare _ _) hv hz
  have hmeet : ∀ x ∈ B, x ∈ D → x = v :=
    fun x hx hy => hCA.subset ⟨hDC hy, hBA hx⟩
  have hp' := Plane.frontier_openSquare_subset _ _ hp
  have hq' := Plane.frontier_openSquare_subset _ _ hq
  obtain ⟨e, heB, _, hev, hefix, hedist⟩ :=
    exists_homeomorph_image_two_vertex_arcs_radial hr hp' hq' hB hD hmeet hBI hDI
  exact ⟨r, B, p, e, hr, hsub.trans sdiff_subset, hBA, hB, hp', hBI, heB, hev, hefix, hedist⟩

end DifferentialGeometry.Topology.PlanarJordan

namespace Graph

open Schoenflies DifferentialGeometry.Topology.PlanarJordan
open scoped Graph

theorem IsDrawing.exists_homeomorph_radial_vertex_fan_of_nonempty
    {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane} [G.Finite]
    (h : IsDrawing G drawing) {v : Plane} (hincident : (G.incidenceSet v).Nonempty)
    {N : Set Plane} (hN : N ∈ 𝓝 v) :
    ∃ r > 0, Plane.closedSquare v r ⊆ N ∧
      (∀ d ∈ E(G), ¬ G.Inc d v →
        Disjoint (Plane.closedSquare v r) (edgeArc drawing d)) ∧
      ∃ (A : {d // G.Inc d v} → Set Plane) (p : {d // G.Inc d v} → Plane)
        (e : Plane ≃ₜ Plane),
        (∀ d, A d ⊆ edgeArc drawing d ∧ IsArcBetween (A d) v (p d) ∧
          p d ∈ frontier (Plane.closedSquare v r) ∧ A d \ {p d} ⊆ Plane.openSquare v r) ∧
        (∀ d, e '' A d = segment ℝ v (p d)) ∧ e v = v ∧
        EqOn e id (Plane.openSquare v r)ᶜ ∧
        ∀ x, dist (e x) x ≤ Metric.diam (Plane.closedSquare v r) := by
  by_cases htwo : (G.incidenceSet v).Nontrivial
  · exact h.exists_homeomorph_radial_vertex_fan htwo hN
  have hsingle : (G.incidenceSet v).Subsingleton := not_nontrivial_iff.mp htwo
  obtain ⟨a, ha⟩ := hincident
  obtain ⟨w, hw⟩ := ha
  obtain ⟨R, hR, hRN, havoid, _, _, _, _, _⟩ :=
    h.exists_vertex_arcs_in_square hw.left_mem hN
  have hcenter : Plane.openSquare v R ∈ 𝓝 v :=
    (Plane.isOpen_openSquare v R).mem_nhds (by
      change Plane.supDist v v < R
      simpa only [Plane.supDist_self] using hR)
  obtain ⟨r, B, p, e, hr, hsub, hBA, hB, hp, hBI, heB, hev, hefix, hedist⟩ :=
    exists_homeomorph_radial_initial_arc (h.edge_isArcBetween hw) hcenter
  have hsmall : Plane.closedSquare v r ⊆ Plane.closedSquare v R :=
    hsub.trans (Plane.openSquare_subset_closedSquare _ _)
  refine ⟨r, hr, hsmall.trans hRN, fun d hd hnot => (havoid d hd hnot).mono_left hsmall,
    (fun _ => B), (fun _ => p), e, ?_, fun _ => heB, hev, hefix, hedist⟩
  intro d
  have hda : d.1 = a := hsingle d.2 hw.inc_left
  exact ⟨by simpa only [hda] using hBA, hB, hp, hBI⟩

end Graph
end EndpointStraightening

section VertexStraightening
open Set Topology

namespace Graph

open Schoenflies
open scoped Graph

theorem IsDrawing.exists_homeomorph_radial_vertex_fans
    {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane} [G.Finite]
    (h : IsDrawing G drawing) (s : Finset Plane)
    (hs : ∀ v ∈ s, (G.incidenceSet v).Nonempty)
    {U : Set Plane} (hU : IsOpen U) (hsU : (s : Set Plane) ⊆ U)
    {ε : Plane → ℝ} (hε : Continuous ε) (hεpos : ∀ x, 0 < ε x) :
    ∃ (r : {v // v ∈ s} → ℝ)
      (A : (v : {v // v ∈ s}) → {d // G.Inc d v.1} → Set Plane)
      (p : (v : {v // v ∈ s}) → {d // G.Inc d v.1} → Plane) (e : Plane ≃ₜ Plane),
      (∀ v, 0 < r v ∧ Plane.closedSquare v.1 (r v) ⊆ U) ∧
      (Pairwise fun v w => Disjoint (Plane.closedSquare v.1 (r v))
        (Plane.closedSquare w.1 (r w))) ∧
      (∀ v, ∀ d ∈ E(G), ¬ G.Inc d v.1 →
        Disjoint (Plane.closedSquare v.1 (r v)) (edgeArc drawing d)) ∧
      (∀ v d, A v d ⊆ edgeArc drawing d ∧ IsArcBetween (A v d) v.1 (p v d) ∧
        p v d ∈ frontier (Plane.closedSquare v.1 (r v)) ∧
        A v d \ {p v d} ⊆ Plane.openSquare v.1 (r v)) ∧
      (∀ v d, e '' A v d = segment ℝ v.1 (p v d)) ∧
      EqOn e id V(G) ∧ EqOn e id Uᶜ ∧ ∀ x, dist (e x) x < ε x := by
  classical
  let I := {v // v ∈ s}
  have hv (v : I) : v.1 ∈ V(G) := by
    obtain ⟨a, ha⟩ := hs v.1 v.2
    exact ha.vertex_mem
  obtain ⟨R, hR, hvertices, _, hdis⟩ := h.exists_vertexSquares
  let N (v : I) : Set Plane := U ∩ (Plane.openSquare v.1 R ∩
    (Metric.ball v.1 (ε v.1 / 4) ∩ {x | ε v.1 / 2 < ε x}))
  have hN (v : I) : N v ∈ 𝓝 v.1 := by
    have hsquare : Plane.openSquare v.1 R ∈ 𝓝 v.1 :=
      (Plane.isOpen_openSquare v.1 R).mem_nhds (by
        change Plane.supDist v.1 v.1 < R
        simpa only [Plane.supDist_self] using hR)
    have hcontrol : {x | ε v.1 / 2 < ε x} ∈ 𝓝 v.1 :=
      (isOpen_lt continuous_const hε).mem_nhds (by
        change ε v.1 / 2 < ε v.1
        linarith [hεpos v.1])
    exact Filter.inter_mem (hU.mem_nhds (hsU v.2)) (Filter.inter_mem hsquare
      (Filter.inter_mem (Metric.ball_mem_nhds _ (div_pos (hεpos v.1) (by norm_num))) hcontrol))
  have hlocal (v : I) := h.exists_homeomorph_radial_vertex_fan_of_nonempty (hs v.1 v.2) (hN v)
  choose r hr hsub hedge A p f hA hf hfv hfix hdist using hlocal
  let C (v : I) := Plane.closedSquare v.1 (r v)
  have hCR (v : I) : C v ⊆ Plane.closedSquare v.1 R := fun x hx =>
    Plane.openSquare_subset_closedSquare _ _ (hsub v hx).2.1
  have hCU (v : I) : C v ⊆ U := fun x hx => (hsub v hx).1
  have hCC : Pairwise fun v w => Disjoint (C v) (C w) := by
    intro v w hvw
    exact (hdis v.1 (hv v) w.1 (hv w) (fun heq => hvw (Subtype.ext heq))).mono (hCR v) (hCR w)
  have hfixC (v : I) : EqOn (f v) id (C v)ᶜ := by
    intro x hx
    exact hfix v (fun hxopen => hx (Plane.openSquare_subset_closedSquare _ _ hxopen))
  have hmaps (v : I) : MapsTo (f v) (C v) (C v) := by
    intro x hx
    by_contra hnot
    have heq : f v x = x := (f v).injective (hfixC v hnot)
    exact hnot (heq.symm ▸ hx)
  have hsmall (v : I) (x : Plane) (hx : x ∈ C v) : dist (f v x) x < ε x := by
    have h₁ := Metric.mem_ball.mp (hsub v (hmaps v hx)).2.2.1
    have h₂ := Metric.mem_ball.mp (hsub v hx).2.2.1
    have h₃ := (hsub v hx).2.2.2
    calc
      dist (f v x) x ≤ dist (f v x) v.1 + dist v.1 x := dist_triangle _ _ _
      _ < ε v.1 / 2 := by rw [dist_comm v.1 x]; linarith
      _ < ε x := h₃
  obtain ⟨e, he, hefix, hesmall⟩ :=
    Homeomorph.exists_gluing_dist_lt f C hfixC hCC hεpos hsmall
  have hAC (v : I) (d : {d // G.Inc d v.1}) : A v d ⊆ C v := by
    intro x hx
    by_cases hxp : x = p v d
    · subst x
      exact (Plane.isClosed_closedSquare _ _).frontier_subset (hA v d).2.2.1
    · exact Plane.openSquare_subset_closedSquare _ _ ((hA v d).2.2.2 ⟨hx, hxp⟩)
  refine ⟨r, A, p, e, fun v => ⟨hr v, hCU v⟩, hCC, hedge, hA, ?_, ?_, ?_, hesmall⟩
  · intro v d
    exact ((he v).mono (hAC v d)).image_eq.trans (hf v d)
  · intro x hx
    by_cases hxC : x ∈ ⋃ v, C v
    · obtain ⟨v, hxC⟩ := mem_iUnion.mp hxC
      have hxv : x = v.1 := by
        by_contra hne
        exact hvertices v.1 (hv v) x hx hne (hCR v hxC)
      rw [he v hxC, hxv, hfv v]
      rfl
    · exact hefix hxC
  · exact hefix.mono (compl_subset_compl.mpr (iUnion_subset hCU))

end Graph
end VertexStraightening

section VertexNeighborhood
open Set Topology

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies

private theorem closedSquare_inter_segment {v p : Plane} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r) (hp : Plane.supDist p v = r) :
    Plane.closedSquare v s ∩ segment ℝ v p =
      segment ℝ v (v + (s / r) • (p - v)) := by
  have hratio : 0 < s / r := div_pos hs hr
  have hratiole : s / r ≤ 1 := (div_le_one hr).mpr hsr
  ext x
  rw [segment_eq_image' ℝ v p, segment_eq_image' ℝ v (v + (s / r) • (p - v))]
  constructor
  · rintro ⟨hx, ⟨t, ht, rfl⟩⟩
    have htr : t * r ≤ s := by
      change Plane.supDist (v + t • (p - v)) v ≤ s at hx
      rw [Plane.supDist_add_smul, abs_of_nonneg ht.1, ← Plane.supDist, hp] at hx
      exact hx
    refine ⟨t * r / s, ⟨div_nonneg (mul_nonneg ht.1 hr.le) hs.le,
      (div_le_one hs).mpr htr⟩, ?_⟩
    have hcoeff : (t * r / s) * (s / r) = t := by field_simp
    calc
      v + (t * r / s) • (v + (s / r) • (p - v) - v) =
          v + ((t * r / s) * (s / r)) • (p - v) := by module
      _ = v + t • (p - v) := by rw [hcoeff]
  · rintro ⟨t, ht, rfl⟩
    have heq : v + t • (v + (s / r) • (p - v) - v) =
        v + (t * (s / r)) • (p - v) := by module
    dsimp only
    rw [heq]
    refine ⟨?_, t * (s / r), ⟨mul_nonneg ht.1 hratio.le,
      (mul_le_mul_of_nonneg_left hratiole ht.1).trans (by simpa using ht.2)⟩, rfl⟩
    change Plane.supDist (v + (t * (s / r)) • (p - v)) v ≤ s
    rw [Plane.supDist_add_smul, abs_of_nonneg (mul_nonneg ht.1 hratio.le),
      ← Plane.supDist, hp, mul_assoc, div_mul_cancel₀ s hr.ne']
    exact mul_le_of_le_one_left hs.le ht.2

end DifferentialGeometry.Topology.PlanarJordan

namespace Graph

open Schoenflies DifferentialGeometry.Topology.PlanarJordan
open scoped Graph

open Classical in
theorem IsDrawing.exists_radial_vertex_square
    {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane} [G.Finite]
    (h : IsDrawing G drawing) {v : Plane} (hv : v ∈ V(G))
    (e : Plane ≃ₜ Plane) (hev : e v = v) {R : ℝ} (hR : 0 < R)
    (p : {d // G.Inc d v} → Plane)
    (hp : ∀ d, p d ∈ frontier (Plane.closedSquare v R))
    (hsegment : ∀ d, segment ℝ v (p d) ⊆ e '' edgeArc drawing d)
    {N : Set Plane} (hN : N ∈ 𝓝 v) :
    ∃ r > 0, r < R ∧ Plane.closedSquare v r ⊆ N ∧
      ∃ q : {d // G.Inc d v} → Plane,
        (∀ d, q d ∈ frontier (Plane.closedSquare v r) ∧
          Plane.closedSquare v r ∩ e '' edgeArc drawing d = segment ℝ v (q d)) ∧
        (∀ d ∈ E(G), ¬G.Inc d v →
          Disjoint (Plane.closedSquare v r) (e '' edgeArc drawing d)) := by
  let _ : _root_.Finite {d // G.Inc d v} := (finite_incidenceSet (G := G) v).to_subtype
  have hgerm (d : {d // G.Inc d v}) :
      segment ℝ v (p d) ∈ 𝓝[e '' edgeArc drawing d] v := by
    obtain ⟨w, hw⟩ := d.property
    have hE : IsArcBetween (e '' edgeArc drawing d) v (e w) := by
      simpa only [hev] using isArcBetween_image e (h.edge_isArcBetween hw)
    have hdist : Plane.supDist (p d) v = R := by
      simpa only [Plane.frontier_closedSquare, mem_ofPred_eq] using hp d
    have hne : v ≠ p d := by
      intro heq
      rw [← heq, Plane.supDist_self] at hdist
      exact hR.ne' hdist.symm
    exact hE.mem_nhdsWithin_of_subarc (isArcBetween_segment hne) (hsegment d)
  have hO (d : {d // G.Inc d v}) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hgerm d)
  choose O hOnhds hOsub using hO
  let K := ⋃ d ∈ {d ∈ E(G) | ¬G.Inc d v}, e '' edgeArc drawing d
  have hKcompact : IsCompact K :=
    ((finite_edgeSet (G := G)).subset (sep_subset _ _)).isCompact_biUnion
      (fun d hd => (h.isCompact_edgeArc hd.1).image e.continuous)
  have hvK : v ∉ K := by
    intro hvK
    obtain ⟨d, hd⟩ := mem_iUnion.mp hvK
    obtain ⟨hd, x, hx, hxe⟩ := mem_iUnion.mp hd
    have hxv : x = v := e.injective (hxe.trans hev.symm)
    exact h.notMem_edgeArc_of_not_inc hd.1 hv hd.2 (hxv ▸ hx)
  have hU : N ∩ (⋂ d, O d) ∩ Kᶜ ∈ 𝓝 v :=
    Filter.inter_mem (Filter.inter_mem hN (Filter.iInter_mem.mpr hOnhds))
      (hKcompact.isClosed.isOpen_compl.mem_nhds hvK)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hU
  let r := min (R / 2) (ρ / 2)
  have hr : 0 < r := lt_min (half_pos hR) (half_pos hρ)
  have hrR : r < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hsub : Plane.closedSquare v r ⊆ N ∩ (⋂ d, O d) ∩ Kᶜ :=
    (Plane.closedSquare_mono_center v (min_le_right _ _)).trans
      ((Plane.closedSquare_subset_ball hρ).trans hball)
  let q (d : {d // G.Inc d v}) := v + (r / R) • (p d - v)
  refine ⟨r, hr, hrR, fun x hx => (hsub hx).1.1, q, ?_, ?_⟩
  · intro d
    have hdist : Plane.supDist (p d) v = R := by
      simpa only [Plane.frontier_closedSquare, mem_ofPred_eq] using hp d
    refine ⟨?_, ?_⟩
    · rw [Plane.frontier_closedSquare]
      change Plane.supDist (v + (r / R) • (p d - v)) v = r
      rw [Plane.supDist_add_smul, abs_of_pos (div_pos hr hR),
        ← Plane.supDist, hdist, div_mul_cancel₀ r hR.ne']
    · rw [← closedSquare_inter_segment hR hr hrR.le hdist]
      apply Subset.antisymm
      · intro x hx
        exact ⟨hx.1, hOsub d ⟨mem_iInter.mp (hsub hx.1).1.2 d, hx.2⟩⟩
      · intro x hx
        exact ⟨hx.1, hsegment d hx.2⟩
  · intro d hd hinc
    exact disjoint_left.mpr fun x hx hxe => (hsub hx).2
      (mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨⟨hd, hinc⟩, hxe⟩⟩)

open Classical in
theorem IsDrawing.exists_homeomorph_radial_vertex_neighborhoods
    {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane} [G.Finite]
    (h : IsDrawing G drawing) (s : Finset Plane)
    (hs : ∀ v ∈ s, (G.incidenceSet v).Nonempty)
    {U : Set Plane} (hU : IsOpen U) (hsU : (s : Set Plane) ⊆ U)
    {ε : Plane → ℝ} (hε : Continuous ε) (hεpos : ∀ x, 0 < ε x) :
    ∃ (r : {v // v ∈ s} → ℝ)
      (p : (v : {v // v ∈ s}) → {d // G.Inc d v.1} → Plane) (e : Plane ≃ₜ Plane),
      (∀ v, 0 < r v ∧ Plane.closedSquare v.1 (r v) ⊆ U) ∧
      (Pairwise fun v w => Disjoint (Plane.closedSquare v.1 (r v))
        (Plane.closedSquare w.1 (r w))) ∧
      (∀ v d, p v d ∈ frontier (Plane.closedSquare v.1 (r v)) ∧
        Plane.closedSquare v.1 (r v) ∩ e '' edgeArc drawing d = segment ℝ v.1 (p v d)) ∧
      (∀ v, ∀ d ∈ E(G), ¬G.Inc d v.1 →
        Disjoint (Plane.closedSquare v.1 (r v)) (e '' edgeArc drawing d)) ∧
      (∀ v, Plane.closedSquare v.1 (r v) ∩ V(G) = {v.1}) ∧
      (∀ v, Function.Injective (p v)) ∧
      EqOn e id V(G) ∧ EqOn e id Uᶜ ∧ ∀ x, dist (e x) x < ε x := by
  let I := {v // v ∈ s}
  have hv (v : I) : v.1 ∈ V(G) := by
    obtain ⟨d, hd⟩ := hs v.1 v.2
    exact hd.vertex_mem
  obtain ⟨R, A, q, e, hR, hdis, _, hA, heA, heV, heU, hesmall⟩ :=
    h.exists_homeomorph_radial_vertex_fans s hs hU hsU hε hεpos
  have hlocal (v : I) : ∃ r > 0, r < R v ∧
      Plane.closedSquare v.1 r ⊆ (V(G) \ {v.1})ᶜ ∧
      ∃ p : {d // G.Inc d v.1} → Plane,
        (∀ d, p d ∈ frontier (Plane.closedSquare v.1 r) ∧
          Plane.closedSquare v.1 r ∩ e '' edgeArc drawing d = segment ℝ v.1 (p d)) ∧
        (∀ d ∈ E(G), ¬G.Inc d v.1 →
          Disjoint (Plane.closedSquare v.1 r) (e '' edgeArc drawing d)) := by
    apply h.exists_radial_vertex_square (hv v) e (heV (hv v)) (hR v).1
      (q v) (fun d => (hA v d).2.2.1)
    · intro d
      rw [← heA v d]
      exact image_mono (hA v d).1
    · have hclosed : IsClosed (V(G) \ {v.1}) :=
        ((finite_vertexSet (G := G)).subset sdiff_subset).isClosed
      exact hclosed.isOpen_compl.mem_nhds (fun hmem => hmem.2 rfl)
  choose r hr hrR hN p hp hnoninc using hlocal
  have hsub (v : I) : Plane.closedSquare v.1 (r v) ⊆ Plane.closedSquare v.1 (R v) :=
    Plane.closedSquare_mono_center v.1 (hrR v).le
  have hvertices (v : I) : Plane.closedSquare v.1 (r v) ∩ V(G) = {v.1} := by
    apply Subset.antisymm
    · intro x hx
      by_contra hne
      exact hN v hx.1 ⟨hx.2, hne⟩
    · exact singleton_subset_iff.mpr ⟨Plane.mem_closedSquare_self v.1 (hr v).le, hv v⟩
  refine ⟨r, p, e, fun v => ⟨hr v, (hsub v).trans (hR v).2⟩,
    fun v w hvw => (hdis hvw).mono (hsub v) (hsub w), hp, hnoninc, hvertices,
    ?_, heV, heU, hesmall⟩
  intro v d f heq
  by_contra hdf
  have hqd : p v d ∈ e '' edgeArc drawing d :=
    ((hp v d).2.symm.subset (right_mem_segment ℝ v.1 (p v d))).2
  have hqf : p v d ∈ e '' edgeArc drawing f := by
    rw [heq]
    exact ((hp v f).2.symm.subset (right_mem_segment ℝ v.1 (p v f))).2
  obtain ⟨x, hxd, hxe⟩ := hqd
  obtain ⟨y, hyf, hye⟩ := hqf
  have hxy := e.injective (hxe.trans hye.symm)
  have hxV := h.arcs_meet_at_vertex d.property.edge_mem f.property.edge_mem
    (fun heq => hdf (Subtype.ext heq)) hxd (hxy ▸ hyf)
  have hqV : p v d ∈ V(G) := by rw [← hxe, heV hxV]; exact hxV
  have hqv : p v d = v.1 := (hvertices v).subset
    ⟨(Plane.isClosed_closedSquare _ _).frontier_subset (hp v d).1, hqV⟩
  have hboundary := (hp v d).1
  rw [Plane.frontier_closedSquare, hqv] at hboundary
  exact (hr v).ne' (by simpa only [mem_ofPred_eq, Plane.supDist_self] using hboundary.symm)

end Graph
end VertexNeighborhood

section GraphStraightening
open Set Topology

namespace Graph

open Schoenflies DifferentialGeometry.Topology.PlanarJordan
open scoped Graph

open Classical in
theorem IsDrawing.exists_homeomorph_polygonal_edges_of_diam_lt
    {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane} [G.Finite]
    (h : IsDrawing G drawing) {ε : ℝ} (hε : 0 < ε)
    (hdiam : ∀ d ∈ E(G), Metric.diam (edgeArc drawing d) < ε / 8)
    {U : Set Plane} (hU : IsOpen U) (hGU : pointSet G drawing ⊆ U) :
    ∃ e : Plane ≃ₜ Plane, (∀ d ∈ E(G), IsPolygonal (e '' edgeArc drawing d)) ∧
      EqOn e id V(G) ∧ EqOn e id Uᶜ ∧ ∀ x, dist (e x) x < ε := by
  let s := (finite_vertexSet (G := G)).toFinset.filter fun v => (G.incidenceSet v).Nonempty
  have hs : ∀ v ∈ s, (G.incidenceSet v).Nonempty :=
    fun _ hv => (Finset.mem_filter.mp hv).2
  have hsU : (s : Set Plane) ⊆ U := fun _ hv =>
    hGU (Or.inl ((finite_vertexSet (G := G)).mem_toFinset.mp (Finset.mem_filter.mp hv).1))
  obtain ⟨r, p, e₀, hr, _, hp, _, _, _, heV, heU, he₀dist⟩ :=
    h.exists_homeomorph_radial_vertex_neighborhoods s hs hU hsU
      (continuous_const : Continuous fun _ : Plane => ε / 8) (fun _ => by positivity)
  let I := {d // d ∈ E(G)}
  let _ : _root_.Finite I := (finite_edgeSet (G := G)).to_subtype
  have hlink (d : I) := (h.edge_param d.2).2.2
  have hleft (d : I) : drawing d 0 ∈ s := Finset.mem_filter.mpr
    ⟨(finite_vertexSet (G := G)).mem_toFinset.mpr (hlink d).left_mem,
      ⟨d, (hlink d).inc_left⟩⟩
  have hright (d : I) : drawing d 1 ∈ s := Finset.mem_filter.mpr
    ⟨(finite_vertexSet (G := G)).mem_toFinset.mpr (hlink d).right_mem,
      ⟨d, (hlink d).inc_right⟩⟩
  have hne (v : {v // v ∈ s}) (d : {d // G.Inc d v.1}) : v.1 ≠ p v d := by
    have hbd : Plane.supDist (p v d) v.1 = r v := by
      simpa only [Plane.frontier_closedSquare, mem_ofPred_eq] using (hp v d).1
    intro heq
    rw [← heq, Plane.supDist_self] at hbd
    exact (hr v).1.ne' hbd.symm
  have hsegment (v : {v // v ∈ s}) (d : {d // G.Inc d v.1}) :
      segment ℝ v.1 (p v d) ⊆ e₀ '' edgeArc drawing d := by
    rw [← (hp v d).2]
    exact inter_subset_right
  let f (d : I) (t : ℝ) := e₀ (drawing d t)
  have hf (d : I) : ContinuousOn (f d) unitInterval :=
    e₀.continuous.comp_continuousOn (h.edge_param d.2).1
  have hi (d : I) : InjOn (f d) unitInterval := e₀.injective.injOn.comp
    (h.edge_param d.2).2.1 (mapsTo_univ _ _)
  have himage (d : I) : f d '' unitInterval = e₀ '' edgeArc drawing d := by
    rw [edgeArc, image_image]
  have hends (d : I) : ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
      IsPolygonal (f d '' Icc 0 a) ∧ IsPolygonal (f d '' Icc b 1) := by
    let v : {v // v ∈ s} := ⟨drawing d 0, hleft d⟩
    let w : {v // v ∈ s} := ⟨drawing d 1, hright d⟩
    let dl : {e // G.Inc e v.1} := ⟨d, (hlink d).inc_left⟩
    let dr : {e // G.Inc e w.1} := ⟨d, (hlink d).inc_right⟩
    have hf0 : f d 0 = v.1 := heV (hlink d).left_mem
    have hf1 : f d 1 = w.1 := heV (hlink d).right_mem
    apply exists_polygonal_subarcs_of_segment_subsets (hf d) (hi d)
      (hf0.symm ▸ hne v dl) (hf1.symm ▸ hne w dr)
    · rw [hf0, himage]
      exact hsegment v dl
    · rw [hf1, himage]
      exact hsegment w dr
  choose a b ha hab hb hlpoly hrpoly using hends
  have hmeet (d j : I) (hdj : d ≠ j) :
      (f d '' unitInterval) ∩ (f j '' unitInterval) ⊆ {f d 0, f d 1} := by
    rintro x ⟨⟨t, ht, rfl⟩, ⟨u, hu, heq⟩⟩
    have hdraw : drawing j u = drawing d t := e₀.injective heq
    have hxV := h.arcs_meet_at_vertex d.2 j.2 (fun heq => hdj (Subtype.ext heq))
      (mem_image_of_mem (drawing d) ht) (hdraw ▸ mem_image_of_mem (drawing j) hu)
    exact (h.vertex_mem_edgeArc (hlink d) hxV (mem_image_of_mem (drawing d) ht)).elim
      (fun heq => Or.inl (congrArg e₀ heq)) (fun heq => Or.inr (congrArg e₀ heq))
  have hmaps : MapsTo e₀ U U := by
    intro x hx
    by_contra hnot
    exact hnot ((e₀.injective (heU hnot)).symm ▸ hx)
  have hcore (d : I) : f d '' Icc (a d) (b d) ⊆ U \ V(G) := by
    rintro x ⟨t, ht, rfl⟩
    have htI : t ∈ unitInterval := ⟨(ha d).le.trans ht.1, ht.2.trans (hb d).le⟩
    have hxA : drawing d t ∈ edgeArc drawing d := mem_image_of_mem _ htI
    refine ⟨hmaps (hGU (edgeArc_subset_pointSet d.2 hxA)), ?_⟩
    intro hxV
    have hx : e₀ (drawing d t) = drawing d t := e₀.injective (heV hxV)
    have htV : drawing d t ∈ V(G) := hx ▸ hxV
    rcases h.vertex_mem_edgeArc (hlink d) htV hxA with h0 | h1
    · have heq := (h.edge_param d.2).2.1 htI zero_mem_I h0
      linarith [ht.1, ha d]
    · have heq := (h.edge_param d.2).2.1 htI one_mem_I h1
      linarith [ht.2, hb d]
  have hball (d : I) : f d '' Icc (a d) (b d) ⊆ Metric.ball (drawing d 0) (ε / 4) := by
    rintro x ⟨t, ht, rfl⟩
    have htI : t ∈ unitInterval := ⟨(ha d).le.trans ht.1, ht.2.trans (hb d).le⟩
    have hdist := Metric.dist_le_diam_of_mem (h.isCompact_edgeArc d.2).isBounded
      (mem_image_of_mem (drawing d) htI) (mem_image_of_mem (drawing d) zero_mem_I)
    have hvertex := he₀dist (drawing d t)
    have hedge := hdiam d d.2
    change dist (e₀ (drawing d t)) (drawing d 0) < ε / 4
    linarith [dist_triangle (e₀ (drawing d t)) (drawing d t) (drawing d 0)]
  have hN (d : I) : (U \ V(G)) ∩ Metric.ball (drawing d 0) (ε / 4) ∈
      𝓝ˢ (f d '' Icc (a d) (b d)) :=
    ((hU.sdiff (finite_vertexSet (G := G)).isClosed).inter Metric.isOpen_ball).mem_nhdsSet.mpr
      (subset_inter (hcore d) (hball d))
  obtain ⟨D, e₁, hD, _, _, hpoly, hfix, hdist⟩ :=
    exists_homeomorph_polygonal_arc_family_of_polygonal_ends hf hi ha hab hb
      hlpoly hrpoly hmeet hN
  have he₁V : EqOn e₁ id V(G) := by
    intro x hx
    apply hfix
    intro hmem
    obtain ⟨d, hd⟩ := mem_iUnion.mp hmem
    exact ((hD d).2.2.1 (interior_subset hd)).1.2 hx
  have he₁U : EqOn e₁ id Uᶜ := by
    intro x hx
    apply hfix
    intro hmem
    obtain ⟨d, hd⟩ := mem_iUnion.mp hmem
    exact hx ((hD d).2.2.1 (interior_subset hd)).1.1
  refine ⟨e₀.trans e₁, ?_, ?_, ?_, ?_⟩
  · intro d hd
    have hpolyd := hpoly ⟨d, hd⟩
    rw [himage] at hpolyd
    change IsPolygonal ((e₁ ∘ e₀) '' edgeArc drawing d)
    simpa only [image_image, Function.comp_def] using hpolyd
  · intro x hx
    change e₁ (e₀ x) = x
    rw [heV hx, id_eq, he₁V hx]
    rfl
  · intro x hx
    change e₁ (e₀ x) = x
    rw [heU hx, id_eq, he₁U hx]
    rfl
  · intro x
    have hsmall : dist (e₁ (e₀ x)) (e₀ x) ≤ ε / 2 := by
      by_cases hx : e₀ x ∈ ⋃ d, interior (D d)
      · obtain ⟨d, hd⟩ := mem_iUnion.mp hx
        have hDbound : Metric.diam (D d) ≤ 2 * (ε / 4) :=
          Metric.diam_le_of_subset_closedBall (by positivity) fun y hy =>
            Metric.ball_subset_closedBall ((hD d).2.2.1 hy).2
        exact (hdist d (e₀ x) (interior_subset hd)).trans (by linarith)
      · rw [hfix hx, id_eq, dist_self]
        positivity
    change dist (e₁ (e₀ x)) x < ε
    have hvertex := he₀dist x
    linarith [dist_triangle (e₁ (e₀ x)) (e₀ x) x]

theorem IsDrawing.exists_homeomorph_polygonal_edges
    {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane} [G.Finite]
    (h : IsDrawing G drawing)
    {U : Set Plane} (hU : IsOpen U) (hGU : pointSet G drawing ⊆ U) :
    ∃ e : Plane ≃ₜ Plane, (∀ d ∈ E(G), IsPolygonal (e '' edgeArc drawing d)) ∧
      EqOn e id V(G) ∧ EqOn e id Uᶜ := by
  let ε := 8 * (Metric.diam (pointSet G drawing) + 1)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hdiam (d : β) (hd : d ∈ E(G)) : Metric.diam (edgeArc drawing d) < ε / 8 := by
    have hle := Metric.diam_mono (edgeArc_subset_pointSet hd) h.isCompact_pointSet.isBounded
    dsimp only [ε]
    linarith
  obtain ⟨e, hpoly, heV, heU, _⟩ := h.exists_homeomorph_polygonal_edges_of_diam_lt hε hdiam hU hGU
  exact ⟨e, hpoly, heV, heU⟩

end Graph
end GraphStraightening

namespace Graph

theorem IsDrawing.exists_homeomorph_polygonal_edges_dist_lt_const
    {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane} [G.Finite]
    (h : IsDrawing G drawing) {ε : ℝ} (hε : 0 < ε)
    {U : Set Plane} (hU : IsOpen U) (hGU : pointSet G drawing ⊆ U) :
    ∃ e : Plane ≃ₜ Plane, (∀ d ∈ E(G), IsPolygonal (e '' edgeArc drawing d)) ∧
      EqOn e id V(G) ∧ EqOn e id Uᶜ ∧ ∀ x, dist (e x) x < ε := by
  obtain ⟨n, hn, hdiam⟩ := h.exists_subdivisionDrawing_diam_lt (show 0 < ε / 8 by positivity)
  let f := subdivisionDrawing G drawing n
  let H := curveGraph f V(G)
  let _ : H.Finite := finite_curveGraph f (finite_vertexSet (G := G))
  have hH : IsDrawing H f := h.subdivision n
  have hpoint : pointSet H f = pointSet G drawing := pointSet_subdivisionDrawing hn
  obtain ⟨e, hpoly, hfixV, hfixU, hdist⟩ := hH.exists_homeomorph_polygonal_edges_of_diam_lt hε
    (fun d _ => hdiam d) hU (hpoint ▸ hGU)
  refine ⟨e, ?_, ?_, hfixU, hdist⟩
  · intro d hd
    have hP : IsPolyhedron (e '' edgeArc drawing d) := by
      rw [edgeArc_eq_iUnion_subdivisionDrawing hn ⟨d, hd⟩, image_iUnion]
      apply IsPolyhedron.iUnion
      intro i
      have hi : (⟨⟨d, hd⟩, i⟩ : Σ d : E(G), Fin (n d)) ∈ E(H) := mem_univ _
      exact (isPLBall_one_of_isArcBetween_of_isPolygonal
        (isArcBetween_image e (hH.edge_isArcBetween (hH.edge_param hi).2.2)) (hpoly _
            hi)).isPolyhedron
    exact hP.isPolygonal_of_isArcBetween
      (isArcBetween_image e (h.edge_isArcBetween (h.edge_param hd).2.2))
  · exact hfixV.mono (fun _ hx => Or.inl (Or.inl hx))

theorem IsDrawing.exists_homeomorph_polygonal_edges_dist_lt
    {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane} [G.Finite]
    (h : IsDrawing G drawing) {U : Set Plane} (hU : IsOpen U) (hGU : pointSet G drawing ⊆ U)
    {ε : Plane → ℝ}
    (hε : ∀ K : Set Plane, IsCompact K → K ⊆ U → ∃ c > 0, ∀ x ∈ K, c ≤ ε x) :
    ∃ e : Plane ≃ₜ Plane, (∀ d ∈ E(G), IsPolygonal (e '' edgeArc drawing d)) ∧
      EqOn e id V(G) ∧ EqOn e id Uᶜ ∧ ∀ x ∈ U, dist (e x) x < ε x := by
  obtain ⟨K, hK, hGK, hKU⟩ := exists_compact_between h.isCompact_pointSet hU hGU
  obtain ⟨c, hc, hbound⟩ := hε K hK hKU
  obtain ⟨e, hpoly, hfixV, hfixK, hdist⟩ :=
    h.exists_homeomorph_polygonal_edges_dist_lt_const hc isOpen_interior hGK
  refine ⟨e, hpoly, hfixV,
    hfixK.mono (compl_subset_compl.mpr (interior_subset.trans hKU)), ?_⟩
  intro x hxU
  by_cases hx : x ∈ interior K
  · exact (hdist x).trans_le (hbound x (interior_subset hx))
  · rw [hfixK hx, id_eq, dist_self]
    obtain ⟨a, ha, hax⟩ := hε {x} isCompact_singleton (singleton_subset_iff.mpr hxU)
    exact ha.trans_le (hax x (mem_singleton x))

theorem IsDrawing.exists_homeomorph_polygonal_edges_dist_lt_of_continuous
    {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane} [G.Finite]
    (h : IsDrawing G drawing) {ε : Plane → ℝ} (hε : Continuous ε) (hεpos : ∀ x, 0 < ε x)
    {U : Set Plane} (hU : IsOpen U) (hGU : pointSet G drawing ⊆ U) :
    ∃ e : Plane ≃ₜ Plane, (∀ d ∈ E(G), IsPolygonal (e '' edgeArc drawing d)) ∧
      EqOn e id V(G) ∧ EqOn e id Uᶜ ∧ ∀ x, dist (e x) x < ε x := by
  obtain ⟨e, hpoly, hfixV, hfixU, hdist⟩ := h.exists_homeomorph_polygonal_edges_dist_lt hU hGU
    (fun K hK _ => hK.exists_forall_le' hε.continuousOn (fun x _ => hεpos x))
  refine ⟨e, hpoly, hfixV, hfixU, fun x => ?_⟩
  by_cases hx : x ∈ U
  · exact hdist x hx
  · rw [hfixU hx, id_eq, dist_self]
    exact hεpos x

end Graph
