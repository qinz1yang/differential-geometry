module

public import DifferentialGeometry.Topology.Attachment.TransitionGluing
public import DifferentialGeometry.Topology.Embedding.SubtypePreimage

@[expose] public section

section

noncomputable section
open Set Topology
universe u
namespace TopCat.GlueData
variable {ι E : Type u} [TopologicalSpace E]
    (U : Set E) (hU : IsOpen U) (near : ι → ι → Bool)
    (J : {a : ι × ι // near a.1 a.2 = true} → E → E)
    (hJ : ∀ a, ContinuousOn (J a) U)
    (hrefl : ∀ i, near i i = true)
    (hsymm : ∀ i j, near i j = true → near j i = true)
    (hself : ∀ i x, x ∈ U → J ⟨(i, i), hrefl i⟩ x = x)
    (hinv : ∀ i j (h : near i j = true) x, x ∈ U → J ⟨(i, j), h⟩ x ∈ U →
      J ⟨(j, i), hsymm i j h⟩ (J ⟨(i, j), h⟩ x) = x)
    (htrans : ∀ i j k (hij : near i j = true) (hjk : near j k = true) x,
      x ∈ U → J ⟨(i, j), hij⟩ x ∈ U → J ⟨(j, k), hjk⟩ (J ⟨(i, j), hij⟩ x) ∈ U →
      ∃ hik : near i k = true,
        J ⟨(i, k), hik⟩ x = J ⟨(j, k), hjk⟩ (J ⟨(i, j), hij⟩ x))

theorem ofTransitionMaps_ι_eq_iff_graph (i j : ι) (z w : U) :
    (ofTransitionMaps U hU near J hJ hrefl hsymm hself hinv htrans).toGlueData.ι i z =
      (ofTransitionMaps U hU near J hJ hrefl hsymm hself hinv htrans).toGlueData.ι j w ↔
      ∃ h : near i j = true, J ⟨(i, j), h⟩ z = w :=
  ((ofTransitionMaps U hU near J hJ hrefl hsymm hself hinv htrans).ι_eq_iff_rel i j z w).trans
    (rel_iff_graph U hU near J hJ hrefl hsymm hself hinv htrans i j z w)

theorem ofTransitionMaps_near_of_nonempty_inter_range (i j : ι)
    (h : (range ((ofTransitionMaps U hU near J hJ hrefl hsymm hself hinv htrans).toGlueData.ι i) ∩
      range ((ofTransitionMaps U hU near J hJ hrefl hsymm hself hinv htrans).toGlueData.ι j)).Nonempty) :
    near i j = true := by
  obtain ⟨p, ⟨z, rfl⟩, w, hw⟩ := h
  exact ((ofTransitionMaps_ι_eq_iff_graph U hU near J hJ hrefl hsymm hself hinv htrans
    i j z w).mp hw.symm).choose

theorem ofTransitionMaps_mapsTo_of_subset_image (i j : ι) (h : near i j = true)
    {L : Set (ofTransitionMaps U hU near J hJ hrefl hsymm hself hinv htrans).toGlueData.glued}
    {W : Set E}
    (hL : L ⊆ (ofTransitionMaps U hU near J hJ hrefl hsymm hself hinv htrans).toGlueData.ι j ''
      {z : U | (z : E) ∈ W}) :
    MapsTo (J ⟨(i, j), h⟩)
      (Subtype.val '' ((ofTransitionMaps U hU near J hJ hrefl hsymm hself hinv htrans).toGlueData.ι i ⁻¹' L)) W := by
  rintro z ⟨u, hu, rfl⟩
  obtain ⟨v, hv, huv⟩ := hL hu
  obtain ⟨h', heq⟩ := (ofTransitionMaps_ι_eq_iff_graph U hU near J hJ hrefl hsymm hself hinv htrans
    i j u v).mp huv.symm
  exact heq ▸ hv

end TopCat.GlueData

end

end

section

noncomputable section
open Set Topology
universe u
namespace TopCat.GlueData
variable {ι E : Type u} [TopologicalSpace E]
    (U : Set E) (hU : IsOpen U) (near : ι → ι → Bool)
    (J : {a : ι × ι // near a.1 a.2 = true} → E → E)
    (hJ : ∀ a, ContinuousOn (J a) U)
    (hrefl : ∀ i, near i i = true)
    (hsymm : ∀ i j, near i j = true → near j i = true)
    (hself : ∀ i x, x ∈ U → J ⟨(i, i), hrefl i⟩ x = x)
    (hinv : ∀ i j (h : near i j = true) x, x ∈ U → J ⟨(i, j), h⟩ x ∈ U →
      J ⟨(j, i), hsymm i j h⟩ (J ⟨(i, j), h⟩ x) = x)
    (htrans : ∀ i j k (hij : near i j = true) (hjk : near j k = true) x,
      x ∈ U → J ⟨(i, j), hij⟩ x ∈ U → J ⟨(j, k), hjk⟩ (J ⟨(i, j), hij⟩ x) ∈ U →
      ∃ hik : near i k = true,
        J ⟨(i, k), hik⟩ x = J ⟨(j, k), hjk⟩ (J ⟨(i, j), hij⟩ x))

theorem ofTransitionMaps_compact_overlap (i j : ι)
    {L : Set (ofTransitionMaps U hU near J hJ hrefl hsymm hself hinv htrans).toGlueData.glued}
    {Wi Wj : Set E} (hL : IsCompact L) (hLn : L.Nonempty)
    (hLi : L ⊆ (ofTransitionMaps U hU near J hJ hrefl hsymm hself hinv htrans).toGlueData.ι i ''
      {z : U | (z : E) ∈ Wi})
    (hLj : L ⊆ (ofTransitionMaps U hU near J hJ hrefl hsymm hself hinv htrans).toGlueData.ι j ''
      {z : U | (z : E) ∈ Wj}) :
    let K := Subtype.val '' ((ofTransitionMaps U hU near J hJ hrefl hsymm hself hinv htrans).toGlueData.ι i ⁻¹' L)
    IsCompact K ∧ K ⊆ Wi ∧
      ∃ h : near i j = true, MapsTo (J ⟨(i, j), h⟩) K Wj := by
  dsimp only
  let D := ofTransitionMaps U hU near J hJ hrefl hsymm hself hinv htrans
  have hLi' : L ⊆ range (D.toGlueData.ι i) := hLi.trans (image_subset_range _ _)
  have hLj' : L ⊆ range (D.toGlueData.ι j) := hLj.trans (image_subset_range _ _)
  have hij : near i j = true :=
    ofTransitionMaps_near_of_nonempty_inter_range U hU near J hJ hrefl hsymm hself hinv htrans
      i j (hLn.mono (subset_inter hLi' hLj'))
  exact ⟨(D.ι_isOpenEmbedding i).isInducing.isCompact_image_subtype_preimage hL hLi',
    (D.ι_isOpenEmbedding i).injective.image_subtype_preimage_subset hLi,
    hij, ofTransitionMaps_mapsTo_of_subset_image U hU near J hJ hrefl hsymm hself hinv htrans i j hij hLj⟩

end TopCat.GlueData

end

end

section

noncomputable section
open Set Topology
universe uD uE uS uY uρ
namespace TopCat.GlueData

variable {E : Type uE} [TopologicalSpace E]

theorem eventually_eqOn_extend_of_transition_eqOn_compact
    {S : Type uS} {Y : S → Type uY} {ρ : Type uρ}
    (D : TopCat.GlueData.{uD}) (coord : ∀ i, D.U i → E)
    (hcoord : ∀ i, Continuous (coord i))
    (p : ρ → D.J) (rel : D.J → D.J → Bool)
    (trans : {a : D.J × D.J // rel a.1 a.2 = true} → E → E)
    (hgraph : ∀ (i j : D.J) (x : D.U i) (y : D.U j),
      D.toGlueData.ι i x = D.toGlueData.ι j y ↔
        ∃ h : rel i j = true, trans ⟨(i, j), h⟩ (coord i x) = coord j y)
    (l : Filter S) (W : ρ → Set E) (f : ρ → ∀ s, E → Y s) (b : ∀ s, Y s)
    (hcompat : ∀ (a a' : ρ) (h : rel (p a') (p a) = true) (K : Set E),
      IsCompact K → K ⊆ W a' → MapsTo (trans ⟨(p a', p a), h⟩) K (W a) →
      ∀ᶠ s in l, EqOn (fun z => f a s (trans ⟨(p a', p a), h⟩ z)) (f a' s) K) :
    ∀ (a a' : ρ) (L : Set D.toGlueData.glued), IsCompact L →
      L ⊆ (D.toGlueData.ι (p a) '' (coord (p a) ⁻¹' W a)) ∩
        (D.toGlueData.ι (p a') '' (coord (p a') ⁻¹' W a')) →
      ∀ᶠ s in l, EqOn
        (Function.extend (D.toGlueData.ι (p a))
          (fun x => f a s (coord (p a) x)) (fun _ => b s))
        (Function.extend (D.toGlueData.ι (p a'))
          (fun x => f a' s (coord (p a') x)) (fun _ => b s)) L := by
  intro a a' L hL hLsub
  by_cases hLn : L.Nonempty
  · have hLa : L ⊆ D.toGlueData.ι (p a) '' (coord (p a) ⁻¹' W a) :=
      hLsub.trans inter_subset_left
    have hLa' : L ⊆ D.toGlueData.ι (p a') '' (coord (p a') ⁻¹' W a') :=
      hLsub.trans inter_subset_right
    obtain ⟨x₀, hx₀⟩ := hLn
    obtain ⟨x₁, _, hx₁⟩ := hLa' hx₀
    obtain ⟨x₂, _, hx₂⟩ := hLa hx₀
    obtain ⟨hrel, -⟩ := (hgraph (p a') (p a) x₁ x₂).mp (hx₁.trans hx₂.symm)
    have hK : IsCompact (coord (p a') '' (D.toGlueData.ι (p a') ⁻¹' L)) := by
      apply IsCompact.image _ (hcoord (p a'))
      exact (D.ι_isOpenEmbedding (p a')).isEmbedding.isInducing.isCompact_preimage'
        hL (hLa'.trans (image_subset_range _ _))
    have hKW : coord (p a') '' (D.toGlueData.ι (p a') ⁻¹' L) ⊆ W a' := by
      rintro z ⟨x, hxL, rfl⟩
      obtain ⟨y, hyW, hyx⟩ := hLa' hxL
      have hxy : y = x := (D.ι_isOpenEmbedding (p a')).injective hyx
      rwa [hxy] at hyW
    have hKJ : MapsTo (trans ⟨(p a', p a), hrel⟩)
        (coord (p a') '' (D.toGlueData.ι (p a') ⁻¹' L)) (W a) := by
      rintro z ⟨x, hxL, rfl⟩
      obtain ⟨y, hyW, hyx⟩ := hLa hxL
      obtain ⟨h', heq⟩ := (hgraph (p a') (p a) x y).mp hyx.symm
      have hh : h' = hrel := Subsingleton.elim _ _
      rw [hh] at heq
      rw [heq]
      exact hyW
    filter_upwards [hcompat a a' hrel _ hK hKW hKJ] with s hs q hq
    obtain ⟨z, hz, hzp⟩ := hLa hq
    obtain ⟨w, hw, hwp⟩ := hLa' hq
    have hrep : D.toGlueData.ι (p a') w = D.toGlueData.ι (p a) z := hwp.trans hzp.symm
    obtain ⟨hnear', hJ⟩ := (hgraph (p a') (p a) w z).mp hrep
    have hcoord := hs (show coord (p a') w ∈ coord (p a') '' (D.toGlueData.ι (p a') ⁻¹' L) from
      ⟨w, by change D.toGlueData.ι (p a') w ∈ L; rwa [hwp], rfl⟩)
    change f a s (trans ⟨(p a', p a), hnear'⟩ (coord (p a') w)) = f a' s (coord (p a') w) at hcoord
    rw [hJ] at hcoord
    calc
      Function.extend (D.toGlueData.ι (p a))
          (fun x => f a s (coord (p a) x)) (fun _ => b s) q =
          f a s (coord (p a) z) := by
        rw [← hzp]
        have hinj : Function.Injective (fun x => D.toGlueData.ι (p a) x) :=
          (D.ι_isOpenEmbedding (p a)).injective
        exact hinj.extend_apply (fun x => f a s (coord (p a) x)) (fun _ => b s) z
      _ = f a' s (coord (p a') w) := hcoord
      _ = Function.extend (D.toGlueData.ι (p a'))
          (fun x => f a' s (coord (p a') x)) (fun _ => b s) q := by
        rw [← hwp]
        have hinj : Function.Injective (fun x => D.toGlueData.ι (p a') x) :=
          (D.ι_isOpenEmbedding (p a')).injective
        exact (hinj.extend_apply (fun x => f a' s (coord (p a') x)) (fun _ => b s) w).symm
  · exact Filter.Eventually.of_forall fun _ _ hq => (hLn ⟨_, hq⟩).elim

end TopCat.GlueData

end

end
