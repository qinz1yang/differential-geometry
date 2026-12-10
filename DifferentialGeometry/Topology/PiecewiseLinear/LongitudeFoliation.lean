module

public import Mathlib.Analysis.Convex.Contractible
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBallTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleIntersection
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalProduct
public import DifferentialGeometry.Topology.PiecewiseLinear.WalkArcPath
public import DifferentialGeometry.Topology.SimplicialComplex.EdgeConnectivity
public import DifferentialGeometry.Topology.PiecewiseLinear.CollarSectorPolyhedron
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Topology.Homotopy.Lifting
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalDiagram
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleArcs
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskCrosscutExtension
public import DifferentialGeometry.Topology.PiecewiseLinear.SphereDisk
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCylindricalTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.MeridianSlideInvariants
public import DifferentialGeometry.Topology.PiecewiseLinear.PLImage
public import Mathlib.RingTheory.Finiteness.Prod

public section

section CylindricalCircleCut

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem nullhomotopic_inclusion_of_compact_section
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {P A : Set X} {S J : Set Y} {f : X → Y} (hA : IsCompact A) (hAP : A ⊆ P)
    (hf : ContinuousOn f P) (hmap : MapsTo f P S) (hinj : InjOn f A)
    (himage : f '' A = J) (hJS : J ⊆ S)
    (hnull : (⟨fun x : P => ⟨f x, hmap x.2⟩,
      hf.domRestrict.subtype_mk _⟩ : C(P, S)).Nullhomotopic) :
    (⟨inclusion hJS, continuous_inclusion hJS⟩ : C(J, S)).Nullhomotopic := by
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let g : A → J := fun x => ⟨f x, himage ▸ mem_image_of_mem f x.2⟩
  have hg : Continuous g := ((hf.mono hAP).domRestrict).subtype_mk _
  have hgb : Function.Bijective g := by
    refine ⟨fun x y h => Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val h)), ?_⟩
    intro y
    obtain ⟨x, hx, hxy⟩ := himage.symm.subset y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let e := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective g hgb) hg
  let k : C(J, P) := ⟨fun y => ⟨e.symm y, hAP (e.symm y).2⟩,
    (continuous_subtype_val.comp e.symm.continuous).subtype_mk _⟩
  convert hnull.comp_left k using 1
  apply ContinuousMap.ext
  intro y
  exact Subtype.ext (congrArg Subtype.val (e.apply_symm_apply y)).symm

private theorem isConnected_preimage_of_two_point_fiber
    {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y]
    {P : Set X} {S J : Set Y} {f : X → Y} (hP : IsCompact P)
    (hJ : IsClosed J) (hJS : J ⊆ S) (hf : ContinuousOn f P)
    (hmap : MapsTo f P S) (hsurj : J ⊆ f '' P) {p : Y}
    (hconn : IsConnected (J \ {p})) (hclosure : closure (J \ {p}) = J)
    {a b : X} (hpair : ∀ x ∈ P ∩ f ⁻¹' J, ∀ y ∈ P ∩ f ⁻¹' J, f x = f y →
      x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    (hpa : f a = p) (hpb : f b = p)
    (hnull : (⟨fun x : P => ⟨f x, hmap x.2⟩,
      hf.domRestrict.subtype_mk _⟩ : C(P, S)).Nullhomotopic)
    (hnon : ¬ (⟨inclusion hJS, continuous_inclusion hJS⟩ : C(J, S)).Nullhomotopic) :
    IsConnected (P ∩ f ⁻¹' J) := by
  let K := P ∩ f ⁻¹' J
  have hK : IsCompact K := hP.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed hP.isClosed hJ) inter_subset_left
  have hKimage : f '' K = J := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · intro hy
      obtain ⟨x, hx, rfl⟩ := hsurj hy
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  refine ⟨?_, isPreconnected_closed_iff.mpr ?_⟩
  · obtain ⟨y, hy, -⟩ := hconn.nonempty
    obtain ⟨x, hx, -⟩ := hKimage.symm ▸ hy
    exact ⟨x, hx⟩
  · intro u v hu hv hcover humeet hvmeet
    by_contra hdis
    have hdis' : ∀ x ∈ K ∩ u, x ∉ K ∩ v := by
      rintro x hx hxv
      exact hdis ⟨x, hx.1, hx.2, hxv.2⟩
    have hAc : IsCompact (K ∩ u) := hK.inter_right hu
    have hBc : IsCompact (K ∩ v) := hK.inter_right hv
    have hAclosed := (hAc.image_of_continuousOn (hf.mono
      (inter_subset_left.trans inter_subset_left))).isClosed
    have hBclosed := (hBc.image_of_continuousOn (hf.mono
      (inter_subset_left.trans inter_subset_left))).isClosed
    have hcover' : J ⊆ (f '' (K ∩ u)) ∪ (f '' (K ∩ v)) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hKimage.symm ▸ hy
      exact (hcover hx).elim (fun h => Or.inl ⟨x, ⟨hx, h⟩, rfl⟩)
        (fun h => Or.inr ⟨x, ⟨hx, h⟩, rfl⟩)
    have hinter : ∀ y ∈ f '' (K ∩ u), y ∈ f '' (K ∩ v) → y = p := by
      rintro y ⟨x, hx, rfl⟩ ⟨z, hz, hzx⟩
      rcases hpair x hx.1 z hz.1 hzx.symm with h | h | h
      · exact (hdis' x hx (h.symm ▸ hz)).elim
      · exact h.1 ▸ hpa
      · exact h.1 ▸ hpb
    have hside : J \ {p} ⊆ f '' (K ∩ u) ∨ J \ {p} ⊆ f '' (K ∩ v) := by
      by_contra hn
      have hn := not_or.mp hn
      obtain ⟨x, hx, hxu⟩ := not_subset.mp hn.1
      obtain ⟨y, hy, hyv⟩ := not_subset.mp hn.2
      obtain ⟨z, hz, hzu, hzv⟩ := isPreconnected_closed_iff.mp hconn.isPreconnected
        _ _ hAclosed hBclosed (sdiff_subset.trans hcover')
        ⟨y, hy, (hcover' hy.1).resolve_right hyv⟩
        ⟨x, hx, (hcover' hx.1).resolve_left hxu⟩
      exact hz.2 (hinter z hzu hzv)
    have finish {A B : Set X} (hAc : IsCompact A) (hAK : A ⊆ K) (hBK : B ⊆ K)
        (hBne : B.Nonempty) (hAB : Disjoint A B) (honto : f '' A = J) : False := by
      have hinj : InjOn f A := by
        intro x hx y hy hxy
        by_contra hne
        have hab : a ∈ A ∧ b ∈ A := by
          rcases hpair x (hAK hx) y (hAK hy) hxy with h | h | h
          · exact (hne h).elim
          · exact ⟨h.1 ▸ hx, h.2 ▸ hy⟩
          · exact ⟨h.2 ▸ hy, h.1 ▸ hx⟩
        obtain ⟨z, hz⟩ := hBne
        obtain ⟨w, hw, hwz⟩ := honto.symm ▸ (hBK hz).2
        rcases hpair w (hAK hw) z (hBK hz) hwz with h | h | h
        · exact disjoint_left.mp hAB hw (h.symm ▸ hz)
        · exact disjoint_left.mp hAB hab.2 (h.2 ▸ hz)
        · exact disjoint_left.mp hAB hab.1 (h.2 ▸ hz)
      exact hnon (nullhomotopic_inclusion_of_compact_section hAc
        (hAK.trans inter_subset_left) hf hmap hinj honto hJS hnull)
    rcases hside with hside | hside
    · apply finish hAc inter_subset_left inter_subset_left hvmeet
        (disjoint_left.mpr hdis')
      exact Subset.antisymm (image_subset_iff.mpr fun x hx => hx.1.2)
        (hclosure ▸ closure_minimal hside hAclosed)
    · apply finish hBc inter_subset_left inter_subset_left humeet
        (disjoint_left.mpr fun x hx hy => hdis' x hy hx)
      exact Subset.antisymm (image_subset_iff.mpr fun x hx => hx.1.2)
        (hclosure ▸ closure_minimal hside hBclosed)

theorem IsCylindricalDiagram.isConnected_preimage_circle_of_singleton_seam
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E × ℝ → F} {P : Set E} {S J : Set F} {n : ℕ}
    (hf : IsCylindricalDiagram f P S) (hP : IsPLBall n P)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1)) (hJ : IsPLSphere 1 J) (hJS : J ⊆ S)
    {p : F} (hinter : J ∩ f '' (P ×ˢ ({0} : Set ℝ)) = {p})
    (hnon : ¬ (⟨inclusion hJS, continuous_inclusion hJS⟩ : C(J, S)).Nullhomotopic) :
    IsConnected ((P ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' J) := by
  have hp := hinter.symm.subset (mem_singleton p)
  obtain ⟨⟨a, t⟩, ⟨ha, ht⟩, hap⟩ := hp.2
  have ht : t = 0 := ht
  subst t
  let T := P ×ˢ Icc (0 : ℝ) 1
  have hmap : MapsTo f T S := fun x hx => hf.image_eq ▸ mem_image_of_mem f hx
  let F : C(T, S) := ⟨fun x => ⟨f x, hmap x.2⟩,
    hf.isPiecewiseAffineOn.continuousOn.domRestrict.subtype_mk _⟩
  let _ : ContractibleSpace P := hP.contractibleSpace
  let _ : ContractibleSpace (Icc (0 : ℝ) 1) := (convex_Icc (0 : ℝ) 1).contractibleSpace
    ⟨0, le_rfl, zero_le_one⟩
  let _ : ContractibleSpace T :=
    (Homeomorph.Set.prod P (Icc (0 : ℝ) 1)).contractibleSpace_iff.mpr inferInstance
  have hnull : F.Nullhomotopic :=
    (id_nullhomotopic T).comp_right F
  apply isConnected_preimage_of_two_point_fiber (hP.isPolyhedron.isCompact.prod isCompact_Icc)
    hJ.isPolyhedron.isClosed hJS hf.isPiecewiseAffineOn.continuousOn hmap
    (hf.image_eq.symm ▸ hJS) (hJ.isConnected_sdiff_singleton_one p)
    (hJ.closure_sdiff_singleton_one p) (a := (a, 0)) (b := (a, 1))
    ?_ hap ((hends a ha).symm.trans hap) hnull hnon
  intro x hx y hy hxy
  rcases hf.eq_or_endpoints x hx.1 y hy.1 hxy with heq | heq | heq
  · exact Or.inl heq
  · have hxp : f x = p := hinter.subset ⟨hx.2, x, ⟨hx.1.1, heq.1⟩, rfl⟩
    have hxbase := (hf.eq_iff_fst_eq_and_circle_eq hends hx.1
      ⟨ha, le_rfl, zero_le_one⟩).mp (hxp.trans hap.symm)
    have hybase := (hf.eq_iff_fst_eq_and_circle_eq hends hy.1
      ⟨ha, le_rfl, zero_le_one⟩).mp (hxy.symm.trans (hxp.trans hap.symm))
    exact Or.inr (Or.inl ⟨Prod.ext hxbase.1 heq.1, Prod.ext hybase.1 heq.2⟩)
  · have hyp : f y = p := hinter.subset ⟨hy.2, y, ⟨hy.1.1, heq.2⟩, rfl⟩
    have hxbase := (hf.eq_iff_fst_eq_and_circle_eq hends hx.1
      ⟨ha, le_rfl, zero_le_one⟩).mp (hxy.trans (hyp.trans hap.symm))
    have hybase := (hf.eq_iff_fst_eq_and_circle_eq hends hy.1
      ⟨ha, le_rfl, zero_le_one⟩).mp (hyp.trans hap.symm)
    exact Or.inr (Or.inr ⟨Prod.ext hxbase.1 heq.1, Prod.ext hybase.1 heq.2⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end CylindricalCircleCut

section PolyhedralArc

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
private theorem isPLPath_edgePath {K : Geometry.SimplicialComplex ℝ E}
    {u v : K.vertices} (h : (SimplicialComplex.edgeGraph K).Adj u v) : IsPLPath (edgePath h) := by
  refine (isPiecewiseAffineOn_of_affine_of_isHPolytope
    (AffineMap.lineMap (u : E) (v : E)) isHPolytope_Icc).congr fun t ht => ?_
  rw [Path.extend_apply _ ht, edgePath_apply, AffineMap.lineMap_apply_module]

open Classical in
private theorem isPLPath_arcPath {K : Geometry.SimplicialComplex ℝ E} :
    ∀ {u v : K.vertices} (p : (SimplicialComplex.edgeGraph K).Walk u v), IsPLPath (arcPath p)
  | _, _, .nil => isPLPath_of_forall_eq _ (fun t ht => by
      rw [arcPath_nil, Path.extend_apply _ ht]; rfl)
  | _, _, .cons h .nil => by rw [arcPath_cons_nil]; exact isPLPath_edgePath h
  | _, _, .cons h (.cons h' p) => by
      rw [arcPath_cons_cons]
      exact (isPLPath_edgePath h).trans (isPLPath_arcPath (.cons h' p))

open Classical in
theorem exists_isPLHomeomorphOn_Icc_arcCarrier_of_isPath
    [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E}
    {u v : K.vertices} (p : (SimplicialComplex.edgeGraph K).Walk u v)
    (hp : p.IsPath) (hpos : 0 < p.length) :
    ∃ γ : ℝ → E, IsPLHomeomorphOn γ (Icc 0 1) (arcCarrier p) ∧
      γ 0 = u ∧ γ 1 = v := by
  let γ : ℝ → E := fun t => (arcPath p).extend t
  have himage : γ '' Icc (0 : ℝ) 1 = arcCarrier p := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, by dsimp [γ]; rw [Path.extend_apply _ ht]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, by dsimp [γ]; rw [Path.extend_apply _ t.2]⟩
  have hinj : InjOn γ (Icc 0 1) := by
    intro s hs t ht hst
    have heq := arcPath_injective p hp hpos (Subtype.ext
      (show (arcPath p ⟨s, hs⟩ : E) = (arcPath p ⟨t, ht⟩ : E) by
        simpa only [γ, Path.extend_apply _ hs, Path.extend_apply _ ht] using hst))
    exact congrArg Subtype.val heq
  refine ⟨γ, ?_, ?_, ?_⟩
  · rw [← himage]
    exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
      isHPolytope_Icc.isPolyhedron (isPLPath_arcPath p) hinj.bijOn_image
  · change ((arcPath p).extend 0 : E) = u
    rw [Path.extend_zero]
    rfl
  · change ((arcPath p).extend 1 : E) = v
    rw [Path.extend_one]
    rfl

open Classical in
theorem IsPolyhedron.exists_isPLHomeomorphOn_Icc_subset_of_isPreconnected
    [FiniteDimensional ℝ E] {P : Set E} (hP : IsPolyhedron P) (hconn : IsPreconnected P)
    {x y : E} (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) :
    ∃ γ : ℝ → E, IsPLHomeomorphOn γ (Icc 0 1) (γ '' Icc 0 1) ∧
      γ 0 = x ∧ γ 1 = y ∧ γ '' Icc 0 1 ⊆ P := by
  obtain ⟨K, hKfin, hKspace⟩ := hP.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  let q : Fin 2 → E := ![x, y]
  obtain ⟨L, hLK, hLfin, hLq⟩ := exists_isSubdivision_subcomplexes K
    (fun i : Fin 2 => ({q i} : Set E)) (fun _ => (isHPolytope_singleton _).isPolyhedron)
    (fun i => singleton_subset_iff.mpr (hKspace.symm ▸ by fin_cases i <;> assumption))
  let _ : Finite L.faces := hLfin.to_subtype
  have hLspace : L.space = P := hLK.space_eq.trans hKspace
  have hv (i : Fin 2) : q i ∈ L.vertices := by
    obtain ⟨s, ⟨hs, hsub⟩, -⟩ := mem_iUnion₂.mp ((hLq i).subset (mem_singleton (q i)))
    obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces hs
    have heq : v = q i := hsub (subset_convexHull ℝ _ hv)
    rw [← heq]
    exact L.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  let a : L.vertices := ⟨x, hv 0⟩
  let b : L.vertices := ⟨y, hv 1⟩
  obtain ⟨p, hp⟩ := (DifferentialGeometry.Topology.SimplicialComplex.edgeGraph_preconnected_of_isPreconnected_space L
    (hLspace.symm ▸ hconn)).exists_isPath a b
  have hpos : 0 < p.length := by
    by_contra h
    have heq := p.eq_of_length_eq_zero (Nat.eq_zero_of_not_pos h)
    exact hne (congrArg Subtype.val heq)
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := exists_isPLHomeomorphOn_Icc_arcCarrier_of_isPath p hp hpos
  refine ⟨γ, ?_, hγ0, hγ1, ?_⟩
  · rw [hγ.image_eq]
    exact hγ
  · rw [hγ.image_eq, ← hLspace]
    exact pathCarrier_subset_space (arcPath p)

end DifferentialGeometry.Topology.PiecewiseLinear
end PolyhedralArc

section CutCircleArc

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem isPLSphere_image_Icc_of_eq_or_endpoints
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : ℝ → F} (hg : IsPiecewiseAffineOn g (Icc 0 1)) (hends : g 0 = g 1)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, g s = g t →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :
    IsPLSphere 1 (g '' Icc 0 1) := by
  let f : ℝ × ℝ → F := fun z => g z.2
  have hprod : IsPolyhedron (({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    (isHPolytope_singleton 0).isPolyhedron.prod isHPolytope_Icc.isPolyhedron
  have hf : IsCylindricalDiagram f {0} (g '' Icc 0 1) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hs := (isPiecewiseAffineOn_of_affine
        (LinearMap.snd ℝ ℝ ℝ).toAffineMap isOpen_univ).mono_of_isPolyhedron hprod
        (subset_univ _)
      have h := hg.comp hs
      change IsPiecewiseAffineOn f (({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ∩
        Prod.snd ⁻¹' Icc 0 1) at h
      rw [inter_eq_left.mpr (show ({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ⊆
        Prod.snd ⁻¹' Icc 0 1 from fun _ hx => hx.2)] at h
      exact h
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.2, hx.2, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨(0, t), ⟨rfl, ht⟩, rfl⟩
    · have hslice (r : ℝ) : f '' (({0} : Set ℝ) ×ˢ {r}) = {g r} := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact congrArg g hx.2
        · rintro rfl
          exact ⟨(0, r), ⟨rfl, rfl⟩, rfl⟩
      rw [hslice, hslice, hends]
    · intro x hx y hy hxy
      rcases hinj x.2 hx.2 y.2 hy.2 hxy with h | h | h
      · exact Or.inl (Prod.ext (hx.1.trans hy.1.symm) h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have h := hf.isPLSphere_fiber (fun _ _ => hends) (mem_singleton (0 : ℝ))
  rwa [hf.image_eq] at h

theorem IsCylindricalDiagram.preimage_circle_eq_of_spanning_arc
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E × ℝ → F} {P : Set E} {S J : Set F}
    (hf : IsCylindricalDiagram f P S)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1)) (hJ : IsPLSphere 1 J)
    {a : E} (ha : a ∈ P)
    (hinter : J ∩ f '' (P ×ˢ ({0} : Set ℝ)) = {f (a, 0)})
    {γ : ℝ → E × ℝ} {A : Set (E × ℝ)} (hγ : IsPLHomeomorphOn γ (Icc 0 1) A)
    (hA : A ⊆ (P ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' J)
    (hγ0 : γ 0 = (a, 0)) (hγ1 : γ 1 = (a, 1)) :
    (P ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' J = A := by
  have hγmap (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := hA (hγ.bijOn.mapsTo ht)
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hseam {x : E × ℝ} (hx : x ∈ (P ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' J)
      (ht : x.2 = 0 ∨ x.2 = 1) : x.1 = a := by
    have hxp : f x = f (a, 0) := by
      rcases ht with ht | ht
      · exact hinter.subset ⟨hx.2, x, ⟨hx.1.1, ht⟩, rfl⟩
      · apply hinter.subset
        refine ⟨hx.2, (x.1, 0), ⟨hx.1.1, rfl⟩, ?_⟩
        rw [hends x.1 hx.1.1]
        exact congrArg f (Prod.ext rfl ht.symm)
    exact ((hf.eq_iff_fst_eq_and_circle_eq hends hx.1 ⟨ha, hzero⟩).mp hxp).1
  have hγheight {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {r : ℝ}
      (hr : r = 0 ∨ r = 1) (htr : (γ t).2 = r) : t = r := by
    have hbase := hseam (hγmap t ht) (htr ▸ hr)
    rcases hr with rfl | rfl
    · exact hγ.bijOn.injOn ht hzero ((Prod.ext hbase htr).trans hγ0.symm)
    · exact hγ.bijOn.injOn ht hone ((Prod.ext hbase htr).trans hγ1.symm)
  have hcomp : IsPiecewiseAffineOn (f ∘ γ) (Icc 0 1) := by
    have h := hf.isPiecewiseAffineOn.comp hγ.isPiecewiseAffineOn
    rwa [inter_eq_left.mpr (show Icc (0 : ℝ) 1 ⊆
      γ ⁻¹' (P ×ˢ Icc (0 : ℝ) 1) from fun t ht => (hγmap t ht).1)] at h
  have hloop : IsPLSphere 1 (f '' A) := by
    rw [← hγ.image_eq, ← image_comp]
    apply isPLSphere_image_Icc_of_eq_or_endpoints hcomp
      (by simpa only [Function.comp_apply, hγ0, hγ1] using hends a ha)
    intro s hs t ht hst
    rcases hf.eq_or_endpoints (γ s) (hγmap s hs).1 (γ t) (hγmap t ht).1 hst with
      h | h | h
    · exact Or.inl (hγ.bijOn.injOn hs ht h)
    · exact Or.inr (Or.inl ⟨hγheight hs (Or.inl rfl) h.1,
        hγheight ht (Or.inr rfl) h.2⟩)
    · exact Or.inr (Or.inr ⟨hγheight hs (Or.inr rfl) h.1,
        hγheight ht (Or.inl rfl) h.2⟩)
  have himage : f '' A = J := eq_of_subset_of_isPLSphere_one hloop hJ
    (image_subset_iff.mpr fun x hx => (hA hx).2)
  apply Subset.antisymm ?_ hA
  intro x hx
  obtain ⟨y, hy, hyx⟩ := himage.symm.subset hx.2
  rcases hf.eq_or_endpoints y (hA hy).1 x hx.1 hyx with h | h | h
  · exact h ▸ hy
  · have heq : x = γ 1 := (Prod.ext (hseam hx (Or.inr h.2)) h.2).trans hγ1.symm
    exact heq ▸ hγ.bijOn.mapsTo hone
  · have heq : x = γ 0 := (Prod.ext (hseam hx (Or.inl h.2)) h.2).trans hγ0.symm
    exact heq ▸ hγ.bijOn.mapsTo hzero

theorem IsCylindricalDiagram.exists_isPLHomeomorphOn_Icc_preimage_circle_of_singleton_seam
    {E : Type} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : E × ℝ → F} {P : Set E} {S J : Set F} {n : ℕ}
    (hf : IsCylindricalDiagram f P S) (hP : IsPLBall n P)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1)) (hJ : IsPLSphere 1 J) (hJS : J ⊆ S)
    {p : F} (hinter : J ∩ f '' (P ×ˢ ({0} : Set ℝ)) = {p})
    (hnon : ¬ (⟨inclusion hJS, continuous_inclusion hJS⟩ : C(J, S)).Nullhomotopic) :
    ∃ (a : E) (γ : ℝ → E × ℝ), a ∈ P ∧ f (a, 0) = p ∧
      IsPLHomeomorphOn γ (Icc 0 1) ((P ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' J) ∧
      γ 0 = (a, 0) ∧ γ 1 = (a, 1) := by
  have hp := hinter.symm.subset (mem_singleton p)
  obtain ⟨⟨a, t⟩, ⟨ha, ht⟩, hap⟩ := hp.2
  have ht : t = 0 := ht
  subst t
  have hcut := hf.isPiecewiseAffineOn.isPolyhedron_inter_preimage_of_isPolyhedron
    (hP.isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hJ.isPolyhedron
  have hc := hf.isConnected_preimage_circle_of_singleton_seam hP hends hJ hJS hinter hnon
  have ha0 : (a, (0 : ℝ)) ∈ (P ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' J :=
    ⟨⟨ha, le_rfl, zero_le_one⟩, by change f (a, 0) ∈ J; rw [hap]; exact hp.1⟩
  have ha1 : (a, (1 : ℝ)) ∈ (P ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' J :=
    ⟨⟨ha, zero_le_one, le_rfl⟩, by change f (a, 1) ∈ J; rw [← hends a ha]; exact ha0.2⟩
  obtain ⟨γ, hγ, hγ0, hγ1, hγsub⟩ :=
    hcut.exists_isPLHomeomorphOn_Icc_subset_of_isPreconnected hc.isPreconnected ha0 ha1
      (fun h => zero_ne_one (congrArg Prod.snd h))
  have heq := hf.preimage_circle_eq_of_spanning_arc hends hJ ha
    (hap.symm ▸ hinter) hγ hγsub hγ0 hγ1
  exact ⟨a, γ, ha, hap, heq.symm ▸ hγ, hγ0, hγ1⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end CutCircleArc

section ProperLongitudeArc

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem IsCylindricalDiagram.preimage_circle_inter_ends_eq_pair
    {f : E × ℝ → F} {P : Set E} {S J : Set F} (hf : IsCylindricalDiagram f P S)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1)) {a : E} (ha : a ∈ P)
    (hinter : J ∩ f '' (P ×ˢ ({0} : Set ℝ)) = {f (a, 0)}) :
    (P ×ˢ ({0, 1} : Set ℝ)) ∩ f ⁻¹' J = {(a, 0), (a, 1)} := by
  have hp : f (a, 0) ∈ J := (hinter.symm.subset (mem_singleton _)).1
  ext x
  constructor
  · rintro ⟨⟨hxP, ht | ht⟩, hxJ⟩
    · have hxp : f x = f (a, 0) := hinter.subset ⟨hxJ, x, ⟨hxP, ht⟩, rfl⟩
      have hxI : x ∈ P ×ˢ Icc (0 : ℝ) 1 :=
        ⟨hxP, by rw [ht]; exact ⟨le_rfl, zero_le_one⟩⟩
      have hb := ((hf.eq_iff_fst_eq_and_circle_eq hends hxI
        ⟨ha, le_rfl, zero_le_one⟩).mp hxp).1
      exact Or.inl (Prod.ext hb ht)
    · have hfzero : f (x.1, 0) = f x :=
        (hends x.1 hxP).trans (congrArg f (Prod.ext rfl ht.symm))
      have hxp : f x = f (a, 0) := hinter.subset
        ⟨hxJ, (x.1, 0), ⟨hxP, rfl⟩, hfzero⟩
      have hxI : x ∈ P ×ˢ Icc (0 : ℝ) 1 :=
        ⟨hxP, by rw [ht]; exact ⟨zero_le_one, le_rfl⟩⟩
      have hb := ((hf.eq_iff_fst_eq_and_circle_eq hends hxI
        ⟨ha, le_rfl, zero_le_one⟩).mp hxp).1
      exact Or.inr (Prod.ext hb ht)
  · rintro (rfl | rfl)
    · exact ⟨⟨ha, Or.inl rfl⟩, hp⟩
    · exact ⟨⟨ha, Or.inr rfl⟩, by change f (a, 1) ∈ J; rw [← hends a ha]; exact hp⟩

theorem IsCylindricalDiagram.image_open_preimage_circle_eq_sdiff
    {f : E × ℝ → F} {P : Set E} {S J : Set F} (hf : IsCylindricalDiagram f P S)
    (hJS : J ⊆ S) {p : F}
    (hinter : J ∩ f '' (P ×ˢ ({0} : Set ℝ)) = {p}) :
    f '' ((P ×ˢ Ioo (0 : ℝ) 1) ∩ f ⁻¹' J) = J \ {p} := by
  have hp := hinter.symm.subset (mem_singleton p)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨hx.2, ?_⟩
    intro hxp
    obtain ⟨z, hz, hzp⟩ := hp.2
    have hzI : z ∈ P ×ˢ Icc (0 : ℝ) 1 :=
      ⟨hz.1, by rw [hz.2]; exact ⟨le_rfl, zero_le_one⟩⟩
    rcases hf.eq_or_endpoints x ⟨hx.1.1, hx.1.2.1.le, hx.1.2.2.le⟩ z hzI
        (hxp.trans hzp.symm) with h | h | h
    · exact hx.1.2.1.ne' ((congrArg Prod.snd h).trans hz.2)
    · exact hx.1.2.1.ne' h.1
    · exact hx.1.2.2.ne h.1
  · rintro ⟨hy, hyp⟩
    obtain ⟨x, hx, rfl⟩ := hf.image_eq.symm.subset (hJS hy)
    have hzero : x.2 ≠ 0 := fun ht =>
      hyp (hinter.subset ⟨hy, x, ⟨hx.1, ht⟩, rfl⟩)
    have hone : x.2 ≠ 1 := fun ht => hyp (hinter.subset
      ⟨hy, hf.image_top_eq_bottom.subset ⟨x, ⟨hx.1, ht⟩, rfl⟩⟩)
    exact ⟨x, ⟨⟨hx.1, lt_of_le_of_ne hx.2.1 hzero.symm,
      lt_of_le_of_ne hx.2.2 hone⟩, hy⟩, rfl⟩

theorem IsCylindricalDiagram.exists_proper_cut_arc_of_singleton_seam
    {E : Type} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : E × ℝ → F} {P : Set E} {S J : Set F} {n : ℕ}
    (hf : IsCylindricalDiagram f P S) (hP : IsPLBall n P)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1)) (hJ : IsPLSphere 1 J) (hJS : J ⊆ S)
    {p : F} (hinter : J ∩ f '' (P ×ˢ ({0} : Set ℝ)) = {p})
    (hnon : ¬ (⟨inclusion hJS, continuous_inclusion hJS⟩ : C(J, S)).Nullhomotopic) :
    ∃ (a : E) (γ : ℝ → E × ℝ), a ∈ P ∧ f (a, 0) = p ∧
      IsPLHomeomorphOn γ (Icc 0 1) ((P ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' J) ∧
      γ 0 = (a, 0) ∧ γ 1 = (a, 1) ∧
      γ '' Ioo 0 1 = (P ×ˢ Ioo (0 : ℝ) 1) ∩ f ⁻¹' J ∧
      (γ '' Icc 0 1) ∩ (P ×ˢ ({0, 1} : Set ℝ)) = {(a, 0), (a, 1)} ∧
      (f ∘ γ) '' Ioo 0 1 = J \ {p} := by
  obtain ⟨a, γ, ha, hap, hγ, hγ0, hγ1⟩ :=
    hf.exists_isPLHomeomorphOn_Icc_preimage_circle_of_singleton_seam
      hP hends hJ hJS hinter hnon
  have hend := hf.preimage_circle_inter_ends_eq_pair hends ha (hap.symm ▸ hinter)
  have hopen : γ '' Ioo 0 1 = (P ×ˢ Ioo (0 : ℝ) 1) ∩ f ⁻¹' J := by
    rw [hγ.image_Ioo_eq_sdiff_endpoints zero_lt_one, hγ0, hγ1, ← hend]
    ext x
    simp only [mem_sdiff, mem_inter_iff, mem_prod, mem_Icc, mem_Ioo,
      mem_insert_iff, mem_singleton_iff, mem_preimage]
    constructor
    · rintro ⟨⟨⟨hxP, hx0, hx1⟩, hxJ⟩, hnot⟩
      exact ⟨⟨hxP, lt_of_le_of_ne hx0 (fun h => hnot ⟨⟨hxP, Or.inl h.symm⟩, hxJ⟩),
        lt_of_le_of_ne hx1 (fun h => hnot ⟨⟨hxP, Or.inr h⟩, hxJ⟩)⟩, hxJ⟩
    · rintro ⟨⟨hxP, hx0, hx1⟩, hxJ⟩
      exact ⟨⟨⟨hxP, hx0.le, hx1.le⟩, hxJ⟩,
        fun h => h.1.2.elim hx0.ne' hx1.ne⟩
  refine ⟨a, γ, ha, hap, hγ, hγ0, hγ1, hopen, ?_, ?_⟩
  · rw [hγ.image_eq, ← hend]
    ext x
    simp only [mem_inter_iff, mem_prod, mem_Icc, mem_insert_iff, mem_singleton_iff]
    constructor
    · exact fun h => ⟨h.2, h.1.2⟩
    · rintro ⟨⟨hxP, hx | hx⟩, hxJ⟩
      · exact ⟨⟨⟨hxP, by rw [hx]; exact ⟨le_rfl, zero_le_one⟩⟩, hxJ⟩,
          hxP, Or.inl hx⟩
      · exact ⟨⟨⟨hxP, by rw [hx]; exact ⟨zero_le_one, le_rfl⟩⟩, hxJ⟩,
          hxP, Or.inr hx⟩
  · rw [image_comp, hopen]
    exact hf.image_open_preimage_circle_eq_sdiff hJS hinter

end DifferentialGeometry.Topology.PiecewiseLinear
end ProperLongitudeArc

section BoundaryLongitudeCut

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsCylindricalDiagram.exists_proper_boundary_longitude_cut
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (D : Geometry.SimplicialComplex ℝ E) (M : Geometry.SimplicialComplex ℝ F)
    [Finite D.faces] [Finite M.faces] (hD : IsPLBall 2 D.space)
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hdim : Module.finrank ℝ F = 3)
    {f : E × ℝ → F} (hf : IsCylindricalDiagram f D.space M.space)
    (hends : ∀ x ∈ D.space, f (x, 0) = f (x, 1)) {J : Set F}
    (hJ : IsPLSphere 1 J) (hJB : J ⊆ (boundaryComplex 3 M).space)
    (hnon : ¬ (⟨inclusion (hJB.trans (boundaryComplex_space_subset 3 M)),
      continuous_inclusion _⟩ : C(J, M.space)).Nullhomotopic) {p : F}
    (htrace : J ∩ f '' ((boundaryComplex 2 D).space ×ˢ ({0} : Set ℝ)) = {p}) :
    ∃ (a : E) (γ : ℝ → E × ℝ), a ∈ (boundaryComplex 2 D).space ∧ f (a, 0) = p ∧
      IsPLHomeomorphOn γ (Icc 0 1) ((D.space ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' J) ∧
      γ 0 = (a, 0) ∧ γ 1 = (a, 1) ∧
      γ '' Icc 0 1 ⊆ (boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1 ∧
      γ '' Ioo 0 1 = (D.space ×ˢ Ioo (0 : ℝ) 1) ∩ f ⁻¹' J ∧
      (γ '' Icc 0 1) ∩ ((boundaryComplex 2 D).space ×ˢ ({0} : Set ℝ)) = {(a, 0)} ∧
      (γ '' Icc 0 1) ∩ ((boundaryComplex 2 D).space ×ˢ ({1} : Set ℝ)) = {(a, 1)} ∧
      (f ∘ γ) '' Ioo 0 1 = J \ {p} := by
  have hDbd := boundaryComplex_space_subset 2 D
  have hfull : J ∩ f '' (D.space ×ˢ ({0} : Set ℝ)) = {p} :=
    (hf.meridian_trace_eq_rim_trace D M hD hM hdim hJB (by norm_num)).trans htrace
  have hside : (D.space ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' J ⊆
      (boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1 := by
    rintro z ⟨hz, hzJ⟩
    have hJside : J ⊆ f '' ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1) := by
      rw [hf.image_side_eq_boundaryComplex D M hD hM hdim]
      exact hJB
    obtain ⟨w, hw, heq⟩ := hJside hzJ
    have hfst := ((hf.eq_iff_fst_eq_and_circle_eq hends ⟨hDbd hw.1, hw.2⟩ hz).mp heq).1
    exact ⟨hfst ▸ hw.1, hz.2⟩
  obtain ⟨a, γ, -, hap, hγ, hγ0, hγ1, hopen, hcap, hmap⟩ :=
    hf.exists_proper_cut_arc_of_singleton_seam hD hends hJ
      (hJB.trans (boundaryComplex_space_subset 3 M)) hfull hnon
  have hγside : γ '' Icc 0 1 ⊆ (boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1 :=
    hγ.image_eq.subset.trans hside
  have hzero : (a, (0 : ℝ)) ∈ γ '' Icc 0 1 :=
    ⟨0, by norm_num, hγ0⟩
  have hone : (a, (1 : ℝ)) ∈ γ '' Icc 0 1 :=
    ⟨1, by norm_num, hγ1⟩
  have ha := (hγside hzero).1
  refine ⟨a, γ, ha, hap, hγ, hγ0, hγ1, hγside, hopen, ?_, ?_, hmap⟩
  · ext z
    constructor
    · rintro ⟨hz, hzbot⟩
      rcases hcap.subset ⟨hz, hDbd hzbot.1, Or.inl hzbot.2⟩ with h | h
      · exact h
      · exact (one_ne_zero ((congrArg Prod.snd h).symm.trans hzbot.2)).elim
    · rintro rfl
      exact ⟨hzero, ha, rfl⟩
  · ext z
    constructor
    · rintro ⟨hz, hztop⟩
      rcases hcap.subset ⟨hz, hDbd hztop.1, Or.inr hztop.2⟩ with h | h
      · exact (zero_ne_one ((congrArg Prod.snd h).symm.trans hztop.2)).elim
      · exact h
    · rintro rfl
      exact ⟨hone, ha, rfl⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end BoundaryLongitudeCut

section MeridianProjection

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.projection_of_singleton_product_fibers
    {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {P : Set E} {J : Set F} {Q : Set G} {K S : Set H} {g : E → H} {f : F × G → H}
    (hg : IsPLHomeomorphOn g P K) (hP : IsPolyhedron P)
    (hf : IsPLHomeomorphOn f (J ×ˢ Q) S) (hKS : K ⊆ S)
    (hmark : ∀ q ∈ Q, ∃ z ∈ J, K ∩ f '' (J ×ˢ {q}) = {f (z, q)}) :
    IsPLHomeomorphOn (fun x => (Function.invFunOn f (J ×ˢ Q) (g x)).2) P Q ∧
      ∀ x ∈ P, g x ∈ f '' (J ×ˢ {(Function.invFunOn f (J ×ˢ Q) (g x)).2}) := by
  let v := Function.invFunOn f (J ×ˢ Q)
  let π : E → G := fun x => (v (g x)).2
  have hv (x : E) (hx : x ∈ P) : v (g x) ∈ J ×ˢ Q :=
    hf.symm.bijOn.mapsTo (hKS (hg.bijOn.mapsTo hx))
  have hfv (x : E) (hx : x ∈ P) : f (v (g x)) = g x :=
    hf.bijOn.invOn_invFunOn.2 (hKS (hg.bijOn.mapsTo hx))
  have hπQ : MapsTo π P Q := fun x hx => (hv x hx).2
  have hfiber (x : E) (hx : x ∈ P) : g x ∈ f '' (J ×ˢ {π x}) :=
    ⟨v (g x), ⟨(hv x hx).1, rfl⟩, hfv x hx⟩
  have hK : IsPolyhedron K := hg.image_eq ▸
    hP.image_of_isPiecewiseAffineOn hg.isPiecewiseAffineOn hg.bijOn.injOn
  have hvPL := (hg.trans (hf.symm.restrict hK hKS)).isPiecewiseAffineOn
  have hsnd : IsPiecewiseAffineOn (Prod.snd : F × G → G) univ :=
    isPiecewiseAffineOn_of_affine (LinearMap.snd ℝ F G).toAffineMap isOpen_univ
  have hπPL : IsPiecewiseAffineOn π P := by
    simpa only [π, v, Function.comp_def, preimage_univ, inter_univ] using hsnd.comp hvPL
  have hinj : InjOn π P := by
    intro x hx y hy hxy
    obtain ⟨z, -, hz⟩ := hmark (π x) (hπQ hx)
    have hxf : g x = f (z, π x) := hz.subset ⟨hg.bijOn.mapsTo hx, hfiber x hx⟩
    have hyf : g y = f (z, π x) :=
      hz.subset ⟨hg.bijOn.mapsTo hy, hxy.symm ▸ hfiber y hy⟩
    exact hg.bijOn.injOn hx hy (hxf.trans hyf.symm)
  have hsurj : SurjOn π P Q := by
    intro q hq
    obtain ⟨z, hz, htrace⟩ := hmark q hq
    have hzK : f (z, q) ∈ K := (htrace.symm.subset rfl).1
    obtain ⟨x, hx, hxeq⟩ := hg.bijOn.surjOn hzK
    refine ⟨x, hx, ?_⟩
    change (Function.invFunOn f (J ×ˢ Q) (g x)).2 = q
    rw [hxeq, hf.bijOn.invOn_invFunOn.1 ⟨hz, hq⟩]
  exact ⟨isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP hπPL ⟨hπQ, hinj, hsurj⟩,
    hfiber⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end MeridianProjection

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsCylindricalDiagram.exists_full_proper_longitude_family
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (D : Geometry.SimplicialComplex ℝ E) (M : Geometry.SimplicialComplex ℝ F)
    [Finite D.faces] [Finite M.faces] (hD : IsPLBall 2 D.space)
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hdim : Module.finrank ℝ F = 3)
    {g : E × ℝ → F} (hg : IsCylindricalDiagram g D.space M.space)
    (hends : ∀ x ∈ D.space, g (x, 0) = g (x, 1))
    {J Q : Set F} {f : F × F → F}
    (hf : IsPLHomeomorphOn f (J ×ˢ Q) (boundaryComplex 3 M).space)
    (hL : ∀ q ∈ Q, IsPLSphere 1 (f '' (J ×ˢ {q})))
    (hnon : ∀ q ∈ Q, ∀ hLC : f '' (J ×ˢ {q}) ⊆ M.space,
      ¬ (⟨inclusion hLC, continuous_inclusion hLC⟩ :
        C(f '' (J ×ˢ {q}), M.space)).Nullhomotopic)
    (hmark : ∀ q ∈ Q, ∃ z ∈ J,
      (g '' ((boundaryComplex 2 D).space ×ˢ ({0} : Set ℝ))) ∩
        (f '' (J ×ˢ {q})) = {f (z, q)}) :
    ∃ (π : E → F) (γ : (boundaryComplex 2 D).space → ℝ → E × ℝ),
      IsPLHomeomorphOn π (boundaryComplex 2 D).space Q ∧
      Pairwise (fun x y => Disjoint (γ x '' Icc 0 1) (γ y '' Icc 0 1)) ∧
      (⋃ x, γ x '' Icc 0 1) = (boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1 ∧
      ∀ x, IsPLHomeomorphOn (γ x) (Icc 0 1)
          ((D.space ×ˢ Icc (0 : ℝ) 1) ∩ g ⁻¹' (f '' (J ×ˢ {π x}))) ∧
        γ x 0 = ((x : E), 0) ∧ γ x 1 = ((x : E), 1) ∧
        γ x '' Icc 0 1 ⊆ (boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1 ∧
        (γ x '' Icc 0 1) ∩ ((boundaryComplex 2 D).space ×ˢ ({0} : Set ℝ)) =
          {((x : E), 0)} ∧
        (γ x '' Icc 0 1) ∩ ((boundaryComplex 2 D).space ×ˢ ({1} : Set ℝ)) =
          {((x : E), 1)} := by
  have hbd := boundaryComplex_space_subset 2 D
  have hbdPL := isPolyhedron_space (boundaryComplex 2 D)
  have hslice := hg.isPLHomeomorphOn_slice hD.isPolyhedron (by norm_num :
    (0 : ℝ) ∈ Icc 0 1)
  have hbase : IsPLHomeomorphOn (fun x => g (x, 0)) (boundaryComplex 2 D).space
      (g '' ((boundaryComplex 2 D).space ×ˢ ({0} : Set ℝ))) := by
    simpa only [prod_singleton, image_image] using hslice.restrict hbdPL hbd
  have hside := hg.image_side_eq_boundaryComplex D M hD hM hdim
  have hKB : g '' ((boundaryComplex 2 D).space ×ˢ ({0} : Set ℝ)) ⊆
      (boundaryComplex 3 M).space := by
    rw [← hside]
    exact image_mono (prod_mono_right (by norm_num))
  obtain ⟨hπ, hfiber⟩ := hbase.projection_of_singleton_product_fibers hbdPL hf hKB hmark
  let π : E → F := fun x => (Function.invFunOn f (J ×ˢ Q) (g (x, 0))).2
  have hπ' : IsPLHomeomorphOn π (boundaryComplex 2 D).space Q := hπ
  have hLB (q : F) (hq : q ∈ Q) : f '' (J ×ˢ {q}) ⊆
      (boundaryComplex 3 M).space :=
    (image_mono (prod_mono_right (singleton_subset_iff.mpr hq))).trans hf.image_eq.subset
  have hex (x : (boundaryComplex 2 D).space) :
      ∃ γ : ℝ → E × ℝ, IsPLHomeomorphOn γ (Icc 0 1)
          ((D.space ×ˢ Icc (0 : ℝ) 1) ∩ g ⁻¹' (f '' (J ×ˢ {π x}))) ∧
        γ 0 = ((x : E), 0) ∧ γ 1 = ((x : E), 1) ∧
        γ '' Icc 0 1 ⊆ (boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1 ∧
        (γ '' Icc 0 1) ∩ ((boundaryComplex 2 D).space ×ˢ ({0} : Set ℝ)) =
          {((x : E), 0)} ∧
        (γ '' Icc 0 1) ∩ ((boundaryComplex 2 D).space ×ˢ ({1} : Set ℝ)) =
          {((x : E), 1)} := by
    have hxQ := hπ'.bijOn.mapsTo x.2
    obtain ⟨z, -, hz⟩ := hmark (π x) hxQ
    have heq : g (x, 0) = f (z, π x) :=
      hz.subset ⟨hbase.bijOn.mapsTo x.2, hfiber x x.2⟩
    have htrace : (f '' (J ×ˢ {π x})) ∩
        (g '' ((boundaryComplex 2 D).space ×ˢ ({0} : Set ℝ))) = {g (x, 0)} := by
      rw [inter_comm, hz, heq]
    obtain ⟨a, γ, ha, hap, hγ, hγ0, hγ1, hγside, -, hγbot, hγtop, -⟩ :=
      hg.exists_proper_boundary_longitude_cut D M hD hM hdim hends
        (hL (π x) hxQ) (hLB (π x) hxQ) (hnon (π x) hxQ _) htrace
    have hax : a = x := hslice.bijOn.injOn (hbd ha) (hbd x.2) hap
    exact ⟨γ, hγ, hax ▸ hγ0, hax ▸ hγ1, hγside, hax ▸ hγbot, hax ▸ hγtop⟩
  choose γ hγ hγ0 hγ1 hγside hγbot hγtop using hex
  refine ⟨π, γ, hπ', ?_, ?_, fun x =>
    ⟨hγ x, hγ0 x, hγ1 x, hγside x, hγbot x, hγtop x⟩⟩
  · intro x y hxy
    refine disjoint_left.mpr ?_
    intro w hwx hwy
    obtain ⟨v, hv, hvw⟩ := ((hγ x).image_eq.subset hwx).2
    obtain ⟨v', hv', hvw'⟩ := ((hγ y).image_eq.subset hwy).2
    have hvQ := hv.2.symm ▸ hπ'.bijOn.mapsTo x.2
    have hvQ' := hv'.2.symm ▸ hπ'.bijOn.mapsTo y.2
    have heq := hf.bijOn.injOn ⟨hv.1, hvQ⟩ ⟨hv'.1, hvQ'⟩ (hvw.trans hvw'.symm)
    exact hxy (Subtype.ext (hπ'.bijOn.injOn x.2 y.2
      (hv.2.symm.trans ((congrArg Prod.snd heq).trans hv'.2))))
  · apply Subset.antisymm
    · exact iUnion_subset fun x => hγside x
    · intro w hw
      have hgw : g w ∈ (boundaryComplex 3 M).space := hside ▸ mem_image_of_mem g hw
      obtain ⟨v, hv, hvw⟩ := hf.bijOn.surjOn hgw
      obtain ⟨x, hx, hxv⟩ := hπ'.bijOn.surjOn hv.2
      apply mem_iUnion.mpr
      refine ⟨⟨x, hx⟩, (hγ ⟨x, hx⟩).image_eq.symm.subset ?_⟩
      exact ⟨⟨hbd hw.1, hw.2⟩, ⟨v, ⟨hv.1, hxv.symm⟩, hvw⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
