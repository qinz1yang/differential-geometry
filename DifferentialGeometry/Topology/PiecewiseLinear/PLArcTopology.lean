module

public import DifferentialGeometry.Topology.PiecewiseLinear.BallFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedCellCone
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Geometry.Manifold.LocalInvariantProperties
public import Mathlib.Topology.MetricSpace.Contracting
public import DifferentialGeometry.Topology.PiecewiseLinear.ConicalGermExtension
public import DifferentialGeometry.Topology.Compactness.UniformInjectivity

@[expose] public section

section ArcSubset

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem exists_isPLBall_one_superset_of_isClosed_ssubset_planar
    {S C : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsPLSphere 1 S)
    (hC : IsClosed C) (hCS : C ⊂ S) :
    ∃ A, IsPLBall 1 A ∧ C ⊆ A ∧ A ⊆ S := by
  obtain ⟨γ, hγ, hPL, hγS⟩ := exists_piecewiseAffine_loop_of_isPLSphere_one hS
  have hpre : IsClosed (Icc (0 : ℝ) 1 ∩ γ ⁻¹' C) :=
    hPL.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hC
  have hmiss : ∃ t ∈ Ioo (0 : ℝ) 1, γ t ∉ C := by
    by_contra! h
    apply hCS.2
    intro x hx
    obtain ⟨t, ht, rfl⟩ := hγS.symm.subset hx
    have hsub : Ioo (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ∩ γ ⁻¹' C :=
      fun s hs => ⟨Ioo_subset_Icc_self hs, h s hs⟩
    have hcl := closure_minimal hsub hpre
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hcl
    exact (hcl ht).2
  obtain ⟨t, ht, htC⟩ := hmiss
  have hcont : ContinuousAt γ t := hPL.continuousOn.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hnhds : γ ⁻¹' Cᶜ ∩ Ioo (0 : ℝ) 1 ∈ 𝓝 t :=
    Filter.inter_mem (hcont.preimage_mem_nhds (hC.isOpen_compl.mem_nhds htC))
      (Ioo_mem_nhds ht.1 ht.2)
  obtain ⟨l, u, htu, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnhds
  let a := (l + t) / 2
  let b := (t + u) / 2
  have ha : a ∈ Ioo l u := ⟨by dsimp [a]; linarith [htu.1], by dsimp [a]; linarith [htu.1, htu.2]⟩
  have hb : b ∈ Ioo l u := ⟨by dsimp [b]; linarith [htu.1, htu.2], by dsimp [b]; linarith [htu.2]⟩
  have haI := (hlu ha).2
  have hbI := (hlu hb).2
  have hab : a < b := by dsimp [a, b]; linarith [htu.1, htu.2]
  refine ⟨γ '' Icc 0 a ∪ γ '' Icc b 1,
    isPLBall_outside_subarcs hγ hPL (Ioo_subset_Icc_self haI) (Ioo_subset_Icc_self hbI) hbI.2 hab,
    ?_, ?_⟩
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := hγS.symm.subset (hCS.1 hx)
    by_cases hsa : s ≤ a
    · exact Or.inl ⟨s, ⟨hs.1, hsa⟩, rfl⟩
    · by_cases hbs : b ≤ s
      · exact Or.inr ⟨s, ⟨hbs, hs.2⟩, rfl⟩
      · have hslu : s ∈ Ioo l u := ⟨by linarith [ha.1], by linarith [hb.2]⟩
        exact ((hlu hslu).1 hx).elim
  · apply union_subset
    · exact (image_mono (Icc_subset_Icc le_rfl haI.2.le)).trans hγS.subset
    · exact (image_mono (Icc_subset_Icc hbI.1.le le_rfl)).trans hγS.subset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLSphere.exists_isPLBall_one_superset_of_ssubset {S C : Set E}
    (hS : IsPLSphere 1 S) (hC : IsClosed C) (hCS : C ⊂ S) :
    ∃ A, IsPLBall 1 A ∧ C ⊆ A ∧ A ⊆ S := by
  obtain ⟨T, hT, hcard, -, -, -⟩ := exists_affineIndependent_openSimplex_subset
    (n := 1) (by simp) (0 : EuclideanSpace ℝ (Fin 2)) Filter.univ_mem
  have hB : IsPLBall 2 (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isPLBall_convexHull_of_affineIndependent T hT hcard
  let J := frontier (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))))
  have hJ : IsPLSphere 1 J := hB.isPLSphere_frontier
  obtain ⟨s, hs⟩ := hS
  obtain ⟨j, hj⟩ := hJ
  let f := j ∘ Function.invFunOn s (stdSimplexBoundary 2)
  have hf : IsPLHomeomorphOn f S J := hs.symm.trans hj
  have hS' : IsPLSphere 1 S := ⟨s, hs⟩
  have hJ' : IsPLSphere 1 J := ⟨j, hj⟩
  have hCcompact := hS'.isPolyhedron.isCompact.of_isClosed_subset hC hCS.1
  have himageClosed : IsClosed (f '' C) :=
    (hCcompact.image_of_continuousOn (hf.isPiecewiseAffineOn.continuousOn.mono hCS.1)).isClosed
  have hproper : f '' C ⊂ J := by
    refine ⟨(image_mono hCS.1).trans hf.image_eq.subset, ?_⟩
    intro h
    apply hCS.2
    intro x hx
    obtain ⟨y, hy, hyx⟩ := h (hf.bijOn.mapsTo hx)
    exact hf.bijOn.injOn (hCS.1 hy) hx hyx ▸ hy
  obtain ⟨A, hA, hCA, hAJ⟩ :=
    exists_isPLBall_one_superset_of_isClosed_ssubset_planar hJ' himageClosed hproper
  let g := Function.invFunOn f S
  refine ⟨g '' A, hA.of_isPLHomeomorphOn (hf.symm.restrict hA.isPolyhedron hAJ), ?_, ?_⟩
  · intro x hx
    exact ⟨f x, hCA ⟨x, hx, rfl⟩, hf.bijOn.invOn_invFunOn.1 (hCS.1 hx)⟩
  · exact (image_mono hAJ).trans hf.symm.image_eq.subset

theorem IsPLBall.isPLBall_one_of_isCompact_of_isConnected {P C : Set E}
    (hP : IsPLBall 1 P) (hC : IsCompact C) (hconn : IsConnected C)
    (hne : C.Nontrivial) (hCP : C ⊆ P) : IsPLBall 1 C := by
  obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_Icc_of_isPLBall_one hP
  let g := Function.invFunOn f (Icc (0 : ℝ) 1)
  have hgcont : ContinuousOn g C := hf.symm.isPiecewiseAffineOn.continuousOn.mono hCP
  have hcompact : IsCompact (g '' C) := hC.image_of_continuousOn hgcont
  have hconnected : IsConnected (g '' C) := hconn.image g hgcont
  obtain ⟨a, b, heq⟩ : ∃ a b : ℝ, g '' C = Icc a b :=
    ⟨_, _, eq_Icc_of_connected_compact hconnected hcompact⟩
  have hab : a < b := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hne
    have hxi : g x ∈ Icc a b := heq.subset ⟨x, hx, rfl⟩
    have hyi : g y ∈ Icc a b := heq.subset ⟨y, hy, rfl⟩
    by_contra! hba
    exact hxy (hf.symm.bijOn.injOn (hCP hx) (hCP hy) (by
      change g x = g y
      apply le_antisymm <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]))
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := by
    rw [← heq]
    exact (image_mono hCP).trans hf.symm.image_eq.subset
  have hback : f '' (g '' C) = C := by
    rw [image_image]
    have hfix : EqOn (f ∘ g) id C := fun x hx => hf.bijOn.invOn_invFunOn.2 (hCP hx)
    exact hfix.image_eq.trans (image_id _)
  have hball := (isPLBall_Icc hab).of_isPLHomeomorphOn
    (hf.restrict (isPLBall_Icc hab).isPolyhedron hsub)
  rwa [← heq, hback] at hball

end DifferentialGeometry.Topology.PiecewiseLinear
end ArcSubset

section ArcCellTrace

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsFlag.card_le_two {G : Geometry.SimplicialComplex ℝ E} {d : Finset (Finset E)}
    (hd : IsFlag G d) (hG : ∀ f ∈ G.faces, f.card ≤ 2) : d.card ≤ 2 := by
  have hinj : Set.InjOn Finset.card (d : Set (Finset E)) := by
    intro s hs t ht hst
    rcases hd.subset_or_subset hs ht with h | h
    · exact Finset.eq_of_subset_of_card_le h hst.ge
    · exact (Finset.eq_of_subset_of_card_le h hst.le).symm
  have hmaps : Set.MapsTo Finset.card (d : Set (Finset E)) (({1, 2} : Finset ℕ) : Set ℕ) := by
    intro s hs
    have h1 : 0 < s.card := Finset.card_pos.mpr (G.nonempty_of_mem_faces (hd.mem_faces hs))
    have h2 : s.card ≤ 2 := hG s (hd.mem_faces hs)
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  exact (Finset.card_le_card_of_injOn Finset.card hmaps hinj).trans (by decide)

open Classical in
theorem barycentricSubdivision_card_le_two (G : Geometry.SimplicialComplex ℝ E)
    (hG : ∀ f ∈ G.faces, f.card ≤ 2) :
    ∀ f ∈ (barycentricSubdivision G).faces, f.card ≤ 2 := by
  rintro f ⟨d, hd, -, rfl⟩
  exact Finset.card_image_le.trans (hd.card_le_two hG)

open Classical in
theorem upperLink_singleton_space_of_card_le_two (G : Geometry.SimplicialComplex ℝ E)
    (hG : ∀ f ∈ G.faces, f.card ≤ 2) (x : E) :
    (upperLink G {x}).space = {c | ∃ e ∈ G.faces, {x} ⊂ e ∧ c = e.centroid ℝ id} := by
  ext y
  constructor
  · intro hy
    obtain ⟨u, hu, hyu⟩ := (upperLink G {x}).mem_space_iff.mp hy
    obtain ⟨d, hd, hne, hlt, rfl⟩ := (mem_upperLink_faces_iff G {x}).mp hu
    obtain ⟨e, he, htop⟩ := hd.exists_top hne
    have hde : ∀ s ∈ d, s = e := by
      intro s hs
      have hcard_e : e.card ≤ 2 := hG e (hd.mem_faces he)
      have hcard_s : ({x} : Finset E).card < s.card := Finset.card_lt_card (hlt s hs)
      rw [Finset.card_singleton] at hcard_s
      exact Finset.eq_of_subset_of_card_le (htop s hs) (by omega)
    have himg : d.image (fun s => s.centroid ℝ id) = {e.centroid ℝ id} := by
      ext c
      simp only [Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨s, hs, rfl⟩
        rw [hde s hs]
      · rintro rfl
        exact ⟨e, he, rfl⟩
    rw [himg, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hyu
    exact ⟨e, hd.mem_faces he, hlt e he, hyu⟩
  · rintro ⟨e, he, hxe, rfl⟩
    have hflag : IsFlag G {e} := by
      refine ⟨fun s hs => ?_, fun s hs t ht => ?_⟩
      · rw [Finset.mem_singleton.mp hs]
        exact he
      · rw [Finset.mem_singleton.mp hs, Finset.mem_singleton.mp ht]
        exact Or.inl subset_rfl
    have hu : ({e.centroid ℝ id} : Finset E) ∈ (upperLink G {x}).faces :=
      (mem_upperLink_faces_iff G {x}).mpr ⟨{e}, hflag, Finset.singleton_nonempty e,
        fun s hs => by rw [Finset.mem_singleton.mp hs]; exact hxe, by rw [Finset.image_singleton]⟩
    refine (upperLink G {x}).convexHull_subset_space hu ?_
    rw [Finset.coe_singleton, convexHull_singleton]
    exact Set.mem_singleton _

open Classical in
theorem closedStar_barycentricSubdivision_eq_coneSet_of_card_le_two
    (G : Geometry.SimplicialComplex ℝ E) (hG : ∀ f ∈ G.faces, f.card ≤ 2) {x : E}
    (hx : {x} ∈ G.faces) :
    closedStar (barycentricSubdivision G) x =
      coneSet x {c | ∃ e ∈ G.faces, {x} ⊂ e ∧ c = e.centroid ℝ id} := by
  rw [closedStar_barycentricSubdivision_eq_dualCell G hx, dualCell, coneComplex_space_eq_coneSet,
    Finset.centroid_singleton, upperLink_singleton_space_of_card_le_two G hG x]
  rfl

open Classical in
theorem mem_barycentricSubdivision_ssubset_singleton_centroid_iff
    (G : Geometry.SimplicialComplex ℝ E) (hG : ∀ f ∈ G.faces, f.card ≤ 2) {s : Finset E}
    (hs : s ∈ G.faces) {e : Finset E} :
    (e ∈ (barycentricSubdivision G).faces ∧ {s.centroid ℝ id} ⊂ e) ↔
      ∃ t ∈ G.faces, t ≠ s ∧ (s ⊆ t ∨ t ⊆ s) ∧ e = {s.centroid ℝ id, t.centroid ℝ id} := by
  constructor
  · rintro ⟨⟨d, hd, -, rfl⟩, hlt⟩
    have hinj := injOn_faces_of_mem_openSimplex G (centroid_mem_openSimplex_of_mem_faces G)
    obtain ⟨s', hs'd, hs'⟩ := Finset.mem_image.mp (hlt.1 (Finset.mem_singleton_self _))
    have hs's : s' = s := hinj (hd.mem_faces hs'd) hs hs'
    subst hs's
    obtain ⟨c, hc, hcs⟩ := Finset.exists_of_ssubset hlt
    obtain ⟨t, htd, rfl⟩ := Finset.mem_image.mp hc
    have hts : t ≠ s' := fun h => hcs (by rw [h]; exact Finset.mem_singleton_self _)
    have hpair : ({s', t} : Finset (Finset E)) ⊆ d := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact hs'd
      · rw [Finset.mem_singleton.mp hr]
        exact htd
    have hd_eq : ({s', t} : Finset (Finset E)) = d :=
      Finset.eq_of_subset_of_card_le hpair (by
        rw [Finset.card_pair hts.symm]
        exact hd.card_le_two hG)
    refine ⟨t, hd.mem_faces htd, hts, hd.subset_or_subset hs'd htd, ?_⟩
    rw [← hd_eq, Finset.image_insert, Finset.image_singleton]
  · rintro ⟨t, ht, hts, hcomp, rfl⟩
    refine ⟨pair_centroid_mem_barycentricSubdivision_of_subset_or_subset G hs ht hcomp, ?_⟩
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _), fun h => ?_⟩
    have hmem : t.centroid ℝ id ∈ ({s.centroid ℝ id} : Finset E) := by
      rw [h]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact centroid_ne_centroid_of_ne G hs ht hts.symm (Finset.mem_singleton.mp hmem).symm

open Classical in
theorem derivedNeighborhoodCell_inter_space_eq_coneSet (K L : Geometry.SimplicialComplex ℝ E)
    (hL : L.faces ⊆ K.faces) (hG : ∀ f ∈ L.faces, f.card ≤ 2) {s : Finset E}
    (hs : s ∈ L.faces) :
    (derivedNeighborhoodCell K s).space ∩ L.space =
      coneSet (s.centroid ℝ id)
        {c | ∃ t ∈ L.faces, t ≠ s ∧ (s ⊆ t ∨ t ⊆ s) ∧
          c = ({s.centroid ℝ id, t.centroid ℝ id} : Finset E).centroid ℝ id} := by
  have hL' : (barycentricSubdivision L).faces ⊆ (barycentricSubdivision K).faces :=
    barycentricSubdivision_faces_subset hL
  have hcL : {s.centroid ℝ id} ∈ (barycentricSubdivision L).faces :=
    singleton_centroid_mem_barycentricSubdivision L hs
  rw [derivedNeighborhoodCell_space_eq_closedStar K (hL hs),
    ← (barycentricSubdivision_isSubdivision L).space_eq, secondDerived,
    closedStar_barycentricSubdivision_inter_space_eq hL' hcL,
    closedStar_barycentricSubdivision_eq_coneSet_of_card_le_two _
      (barycentricSubdivision_card_le_two L hG) hcL]
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, he, hlt, rfl⟩
    obtain ⟨t, ht, hts, hcomp, rfl⟩ :=
      (mem_barycentricSubdivision_ssubset_singleton_centroid_iff L hG hs).mp ⟨he, hlt⟩
    exact ⟨t, ht, hts, hcomp, rfl⟩
  · rintro ⟨t, ht, hts, hcomp, rfl⟩
    have h := (mem_barycentricSubdivision_ssubset_singleton_centroid_iff L hG hs).mpr
      ⟨t, ht, hts, hcomp, rfl⟩
    exact ⟨_, h.1, h.2, rfl⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end ArcCellTrace

section ArcStraighteningJunction

open Set Topology Metric Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

def crossPlanes : Set ((ℝ × ℝ) × ℝ) := {p | p.1.1 = 0 ∨ p.1.2 = 0}

def coreSegment (τ : ℝ) : Set ((ℝ × ℝ) × ℝ) := {p | p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ τ}

theorem add_smul_mem_crossPlanes_iff {q : (ℝ × ℝ) × ℝ} (hq : q.1 = 0) (v : (ℝ × ℝ) × ℝ)
    {t : ℝ} (ht : 0 < t) : q + t • v ∈ crossPlanes ↔ q + v ∈ crossPlanes := by
  have h1 : q.1.1 = 0 := by rw [hq]; rfl
  have h2 : q.1.2 = 0 := by rw [hq]; rfl
  simp only [crossPlanes, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, h1, h2, zero_add, mul_eq_zero, ht.ne', false_or]

theorem add_smul_fst_eq_zero_iff {q : (ℝ × ℝ) × ℝ} (hq : q.1 = 0) (v : (ℝ × ℝ) × ℝ)
    {t : ℝ} (ht : 0 < t) : (q + t • v).1 = 0 ↔ (q + v).1 = 0 := by
  rw [Prod.fst_add, Prod.fst_add, hq, zero_add, zero_add, Prod.smul_fst, smul_eq_zero,
    or_iff_right ht.ne']

section Restrict

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem IsPLHomeomorphOn.restrict_of_image_eq_inter {f : E → A} {P : Set E} {Q : Set A}
    (h : IsPLHomeomorphOn f P Q) {P₀ : Set E} (hP₀ : IsOpen P₀) (hsub : P₀ ⊆ P) {O : Set A}
    (hO : IsOpen O) (himg : f '' P₀ = Q ∩ O) : IsPLHomeomorphOn f P₀ (Q ∩ O) := by
  have hinj : InjOn f P₀ := h.bijOn.injOn.mono hsub
  refine ⟨himg ▸ hinj.bijOn_image, fun x hx => ?_, ?_⟩
  · have hw := (h.isPiecewiseAffineOn x (hsub hx)).inter_of_mem_nhds (hP₀.mem_nhds hx)
    rwa [inter_eq_right.mpr hsub] at hw
  · have hpa : IsPiecewiseAffineOn (Function.invFunOn f P) (Q ∩ O) := fun y hy =>
      (h.isPiecewiseAffineOn_invFunOn y hy.1).inter_of_mem_nhds (hO.mem_nhds hy.2)
    refine hpa.congr fun y hy => ?_
    rw [← himg] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hinj.leftInvOn_invFunOn hx, h.bijOn.injOn.leftInvOn_invFunOn (hsub hx)]

omit [FiniteDimensional ℝ E] in
theorem IsPLHomeomorphOn.exists_image_eq_inter {f : E → A} {P : Set E} {S Ω : Set A}
    (h : IsPLHomeomorphOn f P (S ∩ Ω)) {O : Set E} (hO : IsOpen O) :
    ∃ Ω' : Set A, IsOpen Ω' ∧ f '' (P ∩ O) = S ∩ (Ω ∩ Ω') := by
  obtain ⟨u, hu, hueq⟩ := continuousOn_iff'.mp
    h.isPiecewiseAffineOn_invFunOn.continuousOn O hO
  refine ⟨u, hu, ?_⟩
  have himg : f '' (P ∩ O) = Function.invFunOn f P ⁻¹' O ∩ (S ∩ Ω) := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxP, hxO⟩, rfl⟩
      refine ⟨?_, h.bijOn.mapsTo hxP⟩
      change Function.invFunOn f P (f x) ∈ O
      rw [h.bijOn.injOn.leftInvOn_invFunOn hxP]
      exact hxO
    · rintro ⟨hyO, hy⟩
      exact ⟨Function.invFunOn f P y, ⟨h.bijOn.surjOn.mapsTo_invFunOn hy, hyO⟩,
        h.bijOn.invOn_invFunOn.2 hy⟩
  rw [himg, hueq]
  ext y
  simp only [mem_inter_iff]
  tauto

theorem IsPLHomeomorphOn.invFunOn_comp_of_inter {Φ ψ : E → A} {N V : Set E}
    {S Ω Ω' : Set A} (hN : IsOpen N) (hV : IsOpen V) (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hΦ : IsPLHomeomorphOn Φ N (S ∩ Ω)) (hψ : IsPLHomeomorphOn ψ V (S ∩ Ω')) :
    IsOpen (N ∩ Φ ⁻¹' Ω') ∧ IsOpen (V ∩ ψ ⁻¹' Ω) ∧
      IsPLHomeomorphOn (Function.invFunOn ψ V ∘ Φ) (N ∩ Φ ⁻¹' Ω') (V ∩ ψ ⁻¹' Ω) := by
  have hU : IsOpen (N ∩ Φ ⁻¹' Ω') :=
    hΦ.isPiecewiseAffineOn.continuousOn.isOpen_inter_preimage hN hΩ'
  have hV' : IsOpen (V ∩ ψ ⁻¹' Ω) :=
    hψ.isPiecewiseAffineOn.continuousOn.isOpen_inter_preimage hV hΩ
  refine ⟨hU, hV', ?_⟩
  have h1 : IsPLHomeomorphOn Φ (N ∩ Φ ⁻¹' Ω') ((S ∩ Ω) ∩ Ω') :=
    hΦ.restrict_of_image_eq_inter hU inter_subset_left hΩ'
      (by rw [image_inter_preimage, hΦ.image_eq])
  have h2 : IsPLHomeomorphOn ψ (V ∩ ψ ⁻¹' Ω) ((S ∩ Ω') ∩ Ω) :=
    hψ.restrict_of_image_eq_inter hV' inter_subset_left hΩ
      (by rw [image_inter_preimage, hψ.image_eq])
  have heq : (S ∩ Ω') ∩ Ω = (S ∩ Ω) ∩ Ω' := inter_right_comm S Ω' Ω
  rw [heq] at h2
  refine (h1.trans h2.symm).congr fun x hx => ?_
  have hy : Φ x ∈ (S ∩ Ω) ∩ Ω' := h1.bijOn.mapsTo hx
  have hz := h2.bijOn.surjOn.mapsTo_invFunOn hy
  have hψz := h2.bijOn.invOn_invFunOn.2 hy
  change Function.invFunOn ψ V (Φ x) = Function.invFunOn ψ (V ∩ ψ ⁻¹' Ω) (Φ x)
  conv_lhs => rw [← hψz]
  exact hψ.bijOn.injOn.leftInvOn_invFunOn hz.1

end Restrict

theorem dist_corePoint (s t : ℝ) :
    dist (((0 : ℝ), (0 : ℝ)), s) (((0 : ℝ), (0 : ℝ)), t) = |s - t| := by
  rw [Prod.dist_eq, dist_self, Real.dist_eq]
  exact max_eq_right (abs_nonneg _)

section Junction

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem exists_junction {Φ ψ : (ℝ × ℝ) × ℝ → A} {N V : Set ((ℝ × ℝ) × ℝ)}
    {S Ω Ω' Z D : Set A} (hN : IsOpen N) (hV : IsOpen V) (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hΦ : IsPLHomeomorphOn Φ N (S ∩ Ω)) (hψ : IsPLHomeomorphOn ψ V (S ∩ Ω'))
    (hZ : ∀ p ∈ N, 0 < p.2 → (Φ p ∈ Z ↔ p ∈ crossPlanes))
    (hD : ∀ p ∈ N, 0 < p.2 → (Φ p ∈ D ↔ p.1 = 0))
    {c : ℝ} (hψZ : ∀ p ∈ V, p.2 < c → (ψ p ∈ Z ↔ p ∈ crossPlanes))
    (hψD : ∀ p ∈ V, p.2 < c → (ψ p ∈ D ↔ p.1 = 0))
    {τ : ℝ} (hτ : 0 < τ) (hq : ((0, 0), τ) ∈ N) (hqΩ' : Φ ((0, 0), τ) ∈ Ω')
    (hc : (Function.invFunOn ψ V (Φ ((0, 0), τ))).2 < c)
    {v₀ u₀ : ℝ} (hv₀ : 0 < v₀) (hu₀ : 0 < u₀)
    (horient : ∀ v : ℝ, 0 < v → v ≤ v₀ → ∀ u : ℝ, 0 < u → u ≤ u₀ →
      Φ ((0, 0), τ - u) ≠ ψ (Function.invFunOn ψ V (Φ ((0, 0), τ)) + ((0, 0), v))) :
    ∃ (G : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) (ρ μ : ℝ), 0 < ρ ∧ 0 < μ ∧
      IsPLHomeomorphOn G univ univ ∧ ball ((0, 0), τ) ρ ⊆ N ∩ Φ ⁻¹' Ω' ∧
      (∀ p ∈ ball ((0, 0), τ) ρ, G p ∈ V ∧ ψ (G p) = Φ p) ∧
      (∀ p, p ∈ crossPlanes ↔ G p ∈ crossPlanes) ∧ (∀ p, p.1 = 0 ↔ (G p).1 = 0) ∧
      G ((0, 0), τ) = Function.invFunOn ψ V (Φ ((0, 0), τ)) ∧
      (∀ v : (ℝ × ℝ) × ℝ, ∀ t : ℝ, 0 ≤ t →
        G (((0, 0), τ) + t • v) = G ((0, 0), τ) + t • (G (((0, 0), τ) + v) - G ((0, 0), τ))) ∧
      ∀ u : ℝ, 0 ≤ u → G ((0, 0), τ + u) = G ((0, 0), τ) + ((0, 0), u / μ) := by
  obtain ⟨hU, hV₀, hg⟩ := IsPLHomeomorphOn.invFunOn_comp_of_inter hN hV hΩ hΩ' hΦ hψ
  set q₀ : (ℝ × ℝ) × ℝ := ((0, 0), τ) with hq₀def
  set w₀ := Function.invFunOn ψ V (Φ q₀) with hw₀def
  obtain ⟨G, ρ₁, hρ₁, hball₁, hG, hGeq, hGhom⟩ :=
    hg.exists_isPLHomeomorphOn_univ_homogeneous hU hV₀ ⟨hq, hqΩ'⟩
  have hmemψ : ∀ p ∈ N ∩ Φ ⁻¹' Ω', Φ p ∈ S ∩ Ω' := fun p hp =>
    ⟨(hΦ.bijOn.mapsTo hp.1).1, hp.2⟩
  have hGloc : ∀ p ∈ ball q₀ ρ₁, G p ∈ V ∧ ψ (G p) = Φ p := by
    intro p hp
    rw [hGeq hp]
    have hy := hmemψ p (hball₁ hp)
    exact ⟨hψ.bijOn.surjOn.mapsTo_invFunOn hy, hψ.bijOn.invOn_invFunOn.2 hy⟩
  have hGq₀ : G q₀ = w₀ := hGeq (mem_ball_self hρ₁)
  have hGcont : Continuous G := continuousOn_univ.mp hG.isPiecewiseAffineOn.continuousOn
  have hw₀V : w₀ ∈ V := hψ.bijOn.surjOn.mapsTo_invFunOn (hmemψ q₀ ⟨hq, hqΩ'⟩)
  have hψw₀ : ψ w₀ = Φ q₀ := hψ.bijOn.invOn_invFunOn.2 (hmemψ q₀ ⟨hq, hqΩ'⟩)
  have hw₀axis : w₀.1 = 0 := by
    have h1 : Φ q₀ ∈ D := (hD q₀ hq hτ).mpr rfl
    rw [← hψw₀] at h1
    exact (hψD w₀ hw₀V hc).mp h1
  have hopen : IsOpen {p : (ℝ × ℝ) × ℝ | (G p).2 < c} :=
    isOpen_lt (continuous_snd.comp hGcont) continuous_const
  obtain ⟨ρ₂, hρ₂, hball₂⟩ := Metric.isOpen_iff.mp hopen q₀ (by
    change (G q₀).2 < c
    rw [hGq₀]
    exact hc)
  set ρ := min (min ρ₁ τ) ρ₂ with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hρ₁ hτ) hρ₂
  have hballsub : ball q₀ ρ ⊆ ball q₀ ρ₁ :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hpos : ∀ p ∈ ball q₀ ρ, 0 < p.2 := by
    intro p hp
    have h1 : dist p.2 q₀.2 < τ := lt_of_le_of_lt (le_max_right _ _)
      (lt_of_lt_of_le (mem_ball.mp hp) ((min_le_left _ _).trans (min_le_right _ _)))
    have hq2 : q₀.2 = τ := rfl
    rw [hq2, Real.dist_eq] at h1
    have h2 := neg_abs_le (p.2 - τ)
    linarith
  have hsmall : ∀ p ∈ ball q₀ ρ, (G p).2 < c := fun p hp =>
    hball₂ (ball_subset_ball (min_le_right _ _) hp)
  have hcone : ∀ q : (ℝ × ℝ) × ℝ, q.1 = 0 →
      ∀ v : (ℝ × ℝ) × ℝ, ∀ t : ℝ, 0 < t → (q + t • v ∈ crossPlanes ↔ q + v ∈ crossPlanes) :=
    fun q hq v t ht => add_smul_mem_crossPlanes_iff hq v ht
  have hconeAxis : ∀ q : (ℝ × ℝ) × ℝ, q.1 = 0 → ∀ v : (ℝ × ℝ) × ℝ, ∀ t : ℝ, 0 < t →
      (q + t • v ∈ {p : (ℝ × ℝ) × ℝ | p.1 = 0} ↔ q + v ∈ {p : (ℝ × ℝ) × ℝ | p.1 = 0}) :=
    fun q hq v t ht => add_smul_fst_eq_zero_iff hq v ht
  have hGq₀axis : (G q₀).1 = 0 := by rw [hGq₀]; exact hw₀axis
  have hX : ∀ p, p ∈ crossPlanes ↔ G p ∈ crossPlanes := by
    refine forall_mem_iff_of_homogeneous hGhom (hcone q₀ rfl) (hcone (G q₀) hGq₀axis) hρ ?_
    intro p hp
    obtain ⟨hGV, hψG⟩ := hGloc p (hballsub hp)
    rw [← hZ p (hball₁ (hballsub hp)).1 (hpos p hp), ← hψG]
    exact hψZ (G p) hGV (hsmall p hp)
  have hL : ∀ p, p ∈ {p : (ℝ × ℝ) × ℝ | p.1 = 0} ↔ G p ∈ {p : (ℝ × ℝ) × ℝ | p.1 = 0} := by
    refine forall_mem_iff_of_homogeneous hGhom (hconeAxis q₀ rfl) (hconeAxis (G q₀) hGq₀axis)
      hρ ?_
    intro p hp
    obtain ⟨hGV, hψG⟩ := hGloc p (hballsub hp)
    change p.1 = 0 ↔ (G p).1 = 0
    rw [← hD p (hball₁ (hballsub hp)).1 (hpos p hp), ← hψG]
    exact hψD (G p) hGV (hsmall p hp)
  obtain ⟨m, -, hm⟩ := hG.bijOn.surjOn (mem_univ (w₀ + ((0, 0), 1)))
  have hmaxis : m.1 = 0 := by
    refine (hL m).mpr ?_
    change (G m).1 = 0
    rw [hm]
    simp only [Prod.fst_add, hw₀axis, zero_add, Prod.mk_zero_zero]
  set μ := m.2 - τ with hμdef
  have hmq : m - q₀ = ((0, 0), μ) := by
    rw [hq₀def]
    ext <;> simp [hmaxis, hμdef]
  have hGsmul : ∀ t : ℝ, 0 ≤ t → G (q₀ + t • (m - q₀)) = w₀ + ((0, 0), t) := by
    intro t ht
    rw [hGhom (m - q₀) t ht, add_sub_cancel, hm, hGq₀, add_sub_cancel_left]
    congr 1
    ext <;> simp
  have hμpos : 0 < μ := by
    rcases lt_trichotomy μ 0 with hneg | hzero | hposμ
    · exfalso
      have hnμ : 0 < -μ := neg_pos.mpr hneg
      set t := min (min v₀ (u₀ / (-μ))) (ρ / (2 * (-μ))) with htdef
      have ht : 0 < t := lt_min (lt_min hv₀ (div_pos hu₀ hnμ)) (div_pos hρ (by positivity))
      have htv : t ≤ v₀ := (min_le_left _ _).trans (min_le_left _ _)
      have htu : t * (-μ) ≤ u₀ := by
        have h1 : t ≤ u₀ / (-μ) := (min_le_left _ _).trans (min_le_right _ _)
        rwa [le_div_iff₀ hnμ] at h1
      have htρ : t * (-μ) < ρ := by
        have h1 : t ≤ ρ / (2 * (-μ)) := min_le_right _ _
        rw [le_div_iff₀ (by positivity)] at h1
        nlinarith
      have hpeq : q₀ + t • (m - q₀) = ((0, 0), τ - t * (-μ)) := by
        rw [hmq, hq₀def]
        ext <;> simp
      have hpball : q₀ + t • (m - q₀) ∈ ball q₀ ρ := by
        rw [hpeq, mem_ball, hq₀def, dist_corePoint]
        rw [show τ - t * -μ - τ = -(t * -μ) by ring, abs_neg, abs_of_pos (mul_pos ht hnμ)]
        exact htρ
      have hΦp := (hGloc _ (hballsub hpball)).2
      rw [hGsmul t ht.le, hpeq] at hΦp
      exact horient t ht htv (t * (-μ)) (mul_pos ht hnμ) htu hΦp.symm
    · exfalso
      have hmeq : m = q₀ := by
        rw [← sub_eq_zero, hmq, hzero]
        rfl
      rw [hmeq, hGq₀] at hm
      have h2 := congrArg (fun p : (ℝ × ℝ) × ℝ => p.2) hm
      simp only [Prod.snd_add, left_eq_add] at h2
      exact one_ne_zero h2
    · exact hposμ
  refine ⟨G, ρ, μ, hρ, hμpos, hG, fun p hp => hball₁ (hballsub hp),
    fun p hp => hGloc p (hballsub hp), hX, fun p => hL p, hGq₀, hGhom, fun u hu => ?_⟩
  have hpt : ((0, 0), τ + u) = q₀ + (u / μ) • (m - q₀) := by
    rw [hmq, hq₀def]
    ext <;> simp [div_mul_cancel₀ u hμpos.ne']
  rw [hpt, hGsmul (u / μ) (div_nonneg hu hμpos.le), hGq₀]

end Junction

end DifferentialGeometry.Topology.PiecewiseLinear
end ArcStraighteningJunction
