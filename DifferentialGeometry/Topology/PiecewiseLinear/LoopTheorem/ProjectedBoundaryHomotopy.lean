/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CoverReduction
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ProjectedBoundaryCrossing
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ProjectedBoundaryHalfSpace
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ProjectedCellInDouble
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheoremLocalModels
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SurfaceNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.SingularCrossingLocality

public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear.NormalSystem

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
theorem DoubleCoverDiagram.exists_boundaryNeighborhood_radius
    {S : NormalSystem E} {T : NormalSystem F} (R : DoubleCoverDiagram S T)
    (hbuffer : ∀ x ∈ T.boundaryNeighborhood.space,
      S.boundaryNeighborhood.space ∈ 𝓝[S.boundaryComplex.space] (R.projection x)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ T.boundaryNeighborhood.space,
      ∀ y ∈ S.boundaryComplex.space, dist y (R.projection x) < ε →
        y ∈ S.boundaryNeighborhood.space := by
  have hcompactT : IsCompact T.boundaryNeighborhood.space :=
    T.boundaryNeighborhood_faces_finite.isCompact_biUnion fun s _ =>
      s.finite_toSet.isCompact_convexHull ℝ
  have hcont : Continuous (T.boundaryNeighborhood.space.domRestrict R.projection) :=
    (continuous_subtype_val.comp R.boundaryMap.continuous).congr R.boundaryMap_eq
  have hcompact : IsCompact (R.projection '' T.boundaryNeighborhood.space) :=
    hcompactT.image_of_continuousOn (continuousOn_iff_continuous_domRestrict.mpr hcont)
  let O := (closure (S.boundaryComplex.space \ S.boundaryNeighborhood.space))ᶜ
  have hO : IsOpen O := isClosed_closure.isOpen_compl
  have hmapO : R.projection '' T.boundaryNeighborhood.space ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩ hxcl
    obtain ⟨U, hU, hUB⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hbuffer x hx)
    obtain ⟨y, hyU, hybd, hyB⟩ := mem_closure_iff_nhds.mp hxcl U hU
    exact hyB (hUB ⟨hyU, hybd⟩)
  obtain ⟨ε, hε, hεO⟩ := hcompact.exists_thickening_subset_open hO hmapO
  refine ⟨ε, hε, fun x hx y hy hdist => ?_⟩
  have hyO : y ∈ O := hεO (Metric.mem_thickening_iff.mpr ⟨R.projection x, ⟨x, hx, rfl⟩, hdist⟩)
  by_contra hyB
  exact hyO (subset_closure ⟨hy, hyB⟩)

open Classical in
theorem exists_doubleCoverReduction_boundary_radius_of_not_isPLSphere
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : NormalSystem E)
    (hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space)
    (hbase : S.basepoint = S.boundaryLoop 0)
    (hnot : ¬IsPLSphere 2 S.boundaryComponent) :
    ∃ (N : ℕ) (T : NormalSystem (EuclideanSpace ℝ (Fin N)))
      (R : DoubleCoverReduction S T) (ε : ℝ),
      T.basepoint = T.boundaryLoop 0 ∧
      T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
        frontier T.sourceComplex.space ∧ 0 < ε ∧
      ∀ x ∈ T.boundaryNeighborhood.space, ∀ y ∈ S.boundaryComplex.space,
        dist y (R.projection x) < ε → y ∈ S.boundaryNeighborhood.space := by
  obtain ⟨N, T, R, hbaseT, hproperT, hbuffer⟩ :=
    S.exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_not_isPLSphere hproper hbase hnot
  obtain ⟨ε, hε, hεB⟩ := R.toDoubleCoverDiagram.exists_boundaryNeighborhood_radius hbuffer
  exact ⟨N, T, R, ε, hbaseT, hproperT, hε, hεB⟩

variable [FiniteDimensional ℝ F]

open Classical in
theorem DoubleCoverDiagram.exists_projected_boundary_loop_homotopy
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : NormalSystem E} {T : NormalSystem F} (R : DoubleCoverDiagram S T)
    (hbuffer : ∀ x ∈ T.boundaryNeighborhood.space,
      S.boundaryNeighborhood.space ∈ 𝓝[S.boundaryComplex.space] (R.projection x))
    (D : EmbeddedDisk T) :
    let K := S.manifoldComplex
    letI : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
    letI := combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K S.isManifold)
    let ι := simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)
    let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
    ∃ (G : SingularTwoCell (double 3 K).space) (γ : freeLoop S.boundaryNeighborhoodSpace)
      (q : Path S.basepoint (γ 0)) (β : ContinuousMap loopCircle (frontier G.domain)) (ε : ℝ),
      G.domain = D.domain ∧ γ = R.boundaryMap.comp D.boundaryLoop ∧
      EqOn (fun x => (G x : E × E × ℝ)) (ι ∘ R.projection ∘ D.map) D.domain ∧
      MapsTo G G.domain C ∧ G.domain ∩ G ⁻¹' frontier C = frontier G.domain ∧
      IsLocallyInjective (G.domain.domRestrict G) ∧
      (∀ y, (G.domain ∩ G ⁻¹' {y}).encard ≤ 2) ∧
      ¬conjugacyClassMeets (normalSystemLoopConjugacyClass S.basepoint γ q) S.normalSubgroup ∧
      Function.Surjective β ∧ (∀ θ, (G (β θ) : E × E × ℝ) = ι (γ θ : E)) ∧ 0 < ε ∧
      ∀ H : ContinuousMap (unitInterval × frontier G.domain) (double 3 K).space,
        (∀ x, H (0, x) = G x) → (∀ t x, H (t, x) ∈ frontier C) →
        (∀ t x, dist (H (t, x)) (G x) < ε) →
        ∃ (δ : freeLoop S.boundaryNeighborhoodSpace) (r : Path S.basepoint (δ 0)),
          γ.Homotopic δ ∧
          (∀ θ, (δ θ : E) = glueSnd E E (H (1, β θ))) ∧
          range (fun θ => (δ θ : E)) =
            range (fun x : frontier G.domain => glueSnd E E (H (1, x))) ∧
          ¬conjugacyClassMeets (normalSystemLoopConjugacyClass S.basepoint δ r)
            S.normalSubgroup := by
  classical
  intro K
  let _ : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
  let _ := combinatorialChartedSpace (double 3 K)
    (isCombinatorialManifold_double_succ_succ K S.isManifold)
  let ι := simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)
  let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
  obtain ⟨G, γ, q, β, hdom, hγ, hGeq, hmap, hproper, hloc, hcard, havoid, hβsurj, hβ⟩ :=
    R.exists_projected_singular_two_cell_with_boundaryLoop_lift D
  obtain ⟨ε, hε, hεB⟩ := R.exists_boundaryNeighborhood_radius hbuffer
  refine ⟨G, γ, q, β, ε, hdom, hγ, hGeq, hmap, hproper, hloc, hcard, havoid,
    hβsurj, hβ, hε, fun H hHzero hHfront hHclose => ?_⟩
  have hfront : frontier C = ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
      (ι '' S.boundaryComplex.space) := by
    change frontier (((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)) = _
    rw [← glued₂_space]
    exact frontier_preimage_glued₂_space_in_double K S.isManifold
  let π : (double 3 K).space → E := fun x => glueSnd E E x
  have hπcont : Continuous π := continuous_glueSnd.comp continuous_subtype_val
  have hπi (x : E) (hx : x ∈ K.space) : glueSnd E E (ι x) = x :=
    glueSnd_simplicialMap K (PiecewiseLinear.boundaryComplex 3 K) id hx
  have hγK (θ : loopCircle) : (γ θ : E) ∈ K.space :=
    boundaryComplex_space_subset 3 K
      (derivedNeighborhood_space_subset S.boundaryComplex S.loopComplex (γ θ).property)
  have hπG (θ : loopCircle) : π (G (β θ)) = (γ θ : E) :=
    (congrArg (glueSnd E E) (hβ θ)).trans (hπi _ (hγK θ))
  have hγproj (θ : loopCircle) : (γ θ : E) = R.projection (D.boundaryLoop θ) := by
    rw [hγ]
    exact R.boundaryMap_eq (D.boundaryLoop θ)
  have hπbd (z : (double 3 K).space) (hz : z ∈ frontier C) :
      π z ∈ S.boundaryComplex.space := by
    rw [hfront] at hz
    obtain ⟨x, hx, hxz⟩ := hz
    have heq : π z = x :=
      (congrArg (glueSnd E E) hxz.symm).trans
        (hπi x (boundaryComplex_space_subset 3 K hx))
    exact heq.symm ▸ hx
  have hπdist (x y : (double 3 K).space) : dist (π x) (π y) ≤ dist x y := by
    change dist x.val.2.1 y.val.2.1 ≤
      max (dist x.val.1 y.val.1) (max (dist x.val.2.1 y.val.2.1) (dist x.val.2.2 y.val.2.2))
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hmem (t : unitInterval) (θ : loopCircle) :
      π (H (t, β θ)) ∈ S.boundaryNeighborhood.space := by
    apply hεB _ (D.boundaryLoop θ).property _ (hπbd _ (hHfront t (β θ)))
    rw [← hγproj θ, ← hπG θ]
    exact (hπdist _ _).trans_lt (hHclose t (β θ))
  let δ : freeLoop S.boundaryNeighborhoodSpace :=
    ⟨fun θ => ⟨π (H (1, β θ)), hmem 1 θ⟩,
      (hπcont.comp (H.continuous.comp (continuous_const.prodMk β.continuous))).subtype_mk _⟩
  let B : ContinuousMap.Homotopy γ δ :=
    { toFun := fun z => ⟨π (H (z.1, β z.2)), hmem z.1 z.2⟩
      continuous_toFun :=
        (hπcont.comp (H.continuous.comp
          (continuous_fst.prodMk (β.continuous.comp continuous_snd)))).subtype_mk _
      map_zero_left := fun θ => Subtype.ext
        ((congrArg π (hHzero (β θ))).trans (hπG θ))
      map_one_left := fun _ => rfl }
  let _ : PathConnectedSpace S.boundaryNeighborhoodSpace := S.boundaryNeighborhoodPathConnectedSpace
  let r := PathConnectedSpace.somePath S.basepoint (δ 0)
  have hclass : normalSystemLoopConjugacyClass S.basepoint δ r =
      normalSystemLoopConjugacyClass S.basepoint γ q := by
    calc
      normalSystemLoopConjugacyClass S.basepoint δ r = DifferentialGeometry.Topology.LoopSpace.conjugacyClass δ S.basepoint :=
        (DifferentialGeometry.Topology.LoopSpace.conjugacyClass_eq_mk_loopRepresentativeAlong r ⟨δ, rfl⟩).symm
      _ = DifferentialGeometry.Topology.LoopSpace.conjugacyClass γ S.basepoint :=
        (DifferentialGeometry.Topology.LoopSpace.conjugacyClass_eq_of_homotopic ⟨B⟩ S.basepoint).symm
      _ = normalSystemLoopConjugacyClass S.basepoint γ q :=
        DifferentialGeometry.Topology.LoopSpace.conjugacyClass_eq_mk_loopRepresentativeAlong q ⟨γ, rfl⟩
  refine ⟨δ, r, ⟨B⟩, fun _ => rfl, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨θ, rfl⟩
      exact ⟨β θ, rfl⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨θ, rfl⟩ := hβsurj x
      exact ⟨θ, rfl⟩
  · rwa [hclass]

end DifferentialGeometry.Topology.PiecewiseLinear.NormalSystem

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem SingularTwoCell.exists_small_boundary_doubleCrossing_away_from_isClosed
    {X : Type*} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    (D : SingularTwoCell X) {C Q : Set X}
    (hmap : MapsTo D D.domain C)
    (hproper : D.domain ∩ D ⁻¹' frontier C = frontier D.domain)
    (hloc : IsLocallyInjective (D.domain.domRestrict D))
    (hcard : ∀ z, (D.domain ∩ D ⁻¹' {z}).encard ≤ 2)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)))
    (he : e ∈ (plGroupoid 3).maximalAtlas X)
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hC : ∀ x ∈ e.source, x ∈ C ↔ 0 ≤ ℓ (e x))
    (hBd : ∀ x ∈ e.source, x ∈ frontier C ↔ ℓ (e x) = 0)
    {y : X} (hy : y ∈ doublePointSet D D.domain) (hye : y ∈ e.source)
    (hQ : IsClosed Q) (hyQ : y ∉ Q) {V : Set X} (hV : V ∈ 𝓝 y) :
    ∃ O W : Set X, IsOpen O ∧ Q ⊆ O ∧ IsOpen W ∧ y ∈ W ∧
      closure W ⊆ V ∧ Disjoint O W ∧ W ⊆ e.source ∧
      ∀ ε : ℝ, 0 < ε → ∃ (A : SingularTwoCell X)
        (G : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))),
        A.domain = D.domain ∧ (∀ x, dist (A x) (D x) < ε) ∧
        MapsTo A A.domain C ∧ A.domain ∩ A ⁻¹' frontier C = frontier A.domain ∧
        A '' A.domain ∩ frontier C = range A.boundary ∧
        (∀ z ∉ V, A ⁻¹' {z} = D ⁻¹' {z}) ∧
        (∀ z ∈ O, A ⁻¹' {z} = D ⁻¹' {z}) ∧
        IsLocallyInjective (A.domain.domRestrict A) ∧
        (∀ z, (A.domain ∩ A ⁻¹' {z}).encard ≤ 2) ∧
        G.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 1 G ∧
        (∀ z ∈ W, z ∈ doublePointSet A A.domain ↔ e z ∈ G.space) ∧
        (∀ z ∈ W ∩ doublePointSet A A.domain,
          (z ∈ frontier C ∧ HasPLBoundaryDoubleCrossingAt (e ∘ A)
            (A.domain ∩ A ⁻¹' e.source) (e '' (e.source ∩ C)) (e z)) ∨
          (z ∉ frontier C ∧ HasPLDoubleCrossingAt (e ∘ A)
            (A.domain ∩ A ⁻¹' e.source) (e z))) ∧
        (∀ z ∈ O, ∀ c : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)), z ∈ c.source →
          (HasPLDoubleCrossingAt (c ∘ D) (D.domain ∩ D ⁻¹' c.source) (c z) ↔
            HasPLDoubleCrossingAt (c ∘ A) (A.domain ∩ A ⁻¹' c.source) (c z)) ∧
          ∀ M, HasPLBoundaryDoubleCrossingAt (c ∘ D) (D.domain ∩ D ⁻¹' c.source) M (c z) ↔
            HasPLBoundaryDoubleCrossingAt (c ∘ A) (A.domain ∩ A ⁻¹' c.source) M (c z)) ∧
        ∃ H : ContinuousMap (unitInterval × frontier D.domain) X,
          (∀ x, H (0, x) = D x) ∧ (∀ x, H (1, x) = A x) ∧
          ∀ t x, dist (H (t, x)) (D x) < ε ∧ H (t, x) ∈ frontier C ∧
            (D x ∈ O → H (t, x) = D x) := by
  obtain ⟨B, hBy, hB, hBsub⟩ :=
    exists_mem_nhds_isClosed_subset (Filter.inter_mem hV (hQ.isOpen_compl.mem_nhds hyQ))
  have hIy : interior B ∈ 𝓝 y := interior_mem_nhds.mpr hBy
  have hIBV : interior B ⊆ V := fun _ hz => (hBsub (interior_subset hz)).1
  let O := Bᶜ
  have hO : IsOpen O := hB.isOpen_compl
  have hQO : Q ⊆ O := fun z hz hzB => (hBsub hzB).2 hz
  obtain ⟨W, hW, hyW, hWI, hWe, hsmall⟩ :=
    D.exists_small_boundary_doubleCrossing_in_chart hmap hproper hloc hcard e he ℓ hℓ hC hBd
      hy hye hIy
  have hOW : Disjoint O W := Set.disjoint_left.mpr fun _ hzO hzW =>
    hzO (interior_subset (hWI (subset_closure hzW)))
  refine ⟨O, W, hO, hQO, hW, hyW, hWI.trans hIBV, hOW, hWe, fun ε hε => ?_⟩
  obtain ⟨A, G, hdom, hclose, hAC, hAbd, hAimage, hfix, hAloc, hAcard,
    hGfin, hGman, hGspace, hcross, H, hHzero, hHone, hH⟩ := hsmall ε hε
  have hfixO : ∀ z ∈ O, A ⁻¹' {z} = D ⁻¹' {z} :=
    fun z hz => hfix z (fun hzI => hz (interior_subset hzI))
  refine ⟨A, G, hdom, hclose, hAC, hAbd, hAimage,
    fun z hz => hfix z (fun hzI => hz (hIBV hzI)), hfixO, hAloc, hAcard,
    hGfin, hGman, hGspace, hcross, ?_, H, hHzero, hHone, ?_⟩
  · intro z hz c hzc
    have hAg : ContinuousOn A D.domain := hdom ▸ A.continuousOn
    have hlocal : ∀ᶠ w in 𝓝 z, D ⁻¹' {w} = A ⁻¹' {w} :=
      Filter.Eventually.mono (hO.mem_nhds hz) fun w hw => (hfixO w hw).symm
    simpa only [hdom] using
      hasPLDoubleCrossingAt_comp_openPartialHomeomorph_iff_of_eventually_eq_fiber c
        D.continuousOn hAg hzc hlocal
  · intro t x
    refine ⟨(hH t x).1, (hH t x).2.1, ?_⟩
    intro hxO
    exact (hH t x).2.2.2 (fun hxI => hxO (interior_subset hxI))

namespace NormalSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_doubleCoverReduction_boundary_crossing_away_from_isClosed_of_not_isPLSphere
    (S : NormalSystem E)
    (hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space)
    (hbase : S.basepoint = S.boundaryLoop 0)
    (hnot : ¬IsPLSphere 2 S.boundaryComponent) :
    ∃ (N : ℕ) (T : NormalSystem (EuclideanSpace ℝ (Fin N))) (R : DoubleCoverReduction S T),
      T.basepoint = T.boundaryLoop 0 ∧
      T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
        frontier T.sourceComplex.space ∧
      ∀ D : EmbeddedDisk T,
        let K := S.manifoldComplex
        letI : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
        letI := combinatorialChartedSpace (double 3 K)
          (isCombinatorialManifold_double_succ_succ K S.isManifold)
        let ι := simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)
        let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
        ∃ (G : SingularTwoCell (double 3 K).space) (γ : freeLoop S.boundaryNeighborhoodSpace)
          (q : Path S.basepoint (γ 0)),
          G.domain = D.domain ∧ γ = R.boundaryMap.comp D.boundaryLoop ∧
          EqOn (fun x => (G x : E × E × ℝ)) (ι ∘ R.projection ∘ D.map) D.domain ∧
          MapsTo G G.domain C ∧ G.domain ∩ G ⁻¹' frontier C = frontier G.domain ∧
          IsLocallyInjective (G.domain.domRestrict G) ∧
          (∀ y, (G.domain ∩ G ⁻¹' {y}).encard ≤ 2) ∧
          ¬conjugacyClassMeets (normalSystemLoopConjugacyClass S.basepoint γ q) S.normalSubgroup ∧
          ∀ y ∈ doublePointSet G G.domain ∩ frontier C,
            ∃ (e : OpenPartialHomeomorph (double 3 K).space (EuclideanSpace ℝ (Fin 3)))
              (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ),
              e ∈ (plGroupoid 3).maximalAtlas (double 3 K).space ∧ ℓ ≠ 0 ∧ y ∈ e.source ∧
              (∀ x ∈ e.source, x ∈ C ↔ 0 ≤ ℓ (e x)) ∧
              (∀ x ∈ e.source, x ∈ frontier C ↔ ℓ (e x) = 0) ∧
              ∀ Q : Set (double 3 K).space, IsClosed Q → y ∉ Q →
              ∀ V : Set (double 3 K).space, V ∈ 𝓝 y →
              ∃ O W : Set (double 3 K).space,
                IsOpen O ∧ Q ⊆ O ∧ IsOpen W ∧ y ∈ W ∧ closure W ⊆ V ∧
                Disjoint O W ∧ W ⊆ e.source ∧
              ∀ ε : ℝ, 0 < ε → ∃ (A : SingularTwoCell (double 3 K).space)
                (J : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
                (δ : freeLoop S.boundaryNeighborhoodSpace) (r : Path S.basepoint (δ 0)),
                A.domain = D.domain ∧ (∀ x, dist (A x) (G x) < ε) ∧
                MapsTo A A.domain C ∧ A.domain ∩ A ⁻¹' frontier C = frontier A.domain ∧
                A '' A.domain ∩ frontier C = range A.boundary ∧
                (∀ z ∉ V, A ⁻¹' {z} = G ⁻¹' {z}) ∧
                (∀ z ∈ O, A ⁻¹' {z} = G ⁻¹' {z}) ∧
                IsLocallyInjective (A.domain.domRestrict A) ∧
                (∀ z, (A.domain ∩ A ⁻¹' {z}).encard ≤ 2) ∧
                J.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 1 J ∧
                (∀ z ∈ W, z ∈ doublePointSet A A.domain ↔ e z ∈ J.space) ∧
                (∀ z ∈ W ∩ doublePointSet A A.domain,
                  (z ∈ frontier C ∧ HasPLBoundaryDoubleCrossingAt (e ∘ A)
                    (A.domain ∩ A ⁻¹' e.source) (e '' (e.source ∩ C)) (e z)) ∨
                  (z ∉ frontier C ∧ HasPLDoubleCrossingAt (e ∘ A)
                    (A.domain ∩ A ⁻¹' e.source) (e z))) ∧
                (∀ z ∈ O,
                  ∀ c : OpenPartialHomeomorph (double 3 K).space (EuclideanSpace ℝ (Fin 3)),
                    z ∈ c.source →
                    (HasPLDoubleCrossingAt (c ∘ G) (G.domain ∩ G ⁻¹' c.source) (c z) ↔
                      HasPLDoubleCrossingAt (c ∘ A) (A.domain ∩ A ⁻¹' c.source) (c z)) ∧
                    ∀ M, HasPLBoundaryDoubleCrossingAt (c ∘ G)
                      (G.domain ∩ G ⁻¹' c.source) M (c z) ↔
                      HasPLBoundaryDoubleCrossingAt (c ∘ A)
                        (A.domain ∩ A ⁻¹' c.source) M (c z)) ∧
                γ.Homotopic δ ∧
                range (fun θ => (δ θ : E)) =
                  range (fun x : frontier A.domain => glueSnd E E (A x)) ∧
                range (fun x => (A.boundary x : E × E × ℝ)) = ι '' range (fun θ => (δ θ : E)) ∧
                ¬conjugacyClassMeets (normalSystemLoopConjugacyClass S.basepoint δ r)
                  S.normalSubgroup := by
  classical
  obtain ⟨N, T, R, hbaseT, hproperT, hbuffer⟩ :=
    S.exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_not_isPLSphere hproper hbase hnot
  refine ⟨N, T, R, hbaseT, hproperT, fun D => ?_⟩
  intro K
  let _ : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
  let _ := combinatorialChartedSpace (double 3 K)
    (isCombinatorialManifold_double_succ_succ K S.isManifold)
  let ι := simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)
  let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
  obtain ⟨G, γ, q, β, ρ, hdom, hγ, hGeq, hmap, hGproper, hloc, hcard,
    havoid, -, -, hρ, hhomotopy⟩ :=
    R.toDoubleCoverDiagram.exists_projected_boundary_loop_homotopy hbuffer D
  refine ⟨G, γ, q, hdom, hγ, hGeq, hmap, hGproper, hloc, hcard, havoid, ?_⟩
  intro y hy
  let p : K.space := ⟨S.basepoint, boundaryComplex_space_subset 3 K
    (derivedNeighborhood_space_subset S.boundaryComplex S.loopComplex S.basepoint.property)⟩
  obtain ⟨e, ℓ, he, hℓ, hye, hC, hBd⟩ :=
    exists_halfSpace_chart_glued₂_space_in_double K S.isManifold p y hy.2
  refine ⟨e, ℓ, he, hℓ, hye, hC, hBd, fun Q hQ hyQ V hV => ?_⟩
  obtain ⟨O, W, hO, hQO, hW, hyW, hWV, hOW, hWe, hsmall⟩ :=
    G.exists_small_boundary_doubleCrossing_away_from_isClosed hmap hGproper hloc hcard
      e he ℓ hℓ hC hBd hy.1 hye hQ hyQ hV
  refine ⟨O, W, hO, hQO, hW, hyW, hWV, hOW, hWe, fun ε hε => ?_⟩
  obtain ⟨A, J, hAdom, hclose, hAmap, hAproper, hAinter, hfiber, hfixed, hAloc, hAcard,
    hJfin, hJman, hJspace, hcross, hpres, H, hHzero, hHone, hH⟩ :=
    hsmall (min ε ρ) (lt_min hε hρ)
  obtain ⟨δ, r, hhom, -, hδrange, hδavoid⟩ := hhomotopy H hHzero
    (fun t x => (hH t x).2.1) (fun t x => (hH t x).1.trans_le (min_le_right _ _))
  have hδrangeA : range (fun θ => (δ θ : E)) =
      range (fun x : frontier A.domain => glueSnd E E (A x)) := by
    rw [hδrange]
    apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      refine ⟨⟨x, by rw [hAdom]; exact x.property⟩, ?_⟩
      exact (congrArg (fun z : (double 3 K).space => glueSnd E E z) (hHone x)).symm
    · rintro _ ⟨x, rfl⟩
      let xG : frontier G.domain := ⟨x, (congrArg frontier hAdom).subset x.property⟩
      exact ⟨xG, congrArg (fun z : (double 3 K).space => glueSnd E E z) (hHone xG)⟩
  have hιπA (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ A.domain) :
      ι (glueSnd E E (A x)) = (A x : E × E × ℝ) := by
    obtain ⟨z, hz, hzx⟩ := hAmap hx
    rw [← hzx, glueSnd_simplicialMap K (PiecewiseLinear.boundaryComplex 3 K) id hz]
  have hboundary : range (fun x => (A.boundary x : E × E × ℝ)) =
      ι '' range (fun θ => (δ θ : E)) := by
    rw [hδrangeA]
    apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨glueSnd E E (A x), ⟨x, rfl⟩, hιπA x (A.frontier_subset_domain x.property)⟩
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, (hιπA x (A.frontier_subset_domain x.property)).symm⟩
  exact ⟨A, J, δ, r, hAdom.trans hdom, fun x => (hclose x).trans_le (min_le_left _ _),
    hAmap, hAproper, hAinter, hfiber, hfixed, hAloc, hAcard, hJfin, hJman, hJspace, hcross,
    hpres, hhom, hδrangeA, hboundary, hδavoid⟩

end NormalSystem

end DifferentialGeometry.Topology.PiecewiseLinear

end
