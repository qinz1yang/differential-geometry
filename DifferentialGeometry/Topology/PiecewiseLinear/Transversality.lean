module

public import DifferentialGeometry.Topology.PiecewiseLinear.LocalLinePolyhedron
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedralTubeOuterTrace
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceCurveTriangulation
public import DifferentialGeometry.Topology.PiecewiseLinear.Transversality.Defs

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

def CrossesSurface {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F M : Set E) (P : E) : Prop :=
  ∃ (n : ℕ) (G : Fin n → Set E),
    (⟨n, G⟩ : CrossesSurfaceData F M P).isPLSpheres ∧
      (⟨n, G⟩ : CrossesSurfaceData F M P).pairwiseDisjoint ∧
      (⟨n, G⟩ : CrossesSurfaceData F M P).unionEq ∧
      (⟨n, G⟩ : CrossesSurfaceData F M P).subsetSdiff ∧
      CrossesAtEveryPoint F M

theorem crossesSurface_iff_exists_data
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F M : Set E) (P : E) :
    CrossesSurface F M P ↔
      ∃ d : CrossesSurfaceData F M P,
        d.isPLSpheres ∧ d.pairwiseDisjoint ∧ d.unionEq ∧ d.subsetSdiff ∧
          CrossesAtEveryPoint F M := by
  constructor
  · rintro ⟨n, G, hspheres, hdisjoint, hunion, hsubset, hcrossing⟩
    exact ⟨⟨n, G⟩, hspheres, hdisjoint, hunion, hsubset, hcrossing⟩
  · rintro ⟨d, hspheres, hdisjoint, hunion, hsubset, hcrossing⟩
    exact ⟨d.n, d.G, hspheres, hdisjoint, hunion, hsubset, hcrossing⟩

private theorem HasPLCrossingAt.exists_lineChart_of_surface
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A X : Set E} {x : E} (hcross : HasPLCrossingAt A (frontier X) x) (hxA : x ∈ A)
    (hA : ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ ∃ V : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen V ∧ Nonempty (↥(W ∩ A) ≃ₜ V))
    (hXc : IsClosed X) (hX : x ∈ closure (interior X)) :
    ∃ (U : Set E) (φ : E → ℝ × ℝ × ℝ) (ρ : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < ρ ∧
      IsPLHomeomorphOn φ U (Metric.ball 0 ρ) ∧ φ x = 0 ∧
      ∀ y ∈ U, (y ∈ A ↔ (φ y).2.2 = 0) ∧ (y ∈ frontier X ↔ (φ y).2.1 = 0) := by
  have hdisk : ∀ N ∈ 𝓝 x, ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → E), 0 < r ∧ ContinuousOn g (Metric.ball c r) ∧
        InjOn g (Metric.ball c r) ∧ MapsTo g (Metric.ball c r) (A ∩ N) ∧ g c = x := by
    obtain ⟨W, -, hxW, V, hV, ⟨ψ⟩⟩ := hA
    intro N hN
    obtain ⟨c, r, g, hr, hgc, hgi, hgm, hgx⟩ :=
      exists_ball_chart_of_homeomorph_isOpen hV ψ ⟨hxW, hxA⟩ (mem_nhdsWithin_of_mem_nhds hN)
    exact ⟨c, r, g, hr, hgc, hgi, fun y hy => ⟨(hgm hy).1.2, (hgm hy).2⟩, hgx⟩
  obtain ⟨U, φ, ρ, α, β, hU, hxU, hρ, hφ, hφx, hα, hβ, hloc⟩ := hcross.exists_coordinateChart
  have hα0 : α = 0 := hα.resolve_right fun hne =>
    false_of_ballChart_of_halfPlane hU hxU hφ hφx hne (fun y hy hyA => (hloc y hy).1.mp hyA)
      hdisk
  have hβ0 : β = 0 := hβ.resolve_right fun hne =>
    false_of_frontier_halfPlane hU hxU hφ hφx hne (fun y hy => (hloc y hy).2) hXc hX
  refine ⟨U, φ, ρ, hU, hxU, hρ, hφ, hφx, fun y hy => ⟨?_, ?_⟩⟩
  · simpa [hα0] using (hloc y hy).1
  · simpa [hβ0] using (hloc y hy).2

theorem exists_small_transverse_ball_of_local_surface
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3) {A R U : Set E} {P : E} {δ : ℝ}
    (hflat : ∀ x ∈ A, ∃ W : Set E, IsOpen W ∧ x ∈ W ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin 2)), IsOpen V ∧ Nonempty (↥(W ∩ A) ≃ₜ V))
    (hreg : IsLocallyPolyhedral A)
    (hR : IsClosed R) (hAR : A ∩ Metric.ball P δ ⊆ R)
    (hU : IsOpen U) (hPU : P ∈ U) (hUR : U ∩ R ⊆ A ∪ {P})
    (hδ : 0 < δ) :
    ∃ Bl : Set E, IsPLBall 3 Bl ∧ Bl ⊆ Metric.ball P δ ∧ P ∈ interior Bl ∧
      CrossesSurface (frontier Bl) A P := by
  classical
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp hU P hPU
  let δ' := min δ ρ
  have hδ' : 0 < δ' := lt_min hδ hρ
  have hδ'δ : δ' ≤ δ := min_le_left δ ρ
  have hδ'ρ : δ' ≤ ρ := min_le_right δ ρ
  let V : Set E := Metric.ball P δ'
  have hV : IsOpen V := Metric.isOpen_ball
  have hPV : P ∈ V := Metric.mem_ball_self hδ'
  have hVU : V ⊆ U := (_root_.Metric.ball_subset_ball hδ'ρ).trans hρU
  obtain ⟨T, hT, hTcard, hPT, hB₀V, hB₀nhds⟩ :=
    exists_openSimplex_nhds 3 hdim P (hV.mem_nhds hPV)
  let B₀ : Set E := convexHull ℝ (T : Set E)
  have hB₀ : IsPLBall 3 B₀ := isPLBall_convexHull_of_affineIndependent T hT hTcard
  have hPB₀ : P ∈ interior B₀ := mem_interior_iff_mem_nhds.mpr hB₀nhds
  have hB₀c := hB₀.isPolyhedron.isCompact
  have hB₀closed := hB₀.isPolyhedron.isClosed
  have hFrc : IsCompact (frontier B₀) :=
    hB₀c.of_isClosed_subset isClosed_frontier hB₀closed.frontier_subset
  let W : Set E := (Metric.ball P δ' ∩ U) ∩ {P}ᶜ
  have hW : IsOpen W := (Metric.isOpen_ball.inter hU).inter isOpen_compl_singleton
  have hFrW : frontier B₀ ⊆ W := by
    intro x hx
    have hxB : x ∈ B₀ := hB₀closed.frontier_subset hx
    refine ⟨⟨hB₀V hxB, hVU (hB₀V hxB)⟩, ?_⟩
    intro hxP
    rw [hxP] at hx
    exact hx.2 hPB₀
  obtain ⟨ε, hε, hεW⟩ := hFrc.exists_cthickening_subset_open hW hFrW
  let Q : Set E := A ∩ Metric.cthickening ε (frontier B₀)
  have hQeq : Q = R ∩ Metric.cthickening ε (frontier B₀) := by
    apply Subset.antisymm
    · rintro x ⟨hxA, hxC⟩
      exact ⟨hAR ⟨hxA, _root_.Metric.ball_subset_ball hδ'δ (hεW hxC).1.1⟩, hxC⟩
    · rintro x ⟨hxR, hxC⟩
      have hxW := hεW hxC
      rcases hUR ⟨hxW.1.2, hxR⟩ with hxA | hxP
      · exact ⟨hxA, hxC⟩
      · exact (hxW.2 (by simp [hxP])).elim
  have hQ : IsCompact Q := by
    rw [hQeq]
    exact hFrc.cthickening.inter_left hR
  have hQsub : Q ⊆ A \ {P} := by
    rintro x ⟨hxA, hxC⟩
    refine ⟨hxA, ?_⟩
    intro hxP
    have hxW := hεW hxC
    rw [hxP] at hxW
    exact hxW.2 (mem_singleton P)
  let _ : Finite (⊥ : Geometry.SimplicialComplex ℝ E).faces := by
    rw [Geometry.SimplicialComplex.faces_bot]
    infer_instance
  obtain ⟨L, C, hLfin, hL, hCL, hCdim, hCnotBd, hag⟩ :=
    exists_isCombinatorialManifoldWithBoundary_two_curve_eventually_mem_iff
      (S := A) (Q := Q) hflat hreg (⊥ : Geometry.SimplicialComplex ℝ E)
      (by
        intro t ht
        rw [Geometry.SimplicialComplex.faces_bot] at ht
        simp at ht)
      (by rw [Geometry.SimplicialComplex.space_bot]; exact empty_subset A)
      hQ (hQsub.trans sdiff_subset)
  let _ : Finite L.faces := hLfin.to_subtype
  have hB₀sphere : IsPLSphere 2 (frontier B₀) :=
    (isHPolytope_convexHull_of_affineIndependent T hT).isPLSphere_frontier (by omega) ⟨P, hPB₀⟩
  obtain ⟨K, hKfin, hKspace⟩ := hB₀sphere.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsCombinatorialManifold 2 K :=
    IsPLSphere.isCombinatorialManifold (n := 1) (hKspace.symm ▸ hB₀sphere)
  have hKV : K.space ⊆ V := by
    rw [hKspace]
    exact fun x hx => hB₀V (hB₀closed.frontier_subset hx)
  have hFrPV : frontier B₀ ⊆ V := by rw [← hKspace]; exact hKV
  have hKVP : K.space ⊆ V \ {P} := by
    intro x hx
    refine ⟨hKV hx, ?_⟩
    intro hxP
    rw [hxP] at hx
    exact (hKspace ▸ hx).2 hPB₀
  obtain ⟨f, -, hf, hfε, hfix, -, hGspace, -, hcross⟩ :=
    exists_small_homeomorph_generalPosition K L hK.isCombinatorialManifoldWithBoundary hL hdim
      (Metric.isOpen_ball.sdiff isClosed_singleton) hKVP hε
  have hfB : IsPLHomeomorphOn f B₀ (f '' B₀) := hf.restrict hB₀.isPolyhedron (subset_univ _)
  have hBl : IsPLBall 3 (f '' B₀) := hB₀.of_isPLHomeomorphOn hfB
  have hfr : f '' frontier B₀ = frontier (f '' B₀) :=
    hfB.image_frontier rfl hB₀closed hBl.isPolyhedron.isClosed
  have hBlV : f '' B₀ ⊆ V := by
    rintro _ ⟨y, hy, rfl⟩
    by_cases hyV : y ∈ V \ {P}
    · by_contra hfy
      have hfyV : f y ∉ V \ {P} := fun h => hfy h.1
      have hff : f (f y) = f y := hfix hfyV
      have hyy : f y = y := hf.bijOn.injOn (mem_univ _) (mem_univ _) hff
      exact hfyV (hyy.symm ▸ hyV)
    · rw [show f y = y from hfix hyV]
      exact hB₀V hy
  have hPBl : P ∈ interior (f '' B₀) := by
    rw [← hfB.image_interior rfl]
    refine ⟨P, hPB₀, ?_⟩
    exact hfix (by intro h; exact h.2 (mem_singleton P))
  have hBlclosed := hBl.isPolyhedron.isClosed
  have hBlcompact := hBl.isPolyhedron.isCompact
  have hFrcBl : IsCompact (frontier (f '' B₀)) :=
    hBlcompact.of_isClosed_subset isClosed_frontier hBlclosed.frontier_subset
  have hKeq : f '' K.space = frontier (f '' B₀) := by rw [hKspace, hfr]
  have hcrossI : ∀ x ∈ frontier (f '' B₀) ∩ A, HasPLCrossingAt (frontier (f '' B₀)) A x := by
    rintro x ⟨hxF, hxA⟩
    rw [← hfr] at hxF
    obtain ⟨y, hyF, rfl⟩ := hxF
    have hxQ : f y ∈ Q := by
      refine ⟨hxA, ?_⟩
      exact Metric.mem_cthickening_of_dist_le (f y) y ε (frontier B₀) hyF (hfε y).le
    have hagree : ∀ᶠ z in 𝓝 (f y), z ∈ L.space ↔ z ∈ A :=
      (hag (f y) hxQ).mono fun z hz => hz.1
    have hxL : f y ∈ L.space := hagree.self_of_nhds.mpr hxA
    have hyK : y ∈ K.space := hKspace.symm ▸ hyF
    refine (hcross (f y) ⟨⟨y, hyK, rfl⟩, hxL⟩).congr
      (Filter.Eventually.of_forall fun z => by rw [hKeq]) hagree
  have htrace : frontier (f '' B₀) ∩ A ⊆ A \ {P} := by
    rintro x ⟨hxF, hxA⟩
    refine ⟨hxA, ?_⟩
    intro hxP
    rw [hxP] at hxF
    exact hxF.2 hPBl
  have hTeq : frontier (f '' B₀) ∩ A = frontier (f '' B₀) ∩ R := by
    apply Subset.antisymm
    · rintro x ⟨hxF, hxA⟩
      have hxV := hBlV (hBlclosed.frontier_subset hxF)
      exact ⟨hxF, hAR ⟨hxA, _root_.Metric.ball_subset_ball hδ'δ hxV⟩⟩
    · rintro x ⟨hxF, hxR⟩
      have hxV := hBlV (hBlclosed.frontier_subset hxF)
      have hxnotP : x ≠ P := by
        intro hxP
        rw [hxP] at hxF
        exact hxF.2 hPBl
      rcases hUR ⟨hVU hxV, hxR⟩ with hxA | hxP
      · exact ⟨hxF, hxA⟩
      · exact (hxnotP hxP).elim
  have hfFr : IsPLHomeomorphOn f (frontier B₀) (frontier (f '' B₀)) := by
    have h := hfB.restrict hB₀sphere.isPolyhedron (fun x hx => hB₀closed.frontier_subset hx)
    rwa [hfr] at h
  have hBlsphere : IsPLSphere 2 (frontier (f '' B₀)) := hB₀sphere.of_isPLHomeomorphOn hfFr
  have hTloc : IsLocallyPolyhedral (frontier (f '' B₀) ∩ A) :=
    hBlsphere.isPolyhedron.isLocallyPolyhedral.inter hreg
  have hTpoly : IsPolyhedron (frontier (f '' B₀) ∩ A) := by
    apply IsLocallyPolyhedral.isPolyhedron_of_isCompact hTloc
    rw [hTeq]
    exact hFrcBl.inter_right hR
  have hcoord : ∀ x ∈ frontier (f '' B₀) ∩ A,
      ∃ (U : Set E) (g : E → ℝ), IsOpen U ∧ x ∈ U ∧
        ContinuousOn g (U ∩ (frontier (f '' B₀) ∩ A)) ∧
          InjOn g (U ∩ (frontier (f '' B₀) ∩ A)) := by
    rintro x hx
    obtain ⟨U, φ, ρ, hU, hxU, hρ, hφ, hφx, hline⟩ :=
      (hcrossI x hx).symm.exists_lineChart_of_surface hx.2 (hflat x hx.2)
        hBlclosed (by rw [hBl.closure_interior_of_finrank (by omega)]; exact hBlclosed.frontier_subset hx.1)
    have hlineA : ∀ y ∈ U, (y ∈ A ↔ (φ y).2.2 = 0) := fun y hy => (hline y hy).1
    have hlineX : ∀ y ∈ U, (y ∈ frontier (f '' B₀) ↔ (φ y).2.1 = 0) :=
      fun y hy => (hline y hy).2
    refine ⟨U, fun y => (φ y).1, hU, hxU, ?_, ?_⟩
    · exact (continuous_fst.comp_continuousOn hφ.isPiecewiseAffineOn.continuousOn).mono
        (fun y hy => hy.1)
    · intro y hy y' hy' hyy
      have hyU := hy.1
      have hy'U := hy'.1
      have hyZ := hy.2
      have hy'Z := hy'.2
      have hφeq : φ y = φ y' := by
        apply Prod.ext
        · exact hyy
        · apply Prod.ext
          · exact ((hlineX y hyU).mp hyZ.1).trans ((hlineX y' hy'U).mp hy'Z.1).symm
          · exact ((hlineA y hyU).mp hyZ.2).trans ((hlineA y' hy'U).mp hy'Z.2).symm
      exact hφ.bijOn.injOn hyU hy'U hφeq
  have harc : ∀ x ∈ frontier (f '' B₀) ∩ A,
      ∃ r : ℝ, 0 < r ∧ ∃ γ : ℝ → E, ContinuousOn γ (Ioo (-r) r) ∧
        InjOn γ (Ioo (-r) r) ∧ MapsTo γ (Ioo (-r) r) (frontier (f '' B₀) ∩ A) ∧
          γ 0 = x := by
    rintro x hx
    obtain ⟨U, φ, ρ, hU, hxU, hρ, hφ, hφx, hline⟩ :=
      (hcrossI x hx).symm.exists_lineChart_of_surface hx.2 (hflat x hx.2)
        hBlclosed (by rw [hBl.closure_interior_of_finrank (by omega)]; exact hBlclosed.frontier_subset hx.1)
    have hlineA : ∀ y ∈ U, (y ∈ A ↔ (φ y).2.2 = 0) := fun y hy => (hline y hy).1
    have hlineX : ∀ y ∈ U, (y ∈ frontier (f '' B₀) ↔ (φ y).2.1 = 0) :=
      fun y hy => (hline y hy).2
    let r := ρ / 2
    have hr : 0 < r := half_pos hρ
    let γ : ℝ → E := fun t => Function.invFunOn φ U (t, 0, 0)
    have hmem : ∀ t : ℝ, t ∈ Ioo (-r) r → (t, 0, 0) ∈ Metric.ball (0 : ℝ × ℝ × ℝ) ρ := by
      intro t ht
      rw [Metric.mem_ball, dist_zero_right]
      have ht1 : -(ρ / 2) < t := by simpa [r] using ht.1
      have ht2 : t < ρ / 2 := by simpa [r] using ht.2
      have htabs : |t| < ρ := by
        rw [abs_lt]
        constructor <;> linarith
      simpa [r] using htabs
    refine ⟨r, hr, γ, ?_, ?_, ?_, ?_⟩
    · refine hφ.isPiecewiseAffineOn_invFunOn.continuousOn.comp ?_ ?_
      · fun_prop
      · intro t ht
        exact hmem t ht
    · intro t ht t' ht' hγ
      have h1 : φ (γ t) = (t, 0, 0) := hφ.bijOn.invOn_invFunOn.2 (hmem t ht)
      have h2 : φ (γ t') = (t', 0, 0) := hφ.bijOn.invOn_invFunOn.2 (hmem t' ht')
      have htuple : ((t, 0, 0) : ℝ × ℝ × ℝ) = ((t', 0, 0) : ℝ × ℝ × ℝ) := by
        calc
          (t, 0, 0) = φ (γ t) := h1.symm
          _ = φ (γ t') := by rw [hγ]
          _ = (t', 0, 0) := h2
      exact congrArg Prod.fst htuple
    · intro t ht
      have htball := hmem t ht
      have hγU : γ t ∈ U := hφ.bijOn.surjOn.mapsTo_invFunOn htball
      have htuple : φ (γ t) = (t, 0, 0) := hφ.bijOn.invOn_invFunOn.2 htball
      exact ⟨(hlineX (γ t) hγU).mpr (by simp [htuple]),
        (hlineA (γ t) hγU).mpr (by simp [htuple])⟩
    · have h0 : γ 0 = Function.invFunOn φ U (0, 0, 0) := rfl
      rw [h0]
      have hthis := hφ.bijOn.invOn_invFunOn.1 hxU
      rw [hφx] at hthis
      convert hthis using 2
  obtain ⟨ι, hιfin, G, hG, hGdisj, hGeq⟩ :=
    exists_iUnion_isPLSphere_one_of_local_real_embeddings hTpoly hcoord harc
  let _ : Finite ι := hιfin
  let _ : Fintype ι := Fintype.ofFinite ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hGun : (⋃ i, G (e i)) = ⋃ i, G i := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩⟩
  have htraceEq : frontier (f '' B₀) ∩ A = ⋃ i, G (e i) := by
    rw [hGun, ← hGeq]
  have hGsub : (⋃ i, G (e i)) ⊆ A \ {P} := by
    rw [hGun]
    intro x hx
    exact htrace (by rw [hGeq]; exact hx)
  refine ⟨f '' B₀, hBl, fun x hx => _root_.Metric.ball_subset_ball hδ'δ (hBlV hx), hPBl,
    Fintype.card ι, fun i => G (e i), fun i => hG (e i),
    fun i j hij => hGdisj (e.injective.ne hij), htraceEq, hGsub, ?_⟩
  intro x hx
  exact hcrossI x hx


theorem IsOpenTopologicalCell.exists_local_chart
    {E : Type*} [NormedAddCommGroup E]
    {A W : Set E} (hcell : IsOpenTopologicalCell 2 A) (hW : IsOpen W) :
    ∃ V : Set (EuclideanSpace ℝ (Fin 2)), IsOpen V ∧
      Nonempty (↥(W ∩ A) ≃ₜ V) := by
  obtain ⟨Ψ, Φ, hΨc, hΦc, hΨb, hΦb, hΦΨ, hΨΦ, hΨo⟩ := IsOpenTopologicalCell.exists_planarChart hcell
  have hΨi : InjOn Ψ A := by
    intro y hy z hz hyz
    rw [← hΦΨ y hy, ← hΦΨ z hz, hyz]
  let S : Set E := W ∩ A
  let V : Set (EuclideanSpace ℝ (Fin 2)) := Ψ '' S
  have hV : IsOpen V := hΨo W hW
  have hbij : BijOn Ψ S V := (hΨi.mono fun y hy => hy.2).bijOn_image
  let f : S → V := fun s => ⟨Ψ s.1, ⟨s.1, s.2, rfl⟩⟩
  have hVball : V ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rintro _ ⟨y, hyS, rfl⟩
    exact hΨb hyS.2
  have hmap : ∀ v : V, Φ v.1 ∈ S := by
    intro v
    obtain ⟨y, hyS, hyv⟩ := v.2
    rw [← hyv, hΦΨ y hyS.2]
    exact hyS
  let g : V → S := fun v => ⟨Φ v.1, hmap v⟩
  have hf : Continuous f := by
    have hΨS : ContinuousOn Ψ S := hΨc.mono fun y hy => hy.2
    have hc : Continuous (fun s : S => Ψ s.1) :=
      continuousOn_iff_continuous_domRestrict.mp hΨS
    exact hc.subtype_mk fun s => ⟨s.1, s.2, rfl⟩
  have hg : Continuous g := by
    have hΦV : ContinuousOn Φ V := hΦc.mono hVball
    have hc : Continuous (fun v : V => Φ v.1) :=
      continuousOn_iff_continuous_domRestrict.mp hΦV
    exact hc.subtype_mk hmap
  have hleft : Function.LeftInverse g f := by
    intro s
    exact Subtype.ext (hΦΨ s.1 s.2.2)
  have hright : Function.RightInverse g f := by
    intro v
    exact Subtype.ext (hΨΦ v.1 (hVball v.2))
  let e : S ≃ V := { toFun := f, invFun := g, left_inv := hleft, right_inv := hright }
  exact ⟨V, hV, ⟨{ toEquiv := e, continuous_toFun := hf, continuous_invFun := hg }⟩⟩

theorem exists_small_transverse_ball_of_locallyPolyhedral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3) {M : Set E} (hM : IsLocallyPolyhedral M)
    (hlocal : ∀ x ∈ M, ∃ U ∈ 𝓝 x, IsOpenTopologicalCell 2 (M ∩ U))
    {P : E} (hP : P ∈ M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Bl : Set E, IsPLBall 3 Bl ∧ Bl ⊆ Metric.ball P δ ∧ P ∈ interior Bl ∧
      CrossesSurface (frontier Bl) M P := by
  classical
  obtain ⟨R, hRpoly, hRM, hRnhds⟩ := hM P hP
  obtain ⟨U₀, hU₀, hU₀M⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hRnhds
  obtain ⟨O, hOU₀, hO, hPO⟩ := mem_nhds_iff.mp hU₀
  have hOM : O ∩ M ⊆ R := fun x hx => hU₀M ⟨hOU₀ hx.1, hx.2⟩
  obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.mp hO P hPO
  let δ' := min δ ρ
  have hδ' : 0 < δ' := lt_min hδ hρ
  have hδ'δ : δ' ≤ δ := min_le_left δ ρ
  have hδ'ρ : δ' ≤ ρ := min_le_right δ ρ
  have hballO : Metric.ball P δ' ⊆ O := (_root_.Metric.ball_subset_ball hδ'ρ).trans hρO
  have hAR : M ∩ Metric.ball P δ' ⊆ R := by
    rintro x ⟨hxM, hxball⟩
    exact hOM ⟨hballO hxball, hxM⟩
  have hUR : O ∩ R ⊆ M ∪ {P} := fun x hx => Or.inl (hRM hx.2)
  have hflat : ∀ x ∈ M, ∃ W : Set E, IsOpen W ∧ x ∈ W ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin 2)), IsOpen V ∧ Nonempty (↥(W ∩ M) ≃ₜ V) := by
    intro x hx
    obtain ⟨A, hA, hcell⟩ := hlocal x hx
    have hxU : x ∈ A := mem_of_mem_nhds hA
    have hxI : x ∈ interior A := mem_interior_iff_mem_nhds.mpr hA
    obtain ⟨V, hV, ⟨θ⟩⟩ := IsOpenTopologicalCell.exists_local_chart hcell (W := interior A)
      isOpen_interior
    have heq : interior A ∩ M = interior A ∩ (M ∩ A) := by
      ext y
      constructor
      · rintro ⟨hyI, hyM⟩
        exact ⟨hyI, ⟨hyM, interior_subset hyI⟩⟩
      · rintro ⟨hyI, hyM, -⟩
        exact ⟨hyI, hyM⟩
    exact ⟨interior A, isOpen_interior, hxI, V, hV,
      ⟨(Homeomorph.setCongr heq).trans θ⟩⟩
  obtain ⟨Bl, hBl, hBlδ', hPBl, hcross⟩ :=
    exists_small_transverse_ball_of_local_surface hdim hflat hM hRpoly.isClosed hAR
      hO hPO hUR hδ'
  exact ⟨Bl, hBl, fun x hx => _root_.Metric.ball_subset_ball hδ'δ (hBlδ' hx), hPBl, hcross⟩

end DifferentialGeometry.Topology.PiecewiseLinear
