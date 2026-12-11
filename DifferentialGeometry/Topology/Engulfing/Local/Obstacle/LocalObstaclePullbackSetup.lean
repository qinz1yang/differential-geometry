module

public import Mathlib.Topology.TietzeExtension
public import DifferentialGeometry.Topology.Engulfing.Local.Charts.LocalOptimalApproximation
public import DifferentialGeometry.Topology.Engulfing.Obstacle.Approximation.ObstacleGeneralPosition
public import DifferentialGeometry.Topology.SimplicialComplex.Subcomplex.ExpansionSubcomplexNeighborhood
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
public import DifferentialGeometry.Topology.Engulfing.Local.Charts.ChartPreimageStability
public import DifferentialGeometry.Topology.Engulfing.Local.Charts.ChartSourceNeighborhood
public import DifferentialGeometry.Topology.Engulfing.Local.Obstacle.LocalObstacleComparison
public import DifferentialGeometry.Topology.Engulfing.Local.Charts.CorrectedBufferedChart
public import DifferentialGeometry.Topology.Engulfing.Local.Charts.FixedChartFromLocalModel
public import DifferentialGeometry.Topology.Engulfing.Newman.Data.NewmanGlobalData
public import DifferentialGeometry.Topology.Engulfing.Obstacle.Pullback.ObstacleFaceOscillation
public import DifferentialGeometry.Topology.Engulfing.Obstacle.Pullback.ObstacleFiniteGeneralPositionModel
public import DifferentialGeometry.Topology.Engulfing.Obstacle.Pullback.ObstacleRawComplex

@[expose] public section

namespace DifferentialGeometry.Topology.Engulfing

open Set Metric _root_.Geometry _root_.Topology
open scoped ContinuousMap

noncomputable section

variable {E M : Type*} [DecidableEq E]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace M] {n d p : ℕ}
  {K L : SimplicialComplex ℝ E} {g : C(K.space, M)} {X Z : Set E}

section

omit [DecidableEq E] [FiniteDimensional ℝ E] in
theorem exists_extension_from_finite_subcomplex {n : ℕ}
    (K D : SimplicialComplex ℝ E) (hD : D.faces.Finite) (hDK : D.faces ⊆ K.faces)
    (f : C(D.space, EuclideanSpace ℝ (Fin n))) :
    ∃ g : C(K.space, EuclideanSpace ℝ (Fin n)),
      ∀ x : D.space, g (subcomplexInclusion K D hDK x) = f x := by
  let : CompactSpace D.space := isCompact_iff_compactSpace.mp (PiecewiseLinear.Approximation.isCompact_space_of_finite_faces D hD)
  let : TietzeExtension (EuclideanSpace ℝ (Fin n)) :=
    TietzeExtension.of_homeo (PiLp.homeomorph 2 (fun _ : Fin n => ℝ))
  have hi : Function.Injective (subcomplexInclusion K D hDK) := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : K.space => z.val) h)
  obtain ⟨g, hg⟩ := f.exists_extension'
    ((subcomplexInclusion K D hDK).continuous.isClosedEmbedding hi)
  exact ⟨g, fun x => congrFun hg x⟩

theorem exists_local_obstacle_approximation_on_subcomplex
    {M : Type*} [PseudoMetricSpace M] {n d p : ℕ}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (D L : SimplicialComplex ℝ E) (hDK : D.faces ⊆ K.faces) (hLK : L.faces ⊆ K.faces)
    (hd : ∀ s ∈ K.faces, s.card ≤ d + 1)
    (T : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))) (hT : T.faces.Finite)
    (hTp : ∀ s ∈ T.faces, s.card ≤ p + 1) (hpd : p ≤ d)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (g : C(K.space, M)) (c : EuclideanSpace ℝ (Fin n)) {r R ε : ℝ}
    (hrR : r < R) (hR : closedBall c R ⊆ e.target) (hε : 0 < ε)
    (hgsource : ∀ x : D.space, g (subcomplexInclusion K D hDK x) ∈ e.source)
    (hgrange : ∀ x : D.space, e (g (subcomplexInclusion K D hDK x)) ∈ closedBall c r)
    (hPL : ∀ s ∈ (D ⊓ L).faces, ∃ A : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ x : D.space, x.val ∈ convexHull ℝ (s : Set E) →
        e (g (subcomplexInclusion K D hDK x)) = A x.val)
    (hinj : InjOn (fun x : D.space => e (g (subcomplexInclusion K D hDK x)))
      (Subtype.val ⁻¹' L.space))
    {B U : Set K.space} (hB : IsClosed B) (hU : IsOpen U) (hBU : B ⊆ U)
    (hUD : U ⊆ interior (Subtype.val ⁻¹' D.space)) :
    ∃ η : ℝ, 0 < η ∧ η ≤ R - r ∧
      ∃ f : C(K.space, EuclideanSpace ℝ (Fin n)),
      (∀ x : D.space, f (subcomplexInclusion K D hDK x) =
        e (g (subcomplexInclusion K D hDK x))) ∧
      ∃ a : RelativeGeneralPositionApproximation K (D ⊓ L) T f d p η,
      ∃ G : C(K.space, M),
      (∀ x ∉ U, G x = g x) ∧ (∀ x : K.space, x.val ∈ L.space → G x = g x) ∧
      (∀ x, dist (G x) (g x) < ε) ∧
      (∀ x : D.space, G (subcomplexInclusion K D hDK x) ∈ e.source) ∧
      (∀ x ∈ B, e (G x) = a.approximation x) := by
  let A : Set K.space := Subtype.val ⁻¹' D.space
  have hD : D.faces.Finite := hK.subset hDK
  have hA : IsClosed A := (PiecewiseLinear.Approximation.isCompact_space_of_finite_faces D hD).isClosed.preimage continuous_subtype_val
  have hIspace := subcomplex_inf_space K D L hDK hLK
  let gD : C(D.space, EuclideanSpace ℝ (Fin n)) :=
    ⟨fun x => e (g (subcomplexInclusion K D hDK x)), e.continuousOn.comp_continuous
      (g.continuous.comp (subcomplexInclusion K D hDK).continuous) hgsource⟩
  obtain ⟨f, hf⟩ := exists_extension_from_finite_subcomplex K D hD hDK gD
  have hfD (x : K.space) (hx : x.val ∈ D.space) : f x = e (g x) := hf ⟨x.val, hx⟩
  have hfPL : ∀ s ∈ (D ⊓ L).faces, ∃ a : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ x : K.space, x.val ∈ convexHull ℝ (s : Set E) → f x = a x.val := by
    intro s hs
    obtain ⟨a, ha⟩ := hPL s hs
    refine ⟨a, fun x hx => ?_⟩
    have hxD := D.convexHull_subset_space hs.1 hx
    exact (hfD x hxD).trans (ha ⟨x.val, hxD⟩ hx)
  have hfinj : InjOn f (Subtype.val ⁻¹' (D ⊓ L).space) := by
    intro x hx y hy he
    rw [hIspace] at hx hy
    have hfx := hfD x hx.1
    have hfy := hfD y hy.1
    rw [hfx, hfy] at he
    exact Subtype.ext (congrArg (fun z : D.space => z.val)
      (hinj (x₁ := ⟨x.val, hx.1⟩) (x₂ := ⟨y.val, hy.1⟩) hx.2 hy.2 he))
  obtain ⟨η, hη, hηR, hblend⟩ := exists_chart_blend_tolerance (X := K.space) e c hrR hR hε
  obtain ⟨a⟩ := exists_relativeGeneralPositionApproximation K (D ⊓ L) hK
    (fun _ hs => hDK hs.1) T hT hd hTp hpd f hfPL hfinj hη
  let fA : C(A, EuclideanSpace ℝ (Fin n)) :=
    a.approximation.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hnear (x : A) : ‖fA x - e (g x)‖ < η := by
    change ‖a.approximation x.val - e (g x.val)‖ < η
    rw [← hfD x.val x.property]
    exact a.near x.val
  have hgsourceA (x : A) : g x ∈ e.source := hgsource ⟨x.val.val, x.property⟩
  have hgrangeA (x : A) : e (g x) ∈ closedBall c r := hgrange ⟨x.val.val, x.property⟩
  obtain ⟨G, hcore, hout, hfix, hnearG, hsourceG⟩ :=
    hblend hA hB hU hBU hUD g fA hgsourceA hgrangeA hnear
  refine ⟨η, hη, hηR, f, hf, a, G, hout, ?_, hnearG,
    (fun x => hsourceG ⟨subcomplexInclusion K D hDK x, x.property⟩), ?_⟩
  · intro x hxL
    by_cases hxD : x.val ∈ D.space
    · apply hfix ⟨x, hxD⟩
      exact (a.relative x (hIspace.symm.subset ⟨hxD, hxL⟩)).trans (hfD x hxD)
    · exact hout x (fun hxU => hxD
        (show x ∈ Subtype.val ⁻¹' D.space from interior_subset (hUD hxU)))
  · intro x hxB
    have hxD : x.val ∈ D.space :=
      show x ∈ Subtype.val ⁻¹' D.space from interior_subset (hUD (hBU hxB))
    let xA : A := ⟨x, hxD⟩
    have hball : fA xA ∈ closedBall c R := by
      apply mem_closedBall.mpr
      have hgdist := mem_closedBall.mp (hgrangeA xA)
      have hfdist : dist (fA xA) (e (g xA)) < η := by simpa only [dist_eq_norm] using hnear xA
      have ht := dist_triangle (fA xA) (e (g xA)) c
      linarith
    have he := congrArg e (hcore xA hxB)
    rw [e.right_inv (hR hball)] at he
    exact he

end

section

theorem exists_local_obstacle_preparation
    {M : Type*} [PseudoMetricSpace M] {n d p : ℕ}
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hLK : L.faces ⊆ K.faces)
    (hd : ∀ s ∈ K.faces, s.card ≤ d + 1)
    (T : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))) (hT : T.faces.Finite)
    (hTp : ∀ s ∈ T.faces, s.card ≤ p + 1) (hpd : p ≤ d)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (g : C(K.space, M)) (c : EuclideanSpace ℝ (Fin n)) {r R ε : ℝ}
    (hrR : r < R) (hR : closedBall c R ⊆ e.target) (hε : 0 < ε)
    {A U : Set E} (hA : IsCompact A) (hAK : A ⊆ K.space)
    (hU : IsOpen U) (hAU : A ⊆ U)
    (hgsource : ∀ x : K.space, x.val ∈ U → g x ∈ e.source)
    (hgrange : ∀ x : K.space, x.val ∈ U → e (g x) ∈ closedBall c r)
    (hPL : ∀ s ∈ L.faces, ∃ F : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ x : K.space, x.val ∈ convexHull ℝ (s : Set E) → x.val ∈ U → e (g x) = F x.val)
    (hinj : InjOn (fun x : K.space => e (g x)) (Subtype.val ⁻¹' (L.space ∩ U))) :
    ∃ (P J D : SimplicialComplex ℝ E) (_hP : P.faces.Finite) (hspace : P.space = K.space),
      let κ : P.space ≃ₜ K.space := Homeomorph.setCongr hspace
      DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.simplicialRefines P K ∧ (∀ s ∈ P.faces, s.card ≤ d + 1) ∧
      J.faces.Finite ∧ J.faces ⊆ P.faces ∧ J.space = L.space ∧ DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.simplicialRefines J L ∧
      D.faces.Finite ∧ D.faces ⊆ P.faces ∧ D.space ⊆ U ∧ A ⊆ D.space ∧
      (Subtype.val ⁻¹' A : Set P.space) ⊆ interior (Subtype.val ⁻¹' D.space) ∧
      (∀ S C, DifferentialGeometry.Topology.SimplicialComplex.Expansion.FiniteSimplexExpansionIn K S C → DifferentialGeometry.Topology.SimplicialComplex.Expansion.FiniteSimplexExpansionIn P S C) ∧
      ∃ η : ℝ, 0 < η ∧ η ≤ R - r ∧
      ∃ fext : C(P.space, EuclideanSpace ℝ (Fin n)),
      (∀ x : P.space, x.val ∈ D.space → fext x = e (g (κ x))) ∧
      ∃ a : RelativeGeneralPositionApproximation P (D ⊓ J) T fext d p η,
      ∃ G : C(P.space, M), ∃ B : Set P.space,
      IsClosed B ∧ (Subtype.val ⁻¹' A : Set P.space) ⊆ interior B ∧
      B ⊆ interior (Subtype.val ⁻¹' D.space) ∧
      (∀ x : P.space, x.val ∉ U → G x = g (κ x)) ∧
      (∀ x : P.space, x.val ∈ L.space → G x = g (κ x)) ∧
      (∀ x, dist (G x) (g (κ x)) < ε) ∧
      (∀ x : P.space, x.val ∈ D.space → G x ∈ e.source) ∧
      (∀ x ∈ B, e (G x) = a.approximation x) := by
  obtain ⟨P, J, D, hP, hspace, href, hdim, hJ, hJP, hJs, hJref,
    hD, hDP, hDU, hAD, hAint, hexp⟩ :=
    DifferentialGeometry.Topology.SimplicialComplex.Subcomplex.exists_subcomplex_neighborhood_preserving_expansions K L hK hLK hA hAK hU hAU hd
  let κ : P.space ≃ₜ K.space := Homeomorph.setCongr hspace
  let gP : C(P.space, M) := g.comp ⟨κ, κ.continuous⟩
  have hclosedA : IsClosed (Subtype.val ⁻¹' A : Set P.space) :=
    hA.isClosed.preimage continuous_subtype_val
  obtain ⟨V, hV, hAV, hVlocal⟩ :=
    normal_exists_closure_subset hclosedA isOpen_interior hAint
  have hgDsource (x : D.space) : gP (subcomplexInclusion P D hDP x) ∈ e.source :=
    hgsource _ (hDU x.property)
  have hgDrange (x : D.space) :
      e (gP (subcomplexInclusion P D hDP x)) ∈ closedBall c r :=
    hgrange _ (hDU x.property)
  have hPLD : ∀ s ∈ (D ⊓ J).faces, ∃ F : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ x : D.space, x.val ∈ convexHull ℝ (s : Set E) →
        e (gP (subcomplexInclusion P D hDP x)) = F x.val := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := hJref s hs.2
    obtain ⟨F, hF⟩ := hPL t ht
    exact ⟨F, fun x hx => hF _ (hst hx) (hDU x.property)⟩
  have hinjD : InjOn (fun x : D.space => e (gP (subcomplexInclusion P D hDP x)))
      (Subtype.val ⁻¹' J.space) := by
    intro x hx y hy he
    have hxL : x.val ∈ L.space := hJs.subset hx
    have hyL : y.val ∈ L.space := hJs.subset hy
    have hxy := hinj (x₁ := κ (subcomplexInclusion P D hDP x))
      (x₂ := κ (subcomplexInclusion P D hDP y))
      ⟨hxL, hDU x.property⟩ ⟨hyL, hDU y.property⟩ he
    exact Subtype.ext (congrArg (fun z : K.space => z.val) hxy)
  obtain ⟨η, hη, hηR, fext, hfext, a, G, hout, hfix, hnear, hsource, hcore⟩ :=
    exists_local_obstacle_approximation_on_subcomplex P hP D J hDP hJP hdim T hT hTp hpd
      e gP c hrR hR hε hgDsource hgDrange hPLD hinjD
      isClosed_closure isOpen_interior hVlocal subset_rfl
  refine ⟨P, J, D, hP, hspace, href, hdim, hJ, hJP, hJs, hJref,
    hD, hDP, hDU, hAD, hAint, hexp, η, hη, hηR, fext, ?_, a, G, closure V,
    isClosed_closure, ?_, hVlocal, ?_, ?_, hnear, ?_, hcore⟩
  · intro x hx
    exact hfext ⟨x.val, hx⟩
  · exact hAV.trans ((hV.subset_interior_iff).mpr subset_closure)
  · intro x hxU
    apply hout x
    intro hxV
    exact hxU (hDU (show x ∈ (Subtype.val ⁻¹' D.space : Set P.space) from
      interior_subset hxV))
  · intro x hxL
    exact hfix x (hJs.symm.subset hxL)
  · intro x hx
    exact hsource ⟨x.val, hx⟩

end

section

structure LocalObstacleChartSetup (K L : SimplicialComplex ℝ E) (g : C(K.space, M))
    {X : Set M} (b : AdaptedPiecewiseLinearChart K L g X n p) (Z : Set E) (d : ℕ) (ε : ℝ) where
  radius : ℝ
  gap : ℝ
  radius_pos : 0 < radius
  gap_pos : 0 < gap
  room : radius + 30 * gap < b.innerRadius
  source : SimplicialComplex ℝ E
  fixed : SimplicialComplex ℝ E
  region : SimplicialComplex ℝ E
  finite_faces : source.faces.Finite
  space : source.space = K.space
  refines : DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.simplicialRefines source K
  dimension : ∀ s ∈ source.faces, s.card ≤ d + 1
  fixed_faces : fixed.faces ⊆ source.faces
  fixed_space : fixed.space = L.space
  fixed_refines : DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.simplicialRefines fixed L
  region_faces : region.faces ⊆ source.faces
  expansions : ∀ A C, DifferentialGeometry.Topology.SimplicialComplex.Expansion.FiniteSimplexExpansionIn K A C → DifferentialGeometry.Topology.SimplicialComplex.Expansion.FiniteSimplexExpansionIn source A C
  error : ℝ
  error_pos : 0 < error
  error_le : error ≤ gap
  extension : C(source.space, EuclideanSpace ℝ (Fin n))
  extension_exact : ∀ x : source.space, x.val ∈ region.space →
    extension x = b.chart (g ⟨x.val, space ▸ x.property⟩)
  old_source : ∀ x : source.space, x.val ∈ region.space →
    g ⟨x.val, space ▸ x.property⟩ ∈ b.chart.source
  approximation : RelativeGeneralPositionApproximation source (region ⊓ fixed) b.obstacle extension d p error
  map : C(source.space, M)
  map_fixed : ∀ x : source.space, x.val ∈ L.space → map x = g ⟨x.val, space ▸ x.property⟩
  map_near : ∀ x, dist (map x) (g ⟨x.val, space ▸ x.property⟩) < ε
  map_source : ∀ x : source.space, x.val ∈ region.space → map x ∈ b.chart.source
  core : Set source.space
  core_closed : IsClosed core
  core_region : core ⊆ interior (Subtype.val ⁻¹' region.space)
  old_core : ∀ x : source.space,
    g ⟨x.val, space ▸ x.property⟩ ∈ b.chart.symm '' closedBall b.center (radius + 20 * gap) →
      x ∈ interior core
  exact_core : ∀ x ∈ core, b.chart (map x) = approximation.approximation x
  new_core : ∀ x : source.space,
    map x ∈ (correctedAffineChart b.chart approximation.correction).symm ''
      closedBall b.center (radius + 18 * gap) → x ∈ interior core
  active_core : ∀ x : source.space, x.val ∈ Z → x ∈ interior core
  active_raw : ∀ x : source.space, x.val ∈ Z →
    approximation.rawMap x ∈ closedBall b.center (radius + 2 * gap)

theorem exists_local_obstacle_chart_setup
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hLK : L.faces ⊆ K.faces)
    (hd : ∀ s ∈ K.faces, s.card ≤ d + 1) (hpd : p ≤ d)
    (g : C(K.space, M)) {X : Set M} (b : AdaptedPiecewiseLinearChart K L g X n p)
    (Z : Set E) (hZ : IsCompact Z)
    (hZcore : ∀ x : K.space, x.val ∈ Z → g x ∈ b.toBufferedChart.core)
    {ε : ℝ} (hε : 0 < ε) : Nonempty (LocalObstacleChartSetup K L g b Z d ε) := by
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp (PiecewiseLinear.Approximation.isCompact_space_of_finite_faces K hK)
  let S : Set K.space := Subtype.val ⁻¹' Z
  have hS : IsCompact S := (hZ.isClosed.preimage continuous_subtype_val).isCompact
  have himage : IsCompact (b.chart '' (g '' S)) :=
    (hS.image g.continuous).image_of_continuousOn
      (b.chart.continuousOn.mono (by rintro _ ⟨x, hx, rfl⟩; exact (hZcore x hx).1))
  obtain ⟨r, ⟨hr, hri⟩, hrZ⟩ := exists_pos_lt_subset_ball b.inner_pos himage.isClosed
    (by rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact (hZcore x hx).2)
  let t := (b.innerRadius - r) / 100
  have ht : 0 < t := by dsimp [t]; linarith
  have hroom : r + 30 * t < b.innerRadius := by dsimp [t]; linarith
  have hball (k : ℝ) (hk : k ≤ 30) : closedBall b.center (r + k * t) ⊆ b.chart.target := by
    apply (closedBall_subset_closedBall ?_).trans b.outer_subset
    have := mul_le_mul_of_nonneg_right hk ht.le
    linarith [b.radii_lt]
  obtain ⟨A, U, hA, hAK, hU, hAU, hAmem, hUmem⟩ :=
    exists_chart_source_neighborhood K hK g b.chart b.center
      (show r + 20 * t < r + 21 * t by linarith) (hball 21 (by norm_num))
  obtain ⟨δ, hδ, hcontrol⟩ := exists_chart_preimage_tolerance g b.chart b.center
    (show r + 19 * t < r + 20 * t by linarith) (hball 20 (by norm_num))
    (A := Subtype.val ⁻¹' A) (fun x hx => (hAmem x).mpr hx)
  have hUcore (x : K.space) (hx : x.val ∈ U) : g x ∈ b.toBufferedChart.core :=
    ⟨((hUmem x).mp hx).1,
      ball_subset_ball (by linarith : r + 21 * t ≤ b.innerRadius) ((hUmem x).mp hx).2⟩
  obtain ⟨P, J, D, hP, hspace, href, hdim, hJ, hJP, hJs, hJL,
    hD, hDP, hDU, hAD, hAint, hexp, η, hη, hηR, fext, hfext, a,
    G, B, hB, hAB, hBD, hout, hfix, hnear, hsource, hcore⟩ :=
    exists_local_obstacle_preparation K L hK hLK hd b.obstacle b.obstacle_finite
      b.obstacle_dimension hpd b.chart g b.center
      (show r + 21 * t < r + 22 * t by linarith) (hball 22 (by norm_num))
      (lt_min hε hδ) hA hAK hU hAU
      (fun x hx => ((hUmem x).mp hx).1)
      (fun x hx => ball_subset_closedBall ((hUmem x).mp hx).2)
      (fun s hs => by
        obtain ⟨F, hF⟩ := b.fixed_affine s hs
        exact ⟨F, fun x hx hxU => hF x hx (hUcore x hxU)⟩)
      (fun x hx y hy he => b.fixed_injective ⟨hx.1, hUcore x hx.2⟩
        ⟨hy.1, hUcore y hy.2⟩ he)
  let κ : P.space ≃ₜ K.space := Homeomorph.setCongr hspace
  have hηt : η ≤ t := by linarith
  have hentry (x : P.space)
      (hx : g (κ x) ∈ b.chart.symm '' closedBall b.center (r + 20 * t)) :
      x ∈ interior B := hAB ((hAmem (κ x)).mpr hx)
  have hactive (x : P.space) (hx : x.val ∈ Z) : x ∈ interior B := by
    apply hentry
    refine ⟨b.chart (g (κ x)), ?_, b.chart.left_inv (hZcore (κ x) hx).1⟩
    exact closedBall_subset_closedBall (by linarith : r ≤ r + 20 * t)
      (ball_subset_closedBall (hrZ ⟨g (κ x), ⟨κ x, hx, rfl⟩, rfl⟩))
  have hnew (x : P.space)
      (hx : G x ∈ (correctedAffineChart b.chart a.correction).symm ''
        closedBall b.center (r + 18 * t)) : x ∈ interior B := by
    let Gback : C(K.space, M) := G.comp ⟨κ.symm, κ.symm.continuous⟩
    have hn : ∀ y, dist (Gback y) (g y) < δ := by
      intro y
      have hy := (hnear (κ.symm y)).trans_le (min_le_right ε δ)
      change dist (G (κ.symm y)) (g (κ (κ.symm y))) < δ at hy
      change dist (G (κ.symm y)) (g y) < δ
      simpa only [κ.apply_symm_apply] using hy
    have hxold : Gback (κ x) ∈ b.chart.symm '' closedBall b.center (r + 19 * t) := by
      obtain ⟨y, hy, he⟩ := hx
      refine ⟨a.correction y, ?_, ?_⟩
      · apply mem_closedBall.mpr
        have hc : dist (a.correction y) y < η := by
          simpa only [dist_eq_norm] using a.correction_near y
        have hy' := mem_closedBall.mp hy
        have htri := dist_triangle (a.correction y) y b.center
        linarith
      · change b.chart.symm (a.correction y) = G (κ.symm (κ x))
        rw [κ.symm_apply_apply]
        exact he
    exact hAB (hcontrol Gback hn hxold)
  refine ⟨{
    radius := r, gap := t, radius_pos := hr, gap_pos := ht, room := hroom
    source := P, fixed := J, region := D, finite_faces := hP, space := hspace
    refines := href, dimension := hdim, fixed_faces := hJP, fixed_space := hJs
    fixed_refines := hJL, region_faces := hDP, expansions := hexp
    error := η, error_pos := hη, error_le := hηt, extension := fext
    extension_exact := hfext
    old_source := fun x hx => ((hUmem (κ x)).mp (hDU hx)).1
    approximation := a, map := G, map_fixed := hfix
    map_near := fun x => (hnear x).trans_le (min_le_left ε δ)
    map_source := hsource, core := B, core_closed := hB, core_region := hBD
    old_core := hentry, exact_core := hcore, new_core := hnew, active_core := hactive
    active_raw := ?_
  }⟩
  intro x hx
  have hxD : x.val ∈ D.space :=
    show x ∈ Subtype.val ⁻¹' D.space from interior_subset (hBD (interior_subset (hactive x hx)))
  have hdist := a.original_dist_rawMap_lt x
  rw [hfext x hxD] at hdist
  have hz : dist (b.chart (g (κ x))) b.center < r :=
    hrZ ⟨g (κ x), ⟨κ x, hx, rfl⟩, rfl⟩
  have htri := dist_triangle (a.rawMap x) (b.chart (g (κ x))) b.center
  have hdist' : dist (a.rawMap x) (b.chart (g (κ x))) < 2 * η := by
    rw [dist_comm]
    exact hdist
  apply mem_closedBall.mpr
  linarith

end

namespace LocalObstacleChartSetup

variable {X : Set M} {b : AdaptedPiecewiseLinearChart K L g X n p} {Z : Set E} {ε : ℝ}
  (S : LocalObstacleChartSetup K L g b Z d ε)

def correctedChart : BufferedChart M n :=
  b.toBufferedChart.corrected S.approximation.correction
    (show 0 < S.radius + 15 * S.gap by linarith [S.radius_pos, S.gap_pos])
    (show S.radius + 15 * S.gap < S.radius + 18 * S.gap by linarith [S.gap_pos])
    S.approximation.correction_near
    (show S.radius + 18 * S.gap + S.error ≤ b.outerRadius by
      linarith [S.room, S.error_le, S.gap_pos, b.radii_lt])

omit [FiniteDimensional ℝ E] in
theorem correctedChart_core_subset : S.correctedChart.core ⊆ b.toBufferedChart.core :=
  b.toBufferedChart.corrected_core_subset S.approximation.correction _ _ _ _
    (by linarith [S.room, S.error_le, S.gap_pos])

omit [FiniteDimensional ℝ E] in
theorem correctedChart_obstacle_contains :
    S.correctedChart.chart '' (X ∩ S.correctedChart.core) ⊆
      S.approximation.rawObstacleComplex.space := by
  rw [S.approximation.rawObstacleComplex_space]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨b.chart x, b.obstacle_contains
    ⟨x, ⟨hx.1, S.correctedChart_core_subset hx.2⟩, rfl⟩, rfl⟩

variable (m : ObstaclePullbackModel S.approximation)

def pullbackFixed : SimplicialComplex ℝ E := DifferentialGeometry.Topology.SimplicialComplex.Refinement.complexRestriction m.source S.fixed

def pullbackRegion : SimplicialComplex ℝ E := DifferentialGeometry.Topology.SimplicialComplex.Refinement.complexRestriction m.source S.region

def pullbackMap : C(m.source.space, M) :=
  S.map.comp ⟨Homeomorph.setCongr m.space, (Homeomorph.setCongr m.space).continuous⟩

omit [FiniteDimensional ℝ E] in
theorem pullbackFixed_faces : (S.pullbackFixed m).faces ⊆ m.source.faces :=
  DifferentialGeometry.Topology.SimplicialComplex.Refinement.complexRestriction_faces_subset _ _

omit [FiniteDimensional ℝ E] in
theorem pullbackRegion_faces : (S.pullbackRegion m).faces ⊆ m.source.faces :=
  DifferentialGeometry.Topology.SimplicialComplex.Refinement.complexRestriction_faces_subset _ _

omit [FiniteDimensional ℝ E] in
theorem pullbackFixed_space : (S.pullbackFixed m).space = L.space :=
  (DifferentialGeometry.Topology.SimplicialComplex.Refinement.complexRestriction_space_of_refines m.source S.source S.fixed m.refines m.space
    S.fixed_faces).trans S.fixed_space

omit [FiniteDimensional ℝ E] in
theorem pullbackRegion_space : (S.pullbackRegion m).space = S.region.space :=
  DifferentialGeometry.Topology.SimplicialComplex.Refinement.complexRestriction_space_of_refines m.source S.source S.region m.refines m.space S.region_faces

omit [FiniteDimensional ℝ E] in
theorem pullbackMap_fixed (x : m.source.space) (hx : x.val ∈ L.space) :
    S.pullbackMap m x = g ⟨x.val, (m.space.trans S.space) ▸ x.property⟩ :=
  S.map_fixed ⟨x.val, m.space ▸ x.property⟩ hx

omit [FiniteDimensional ℝ E] in
theorem pullbackMap_near (x : m.source.space) :
    dist (S.pullbackMap m x) (g ⟨x.val, (m.space.trans S.space) ▸ x.property⟩) < ε :=
  S.map_near ⟨x.val, m.space ▸ x.property⟩

omit [FiniteDimensional ℝ E] in
theorem pullbackMap_injOn_fixed (hinj : InjOn g (Subtype.val ⁻¹' L.space)) :
    InjOn (S.pullbackMap m) (Subtype.val ⁻¹' (S.pullbackFixed m).space) := by
  intro x hx y hy he
  have hxL := (S.pullbackFixed_space m).subset hx
  have hyL := (S.pullbackFixed_space m).subset hy
  rw [S.pullbackMap_fixed m x hxL, S.pullbackMap_fixed m y hyL] at he
  exact Subtype.ext (congrArg (fun z : K.space => z.val) (hinj hxL hyL he))

omit [FiniteDimensional ℝ E] in
theorem pullbackMap_hasAdaptedPiecewiseLinearCharts (h : hasAdaptedPiecewiseLinearCharts K L g X n p) :
    hasAdaptedPiecewiseLinearCharts m.source (S.pullbackFixed m) (S.pullbackMap m) X n p := by
  let gR : C(m.source.space, M) := g.comp
    ⟨Homeomorph.setCongr (m.space.trans S.space),
      (Homeomorph.setCongr (m.space.trans S.space)).continuous⟩
  have hR := h.refine m.source (S.pullbackFixed m) (m.space.trans S.space)
    ((DifferentialGeometry.Topology.SimplicialComplex.Refinement.complexRestriction_refines_right m.source S.fixed).trans S.fixed_refines)
    (S.pullbackFixed_space m).subset gR (fun _ => rfl)
  exact hR.withMap (S.pullbackMap m) (fun x hx =>
    S.pullbackMap_fixed m x ((S.pullbackFixed_space m).subset hx))

omit [FiniteDimensional ℝ E] in
theorem active_subset_region (hZ : Z ⊆ m.source.space) : Z ⊆ (S.pullbackRegion m).space := by
  intro x hx
  rw [S.pullbackRegion_space m]
  let x' : S.source.space := ⟨x, m.space.subset (hZ hx)⟩
  exact show x' ∈ Subtype.val ⁻¹' S.region.space from
    interior_subset (S.core_region (interior_subset (S.active_core x' hx)))

omit [FiniteDimensional ℝ E] in
theorem active_total_raw (hZ : Z ⊆ m.source.space) :
    S.approximation.totalRawMap '' Z ⊆ closedBall b.center (S.radius + 2 * S.gap) := by
  rintro _ ⟨x, hx, rfl⟩
  let x' : S.source.space := ⟨x, m.space.subset (hZ hx)⟩
  rw [show S.approximation.totalRawMap x = S.approximation.rawMap x' from
    S.approximation.totalRawMap_subtype x']
  exact S.active_raw x' hx

omit [FiniteDimensional ℝ E] in
theorem total_affine : ∀ s ∈ m.source.faces,
    ∃ A : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      EqOn S.approximation.totalRawMap A (convexHull ℝ (s : Set E)) := by
  intro s hs
  obtain ⟨A, hA, -⟩ := m.affine s hs
  refine ⟨A, fun x hx => ?_⟩
  let x' : S.source.space := ⟨x, m.space.subset (m.source.convexHull_subset_space hs hx)⟩
  exact (S.approximation.totalRawMap_subtype x').trans (hA x' hx)

omit [FiniteDimensional ℝ E] in
theorem total_injective : ∀ s ∈ m.source.faces,
    InjOn S.approximation.totalRawMap (convexHull ℝ (s : Set E)) := by
  intro s hs
  obtain ⟨A, hA, hinj⟩ := m.affine s hs
  intro x hx y hy he
  apply hinj hx hy
  let x' : S.source.space := ⟨x, m.space.subset (m.source.convexHull_subset_space hs hx)⟩
  let y' : S.source.space := ⟨y, m.space.subset (m.source.convexHull_subset_space hs hy)⟩
  exact (hA x' hx).symm.trans ((S.approximation.totalRawMap_subtype x').symm.trans
    (he.trans ((S.approximation.totalRawMap_subtype y').trans (hA y' hy))))

omit [FiniteDimensional ℝ E] in
theorem total_oscillation : ∀ s ∈ m.source.faces,
    ∀ x ∈ convexHull ℝ (s : Set E), ∀ y ∈ convexHull ℝ (s : Set E),
      dist (S.approximation.totalRawMap x) (S.approximation.totalRawMap y) < 5 * S.gap := by
  intro s hs x hx y hy
  let x' : S.source.space := ⟨x, m.space.subset (m.source.convexHull_subset_space hs hx)⟩
  let y' : S.source.space := ⟨y, m.space.subset (m.source.convexHull_subset_space hs hy)⟩
  rw [show S.approximation.totalRawMap x = S.approximation.rawMap x' from
    S.approximation.totalRawMap_subtype x',
    show S.approximation.totalRawMap y = S.approximation.rawMap y' from
    S.approximation.totalRawMap_subtype y']
  exact (m.raw_oscillation hs x' y' hx hy).trans_le (by linarith [S.error_le])

omit [FiniteDimensional ℝ E] in
theorem pullback_fixed_coordinates (x : m.source.space)
    (hxL : x.val ∈ (S.pullbackFixed m).space) (hxD : x.val ∈ (S.pullbackRegion m).space) :
    S.pullbackMap m x ∈ S.correctedChart.chart.source ∧
      S.correctedChart.chart (S.pullbackMap m x) = S.approximation.totalRawMap x.val := by
  let x' : S.source.space := ⟨x.val, m.space ▸ x.property⟩
  have hxL' : x.val ∈ L.space := (S.pullbackFixed_space m).subset hxL
  have hxD' : x.val ∈ S.region.space := (S.pullbackRegion_space m).subset hxD
  refine ⟨S.map_source x' hxD', ?_⟩
  have hxI : x'.val ∈ (S.region ⊓ S.fixed).space := by
    rw [subcomplex_inf_space S.source S.region S.fixed S.region_faces S.fixed_faces]
    exact ⟨hxD', S.fixed_space.symm.subset hxL'⟩
  exact (S.approximation.correctedChart_eq_rawMap_of_relative b.chart
    (fun y => g ⟨y.val, S.space ▸ y.property⟩) S.map hxI
    (S.map_fixed x' hxL') (S.extension_exact x' hxD')).trans
      (S.approximation.totalRawMap_subtype x').symm

omit [FiniteDimensional ℝ E] in
theorem pullback_small_raw_coordinates (x : m.source.space)
    (hxD : x.val ∈ (S.pullbackRegion m).space)
    (hxraw : S.approximation.totalRawMap x.val ∈ ball b.center (S.radius + 15 * S.gap)) :
    S.pullbackMap m x ∈ S.correctedChart.chart.source ∧
      S.correctedChart.chart (S.pullbackMap m x) = S.approximation.totalRawMap x.val := by
  let x' : S.source.space := ⟨x.val, m.space ▸ x.property⟩
  have hxD' : x.val ∈ S.region.space := (S.pullbackRegion_space m).subset hxD
  have hxraw' : S.approximation.rawMap x' ∈ ball b.center (S.radius + 15 * S.gap) := by
    rwa [← S.approximation.totalRawMap_subtype x']
  have hxcore : x' ∈ S.core := interior_subset (S.old_core x'
    (S.approximation.original_mem_chart_closedBall_of_rawMap_mem_ball b.chart
      (fun y => g ⟨y.val, S.space ▸ y.property⟩) b.center
      (S.old_source x' hxD') (S.extension_exact x' hxD') hxraw'
      (by linarith [S.error_le, S.gap_pos])))
  refine ⟨S.map_source x' hxD', ?_⟩
  exact (S.approximation.correctedChart_eq_rawMap_of_exact b.chart S.map
    (S.exact_core x' hxcore)).trans (S.approximation.totalRawMap_subtype x').symm

omit [FiniteDimensional ℝ E] in
theorem pullback_chart_entry (x : m.source.space)
    (hx : S.pullbackMap m x ∈ S.correctedChart.chart.symm ''
      closedBall b.center (S.radius + 18 * S.gap)) :
    x ∈ interior (Subtype.val ⁻¹' (S.pullbackRegion m).space) ∧
      S.correctedChart.chart (S.pullbackMap m x) = S.approximation.totalRawMap x.val := by
  let e : m.source.space ≃ₜ S.source.space := Homeomorph.setCongr m.space
  have hcore : e x ∈ S.core := interior_subset (S.new_core (e x) hx)
  refine ⟨?_, ?_⟩
  · rw [S.pullbackRegion_space m]
    have hm : x ∈ e ⁻¹' interior (Subtype.val ⁻¹' S.region.space) := S.core_region hcore
    rw [e.preimage_interior] at hm
    exact hm
  · exact (S.approximation.correctedChart_eq_rawMap_of_exact b.chart S.map
      (S.exact_core (e x) hcore)).trans (S.approximation.totalRawMap_subtype (e x)).symm

omit [FiniteDimensional ℝ E] in
theorem pullback_fixed_affine : ∀ s ∈ (S.pullbackFixed m).faces,
    ∃ A : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ x : m.source.space, x.val ∈ convexHull ℝ (s : Set E) →
        S.pullbackMap m x ∈ S.correctedChart.core →
          S.correctedChart.chart (S.pullbackMap m x) = A x.val := by
  apply fixed_affine_of_local_model m.source (S.pullbackFixed m) (S.pullbackRegion m)
    (S.pullbackFixed_faces m) (S.pullbackRegion_faces m) (S.pullbackMap m)
    S.correctedChart S.approximation.totalRawMap
    (fun s hs => S.total_affine m s (S.pullbackRegion_faces m hs))
    (fun x hxL hxD => (S.pullback_fixed_coordinates m x hxL hxD).2)
  intro x _ hx
  apply (S.pullback_chart_entry m x ?_).1
  exact ⟨S.correctedChart.chart (S.pullbackMap m x),
    closedBall_subset_closedBall (by linarith [S.gap_pos] :
      S.radius + 15 * S.gap ≤ S.radius + 18 * S.gap) (ball_subset_closedBall hx.2),
    S.correctedChart.chart.left_inv hx.1⟩

end LocalObstacleChartSetup

end

end DifferentialGeometry.Topology.Engulfing
