module

public import DifferentialGeometry.Topology.Connected.ClosedCover
public import DifferentialGeometry.Topology.PiecewiseLinear.AnnularSideAlternation
public import DifferentialGeometry.Topology.PiecewiseLinear.AnnulusBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.BallStarring
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPath
public import DifferentialGeometry.Topology.PiecewiseLinear.Product
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceCircleBicollar
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Nat.Nth
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Separation.Connected

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem connectedComponentIn_iUnion_sdiff_eq_of_inter_eq
    {X ι : Type*} [TopologicalSpace X] [Finite ι] [Nontrivial ι]
    {P : ι → Set X} {J : Set X} (hclosed : ∀ i, IsClosed (P i))
    (hinter : ∀ i j, i ≠ j → P i ∩ P j = J)
    (hconn : ∀ i, IsPreconnected (P i \ J)) (i : ι) {x : X} (hx : x ∈ P i \ J) :
    connectedComponentIn ((⋃ j, P j) \ J) x = P i \ J := by
  let Q := ⋃ j, ⋃ (_ : j ≠ i), P j
  have hQ : IsClosed Q := isClosed_iUnion_of_finite fun j =>
    isClosed_iUnion_of_finite fun _ => hclosed j
  have hcover : P i ∪ Q = ⋃ j, P j := by
    ext y
    constructor
    · rintro (hy | hy)
      · exact mem_iUnion.mpr ⟨i, hy⟩
      · obtain ⟨j, -, hj⟩ := mem_iUnion₂.mp hy
        exact mem_iUnion.mpr ⟨j, hj⟩
    · intro hy
      obtain ⟨j, hj⟩ := mem_iUnion.mp hy
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr (mem_iUnion₂.mpr ⟨j, hji, hj⟩)
  have hmeet : P i ∩ Q = J := by
    apply Subset.antisymm
    · rintro y ⟨hi, hy⟩
      obtain ⟨j, hji, hj⟩ := mem_iUnion₂.mp hy
      exact (hinter i j hji.symm).subset ⟨hi, hj⟩
    · intro y hy
      obtain ⟨j, hji⟩ := exists_ne i
      have h := (hinter i j hji.symm).symm.subset hy
      exact ⟨h.1, mem_iUnion₂.mpr ⟨j, hji, h.2⟩⟩
  have hdiff : P i \ Q = P i \ J := by
    ext y
    have h := Set.ext_iff.mp hmeet y
    simp only [mem_inter_iff, mem_sdiff] at h ⊢
    tauto
  have h := DifferentialGeometry.Topology.connectedComponentIn_sdiff_inter_eq_sdiff
    (hclosed i) hQ (hdiff.symm ▸ hconn i) (hdiff.symm ▸ hx)
  rwa [hcover, hmeet, hdiff] at h

theorem IsPLHomeomorphOn.centered_bicollar_half_images
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {J W : Set E} {ρ : E × ℝ → E} (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W)
    (hJ : IsPolyhedron J) (hconn : IsConnected J) (hzero : ∀ x ∈ J, ρ (x, 0) = x) :
    let A := ρ '' (J ×ˢ Icc (-1 : ℝ) 0)
    let B := ρ '' (J ×ˢ Icc (0 : ℝ) 1)
    IsPolyhedron A ∧ IsPolyhedron B ∧ A ∪ B = W ∧ A ∩ B = J ∧
      A \ J = ρ '' (J ×ˢ Ico (-1 : ℝ) 0) ∧ B \ J = ρ '' (J ×ˢ Ioc (0 : ℝ) 1) ∧
      IsConnected (A \ J) ∧ IsConnected (B \ J) ∧
      closure (A \ J) = A ∧ closure (B \ J) = B := by
  let A := ρ '' (J ×ˢ Icc (-1 : ℝ) 0)
  let B := ρ '' (J ×ˢ Icc (0 : ℝ) 1)
  have hneg : J ×ˢ Icc (-1 : ℝ) 0 ⊆ J ×ˢ Icc (-1 : ℝ) 1 :=
    fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.trans zero_le_one⟩
  have hpos : J ×ˢ Icc (0 : ℝ) 1 ⊆ J ×ˢ Icc (-1 : ℝ) 1 :=
    fun _ hx => ⟨hx.1, (by norm_num : (-1 : ℝ) ≤ 0).trans hx.2.1, hx.2.2⟩
  have hneg' : J ×ˢ Ico (-1 : ℝ) 0 ⊆ J ×ˢ Icc (-1 : ℝ) 1 :=
    (prod_mono_right Ico_subset_Icc_self).trans hneg
  have hpos' : J ×ˢ Ioc (0 : ℝ) 1 ⊆ J ×ˢ Icc (-1 : ℝ) 1 :=
    (prod_mono_right Ioc_subset_Icc_self).trans hpos
  have hcore : ρ '' (J ×ˢ ({0} : Set ℝ)) = J := by
    ext x
    constructor
    · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      have ht0 : t = 0 := ht
      rw [ht0, hzero y hy]
      exact hy
    · exact fun hx => ⟨(x, 0), ⟨hx, rfl⟩, hzero x hx⟩
  have hcover : A ∪ B = W := by
    dsimp only [A, B]
    rw [← image_union, ← prod_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      hρ.image_eq]
  have hmeet : A ∩ B = J := by
    dsimp only [A, B]
    rw [← hρ.bijOn.injOn.image_inter hneg hpos, ← prod_inter]
    have hI : Icc (-1 : ℝ) 0 ∩ Icc 0 1 = {0} := by
      ext t
      simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
      constructor
      · exact fun h => le_antisymm h.1.2 h.2.1
      · rintro rfl
        norm_num
    rw [hI, hcore]
  have hn : A \ J = ρ '' (J ×ˢ Ico (-1 : ℝ) 0) := by
    nth_rw 1 [← hcore]
    change ρ '' (J ×ˢ Icc (-1 : ℝ) 0) \ ρ '' (J ×ˢ {0}) = _
    rw [← (hρ.bijOn.injOn.mono hneg).image_sdiff_subset (by
      rintro ⟨x, t⟩ ⟨hx, rfl⟩
      exact ⟨hx, by norm_num⟩)]
    congr 1
    ext p
    simp only [mem_sdiff, mem_prod, mem_Icc, mem_singleton_iff, mem_Ico]
    constructor
    · rintro ⟨⟨hp, hlo, hhi⟩, hn⟩
      exact ⟨hp, hlo, lt_of_le_of_ne hhi (fun heq => hn ⟨hp, heq⟩)⟩
    · rintro ⟨hp, hlo, hhi⟩
      exact ⟨⟨hp, hlo, hhi.le⟩, fun h => hhi.ne h.2⟩
  have hp : B \ J = ρ '' (J ×ˢ Ioc (0 : ℝ) 1) := by
    nth_rw 1 [← hcore]
    change ρ '' (J ×ˢ Icc (0 : ℝ) 1) \ ρ '' (J ×ˢ {0}) = _
    rw [← (hρ.bijOn.injOn.mono hpos).image_sdiff_subset (by
      rintro ⟨x, t⟩ ⟨hx, rfl⟩
      exact ⟨hx, by norm_num⟩)]
    congr 1
    ext p
    simp only [mem_sdiff, mem_prod, mem_Icc, mem_singleton_iff, mem_Ioc]
    constructor
    · rintro ⟨⟨hp, hlo, hhi⟩, hn⟩
      exact ⟨hp, lt_of_le_of_ne hlo (fun heq => hn ⟨hp, heq.symm⟩), hhi⟩
    · rintro ⟨hp, hlo, hhi⟩
      exact ⟨⟨hp, hlo.le, hhi⟩, fun h => hlo.ne' h.2⟩
  refine ⟨(hJ.prod isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
    (hρ.isPiecewiseAffineOn.mono_of_isPolyhedron
      (hJ.prod isHPolytope_Icc.isPolyhedron) hneg) (hρ.bijOn.injOn.mono hneg),
    (hJ.prod isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
      (hρ.isPiecewiseAffineOn.mono_of_isPolyhedron
        (hJ.prod isHPolytope_Icc.isPolyhedron) hpos) (hρ.bijOn.injOn.mono hpos),
    hcover, hmeet, hn, hp, ?_, ?_, ?_, ?_⟩
  · rw [hn]
    exact (hconn.prod (isConnected_Ico (by norm_num : (-1 : ℝ) < 0))).image ρ
      (hρ.isPiecewiseAffineOn.continuousOn.mono hneg')
  · rw [hp]
    exact (hconn.prod (isConnected_Ioc (by norm_num : (0 : ℝ) < 1))).image ρ
      (hρ.isPiecewiseAffineOn.continuousOn.mono hpos')
  · rw [hn, ← hρ.image_closure (hJ.isCompact.prod isCompact_Icc) hneg', closure_prod_eq,
      hJ.isClosed.closure_eq, closure_Ico (by norm_num : (-1 : ℝ) ≠ 0)]
  · rw [hp, ← hρ.image_closure (hJ.isCompact.prod isCompact_Icc) hpos', closure_prod_eq,
      hJ.isClosed.closure_eq, closure_Ioc (by norm_num : (0 : ℝ) ≠ 1)]

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLHomeomorphOn.exists_surface_ball_chart_of_mem_open_disk
    {D : Set E} {f : (Fin 3 → ℝ) → E}
    (hf : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D) {x : E}
    (hx : x ∈ D \ f '' stdSimplexBoundary 2) {N : Set E} (hN : N ∈ 𝓝 x) :
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (g : EuclideanSpace ℝ (Fin 2) → E),
      0 < r ∧ ContinuousOn g (Metric.ball c r) ∧ InjOn g (Metric.ball c r) ∧
        MapsTo g (Metric.ball c r) (D ∩ N) ∧ g c = x := by
  obtain ⟨T, hT, hcard, -, -, -⟩ :=
    exists_affineIndependent_openSimplex_subset (E := EuclideanSpace ℝ (Fin 2))
      (n := 1) (by simp) 0 Filter.univ_mem
  have hC : IsPLBall 2 (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isPLBall_convexHull_of_affineIndependent T hT hcard
  obtain ⟨k, hk⟩ := hC
  obtain ⟨z, hz, hzx⟩ : x ∈ f '' Analysis.Convex.openSimplex (stdVertices 1) := by
    rwa [hf.image_openSimplex_stdVertices]
  let g := f ∘ Function.invFunOn k (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
  have hg : IsPLHomeomorphOn g (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) D :=
    hk.symm.trans hf
  have hzc : k z ∈ interior (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [← hk.image_openSimplex_eq_interior]
    exact mem_image_of_mem k hz
  have hgc : g (k z) = x := by
    change f (Function.invFunOn k (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (k z)) = x
    rw [hk.bijOn.invOn_invFunOn.1 (openSimplex_stdVertices_subset_stdSimplex hz), hzx]
  have hgn : g ⁻¹' N ∈ 𝓝 (k z) :=
    (hg.isPiecewiseAffineOn.continuousOn.continuousAt
      (mem_interior_iff_mem_nhds.mp hzc)).preimage_mem_nhds (hgc.symm ▸ hN)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (isOpen_interior.mem_nhds hzc) hgn)
  have hballC := hball.trans (inter_subset_left.trans interior_subset)
  exact ⟨k z, r, g, hr, hg.isPiecewiseAffineOn.continuousOn.mono hballC,
    hg.bijOn.injOn.mono hballC,
    fun y hy => ⟨hg.bijOn.mapsTo (hballC hy), (hball hy).2⟩, hgc⟩

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_surface_ball_chart_of_notMem_boundaryComplex
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) {x : E} (hx : x ∈ K.space)
    (hnot : x ∉ (boundaryComplex 2 K).space) {N : Set E} (hN : N ∈ 𝓝 x) :
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (g : EuclideanSpace ℝ (Fin 2) → E),
      0 < r ∧ ContinuousOn g (Metric.ball c r) ∧ InjOn g (Metric.ball c r) ∧
        MapsTo g (Metric.ball c r) (K.space ∩ N) ∧ g c = x := by
  obtain ⟨D, hD, hDKN, hDn⟩ :=
    hK.exists_isPLBall_subset_of_mem_nhdsWithin hx (mem_nhdsWithin_of_mem_nhds hN)
  have hxD : x ∈ D := mem_of_mem_nhdsWithin hx hDn
  obtain ⟨L, hLfin, hLspace⟩ := hD.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  have hL : IsPLBall 2 L.space := hLspace.symm ▸ hD
  have hxL : x ∈ L.space := hLspace.symm ▸ hxD
  have hnotL : x ∉ (boundaryComplex 2 L).space := by
    intro hb
    exact hnot ((mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin K L hK
      hL.isCombinatorialManifoldWithBoundary
      (hLspace.subset.trans (hDKN.trans inter_subset_left)) hxL
      (hLspace.symm ▸ hDn)).mp hb)
  obtain ⟨f, hf⟩ := hD
  have hxcore : x ∈ D \ f '' stdSimplexBoundary 2 := by
    rw [hf.image_stdSimplexBoundary_eq_boundaryComplex L hLspace]
    exact ⟨hxD, hnotL⟩
  obtain ⟨c, r, g, hr, hgc, hgi, hgm, hgx⟩ :=
    hf.exists_surface_ball_chart_of_mem_open_disk hxcore hN
  exact ⟨c, r, g, hr, hgc, hgi,
    fun y hy => ⟨(hDKN (hgm hy).1).1, (hgm hy).2⟩, hgx⟩

theorem IsPLHomeomorphOn.exists_surface_ball_chart_of_mem_annulus_interior
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {J : Set F} {a b : ℝ} {A : Set E} {f : F × ℝ → E}
    (hf : IsPLHomeomorphOn f (J ×ˢ Icc a b) A) (hJ : IsPLSphere 1 J) (hab : a < b)
    {x : E} (hx : x ∈ A) (hnot : x ∉ f '' (J ×ˢ {a, b}))
    {N : Set E} (hN : N ∈ 𝓝 x) :
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (g : EuclideanSpace ℝ (Fin 2) → E),
      0 < r ∧ ContinuousOn g (Metric.ball c r) ∧ InjOn g (Metric.ball c r) ∧
        MapsTo g (Metric.ball c r) (A ∩ N) ∧ g c = x := by
  classical
  obtain ⟨K, hKfin, hK, -, hKspace, hKbd⟩ := hf.exists_annulus_complex hJ hab
  let _ : Finite K.faces := hKfin.to_subtype
  have hxK : x ∈ K.space := hKspace.symm ▸ hx
  have hnotK : x ∉ (boundaryComplex 2 K).space := by rwa [hKbd]
  simpa only [hKspace] using
    hK.exists_surface_ball_chart_of_notMem_boundaryComplex hxK hnotK hN

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem exists_interior_crossing_circle_pages
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K₀ K₁ : Geometry.SimplicialComplex ℝ E) [Finite K₀.faces] [Finite K₁.faces]
    (hK₀ : IsCombinatorialManifoldWithBoundary 2 K₀)
    (hK₁ : IsCombinatorialManifoldWithBoundary 2 K₁)
    (hor₀ : IsOrientable 2 K₀) (hor₁ : IsOrientable 2 K₁)
    {J U : Set E} (hJ : IsPLSphere 1 J) (hJ₀ : J ⊆ K₀.space) (hJ₁ : J ⊆ K₁.space)
    (hBd₀ : Disjoint J (boundaryComplex 2 K₀).space)
    (hBd₁ : Disjoint J (boundaryComplex 2 K₁).space)
    (hU : IsOpen U) (hJU : J ⊆ U) (htrace : (K₀.space ∩ K₁.space) ∩ U ⊆ J) :
    ∃ (N W₀ W₁ : Set E) (ρ σ : E × ℝ → E) (P : Fin 4 → Set E),
      IsOpen N ∧ J ⊆ N ∧ N ⊆ U ∧
      W₀ ⊆ K₀.space \ (boundaryComplex 2 K₀).space ∧
      W₁ ⊆ K₁.space \ (boundaryComplex 2 K₁).space ∧
      W₀ ∪ W₁ ⊆ U ∧ W₀ ∈ 𝓝ˢ[K₀.space] J ∧ W₁ ∈ 𝓝ˢ[K₁.space] J ∧
      IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W₀ ∧
      IsPLHomeomorphOn σ (J ×ˢ Icc (-1 : ℝ) 1) W₁ ∧
      (∀ x ∈ J, ρ (x, 0) = x) ∧ (∀ x ∈ J, σ (x, 0) = x) ∧
      P 0 = ρ '' (J ×ˢ Icc (-1 : ℝ) 0) ∧ P 2 = ρ '' (J ×ˢ Icc (0 : ℝ) 1) ∧
      P 1 = σ '' (J ×ˢ Icc (-1 : ℝ) 0) ∧ P 3 = σ '' (J ×ˢ Icc (0 : ℝ) 1) ∧
      P 0 ∪ P 2 = W₀ ∧ P 1 ∪ P 3 = W₁ ∧
      N ∩ K₀.space = N ∩ (P 0 ∪ P 2) ∧ N ∩ K₁.space = N ∩ (P 1 ∪ P 3) ∧
      (⋃ i, P i) = W₀ ∪ W₁ ∧
      (∀ i, IsPolyhedron (P i) ∧ IsConnected (P i \ J) ∧ closure (P i \ J) = P i) ∧
      (∀ i j, i ≠ j → P i ∩ P j = J) ∧
      (∀ i, ∀ x ∈ P i \ J, connectedComponentIn ((W₀ ∪ W₁) \ J) x = P i \ J) ∧
      Function.Injective (fun i => P i \ J) := by
  have hUneigh : U ∈ 𝓝ˢ J := mem_nhdsSet_iff_forall.mpr fun x hx => hU.mem_nhds (hJU hx)
  obtain ⟨W₀, ρ, -, hW₀int, hW₀U, hN₀, hρ, hρ₀⟩ :=
    hK₀.exists_bicollar_of_isPLSphere_one K₀ hor₀ hJ hJ₀ hBd₀
      (Filter.mem_inf_of_left hUneigh)
  obtain ⟨W₁, σ, -, hW₁int, hW₁U, hN₁, hσ, hσ₀⟩ :=
    hK₁.exists_bicollar_of_isPLSphere_one K₁ hor₁ hJ hJ₁ hBd₁
      (Filter.mem_inf_of_left hUneigh)
  have hW₀K := hW₀int.trans sdiff_subset
  have hW₁K := hW₁int.trans sdiff_subset
  let A := ρ '' (J ×ˢ Icc (-1 : ℝ) 0)
  let B := σ '' (J ×ˢ Icc (-1 : ℝ) 0)
  let C := ρ '' (J ×ˢ Icc (0 : ℝ) 1)
  let D := σ '' (J ×ˢ Icc (0 : ℝ) 1)
  obtain ⟨hA, hC, hAC, hACJ, -, -, hcA, hcC, hclA, hclC⟩ :=
    hρ.centered_bicollar_half_images hJ.isPolyhedron hJ.isConnected hρ₀
  obtain ⟨hB, hD, hBD, hBDJ, -, -, hcB, hcD, hclB, hclD⟩ :=
    hσ.centered_bicollar_half_images hJ.isPolyhedron hJ.isConnected hσ₀
  change A ∪ C = W₀ at hAC
  change B ∪ D = W₁ at hBD
  change A ∩ C = J at hACJ
  change B ∩ D = J at hBDJ
  have hAW : A ⊆ W₀ := hAC ▸ subset_union_left
  have hCW : C ⊆ W₀ := hAC ▸ subset_union_right
  have hBW : B ⊆ W₁ := hBD ▸ subset_union_left
  have hDW : D ⊆ W₁ := hBD ▸ subset_union_right
  have hJA : J ⊆ A := hACJ.symm.subset.trans inter_subset_left
  have hJC : J ⊆ C := hACJ.symm.subset.trans inter_subset_right
  have hJB : J ⊆ B := hBDJ.symm.subset.trans inter_subset_left
  have hJD : J ⊆ D := hBDJ.symm.subset.trans inter_subset_right
  have hcross {L R : Set E} (hL : L ⊆ W₀) (hR : R ⊆ W₁)
      (hJL : J ⊆ L) (hJR : J ⊆ R) : L ∩ R = J := by
    apply Subset.antisymm
    · exact fun _ hx => htrace ⟨⟨hW₀K (hL hx.1), hW₁K (hR hx.2)⟩, hW₀U (hL hx.1)⟩
    · exact fun _ hx => ⟨hJL hx, hJR hx⟩
  have hAB := hcross hAW hBW hJA hJB
  have hAD := hcross hAW hDW hJA hJD
  have hCB := hcross hCW hBW hJC hJB
  have hCD := hcross hCW hDW hJC hJD
  let P : Fin 4 → Set E := ![A, B, C, D]
  have hpages : ∀ i, IsPolyhedron (P i) ∧ IsConnected (P i \ J) ∧
      closure (P i \ J) = P i := by
    intro i
    fin_cases i
    · exact ⟨hA, hcA, hclA⟩
    · exact ⟨hB, hcB, hclB⟩
    · exact ⟨hC, hcC, hclC⟩
    · exact ⟨hD, hcD, hclD⟩
  have hpair : ∀ i j, i ≠ j → P i ∩ P j = J := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    · exact hAB
    · exact hACJ
    · exact hAD
    · exact (inter_comm _ _).trans hAB
    · exact (inter_comm _ _).trans hCB
    · exact hBDJ
    · exact (inter_comm _ _).trans hACJ
    · exact hCB
    · exact hCD
    · exact (inter_comm _ _).trans hAD
    · exact (inter_comm _ _).trans hBDJ
    · exact (inter_comm _ _).trans hCD
  have hcover : (⋃ i, P i) = W₀ ∪ W₁ := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      fin_cases i
      · exact Or.inl (hAW hi)
      · exact Or.inr (hBW hi)
      · exact Or.inl (hCW hi)
      · exact Or.inr (hDW hi)
    · intro x hx
      rcases hx with hx | hx
      · rcases hAC.symm.subset hx with hx | hx
        · exact mem_iUnion.mpr ⟨0, hx⟩
        · exact mem_iUnion.mpr ⟨2, hx⟩
      · rcases hBD.symm.subset hx with hx | hx
        · exact mem_iUnion.mpr ⟨1, hx⟩
        · exact mem_iUnion.mpr ⟨3, hx⟩
  obtain ⟨O₀, hO₀, hJO₀, hO₀W⟩ := mem_nhdsSetWithin.mp hN₀
  obtain ⟨O₁, hO₁, hJO₁, hO₁W⟩ := mem_nhdsSetWithin.mp hN₁
  let N := (U ∩ O₀) ∩ O₁
  have hN : IsOpen N := (hU.inter hO₀).inter hO₁
  have hJN : J ⊆ N := fun x hx => ⟨⟨hJU hx, hJO₀ hx⟩, hJO₁ hx⟩
  have hNK₀ : N ∩ K₀.space = N ∩ (P 0 ∪ P 2) := by
    change N ∩ K₀.space = N ∩ (A ∪ C)
    rw [hAC]
    exact Subset.antisymm (fun _ hx => ⟨hx.1, hO₀W ⟨hx.1.1.2, hx.2⟩⟩)
      (fun _ hx => ⟨hx.1, hW₀K hx.2⟩)
  have hNK₁ : N ∩ K₁.space = N ∩ (P 1 ∪ P 3) := by
    change N ∩ K₁.space = N ∩ (B ∪ D)
    rw [hBD]
    exact Subset.antisymm (fun _ hx => ⟨hx.1, hO₁W ⟨hx.1.2, hx.2⟩⟩)
      (fun _ hx => ⟨hx.1, hW₁K hx.2⟩)
  refine ⟨N, W₀, W₁, ρ, σ, P, hN, hJN, fun _ hx => hx.1.1, hW₀int, hW₁int,
    union_subset hW₀U hW₁U, hN₀, hN₁, hρ, hσ, hρ₀, hσ₀,
    rfl, rfl, rfl, rfl, hAC, hBD, hNK₀, hNK₁, hcover, hpages, hpair, ?_, ?_⟩
  · intro i x hx
    rw [← hcover]
    exact connectedComponentIn_iUnion_sdiff_eq_of_inter_eq (fun i => (hpages i).1.isClosed)
      hpair (fun i => (hpages i).2.1.isPreconnected) i hx
  · intro i j hij
    by_contra hne
    obtain ⟨x, hxi⟩ := (hpages i).2.1.nonempty
    change P i \ J = P j \ J at hij
    have hxj := hij ▸ hxi
    exact hxi.2 ((hpair i j hne).subset ⟨hxi.1, hxj.1⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem HasPLCrossingAt.opposite_bicollar_sides_of_local_surface
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S X J W : Set E}
    {ρ : E × ℝ → E} {x : E} (hcross : HasPLCrossingAt S (frontier X) x)
    (hball : ∀ N ∈ 𝓝 x, ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → E), 0 < r ∧ ContinuousOn g (Metric.ball c r) ∧
        InjOn g (Metric.ball c r) ∧ MapsTo g (Metric.ball c r) (S ∩ N) ∧ g c = x)
    (hJ : IsPreconnected J) (hxJ : x ∈ J)
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W)
    (hρ₀ : ∀ y ∈ J, ρ (y, 0) = y) (hW : W ∈ 𝓝[S] x)
    (htrace : W ∩ frontier X = J) (hX : IsClosed X) (hreg : closure (interior X) = X) :
    (ρ '' (J ×ˢ Ico (-1 : ℝ) 0) ⊆ interior X ∧
      ρ '' (J ×ˢ Ioc (0 : ℝ) 1) ⊆ Xᶜ) ∨
    (ρ '' (J ×ˢ Ico (-1 : ℝ) 0) ⊆ Xᶜ ∧
      ρ '' (J ×ˢ Ioc (0 : ℝ) 1) ⊆ interior X) := by
  have hneg : J ×ˢ Ico (-1 : ℝ) 0 ⊆ J ×ˢ Icc (-1 : ℝ) 1 :=
    fun _ hy => ⟨hy.1, hy.2.1, hy.2.2.le.trans zero_le_one⟩
  have hpos : J ×ˢ Ioc (0 : ℝ) 1 ⊆ J ×ˢ Icc (-1 : ℝ) 1 :=
    fun _ hy => ⟨hy.1, (by norm_num : (-1 : ℝ) ≤ 0).trans hy.2.1.le, hy.2.2⟩
  have hnegc : IsPreconnected (ρ '' (J ×ˢ Ico (-1 : ℝ) 0)) :=
    (hJ.prod (convex_Ico (-1 : ℝ) 0).isPreconnected).image ρ
      (hρ.isPiecewiseAffineOn.continuousOn.mono hneg)
  have hposc : IsPreconnected (ρ '' (J ×ˢ Ioc (0 : ℝ) 1)) :=
    (hJ.prod (convex_Ioc (0 : ℝ) 1).isPreconnected).image ρ
      (hρ.isPiecewiseAffineOn.continuousOn.mono hpos)
  have hdis (I : Set ℝ) (hI : I ⊆ Icc (-1 : ℝ) 1) (hzero : 0 ∉ I) :
      Disjoint (ρ '' (J ×ˢ I)) (frontier X) := by
    refine disjoint_left.mpr ?_
    rintro z ⟨y, hy, rfl⟩ hz
    have hyJ := htrace.subset ⟨hρ.bijOn.mapsTo ⟨hy.1, hI hy.2⟩, hz⟩
    have heq := hρ.bijOn.injOn ⟨hy.1, hI hy.2⟩
      ⟨hyJ, by norm_num⟩ (hρ₀ _ hyJ).symm
    have ht : y.2 = 0 := congrArg Prod.snd heq
    exact hzero (ht ▸ hy.2)
  have hdneg := hdis (Ico (-1 : ℝ) 0)
    (fun _ hy => ⟨hy.1, hy.2.le.trans zero_le_one⟩) (by simp)
  have hdpos := hdis (Ioc (0 : ℝ) 1)
    (fun _ hy => ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hy.1.le, hy.2⟩) (by simp)
  have hxfront := (htrace.symm.subset hxJ).2
  have hxreg : x ∈ closure (interior X) := hreg.symm ▸ hX.frontier_subset hxfront
  obtain ⟨V₀, -, -, -, hin⟩ := hcross.exists_connected_inside_slice hball hX hxreg
  let Y := (interior X)ᶜ
  have hY : IsClosed Y := isOpen_interior.isClosed_compl
  have hYi : interior Y = Xᶜ := by
    change interior (interior X)ᶜ = Xᶜ
    rw [interior_compl, hreg]
  have hYf : frontier Y = frontier X := by
    change frontier (interior X)ᶜ = frontier X
    rw [frontier_compl, frontier, hreg, interior_interior, frontier, hX.closure_eq]
  have hxY : x ∈ closure (interior Y) := by
    rw [hYi, closure_compl]
    exact hxfront.2
  obtain ⟨V₁, -, -, -, hout⟩ :=
    (hYf.symm ▸ hcross).exists_connected_inside_slice hball hY hxY
  have hout' : x ∈ closure (S \ X) := by
    simpa only [hYi, Set.sdiff_eq] using (closure_mono inter_subset_left hout)
  obtain ⟨V, hV, hVW⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hW
  apply DifferentialGeometry.Topology.opposite_sides_of_local_two_set_cover
    hX hnegc hposc hdneg hdpos (closure_mono inter_subset_left hin) hout' hV
  intro y hy
  obtain ⟨z, hz, rfl⟩ := hρ.bijOn.surjOn (hVW hy)
  rcases lt_trichotomy z.2 0 with ht | ht | ht
  · exact Or.inl (Or.inl ⟨z, ⟨hz.1, hz.2.1, ht⟩, rfl⟩)
  · apply Or.inr
    have heq : ρ z = z.1 := by
      have hz0 : z = (z.1, (0 : ℝ)) := Prod.ext rfl ht
      rw [hz0, hρ₀ z.1 hz.1]
    exact heq.symm ▸ (htrace.symm.subset hz.1).2
  · exact Or.inl (Or.inr ⟨z, ⟨hz.1, ht, hz.2.2⟩, rfl⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem page_side_identities {X : Type*} [TopologicalSpace X]
    {A B J W C : Set X} (hC : IsClosed C) (hcover : A ∪ B = W)
    (hinter : A ∩ B = J) (hJC : J ⊆ frontier C)
    (hin : A \ J ⊆ interior C) (hout : B \ J ⊆ Cᶜ) :
    A = W ∩ C ∧ B = W \ interior C ∧
      A \ J = W ∩ interior C ∧ B \ J = W ∩ Cᶜ := by
  have hJA : J ⊆ A := hinter.symm.subset.trans inter_subset_left
  have hJB : J ⊆ B := hinter.symm.subset.trans inter_subset_right
  have hW (x : X) : x ∈ W ↔ x ∈ A ∨ x ∈ B := by rw [← hcover]; rfl
  have hJin {x : X} (hx : x ∈ J) : x ∈ C := hC.frontier_subset (hJC hx)
  have hJout {x : X} (hx : x ∈ J) : x ∉ interior C := (hJC hx).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      exact ⟨(hW x).mpr (Or.inl hx), by
        by_cases hj : x ∈ J
        · exact hJin hj
        · exact interior_subset (hin ⟨hx, hj⟩)⟩
    · rintro ⟨hw, hc⟩
      rcases (hW x).mp hw with ha | hb
      · exact ha
      · by_cases hj : x ∈ J
        · exact hJA hj
        · exact (hout ⟨hb, hj⟩ hc).elim
  · ext x
    constructor
    · intro hx
      refine ⟨(hW x).mpr (Or.inr hx), ?_⟩
      by_cases hj : x ∈ J
      · exact hJout hj
      · exact fun hi => hout ⟨hx, hj⟩ (interior_subset hi)
    · rintro ⟨hw, hc⟩
      rcases (hW x).mp hw with ha | hb
      · by_cases hj : x ∈ J
        · exact hJB hj
        · exact (hc (hin ⟨ha, hj⟩)).elim
      · exact hb
  · ext x
    constructor
    · intro hx
      exact ⟨(hW x).mpr (Or.inl hx.1), hin hx⟩
    · rintro ⟨hw, hi⟩
      have hj : x ∉ J := fun hx => hJout hx hi
      refine ⟨?_, hj⟩
      rcases (hW x).mp hw with ha | hb
      · exact ha
      · exact (hout ⟨hb, hj⟩ (interior_subset hi)).elim
  · ext x
    constructor
    · intro hx
      exact ⟨(hW x).mpr (Or.inr hx.1), hout hx⟩
    · rintro ⟨hw, ho⟩
      have hj : x ∉ J := fun hx => ho (hJin hx)
      refine ⟨?_, hj⟩
      rcases (hW x).mp hw with ha | hb
      · exact (ho (interior_subset (hin ⟨ha, hj⟩))).elim
      · exact hb

open Classical in
theorem exists_interior_crossing_circle_side_pages
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K₀ K₁ : Geometry.SimplicialComplex ℝ E) [Finite K₀.faces] [Finite K₁.faces]
    (hK₀ : IsCombinatorialManifoldWithBoundary 2 K₀)
    (hK₁ : IsCombinatorialManifoldWithBoundary 2 K₁)
    (hor₀ : IsOrientable 2 K₀) (hor₁ : IsOrientable 2 K₁)
    {X Y J U : Set E} (hX : IsClosed X) (hY : IsClosed Y)
    (hregX : closure (interior X) = X) (hregY : closure (interior Y) = Y)
    (hfrontX : U ∩ K₀.space = U ∩ frontier X)
    (hfrontY : U ∩ K₁.space = U ∩ frontier Y)
    (hJ : IsPLSphere 1 J) (hJ₀ : J ⊆ K₀.space) (hJ₁ : J ⊆ K₁.space)
    (hBd₀ : Disjoint J (boundaryComplex 2 K₀).space)
    (hBd₁ : Disjoint J (boundaryComplex 2 K₁).space)
    (hU : IsOpen U) (hJU : J ⊆ U) (htrace : (K₀.space ∩ K₁.space) ∩ U ⊆ J)
    (hcross : ∀ x ∈ J, HasPLCrossingAt K₀.space K₁.space x) :
    ∃ (N W₀ W₁ : Set E) (P : Fin 4 → Set E),
      IsOpen N ∧ J ⊆ N ∧ N ⊆ U ∧
      W₀ ⊆ K₀.space \ (boundaryComplex 2 K₀).space ∧
      W₁ ⊆ K₁.space \ (boundaryComplex 2 K₁).space ∧
      W₀ ∪ W₁ ⊆ U ∧ W₀ ∈ 𝓝ˢ[K₀.space] J ∧ W₁ ∈ 𝓝ˢ[K₁.space] J ∧
      P 0 ∪ P 2 = W₀ ∧ P 1 ∪ P 3 = W₁ ∧
      N ∩ K₀.space = N ∩ W₀ ∧ N ∩ K₁.space = N ∩ W₁ ∧
      (⋃ i, P i) = W₀ ∪ W₁ ∧
      (∀ i, IsPolyhedron (P i) ∧ IsConnected (P i \ J) ∧ closure (P i \ J) = P i) ∧
      (∀ i j, i ≠ j → P i ∩ P j = J) ∧
      (∀ i, ∀ x ∈ P i \ J, connectedComponentIn ((W₀ ∪ W₁) \ J) x = P i \ J) ∧
      Function.Injective (fun i => P i \ J) ∧
      P 0 = W₀ ∩ Y ∧ P 2 = W₀ \ interior Y ∧
      P 1 = W₁ ∩ X ∧ P 3 = W₁ \ interior X ∧
      P 0 \ J = W₀ ∩ interior Y ∧ P 2 \ J = W₀ ∩ Yᶜ ∧
      P 1 \ J = W₁ ∩ interior X ∧ P 3 \ J = W₁ ∩ Xᶜ ∧
      N ∩ (P 0 \ J) = N ∩ (K₀.space ∩ interior Y) ∧
      N ∩ (P 2 \ J) = N ∩ (K₀.space ∩ Yᶜ) ∧
      N ∩ (P 1 \ J) = N ∩ (K₁.space ∩ interior X) ∧
      N ∩ (P 3 \ J) = N ∩ (K₁.space ∩ Xᶜ) := by
  obtain ⟨N, W₀, W₁, ρ, σ, P, hN, hJN, hNU, hW₀int, hW₁int, hWU, hN₀, hN₁,
    hρ, hσ, hρ₀, hσ₀, hP₀, hP₂, hP₁, hP₃, hcover₀, hcover₁, hNK₀, hNK₁,
    hcover, hpages, hpair, hcomp, hinj⟩ :=
    exists_interior_crossing_circle_pages K₀ K₁ hK₀ hK₁ hor₀ hor₁ hJ hJ₀ hJ₁
      hBd₀ hBd₁ hU hJU htrace
  have hW₀K := hW₀int.trans sdiff_subset
  have hW₁K := hW₁int.trans sdiff_subset
  have hJX : J ⊆ frontier X := fun _ hy => (hfrontX.subset ⟨hJU hy, hJ₀ hy⟩).2
  have hJY : J ⊆ frontier Y := fun _ hy => (hfrontY.subset ⟨hJU hy, hJ₁ hy⟩).2
  obtain ⟨x, hx⟩ := hJ.nonempty
  have hJW₀ : J ⊆ W₀ := fun y hy => hρ₀ y hy ▸ hρ.bijOn.mapsTo ⟨hy, by norm_num⟩
  have hJW₁ : J ⊆ W₁ := fun y hy => hσ₀ y hy ▸ hσ.bijOn.mapsTo ⟨hy, by norm_num⟩
  have ht₀ : W₀ ∩ frontier Y = J := Subset.antisymm
    (fun _ hy => htrace ⟨⟨hW₀K hy.1,
      (hfrontY.symm.subset ⟨hWU (Or.inl hy.1), hy.2⟩).2⟩, hWU (Or.inl hy.1)⟩)
    (fun _ hy => ⟨hJW₀ hy, hJY hy⟩)
  have ht₁ : W₁ ∩ frontier X = J := Subset.antisymm
    (fun _ hy => htrace ⟨⟨(hfrontX.symm.subset ⟨hWU (Or.inr hy.1), hy.2⟩).2,
      hW₁K hy.1⟩, hWU (Or.inr hy.1)⟩)
    (fun _ hy => ⟨hJW₁ hy, hJX hy⟩)
  have hs₀ : (P 0 \ J ⊆ interior Y ∧ P 2 \ J ⊆ Yᶜ) ∨
      (P 0 \ J ⊆ Yᶜ ∧ P 2 \ J ⊆ interior Y) := by
    obtain ⟨O, hO, hJO, hOW⟩ := mem_nhdsSetWithin.mp hN₀
    have hn : W₀ ∈ 𝓝[K₀.space] x := Filter.mem_of_superset
      (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds (hJO hx)))
        self_mem_nhdsWithin) hOW
    obtain ⟨-, -, -, -, hneg, hpos, -⟩ :=
      hρ.centered_bicollar_half_images hJ.isPolyhedron hJ.isConnected hρ₀
    rw [hP₀, hP₂, hneg, hpos]
    have hc : HasPLCrossingAt K₀.space (frontier Y) x := by
      apply (hcross x hx).congr (Filter.Eventually.of_forall fun _ => Iff.rfl)
      filter_upwards [hU.mem_nhds (hJU hx)] with y hy
      exact ⟨fun hm => (hfrontY.subset ⟨hy, hm⟩).2,
        fun hm => (hfrontY.symm.subset ⟨hy, hm⟩).2⟩
    exact hc.opposite_bicollar_sides_of_local_surface
      (fun N hN => hK₀.exists_surface_ball_chart_of_notMem_boundaryComplex
        (hJ₀ hx) (fun hb => disjoint_left.mp hBd₀ hx hb) hN)
      hJ.isConnected.isPreconnected hx hρ hρ₀ hn ht₀ hY hregY
  have hs₁ : (P 1 \ J ⊆ interior X ∧ P 3 \ J ⊆ Xᶜ) ∨
      (P 1 \ J ⊆ Xᶜ ∧ P 3 \ J ⊆ interior X) := by
    obtain ⟨O, hO, hJO, hOW⟩ := mem_nhdsSetWithin.mp hN₁
    have hn : W₁ ∈ 𝓝[K₁.space] x := Filter.mem_of_superset
      (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds (hJO hx)))
        self_mem_nhdsWithin) hOW
    obtain ⟨-, -, -, -, hneg, hpos, -⟩ :=
      hσ.centered_bicollar_half_images hJ.isPolyhedron hJ.isConnected hσ₀
    rw [hP₁, hP₃, hneg, hpos]
    have hc : HasPLCrossingAt K₁.space (frontier X) x := by
      apply (hcross x hx).symm.congr (Filter.Eventually.of_forall fun _ => Iff.rfl)
      filter_upwards [hU.mem_nhds (hJU hx)] with y hy
      exact ⟨fun hm => (hfrontX.subset ⟨hy, hm⟩).2,
        fun hm => (hfrontX.symm.subset ⟨hy, hm⟩).2⟩
    exact hc.opposite_bicollar_sides_of_local_surface
      (fun N hN => hK₁.exists_surface_ball_chart_of_notMem_boundaryComplex
        (hJ₁ hx) (fun hb => disjoint_left.mp hBd₁ hx hb) hN)
      hJ.isConnected.isPreconnected hx hσ hσ₀ hn ht₁ hX hregX
  obtain ⟨τ, ht₀, ht₁, hi₀, ho₂, hi₁, ho₃⟩ : ∃ τ : Fin 4 ≃ Fin 4,
      P (τ 0) ∪ P (τ 2) = W₀ ∧ P (τ 1) ∪ P (τ 3) = W₁ ∧
      P (τ 0) \ J ⊆ interior Y ∧ P (τ 2) \ J ⊆ Yᶜ ∧
      P (τ 1) \ J ⊆ interior X ∧ P (τ 3) \ J ⊆ Xᶜ := by
    rcases hs₀ with ⟨hi₀, ho₂⟩ | ⟨ho₀, hi₂⟩ <;>
      rcases hs₁ with ⟨hi₁, ho₃⟩ | ⟨ho₁, hi₃⟩
    · exact ⟨Equiv.refl _, hcover₀, hcover₁, hi₀, ho₂, hi₁, ho₃⟩
    · refine ⟨Equiv.swap 1 3, ?_⟩
      have hh : P 0 ∪ P 2 = W₀ ∧ P 1 ∪ P 3 = W₁ ∧
          P 0 \ J ⊆ interior Y ∧ P 2 \ J ⊆ Yᶜ ∧
          P 3 \ J ⊆ interior X ∧ P 1 \ J ⊆ Xᶜ :=
        ⟨hcover₀, hcover₁, hi₀, ho₂, hi₃, ho₁⟩
      simpa [Equiv.swap_apply_def, union_comm] using hh
    · refine ⟨Equiv.swap 0 2, ?_⟩
      have hh : P 0 ∪ P 2 = W₀ ∧ P 1 ∪ P 3 = W₁ ∧
          P 2 \ J ⊆ interior Y ∧ P 0 \ J ⊆ Yᶜ ∧
          P 1 \ J ⊆ interior X ∧ P 3 \ J ⊆ Xᶜ :=
        ⟨hcover₀, hcover₁, hi₂, ho₀, hi₁, ho₃⟩
      simpa [Equiv.swap_apply_def, union_comm] using hh
    · refine ⟨(Equiv.swap 0 2).trans (Equiv.swap 1 3), ?_⟩
      have hh : P 0 ∪ P 2 = W₀ ∧ P 1 ∪ P 3 = W₁ ∧
          P 2 \ J ⊆ interior Y ∧ P 0 \ J ⊆ Yᶜ ∧
          P 3 \ J ⊆ interior X ∧ P 1 \ J ⊆ Xᶜ :=
        ⟨hcover₀, hcover₁, hi₂, ho₀, hi₃, ho₁⟩
      simpa [Equiv.swap_apply_def, union_comm] using hh
  let Q : Fin 4 → Set E := P ∘ τ
  have hpairQ (i j : Fin 4) (hij : i ≠ j) : Q i ∩ Q j = J :=
    hpair _ _ (fun heq => hij (τ.injective heq))
  obtain ⟨hQ₀, hQ₂, hc₀, hc₂⟩ := page_side_identities hY ht₀
    (hpairQ 0 2 (by decide)) (fun _ hy => hJY hy) hi₀ ho₂
  obtain ⟨hQ₁, hQ₃, hc₁, hc₃⟩ := page_side_identities hX ht₁
    (hpairQ 1 3 (by decide)) (fun _ hy => hJX hy) hi₁ ho₃
  have hn₀ := hNK₀.trans (congrArg (N ∩ ·) hcover₀)
  have hn₁ := hNK₁.trans (congrArg (N ∩ ·) hcover₁)
  refine ⟨N, W₀, W₁, Q, hN, hJN, hNU, hW₀int, hW₁int, hWU, hN₀, hN₁,
    ht₀, ht₁, hn₀, hn₁, ?_, fun i => hpages (τ i), hpairQ,
    fun i => hcomp (τ i), hinj.comp τ.injective, hQ₀, hQ₂, hQ₁, hQ₃,
    hc₀, hc₂, hc₁, hc₃, ?_, ?_, ?_, ?_⟩
  · change (⋃ i, P (τ i)) = W₀ ∪ W₁
    rw [τ.surjective.iUnion_comp, hcover]
  · dsimp only [Q, Function.comp_apply]
    rw [hc₀, ← inter_assoc, ← hn₀, inter_assoc]
  · dsimp only [Q, Function.comp_apply]
    rw [hc₂, ← inter_assoc, ← hn₀, inter_assoc]
  · dsimp only [Q, Function.comp_apply]
    rw [hc₁, ← inter_assoc, ← hn₁, inter_assoc]
  · dsimp only [Q, Function.comp_apply]
    rw [hc₃, ← inter_assoc, ← hn₁, inter_assoc]

end DifferentialGeometry.Topology.PiecewiseLinear
