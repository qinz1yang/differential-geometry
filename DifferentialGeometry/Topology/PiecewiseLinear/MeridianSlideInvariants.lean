module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Geometry.Manifold.LocalInvariantProperties
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import DifferentialGeometry.Topology.PiecewiseLinear.BicollarBands
public import DifferentialGeometry.Topology.PiecewiseLinear.BigonChartTransport
public import DifferentialGeometry.Topology.PiecewiseLinear.BigonNeighborhoodTrace
public import DifferentialGeometry.Topology.PiecewiseLinear.CylinderEndMap
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.MobiusEmbedding
public import DifferentialGeometry.Topology.PiecewiseLinear.LateralBandReversal
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheoremDiskArcSide
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorph
public import DifferentialGeometry.Topology.PiecewiseLinear.PlanarCrosscuts
public import DifferentialGeometry.Topology.PiecewiseLinear.CirclePair
public import DifferentialGeometry.Topology.PiecewiseLinear.Prism

@[expose] public section

section MeridianMotionClass

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem IsPLHomeomorphOn.nullhomotopic_inclusion_of_image
    {P J : Set E} {Q K : Set F} {f : E → F} (hf : IsPLHomeomorphOn f P Q)
    (hJP : J ⊆ P) (hKQ : K ⊆ Q) (himage : f '' J = K)
    (hnull : (⟨inclusion hJP, continuous_inclusion hJP⟩ : C(J, P)).Nullhomotopic) :
    (⟨inclusion hKQ, continuous_inclusion hKQ⟩ : C(K, Q)).Nullhomotopic := by
  let φ : C(P, Q) := ⟨fun x => ⟨f x, hf.bijOn.mapsTo x.2⟩,
    (hf.isPiecewiseAffineOn.continuousOn.comp_continuous continuous_subtype_val
      fun x => x.2).subtype_mk _⟩
  let g := Function.invFunOn f P
  have hgJ : MapsTo g K J := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := himage.symm.subset hy
    change Function.invFunOn f P (f x) ∈ J
    rw [hf.bijOn.invOn_invFunOn.1 (hJP hx)]
    exact hx
  let ψ : C(K, J) := ⟨fun y => ⟨g y, hgJ y.2⟩,
    (hf.symm.isPiecewiseAffineOn.continuousOn.comp_continuous continuous_subtype_val
      fun y => hKQ y.2).subtype_mk _⟩
  have heq : (φ.comp (⟨inclusion hJP, continuous_inclusion hJP⟩ : C(J, P))).comp ψ =
      (⟨inclusion hKQ, continuous_inclusion hKQ⟩ : C(K, Q)) := by
    ext y
    exact hf.bijOn.invOn_invFunOn.2 (hKQ y.2)
  exact heq ▸ (hnull.comp_right φ).comp_left ψ

theorem IsPLHomeomorphOn.nullhomotopic_inclusion_iff_of_image
    {P J : Set E} {Q K : Set F} {f : E → F} (hf : IsPLHomeomorphOn f P Q)
    (hJP : J ⊆ P) (hKQ : K ⊆ Q) (himage : f '' J = K) :
    (⟨inclusion hJP, continuous_inclusion hJP⟩ : C(J, P)).Nullhomotopic ↔
      (⟨inclusion hKQ, continuous_inclusion hKQ⟩ : C(K, Q)).Nullhomotopic := by
  have hinverse : Function.invFunOn f P '' K = J := by
    rw [← himage, ← image_comp]
    exact (show EqOn (Function.invFunOn f P ∘ f) id J from fun _ hx =>
      hf.bijOn.invOn_invFunOn.1 (hJP hx)).image_eq.trans (image_id J)
  exact ⟨hf.nullhomotopic_inclusion_of_image hJP hKQ himage,
    hf.symm.nullhomotopic_inclusion_of_image hKQ hJP hinverse⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end MeridianMotionClass

section SurfaceSlideGerms

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem image_sdiff_eq_of_mapsTo_of_eqOn {X : Type*} {S N J : Set X} {H : X → X}
    (hJ : J ⊆ S) (hN : MapsTo H N N) (hfix : EqOn H id (S \ N)) :
    (H '' J) \ N = J \ N := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hxN⟩
    have hyN : y ∉ N := fun h => hxN (hN h)
    rw [hfix ⟨hJ hy, hyN⟩]
    exact ⟨hy, hyN⟩
  · rintro ⟨hx, hxN⟩
    exact ⟨⟨x, hx, hfix ⟨hJ hx, hxN⟩⟩, hxN⟩

theorem eventually_mem_image_iff_of_closed_support
    {X : Type*} [TopologicalSpace X] {S N J : Set X} {H : X → X}
    (hJ : J ⊆ S) (hN : IsClosed N) (hHN : MapsTo H N N)
    (hfix : EqOn H id (closure (S \ N))) {x : X} (hxN : x ∉ N) :
    ∀ᶠ y in 𝓝 x, y ∈ H '' J ↔ y ∈ J := by
  have heq := image_sdiff_eq_of_mapsTo_of_eqOn hJ hHN (hfix.mono subset_closure)
  filter_upwards [hN.isOpen_compl.mem_nhds hxN] with y hyN
  exact ⟨fun hy => (heq.subset ⟨hy, hyN⟩).1,
    fun hy => (heq.symm.subset ⟨hy, hyN⟩).1⟩

theorem eventually_mem_image_iff_at_remaining_trace
    {X : Type*} [TopologicalSpace X] {S N J L R : Set X} {H : X → X}
    (hJ : J ⊆ S) (hN : IsClosed N) (hHN : MapsTo H N N)
    (hfix : EqOn H id (closure (S \ N)))
    (hNR : N ∩ (J ∩ L) ⊆ R) (htrace : H '' J ∩ L = (J ∩ L) \ R)
    {x : X} (hx : x ∈ H '' J ∩ L) : ∀ᶠ y in 𝓝 x, y ∈ H '' J ↔ y ∈ J := by
  have hxold := htrace.subset hx
  exact eventually_mem_image_iff_of_closed_support hJ hN hHN hfix
    (fun hxN => hxold.2 (hNR ⟨hxN, hxold.1⟩))

theorem eventually_mem_pullback_image_iff_of_closed_support
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S N J : Set X} {H : X → X} (hJ : J ⊆ S) (hN : IsClosed N)
    (hHN : MapsTo H N N) (hfix : EqOn H id (closure (S \ N)))
    {f : Y → X} {x : Y} (A : Set Y) (hf : ContinuousWithinAt f A x)
    (hxN : f x ∉ N) :
    ∀ᶠ y in 𝓝 x, y ∈ A ∩ f ⁻¹' (H '' J) ↔ y ∈ A ∩ f ⁻¹' J := by
  have heq := hf.tendsto.eventually
    (eventually_mem_image_iff_of_closed_support hJ hN hHN hfix hxN)
  filter_upwards [eventually_nhdsWithin_iff.mp heq] with y hy
  exact and_congr_right fun hyA => hy hyA

theorem mem_closure_inter_pullback_image_iff_of_closed_support
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S N J : Set X} {H : X → X} (hJ : J ⊆ S) (hN : IsClosed N)
    (hHN : MapsTo H N N) (hfix : EqOn H id (closure (S \ N)))
    {f : Y → X} {x : Y} (A : Set Y) (hf : ContinuousWithinAt f A x)
    (hxN : f x ∉ N) :
    x ∈ closure (A ∩ f ⁻¹' (H '' J)) ↔ x ∈ closure (A ∩ f ⁻¹' J) := by
  rw [mem_closure_iff_frequently, mem_closure_iff_frequently]
  have hgerm :=
    eventually_mem_pullback_image_iff_of_closed_support hJ hN hHN hfix A hf hxN
  constructor
  · intro h
    exact (h.and_eventually hgerm).mono fun _ hy => hy.2.mp hy.1
  · intro h
    exact (h.and_eventually hgerm).mono fun _ hy => hy.2.mpr hy.1

theorem OpenPartialHomeomorph.exists_smaller_axis_chart_of_curve_germ
    {X : Type*} [TopologicalSpace X] {S J J' L : Set X}
    (e : OpenPartialHomeomorph (ℝ × ℝ) S) {ε : ℝ} (hε : 0 < ε)
    (hsource : Ioo (-ε) ε ×ˢ Ioo (-ε) ε ⊆ e.source)
    (hfirst : ∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε, (e p : X) ∈ J ↔ p.1 = 0)
    (hsecond : ∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε, (e p : X) ∈ L ↔ p.2 = 0)
    (hgerm : ∀ᶠ y in 𝓝 (e (0, 0) : X), y ∈ J' ↔ y ∈ J) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ Ioo (-η) η ×ˢ Ioo (-η) η ⊆ e.source ∧
      ∀ p ∈ Ioo (-η) η ×ˢ Ioo (-η) η,
        ((e p : X) ∈ J' ↔ p.1 = 0) ∧ ((e p : X) ∈ L ↔ p.2 = 0) := by
  have hzero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_neg_of_pos hε, hε⟩
  have hezero : (0, 0) ∈ e.source := hsource ⟨hzero, hzero⟩
  have he : ContinuousAt (fun p => (e p : X)) (0, 0) :=
    continuous_subtype_val.continuousAt.comp
      (e.continuousOn.continuousAt (e.open_source.mem_nhds hezero))
  obtain ⟨ρ, hρ, hρgerm⟩ := Metric.mem_nhds_iff.mp (he.tendsto.eventually hgerm)
  let η := min ε ρ
  have hη : 0 < η := lt_min hε hρ
  have hηε : η ≤ ε := min_le_left _ _
  have hηρ : η ≤ ρ := min_le_right _ _
  have hsub : Ioo (-η) η ×ˢ Ioo (-η) η ⊆ Ioo (-ε) ε ×ˢ Ioo (-ε) ε := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1], lt_of_lt_of_le hp.1.2 hηε⟩,
      ⟨by linarith [hp.2.1], lt_of_lt_of_le hp.2.2 hηε⟩⟩
  refine ⟨η, hη, hηε, hsub.trans hsource, ?_⟩
  intro p hp
  have hpg : (e p : X) ∈ J' ↔ (e p : X) ∈ J := by
    apply hρgerm
    simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff, abs_lt]
    exact ⟨⟨by linarith [hp.1.1], lt_of_lt_of_le hp.1.2 hηρ⟩,
      ⟨by linarith [hp.2.1], lt_of_lt_of_le hp.2.2 hηρ⟩⟩
  exact ⟨hpg.trans (hfirst p (hsub hp)), hsecond p (hsub hp)⟩

theorem OpenPartialHomeomorph.exists_remaining_axis_chart_of_supported_slide
    {X : Type*} [TopologicalSpace X] {S N J L R : Set X} {H : X → X}
    (hJ : J ⊆ S) (hN : IsClosed N) (hHN : MapsTo H N N)
    (hfix : EqOn H id (closure (S \ N)))
    (hNR : N ∩ (J ∩ L) ⊆ R) (htrace : H '' J ∩ L = (J ∩ L) \ R)
    (e : OpenPartialHomeomorph (ℝ × ℝ) S) {ε : ℝ} (hε : 0 < ε)
    (hsource : Ioo (-ε) ε ×ˢ Ioo (-ε) ε ⊆ e.source)
    (hfirst : ∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε, (e p : X) ∈ J ↔ p.1 = 0)
    (hsecond : ∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε, (e p : X) ∈ L ↔ p.2 = 0)
    (hremain : (e (0, 0) : X) ∈ H '' J ∩ L) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ Ioo (-η) η ×ˢ Ioo (-η) η ⊆ e.source ∧
      ∀ p ∈ Ioo (-η) η ×ˢ Ioo (-η) η,
        ((e p : X) ∈ H '' J ↔ p.1 = 0) ∧ ((e p : X) ∈ L ↔ p.2 = 0) := by
  exact OpenPartialHomeomorph.exists_smaller_axis_chart_of_curve_germ e
    hε hsource hfirst hsecond
    (eventually_mem_image_iff_at_remaining_trace hJ hN hHN hfix hNR htrace hremain)

end DifferentialGeometry.Topology.PiecewiseLinear
end SurfaceSlideGerms

section DiskRelativePseudoIsotopy

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem exists_PL_disk_pseudoisotopy_fixed_side [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall 2 K.space)
    {u : E → E} (hu : IsPLHomeomorphOn u K.space K.space)
    (hbd : EqOn u id (boundaryComplex 2 K).space) :
    ∃ Φ : E × ℝ → E × ℝ,
      IsPLHomeomorphOn Φ (K.space ×ˢ Icc (0 : ℝ) 1) (K.space ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ K.space, Φ (x, 0) = (x, 0)) ∧
      (∀ x ∈ K.space, Φ (x, 1) = (u x, 1)) ∧
      EqOn Φ id ((boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1) := by
  classical
  let _ : Finite (boundaryComplex 2 K).faces := (boundaryComplex_faces_finite 2 K).to_subtype
  have hQ : IsPLBall 3 (K.space ×ˢ Icc (0 : ℝ) 1) :=
    isPLBall_three_prod hK (isPLBall_Icc zero_lt_one)
  obtain ⟨A, hAfin, hAspace⟩ := hQ.isPolyhedron.exists_simplicialComplex
  let _ : Finite A.faces := hAfin.to_subtype
  have hAball : IsPLBall 3 A.space := hAspace ▸ hQ
  have hbdA : (boundaryComplex 3 A).space =
      K.space ×ˢ ({1} : Set ℝ) ∪
        (K.space ×ˢ ({0} : Set ℝ) ∪ (boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1) := by
    rw [boundaryComplex_space_prism K hK zero_lt_one A hAspace]
    ext z
    simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    tauto
  have hW1poly : IsPolyhedron (K.space ×ˢ ({1} : Set ℝ)) :=
    isPolyhedron_prod_singleton hK.isPolyhedron 1
  have hW0poly : IsPolyhedron
      (K.space ×ˢ ({0} : Set ℝ) ∪ (boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1) :=
    (isPolyhedron_prod_singleton hK.isPolyhedron 0).union
      ((isPolyhedron_space (boundaryComplex 2 K)).prod isHPolytope_Icc.isPolyhedron)
  have hsing : IsPolyhedron ({1} : Set ℝ) := by
    rw [← Icc_self (1 : ℝ)]
    exact isHPolytope_Icc.isPolyhedron
  have hθ1 : IsPLHomeomorphOn (fun z : E × ℝ => if z.2 = 1 then (u z.1, z.2) else z)
      (K.space ×ˢ ({1} : Set ℝ)) (K.space ×ˢ ({1} : Set ℝ)) := by
    refine (hu.prodMap hsing.isPLHomeomorphOn_id).congr ?_
    rintro z ⟨-, hz2⟩
    have hz2' : z.2 = 1 := hz2
    simp only [ite_eq_left hz2']
    rfl
  have hθid : EqOn (fun z : E × ℝ => if z.2 = 1 then (u z.1, z.2) else z) id
      (K.space ×ˢ ({0} : Set ℝ) ∪ (boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1) := by
    rintro z hz
    by_cases hz2 : z.2 = 1
    · simp only [ite_eq_left hz2]
      rcases hz with ⟨-, hzbot⟩ | ⟨hzb, -⟩
      · have hzbot' : z.2 = 0 := hzbot
        exact absurd (hz2.symm.trans hzbot') (by norm_num)
      · exact Prod.ext (hbd hzb) rfl
    · simp only [ite_eq_right hz2]
      rfl
  have hθ0 : IsPLHomeomorphOn (fun z : E × ℝ => if z.2 = 1 then (u z.1, z.2) else z)
      (K.space ×ˢ ({0} : Set ℝ) ∪ (boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1)
      (K.space ×ˢ ({0} : Set ℝ) ∪ (boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1) :=
    hW0poly.isPLHomeomorphOn_id.congr hθid
  have hmeet : (fun z : E × ℝ => if z.2 = 1 then (u z.1, z.2) else z) ''
      (K.space ×ˢ ({1} : Set ℝ) ∩
        (K.space ×ˢ ({0} : Set ℝ) ∪ (boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1)) =
      K.space ×ˢ ({1} : Set ℝ) ∩
        (K.space ×ˢ ({0} : Set ℝ) ∪ (boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1) :=
    ((hθid.mono inter_subset_right).image_eq).trans (image_id _)
  have hθ := hθ1.union hθ0 hW1poly hW0poly hmeet
  rw [← hbdA] at hθ
  obtain ⟨Φ, hΦ, hΦbd⟩ :=
    exists_isPLHomeomorphOn_of_boundaryComplex (n := 2) A A hAball hAball hθ
  refine ⟨Φ, hAspace ▸ hΦ, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have hmem : (x, (0 : ℝ)) ∈ (boundaryComplex 3 A).space := by
      rw [hbdA]
      exact Or.inr (Or.inl ⟨hx, rfl⟩)
    rw [hΦbd hmem]
    exact ite_eq_right (by norm_num)
  · have hmem : (x, (1 : ℝ)) ∈ (boundaryComplex 3 A).space := by
      rw [hbdA]
      exact Or.inl ⟨hx, rfl⟩
    rw [hΦbd hmem]
    exact ite_eq_left rfl
  · intro z hz
    have hmem : z ∈ (boundaryComplex 3 A).space := by
      rw [hbdA]
      exact Or.inr (Or.inr hz)
    exact (hΦbd hmem).trans (hθid (Or.inr hz))

theorem IsCombinatorialManifold.exists_disk_supported_pseudoisotopy
    [FiniteDimensional ℝ E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) {N : Set E} {n : (Fin 3 → ℝ) → E}
    (hn : IsPLHomeomorphOn n (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) N) (hNK : N ⊆ K.space)
    {H : E → E} (hH : IsPLHomeomorphOn H K.space K.space)
    (hfix : EqOn H id (closure (K.space \ N))) (hHN : H '' N = N) :
    ∃ Φ : E × ℝ → E × ℝ,
      IsPLHomeomorphOn Φ (K.space ×ˢ Icc (0 : ℝ) 1) (K.space ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ K.space, Φ (x, 0) = (x, 0)) ∧
      (∀ x ∈ K.space, Φ (x, 1) = (H x, 1)) ∧
      EqOn Φ id ((closure (K.space \ N)) ×ˢ Icc (0 : ℝ) 1) := by
  classical
  have hN : IsPLBall 2 N := ⟨n, hn⟩
  let C := closure (K.space \ N)
  have hC : IsPolyhedron C := (isPolyhedron_space K).closure_sdiff hN.isPolyhedron
  have hCK : C ⊆ K.space := closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  have hNC : N ∩ C = n '' stdSimplexBoundary 2 :=
    hK.inter_closure_sdiff_eq_image_stdSimplexBoundary K hn hNK
  have hcover : N ∪ C = K.space := by
    apply Subset.antisymm (union_subset hNK hCK)
    intro x hx
    by_cases hxN : x ∈ N
    · exact Or.inl hxN
    · exact Or.inr (subset_closure ⟨hx, hxN⟩)
  obtain ⟨R, hRfin, hRspace⟩ := hN.isPolyhedron.exists_simplicialComplex
  let _ : Finite R.faces := hRfin.to_subtype
  have hnR : IsPLHomeomorphOn n (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) R.space := hRspace ▸ hn
  have hbdR : (boundaryComplex 2 R).space = N ∩ C := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex R hnR,
      simplexBoundary_stdVertices_space, hNC]
  have hHR : IsPLHomeomorphOn H R.space R.space := by
    rw [hRspace]
    simpa only [hHN] using hH.restrict hN.isPolyhedron hNK
  have hfixR : EqOn H id (boundaryComplex 2 R).space := by
    rw [hbdR]
    exact hfix.mono inter_subset_right
  obtain ⟨φ, hφ, hφ₀, hφ₁, hφside⟩ :=
    exists_PL_disk_pseudoisotopy_fixed_side R (hRspace ▸ hN) hHR hfixR
  rw [hRspace] at hφ hφ₀ hφ₁
  rw [hbdR] at hφside
  have hmeet : EqOn φ id ((N ×ˢ Icc (0 : ℝ) 1) ∩ C ×ˢ Icc (0 : ℝ) 1) :=
    fun _ hx => hφside ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2⟩
  obtain ⟨Φ, hΦ, hΦφ, hΦC⟩ := exists_isPLHomeomorphOn_union
    (hN.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
    (hC.prod isHPolytope_Icc.isPolyhedron) hφ
    (hC.prod isHPolytope_Icc.isPolyhedron).isPLHomeomorphOn_id hmeet
    (fun x hx => ⟨x, hx, hmeet hx⟩)
  rw [← union_prod, hcover] at hΦ
  refine ⟨Φ, hΦ, ?_, ?_, hΦC⟩
  · intro x hx
    rcases hcover.symm.subset hx with hx | hx
    · exact (hΦφ ⟨hx, by simp⟩).trans (hφ₀ x hx)
    · exact hΦC ⟨hx, by simp⟩
  · intro x hx
    rcases hcover.symm.subset hx with hx | hx
    · exact (hΦφ ⟨hx, by simp⟩).trans (hφ₁ x hx)
    · exact (hΦC ⟨hx, by simp⟩).trans (Prod.ext (hfix hx).symm rfl)

end DifferentialGeometry.Topology.PiecewiseLinear
end DiskRelativePseudoIsotopy

section BoundaryMotionExtension

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_boundary_extension_of_pseudoisotopy
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {u : E → E}
    (hu : IsPLPseudoIsotopicToId u (boundaryComplex 3 K).space) :
    ∃ F : E → E, IsPLHomeomorphOn F K.space K.space ∧
      EqOn F u (boundaryComplex 3 K).space := by
  let B := boundaryComplex 3 K
  let _ : Finite B.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  have hB : IsCombinatorialManifold 2 B := isCombinatorialManifold_boundaryComplex K hK
  obtain ⟨Φ, hΦ, hΦ₀, hΦ₁⟩ := hu
  obtain ⟨W, ρ, hW, hWK, hWnhds, hρ, hzero, -, -⟩ := hK.exists_collar K
  let r : E × ℝ → E × ℝ := fun z => (z.1, 1 - z.2)
  have hr : IsPLHomeomorphOn r (B.space ×ˢ Icc (0 : ℝ) 1)
      (B.space ×ˢ Icc (0 : ℝ) 1) :=
    ((isPolyhedron_space B).isPLHomeomorphOn_id.prodMap
      isPLHomeomorphOn_one_sub).congr (fun _ _ => rfl)
  let Ψ := r ∘ Φ ∘ r
  have hΨ : IsPLHomeomorphOn Ψ (B.space ×ˢ Icc (0 : ℝ) 1)
      (B.space ×ˢ Icc (0 : ℝ) 1) := (hr.trans hΦ).trans hr
  have hΨ₀ (x : E) (hx : x ∈ B.space) : Ψ (x, 0) = (u x, 0) := by
    simp only [Ψ, r, Function.comp_apply, sub_zero, hΦ₁ x hx, sub_self]
  have hΨ₁ (x : E) (hx : x ∈ B.space) : Ψ (x, 1) = (x, 1) := by
    simp only [Ψ, r, Function.comp_apply, sub_self, hΦ₀ x hx, sub_zero]
  let f := ρ ∘ Ψ ∘ Function.invFunOn ρ (B.space ×ˢ Icc (0 : ℝ) 1)
  have hf : IsPLHomeomorphOn f W W := (hρ.symm.trans hΨ).trans hρ
  have hfρ (z : E × ℝ) (hz : z ∈ B.space ×ˢ Icc (0 : ℝ) 1) : f (ρ z) = ρ (Ψ z) := by
    change ρ (Ψ (Function.invFunOn ρ (B.space ×ˢ Icc (0 : ℝ) 1) (ρ z))) = ρ (Ψ z)
    rw [hρ.bijOn.invOn_invFunOn.1 hz]
  let R := closure (K.space \ W)
  have hR : IsPolyhedron R := (isPolyhedron_space K).closure_sdiff hW
  have hRK : R ⊆ K.space := closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  have havoid {x : E} (hx : x ∈ R) (hn : W ∈ 𝓝[K.space] x) : False := by
    obtain ⟨V, hV, hVW⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hn
    obtain ⟨y, hyV, hyK, hyW⟩ := mem_closure_iff_nhds.mp hx V hV
    exact hyW (hVW ⟨hyV, hyK⟩)
  have hmeet : W ∩ R ⊆ ρ '' (B.space ×ˢ ({1} : Set ℝ)) := by
    intro x hx
    obtain ⟨⟨y, t⟩, ⟨hy, ht₀, ht₁⟩, rfl⟩ := hρ.bijOn.surjOn hx.1
    have ht : t = 1 := by
      by_contra ht
      have htlt : t < 1 := lt_of_le_of_ne ht₁ ht
      rcases eq_or_lt_of_le ht₀ with htzero | htpos
      · have ht' : t = 0 := htzero.symm
        subst t
        have hxR : y ∈ R := hzero y hy ▸ hx.2
        obtain ⟨O, hO, hBO, hOW⟩ := mem_nhdsSetWithin.mp hWnhds
        exact havoid hxR (mem_nhdsWithin.mpr ⟨O, hO, hBO hy, hOW⟩)
      · exact havoid hx.2
          (hρ.mem_nhdsWithin_of_mem_prod_Ioo hK hB zero_lt_one hWK ⟨hy, htpos, htlt⟩)
    exact ⟨(y, t), ⟨hy, ht⟩, rfl⟩
  have hfix : EqOn f id (W ∩ R) := by
    intro x hx
    obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := hmeet hx
    have ht' : t = 1 := ht
    subst t
    rw [hfρ (y, 1) ⟨hy, by norm_num⟩, hΨ₁ y hy]
    rfl
  obtain ⟨F, hF, hFf, -⟩ := exists_isPLHomeomorphOn_union hW hR hf
    hR.isPLHomeomorphOn_id hfix (fun x hx => ⟨x, hx, hfix hx⟩)
  have hcover : W ∪ R = K.space := by
    apply Subset.antisymm (union_subset hWK hRK)
    intro x hx
    by_cases hxW : x ∈ W
    · exact Or.inl hxW
    · exact Or.inr (subset_closure ⟨hx, hxW⟩)
  rw [hcover] at hF
  refine ⟨F, hF, fun x hx => ?_⟩
  have hxW : x ∈ W := hzero x hx ▸ hρ.bijOn.mapsTo ⟨hx, by norm_num⟩
  have hux : u x ∈ B.space := by
    have hh := (hΦ.bijOn.mapsTo (show (x, 1) ∈ B.space ×ˢ Icc (0 : ℝ) 1 from
      ⟨hx, by norm_num⟩)).1
    rwa [hΦ₁ x hx] at hh
  rw [hFf hxW, ← hzero x hx, hfρ (x, 0) ⟨hx, by norm_num⟩, hΨ₀ x hx]
  rw [hzero x hx]
  exact hzero (u x) hux

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_boundary_extension_of_disk_support
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {N : Set E} {n : (Fin 3 → ℝ) → E}
    (hn : IsPLHomeomorphOn n (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) N)
    (hNB : N ⊆ (boundaryComplex 3 K).space) {u : E → E}
    (hu : IsPLHomeomorphOn u (boundaryComplex 3 K).space (boundaryComplex 3 K).space)
    (hfix : EqOn u id (closure ((boundaryComplex 3 K).space \ N))) (huN : u '' N = N) :
    ∃ F : E → E, IsPLHomeomorphOn F K.space K.space ∧
      EqOn F u (boundaryComplex 3 K).space := by
  let _ : Finite (boundaryComplex 3 K).faces := (boundaryComplex_faces_finite 3 K).to_subtype
  obtain ⟨Φ, hΦ, hΦ₀, hΦ₁, -⟩ :=
    (isCombinatorialManifold_boundaryComplex K hK).exists_disk_supported_pseudoisotopy
      (boundaryComplex 3 K) hn hNB hu hfix huN
  exact hK.exists_boundary_extension_of_pseudoisotopy K ⟨Φ, hΦ, hΦ₀, hΦ₁⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end BoundaryMotionExtension

section IsolatedBigonNeighborhood

open Set Topology

namespace DifferentialGeometry.Topology

theorem OpenPartialHomeomorph.eventually_inter_eq_singleton_of_axes
    {X : Type*} [TopologicalSpace X] {J L : Set X}
    (e : OpenPartialHomeomorph (ℝ × ℝ) X) {ε : ℝ} (hε : 0 < ε)
    (hsource : Ioo (-ε) ε ×ˢ Ioo (-ε) ε ⊆ e.source)
    (hJ : ∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε, e p ∈ J ↔ p.1 = 0)
    (hL : ∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε, e p ∈ L ↔ p.2 = 0) :
    ∀ᶠ y in 𝓝 (e (0, 0)), y ∈ J ∩ L ↔ y = e (0, 0) := by
  have hzero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_neg_of_pos hε, hε⟩
  have hopen : IsOpen (e '' (Ioo (-ε) ε ×ˢ Ioo (-ε) ε)) :=
    e.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) hsource
  filter_upwards [hopen.mem_nhds ⟨(0, 0), ⟨hzero, hzero⟩, rfl⟩] with y hy
  obtain ⟨p, hp, rfl⟩ := hy
  constructor
  · intro hpJL
    have hp0 : p = (0, 0) := Prod.ext ((hJ p hp).mp hpJL.1) ((hL p hp).mp hpJL.2)
    rw [hp0]
  · intro hep
    have hp0 := e.injOn (hsource hp) (hsource ⟨hzero, hzero⟩) hep
    rw [hp0]
    exact ⟨(hJ (0, 0) ⟨hzero, hzero⟩).mpr rfl, (hL (0, 0) ⟨hzero, hzero⟩).mpr rfl⟩

theorem OpenPartialHomeomorph.eventually_inter_eq_singleton_within_of_axes
    {X : Type*} [TopologicalSpace X] {S J L : Set X}
    (e : OpenPartialHomeomorph (ℝ × ℝ) S) {ε : ℝ} (hε : 0 < ε)
    (hsource : Ioo (-ε) ε ×ˢ Ioo (-ε) ε ⊆ e.source)
    (hJ : ∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε, (e p : X) ∈ J ↔ p.1 = 0)
    (hL : ∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε, (e p : X) ∈ L ↔ p.2 = 0) :
    ∀ᶠ y in 𝓝[S] (e (0, 0) : X), y ∈ J ∩ L ↔ y = (e (0, 0) : X) := by
  have h := OpenPartialHomeomorph.eventually_inter_eq_singleton_of_axes
    (J := ((↑) : S → X) ⁻¹' J) (L := ((↑) : S → X) ⁻¹' L) e hε hsource hJ hL
  rw [← map_nhds_subtype_val (e (0, 0))]
  change ∀ᶠ y : S in 𝓝 (e (0, 0)), (y : X) ∈ J ∩ L ↔ (y : X) = (e (0, 0) : X)
  filter_upwards [h] with y hy
  exact hy.trans ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCombinatorialManifold.exists_disk_neighborhood_with_isolated_crossings
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) {B Ω J L : Set E} {p q : E}
    (hB : IsPLBall 2 B) (hBK : B ⊆ K.space) (hΩ : IsOpen Ω) (hBΩ : B ⊆ Ω)
    (hJ : IsPLSphere 1 J) (hL : IsPLSphere 1 L) (hJK : J ⊆ K.space) (hLK : L ⊆ K.space)
    (hBJ : IsPLBall 1 (B ∩ J)) (hBL : IsPLBall 1 (B ∩ L))
    (htrace : B ∩ (J ∩ L) = {p, q})
    (hisolated : ∀ x ∈ ({p, q} : Set E),
      ∀ᶠ y in 𝓝[K.space] x, y ∈ J ∩ L → y = x) :
    ∃ (N : Set E) (r : (Fin 3 → ℝ) → E) (α β : (Fin 2 → ℝ) → E),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) N ∧ N ⊆ K.space ∩ Ω ∧
      B ⊆ r '' Analysis.Convex.openSimplex (stdVertices 1) ∧
      IsPLHomeomorphOn α (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) (N ∩ J) ∧
      (N ∩ J) ∩ r '' stdSimplexBoundary 2 = α '' stdSimplexBoundary 1 ∧
      IsPLHomeomorphOn β (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) (N ∩ L) ∧
      (N ∩ L) ∩ r '' stdSimplexBoundary 2 = β '' stdSimplexBoundary 1 ∧
      N ∩ (J ∩ L) = {p, q} := by
  let R := (J ∩ L) \ {p, q}
  have hR : IsClosed R := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    by_cases hxJL : x ∈ J ∩ L
    · have hxpair : x ∈ ({p, q} : Set E) := by
        by_contra h
        exact hx ⟨hxJL, h⟩
      filter_upwards [eventually_nhdsWithin_iff.mp (hisolated x hxpair)] with y hy
      intro hyR
      exact hyR.2 (hy (hJK hyR.1.1) hyR.1 ▸ hxpair)
    · have hc := hJ.isPolyhedron.isClosed.inter hL.isPolyhedron.isClosed
      filter_upwards [hc.isOpen_compl.mem_nhds hxJL] with y hy
      exact fun hyR => hy hyR.1
  have hBW : B ⊆ Ω \ R := by
    intro x hx
    refine ⟨hBΩ hx, ?_⟩
    intro hxR
    exact hxR.2 (htrace.subset ⟨hx, hxR.1⟩)
  let F : Bool → Set E
    | false => J
    | true => L
  have hF : ∀ i, IsPLSphere 1 (F i) := by
    intro i
    cases i
    · exact hJ
    · exact hL
  have hFK : ∀ i, F i ⊆ K.space := by
    intro i
    cases i
    · exact hJK
    · exact hLK
  have hBF : ∀ i, IsPLBall 1 (B ∩ F i) := by
    intro i
    cases i
    · exact hBJ
    · exact hBL
  obtain ⟨N, r, f, hr, hNW, hBint, hf⟩ :=
    hK.exists_disk_neighborhood_with_crosscuts K hB hBK (hΩ.sdiff hR) hBW F hF hFK hBF
  have hBN : B ⊆ N := by
    rw [hr.image_openSimplex_stdVertices] at hBint
    exact hBint.trans sdiff_subset
  refine ⟨N, r, f false, f true, hr, fun x hx => ⟨(hNW hx).1, (hNW hx).2.1⟩,
    hBint, (hf false).1, (hf false).2, (hf true).1, (hf true).2, ?_⟩
  apply Subset.antisymm
  · intro x hx
    by_contra h
    exact (hNW hx.1).2.2 ⟨hx.2, h⟩
  · intro x hx
    have hxB := htrace.symm.subset hx
    exact ⟨hBN hxB.1, hxB.2⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end IsolatedBigonNeighborhood

section RawBigonSlide

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E2" => EuclideanSpace ℝ (Fin 2)

private theorem exists_side_disk_of_unordered_charts
    {N J L : Set E2} (hN : IsPLBall 2 N) {γ δ : ℝ → E2}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) J) (hJN : J ⊆ N)
    (hJends : J ∩ frontier N = {γ 0, γ 1})
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) L) (hLN : L ⊆ N)
    (hLends : L ∩ frontier N = {δ 0, δ 1})
    (t : Fin 2 → ℝ) (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1) (hne : t 0 ≠ t 1)
    (htrace : J ∩ L = {γ (t 0), γ (t 1)})
    (e : Fin 2 → OpenPartialHomeomorph (ℝ × ℝ) E2) (ε : Fin 2 → ℝ)
    (hε : ∀ i, 0 < ε i)
    (hsource : ∀ i, Ioo (-ε i) (ε i) ×ˢ Ioo (-ε i) (ε i) ⊆ (e i).source)
    (hcenter : ∀ i, e i (0, 0) = γ (t i))
    (hcurve : ∀ i, ∀ p ∈ Ioo (-ε i) (ε i) ×ˢ Ioo (-ε i) (ε i),
      e i p ∈ L ↔ p.2 = 0)
    (haxis : ∀ i, ∀ s ∈ Ioo (-ε i) (ε i), e i (0, s) ∈ J) :
    ∃ A : Set E2, IsPLBall 2 A ∧ A ⊆ N ∧
      A ∩ (L ∪ frontier N) ⊆ frontier A ∧
      γ 0 ∈ frontier A ∧ γ 1 ∈ frontier A ∧ γ 0 ∉ L ∧ γ 1 ∉ L := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact exists_isPLBall_side_of_ordered_crossing_crosscuts hN hγ hJN hJends hδ hLN hLends
      t (ht 0).1 hlt (ht 1).2 htrace e ε hε hsource hcenter hcurve haxis
  · exact exists_isPLBall_side_of_ordered_crossing_crosscuts hN hγ hJN hJends hδ hLN hLends
      (fun i => t i.rev) (ht 1).1 hgt (ht 0).2
      (by change J ∩ L = {γ (t 1), γ (t 0)}; simpa only [pair_comm] using htrace)
      (fun i => e i.rev) (fun i => ε i.rev)
      (fun i => hε i.rev) (fun i => hsource i.rev) (fun i => hcenter i.rev)
      (fun i => hcurve i.rev) (fun i => haxis i.rev)

theorem IsCombinatorialManifold.exists_raw_bigon_slide
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) {B Ω J L : Set E}
    (hB : IsPLBall 2 B) (hBK : B ⊆ K.space) (hΩ : IsOpen Ω) (hBΩ : B ⊆ Ω)
    (hJ : IsPLSphere 1 J) (hL : IsPLSphere 1 L) (hJK : J ⊆ K.space) (hLK : L ⊆ K.space)
    (hBJ : IsPLBall 1 (B ∩ J)) (hBL : IsPLBall 1 (B ∩ L))
    (c : Fin 2 → E) (hc : Function.Injective c) (htrace : B ∩ (J ∩ L) = {c 0, c 1})
    (e : Fin 2 → OpenPartialHomeomorph (ℝ × ℝ) K.space) (ε : Fin 2 → ℝ)
    (hε : ∀ i, 0 < ε i)
    (hsource : ∀ i, Ioo (-ε i) (ε i) ×ˢ Ioo (-ε i) (ε i) ⊆ (e i).source)
    (hcenter : ∀ i, (e i (0, 0) : E) = c i)
    (hfirst : ∀ i, ∀ p ∈ Ioo (-ε i) (ε i) ×ˢ Ioo (-ε i) (ε i),
      (e i p : E) ∈ J ↔ p.1 = 0)
    (hsecond : ∀ i, ∀ p ∈ Ioo (-ε i) (ε i) ×ˢ Ioo (-ε i) (ε i),
      (e i p : E) ∈ L ↔ p.2 = 0) :
    ∃ (N : Set E) (r : (Fin 3 → ℝ) → E) (H : E → E),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) N ∧ N ⊆ K.space ∩ Ω ∧
      B ⊆ r '' Analysis.Convex.openSimplex (stdVertices 1) ∧ IsPLHomeomorphOn H K.space K.space ∧
      EqOn H id (closure (K.space \ N)) ∧ H '' N = N ∧
      H '' J ∩ L = (J ∩ L) \ {c 0, c 1} ∧
      N ∩ (J ∩ L) = {c 0, c 1} ∧ H '' J ∩ L = (J \ N) ∩ L := by
  have hiso (i : Fin 2) : ∀ᶠ y in 𝓝[K.space] (c i), y ∈ J ∩ L → y = c i := by
    have h := Topology.OpenPartialHomeomorph.eventually_inter_eq_singleton_within_of_axes
      (e i) (hε i) (hsource i) (hfirst i) (hsecond i)
    rw [hcenter i] at h
    exact h.mono fun _ hy => hy.mp
  obtain ⟨N, r, α, β, hr, hNKΩ, hBint, hα, hαbd, hβ, hβbd, hNtrace⟩ :=
    hK.exists_disk_neighborhood_with_isolated_crossings K hB hBK hΩ hBΩ hJ hL hJK hLK
      hBJ hBL htrace (by
        rintro x (rfl | rfl)
        · exact hiso 0
        · exact hiso 1)
  have hNK : N ⊆ K.space := hNKΩ.trans inter_subset_left
  have hBN : B ⊆ N := by
    rw [hr.image_openSimplex_stdVertices] at hBint
    exact hBint.trans sdiff_subset
  have hcB (i : Fin 2) : c i ∈ B := by
    apply (htrace.symm.subset ?_).1
    fin_cases i <;> simp
  have hcJ (i : Fin 2) : c i ∈ J := by
    apply (htrace.symm.subset ?_).2.1
    fin_cases i <;> simp
  have hcN (i : Fin 2) : c i ∈ N := hBN (hcB i)
  have hα' : IsPLHomeomorphOn α (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) (J ∩ N) := by
    simpa only [inter_comm] using hα
  have hβ' : IsPLHomeomorphOn β (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) (L ∩ N) := by
    simpa only [inter_comm] using hβ
  obtain ⟨γ, hγ, hγbd⟩ := exists_isPLHomeomorphOn_Icc_of_stdSimplex_one hα'
    (W := r '' stdSimplexBoundary 2) (by rw [← hαbd, inter_comm N J])
  obtain ⟨δ, hδ, hδbd⟩ := exists_isPLHomeomorphOn_Icc_of_stdSimplex_one hβ'
    (W := r '' stdSimplexBoundary 2) (by rw [← hβbd, inter_comm N L])
  have hγpoly : IsPolyhedron (J ∩ N) :=
    ((isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hγ).isPolyhedron
  have hδpoly : IsPolyhedron (L ∩ N) :=
    ((isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hδ).isPolyhedron
  obtain ⟨C, σ, hC, hσ⟩ := exists_planar_disk_coordinates ⟨r, hr⟩
  let D := closure (Schoenflies.inside C)
  have hD : IsPLBall 2 D := isPLBall_closure_inside_of_isPLSphere_one hC
  let Γ := σ ∘ γ
  let Δ := σ ∘ δ
  have hΓ : IsPLHomeomorphOn Γ (Icc 0 1) (σ '' (J ∩ N)) :=
    hγ.trans (hσ.restrict hγpoly inter_subset_right)
  have hΔ : IsPLHomeomorphOn Δ (Icc 0 1) (σ '' (L ∩ N)) :=
    hδ.trans (hσ.restrict hδpoly inter_subset_right)
  have hrbdN : r '' stdSimplexBoundary 2 ⊆ N := by
    rintro _ ⟨z, hz, rfl⟩
    exact hr.bijOn.mapsTo hz.1
  have hσbd : σ '' (r '' stdSimplexBoundary 2) = frontier D := by
    rw [← image_comp]
    exact (hr.trans hσ).image_stdSimplexBoundary
  have hΓbd : σ '' (J ∩ N) ∩ frontier D = {Γ 0, Γ 1} := by
    rw [← hσbd, ← hσ.bijOn.injOn.image_inter inter_subset_right hrbdN,
      ← hγbd, image_pair]
    rfl
  have hΔbd : σ '' (L ∩ N) ∩ frontier D = {Δ 0, Δ 1} := by
    rw [← hσbd, ← hσ.bijOn.injOn.image_inter inter_subset_right hrbdN,
      ← hδbd, image_pair]
    rfl
  have hparam : ∀ i, ∃ s ∈ Icc (0 : ℝ) 1, γ s = c i :=
    fun i => hγ.bijOn.surjOn ⟨hcJ i, hcN i⟩
  choose t ht htc using hparam
  have htopen : ∀ i, t i ∈ Ioo (0 : ℝ) 1 := by
    intro i
    have hcnot : c i ∉ r '' stdSimplexBoundary 2 := by
      have h := hBint (hcB i)
      rw [hr.image_openSimplex_stdVertices] at h
      exact h.2
    have hnot0 : t i ≠ 0 := by
      intro h
      apply hcnot
      rw [← htc i, h]
      exact (hγbd.subset (by simp)).2
    have hnot1 : t i ≠ 1 := by
      intro h
      apply hcnot
      rw [← htc i, h]
      exact (hγbd.subset (by simp)).2
    exact ⟨lt_of_le_of_ne (ht i).1 hnot0.symm, lt_of_le_of_ne (ht i).2 hnot1⟩
  have htne : t 0 ≠ t 1 := by
    intro h
    have heq : c 0 = c 1 := (htc 0).symm.trans ((congrArg γ h).trans (htc 1))
    exact (by decide : (0 : Fin 2) ≠ 1) (hc heq)
  have hΓtrace : σ '' (J ∩ N) ∩ σ '' (L ∩ N) = {Γ (t 0), Γ (t 1)} := by
    rw [← hσ.bijOn.injOn.image_inter inter_subset_right inter_subset_right]
    have heq : (J ∩ N) ∩ (L ∩ N) = N ∩ (J ∩ L) := by ext x; simp only [mem_inter_iff]; tauto
    rw [heq, hNtrace, image_pair]
    simp only [Γ, Function.comp_apply, htc]
  have hsmall : ∀ i, ∃ η : ℝ, 0 < η ∧ η ≤ ε i ∧
      (fun p => (e i p : E)) '' (Ioo (-η) η ×ˢ Ioo (-η) η) ⊆ N := by
    intro i
    apply Topology.OpenPartialHomeomorph.exists_square_image_subset_of_nhdsWithin
      (e i) (hε i) (hsource i)
    rw [hcenter i]
    exact hK.mem_nhdsWithin_of_mem_image_openSimplex K hr hNK (hBint (hcB i))
  choose η hη hηε hηN using hsmall
  have hbox (i : Fin 2) : Ioo (-η i) (η i) ⊆ Ioo (-ε i) (ε i) := fun s hs =>
    ⟨lt_of_le_of_lt (neg_le_neg (hηε i)) hs.1, lt_of_lt_of_le hs.2 (hηε i)⟩
  have hflat : ∀ i, ∃ d : OpenPartialHomeomorph (ℝ × ℝ) E2,
      d.source = Ioo (-η i) (η i) ×ˢ Ioo (-η i) (η i) ∧
      (∀ p, d p = σ (e i p)) ∧
      ∀ p ∈ Ioo (-η i) (η i) ×ˢ Ioo (-η i) (η i), ∀ A ⊆ N,
        d p ∈ σ '' A ↔ (e i p : E) ∈ A := by
    intro i
    exact hσ.exists_surface_chart_in_planar_coordinates (e i) (isOpen_Ioo.prod isOpen_Ioo)
      (fun p hp => hsource i ⟨hbox i hp.1, hbox i hp.2⟩) (hηN i)
  choose d hd hdeq hdmem using hflat
  have hdcenter : ∀ i, d i (0, 0) = Γ (t i) := by
    intro i
    rw [hdeq i, hcenter i]
    simp only [Γ, Function.comp_apply, htc]
  have hdcurve : ∀ i, ∀ p ∈ Ioo (-η i) (η i) ×ˢ Ioo (-η i) (η i),
      d i p ∈ σ '' (L ∩ N) ↔ p.2 = 0 := by
    intro i p hp
    rw [hdmem i p hp (L ∩ N) inter_subset_right]
    exact (and_iff_left (hηN i ⟨p, hp, rfl⟩)).trans
      (hsecond i p ⟨hbox i hp.1, hbox i hp.2⟩)
  have hdaxis : ∀ i, ∀ s ∈ Ioo (-η i) (η i), d i (0, s) ∈ σ '' (J ∩ N) := by
    intro i s hs
    have hzero : (0 : ℝ) ∈ Ioo (-η i) (η i) := ⟨neg_neg_of_pos (hη i), hη i⟩
    rw [hdmem i (0, s) ⟨hzero, hs⟩ (J ∩ N) inter_subset_right]
    exact ⟨(hfirst i (0, s) ⟨hbox i hzero, hbox i hs⟩).mpr rfl,
      hηN i ⟨(0, s), ⟨hzero, hs⟩, rfl⟩⟩
  obtain ⟨A, hA, hAD, hAside, hA₀, hA₁, h₀L, h₁L⟩ :=
    exists_side_disk_of_unordered_charts hD hΓ
      ((image_mono inter_subset_right).trans hσ.image_eq.subset) hΓbd hΔ
      ((image_mono inter_subset_right).trans hσ.image_eq.subset) hΔbd t htopen htne hΓtrace
      d η hη (fun i => (hd i).symm.subset) hdcenter hdcurve hdaxis
  let g := Function.invFunOn σ N
  have hg : IsPLHomeomorphOn g A (g '' A) := hσ.symm.restrict hA.isPolyhedron hAD
  obtain ⟨a, ha⟩ := hA
  have hga : IsPLHomeomorphOn (g ∘ a) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (g '' A) := ha.trans hg
  have hgAN : g '' A ⊆ N := (image_mono hAD).trans hσ.symm.image_eq.subset
  have hgabd : (g ∘ a) '' stdSimplexBoundary 2 = g '' frontier A := by
    rw [image_comp, ha.image_stdSimplexBoundary]
  have hinv (x : E) (hx : x ∈ N) : g (σ x) = x := hσ.bijOn.invOn_invFunOn.1 hx
  have hγN (s : ℝ) (hs : s ∈ Icc 0 1) : γ s ∈ N := (hγ.bijOn.mapsTo hs).2
  have hbackside : (g '' A) ∩ (L ∪ r '' stdSimplexBoundary 2) ⊆
      (g ∘ a) '' stdSimplexBoundary 2 := by
    rintro x ⟨hxA, hx⟩
    obtain ⟨y, hy, rfl⟩ := hxA
    rw [hgabd]
    refine ⟨y, hAside ⟨hy, ?_⟩, rfl⟩
    have hgyN : g y ∈ N := hgAN ⟨y, hy, rfl⟩
    have hσgy : σ (g y) = y := hσ.bijOn.invOn_invFunOn.2 (hAD hy)
    rcases hx with hxL | hxBd
    · exact Or.inl ⟨g y, ⟨hxL, hgyN⟩, hσgy⟩
    · exact Or.inr (hσbd.subset ⟨g y, hxBd, hσgy⟩)
  have hback₀ : γ 0 ∈ (g ∘ a) '' stdSimplexBoundary 2 := by
    rw [hgabd]
    exact ⟨Γ 0, hA₀, hinv _ (hγN 0 (by norm_num))⟩
  have hback₁ : γ 1 ∈ (g ∘ a) '' stdSimplexBoundary 2 := by
    rw [hgabd]
    exact ⟨Γ 1, hA₁, hinv _ (hγN 1 (by norm_num))⟩
  have hγ₀L : γ 0 ∉ L := fun h => h₀L ⟨γ 0, ⟨h, hγN 0 (by norm_num)⟩, rfl⟩
  have hγ₁L : γ 1 ∉ L := fun h => h₁L ⟨γ 1, ⟨h, hγN 1 (by norm_num)⟩, rfl⟩
  obtain ⟨H, hH, hfix, hHN, hafter⟩ := hK.exists_crosscut_slide_of_side_disk K hr hNK hJK
    hγ hγbd.symm hga hgAN hbackside hback₀ hback₁ hγ₀L hγ₁L
  refine ⟨N, r, H, hr, hNKΩ, hBint, hH, hfix, hHN, hafter.trans ?_, hNtrace, hafter⟩
  ext x
  constructor
  · rintro ⟨⟨hxJ, hxN⟩, hxL⟩
    exact ⟨⟨hxJ, hxL⟩, fun h => hxN (hNtrace.symm.subset h).1⟩
  · rintro ⟨⟨hxJ, hxL⟩, hx⟩
    exact ⟨⟨hxJ, fun hxN => hx (hNtrace.subset ⟨hxN, hxJ, hxL⟩)⟩, hxL⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end RawBigonSlide

section BoundaryBigonSlide

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_boundary_crosscut_slide
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {N A J L : Set E}
    {n a : (Fin 3 → ℝ) → E} (hn : IsPLHomeomorphOn n (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) N)
    (hNB : N ⊆ (boundaryComplex 3 K).space) (hJB : J ⊆ (boundaryComplex 3 K).space)
    {γ : ℝ → E} (hγ : IsPLHomeomorphOn γ (Icc 0 1) (J ∩ N))
    (hends : (J ∩ N) ∩ n '' stdSimplexBoundary 2 = {γ 0, γ 1})
    (ha : IsPLHomeomorphOn a (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) A) (hAN : A ⊆ N)
    (hside : A ∩ (L ∪ n '' stdSimplexBoundary 2) ⊆ a '' stdSimplexBoundary 2)
    (h₀ : γ 0 ∈ a '' stdSimplexBoundary 2) (h₁ : γ 1 ∈ a '' stdSimplexBoundary 2)
    (h₀L : γ 0 ∉ L) (h₁L : γ 1 ∉ L) :
    ∃ F : E → E, IsPLHomeomorphOn F K.space K.space ∧
      EqOn F id (closure ((boundaryComplex 3 K).space \ N)) ∧ F '' N = N ∧
      F '' J ∩ L = (J \ N) ∩ L := by
  classical
  let B := boundaryComplex 3 K
  let _ : Finite B.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  have hB := isCombinatorialManifold_boundaryComplex K hK
  obtain ⟨H, hH, hfix, hHN, htrace⟩ := hB.exists_crosscut_slide_of_side_disk B hn hNB hJB
    hγ hends ha hAN hside h₀ h₁ h₀L h₁L
  obtain ⟨F, hF, hFH⟩ :=
    hK.exists_boundary_extension_of_disk_support K hn hNB hH hfix hHN
  have hCB : closure (B.space \ N) ⊆ B.space :=
    closure_minimal sdiff_subset (isPolyhedron_space B).isClosed
  exact ⟨F, hF, (hFH.mono hCB).trans hfix, (hFH.mono hNB).image_eq.trans hHN,
    (congrArg (· ∩ L) (hFH.mono hJB).image_eq).trans htrace⟩

theorem strict_intersection_decrease_of_deleted_trace
    {X : Type*} {J L N : Set X} {F : X → X}
    (htrace : F '' J ∩ L = (J \ N) ∩ L) (hfinite : (J ∩ L).Finite)
    (hne : (J ∩ L ∩ N).Nonempty) : (F '' J ∩ L).ncard < (J ∩ L).ncard := by
  rw [htrace]
  apply ncard_lt_ncard (s := (J \ N) ∩ L) (t := J ∩ L) ?_ hfinite
  refine ssubset_iff_subset_ne.mpr ⟨fun _ hx => ⟨hx.1.1, hx.2⟩, ?_⟩
  intro heq
  obtain ⟨x, hxJL, hxN⟩ := hne
  exact (heq.symm.subset hxJL).1.2 hxN

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_boundary_raw_bigon_slide
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {B Ω J L : Set E}
    (hB : IsPLBall 2 B) (hBK : B ⊆ (boundaryComplex 3 K).space)
    (hΩ : IsOpen Ω) (hBΩ : B ⊆ Ω) (hJ : IsPLSphere 1 J) (hL : IsPLSphere 1 L)
    (hJK : J ⊆ (boundaryComplex 3 K).space) (hLK : L ⊆ (boundaryComplex 3 K).space)
    (hBJ : IsPLBall 1 (B ∩ J)) (hBL : IsPLBall 1 (B ∩ L))
    (c : Fin 2 → E) (hc : Function.Injective c) (htrace : B ∩ (J ∩ L) = {c 0, c 1})
    (e : Fin 2 → OpenPartialHomeomorph (ℝ × ℝ) (boundaryComplex 3 K).space)
    (ε : Fin 2 → ℝ) (hε : ∀ i, 0 < ε i)
    (hsource : ∀ i, Ioo (-ε i) (ε i) ×ˢ Ioo (-ε i) (ε i) ⊆ (e i).source)
    (hcenter : ∀ i, (e i (0, 0) : E) = c i)
    (hfirst : ∀ i, ∀ p ∈ Ioo (-ε i) (ε i) ×ˢ Ioo (-ε i) (ε i),
      (e i p : E) ∈ J ↔ p.1 = 0)
    (hsecond : ∀ i, ∀ p ∈ Ioo (-ε i) (ε i) ×ˢ Ioo (-ε i) (ε i),
      (e i p : E) ∈ L ↔ p.2 = 0) :
    ∃ (N : Set E) (r : (Fin 3 → ℝ) → E) (F : E → E),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) N ∧
      N ⊆ (boundaryComplex 3 K).space ∩ Ω ∧ B ⊆ r '' Analysis.Convex.openSimplex (stdVertices 1) ∧
      IsPLHomeomorphOn F K.space K.space ∧
      EqOn F id (closure ((boundaryComplex 3 K).space \ N)) ∧ F '' N = N ∧
      F '' J ∩ L = (J ∩ L) \ {c 0, c 1} ∧ N ∩ (J ∩ L) = {c 0, c 1} ∧
      F '' J ∩ L = (J \ N) ∩ L := by
  classical
  let S := boundaryComplex 3 K
  let _ : Finite S.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  have hS := isCombinatorialManifold_boundaryComplex K hK
  obtain ⟨N, r, H, hr, hNS, hBN, hH, hfix, hHN, htrace', hNtrace, hafter⟩ :=
    hS.exists_raw_bigon_slide S hB hBK hΩ hBΩ hJ hL hJK hLK hBJ hBL c hc htrace
      e ε hε hsource hcenter hfirst hsecond
  have hNB := hNS.trans inter_subset_left
  obtain ⟨F, hF, hFH⟩ :=
    hK.exists_boundary_extension_of_disk_support K hr hNB hH hfix hHN
  have hCS : closure (S.space \ N) ⊆ S.space :=
    closure_minimal sdiff_subset (isPolyhedron_space S).isClosed
  exact ⟨N, r, F, hr, hNS, hBN, hF, (hFH.mono hCS).trans hfix,
    (hFH.mono hNB).image_eq.trans hHN,
    (congrArg (· ∩ L) (hFH.mono hJK).image_eq).trans htrace', hNtrace,
    (congrArg (· ∩ L) (hFH.mono hJK).image_eq).trans hafter⟩

theorem intersection_count_of_deleted_pair
    {X : Type*} {J L : Set X} {F : X → X} {p q : X} (hpq : p ≠ q)
    (hp : p ∈ J ∩ L) (hq : q ∈ J ∩ L)
    (htrace : F '' J ∩ L = (J ∩ L) \ {p, q}) (hfinite : (J ∩ L).Finite) :
    (F '' J ∩ L).ncard + 2 = (J ∩ L).ncard := by
  rw [htrace, ← ncard_pair hpq]
  exact ncard_sdiff_add_ncard_of_subset (pair_subset hp hq) hfinite

end DifferentialGeometry.Topology.PiecewiseLinear
end BoundaryBigonSlide

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsPLHomeomorphOn.restrict_boundary_complex_of_selfmap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    {H : E → E} (hH : IsPLHomeomorphOn H K.space K.space) :
    IsPLHomeomorphOn H (boundaryComplex (n + 1) K).space
      (boundaryComplex (n + 1) K).space := by
  let _ : Finite (boundaryComplex (n + 1) K).faces :=
    (boundaryComplex_faces_finite (n + 1) K).to_subtype
  have h := hH.restrict (isPolyhedron_space (boundaryComplex (n + 1) K))
    (boundaryComplex_space_subset (n + 1) K)
  rwa [← boundaryComplex_space_of_isPLHomeomorphOn K K hK hH] at h

open Classical in
theorem IsCylindricalDiagram.isPLHomeomorphOn_lateral_of_volume_selfmap
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (D : Geometry.SimplicialComplex ℝ E) (K : Geometry.SimplicialComplex ℝ F)
    [Finite D.faces] [Finite K.faces] (hD : IsPLBall 2 D.space)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hdim : Module.finrank ℝ F = 3)
    {f : E × ℝ → F} (hf : IsCylindricalDiagram f D.space K.space)
    {H : F → F} (hH : IsPLHomeomorphOn H K.space K.space) :
    IsPLHomeomorphOn H (f '' ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1))
      (f '' ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1)) := by
  rw [hf.image_side_eq_boundaryComplex D K hD hK hdim]
  exact hH.restrict_boundary_complex_of_selfmap K hK

open Classical in
theorem IsCylindricalDiagram.meridian_trace_eq_rim_trace
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (D : Geometry.SimplicialComplex ℝ E) (K : Geometry.SimplicialComplex ℝ F)
    [Finite D.faces] [Finite K.faces] (hD : IsPLBall 2 D.space)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hdim : Module.finrank ℝ F = 3)
    {f : E × ℝ → F} (hf : IsCylindricalDiagram f D.space K.space)
    {J : Set F} (hJB : J ⊆ (boundaryComplex 3 K).space)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    J ∩ f '' (D.space ×ˢ {r}) = J ∩ f '' ((boundaryComplex 2 D).space ×ˢ {r}) := by
  have hside := hf.boundary D hD.isCombinatorialManifoldWithBoundary
  have hmeet : (boundaryComplex 3 K).space ∩ f '' (D.space ×ˢ {r}) =
      f '' ((boundaryComplex 2 D).space ×ˢ {r}) := by
    rw [← hf.image_side_eq_boundaryComplex D K hD hK hdim]
    exact hf.image_subcylinder_inter_slice (boundaryComplex_space_subset 2 D)
      hside.image_top_eq_bottom hr
  ext y
  exact ⟨fun hy => ⟨hy.1, hmeet.subset ⟨hJB hy.1, hy.2⟩⟩,
    fun hy => ⟨hy.1, (hmeet.symm.subset hy.2).2⟩⟩

open Classical in
theorem IsCombinatorialManifoldWithBoundary.meridian_class_of_volume_selfmap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {J : Set E} (hJ : IsPLSphere 1 J)
    (hJB : J ⊆ (boundaryComplex 3 K).space)
    (hnull : (⟨inclusion (hJB.trans (boundaryComplex_space_subset 3 K)),
      continuous_inclusion _⟩ : C(J, K.space)).Nullhomotopic)
    (hess : ¬(⟨inclusion hJB, continuous_inclusion hJB⟩ :
      C(J, (boundaryComplex 3 K).space)).Nullhomotopic)
    {H : E → E} (hH : IsPLHomeomorphOn H K.space K.space) :
    ∃ hnew : H '' J ⊆ (boundaryComplex 3 K).space, IsPLSphere 1 (H '' J) ∧
      (⟨inclusion (hnew.trans (boundaryComplex_space_subset 3 K)),
        continuous_inclusion _⟩ : C(H '' J, K.space)).Nullhomotopic ∧
      ¬(⟨inclusion hnew, continuous_inclusion hnew⟩ :
        C(H '' J, (boundaryComplex 3 K).space)).Nullhomotopic := by
  have hHB := hH.restrict_boundary_complex_of_selfmap K hK
  have hnew : H '' J ⊆ (boundaryComplex 3 K).space :=
    (image_mono hJB).trans hHB.image_eq.subset
  refine ⟨hnew, hJ.of_isPLHomeomorphOn (hHB.restrict hJ.isPolyhedron hJB),
    hH.nullhomotopic_inclusion_of_image (hJB.trans (boundaryComplex_space_subset 3 K))
      (hnew.trans (boundaryComplex_space_subset 3 K)) rfl hnull, ?_⟩
  exact fun h => hess ((hHB.nullhomotopic_inclusion_iff_of_image hJB hnew rfl).mpr h)

theorem remaining_meridian_trace_finite_and_strict
    {X : Type*} {J L N : Set X} {H : X → X} {p q : X}
    (hpq : p ≠ q) (hfinite : (J ∩ L).Finite)
    (hNtrace : N ∩ (J ∩ L) = {p, q})
    (htrace : H '' J ∩ L = (J ∩ L) \ {p, q}) :
    (H '' J ∩ L).Finite ∧ (H '' J ∩ L).ncard + 2 = (J ∩ L).ncard ∧
      (H '' J ∩ L).ncard < (J ∩ L).ncard := by
  have hp : p ∈ J ∩ L := (hNtrace.symm.subset (Or.inl rfl)).2
  have hq : q ∈ J ∩ L := (hNtrace.symm.subset (Or.inr rfl)).2
  have hcount := intersection_count_of_deleted_pair hpq hp hq htrace hfinite
  exact ⟨by rw [htrace]; exact hfinite.sdiff, hcount, by omega⟩

theorem remaining_meridian_axis_charts_of_supported_slide
    {X : Type*} [TopologicalSpace X] {S N J L R : Set X} {H : X → X}
    (hJ : J ⊆ S) (hN : IsClosed N) (hHN : MapsTo H N N)
    (hfix : EqOn H id (closure (S \ N)))
    (hNR : N ∩ (J ∩ L) ⊆ R) (htrace : H '' J ∩ L = (J ∩ L) \ R)
    (haxes : ∀ x ∈ J ∩ L, ∃ (e : OpenPartialHomeomorph (ℝ × ℝ) S) (ε : ℝ),
      0 < ε ∧ (e (0, 0) : X) = x ∧ Ioo (-ε) ε ×ˢ Ioo (-ε) ε ⊆ e.source ∧
      ∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε,
        ((e p : X) ∈ J ↔ p.1 = 0) ∧ ((e p : X) ∈ L ↔ p.2 = 0)) :
    ∀ x ∈ H '' J ∩ L, ∃ (e : OpenPartialHomeomorph (ℝ × ℝ) S) (ε : ℝ),
      0 < ε ∧ (e (0, 0) : X) = x ∧ Ioo (-ε) ε ×ˢ Ioo (-ε) ε ⊆ e.source ∧
      ∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε,
        ((e p : X) ∈ H '' J ↔ p.1 = 0) ∧ ((e p : X) ∈ L ↔ p.2 = 0) := by
  intro x hx
  obtain ⟨e, ε, hε, he0, hes, he⟩ := haxes x (htrace.subset hx).1
  obtain ⟨η, hη, -, hηs, hηaxes⟩ :=
    OpenPartialHomeomorph.exists_remaining_axis_chart_of_supported_slide
      hJ hN hHN hfix hNR htrace e hε hes
      (fun p hp => (he p hp).1) (fun p hp => (he p hp).2) (he0.symm ▸ hx)
  exact ⟨e, η, hη, he0, hηs, hηaxes⟩

theorem IsCylindricalDiagram.height_germs_after_supported_slide
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × ℝ → F} {P : Set E} {S B N J R : Set F} {H : F → F}
    (hf : IsCylindricalDiagram f P S) (hJB : J ⊆ B) (hN : IsClosed N)
    (hHN : MapsTo H N N) (hfix : EqOn H id (closure (B \ N)))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hNR : N ∩ (J ∩ f '' (P ×ˢ {r})) ⊆ R)
    (htrace : H '' J ∩ f '' (P ×ˢ {r}) = (J ∩ f '' (P ×ˢ {r})) \ R)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hgerms : ∀ x ∈ P, f (x, r) ∈ J →
      (x, r) ∈ closure (((P ×ˢ Icc a b) ∩ f ⁻¹' J) ∩ {y | y.2 < r}) ∧
        (x, r) ∈ closure (((P ×ˢ Icc a b) ∩ f ⁻¹' J) ∩ {y | r < y.2})) :
    ∀ x ∈ P, f (x, r) ∈ H '' J →
      (x, r) ∈ closure (((P ×ˢ Icc a b) ∩ f ⁻¹' (H '' J)) ∩ {y | y.2 < r}) ∧
        (x, r) ∈ closure (((P ×ˢ Icc a b) ∩ f ⁻¹' (H '' J)) ∩ {y | r < y.2}) := by
  intro x hxP hxJ
  have hxtrace : f (x, r) ∈ H '' J ∩ f '' (P ×ˢ {r}) :=
    ⟨hxJ, (x, r), ⟨hxP, rfl⟩, rfl⟩
  have hxold := htrace.subset hxtrace
  have hxN : f (x, r) ∉ N := fun hxN => hxold.2 (hNR ⟨hxN, hxold.1⟩)
  obtain ⟨hlo, hhi⟩ := hgerms x hxP hxold.1.1
  have hcont := hf.isPiecewiseAffineOn.continuousOn (x, r) ⟨hxP, hr⟩
  have hsub (T : Set (E × ℝ)) : (P ×ˢ Icc a b) ∩ T ⊆ P ×ˢ Icc (0 : ℝ) 1 :=
    fun _ hy => ⟨hy.1.1, ha.trans hy.1.2.1, hy.1.2.2.trans hb⟩
  constructor
  · rw [inter_right_comm]
    apply (mem_closure_inter_pullback_image_iff_of_closed_support hJB hN hHN hfix
      ((P ×ˢ Icc a b) ∩ {y | y.2 < r}) (hcont.mono (hsub _)) hxN).mpr
    simpa only [inter_right_comm] using hlo
  · rw [inter_right_comm]
    apply (mem_closure_inter_pullback_image_iff_of_closed_support hJB hN hHN hfix
      ((P ×ˢ Icc a b) ∩ {y | r < y.2}) (hcont.mono (hsub _)) hxN).mpr
    simpa only [inter_right_comm] using hhi

end DifferentialGeometry.Topology.PiecewiseLinear
