module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.PartitionOfUnity
public import Mathlib.Topology.NatEmbedding
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.Subpath
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalLocalChart
public import DifferentialGeometry.Topology.PiecewiseLinear.LateralAnnulusLevels
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPath
public import DifferentialGeometry.Topology.PiecewiseLinear.BallFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.PLDiskTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.Product

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem ContinuousWithinAt.exists_symmetric_interval_mapsTo
    {A : Type*} [TopologicalSpace A] {γ : ℝ → A} {B N : Set A} {d : ℝ}
    (hd : 0 < d) (hγ : ContinuousWithinAt γ (Icc (-d) d) 0)
    (hB : MapsTo γ (Icc (-d) d) B) (hN : N ∈ 𝓝[B] (γ 0)) :
    ∃ e : ℝ, 0 < e ∧ e ≤ d ∧ MapsTo γ (Icc (-e) e) N := by
  have hpre := (hγ.tendsto_nhdsWithin hB) hN
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds (by linarith : -d < 0) hd)] at hpre
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨min d (r / 2), lt_min hd (by linarith), min_le_left _ _, ?_⟩
  intro t ht
  apply hrN
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  have he := min_le_right d (r / 2)
  constructor <;> linarith [ht.1, ht.2]

theorem exists_short_seam_matching_after_uniform_circle_correction
    {A Q E : Type*} [TopologicalSpace A]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set Q} {R W : Set E} {B N : Set A} {d : ℝ} (hd : 0 < d)
    {κ : Q × A → E} {γ : ℝ → A} {ρ : Q × ℝ → E} {H₀ H₁ : E → E} {ν : Q → Q}
    (hγ : ContinuousWithinAt γ (Icc (-d) d) 0) (hB : MapsTo γ (Icc (-d) d) B)
    (hN : N ∈ 𝓝[B] (γ 0)) (hH₀ : IsPLHomeomorphOn H₀ R R)
    (hH₁ : IsPLHomeomorphOn H₁ R R) (hν : IsPLHomeomorphOn ν C C)
    (hρ : IsPLHomeomorphOn ρ (C ×ˢ Icc (-d) d) W)
    (hmatch : ∀ z ∈ C, ∀ t ∈ Icc (-d) d, H₀ (κ (z, γ t)) = ρ (z, t))
    (hact : ∀ z ∈ C, ∀ p ∈ N, H₁ (H₀ (κ (z, p))) = H₀ (κ (ν z, p))) :
    ∃ e : ℝ, 0 < e ∧ e ≤ d ∧ IsPLHomeomorphOn (H₁ ∘ H₀) R R ∧
      IsPLHomeomorphOn (ρ ∘ Prod.map ν id) (C ×ˢ Icc (-d) d) W ∧
      (∀ z ∈ C, ∀ t ∈ Icc (-e) e, (H₁ ∘ H₀) (κ (z, γ t)) = ρ (ν z, t)) ∧
      ∀ T : Set ℝ, (ρ ∘ Prod.map ν id) '' (C ×ˢ T) = ρ '' (C ×ˢ T) := by
  obtain ⟨e, he, hed, heN⟩ :=
    ContinuousWithinAt.exists_symmetric_interval_mapsTo hd hγ hB hN
  refine ⟨e, he, hed, hH₀.trans hH₁,
    (hν.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans hρ, ?_, ?_⟩
  · intro z hz t ht
    exact (hact z hz (γ t) (heN ht)).trans
      (hmatch (ν z) (hν.bijOn.mapsTo hz) t
        (Icc_subset_Icc (neg_le_neg hed) hed ht))
  · intro T
    rw [image_comp, prodMap_image_prod, hν.image_eq, image_id]

end DifferentialGeometry.Topology.PiecewiseLinear

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsPLHomeomorphOn.seam_base_arc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {θ : ℝ × ℝ → E}
    (hθ : IsPLHomeomorphOn θ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) K.space)
    {e : ℝ} (he1 : e ≤ 1) :
    let γ := fun t : ℝ => θ (t / 2 + 1 / 2, 0)
    IsPLHomeomorphOn γ (Icc (-e) e) (γ '' Icc (-e) e) ∧
      γ '' Icc (-e) e ⊆ (boundaryComplex 2 K).space := by
  let I := Icc (-e / 2 + 1 / 2) (e / 2 + 1 / 2)
  have hI : I ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hη : IsPLHomeomorphOn (fun t : ℝ => t / 2 + 1 / 2) (Icc (-e) e) I := by
    simpa only [I, div_eq_mul_inv, mul_comm, one_mul] using
      (isPLHomeomorphOn_mul_add_Icc (m := (1 / 2 : ℝ)) (c := 1 / 2)
        (a := -e) (b := e) (by norm_num) rfl rfl)
  have hθ' := hθ.restrict (isHPolytope_Icc.isPolyhedron.prod
    (isHPolytope_singleton (0 : ℝ)).isPolyhedron)
    (prod_mono hI (singleton_subset_iff.mpr (by norm_num)))
  have hγ := (hη.trans
    (isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_prod_const (0 : ℝ))).trans hθ'
  have hbd : θ '' frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =
      (boundaryComplex 2 K).space := by
    obtain ⟨q, hq⟩ := isPLBall_unit_square
    rw [← hq.image_stdSimplexBoundary_eq_frontier_real_prod, ← image_comp]
    exact (hq.trans hθ).image_stdSimplexBoundary_eq_boundaryComplex K rfl
  refine ⟨hγ.image_eq.symm ▸ hγ, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  apply hbd.subset
  refine ⟨(t / 2 + 1 / 2, 0), ?_, rfl⟩
  rw [frontier_prod_eq, isClosed_Icc.closure_eq, frontier_Icc (zero_le_one' ℝ)]
  refine Or.inl ⟨?_, by simp⟩
  constructor <;> linarith [ht.1, ht.2]

theorem IsCylindricalDiagram.base_side_of_corrected_seam_matching
    {E F Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P A : Set E} {R : Set F} {C : Set Q} {T : Set ℝ}
    {g : E × ℝ → F} (hg : IsCylindricalDiagram g P R)
    (hends : ∀ p ∈ P, g (p, 0) = g (p, 1)) (hAP : A ⊆ P)
    {H : F → F} (hH : InjOn H R) (hHA : H '' (g '' (A ×ˢ Icc (0 : ℝ) 1)) =
      g '' (A ×ˢ Icc (0 : ℝ) 1))
    {κ : Q × E → F} {ν : Q → Q} {ρ : Q × ℝ → F} {γ : ℝ → E} {z : Q}
    (hνz : ν z ∈ C) (hγ : MapsTo γ T P)
    (hκ : ∀ p ∈ P, κ (z, p) = g (p, 0))
    (hmatch : ∀ t ∈ T, H (κ (z, γ t)) = ρ (ν z, t))
    (hside : ρ '' (C ×ˢ T) ⊆ g '' (A ×ˢ Icc (0 : ℝ) 1)) : MapsTo γ T A := by
  intro t ht
  have hx : (γ t, (0 : ℝ)) ∈ P ×ˢ Icc (0 : ℝ) 1 := ⟨hγ ht, by norm_num⟩
  have hmem : H (g (γ t, 0)) ∈ g '' (A ×ˢ Icc (0 : ℝ) 1) := by
    rw [← hκ (γ t) (hγ ht), hmatch t ht]
    exact hside ⟨(ν z, t), ⟨hνz, ht⟩, rfl⟩
  obtain ⟨y, hy, heq⟩ := hHA.symm.subset hmem
  have hyR : y ∈ R := hg.image_eq.subset (image_mono (prod_mono_left hAP) hy)
  have heq' := hH hyR (hg.image_eq.subset (mem_image_of_mem g hx)) heq
  exact (hg.mem_image_base_iff_of_equal_ends hends hx hAP).mp (heq' ▸ hy)

theorem ContinuousWithinAt.exists_common_disjoint_symmetric_arcs
    {E : Type*} [TopologicalSpace E] [T2Space E] {γ₀ γ₁ : ℝ → E} {e₀ e₁ : ℝ}
    (he₀ : 0 < e₀) (he₁ : 0 < e₁)
    (hγ₀ : ContinuousWithinAt γ₀ (Icc (-e₀) e₀) 0)
    (hγ₁ : ContinuousWithinAt γ₁ (Icc (-e₁) e₁) 0) (hne : γ₀ 0 ≠ γ₁ 0) :
    ∃ d : ℝ, 0 < d ∧ d ≤ e₀ ∧ d ≤ e₁ ∧
      Disjoint (γ₀ '' Icc (-d) d) (γ₁ '' Icc (-d) d) := by
  obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := t2_separation hne
  obtain ⟨d₀, hd₀, hd₀e, hγ₀U⟩ := ContinuousWithinAt.exists_symmetric_interval_mapsTo he₀ hγ₀
    (mapsTo_univ _ _) (by simpa only [nhdsWithin_univ] using hU.mem_nhds hxU)
  obtain ⟨d₁, hd₁, hd₁e, hγ₁V⟩ := ContinuousWithinAt.exists_symmetric_interval_mapsTo he₁ hγ₁
    (mapsTo_univ _ _) (by simpa only [nhdsWithin_univ] using hV.mem_nhds hxV)
  refine ⟨min d₀ d₁, lt_min hd₀ hd₁, (min_le_left _ _).trans hd₀e,
    (min_le_right _ _).trans hd₁e, hUV.mono ?_ ?_⟩
  · exact (image_mono (Icc_subset_Icc (neg_le_neg (min_le_left _ _))
      (min_le_left _ _))).trans hγ₀U.image_subset
  · exact (image_mono (Icc_subset_Icc (neg_le_neg (min_le_right _ _))
      (min_le_right _ _))).trans hγ₁V.image_subset

open Classical in
theorem IsCylindricalDiagram.signed_sides_of_seam_matching
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P A B : Set E} {R : Set F} {g : E × ℝ → F}
    (hg : IsCylindricalDiagram g P R) (hends : ∀ p ∈ P, g (p, 0) = g (p, 1))
    (hAP : A ⊆ P) (hBP : B ⊆ P)
    {H : F → F} (hH : InjOn H R)
    (hHA : H '' (g '' (A ×ˢ Icc (0 : ℝ) 1)) = g '' (A ×ˢ Icc (0 : ℝ) 1))
    (hHB : H '' (g '' (B ×ˢ Icc (0 : ℝ) 1)) = g '' (B ×ˢ Icc (0 : ℝ) 1))
    {θ : ℝ × ℝ → E}
    (hθ : IsPLHomeomorphOn θ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) P)
    {κ : (Fin 3 → ℝ) × E → F} {ν : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ρ : (Fin 3 → ℝ) × ℝ → F} {d e s : ℝ}
    (hde : d ≤ e) (hes : e ≤ s) (he1 : e ≤ 1)
    (hκ : ∀ p ∈ P, ∀ t ∈ Icc (0 : ℝ) 1, κ (stdTriangleLoop t, p) = g (p, t))
    (hν : MapsTo ν (stdSimplexBoundary 2) (stdSimplexBoundary 2))
    (hmatch : ∀ z ∈ stdSimplexBoundary 2, ∀ t ∈ Icc (-e) e,
      H (κ (z, θ (t / 2 + 1 / 2, 0))) = ρ (ν z, t))
    (hpos : ρ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) s) ⊆
      g '' (A ×ˢ Icc (0 : ℝ) 1))
    (hneg : ρ '' (stdSimplexBoundary 2 ×ˢ Icc (-s) 0) ⊆
      g '' (B ×ˢ Icc (0 : ℝ) 1)) :
    (fun t : ℝ => θ (t / 2 + 1 / 2, 0)) '' Icc 0 d ⊆ A ∧
      (fun t : ℝ => θ (t / 2 + 1 / 2, 0)) '' Icc (-d) 0 ⊆ B := by
  have hz : stdTriangleLoop 0 ∈ stdSimplexBoundary 2 :=
    stdTriangleLoop_image.subset (mem_image_of_mem _ (by norm_num))
  have hpath {t : ℝ} (ht : t ∈ Icc (-e) e) : θ (t / 2 + 1 / 2, 0) ∈ P := by
    apply hθ.bijOn.mapsTo
    refine ⟨?_, by norm_num⟩
    constructor <;> linarith [ht.1, ht.2]
  have hκzero (p) (hp : p ∈ P) : κ (stdTriangleLoop 0, p) = g (p, 0) :=
    hκ p hp 0 (by norm_num)
  constructor
  · have hsub : Icc (0 : ℝ) d ⊆ Icc (-e) e := by
      intro t ht
      constructor <;> linarith [ht.1, ht.2]
    exact (hg.base_side_of_corrected_seam_matching hends hAP hH hHA
      (hν hz) (fun _ ht => hpath (hsub ht)) hκzero
      (fun t ht => hmatch _ hz t (hsub ht))
      ((image_mono (prod_mono_right (Icc_subset_Icc le_rfl (hde.trans hes)))).trans
        hpos)).image_subset
  · have hsub : Icc (-d) (0 : ℝ) ⊆ Icc (-e) e := by
      intro t ht
      constructor <;> linarith [ht.1, ht.2]
    exact (hg.base_side_of_corrected_seam_matching hends hBP hH hHB
      (hν hz) (fun _ ht => hpath (hsub ht)) hκzero
      (fun t ht => hmatch _ hz t (hsub ht))
      ((image_mono (prod_mono_right (Icc_subset_Icc (neg_le_neg (hde.trans hes)) le_rfl))).trans
        hneg)).image_subset

end DifferentialGeometry.Topology.PiecewiseLinear

end
