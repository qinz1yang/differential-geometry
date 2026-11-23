/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Geometry.Manifold.LocalInvariantProperties
public import Mathlib.Topology.MetricSpace.Contracting
public import DifferentialGeometry.Topology.PiecewiseLinear.ConicalGermExtension
public import DifferentialGeometry.Topology.Compactness.UniformInjectivity
public import DifferentialGeometry.Topology.PiecewiseLinear.PLArcTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.BicollarBands
public import DifferentialGeometry.Topology.PiecewiseLinear.BridgeArcShrinking
public import DifferentialGeometry.Topology.PiecewiseLinear.BridgeDiskBoundaryCollar
public import DifferentialGeometry.Topology.PiecewiseLinear.BridgeDiskTransport
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactMarkedCaps
public import DifferentialGeometry.Topology.PiecewiseLinear.ConeMarkedPrism
public import DifferentialGeometry.Topology.PiecewiseLinear.ConvexPrismBoundaryExtension
public import DifferentialGeometry.Topology.PiecewiseLinear.HeightTriangleStability
public import DifferentialGeometry.Topology.PiecewiseLinear.IntervalHomeomorph
public import DifferentialGeometry.Topology.PiecewiseLinear.MarkedCylindricalBuffer
public import DifferentialGeometry.Topology.PiecewiseLinear.MarkedPrismChain
public import DifferentialGeometry.Topology.PiecewiseLinear.Prism
public import DifferentialGeometry.Topology.PiecewiseLinear.SphericalDiskExtension
public import DifferentialGeometry.Topology.PiecewiseLinear.StandardBoxBridge
public import DifferentialGeometry.Topology.PiecewiseLinear.PLImage
public import DifferentialGeometry.Topology.PiecewiseLinear.StdSimplexCone
public import Mathlib.RingTheory.Finiteness.Prod
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSimplexTopology
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

section PrismCapAdjustment
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem IsPLHomeomorphOn.exists_prism_cap_images_preserving_axis
    (hdim : Module.finrank ℝ E = 2) {P : Set E} (hP : IsHPolytope P)
    {r : (Fin 3 → ℝ) → E} (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P)
    (hp : r (stdCenter 1) ∈ interior P)
    {C D₀ D₁ : Set (EuclideanSpace ℝ (Fin 3))}
    {ρ : E × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hρ : IsPLHomeomorphOn ρ (P ×ˢ Icc (0 : ℝ) 1) C)
    (hD₀ : D₀ ⊆ frontier C) (hD₁ : D₁ ⊆ frontier C) (hdis : Disjoint D₀ D₁)
    {r₀ r₁ : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hr₀ : IsPLHomeomorphOn r₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hr₁ : IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁)
    (hρ0 : ρ (r (stdCenter 1), 0) = r₀ (stdCenter 1))
    (hρ1 : ρ (r (stdCenter 1), 1) = r₁ (stdCenter 1)) :
    ∃ σ : E × ℝ → EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn σ (P ×ˢ Icc (0 : ℝ) 1) C ∧
      σ '' (P ×ˢ {(0 : ℝ)}) = D₀ ∧ σ '' (P ×ˢ {(1 : ℝ)}) = D₁ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, σ (r (stdCenter 1), t) = ρ (r (stdCenter 1), t) := by
  classical
  let Q := P ×ˢ Icc (0 : ℝ) 1
  let v := Function.invFunOn ρ Q
  have hQ : IsHPolytope Q := hP.prod isHPolytope_Icc
  have hPball : IsPLBall 2 P := ⟨r, hr⟩
  have hQball : IsPLBall 3 Q := isPLBall_three_prod hPball (isPLBall_Icc zero_lt_one)
  have hC : IsPLBall 3 C := hQball.of_isPLHomeomorphOn hρ
  have hv : IsPLHomeomorphOn v C Q := hρ.symm
  have hdimQ : Module.finrank ℝ (E × ℝ) = 3 := by
    rw [Module.finrank_prod, hdim]
    simp
  have hQint : (interior Q).Nonempty := by
    refine ⟨(r (stdCenter 1), (1 / 2 : ℝ)), ?_⟩
    rw [interior_prod_eq, interior_Icc]
    exact ⟨hp, by norm_num⟩
  have hS : IsPLSphere 2 (frontier Q) := hQ.isPLSphere_frontier hdimQ hQint
  have hdimF : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
      Module.finrank ℝ (E × ℝ) := by rw [hdimQ]; simp
  have hvfront : v '' frontier C = frontier Q :=
    hv.image_frontier hdimF hC.isPolyhedron.isClosed hQ.isClosed
  have hvD (D : Set (EuclideanSpace ℝ (Fin 3))) (hD : D ⊆ frontier C) :
      v '' D ⊆ frontier Q := (image_mono hD).trans hvfront.subset
  have hv₀ : IsPLHomeomorphOn v D₀ (v '' D₀) :=
    hv.restrict (IsPLBall.isPolyhedron ⟨r₀, hr₀⟩)
      (hD₀.trans hC.isPolyhedron.isClosed.frontier_subset)
  have hv₁ : IsPLHomeomorphOn v D₁ (v '' D₁) :=
    hv.restrict (IsPLBall.isPolyhedron ⟨r₁, hr₁⟩)
      (hD₁.trans hC.isPolyhedron.isClosed.frontier_subset)
  have hvdis : Disjoint (v '' D₀) (v '' D₁) := by
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have heq := hv.bijOn.injOn (hC.isPolyhedron.isClosed.frontier_subset (hD₁ hy))
      (hC.isPolyhedron.isClosed.frontier_subset (hD₀ hx)) hyx
    exact disjoint_left.mp hdis hx (heq ▸ hy)
  have hcap (a : ℝ) : IsPLHomeomorphOn (fun x => (r x, a))
      (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (P ×ˢ {a}) := hr.trans (hP.isPolyhedron.isPLHomeomorphOn_prod_const a)
  have hcapfront : ∀ a ∈ ({0, 1} : Set ℝ), P ×ˢ {a} ⊆ frontier Q := by
    intro a ha z hz
    rw [frontier_prod_eq, hP.isClosed.closure_eq, frontier_Icc zero_le_one]
    exact Or.inl ⟨hz.1, hz.2 ▸ ha⟩
  have hcapdis : Disjoint (P ×ˢ {(0 : ℝ)}) (P ×ˢ {(1 : ℝ)}) := by
    apply disjoint_left.mpr
    rintro z ⟨-, hz0⟩ ⟨-, hz1⟩
    have h01 : (0 : ℝ) = 1 := hz0.symm.trans hz1
    norm_num at h01
  let g₀ := (v ∘ r₀) ∘ Function.invFunOn (fun x => (r x, (0 : ℝ)))
    (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
  have hg₀ : IsPLHomeomorphOn g₀ (P ×ˢ {(0 : ℝ)}) (v '' D₀) :=
    (hcap 0).symm.trans (hr₀.trans hv₀)
  obtain ⟨f, hf, hfg, hfD₁, hfc⟩ :=
    exists_isPLHomeomorphOn_map_disk_pair_eqOn_disk_marked hS hS
      (hPball.of_isPLHomeomorphOn (hP.isPolyhedron.isPLHomeomorphOn_prod_const 0))
      (hcapfront 0 (Or.inl rfl)) (hcap 1) (hr₁.trans hv₁)
      (hcapfront 1 (Or.inr rfl)) (hvD D₁ hD₁) hcapdis hvdis hg₀ (hvD D₀ hD₀)
  have hpΔ : stdCenter 1 ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) :=
    openSimplex_stdVertices_subset_stdSimplex (stdCenter_mem_openSimplex 1)
  have hpP := interior_subset hp
  have hv0 : v (r₀ (stdCenter 1)) = (r (stdCenter 1), 0) := by
    rw [← hρ0]
    exact hρ.bijOn.invOn_invFunOn.1 ⟨hpP, by norm_num⟩
  have hv1 : v (r₁ (stdCenter 1)) = (r (stdCenter 1), 1) := by
    rw [← hρ1]
    exact hρ.bijOn.invOn_invFunOn.1 ⟨hpP, by norm_num⟩
  have hf0 : f (r (stdCenter 1), 0) = (r (stdCenter 1), 0) := by
    rw [hfg (show (r (stdCenter 1), (0 : ℝ)) ∈ P ×ˢ {0} from ⟨hpP, rfl⟩)]
    change v (r₀ (Function.invFunOn (fun x => (r x, (0 : ℝ)))
      (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (r (stdCenter 1), 0))) = _
    rw [(hcap 0).bijOn.invOn_invFunOn.1 hpΔ]
    exact hv0
  have hf1 : f (r (stdCenter 1), 1) = (r (stdCenter 1), 1) := hfc.trans hv1
  obtain ⟨g, hg, hgf, hgp⟩ := exists_isPLHomeomorphOn_prism_fixed_axis hP hp hf hf0 hf1
  have hg₀im : g '' (P ×ˢ {(0 : ℝ)}) = v '' D₀ :=
    (hgf.mono (hcapfront 0 (Or.inl rfl))).image_eq.trans (hfg.image_eq.trans hg₀.image_eq)
  have hg₁im : g '' (P ×ˢ {(1 : ℝ)}) = v '' D₁ :=
    (hgf.mono (hcapfront 1 (Or.inr rfl))).image_eq.trans hfD₁
  have hρv (D : Set (EuclideanSpace ℝ (Fin 3))) (hD : D ⊆ frontier C) :
      ρ '' (v '' D) = D := by
    rw [image_image]
    exact (image_congr fun x hx =>
      hρ.bijOn.invOn_invFunOn.2 (hC.isPolyhedron.isClosed.frontier_subset (hD hx))).trans
        (image_id _)
  refine ⟨ρ ∘ g, hg.trans hρ, ?_, ?_, fun t ht => ?_⟩
  · rw [image_comp, hg₀im, hρv D₀ hD₀]
  · rw [image_comp, hg₁im, hρv D₁ hD₁]
  · change ρ (g (r (stdCenter 1), t)) = ρ (r (stdCenter 1), t)
    rw [hgp t ht]

end DifferentialGeometry.Topology.PiecewiseLinear

end PrismCapAdjustment

section StandardPrismCapAdjustment
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.exists_prism_cap_images_preserving_stdCenter
    {C D₀ D₁ : Set (EuclideanSpace ℝ (Fin 3))}
    {ρ : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hρ : IsPLHomeomorphOn ρ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1) C)
    (hD₀ : D₀ ⊆ frontier C) (hD₁ : D₁ ⊆ frontier C) (hdis : Disjoint D₀ D₁)
    {r₀ r₁ : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hr₀ : IsPLHomeomorphOn r₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hr₁ : IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁)
    (hρ0 : ρ (stdCenter 1, 0) = r₀ (stdCenter 1))
    (hρ1 : ρ (stdCenter 1, 1) = r₁ (stdCenter 1)) :
    ∃ σ : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn σ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1) C ∧
      σ '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ {(0 : ℝ)}) = D₀ ∧
      σ '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ {(1 : ℝ)}) = D₁ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, σ (stdCenter 1, t) = ρ (stdCenter 1, t) := by
  let π : (Fin 3 → ℝ) → ℝ × ℝ := fun x => (x 1, x 2)
  let P : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}
  have hP : IsHPolytope P := isHPolytope_coordinate_triangle
  have hπ : IsPLHomeomorphOn π (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P :=
    isPLHomeomorphOn_triangle_coordinate_projection
  have hp : stdCenter 1 ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) :=
    openSimplex_stdVertices_subset_stdSimplex (stdCenter_mem_openSimplex 1)
  have hc : π (stdCenter 1) ∈ interior P := stdCenter_mem_interior_coordinate_triangle
  let φ := ρ ∘ Prod.map (Function.invFunOn π (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))) (id : ℝ → ℝ)
  have hI : IsPLHomeomorphOn (id : ℝ → ℝ) (Icc 0 1) (Icc 0 1) :=
    isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id
  have hφ : IsPLHomeomorphOn φ (P ×ˢ Icc (0 : ℝ) 1) C :=
    (hπ.symm.prodMap hI).trans hρ
  have hφp (t : ℝ) : φ (π (stdCenter 1), t) = ρ (stdCenter 1, t) := by
    change ρ (Function.invFunOn π (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (π (stdCenter 1)), t) = _
    rw [hπ.bijOn.invOn_invFunOn.1 hp]
  obtain ⟨τ, hτ, hτ0, hτ1, hτp⟩ :=
    IsPLHomeomorphOn.exists_prism_cap_images_preserving_axis
      (by simp [Module.finrank_prod]) hP hπ hc hφ hD₀ hD₁ hdis hr₀ hr₁
      ((hφp 0).trans hρ0) ((hφp 1).trans hρ1)
  refine ⟨τ ∘ Prod.map π id, (hπ.prodMap hI).trans hτ, ?_, ?_, fun t ht => ?_⟩
  · rw [image_comp, prodMap_image_prod, hπ.image_eq, image_id]
    exact hτ0
  · rw [image_comp, prodMap_image_prod, hπ.image_eq, image_id]
    exact hτ1
  · change τ (π (stdCenter 1), t) = ρ (stdCenter 1, t)
    exact (hτp t ht).trans (hφp t)

end DifferentialGeometry.Topology.PiecewiseLinear

end StandardPrismCapAdjustment

section CollarCoreShrinking
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem isPLHomeomorphOn_collar_shift :
    IsPLHomeomorphOn (fun t : ℝ => 1 + t / 2) (Icc 0 2) (Icc 1 2) := by
  have hpl : IsPiecewiseAffineOn (fun t : ℝ => 1 + t / 2) (Icc 0 2) := by
    convert isPiecewiseAffineOn_of_affine_of_isHPolytope
      (AffineMap.const ℝ ℝ (1 : ℝ) + (1 / 2 : ℝ) • AffineMap.id ℝ ℝ)
      (isHPolytope_Icc (a := (0 : ℝ)) (b := 2)) using 1
    ext t
    simp [div_eq_mul_inv, mul_comm]
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    isHPolytope_Icc.isPolyhedron hpl
  refine ⟨fun t ht => ?_, fun s _ t _ hst => ?_, fun t ht => ?_⟩
  · constructor <;> linarith [ht.1, ht.2]
  · linarith
  · refine ⟨2 * (t - 1), ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    ring

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_isPLHomeomorphOn_collar_core
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {W : Set E} {c : E × ℝ → E}
    (hc : IsPLHomeomorphOn c ((boundaryComplex 3 K).space ×ˢ Icc (0 : ℝ) 2) W)
    (hWK : W ⊆ K.space)
    (hbottom : ∀ x ∈ (boundaryComplex 3 K).space, c (x, 0) = x) :
    ∃ s : E → E,
      IsPLHomeomorphOn s K.space
        (K.space \ c '' ((boundaryComplex 3 K).space ×ˢ Ico (0 : ℝ) 1)) ∧
      EqOn s id (K.space \ W) ∧
      ∀ x ∈ (boundaryComplex 3 K).space, ∀ t ∈ Icc (0 : ℝ) 2,
        s (c (x, t)) = c (x, 1 + t / 2) := by
  let L := boundaryComplex 3 K
  let _ : Finite L.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  have hL : IsCombinatorialManifold 2 L := isCombinatorialManifold_boundaryComplex K hK
  have hS : IsPolyhedron L.space := isPolyhedron_space L
  have hP : IsPolyhedron (L.space ×ˢ Icc (0 : ℝ) 2) :=
    hS.prod isHPolytope_Icc.isPolyhedron
  have hW : IsPolyhedron W := by
    rw [← hc.image_eq]
    exact hP.image_of_isPiecewiseAffineOn hc.isPiecewiseAffineOn hc.bijOn.injOn
  let R := closure (K.space \ W)
  have hR : IsPolyhedron R := (isPolyhedron_space K).closure_sdiff hW
  have hRK : R ⊆ K.space := closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  have hnhds := hc.mem_nhdsSetWithin_boundaryComplex K hK (by norm_num) hWK hbottom
  have hseam : W ∩ R ⊆ c '' (L.space ×ˢ {(2 : ℝ)}) := by
    rintro y ⟨hyW, hyR⟩
    obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hc.bijOn.surjOn hyW
    by_cases ht2 : t = 2
    · exact ⟨(x, t), ⟨hx, ht2⟩, rfl⟩
    have hyn : W ∈ 𝓝[K.space] c (x, t) := by
      by_cases ht0 : t = 0
      · subst t
        rw [hbottom x hx]
        obtain ⟨O, hO, hSO, hOW⟩ := mem_nhdsSetWithin.mp hnhds
        exact mem_nhdsWithin.mpr ⟨O, hO, hSO hx, hOW⟩
      · exact hc.mem_nhdsWithin_of_mem_prod_Ioo hK hL (by norm_num) hWK
          ⟨hx, lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht2⟩
    obtain ⟨O, hO, hyO, hOW⟩ := mem_nhdsWithin.mp hyn
    obtain ⟨z, hzO, hz⟩ := mem_closure_iff.mp hyR O hO hyO
    exact (hz.2 (hOW ⟨hzO, hz.1⟩)).elim
  let V := c '' (L.space ×ˢ Icc (1 : ℝ) 2)
  have hsub : L.space ×ˢ Icc (1 : ℝ) 2 ⊆ L.space ×ˢ Icc (0 : ℝ) 2 :=
    prod_mono subset_rfl (fun _ ht => ⟨le_trans (by norm_num) ht.1, ht.2⟩)
  have hVW : V ⊆ W := (image_mono hsub).trans hc.image_eq.subset
  let f := c ∘ Prod.map id (fun t : ℝ => 1 + t / 2) ∘
    Function.invFunOn c (L.space ×ˢ Icc (0 : ℝ) 2)
  have hf : IsPLHomeomorphOn f W V := hc.symm.trans
    ((hS.isPLHomeomorphOn_id.prodMap isPLHomeomorphOn_collar_shift).trans
      (hc.restrict (hS.prod isHPolytope_Icc.isPolyhedron) hsub))
  have hfc : ∀ x ∈ L.space, ∀ t ∈ Icc (0 : ℝ) 2,
      f (c (x, t)) = c (x, 1 + t / 2) := by
    intro x hx t ht
    change c (Prod.map id (fun t : ℝ => 1 + t / 2)
      (Function.invFunOn c (L.space ×ˢ Icc (0 : ℝ) 2) (c (x, t)))) = _
    rw [hc.bijOn.invOn_invFunOn.1 (show (x, t) ∈
      (boundaryComplex 3 K).space ×ˢ Icc (0 : ℝ) 2 from ⟨hx, ht⟩)]
    rfl
  have hfix : EqOn f id (W ∩ R) := by
    intro y hy
    obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hseam hy
    have ht2 : t = 2 := ht
    subst t
    rw [hfc x hx 2 (by norm_num)]
    norm_num
  have hmeet : f '' (W ∩ R) = V ∩ R := by
    rw [hfix.image_eq, image_id]
    apply Subset.antisymm
    · intro y hy
      refine ⟨?_, hy.2⟩
      obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hseam hy
      exact ⟨(x, t), ⟨hx, by rw [show t = 2 from ht]; norm_num⟩, rfl⟩
    · exact fun _ hy => ⟨hVW hy.1, hy.2⟩
  have hcover : W ∪ R = K.space := by
    apply Subset.antisymm (union_subset hWK hRK)
    intro y hy
    by_cases hyW : y ∈ W
    · exact Or.inl hyW
    · exact Or.inr (subset_closure ⟨hy, hyW⟩)
  have htarget : V ∪ R = K.space \ c '' (L.space ×ˢ Ico (0 : ℝ) 1) := by
    apply Subset.antisymm
    · rintro y (hyV | hyR)
      · refine ⟨hWK (hVW hyV), ?_⟩
        obtain ⟨z, hz, rfl⟩ := hyV
        rintro ⟨w, hw, hwz⟩
        have heq := hc.bijOn.injOn ⟨hw.1, hw.2.1, hw.2.2.le.trans (by norm_num)⟩
          (hsub hz) hwz
        have := congrArg Prod.snd heq
        linarith [hw.2.2, hz.2.1]
      · refine ⟨hRK hyR, ?_⟩
        rintro ⟨z, hz, rfl⟩
        have hzP : z ∈ L.space ×ˢ Icc (0 : ℝ) 2 :=
          ⟨hz.1, hz.2.1, hz.2.2.le.trans (by norm_num)⟩
        obtain ⟨w, hw, hwz⟩ := hseam ⟨hc.bijOn.mapsTo hzP, hyR⟩
        have hwP : w ∈ L.space ×ˢ Icc (0 : ℝ) 2 :=
          ⟨hw.1, by rw [show w.2 = 2 from hw.2]; norm_num⟩
        have heq := congrArg Prod.snd (hc.bijOn.injOn hwP hzP hwz)
        have hw2 : w.2 = 2 := hw.2
        linarith [hz.2.2]
    · rintro y ⟨hyK, hycut⟩
      by_cases hyW : y ∈ W
      · left
        obtain ⟨z, hz, rfl⟩ := hc.bijOn.surjOn hyW
        refine ⟨z, ⟨hz.1, ?_, hz.2.2⟩, rfl⟩
        by_contra hz1
        exact hycut ⟨z, ⟨hz.1, hz.2.1, lt_of_not_ge hz1⟩, rfl⟩
      · exact Or.inr (subset_closure ⟨hyK, hyW⟩)
  have hs := hf.piecewise hR.isPLHomeomorphOn_id hW hR hfix hmeet
  rw [hcover, htarget] at hs
  refine ⟨W.piecewise f id, hs, ?_, ?_⟩
  · exact fun y hy => W.piecewise_eq_of_notMem f id hy.2
  · intro x hx t ht
    rw [W.piecewise_eq_of_mem f id (hc.bijOn.mapsTo ⟨hx, ht⟩)]
    exact hfc x hx t ht

theorem IsPLBall.exists_isPLHomeomorphOn_collar_core
    (hdim : Module.finrank ℝ E = 3) {C W : Set E} (hC : IsPLBall 3 C)
    {c : E × ℝ → E} (hc : IsPLHomeomorphOn c (frontier C ×ˢ Icc (0 : ℝ) 2) W)
    (hWC : W ⊆ C) (hbottom : ∀ x ∈ frontier C, c (x, 0) = x) :
    ∃ s : E → E,
      IsPLHomeomorphOn s C (C \ c '' (frontier C ×ˢ Ico (0 : ℝ) 1)) ∧
      IsPLBall 3 (C \ c '' (frontier C ×ˢ Ico (0 : ℝ) 1)) ∧
      frontier (C \ c '' (frontier C ×ˢ Ico (0 : ℝ) 1)) =
        c '' (frontier C ×ˢ {(1 : ℝ)}) ∧
      EqOn s id (C \ W) ∧
      ∀ x ∈ frontier C, ∀ t ∈ Icc (0 : ℝ) 2,
        s (c (x, t)) = c (x, 1 + t / 2) := by
  classical
  let _ : DecidableEq E := Classical.decEq _
  obtain ⟨K, hKfin, hKspace⟩ := hC.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLBall 3 K.space := hKspace.symm ▸ hC
  have hboundary : (boundaryComplex 3 K).space = frontier C := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim K
      hK.isCombinatorialManifoldWithBoundary, hKspace]
  have hcK : IsPLHomeomorphOn c ((boundaryComplex 3 K).space ×ˢ Icc (0 : ℝ) 2) W := by
    rw [hboundary]
    exact hc
  obtain ⟨s, hs, hsid, hsc⟩ :=
    hK.isCombinatorialManifoldWithBoundary.exists_isPLHomeomorphOn_collar_core K hcK
      (by rw [hKspace]; exact hWC) (by rw [hboundary]; exact hbottom)
  simp only [hKspace, hboundary] at hs hsid hsc
  have hD := hC.of_isPLHomeomorphOn hs
  refine ⟨s, hs, hD, ?_, hsid, hsc⟩
  rw [← hs.image_frontier rfl hC.isPolyhedron.isClosed hD.isPolyhedron.isClosed]
  have hsc0 : ∀ x ∈ frontier C, s x = c (x, 1) := by
    intro x hx
    have h := hsc x hx 0 (by norm_num)
    simpa only [hbottom x hx, zero_div, add_zero] using h
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(x, 1), ⟨hx, rfl⟩, (hsc0 x hx).symm⟩
  · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    have ht1 : t = 1 := ht
    subst t
    exact ⟨x, hx, hsc0 x hx⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end CollarCoreShrinking

section CollarShellExtension
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem collar_shell_cover_and_inter {C S W : Set E3} {c : E3 × ℝ → E3}
    (hc : IsPLHomeomorphOn c (S ×ˢ Icc (0 : ℝ) 2) W) (hWC : W ⊆ C) :
    c '' (S ×ˢ Icc (0 : ℝ) 1) ∪ (C \ c '' (S ×ˢ Ico (0 : ℝ) 1)) = C ∧
      c '' (S ×ˢ Icc (0 : ℝ) 1) ∩ (C \ c '' (S ×ˢ Ico (0 : ℝ) 1)) =
        c '' (S ×ˢ {(1 : ℝ)}) := by
  have hsub : S ×ˢ Icc (0 : ℝ) 1 ⊆ S ×ˢ Icc (0 : ℝ) 2 :=
    prod_mono subset_rfl (fun _ ht => ⟨ht.1, ht.2.trans (by norm_num)⟩)
  have hcut : S ×ˢ Ico (0 : ℝ) 1 ⊆ S ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono subset_rfl Ico_subset_Icc_self
  constructor
  · apply Subset.antisymm
    · exact union_subset ((image_mono hsub).trans (hc.image_eq.subset.trans hWC))
        sdiff_subset
    · intro y hy
      by_cases hys : y ∈ c '' (S ×ˢ Ico (0 : ℝ) 1)
      · exact Or.inl (image_mono hcut hys)
      · exact Or.inr ⟨hy, hys⟩
  · apply Subset.antisymm
    · rintro y ⟨⟨z, hz, rfl⟩, -, hnot⟩
      have ht : z.2 = 1 := by
        apply le_antisymm hz.2.2
        by_contra h
        exact hnot ⟨z, ⟨hz.1, hz.2.1, lt_of_not_ge h⟩, rfl⟩
      exact ⟨z, ⟨hz.1, ht⟩, rfl⟩
    · rintro y ⟨z, hz, rfl⟩
      have hz1 : z.2 = 1 := hz.2
      have hzS : z ∈ S ×ˢ Icc (0 : ℝ) 1 := ⟨hz.1, by rw [hz1]; norm_num⟩
      refine ⟨⟨z, hzS, rfl⟩, hWC (hc.bijOn.mapsTo (hsub hzS)), ?_⟩
      rintro ⟨w, hw, hwz⟩
      have h := congrArg Prod.snd (hc.bijOn.injOn (hsub (hcut hw)) (hsub hzS) hwz)
      linarith [hw.2.2]

theorem exists_isPLHomeomorphOn_eq_on_collars
    {C D W Z : Set E3} (hC : IsPLBall 3 C) (hD : IsPLBall 3 D)
    {c d : E3 × ℝ → E3}
    (hc : IsPLHomeomorphOn c (frontier C ×ˢ Icc (0 : ℝ) 2) W)
    (hd : IsPLHomeomorphOn d (frontier D ×ˢ Icc (0 : ℝ) 2) Z)
    (hWC : W ⊆ C) (hZD : Z ⊆ D)
    (hc0 : ∀ x ∈ frontier C, c (x, 0) = x)
    (hd0 : ∀ y ∈ frontier D, d (y, 0) = y)
    {b : E3 → E3} (hb : IsPLHomeomorphOn b (frontier C) (frontier D)) :
    ∃ F : E3 → E3, IsPLHomeomorphOn F C D ∧ EqOn F b (frontier C) ∧
      ∀ x ∈ frontier C, ∀ t ∈ Icc (0 : ℝ) 1, F (c (x, t)) = d (b x, t) := by
  classical
  obtain ⟨-, -, hCcore, hCfront, -, -⟩ :=
    hC.exists_isPLHomeomorphOn_collar_core (by simp) hc hWC hc0
  obtain ⟨-, -, hDcore, hDfront, -, -⟩ :=
    hD.exists_isPLHomeomorphOn_collar_core (by simp) hd hZD hd0
  let P := c '' (frontier C ×ˢ Icc (0 : ℝ) 1)
  let Q := d '' (frontier D ×ˢ Icc (0 : ℝ) 1)
  let K := C \ c '' (frontier C ×ˢ Ico (0 : ℝ) 1)
  let L := D \ d '' (frontier D ×ˢ Ico (0 : ℝ) 1)
  have hCbd := hC.isPLSphere_frontier.isPolyhedron
  have hDbd := hD.isPLSphere_frontier.isPolyhedron
  have hsub : Icc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 2 :=
    fun _ ht => ⟨ht.1, ht.2.trans (by norm_num)⟩
  have hcP := hc.restrict (hCbd.prod isHPolytope_Icc.isPolyhedron)
    (prod_mono subset_rfl hsub)
  have hdQ := hd.restrict (hDbd.prod isHPolytope_Icc.isPolyhedron)
    (prod_mono subset_rfl hsub)
  let f := d ∘ Prod.map b id ∘ Function.invFunOn c (frontier C ×ˢ Icc (0 : ℝ) 1)
  have hf : IsPLHomeomorphOn f P Q := hcP.symm.trans
    ((hb.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans hdQ)
  have hfc : ∀ x ∈ frontier C, ∀ t ∈ Icc (0 : ℝ) 1,
      f (c (x, t)) = d (b x, t) := by
    intro x hx t ht
    change d (Prod.map b id
      (Function.invFunOn c (frontier C ×ˢ Icc (0 : ℝ) 1) (c (x, t)))) = _
    rw [hcP.bijOn.invOn_invFunOn.1
      (show (x, t) ∈ frontier C ×ˢ Icc (0 : ℝ) 1 from ⟨hx, ht⟩)]
    rfl
  have hP : IsPolyhedron P :=
    (hCbd.prod isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
      hcP.isPiecewiseAffineOn hcP.bijOn.injOn
  obtain ⟨hcoverC, hmeetC⟩ := collar_shell_cover_and_inter hc hWC
  obtain ⟨hcoverD, hmeetD⟩ := collar_shell_cover_and_inter hd hZD
  have hKfrontP : frontier K ⊆ P := by
    rw [hCfront]
    exact image_mono (prod_mono subset_rfl (singleton_subset_iff.mpr (by norm_num)))
  have hfrontmap : f '' frontier K = frontier L := by
    rw [hCfront, hDfront]
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩, rfl⟩
      have ht1 : t = 1 := ht
      subst t
      exact ⟨(b x, 1), ⟨hb.bijOn.mapsTo hx, rfl⟩,
        (hfc x hx 1 (by norm_num)).symm⟩
    · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      have ht1 : t = 1 := ht
      subst t
      obtain ⟨x, hx, rfl⟩ := hb.bijOn.surjOn hy
      exact ⟨c (x, 1), ⟨(x, 1), ⟨hx, rfl⟩, rfl⟩, hfc x hx 1 (by norm_num)⟩
  have hfbd : IsPLHomeomorphOn f (frontier K) (frontier L) := by
    rw [← hfrontmap]
    exact hf.restrict hCcore.isPLSphere_frontier.isPolyhedron hKfrontP
  obtain ⟨G, hG, hGf⟩ := exists_isPLHomeomorphOn_of_frontier hCcore hDcore hfbd
  have heq : EqOn f G (P ∩ K) := by
    intro y hy
    exact (hGf (hCfront.symm.subset (hmeetC.subset hy))).symm
  have him : f '' (P ∩ K) = Q ∩ L := by
    rw [show P ∩ K = frontier K from hmeetC.trans hCfront.symm,
      hfrontmap, hDfront]
    exact hmeetD.symm
  have hF := hf.piecewise hG hP hCcore.isPolyhedron heq him
  rw [hcoverC, hcoverD] at hF
  have hFc : ∀ x ∈ frontier C, ∀ t ∈ Icc (0 : ℝ) 1,
      P.piecewise f G (c (x, t)) = d (b x, t) := by
    intro x hx t ht
    rw [P.piecewise_eq_of_mem f G (show c (x, t) ∈ P from ⟨(x, t), ⟨hx, ht⟩, rfl⟩)]
    exact hfc x hx t ht
  refine ⟨P.piecewise f G, hF, ?_, hFc⟩
  intro x hx
  have h := hFc x hx 0 (by norm_num)
  rwa [hc0 x hx, hd0 (b x) (hb.bijOn.mapsTo hx)] at h

end DifferentialGeometry.Topology.PiecewiseLinear

end CollarShellExtension

section BridgeCollarSweep
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsBridgeDisk.exists_isPLHomeomorphOn_to_collar_ribbon
    {C A B W : Set E} {a b : E} (h : IsBridgeDisk C A B a b) (hC : IsPolyhedron C)
    {c : E × ℝ → E} (hc : IsPLHomeomorphOn c (frontier C ×ˢ Icc (0 : ℝ) 2) W)
    (hc0 : ∀ x ∈ frontier C, c (x, 0) = x)
    (htrace : B ∩ W = c '' ((B ∩ frontier C) ×ˢ Icc (0 : ℝ) 2)) :
    ∃ e : E ≃ₜ E, IsPLHomeomorphOn e univ univ ∧ EqOn e id Cᶜ ∧
      EqOn e id (frontier C) ∧ e '' C = C ∧
      IsBridgeDisk C (e '' A) (c '' ((B ∩ frontier C) ×ˢ Icc (0 : ℝ) 1)) a b := by
  have hβ := h.isPLBall_inter_frontier
  have hI : IsPLBall 1 (Icc (0 : ℝ) 1) := isPLBall_Icc zero_lt_one
  have hsub : (B ∩ frontier C) ×ˢ Icc (0 : ℝ) 1 ⊆
      frontier C ×ˢ Icc (0 : ℝ) 2 :=
    prod_mono inter_subset_right (fun _ ht => ⟨ht.1, ht.2.trans (by norm_num)⟩)
  have hcR := hc.restrict (hβ.isPolyhedron.prod hI.isPolyhedron) hsub
  have hR : IsPLBall 2 (c '' ((B ∩ frontier C) ×ˢ Icc (0 : ℝ) 1)) :=
    (isPLBall_two_prod hβ hI).of_isPLHomeomorphOn hcR
  have hRB : c '' ((B ∩ frontier C) ×ˢ Icc (0 : ℝ) 1) ⊆ B := by
    apply Subset.trans _ (htrace.symm.subset.trans inter_subset_left)
    exact image_mono (prod_mono subset_rfl
      (fun _ ht => ⟨ht.1, ht.2.trans (by norm_num)⟩))
  have hβR : B ∩ frontier C ⊆ c '' ((B ∩ frontier C) ×ˢ Icc (0 : ℝ) 1) := by
    intro x hx
    exact ⟨(x, 0), ⟨hx, by norm_num⟩, hc0 x hx.2⟩
  exact h.exists_isPLHomeomorphOn_to_subdisk hC hR hRB hβR

end DifferentialGeometry.Topology.PiecewiseLinear

end BridgeCollarSweep

section BridgeCollarEquivalence
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_isPLHomeomorphOn_eqOn_boundary_map_bridge_arc_of_collars
    {C A B W D A' B' Z : Set E3} {a b a' b' : E3}
    (hC : IsPLBall 3 C) (hD : IsPLBall 3 D)
    (hbridge : IsBridgeDisk C A B a b) (hbridge' : IsBridgeDisk D A' B' a' b')
    {c d : E3 × ℝ → E3}
    (hc : IsPLHomeomorphOn c (frontier C ×ˢ Icc (0 : ℝ) 2) W)
    (hd : IsPLHomeomorphOn d (frontier D ×ˢ Icc (0 : ℝ) 2) Z)
    (hWC : W ⊆ C) (hZD : Z ⊆ D)
    (hc0 : ∀ x ∈ frontier C, c (x, 0) = x)
    (hd0 : ∀ y ∈ frontier D, d (y, 0) = y)
    (hcB : B ∩ W = c '' ((B ∩ frontier C) ×ˢ Icc (0 : ℝ) 2))
    (hdB : B' ∩ Z = d '' ((B' ∩ frontier D) ×ˢ Icc (0 : ℝ) 2))
    {f : E3 → E3} (hf : IsPLHomeomorphOn f (frontier C) (frontier D))
    (hfβ : f '' (B ∩ frontier C) = B' ∩ frontier D) :
    ∃ G : E3 → E3, IsPLHomeomorphOn G C D ∧ EqOn G f (frontier C) ∧ G '' A = A' := by
  obtain ⟨e, he, -, hefront, heC, hebridge⟩ :=
    hbridge.exists_isPLHomeomorphOn_to_collar_ribbon hC.isPolyhedron hc hc0 hcB
  obtain ⟨e', he', -, hefront', heD, hebridge'⟩ :=
    hbridge'.exists_isPLHomeomorphOn_to_collar_ribbon hD.isPolyhedron hd hd0 hdB
  obtain ⟨F, hF, hFf, hFcd⟩ :=
    exists_isPLHomeomorphOn_eq_on_collars hC hD hc hd hWC hZD hc0 hd0 hf
  have hFribbon : F '' (c '' ((B ∩ frontier C) ×ˢ Icc (0 : ℝ) 1)) =
      d '' ((B' ∩ frontier D) ×ˢ Icc (0 : ℝ) 1) := by
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩, rfl⟩
      exact ⟨(f x, t), ⟨hfβ.subset ⟨x, hx, rfl⟩, ht⟩, (hFcd x hx.2 t ht).symm⟩
    · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hfβ.symm.subset hy
      exact ⟨c (x, t), ⟨(x, t), ⟨hx, ht⟩, rfl⟩, hFcd x hx.2 t ht⟩
  have hFarc : F '' (e '' A) = e' '' A' := by
    have hnew := hebridge.image hF rfl hC.isPolyhedron.isClosed hD.isPolyhedron.isClosed
    rw [hFribbon] at hnew
    exact hnew.arc_eq hebridge'
  have heCpl : IsPLHomeomorphOn e C C := by
    have h := he.restrict hC.isPolyhedron (subset_univ C)
    rwa [heC] at h
  have heDpl : IsPLHomeomorphOn e' D D := by
    have h := he'.restrict hD.isPolyhedron (subset_univ D)
    rwa [heD] at h
  let v := Function.invFunOn e' D
  have hleft : ∀ y ∈ D, v (e' y) = y := fun _ hy => heDpl.bijOn.invOn_invFunOn.1 hy
  have hvA : v '' (e' '' A') = A' := by
    rw [image_image]
    exact (show EqOn (v ∘ e') id A' from
      fun y hy => hleft y (hbridge'.subset hy)).image_eq.trans (image_id _)
  refine ⟨v ∘ F ∘ e, (heCpl.trans hF).trans heDpl.symm, ?_, ?_⟩
  · intro x hx
    change v (F (e x)) = f x
    rw [hefront hx, id_eq, hFf hx]
    have hy := hf.bijOn.mapsTo hx
    simpa only [hefront' hy, id_eq] using
      hleft (f x) (hD.isPolyhedron.isClosed.frontier_subset hy)
  · rw [image_comp, image_comp, hFarc, hvA]

end DifferentialGeometry.Topology.PiecewiseLinear

end BridgeCollarEquivalence

section SphericalArcChartMatching
open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "Q" => (ℝ × ℝ) × ℝ

private def arcPlaneEmbedding (τ : ℝ) : (ℝ × ℝ) →ₗ[ℝ] Q where
  toFun z := ((z.1, 0), τ * z.2)
  map_add' := by intro x y; ext <;> simp [mul_add]
  map_smul' := by intro t x; ext <;> simp [mul_left_comm]

private theorem exists_rectangle_subset_of_axis_subset
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (haxis : {(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1 ⊆ U) :
    ∃ δ > 0, Icc (-δ) δ ×ˢ Icc (-δ) (1 + δ) ⊆ U := by
  obtain ⟨δ, hδ, hδU⟩ :=
    (isCompact_singleton.prod isCompact_Icc).exists_cthickening_subset_open hU haxis
  refine ⟨δ, hδ, fun z hz => hδU ?_⟩
  let t := max 0 (min 1 z.2)
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht1 : t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hdist : |z.2 - t| ≤ δ := by
    dsimp [t]
    rcases le_total z.2 0 with h | h
    · rw [min_eq_right (h.trans zero_le_one), max_eq_left h,
        sub_zero, abs_of_nonpos h]
      linarith [hz.2.1]
    · rw [max_eq_right (le_min zero_le_one h)]
      rcases le_total z.2 1 with h' | h'
      · rw [min_eq_right h', sub_self, abs_zero]
        exact hδ.le
      · rw [min_eq_left h', abs_of_nonneg (sub_nonneg.mpr h')]
        linarith [hz.2.2]
  apply mem_cthickening_of_dist_le z (0, t) δ ({(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1)
    ⟨rfl, ht0, ht1⟩
  simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_le_iff]
  exact ⟨abs_le.mpr hz.1, hdist⟩

private theorem isPLHomeomorphOn_arcPlaneEmbedding {τ : ℝ} (hτ : τ ≠ 0)
    {R : Set (ℝ × ℝ)} (hR : IsPolyhedron R) :
    IsPLHomeomorphOn (arcPlaneEmbedding τ) R (arcPlaneEmbedding τ '' R) := by
  have hpl := isPiecewiseAffineOn_of_affine (arcPlaneEmbedding τ).toAffineMap isOpen_univ
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hR
    (hpl.mono_of_isPolyhedron hR (subset_univ _))
  apply InjOn.bijOn_image
  intro x _ y _ hxy
  exact Prod.ext (congrArg (fun p : Q => p.1.1) hxy)
    (mul_left_cancel₀ hτ (congrArg Prod.snd hxy))

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_isPLHomeomorphOn_spheres_eq_on_charted_arc
    {S : Set E} {S' : Set F} (hS : IsPLSphere 2 S) (hS' : IsPLSphere 2 S')
    {Φ : Q → E} {Φ' : Q → F} {N N' : Set Q} {Ω : Set E} {Ω' : Set F}
    (hN : IsOpen N) (hN' : IsOpen N')
    (hΦ : IsPLHomeomorphOn Φ N Ω) (hΦ' : IsPLHomeomorphOn Φ' N' Ω')
    {τ τ' : ℝ} (hτ : 0 < τ) (hτ' : 0 < τ')
    (hcore : coreSegment τ ⊆ N) (hcore' : coreSegment τ' ⊆ N')
    (hplane : ∀ p ∈ N, p.1.2 = 0 → Φ p ∈ S)
    (hplane' : ∀ p ∈ N', p.1.2 = 0 → Φ' p ∈ S') :
    ∃ b : E → F, IsPLHomeomorphOn b S S' ∧
      b '' (Φ '' coreSegment τ) = Φ' '' coreSegment τ' ∧
      b (Φ 0) = Φ' 0 ∧ b (Φ ((0, 0), τ)) = Φ' ((0, 0), τ') ∧
      ∀ t ∈ Icc (0 : ℝ) 1, b (Φ ((0, 0), τ * t)) = Φ' ((0, 0), τ' * t) := by
  classical
  let e := arcPlaneEmbedding τ
  let e' := arcPlaneEmbedding τ'
  have hec : Continuous e := (arcPlaneEmbedding τ).continuous_of_finiteDimensional
  have hec' : Continuous e' := (arcPlaneEmbedding τ').continuous_of_finiteDimensional
  have hNaxis : {(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1 ⊆ e ⁻¹' N ∩ e' ⁻¹' N' := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have hx0 : x = 0 := hx
    subst x
    constructor
    · exact hcore ⟨rfl, mul_nonneg hτ.le ht.1,
        (mul_le_mul_of_nonneg_left ht.2 hτ.le).trans_eq (mul_one τ)⟩
    · exact hcore' ⟨rfl, mul_nonneg hτ'.le ht.1,
        (mul_le_mul_of_nonneg_left ht.2 hτ'.le).trans_eq (mul_one τ')⟩
  obtain ⟨δ, hδ, hRN⟩ := exists_rectangle_subset_of_axis_subset
    ((hN.preimage hec).inter (hN'.preimage hec')) hNaxis
  let R := Icc (-δ) δ ×ˢ Icc (-δ) (1 + δ)
  have hR : IsPLBall 2 R := isPLBall_two_prod (isPLBall_Icc (by linarith))
    (isPLBall_Icc (by linarith))
  have he : IsPLHomeomorphOn e R (e '' R) :=
    isPLHomeomorphOn_arcPlaneEmbedding hτ.ne' hR.isPolyhedron
  have he' : IsPLHomeomorphOn e' R (e' '' R) :=
    isPLHomeomorphOn_arcPlaneEmbedding hτ'.ne' hR.isPolyhedron
  have heN : e '' R ⊆ N := fun _ ⟨z, hz, hzy⟩ => hzy ▸ (hRN hz).1
  have heN' : e' '' R ⊆ N' := fun _ ⟨z, hz, hzy⟩ => hzy ▸ (hRN hz).2
  let g := Φ ∘ e
  let g' := Φ' ∘ e'
  let D := g '' R
  let D' := g' '' R
  have hg : IsPLHomeomorphOn g R D := by
    simpa only [g, D, image_comp] using he.trans
      (hΦ.restrict (hR.of_isPLHomeomorphOn he).isPolyhedron heN)
  have hg' : IsPLHomeomorphOn g' R D' := by
    simpa only [g', D', image_comp] using he'.trans
      (hΦ'.restrict (hR.of_isPLHomeomorphOn he').isPolyhedron heN')
  have hDS : D ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    exact hplane (e z) (heN ⟨z, hz, rfl⟩) rfl
  have hDS' : D' ⊆ S' := by
    rintro _ ⟨z, hz, rfl⟩
    exact hplane' (e' z) (heN' ⟨z, hz, rfl⟩) rfl
  let f := g' ∘ Function.invFunOn g R
  have hf : IsPLHomeomorphOn f D D' := hg.symm.trans hg'
  obtain ⟨b, hb, hbf⟩ := exists_isPLHomeomorphOn_eqOn_disk_of_isPLSphere_two
    hS hS' (hR.of_isPLHomeomorphOn hg) hDS hf hDS'
  have haxisR : ∀ t ∈ Icc (0 : ℝ) 1, (0, t) ∈ R := by
    intro t ht
    exact ⟨⟨by linarith, hδ.le⟩, by constructor <;> linarith [ht.1, ht.2]⟩
  have haxis : ∀ t ∈ Icc (0 : ℝ) 1,
      b (Φ ((0, 0), τ * t)) = Φ' ((0, 0), τ' * t) := by
    intro t ht
    change b (g (0, t)) = g' (0, t)
    rw [hbf (hg.bijOn.mapsTo (haxisR t ht))]
    change g' (Function.invFunOn g R (g (0, t))) = g' (0, t)
    rw [hg.bijOn.invOn_invFunOn.1 (haxisR t ht)]
  have hcoreimg (a : ℝ) (ha : 0 < a) :
      coreSegment a = (fun t : ℝ => ((0, 0), a * t)) '' Icc (0 : ℝ) 1 := by
    apply Subset.antisymm
    · intro p hp
      refine ⟨p.2 / a, ⟨div_nonneg hp.2.1 ha.le, (div_le_one ha).mpr hp.2.2⟩, ?_⟩
      apply Prod.ext
      · exact hp.1.symm
      · exact mul_div_cancel₀ _ ha.ne'
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨rfl, mul_nonneg ha.le ht.1,
        (mul_le_mul_of_nonneg_left ht.2 ha.le).trans_eq (mul_one a)⟩
  refine ⟨b, hb, ?_, ?_, ?_, haxis⟩
  · rw [hcoreimg τ hτ, hcoreimg τ' hτ', image_image, image_image, image_image]
    exact image_congr haxis
  · simpa only [mul_zero, Prod.mk_zero_zero] using haxis 0 (by norm_num)
  · simpa only [mul_one] using haxis 1 (by norm_num)

end DifferentialGeometry.Topology.PiecewiseLinear

end SphericalArcChartMatching

section BridgeDiskEquivalence
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsBridgeDisk.exists_isPLHomeomorphOn_map_arc
    {C A B D A' B' : Set E3} {a b a' b' : E3}
    (h : IsBridgeDisk C A B a b) (h' : IsBridgeDisk D A' B' a' b')
    (hC : IsPLBall 3 C) (hD : IsPLBall 3 D) :
    ∃ G : E3 → E3, IsPLHomeomorphOn G C D ∧ G '' A = A' ∧ G a = a' ∧ G b = b' := by
  obtain ⟨Φ, N, Ω, τ, hN, -, hΦ, hτ, hcore, hβ, ha, hb, -, hΦF, -, -, -⟩ :=
    h.exists_arcPatternChart (by simp) hC
  obtain ⟨Φ', N', Ω', τ', hN', -, hΦ', hτ', hcore', hβ', ha', hb', -, hΦF', -, -, -⟩ :=
    h'.exists_arcPatternChart (by simp) hD
  obtain ⟨f, hf, hfβ, hfa, hfb, -⟩ := exists_isPLHomeomorphOn_spheres_eq_on_charted_arc
    hC.isPLSphere_frontier hD.isPLSphere_frontier hN hN' hΦ hΦ' hτ hτ' hcore hcore'
    (fun p hp hz => (hΦF p hp).mpr hz) (fun p hp hz => (hΦF' p hp).mpr hz)
  rw [hβ, hβ'] at hfβ
  rw [ha, ha'] at hfa
  rw [hb, hb'] at hfb
  obtain ⟨W, c, -, hWC, -, hc, hc0, -, hcB, -⟩ := h.exists_boundary_collar (by simp) hC
  obtain ⟨Z, d, -, hZD, -, hd, hd0, -, hdB, -⟩ := h'.exists_boundary_collar (by simp) hD
  obtain ⟨G, hG, hGf, hGA⟩ := exists_isPLHomeomorphOn_eqOn_boundary_map_bridge_arc_of_collars
    hC hD h h' hc hd hWC hZD hc0 hd0 hcB hdB hf hfβ
  exact ⟨G, hG, hGA, (hGf (h.inter_frontier.symm.subset (Or.inl rfl)).2).trans hfa,
    (hGf (h.inter_frontier.symm.subset (Or.inr rfl)).2).trans hfb⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end BridgeDiskEquivalence

section StandardMarkedBridge
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "Q" => (ℝ × ℝ) × ℝ
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Δ" => Convexity.StdSimplex.coordinateSet ℝ (Fin 3)
local notation "p" => stdCenter 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1

private theorem exists_centered_square_parametrization :
    ∃ f : (Fin 3 → ℝ) → ℝ × ℝ, IsPLHomeomorphOn f Δ (J ×ˢ J) ∧ f p = 0 := by
  classical
  let _ : DecidableEq (ℝ × ℝ) := Classical.decEq _
  have hP : IsPLBall 2 (J ×ˢ J) :=
    isPLBall_two_prod (isPLBall_Icc (by norm_num)) (isPLBall_Icc (by norm_num))
  obtain ⟨K, hKfin, hKspace⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLBall 2 K.space := hKspace.symm ▸ hP
  have hfront : (boundaryComplex 2 K).space = frontier (J ×ˢ J) := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank
      (by simp [Module.finrank_prod]) K hK.isCombinatorialManifoldWithBoundary, hKspace]
  have h0int : (0 : ℝ × ℝ) ∈ interior (J ×ˢ J) := by
    rw [interior_prod_eq, interior_Icc]
    exact ⟨by norm_num, by norm_num⟩
  apply hP.exists_isPLHomeomorphOn_stdSimplex_stdCenter_eq_of_notMem_boundaryComplex K hKspace
  exact ⟨interior_subset h0int, by rw [hfront]; exact fun h => h.2 h0int⟩

theorem exists_isBridgeDisk_prism_axis :
    ∃ (C B : Set E3) (ρ : (Fin 3 → ℝ) × ℝ → E3),
      IsPLBall 3 C ∧ IsPLHomeomorphOn ρ (Δ ×ˢ I) C ∧
      IsBridgeDisk C (ρ '' ({p} ×ˢ I)) B (ρ (p, 0)) (ρ (p, 1)) := by
  classical
  obtain ⟨f, hf, hfp⟩ := exists_centered_square_parametrization
  let C₀ : Set Q := (J ×ˢ J) ×ˢ I
  let B₀ : Set Q := (I ×ˢ {(0 : ℝ)}) ×ˢ I
  let A₀ : Set Q := {((0 : ℝ), (0 : ℝ))} ×ˢ I
  have hC₀ : IsPLBall 3 C₀ := isPLBall_standardBox
  have hbridge : IsBridgeDisk C₀ A₀ B₀ (((0 : ℝ), (0 : ℝ)), (0 : ℝ)) ((0, 0), 1) :=
    isBridgeDisk_standardBox_axis
  let e : Q ≃ₗ[ℝ] E3 := LinearEquiv.ofFinrankEq Q E3 (by simp [Module.finrank_prod])
  let C := e '' C₀
  let B := e '' B₀
  have he : IsPLHomeomorphOn e C₀ C :=
    (isPLHomeomorphOn_univ_of_affineEquiv e.toAffineEquiv).restrict hC₀.isPolyhedron
      (subset_univ _)
  have hC : IsPLBall 3 C := hC₀.of_isPLHomeomorphOn he
  let ρ : (Fin 3 → ℝ) × ℝ → E3 := e ∘ Prod.map f id
  have hρ : IsPLHomeomorphOn ρ (Δ ×ˢ I) C :=
    (hf.prodMap (isPLBall_Icc zero_lt_one).isPolyhedron.isPLHomeomorphOn_id).trans he
  have haxis : ρ '' ({p} ×ˢ I) = e '' A₀ := by
    change (e ∘ Prod.map f id) '' ({p} ×ˢ I) = e '' A₀
    rw [image_comp, prodMap_image_prod, image_singleton, hfp, image_id]
    rfl
  have h0 : ρ (p, 0) = e ((0, 0), 0) := by
    change e (f p, (0 : ℝ)) = e ((0, 0), 0)
    rw [hfp]
    rfl
  have h1 : ρ (p, 1) = e ((0, 0), 1) := by
    change e (f p, (1 : ℝ)) = e ((0, 0), 1)
    rw [hfp]
    rfl
  refine ⟨C, B, ρ, hC, hρ, ?_⟩
  rw [haxis, h0, h1]
  exact hbridge.image he (by simp [Module.finrank_prod])
    hC₀.isPolyhedron.isClosed hC.isPolyhedron.isClosed

end DifferentialGeometry.Topology.PiecewiseLinear

end StandardMarkedBridge

section BridgeDiskPrism
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V2" => Fin 3 → ℝ

theorem IsBridgeDisk.exists_prism_axis
    {C A B : Set E3} {a b : E3} (h : IsBridgeDisk C A B a b) (hC : IsPLBall 3 C) :
    ∃ ρ : V2 × ℝ → E3,
      IsPLHomeomorphOn ρ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1) C ∧
      ρ '' ({stdCenter 1} ×ˢ Icc (0 : ℝ) 1) = A ∧
      ρ (stdCenter 1, 0) = a ∧ ρ (stdCenter 1, 1) = b := by
  obtain ⟨C₀, B₀, ρ₀, hC₀, hρ₀, hb₀⟩ := exists_isBridgeDisk_prism_axis
  obtain ⟨G, hG, hGA, hGa, hGb⟩ := hb₀.exists_isPLHomeomorphOn_map_arc h hC₀ hC
  refine ⟨G ∘ ρ₀, hρ₀.trans hG, ?_, hGa, hGb⟩
  rw [image_comp]
  exact hGA

end DifferentialGeometry.Topology.PiecewiseLinear

end BridgeDiskPrism

section MarkedBridgePrism
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V2" => Fin 3 → ℝ
local notation "Δ" => Convexity.StdSimplex.coordinateSet ℝ (Fin 3)
local notation "p" => stdCenter 1

theorem exists_marked_prism_of_isBridgeDisk
    {C A B D0 D1 : Set E3}
    (hC : IsPLBall 3 C)
    (hD0 : D0 ⊆ frontier C) (hD1 : D1 ⊆ frontier C)
    (hdis : Disjoint D0 D1)
    {r0 r1 : V2 → E3}
    (hr0 : IsPLHomeomorphOn r0 Δ D0)
    (hr1 : IsPLHomeomorphOn r1 Δ D1)
    (hb : IsBridgeDisk C A B (r0 p) (r1 p)) :
    ∃ ρ : V2 × ℝ → E3,
      IsPLHomeomorphOn ρ (Δ ×ˢ Icc (0 : ℝ) 1) C ∧
      ρ '' (Δ ×ˢ {(0 : ℝ)}) = D0 ∧
      ρ '' (Δ ×ˢ {(1 : ℝ)}) = D1 ∧
      ρ (p, 0) = r0 p ∧ ρ (p, 1) = r1 p ∧
      ρ '' ({p} ×ˢ Icc (0 : ℝ) 1) = A := by
  obtain ⟨τ, hτ, hτA, hτ0, hτ1⟩ := hb.exists_prism_axis hC
  obtain ⟨ρ, hρ, hρ0, hρ1, hρaxis⟩ :=
    hτ.exists_prism_cap_images_preserving_stdCenter hD0 hD1 hdis hr0 hr1 hτ0 hτ1
  refine ⟨ρ, hρ, hρ0, hρ1, (hρaxis 0 (by norm_num)).trans hτ0,
    (hρaxis 1 (by norm_num)).trans hτ1, ?_⟩
  have heq : EqOn ρ τ ({p} ×ˢ Icc (0 : ℝ) 1) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have hxp : x = p := hx
    subst x
    exact hρaxis t ht
  exact heq.image_eq.trans hτA

end DifferentialGeometry.Topology.PiecewiseLinear

end MarkedBridgePrism

section MarkedPrismGluing
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

private theorem exists_prism_cap_transition
    {P : Set E} (hP : IsPolyhedron P) {A B : Set F} {f g : E × ℝ → F}
    (hf : IsPLHomeomorphOn f (P ×ˢ Icc (0 : ℝ) 1) A)
    (hg : IsPLHomeomorphOn g (P ×ˢ Icc (0 : ℝ) 1) B)
    (hcap : f '' (P ×ˢ {(1 : ℝ)}) = g '' (P ×ˢ {(0 : ℝ)}))
    {p : E} (hp : p ∈ P) (hmark : f (p, 1) = g (p, 0)) :
    ∃ τ : E → E, IsPLHomeomorphOn τ P P ∧ τ p = p ∧
      ∀ x ∈ P, g (τ x, 0) = f (x, 1) := by
  have hprod (t : ℝ) : IsPolyhedron (P ×ˢ {t}) := by
    rw [← Icc_self]
    exact hP.prod isHPolytope_Icc.isPolyhedron
  have hf₁ : IsPLHomeomorphOn (fun x => f (x, 1)) P (f '' (P ×ˢ {(1 : ℝ)})) :=
    (hP.isPLHomeomorphOn_prod_const 1).trans
      (hf.restrict (hprod 1) (by rintro ⟨x, t⟩ ⟨hx, rfl⟩; exact ⟨hx, by norm_num⟩))
  have hg₀ : IsPLHomeomorphOn (fun x => g (x, 0)) P (f '' (P ×ˢ {(1 : ℝ)})) := by
    rw [hcap]
    exact (hP.isPLHomeomorphOn_prod_const 0).trans
      (hg.restrict (hprod 0) (by rintro ⟨x, t⟩ ⟨hx, rfl⟩; exact ⟨hx, by norm_num⟩))
  let τ := Function.invFunOn (fun x => g (x, 0)) P ∘ fun x => f (x, 1)
  have hτ : IsPLHomeomorphOn τ P P := hf₁.trans hg₀.symm
  have hseam (x : E) (hx : x ∈ P) : g (τ x, 0) = f (x, 1) :=
    hg₀.bijOn.invOn_invFunOn.2 (hf₁.bijOn.mapsTo hx)
  refine ⟨τ, hτ, ?_, hseam⟩
  exact hg₀.bijOn.injOn (hτ.bijOn.mapsTo hp) hp ((hseam p hp).trans hmark)

private theorem exists_marked_half_prisms
    {P : Set E} (hP : IsPolyhedron P) {A B : Set F} {f g : E × ℝ → F}
    (hf : IsPLHomeomorphOn f (P ×ˢ Icc (0 : ℝ) 1) A)
    (hg : IsPLHomeomorphOn g (P ×ˢ Icc (0 : ℝ) 1) B)
    (hcap : f '' (P ×ˢ {(1 : ℝ)}) = g '' (P ×ˢ {(0 : ℝ)}))
    {p : E} (hp : p ∈ P) (hmark : f (p, 1) = g (p, 0)) :
    ∃ f' g' : E × ℝ → F,
      IsPLHomeomorphOn f' (P ×ˢ Icc (0 : ℝ) (1 / 2)) A ∧
      IsPLHomeomorphOn g' (P ×ˢ Icc (1 / 2 : ℝ) 1) B ∧
      (∀ x ∈ P, f' (x, 0) = f (x, 0)) ∧
      g' '' (P ×ˢ {(1 : ℝ)}) = g '' (P ×ˢ {(1 : ℝ)}) ∧
      (∀ x ∈ P, f' (x, 1 / 2) = f (x, 1)) ∧
      EqOn f' g' (P ×ˢ {(1 / 2 : ℝ)}) ∧
      g' (p, 1) = g (p, 1) ∧
      f' '' ({p} ×ˢ Icc (0 : ℝ) (1 / 2)) = f '' ({p} ×ˢ Icc (0 : ℝ) 1) ∧
      g' '' ({p} ×ˢ Icc (1 / 2 : ℝ) 1) = g '' ({p} ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨τ, hτ, hτp, hseam⟩ := exists_prism_cap_transition hP hf hg hcap hp hmark
  obtain ⟨α, hα, hα₀, hα₁⟩ := exists_isPLHomeomorphOn_Icc_map_endpoints
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1)
  obtain ⟨β, hβ, hβ₀, hβ₁⟩ := exists_isPLHomeomorphOn_Icc_map_endpoints
    (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
  let f' : E × ℝ → F := f ∘ Prod.map id α
  let g' : E × ℝ → F := g ∘ Prod.map τ β
  refine ⟨f', g', (hP.isPLHomeomorphOn_id.prodMap hα).trans hf,
    (hτ.prodMap hβ).trans hg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [f', Function.comp_apply, Prod.map_apply, id_eq, hα₀]
  · ext y
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, rfl⟩, rfl⟩
      exact ⟨(τ x, 1), ⟨hτ.bijOn.mapsTo hx, rfl⟩,
        by simp only [g', Function.comp_apply, Prod.map_apply, hβ₁]⟩
    · rintro ⟨⟨x, t⟩, ⟨hx, rfl⟩, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hτ.bijOn.surjOn hx
      exact ⟨(z, 1), ⟨hz, rfl⟩,
        by simp only [g', Function.comp_apply, Prod.map_apply, hβ₁]⟩
  · intro x hx
    simp only [f', Function.comp_apply, Prod.map_apply, id_eq, hα₁]
  · rintro ⟨x, t⟩ ⟨hx, rfl⟩
    simpa only [f', g', Function.comp_apply, Prod.map_apply, id_eq, hα₁, hβ₀] using
      (hseam x hx).symm
  · simp only [g', Function.comp_apply, Prod.map_apply, hτp, hβ₁]
  · change (f ∘ Prod.map id α) '' _ = _
    rw [image_comp, prodMap_image_prod, image_id, hα.image_eq]
  · change (g ∘ Prod.map τ β) '' _ = _
    rw [image_comp, prodMap_image_prod, image_singleton, hτp, hβ.image_eq]

theorem exists_isPLHomeomorphOn_prism_union_of_marked_cap
    {P : Set E} (hP : IsPolyhedron P) {A B : Set F} {f g : E × ℝ → F}
    (hf : IsPLHomeomorphOn f (P ×ˢ Icc (0 : ℝ) 1) A)
    (hg : IsPLHomeomorphOn g (P ×ˢ Icc (0 : ℝ) 1) B)
    (hcap : f '' (P ×ˢ {(1 : ℝ)}) = g '' (P ×ˢ {(0 : ℝ)}))
    (hinter : A ∩ B = f '' (P ×ˢ {(1 : ℝ)}))
    {p : E} (hp : p ∈ P) (hmark : f (p, 1) = g (p, 0)) :
    ∃ ρ : E × ℝ → F, IsPLHomeomorphOn ρ (P ×ˢ Icc (0 : ℝ) 1) (A ∪ B) ∧
      (∀ x ∈ P, ρ (x, 0) = f (x, 0)) ∧
      ρ '' (P ×ˢ {(1 : ℝ)}) = g '' (P ×ˢ {(1 : ℝ)}) ∧
      ρ (p, 1) = g (p, 1) ∧
      ρ '' ({p} ×ˢ Icc (0 : ℝ) 1) =
        f '' ({p} ×ˢ Icc (0 : ℝ) 1) ∪ g '' ({p} ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨τ, hτ, hτp, hseam⟩ := exists_prism_cap_transition hP hf hg hcap hp hmark
  let g' : E × ℝ → F := g ∘ Prod.map τ id
  have hg' : IsPLHomeomorphOn g' (P ×ˢ Icc (0 : ℝ) 1) B :=
    (hτ.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans hg
  have hseam' : ∀ x ∈ P, f (x, 1) = g' (x, 0) := fun x hx => (hseam x hx).symm
  obtain ⟨ρ, hρ, hρ0, hρ1, hρX⟩ :=
    exists_isPLHomeomorphOn_prism_stack hP hf hg' hseam' hinter
  have htop : ρ '' (P ×ˢ ({1} : Set ℝ)) = g '' (P ×ˢ ({1} : Set ℝ)) := by
    calc
      ρ '' (P ×ˢ ({1} : Set ℝ)) = (fun x : E => ρ (x, 1)) '' P := by
        rw [← (hP.isPLHomeomorphOn_prod_const 1).image_eq, image_image]
      _ = (fun x : E => g' (x, 1)) '' P := image_congr fun x hx => hρ1 x hx
      _ = (fun x : E => g (τ x, 1)) '' P := rfl
      _ = g '' (P ×ˢ ({1} : Set ℝ)) := by
        have hPtop : (fun x : E => (x, 1)) '' P = P ×ˢ ({1} : Set ℝ) :=
          (hP.isPLHomeomorphOn_prod_const 1).image_eq
        rw [show (fun x : E => g (τ x, 1)) =
          g ∘ Prod.map τ id ∘ (fun x : E => (x, 1)) by rfl]
        rw [image_comp, image_comp, hPtop, prodMap_image_prod, image_id, hτ.image_eq]
  have hmarkρ : ρ (p, 1) = g (p, 1) := by
    rw [hρ1 p hp]
    change g (τ p, 1) = g (p, 1)
    rw [hτp]
  have haxis : ρ '' ({p} ×ˢ Icc (0 : ℝ) 1) =
      f '' ({p} ×ˢ Icc (0 : ℝ) 1) ∪ g '' ({p} ×ˢ Icc (0 : ℝ) 1) := by
    rw [hρX {p} (singleton_subset_iff.mpr hp)]
    congr 1
    change (g ∘ Prod.map τ id) '' ({p} ×ˢ Icc (0 : ℝ) 1) =
      g '' ({p} ×ˢ Icc (0 : ℝ) 1)
    rw [image_comp, prodMap_image_prod, image_id]
    simp only [image_singleton, hτp]
  exact ⟨ρ, hρ, hρ0, htop, hmarkρ, haxis⟩

theorem exists_cylindricalDiagram_of_marked_prism_pair
    {P : Set E} (hP : IsPolyhedron P) {A B : Set F} {f g : E × ℝ → F}
    (hf : IsPLHomeomorphOn f (P ×ˢ Icc (0 : ℝ) 1) A)
    (hg : IsPLHomeomorphOn g (P ×ˢ Icc (0 : ℝ) 1) B)
    (hcap : f '' (P ×ˢ {(1 : ℝ)}) = g '' (P ×ˢ {(0 : ℝ)}))
    (hclose : g '' (P ×ˢ {(1 : ℝ)}) = f '' (P ×ˢ {(0 : ℝ)}))
    (hinter : A ∩ B = f '' (P ×ˢ {(0 : ℝ)}) ∪ f '' (P ×ˢ {(1 : ℝ)}))
    {p : E} (hp : p ∈ P) (hmark : f (p, 1) = g (p, 0))
    (hclosed : g (p, 1) = f (p, 0)) :
    ∃ ρ : E × ℝ → F, IsCylindricalDiagram ρ P (A ∪ B) ∧
      ρ (p, 0) = ρ (p, 1) ∧
      ρ '' ({p} ×ˢ Icc (0 : ℝ) 1) =
        f '' ({p} ×ˢ Icc (0 : ℝ) 1) ∪ g '' ({p} ×ˢ Icc (0 : ℝ) 1) := by
  classical
  obtain ⟨f', g', hf', hg', hzero, hone, hmid, hseam, hg'p, haxisf, haxisg⟩ :=
    exists_marked_half_prisms hP hf hg hcap hp hmark
  have hzero' : f' '' (P ×ˢ {(0 : ℝ)}) = f '' (P ×ˢ {(0 : ℝ)}) := by
    apply image_congr
    rintro ⟨x, t⟩ ⟨hx, rfl⟩
    exact hzero x hx
  have hmid' : f' '' (P ×ˢ {(1 / 2 : ℝ)}) = f '' (P ×ˢ {(1 : ℝ)}) := by
    have h₁ : (fun x : E => (x, (1 / 2 : ℝ))) '' P = P ×ˢ {(1 / 2 : ℝ)} :=
      (hP.isPLHomeomorphOn_prod_const (1 / 2)).image_eq
    have h₂ : (fun x : E => (x, (1 : ℝ))) '' P = P ×ˢ {(1 : ℝ)} :=
      (hP.isPLHomeomorphOn_prod_const 1).image_eq
    rw [← h₁, ← h₂, image_image, image_image]
    exact (show EqOn (fun x => f' (x, 1 / 2)) (fun x => f (x, 1)) P from hmid).image_eq
  let ρ := (P ×ˢ Icc (0 : ℝ) (1 / 2)).piecewise f' g'
  have hleft : EqOn ρ f' (P ×ˢ Icc (0 : ℝ) (1 / 2)) :=
    (P ×ˢ Icc (0 : ℝ) (1 / 2)).piecewise_eqOn f' g'
  have hright : EqOn ρ g' (P ×ˢ Icc (1 / 2 : ℝ) 1) := by
    intro x hx
    by_cases hx' : x ∈ P ×ˢ Icc (0 : ℝ) (1 / 2)
    · exact (hleft hx').trans (hseam ⟨hx.1, le_antisymm hx'.2.2 hx.2.1⟩)
    · exact (P ×ˢ Icc (0 : ℝ) (1 / 2)).piecewise_eq_of_notMem f' g' hx'
  refine ⟨ρ, isCylindricalDiagram_piecewise hP hf' hg' hzero'
    (hone.trans hclose) hmid' hseam hinter, ?_, ?_⟩
  · exact ((hleft ⟨hp, by norm_num⟩).trans (hzero p hp)).trans
      (((hright ⟨hp, by norm_num⟩).trans hg'p).trans hclosed).symm
  · have hunion : ({p} ×ˢ Icc (0 : ℝ) (1 / 2)) ∪
        ({p} ×ˢ Icc (1 / 2 : ℝ) 1) = {p} ×ˢ Icc (0 : ℝ) 1 := by
      rw [← prod_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    conv_lhs => rw [← hunion, image_union]
    have hleft' := hleft.mono (prod_mono (singleton_subset_iff.mpr hp) Subset.rfl)
    have hright' := hright.mono (prod_mono (singleton_subset_iff.mpr hp) Subset.rfl)
    rw [hleft'.image_eq, hright'.image_eq, haxisf, haxisg]

end DifferentialGeometry.Topology.PiecewiseLinear

end MarkedPrismGluing

section CyclicMarkedPrisms
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

theorem exists_isPLHomeomorphOn_prism_biUnion_of_marked_chain
    {P : Set E} (hP : IsPolyhedron P) {p : E} (hp : p ∈ P)
    {C : ℕ → Set F} {ρ : ℕ → E × ℝ → F} (n : ℕ)
    (hρ : ∀ i ≤ n, IsPLHomeomorphOn (ρ i) (P ×ˢ Icc (0 : ℝ) 1) (C i))
    (hcap : ∀ i < n, ρ i '' (P ×ˢ {(1 : ℝ)}) = ρ (i + 1) '' (P ×ˢ {(0 : ℝ)}))
    (hmeet : ∀ i < n, C i ∩ C (i + 1) = ρ i '' (P ×ˢ {(1 : ℝ)}))
    (hfar : ∀ i j, j ≤ n → i + 1 < j → Disjoint (C i) (C j))
    (hmark : ∀ i < n, ρ i (p, 1) = ρ (i + 1) (p, 0)) :
    ∃ f : E × ℝ → F,
      IsPLHomeomorphOn f (P ×ˢ Icc (0 : ℝ) 1) (⋃ i ∈ Finset.range (n + 1), C i) ∧
      (∀ x ∈ P, f (x, 0) = ρ 0 (x, 0)) ∧
      f '' (P ×ˢ {(1 : ℝ)}) = ρ n '' (P ×ˢ {(1 : ℝ)}) ∧
      f (p, 1) = ρ n (p, 1) ∧
      f '' ({p} ×ˢ Icc (0 : ℝ) 1) =
        ⋃ i ∈ Finset.range (n + 1), ρ i '' ({p} ×ˢ Icc (0 : ℝ) 1) := by
  induction n with
  | zero =>
    refine ⟨ρ 0, ?_, fun _ _ => rfl, rfl, rfl, ?_⟩
    · simpa using hρ 0 le_rfl
    · simp
  | succ n ih =>
    obtain ⟨f, hf, hf₀, hf₁, hfp, hfaxis⟩ := ih (fun i hi => hρ i (by omega))
      (fun i hi => hcap i (by omega)) (fun i hi => hmeet i (by omega))
      (fun i j hj hij => hfar i j (by omega) hij) (fun i hi => hmark i (by omega))
    have hinter : (⋃ i ∈ Finset.range (n + 1), C i) ∩ C (n + 1) =
        f '' (P ×ˢ {(1 : ℝ)}) := by
      rw [hf₁, iUnion₂_inter]
      apply Subset.antisymm
      · refine iUnion₂_subset fun i hi => ?_
        have hi' : i < n + 1 := Finset.mem_range.mp hi
        by_cases hin : i = n
        · rw [hin, hmeet n (by omega)]
        · rw [(hfar i (n + 1) le_rfl (by omega)).inter_eq]
          exact empty_subset _
      · intro y hy
        exact mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (by omega),
          (hmeet n (by omega)).symm ▸ hy⟩
    obtain ⟨g, hg, hg₀, hg₁, hgp, hgaxis⟩ :=
      exists_isPLHomeomorphOn_prism_union_of_marked_cap hP hf (hρ (n + 1) le_rfl)
        (hf₁.trans (hcap n (by omega))) hinter hp (hfp.trans (hmark n (by omega)))
    refine ⟨g, ?_, fun x hx => (hg₀ x hx).trans (hf₀ x hx), hg₁, hgp, ?_⟩
    · rw [Finset.range_add_one, Finset.set_biUnion_insert, union_comm]
      exact hg
    · rw [Finset.range_add_one, Finset.set_biUnion_insert, union_comm, hgaxis, hfaxis]

theorem exists_cylindricalDiagram_biUnion_of_marked_cycle
    {P : Set E} (hP : IsPolyhedron P) {p : E} (hp : p ∈ P)
    {C : ℕ → Set F} {ρ : ℕ → E × ℝ → F} (n : ℕ)
    (hρ : ∀ i ≤ n + 2, IsPLHomeomorphOn (ρ i) (P ×ˢ Icc (0 : ℝ) 1) (C i))
    (hcap : ∀ i < n + 2,
      ρ i '' (P ×ˢ {(1 : ℝ)}) = ρ (i + 1) '' (P ×ˢ {(0 : ℝ)}))
    (hmeet : ∀ i < n + 2, C i ∩ C (i + 1) = ρ i '' (P ×ˢ {(1 : ℝ)}))
    (hclose : ρ (n + 2) '' (P ×ˢ {(1 : ℝ)}) = ρ 0 '' (P ×ˢ {(0 : ℝ)}))
    (hlast : C 0 ∩ C (n + 2) = ρ 0 '' (P ×ˢ {(0 : ℝ)}))
    (hfar : ∀ i j, j ≤ n + 2 → i + 1 < j →
      (i, j) ≠ (0, n + 2) → Disjoint (C i) (C j))
    (hmark : ∀ i < n + 2, ρ i (p, 1) = ρ (i + 1) (p, 0))
    (hclosed : ρ (n + 2) (p, 1) = ρ 0 (p, 0)) :
    ∃ f : E × ℝ → F, IsCylindricalDiagram f P (⋃ i ∈ Finset.range (n + 3), C i) ∧
      f (p, 0) = f (p, 1) ∧ f '' ({p} ×ˢ Icc (0 : ℝ) 1) =
        ⋃ i ∈ Finset.range (n + 3), ρ i '' ({p} ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨f, hf, hf₀, hf₁, hfp, hfaxis⟩ :=
    exists_isPLHomeomorphOn_prism_biUnion_of_marked_chain hP hp (n + 1)
      (fun i hi => hρ i (by omega)) (fun i hi => hcap i (by omega))
      (fun i hi => hmeet i (by omega))
      (fun i j hj hij => hfar i j (by omega) hij
        (fun h => by simp only [Prod.mk.injEq] at h; omega))
      (fun i hi => hmark i (by omega))
  have hf₀' : f '' (P ×ˢ {(0 : ℝ)}) = ρ 0 '' (P ×ˢ {(0 : ℝ)}) := by
    apply image_congr
    rintro ⟨x, t⟩ ⟨hx, rfl⟩
    exact hf₀ x hx
  have hinter : (⋃ i ∈ Finset.range (n + 2), C i) ∩ C (n + 2) =
      f '' (P ×ˢ {(0 : ℝ)}) ∪ f '' (P ×ˢ {(1 : ℝ)}) := by
    rw [hf₀', hf₁, iUnion₂_inter]
    apply Subset.antisymm
    · refine iUnion₂_subset fun i hi => ?_
      have hi' : i < n + 2 := Finset.mem_range.mp hi
      by_cases hi0 : i = 0
      · rw [hi0, hlast]
        exact subset_union_left
      by_cases hin : i = n + 1
      · rw [hin, hmeet (n + 1) (by omega)]
        exact subset_union_right
      · rw [(hfar i (n + 2) le_rfl (by omega)
          (fun h => by simp only [Prod.mk.injEq] at h; omega)).inter_eq]
        exact empty_subset _
    · intro y hy
      rcases hy with hy | hy
      · exact mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega), hlast.symm ▸ hy⟩
      · exact mem_iUnion₂.mpr ⟨n + 1, Finset.mem_range.mpr (by omega),
          (hmeet (n + 1) (by omega)).symm ▸ hy⟩
  obtain ⟨g, hg, hgclosed, hgaxis⟩ := exists_cylindricalDiagram_of_marked_prism_pair hP hf
    (hρ (n + 2) le_rfl) (hf₁.trans (hcap (n + 1) (by omega)))
    (hclose.trans hf₀'.symm) hinter hp (hfp.trans (hmark (n + 1) (by omega)))
    (hclosed.trans (hf₀ p hp).symm)
  refine ⟨g, ?_, hgclosed, ?_⟩
  · rw [show n + 3 = (n + 2) + 1 by omega,
      Finset.range_add_one, Finset.set_biUnion_insert, union_comm]
    exact hg
  · rw [show n + 3 = (n + 2) + 1 by omega,
      Finset.range_add_one, Finset.set_biUnion_insert, union_comm, hgaxis, hfaxis]

open Fin.NatCast in
theorem exists_cylindricalDiagram_iUnion_of_marked_cycle
    {P : Set E} (hP : IsPolyhedron P) {p : E} (hp : p ∈ P)
    (n : ℕ) (C : Fin (n + 3) → Set F) (ρ : Fin (n + 3) → E × ℝ → F)
    (hρ : ∀ i, IsPLHomeomorphOn (ρ i) (P ×ˢ Icc (0 : ℝ) 1) (C i))
    (hmeet : ∀ i, C i ∩ C (i + 1) = ρ i '' (P ×ˢ {(1 : ℝ)}))
    (hcap : ∀ i, ρ i '' (P ×ˢ {(1 : ℝ)}) = ρ (i + 1) '' (P ×ˢ {(0 : ℝ)}))
    (hfar : ∀ i j, i ≠ j → j ≠ i + 1 → i ≠ j + 1 → Disjoint (C i) (C j))
    (hmark : ∀ i, ρ i (p, 1) = ρ (i + 1) (p, 0)) :
    ∃ f : E × ℝ → F, IsCylindricalDiagram f P (⋃ i, C i) ∧
      f (p, 0) = f (p, 1) ∧
      f '' ({p} ×ˢ Icc (0 : ℝ) 1) = ⋃ i, ρ i '' ({p} ×ˢ Icc (0 : ℝ) 1) := by
  let e : ℕ → Fin (n + 3) := fun i => (i : Fin (n + 3))
  have he (i : ℕ) (hi : i < n + 3) : (e i).val = i := Nat.mod_eq_of_lt hi
  have hsucc (i : ℕ) : e (i + 1) = e i + 1 := by simp only [e, Nat.cast_add, Nat.cast_one]
  have hend : e (n + 2) + 1 = e 0 := by
    calc
      e (n + 2) + 1 = e (n + 2 + 1) := (hsucc _).symm
      _ = e (n + 3) := congrArg e (by omega)
      _ = e 0 := by simp only [e, Fin.natCast_self, Nat.cast_zero]
  have hfar' (i j : ℕ) (hj : j ≤ n + 2) (hij : i + 1 < j)
      (hnot : (i, j) ≠ (0, n + 2)) : Disjoint (C (e i)) (C (e j)) := by
    have hi : i < n + 3 := by omega
    have hj' : j < n + 3 := by omega
    apply hfar
    · intro h
      have hv := congrArg Fin.val h
      rw [he i hi, he j hj'] at hv
      omega
    · intro h
      have hv := congrArg Fin.val h
      rw [← hsucc, he j hj', he (i + 1) (by omega)] at hv
      omega
    · intro h
      by_cases hjlast : j = n + 2
      · subst j
        rw [hend] at h
        have hv := congrArg Fin.val h
        rw [he i hi, he 0 (by omega)] at hv
        exact hnot (Prod.ext hv rfl)
      · have hv := congrArg Fin.val h
        rw [← hsucc, he i hi, he (j + 1) (by omega)] at hv
        omega
  obtain ⟨f, hf, hfclosed, hfaxis⟩ := exists_cylindricalDiagram_biUnion_of_marked_cycle
    hP hp (C := fun i => C (e i)) (ρ := fun i => ρ (e i)) n
    (fun i _ => hρ (e i))
    (fun i _ => by simpa only [hsucc] using hcap (e i))
    (fun i _ => by simpa only [hsucc] using hmeet (e i))
    (by simpa only [hend] using hcap (e (n + 2)))
    (by rw [inter_comm]; simpa only [hend] using
      (hmeet (e (n + 2))).trans (hcap (e (n + 2))))
    hfar' (fun i _ => by simpa only [hsucc] using hmark (e i))
    (by simpa only [hend] using hmark (e (n + 2)))
  have hcover (A : Fin (n + 3) → Set F) :
      (⋃ i ∈ Finset.range (n + 3), A (e i)) = ⋃ i, A i := by
    apply Subset.antisymm
    · exact iUnion₂_subset fun i _ => subset_iUnion A (e i)
    · refine iUnion_subset fun i x hx => ?_
      have hei : e i.val = i := Fin.ext (he i.val i.isLt)
      exact mem_iUnion₂.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, hei.symm ▸ hx⟩
  exact ⟨f, hcover C ▸ hf, hfclosed,
    hfaxis.trans (hcover (fun i => ρ i '' ({p} ×ˢ Icc (0 : ℝ) 1)))⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end CyclicMarkedPrisms

section MarkedPrismCycleBuffer
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Convexity.StdSimplex.coordinateSet ℝ (Fin 3)
local notation "p" => (stdCenter 1 : Fin 3 → ℝ)

theorem exists_thickening_marked_cycle
    (n : ℕ) (C : Fin (n + 3) → Set E3)
    (ρ : Fin (n + 3) → (Fin 3 → ℝ) × ℝ → E3)
    (hρ : ∀ i, IsPLHomeomorphOn (ρ i) (Δ ×ˢ Icc (0 : ℝ) 1) (C i))
    (hmeet : ∀ i, C i ∩ C (i + 1) = ρ i '' (Δ ×ˢ {(1 : ℝ)}))
    (hcap : ∀ i, ρ i '' (Δ ×ˢ {(1 : ℝ)}) = ρ (i + 1) '' (Δ ×ˢ {(0 : ℝ)}))
    (hfar : ∀ i j, i ≠ j → j ≠ i + 1 → i ≠ j + 1 → Disjoint (C i) (C j))
    (hmark : ∀ i, ρ i (p, 1) = ρ (i + 1) (p, 0))
    {U : Set E3} (hU : IsOpen U) (hCU : ∀ i, C i ⊆ U) :
    ∃ P : Set E3, P ⊆ U ∧ (⋃ i, C i) ⊆ interior P ∧
      ∃ Φ : (Metric.closedBall (0 : E2) 1 × Metric.sphere (0 : E2) 1) ≃ₜ P,
        (⋃ i, ρ i '' ({p} ×ˢ Icc (0 : ℝ) 1)) =
          Subtype.val '' (Φ '' {z | (z.1 : E2) = 0}) := by
  have hp : p ∈ Δ :=
    openSimplex_stdVertices_subset_stdSimplex (stdCenter_mem_openSimplex 1)
  obtain ⟨f, hf, hclosed, haxis⟩ := exists_cylindricalDiagram_iUnion_of_marked_cycle
    (isPLBall_stdSimplex 2).isPolyhedron hp n C ρ hρ hmeet hcap hfar hmark
  obtain ⟨P, hPU, hCP, Φ, hΦ⟩ :=
    hf.exists_thickening_marked_stdCenter hclosed hU (iUnion_subset hCU)
  exact ⟨P, hPU, hCP, Φ, haxis.symm.trans hΦ⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end MarkedPrismCycleBuffer

section CompactRimCoreBuffer
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Convexity.StdSimplex.coordinateSet ℝ (Fin 3)
local notation "p" => (stdCenter 1 : Fin 3 → ℝ)

theorem exists_marked_graphDualCell_prisms_triangle
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hKM : K.faces ⊆ M.faces)
    (hKint : K.space ⊆ interior M.space) (s : CompactSimplexIndex K 3)
    (v : Fin 3 → E3) (hv : ∀ i, v i ∈ s.1) (hinj : Function.Injective v) :
    let L := restrict K (compactGraphSkeleton K)
    let C := fun i => (graphDualCell M L (v i)).space
    ∃ ρ : Fin 3 → (Fin 3 → ℝ) × ℝ → E3,
      (∀ i, IsPLHomeomorphOn (ρ i) (Δ ×ˢ Icc (0 : ℝ) 1) (C i)) ∧
      (∀ i, ρ i '' (Δ ×ˢ {(0 : ℝ)}) = C (i + 2) ∩ C i) ∧
      (∀ i, ρ i '' (Δ ×ˢ {(1 : ℝ)}) = C i ∩ C (i + 1)) ∧
      (∀ i, ρ i (p, 1) = ρ (i + 1) (p, 0)) ∧
      ∀ i, ρ i '' ({p} ×ˢ Icc (0 : ℝ) 1) = compactSimplexRim s.1 ∩ C i := by
  classical
  let L := restrict K (compactGraphSkeleton K)
  let C := fun i => (graphDualCell M L (v i)).space
  have hvK (i : Fin 3) : {v i} ∈ K.faces := K.down_closed s.2.1
    (Finset.singleton_subset_iff.mpr (hv i)) (Finset.singleton_nonempty _)
  have hvL (i : Fin 3) : {v i} ∈ L.faces :=
    ⟨hvK i, convexHull_subset_compactGraphSkeleton (hvK i) (by simp)⟩
  have hLM : L.faces ⊆ M.faces := (restrict_faces_subset K _).trans hKM
  have hcard : ∀ t ∈ L.faces, t.card ≤ 2 :=
    fun _ ht => card_le_two_of_mem_restrict_compactGraphSkeleton ht
  have hC (i : Fin 3) : IsPLBall 3 (C i) :=
    hM.isPLBall_graphDualCell M L hLM hcard (hvL i)
  have hprev (i : Fin 3) : i + 2 ≠ i := by decide +revert
  have hnext (i : Fin 3) : i ≠ i + 1 := by decide +revert
  have hprevnext (i : Fin 3) : i + 2 ≠ i + 1 := by decide +revert
  have hcyc (i : Fin 3) : (i + 2) + 1 = i := by decide +revert
  have hcyc' (i : Fin 3) : (i + 1) + 2 = i := by decide +revert
  obtain ⟨r, hr⟩ := exists_centered_graphDualCell_caps_triangle M K hM hKM hKint s v hv hinj
  have hr0 (i : Fin 3) : IsPLHomeomorphOn (r (i + 2)) Δ (C (i + 2) ∩ C i) := by
    simpa only [hcyc] using (hr (i + 2)).1
  have hr1 (i : Fin 3) : IsPLHomeomorphOn (r i) Δ (C i ∩ C (i + 1)) := (hr i).1
  have hD0 (i : Fin 3) : C (i + 2) ∩ C i ⊆ frontier (C i) := by
    have hd : IsPLBall 2 (C i ∩ C (i + 2)) := by
      rw [inter_comm]
      exact ⟨r (i + 2), hr0 i⟩
    exact fun _ hx => (hC (i + 2)).inter_subset_frontier_of_isPLBall hd (by decide)
      ⟨hx.2, hx.1⟩
  have hD1 (i : Fin 3) : C i ∩ C (i + 1) ⊆ frontier (C i) :=
    (hC (i + 1)).inter_subset_frontier_of_isPLBall ⟨r i, hr1 i⟩ (by decide)
  have hdis (i : Fin 3) : Disjoint (C (i + 2) ∩ C i) (C i ∩ C (i + 1)) := by
    have ht := graphDualCell_triple_inter_eq_empty M L hLM hcard
      (hvL (i + 2)) (hvL i) (hvL (i + 1))
      (fun h => hprev i (hinj h)) (fun h => hprevnext i (hinj h))
      (fun h => hnext i (hinj h))
    exact disjoint_left.mpr fun x hx hy =>
      Set.notMem_empty x (ht ▸ show x ∈ (C (i + 2) ∩ C i) ∩ C (i + 1) from ⟨hx, hy.2⟩)
  have hprism (i : Fin 3) := exists_marked_prism_of_isBridgeDisk (hC i) (hD0 i) (hD1 i)
    (hdis i) (hr0 i) (hr1 i) (hr i).2.2
  choose ρ hρ hρ0 hρ1 hmark0 hmark1 haxis using hprism
  refine ⟨ρ, hρ, hρ0, hρ1, fun i => ?_, haxis⟩
  rw [hmark1, hmark0, hcyc']

theorem exists_compactRimCoreBuffer
    {M K : Geometry.SimplicialComplex ℝ E3} [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hKM : K.faces ⊆ M.faces)
    (hKint : K.space ⊆ interior M.space) (s : CompactSimplexIndex K 3) :
    let L := restrict K (compactGraphSkeleton K)
    let Ns := ⋃ v ∈ (s.1 : Set E3), (graphDualCell M L v).space
    ∃ P : Set E3, P ⊆ interior M.space ∧ Ns ⊆ interior P ∧
      ∃ Φ : (Metric.closedBall (0 : E2) 1 × Metric.sphere (0 : E2) 1) ≃ₜ P,
        compactSimplexRim s.1 =
          Subtype.val '' (Φ '' {q | (q.1 : E2) = 0}) := by
  classical
  let : DecidableEq E3 := Classical.decEq E3
  let L := restrict K (compactGraphSkeleton K)
  let e : Fin 3 ≃ s.1 := (Fintype.equivFinOfCardEq (by simpa using s.2.2)).symm
  let v (i : Fin 3) : E3 := e i
  let C (i : Fin 3) := (graphDualCell M L (v i)).space
  have hv (i : Fin 3) : v i ∈ s.1 := (e i).2
  have hinj : Function.Injective v := fun i j hij => e.injective (Subtype.ext hij)
  have hLM : L.faces ⊆ M.faces := (restrict_faces_subset K _).trans hKM
  have hcyc' (i : Fin 3) : (i + 1) + 2 = i := by decide +revert
  obtain ⟨ρ, hρ, hρ0, hρ1, hmark, haxis⟩ :=
    exists_marked_graphDualCell_prisms_triangle M K hM hKM hKint s v hv hinj
  have hmeet (i : Fin 3) : C i ∩ C (i + 1) = ρ i '' (Δ ×ˢ {(1 : ℝ)}) :=
    (hρ1 i).symm
  have hcap (i : Fin 3) : ρ i '' (Δ ×ˢ {(1 : ℝ)}) =
      ρ (i + 1) '' (Δ ×ˢ {(0 : ℝ)}) := by
    rw [hρ1, hρ0, hcyc']
  have hfar (i j : Fin 3) (hij : i ≠ j) (hji : j ≠ i + 1) (hij' : i ≠ j + 1) :
      Disjoint (C i) (C j) := by
    have hc : ∀ i j : Fin 3, i ≠ j → j ≠ i + 1 → i ≠ j + 1 → False := by decide
    exact (hc i j hij hji hij').elim
  have hNint : (derivedNeighborhood M L).space ⊆ interior M.space :=
    derivedNeighborhood_space_subset_interior (A := M) (K := L) (n := 2) (by simp) hM hLM
      ((space_mono_of_faces_subset (restrict_faces_subset K _)).trans hKint)
  obtain ⟨P, hPM, hCP, Φ, hΦ⟩ := exists_thickening_marked_cycle 0 C ρ hρ hmeet hcap hfar
    hmark isOpen_interior (fun i => (graphDualCell_space_subset M L (v i)).trans hNint)
  have heq : (⋃ i : Fin 3, C i) = ⋃ z ∈ (s.1 : Set E3), (graphDualCell M L z).space := by
    apply Subset.antisymm
    · exact iUnion_subset fun i => subset_iUnion₂_of_subset (v i) (hv i) subset_rfl
    · refine iUnion₂_subset fun z hz => ?_
      obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
      have hiz : v i = z := congrArg Subtype.val hi
      exact subset_iUnion_of_subset i (by rw [← hiz])
  have hrim : compactSimplexRim s.1 ⊆ ⋃ i, C i := by
    rw [heq]
    exact compactSimplexRim_subset_iUnion_graphDualCells M K hKM s
  have haxes : (⋃ i, ρ i '' ({p} ×ˢ Icc (0 : ℝ) 1)) =
      compactSimplexRim s.1 := by
    simp_rw [haxis]
    rw [← inter_iUnion, inter_eq_left.mpr hrim]
  exact ⟨P, hPM, heq ▸ hCP, Φ, haxes.symm.trans hΦ⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end CompactRimCoreBuffer
