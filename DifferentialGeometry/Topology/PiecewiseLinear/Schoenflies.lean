/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.HeightFiberCircle
public import DifferentialGeometry.Topology.PlanarJordan.RegionRecognition
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHeightLevelTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.HeightRotation
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceFilling
public import DifferentialGeometry.Topology.PiecewiseLinear.FiniteGraphCircles
public import DifferentialGeometry.Analysis.Order.ENatSummation
public import DifferentialGeometry.Topology.PiecewiseLinear.OppositeTriangleCapPerturbation
public import DifferentialGeometry.Topology.PiecewiseLinear.SchoenfliesInput
public import DifferentialGeometry.Topology.PiecewiseLinear.SlabFaceTransport
public import DifferentialGeometry.Topology.PiecewiseLinear.FreeCellSlab
public import DifferentialGeometry.Topology.PiecewiseLinear.ClosedStarFiber
public import DifferentialGeometry.Topology.PiecewiseLinear.RelativeFreeDiskCell
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHeightTopology
public import DifferentialGeometry.Topology.SlabBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.HeightHalfDisk
public import DifferentialGeometry.Topology.PiecewiseLinear.PlanarSpanningDisk
public import DifferentialGeometry.Topology.PiecewiseLinear.SphereCellPush
public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryMonotonicity
public import DifferentialGeometry.Topology.PiecewiseLinear.PLDiskTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.HeightSectionDecomposition
public import DifferentialGeometry.Topology.Sets.RegularClosedDifference
public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceRegion
public import DifferentialGeometry.Topology.PiecewiseLinear.HeightFiber
public import DifferentialGeometry.Topology.PiecewiseLinear.BallFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.FiberCoordinates
public import DifferentialGeometry.Topology.PiecewiseLinear.HeightIndex
public import DifferentialGeometry.Topology.PiecewiseLinear.TransverseHeight
public import DifferentialGeometry.Topology.PiecewiseLinear.FaceInterior
public import DifferentialGeometry.Topology.PiecewiseLinear.SlabFiberInterior
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSimplexTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.ClosedStarCone
public import DifferentialGeometry.Analysis.Convex.HeightRange
public import DifferentialGeometry.Topology.PiecewiseLinear.ConeNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.ConeHalfSpace

public section

section HeightFilling
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_continuousLinearMap_injOn_heightIndex_eq
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsPLSphere 2 L.space) (hdim : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ L.vertices)
    {A : Set E} (hA : A.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : E →L[ℝ] ℝ, dist f ℓ < ε ∧ f ≠ 0 ∧ InjOn f A ∧
      heightIndex L.space f = heightIndex L.space ℓ := by
  have hclose : ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, dist f ℓ < ε :=
    Metric.ball_mem_nhds ℓ hε
  have hne : ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, f ≠ 0 :=
    isOpen_compl_singleton.mem_nhds hℓ
  obtain ⟨δ, hδ, hδgood⟩ := Metric.mem_nhds_iff.mp
    (hclose.and (hne.and (eventually_heightIndex_eq L hL hdim ℓ hℓ hinj)))
  obtain ⟨f, hf, hfinj⟩ := exists_continuousLinearMap_injOn hA ℓ hδ
  obtain ⟨hfclose, hfne, hfindex⟩ := hδgood hf
  exact ⟨f, hfclose, hfne, hfinj, hfindex⟩

open Classical in
theorem exists_filling_injOn_vertices_of_heightIndex_eq_zero
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsPLSphere 2 L.space) (hdim : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ L.vertices)
    (hzero : heightIndex L.space ℓ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : Geometry.SimplicialComplex ℝ E) (f : E →L[ℝ] ℝ),
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧
      (boundaryComplex 3 R).space = L.space ∧ frontier R.space = L.space ∧
      closure (interior R.space) = R.space ∧ IsConnected (interior R.space) ∧
      IsConnected R.spaceᶜ ∧ dist f ℓ < ε ∧ f ≠ 0 ∧ InjOn f R.vertices ∧
      heightIndex L.space f = 0 ∧
      ∀ r : ℝ, (∃ x ∈ L.space, f x < r) → (∃ y ∈ L.space, r < f y) →
        ∃ g : (Fin 3 → ℝ) → E,
          IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (R.space ∩ {x | f x = r}) ∧
          g '' stdSimplexBoundary 2 = L.space ∩ {x | f x = r} := by
  obtain ⟨R, hRfin, hRman, hRboundary, hRfront, hRcl, hRconn, hRext⟩ :=
    hL.isCombinatorialManifold.exists_isCombinatorialManifoldWithBoundary_boundaryComplex
      L hdim hL.isConnected
  have hvertices : R.vertices.Finite :=
    hRfin.preimage Finset.singleton_injective.injOn
  obtain ⟨f, hfclose, hfne, hfinj, hfindex⟩ :=
    exists_continuousLinearMap_injOn_heightIndex_eq L hL hdim ℓ hℓ hinj hvertices hε
  refine ⟨R, f, hRfin, hRman, hRboundary, hRfront, hRcl, hRconn, hRext,
    hfclose, hfne, hfinj, hfindex.trans hzero, ?_⟩
  let _ : Finite R.faces := hRfin.to_subtype
  let B := boundaryComplex 3 R
  let _ : Finite B.faces := (boundaryComplex_faces_finite 3 R).to_subtype
  have hB : IsPLSphere 2 B.space := hRboundary.symm ▸ hL
  have hfB : InjOn f B.vertices := hfinj.mono (fun _ hv => boundaryComplex_faces_subset 3 R hv)
  intro r hbelow habove
  have hfrontB : frontier R.space = B.space := hRfront.trans hRboundary.symm
  have hzeroB : heightIndex B.space f = 0 := by rw [hRboundary, hfindex, hzero]
  obtain ⟨g, hg, hgB⟩ := exists_isPLHomeomorphOn_filling_fiber_of_heightIndex_eq_zero
    B R hB hdim hfrontB hRcl hRconn.isPreconnected f hfne hfB hzeroB r
      (by rwa [hRboundary]) (by rwa [hRboundary])
  exact ⟨g, hg, hRboundary ▸ hgB⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end HeightFilling

section HeightIndexComparison
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem heightIndex_lt_of_embedding
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite R.faces]
    (hK : IsPLSphere 2 K.space) (hR : IsPLSphere 2 R.space)
    (hdimE : Module.finrank ℝ E = 3)
    (ℓ f : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hf : f ≠ 0)
    (hinj : InjOn ℓ K.vertices) (hfinj : InjOn f R.vertices)
    (e : heightSingularPoints R.space f ↪ heightSingularPoints K.space ℓ)
    (hle : ∀ q : heightSingularPoints R.space f,
      (levelPolygons R.space f (f q)).encard - 1 ≤
        (levelPolygons K.space ℓ (ℓ (e q))).encard - 1)
    (hstrict :
      (∃ q : heightSingularPoints R.space f,
        (levelPolygons R.space f (f q)).encard - 1 <
        (levelPolygons K.space ℓ (ℓ (e q))).encard - 1) ∨
      ∃ q : heightSingularPoints K.space ℓ, q ∉ Set.range e ∧
        0 < (levelPolygons K.space ℓ (ℓ q)).encard - 1) :
    heightIndex R.space f < heightIndex K.space ℓ := by
  have hℓlin : ℓ.toLinearMap ≠ 0 := by
    intro hz
    apply hℓ
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) hz
  have hflin : f.toLinearMap ≠ 0 := by
    intro hz
    apply hf
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) hz
  let _ : Finite (heightSingularPoints R.space f) :=
    (finite_heightSingularPoints R
      hR.isCombinatorialManifold.isCombinatorialManifoldWithBoundary
      hdimE f.toLinearMap hflin hfinj).to_subtype
  let _ : Finite (heightSingularPoints K.space ℓ) :=
    (finite_heightSingularPoints K
      hK.isCombinatorialManifold.isCombinatorialManifoldWithBoundary
      hdimE ℓ.toLinearMap hℓlin hinj).to_subtype
  apply ENat.tsum_lt_tsum_of_embedding
    (fun q : heightSingularPoints R.space f =>
      (levelPolygons R.space f (f q)).encard - 1)
    (fun q : heightSingularPoints K.space ℓ =>
      (levelPolygons K.space ℓ (ℓ q)).encard - 1) e
  · intro q
    exact (lt_of_le_of_lt tsub_le_self
      (finite_levelPolygons R
        (fun s hs => hR.isCombinatorialManifold.card_le R hs)
        hdimE f.toLinearMap hflin hfinj (f q)).encard_lt_top).ne
  · intro q
    exact (lt_of_le_of_lt tsub_le_self
      (finite_levelPolygons K
        (fun s hs => hK.isCombinatorialManifold.card_le K hs)
        hdimE ℓ.toLinearMap hℓlin hinj (ℓ q)).encard_lt_top).ne
  · exact hle
  · exact hstrict

end DifferentialGeometry.Topology.PiecewiseLinear
end HeightIndexComparison

section HeightIndexReduction
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem enat_sub_one_lt_of_add_one_le {a b : ℕ∞} (hb : b ≠ ⊤)
    (hpos : 0 < b - 1) (hle : a + 1 ≤ b) : a - 1 < b - 1 := by
  have hab : a ≤ b := (le_add_of_nonneg_right (show (0 : ℕ∞) ≤ 1 from zero_le)).trans hle
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
  lift a to ℕ using ha
  lift b to ℕ using hb
  norm_cast at *
  omega

theorem heightIndex_lt_of_singular_comparison
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite R.faces]
    (hK : IsPLSphere 2 K.space) (hR : IsPLSphere 2 R.space)
    (hdimE : Module.finrank ℝ E = 3) (ℓ f : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hf : f ≠ 0)
    (hinj : InjOn ℓ K.vertices) (hfinj : InjOn f R.vertices)
    {p q : E} (hp : p ∈ heightSingularPoints K.space ℓ)
    (hpos : 0 < (levelPolygons K.space ℓ (ℓ p)).encard - 1)
    (hother : heightSingularPoints R.space f \ {q} ⊆ heightSingularPoints K.space ℓ \ {p})
    (hcount : ∀ x ∈ K.vertices \ {p}, (levelPolygons R.space f (f x)).encard ≤
      (levelPolygons K.space ℓ (ℓ x)).encard)
    (hqcount : (levelPolygons R.space f (f q)).encard + 1 ≤
      (levelPolygons K.space ℓ (ℓ p)).encard) :
    heightIndex R.space f < heightIndex K.space ℓ := by
  classical
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro h
    apply hℓ
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) h
  have hfinite : (levelPolygons K.space ℓ (ℓ p)).encard ≠ ⊤ :=
    (finite_levelPolygons K (fun s hs => hK.isCombinatorialManifold.card_le K hs)
      hdimE ℓ.toLinearMap hlinear hinj (ℓ p)).encard_lt_top.ne
  have hpointlt := enat_sub_one_lt_of_add_one_le hfinite hpos hqcount
  let e : heightSingularPoints R.space f → heightSingularPoints K.space ℓ := fun x =>
    if hx : (x : E) = q then ⟨p, hp⟩ else ⟨x, (hother ⟨x.property, hx⟩).1⟩
  have heq : ∀ x : heightSingularPoints R.space f, (x : E) = q → (e x : E) = p := by
    intro x hx
    simp only [e, dite_eq_left hx]
  have hne : ∀ x : heightSingularPoints R.space f, (x : E) ≠ q → (e x : E) = x := by
    intro x hx
    simp only [e, dite_eq_right hx]
  have heinj : Function.Injective e := by
    intro x y hxy
    have hval := congrArg Subtype.val hxy
    by_cases hx : (x : E) = q
    · by_cases hy : (y : E) = q
      · exact Subtype.ext (hx.trans hy.symm)
      · rw [heq x hx, hne y hy] at hval
        exact ((hother ⟨y.property, hy⟩).2 hval.symm).elim
    · by_cases hy : (y : E) = q
      · rw [hne x hx, heq y hy] at hval
        exact ((hother ⟨x.property, hx⟩).2 hval).elim
      · exact Subtype.ext ((hne x hx).symm.trans (hval.trans (hne y hy)))
  apply heightIndex_lt_of_embedding K R hK hR hdimE ℓ f hℓ hf hinj hfinj ⟨e, heinj⟩
  · intro x
    by_cases hx : (x : E) = q
    · change _ ≤ (levelPolygons K.space ℓ (ℓ (e x))).encard - 1
      rw [heq x hx, hx]
      exact hpointlt.le
    · change _ ≤ (levelPolygons K.space ℓ (ℓ (e x))).encard - 1
      rw [hne x hx]
      have hxold := hother ⟨x.property, hx⟩
      have hxv := heightSingularPoints_subset_vertices K
        hK.isCombinatorialManifold.isCombinatorialManifoldWithBoundary hdimE ℓ.toLinearMap
        hlinear hinj hxold.1
      exact tsub_le_tsub_right (hcount x ⟨hxv, hxold.2⟩) 1
  · by_cases hq : q ∈ heightSingularPoints R.space f
    · refine Or.inl ⟨⟨q, hq⟩, ?_⟩
      change _ < (levelPolygons K.space ℓ (ℓ (e ⟨q, hq⟩))).encard - 1
      rw [heq ⟨q, hq⟩ rfl]
      exact hpointlt
    · refine Or.inr ⟨⟨p, hp⟩, ?_, hpos⟩
      rintro ⟨x, hx⟩
      have hxq : (x : E) ≠ q := fun h => hq (h ▸ x.property)
      have hval := congrArg Subtype.val hx
      change (e x : E) = p at hval
      rw [hne x hxq] at hval
      exact (hother ⟨x.property, hxq⟩).2 hval

theorem exists_cap_pair_heightIndex_lt_of_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLSphere 2 K.space)
    (hdimE : Module.finrank ℝ E = 3) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K.vertices) (hindex : 0 < heightIndex K.space ℓ)
    {W : Set E} (hW : IsOpen W) (hWconv : Convex ℝ W) (hKW : K.space ⊆ W) :
    ∃ (R₁ R₂ : Geometry.SimplicialComplex ℝ E) (H : E ≃ₜ E)
      (f₁ f₂ : E →L[ℝ] ℝ) (D : Set E) (u : (Fin 3 → ℝ) → E) (r : ℝ),
      R₁.faces.Finite ∧ R₂.faces.Finite ∧ IsPLSphere 2 R₁.space ∧ IsPLSphere 2 R₂.space ∧
      f₁ ≠ 0 ∧ f₂ ≠ 0 ∧ InjOn f₁ R₁.vertices ∧ InjOn f₂ R₂.vertices ∧
      heightIndex R₁.space f₁ < heightIndex K.space ℓ ∧
      heightIndex R₂.space f₂ < heightIndex K.space ℓ ∧
      IsPLHomeomorphOn H univ univ ∧ EqOn H id Wᶜ ∧ H '' K.space ⊆ W ∧
      IsPLHomeomorphOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ {x | ℓ x = r} ∧
      R₁.space ∩ R₂.space = D ∧
      (R₁.space ∪ R₂.space) \ (D \ (u '' stdSimplexBoundary 2)) = H '' K.space := by
  classical
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro h
    apply hℓ
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) h
  let _ : Fintype (heightSingularPoints K.space ℓ) :=
    (finite_heightSingularPoints K hK.isCombinatorialManifold.isCombinatorialManifoldWithBoundary
      hdimE ℓ.toLinearMap hlinear hinj).fintype
  have hsum : 0 < ∑ p : heightSingularPoints K.space ℓ,
      ((levelPolygons K.space ℓ (ℓ p)).encard - 1) := by
    simpa only [heightIndex, tsum_fintype] using hindex
  obtain ⟨p, -, hppos⟩ := Finset.sum_pos_iff.mp hsum
  obtain ⟨A, B, D, J, H, R₁, R₂, f₁, f₂, hunion, -, -, -, -, -, hlevel, hH,
    hR₁fin, hR₁space, hR₁, hR₂fin, hR₂space, hR₂, -, hf₁ne, hf₁inj, -, hf₂ne,
    hf₂inj, -, -, -, hcomparison₁, hcomparison₂, -, hfixW, hdecrease₁, hdecrease₂,
    hcap, hrecover, g, hg, hgJ⟩ :=
    exists_small_opposite_triangle_cap_pair_with_level_comparison hdimE K hK ℓ hℓ hinj
      p.property hW hWconv hKW (show (0 : ℝ) < 1 by norm_num)
  let _ : Finite R₁.faces := hR₁fin.to_subtype
  let _ : Finite R₂.faces := hR₂fin.to_subtype
  have hAK : A ⊆ K.space := subset_union_left.trans_eq hunion
  have hBK : B ⊆ K.space := subset_union_right.trans_eq hunion
  have hAcount : (levelPolygons A ℓ (ℓ p)).encard ≤
      (levelPolygons K.space ℓ (ℓ p)).encard := Set.encard_le_encard (by
    intro C hC
    exact ⟨hC.1, fun x hx => ⟨hAK (hC.2 hx).1, (hC.2 hx).2⟩⟩)
  have hBcount : (levelPolygons B ℓ (ℓ p)).encard ≤
      (levelPolygons K.space ℓ (ℓ p)).encard := Set.encard_le_encard (by
    intro C hC
    exact ⟨hC.1, fun x hx => ⟨hBK (hC.2 hx).1, (hC.2 hx).2⟩⟩)
  have hlt₁ := heightIndex_lt_of_singular_comparison K R₁ hK hR₁ hdimE ℓ f₁ hℓ hf₁ne
    hinj hf₁inj p.property hppos hcomparison₁.1 (fun x hx => (hcomparison₁.2 x hx).2)
    (hdecrease₁.trans hAcount)
  have hlt₂ := heightIndex_lt_of_singular_comparison K R₂ hK hR₂ hdimE ℓ f₂ hℓ hf₂ne
    hinj hf₂inj p.property hppos hcomparison₂.1 (fun x hx => (hcomparison₂.2 x hx).2)
    (hdecrease₂.trans hBcount)
  have hHKW : H '' K.space ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra hnot
    have heq : H x = x := H.injective (hfixW hnot)
    exact hnot (heq.symm ▸ hKW hx)
  have hu : IsPLHomeomorphOn (H ∘ g) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (H '' D) :=
    hg.trans (hH.restrict (IsPLBall.isPolyhedron ⟨g, hg⟩) (subset_univ D))
  have hub : (H ∘ g) '' stdSimplexBoundary 2 = H '' J := by rw [image_comp, hgJ]
  refine ⟨R₁, R₂, H, f₁, f₂, H '' D, H ∘ g, ℓ (H p), hR₁fin, hR₂fin, hR₁, hR₂,
    hf₁ne, hf₂ne, hf₁inj, hf₂inj, hlt₁, hlt₂, hH, hfixW, hHKW, hu, hlevel, ?_, ?_⟩
  · rw [hR₁space, hR₂space, ← image_inter H.injective, hcap]
  · rw [hR₁space, hR₂space, hub, ← image_union, ← image_sdiff H.injective,
      ← image_sdiff H.injective, hrecover]
end DifferentialGeometry.Topology.PiecewiseLinear
end HeightIndexReduction

section SchoenfliesReduction
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isSimplyEmbedded_of_heightIndex_zero_case (I : SchoenfliesInput)
    (hzero : ∀ (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))),
      Finite K.faces → IsPLSphere 2 K.space →
      ∀ ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, ℓ ≠ 0 → InjOn ℓ K.vertices →
        heightIndex K.space ℓ = 0 → IsSimplyEmbedded K.space)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsPLSphere 2 S) : IsSimplyEmbedded S := by
  classical
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hrec : ∀ n : ℕ, ∀ (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))),
      Finite K.faces → IsPLSphere 2 K.space →
      ∀ ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, ℓ ≠ 0 → InjOn ℓ K.vertices →
        heightIndex K.space ℓ = n → IsSimplyEmbedded K.space := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro K hKfin hK ℓ hℓ hinj hindex
      let _ : Finite K.faces := hKfin
      by_cases hz : heightIndex K.space ℓ = 0
      · exact hzero K hKfin hK ℓ hℓ hinj hz
      have hpos : 0 < heightIndex K.space ℓ := lt_of_le_of_ne zero_le (Ne.symm hz)
      refine ⟨hK, ?_⟩
      intro W hWconv hW hKW
      obtain ⟨R₁, R₂, H, f₁, f₂, D, u, r, hR₁fin, hR₂fin, hR₁, hR₂, hf₁ne, hf₂ne,
        hf₁inj, hf₂inj, hlt₁, hlt₂, hH, hfixW, hHKW, hu, hDlevel, hinter, hrecover⟩ :=
        exists_cap_pair_heightIndex_lt_of_pos K hK hdim ℓ hℓ hinj hpos hW hWconv hKW
      let _ : Finite R₁.faces := hR₁fin.to_subtype
      let _ : Finite R₂.faces := hR₂fin.to_subtype
      have hf₁linear : f₁.toLinearMap ≠ 0 := by
        intro h
        apply hf₁ne
        ext x
        exact congrArg (fun a : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ => a x) h
      have hf₂linear : f₂.toLinearMap ≠ 0 := by
        intro h
        apply hf₂ne
        ext x
        exact congrArg (fun a : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ => a x) h
      have hcast₁ : ((heightIndex R₁.space f₁).toNat : ℕ∞) = heightIndex R₁.space f₁ :=
        natCast_toNat_heightIndex R₁ hR₁.isCombinatorialManifold hdim
        f₁.toLinearMap hf₁linear hf₁inj
      have hcast₂ : ((heightIndex R₂.space f₂).toNat : ℕ∞) = heightIndex R₂.space f₂ :=
        natCast_toNat_heightIndex R₂ hR₂.isCombinatorialManifold hdim
        f₂.toLinearMap hf₂linear hf₂inj
      have hnat₁ : (heightIndex R₁.space f₁).toNat < n := by
        rw [← ENat.natCast_lt_natCast, hcast₁, ← hindex]
        exact hlt₁
      have hnat₂ : (heightIndex R₂.space f₂).toNat < n := by
        rw [← ENat.natCast_lt_natCast, hcast₂, ← hindex]
        exact hlt₂
      have hsimple₁ := ih _ hnat₁ R₁ inferInstance hR₁ f₁ hf₁ne hf₁inj hcast₁.symm
      have hsimple₂ := ih _ hnat₂ R₂ inferInstance hR₂ f₂ hf₂ne hf₂inj hcast₂.symm
      have hlinear : ℓ.toLinearMap ≠ 0 := by
        intro h
        apply hℓ
        ext x
        exact congrArg (fun a : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ => a x) h
      have hsimple := I.isSimplyEmbedded_union_sdiff_diskInterior R₁.space R₂.space D u
        ℓ.toLinearMap r hsimple₁ hsimple₂ hu hlinear hDlevel hinter
      rw [hrecover] at hsimple
      obtain ⟨T, G, hT, hcard, hG, hGS, hGfix⟩ := hsimple.2 W hWconv hW hHKW
      refine ⟨T, H.trans G, hT, hcard, hH.trans hG, ?_, ?_⟩
      · change (G ∘ H) '' K.space = _
        rwa [image_comp]
      · intro x hx
        change G (H x) = x
        rw [hfixW hx]
        exact hGfix hx
  obtain ⟨K, hKfin, hKS⟩ := hS.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLSphere 2 K.space := hKS.symm ▸ hS
  have hvertices : K.vertices.Finite :=
    Set.Finite.preimage Finset.singleton_injective.injOn hKfin
  obtain ⟨ℓ, -, hℓ, hinj⟩ := exists_continuousLinearMap_ne_zero_injOn hvertices 0
    (show (0 : ℝ) < 1 by norm_num)
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro h
    apply hℓ
    ext x
    exact congrArg (fun a : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ => a x) h
  have hcast := natCast_toNat_heightIndex K hK.isCombinatorialManifold hdim
    ℓ.toLinearMap hlinear hinj
  rw [← hKS]
  exact hrec _ K inferInstance hK ℓ hℓ hinj hcast.symm

end DifferentialGeometry.Topology.PiecewiseLinear
end SchoenfliesReduction

section ClosedStarSlab
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem inter_slab_eq_closedStar_inter_of_fiber_subset
    (K A : Geometry.SimplicialComplex ℝ E) (hAK : A.faces ⊆ K.faces)
    {p : E} (hp : {p} ∈ K.faces) (hstar : closedStar K p ⊆ A.space)
    (ℓ : E →ₗ[ℝ] ℝ) {a b : ℝ} (hpheight : ℓ p ∈ Icc a b)
    (hgap : ∀ v ∈ K.vertices, v ≠ p → ℓ v < a ∨ b < ℓ v)
    (hfiber : A.space ∩ {x | ℓ x = ℓ p} ⊆ closedStar K p) :
    A.space ∩ ℓ ⁻¹' Icc a b = closedStar K p ∩ ℓ ⁻¹' Icc a b := by
  classical
  apply Subset.antisymm _ (inter_subset_inter_left _ hstar)
  rintro x ⟨hxA, hxab⟩
  refine ⟨?_, hxab⟩
  obtain ⟨T, hT, hxT⟩ := A.mem_space_iff.mp hxA
  by_cases hpT : p ∈ T
  · exact mem_iUnion₂.mpr ⟨T, ⟨hAK hT, subset_convexHull ℝ _ hpT⟩, hxT⟩
  have hvertices : ∀ v ∈ T, ℓ v < a ∨ b < ℓ v := fun v hv =>
    hgap v (K.down_closed (hAK hT) (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty
        v))
      (fun h => hpT (h ▸ hv))
  obtain ⟨f, hf, hcontrol⟩ := exists_isPLHomeomorphOn_face_slab_prism K (hAK hT) ℓ hpheight
      hvertices
  have hfx := hf.bijOn.mapsTo ⟨hxT, hxab⟩
  have hqstar := hfiber ⟨A.convexHull_subset_space hT hfx.1.1, hfx.1.2⟩
  have hiff := (hcontrol x ⟨hxT, hxab⟩).1 (starComplex K p) (starComplex_faces_subset K p)
  rw [starComplex_space K p hp] at hiff
  exact hiff.mp hqstar

end DifferentialGeometry.Topology.PiecewiseLinear
end ClosedStarSlab

section HeightFreeSlab
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_convex_slab_cell_of_ne_closedStar
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hdim : Module.finrank ℝ E = 3)
    (hreg : closure (interior K.space) = K.space)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    {p : E} (hp : {p} ∈ K.faces) {a b : ℝ} (hab : a < b) (hpheight : ℓ p ∈ Icc a b)
    (hgap : ∀ v ∈ K.vertices, v ≠ p → ℓ v < a ∨ b < ℓ v)
    {g : (Fin 3 → ℝ) → E}
    (hg : IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (K.space ∩ {x | ℓ x = ℓ p}))
    (hgBd : g '' stdSimplexBoundary 2 = frontier K.space ∩ {x | ℓ x = ℓ p})
    (hne : closedStar K p ∩ {x | ℓ x = ℓ p} ≠ K.space ∩ {x | ℓ x = ℓ p}) :
    ∃ T ∈ K.faces, T.card = 4 ∧ p ∉ T ∧
      let C := convexHull ℝ (T : Set E) ∩ ℓ ⁻¹' Icc a b
      Convex ℝ C ∧ IsPLBall 3 C ∧
        IsPLBall 2 (frontier (K.space ∩ ℓ ⁻¹' Icc a b) ∩ C) ∧
        frontier (K.space ∩ ℓ ⁻¹' Icc a b) ∩ C ⊆ frontier C := by
  classical
  obtain ⟨L, D, hLfin, hLspace, hdec, hD, hnot, hfree⟩ :=
    exists_free_heightSectionCell_outside_closedStar K hdim hreg ℓ.toLinearMap hinj hp ⟨g, hg⟩ hne
  let _ : Finite L.faces := hLfin.to_subtype
  obtain ⟨T, hT, hcard, hbelow, habove, hD_eq⟩ := mem_heightSectionCells_iff.mp hD
  have hpnot : p ∉ T := by
    intro hpT
    apply hnot
    rw [hD_eq]
    intro x hx
    exact mem_iUnion₂.mpr ⟨T, ⟨hT, subset_convexHull ℝ _ hpT⟩, hx.1⟩
  have hvertices : ∀ v ∈ T, ℓ v < a ∨ b < ℓ v := by
    intro v hv
    exact hgap v (K.down_closed hT (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty
        v))
      (fun hvp => hpnot (hvp ▸ hv))
  have hlow : ∃ v ∈ T, ℓ v ≤ a := by
    obtain ⟨v, hv, hvp⟩ := hbelow
    rcases hvertices v hv with hva | hbv
    · exact ⟨v, hv, hva.le⟩
    · exact (hbv.not_ge (hvp.le.trans hpheight.2)).elim
  have hhigh : ∃ v ∈ T, b ≤ ℓ v := by
    obtain ⟨v, hv, hpv⟩ := habove
    rcases hvertices v hv with hva | hbv
    · exact (hva.not_ge (hpheight.1.trans hpv.le)).elim
    · exact ⟨v, hv, hbv.le⟩
  let C := convexHull ℝ (T : Set E) ∩ ℓ ⁻¹' Icc a b
  have hCpoly : IsHPolytope C :=
    (isHPolytope_convexHull_of_affineIndependent T (K.indep hT)).inter_preimage
      isHPolytope_Icc ℓ.toLinearMap.toAffineMap
  have hC : IsPLBall 3 C := by
    have h := isPLBall_convexHull_inter_slab T (K.indep hT) (by simpa only [hdim] using hcard)
      ℓ.toLinearMap.toAffineMap hab hlow hhigh
    convert h using 1
    · exact hdim.symm
    · ext x
      rfl
  have hKfront : frontier K.space = (boundaryComplex 3 K).space :=
    frontier_space_eq_boundaryComplex_space_of_finrank hdim K hK
  have hgL : IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) L.space := hLspace.symm ▸ hg
  have hLboundary : (boundaryComplex 2 L).space =
      (boundaryComplex 3 K).space ∩ {x | ℓ x = ℓ p} := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex L hgL,
      simplexBoundary_stdVertices_space, hgBd, hKfront]
  have hpatch := isPLBall_slab_patch_of_isFreeDiskCell K (boundaryComplex 3 K)
    (boundaryComplex_faces_subset 3 K) hT ℓ.toLinearMap hab hpheight hvertices hdec (by
      rw [hLboundary]
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq]
      tauto)
    (hD_eq ▸ hD) (hD_eq ▸ hfree)
  have hslabBoundary := Topology.frontier_inter_preimage_Icc_of_ne_zero
    (isPolyhedron_space K).isClosed ℓ hℓ hab.le
  have hpatch' : IsPLBall 2 (frontier (K.space ∩ ℓ ⁻¹' Icc a b) ∩ C) := by
    rw [hslabBoundary, hKfront, inter_comm]
    exact hpatch
  refine ⟨T, hT, hcard, hpnot, hCpoly.convex, hC, hpatch', ?_⟩
  rintro x ⟨hx, hxC⟩
  refine ⟨subset_closure hxC, ?_⟩
  intro hint
  exact hx.2 (interior_mono (inter_subset_inter_left _ (K.convexHull_subset_space hT)) hint)

end DifferentialGeometry.Topology.PiecewiseLinear
end HeightFreeSlab

section HeightSlab
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isPLSphere_slab_of_heightIndex_eq_zero
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLSphere 2 K.space) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex K.space ℓ = 0) {a b : ℝ} (hab : a < b)
    (hbelow : ∃ y ∈ K.space, ℓ y < a) (habove : ∃ z ∈ K.space, b < ℓ z)
    {D₀ D₁ : Set E} {g₀ g₁ : (Fin 3 → ℝ) → E}
    (hg₀ : IsPLHomeomorphOn g₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hg₁ : IsPLHomeomorphOn g₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁)
    (hD₀ : D₀ ⊆ {x | ℓ x = a}) (hD₁ : D₁ ⊆ {x | ℓ x = b})
    (hg₀J : g₀ '' stdSimplexBoundary 2 = K.space ∩ {x | ℓ x = a})
    (hg₁J : g₁ '' stdSimplexBoundary 2 = K.space ∩ {x | ℓ x = b}) :
    IsPLSphere 2 ((K.space ∩ {x | a ≤ ℓ x ∧ ℓ x ≤ b}) ∪ D₀ ∪ D₁) := by
  have hbelowb : ∃ y ∈ K.space, ℓ y < b := hbelow.imp fun _ h => ⟨h.1, h.2.trans hab⟩
  have habovea : ∃ z ∈ K.space, a < ℓ z := habove.imp fun _ h => ⟨h.1, hab.trans h.2⟩
  obtain ⟨f₀, f₁, hf₀, hf₁, hf₀J, -⟩ :=
    exists_isPLHomeomorphOn_halfSpaces_of_heightIndex_eq_zero K hK hdimE ℓ hℓ hinj hzero a hbelow
        habovea
  obtain ⟨f₂, f₃, hf₂, hf₃, -, hf₃J⟩ :=
    exists_isPLHomeomorphOn_halfSpaces_of_heightIndex_eq_zero K hK hdimE ℓ hℓ hinj hzero b hbelowb
        habove
  let A := K.space ∩ {x | a ≤ ℓ x}
  let B := K.space ∩ {x | ℓ x ≤ a}
  let C := K.space ∩ {x | b ≤ ℓ x}
  let P := K.space ∩ {x | a ≤ ℓ x ∧ ℓ x ≤ b}
  have hJ₀D : K.space ∩ {x | ℓ x = a} ⊆ D₀ := by
    rw [← hg₀J]
    rintro _ ⟨x, hx, rfl⟩
    exact hg₀.bijOn.mapsTo hx.1
  have hJ₁D : K.space ∩ {x | ℓ x = b} ⊆ D₁ := by
    rw [← hg₁J]
    rintro _ ⟨x, hx, rfl⟩
    exact hg₁.bijOn.mapsTo hx.1
  have hAB : A ∪ B = K.space := by
    apply Subset.antisymm (union_subset inter_subset_left inter_subset_left)
    intro x hx
    exact (le_total a (ℓ x)).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)
  have hABinter : A ∩ B = K.space ∩ {x | ℓ x = a} := by
    ext x
    constructor
    · rintro ⟨hxA, hxB⟩
      exact ⟨hxA.1, le_antisymm hxB.2 hxA.2⟩
    · rintro ⟨hx, hxa⟩
      have hxa' : ℓ x = a := hxa
      exact ⟨⟨hx, hxa'.ge⟩, hx, hxa'.le⟩
  have hAD : A ∩ D₀ = K.space ∩ {x | ℓ x = a} := by
    ext x
    constructor
    · rintro ⟨hxA, hxD⟩
      exact ⟨hxA.1, hD₀ hxD⟩
    · rintro ⟨hx, hxa⟩
      exact ⟨⟨hx, (show ℓ x = a from hxa).ge⟩, hJ₀D ⟨hx, hxa⟩⟩
  obtain ⟨F, hF, -⟩ := exists_isPLHomeomorphOn_replace_ball
    (show IsPLBall 2 A from ⟨f₁, hf₁⟩).isPolyhedron hf₀ hg₀ hf₀J hg₀J hABinter hAD
  have hcap : IsPLSphere 2 (A ∪ D₀) := (hAB.symm ▸ hK).of_isPLHomeomorphOn hF
  have hP : IsPolyhedron P := by
    have hpoly := (show IsPLBall 2 A from ⟨f₁, hf₁⟩).isPolyhedron.inter
      (show IsPLBall 2 (K.space ∩ {x | ℓ x ≤ b}) from ⟨f₂, hf₂⟩).isPolyhedron
    have heq : A ∩ (K.space ∩ {x | ℓ x ≤ b}) = P := by
      ext x
      simp only [A, P, mem_inter_iff, mem_ofPred_eq]
      tauto
    exact heq ▸ hpoly
  have hPC : (P ∪ D₀) ∪ C = A ∪ D₀ := by
    ext x
    constructor
    · rintro ((hxP | hxD) | hxC)
      · exact Or.inl ⟨hxP.1, hxP.2.1⟩
      · exact Or.inr hxD
      · exact Or.inl ⟨hxC.1, hab.le.trans hxC.2⟩
    · rintro (hxA | hxD)
      · rcases le_total (ℓ x) b with hle | hge
        · exact Or.inl (Or.inl ⟨hxA.1, hxA.2, hle⟩)
        · exact Or.inr ⟨hxA.1, hge⟩
      · exact Or.inl (Or.inr hxD)
  have hPCinter : (P ∪ D₀) ∩ C = K.space ∩ {x | ℓ x = b} := by
    ext x
    constructor
    · rintro ⟨hxP | hxD, hxC⟩
      · exact ⟨hxP.1, le_antisymm hxP.2.2 hxC.2⟩
      · have hxa := hD₀ hxD
        have hbx : b ≤ ℓ x := hxC.2
        change ℓ x = a at hxa
        exact (hab.not_ge (hxa ▸ hbx)).elim
    · rintro ⟨hxK, hxb⟩
      have hxb' : ℓ x = b := hxb
      exact ⟨Or.inl ⟨hxK, hxb' ▸ hab.le, hxb'.le⟩, hxK, hxb'.ge⟩
  have hPD : (P ∪ D₀) ∩ D₁ = K.space ∩ {x | ℓ x = b} := by
    ext x
    constructor
    · rintro ⟨hxP | hxD₀, hxD₁⟩
      · exact ⟨hxP.1, hD₁ hxD₁⟩
      · exact (hab.ne ((hD₀ hxD₀).symm.trans (hD₁ hxD₁))).elim
    · rintro ⟨hxK, hxb⟩
      have hxb' : ℓ x = b := hxb
      exact ⟨Or.inl ⟨hxK, hxb' ▸ hab.le, hxb'.le⟩, hJ₁D ⟨hxK, hxb⟩⟩
  obtain ⟨G, hG, -⟩ := exists_isPLHomeomorphOn_replace_ball
    (hP.union (show IsPLBall 2 D₀ from ⟨g₀, hg₀⟩).isPolyhedron) hf₃ hg₁ hf₃J hg₁J hPCinter hPD
  exact (hPC.symm ▸ hcap).of_isPLHomeomorphOn hG

theorem exists_isPLSphere_slab_of_heightIndex_eq_zero
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLSphere 2 K.space) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex K.space ℓ = 0) {a b : ℝ} (hab : a < b)
    (hbelow : ∃ y ∈ K.space, ℓ y < a) (habove : ∃ z ∈ K.space, b < ℓ z)
    {W : Set E} (hW : IsOpen W) (hWconv : Convex ℝ W) (hKW : K.space ⊆ W) :
    ∃ (D₀ D₁ : Set E) (g₀ g₁ : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn g₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀ ∧
      IsPLHomeomorphOn g₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁ ∧
      g₀ '' stdSimplexBoundary 2 = K.space ∩ {x | ℓ x = a} ∧
      g₁ '' stdSimplexBoundary 2 = K.space ∩ {x | ℓ x = b} ∧
      D₀ ⊆ W ∩ {x | ℓ x = a} ∧ D₁ ⊆ W ∩ {x | ℓ x = b} ∧
      IsPLSphere 2 ((K.space ∩ {x | a ≤ ℓ x ∧ ℓ x ≤ b}) ∪ D₀ ∪ D₁) := by
  have hbelowb : ∃ y ∈ K.space, ℓ y < b := hbelow.imp fun _ h => ⟨h.1, h.2.trans hab⟩
  have habovea : ∃ z ∈ K.space, a < ℓ z := habove.imp fun _ h => ⟨h.1, hab.trans h.2⟩
  have hJ₀ := isPLSphere_one_fiber_of_heightIndex_eq_zero K hK hdimE ℓ hℓ hinj hzero a hbelow
      habovea
  have hJ₁ := isPLSphere_one_fiber_of_heightIndex_eq_zero K hK hdimE ℓ hℓ hinj hzero b hbelowb
      habove
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro h
    apply hℓ
    ext x
    exact congrArg (fun f : E →ₗ[ℝ] ℝ => f x) h
  obtain ⟨D₀, g₀, hg₀, hg₀J, hD₀⟩ := hJ₀.exists_isPLHomeomorphOn_disk_of_subset_fiber hdimE
    ℓ.toLinearMap hlinear inter_subset_right hW hWconv (inter_subset_left.trans hKW)
  obtain ⟨D₁, g₁, hg₁, hg₁J, hD₁⟩ := hJ₁.exists_isPLHomeomorphOn_disk_of_subset_fiber hdimE
    ℓ.toLinearMap hlinear inter_subset_right hW hWconv (inter_subset_left.trans hKW)
  exact ⟨D₀, D₁, g₀, g₁, hg₀, hg₁, hg₀J, hg₁J, hD₀, hD₁,
    isPLSphere_slab_of_heightIndex_eq_zero K hK hdimE ℓ hℓ hinj hzero hab hbelow habove hg₀ hg₁
      (hD₀.trans inter_subset_right) (hD₁.trans inter_subset_right) hg₀J hg₁J⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end HeightSlab

section HeightSlabSurgery
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isPLSphere_frontier_slab_of_heightIndex_eq_zero
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hS : IsPLSphere 2 (frontier K.space)) (hdim : Module.finrank ℝ E = 3)
    (hreg : closure (interior K.space) = K.space) (hconn : IsPreconnected (interior K.space))
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex (frontier K.space) ℓ = 0) {a b : ℝ} (hab : a < b)
    (hbelow : ∃ x ∈ frontier K.space, ℓ x < a) (habove : ∃ y ∈ frontier K.space, b < ℓ y) :
    IsPLSphere 2 (frontier (K.space ∩ ℓ ⁻¹' Icc a b)) := by
  classical
  let B := boundaryComplex 3 K
  let _ : Finite B.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  have hfront : frontier K.space = B.space := frontier_space_eq_boundaryComplex_space_of_finrank
      hdim K hK
  have hB : IsPLSphere 2 B.space := hfront ▸ hS
  have hBinj : InjOn ℓ B.vertices := hinj.mono (fun _ hv => boundaryComplex_faces_subset 3 K hv)
  have hbelowB : ∃ x ∈ B.space, ℓ x < a := hfront ▸ hbelow
  have haboveB : ∃ x ∈ B.space, b < ℓ x := hfront ▸ habove
  have hfiber (r : ℝ) (hr : r ∈ Icc a b) :
      ∃ g : (Fin 3 → ℝ) → E, IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
        (K.space ∩ {x | ℓ x = r}) ∧ g '' stdSimplexBoundary 2 = B.space ∩ {x | ℓ x = r} := by
    exact exists_isPLHomeomorphOn_filling_fiber_of_heightIndex_eq_zero B K hB hdim hfront hreg hconn
      ℓ hℓ hBinj (hfront ▸ hzero) r
      (hbelowB.imp fun _ hx => ⟨hx.1, hx.2.trans_le hr.1⟩)
      (haboveB.imp fun _ hx => ⟨hx.1, hr.2.trans_lt hx.2⟩)
  obtain ⟨g₀, hg₀, hg₀Bd⟩ := hfiber a ⟨le_rfl, hab.le⟩
  obtain ⟨g₁, hg₁, hg₁Bd⟩ := hfiber b ⟨hab.le, le_rfl⟩
  have h := isPLSphere_slab_of_heightIndex_eq_zero B hB hdim ℓ hℓ hBinj (hfront ▸ hzero)
    hab hbelowB haboveB hg₀ hg₁ inter_subset_right inter_subset_right hg₀Bd hg₁Bd
  rw [Topology.frontier_inter_preimage_Icc_of_ne_zero (isPolyhedron_space K).isClosed ℓ hℓ hab.le,
      hfront]
  convert h using 1
  ext x
  simp only [mem_union, mem_inter_iff, mem_preimage, mem_Icc, mem_insert_iff, mem_singleton_iff,
      mem_ofPred_eq]
  tauto

theorem exists_isPLHomeomorphOn_delete_slab_cell (I : SchoenfliesInput)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hS : IsPLSphere 2 (frontier K.space))
    (hreg : closure (interior K.space) = K.space) (hconn : IsPreconnected (interior K.space))
    (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex (frontier K.space) ℓ = 0)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : {p} ∈ K.faces)
    {a b : ℝ} (hab : a < b) (hpheight : ℓ p ∈ Icc a b)
    (hgap : ∀ v ∈ K.vertices, v ≠ p → ℓ v < a ∨ b < ℓ v)
    (hbelow : ∃ x ∈ frontier K.space, ℓ x < a) (habove : ∃ y ∈ frontier K.space, b < ℓ y)
    (hne : closedStar K p ∩ {x | ℓ x = ℓ p} ≠ K.space ∩ {x | ℓ x = ℓ p})
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) (hWconv : Convex ℝ W)
    (hSW : frontier (K.space ∩ ℓ ⁻¹' Icc a b) ⊆ W) :
    ∃ T ∈ K.faces, T.card = 4 ∧ p ∉ T ∧
      let C := convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 3))) ∩ ℓ ⁻¹' Icc a b
      let S := frontier (K.space ∩ ℓ ⁻¹' Icc a b)
      ∃ H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
        IsPLHomeomorphOn H univ univ ∧ EqOn H id Wᶜ ∧ EqOn H id (closure (S \ C)) ∧
        H '' S = closure (S \ C) ∪ closure (frontier C \ S) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  obtain ⟨_, _, _, _, g, hg, hgBd⟩ := exists_isPLDiskDecomposition_fiber_of_heightIndex_eq_zero
    K hK hS hdim hreg hconn ℓ hℓ hinj hzero (ℓ p)
    (hbelow.imp fun _ hx => ⟨hx.1, hx.2.trans_le hpheight.1⟩)
    (habove.imp fun _ hx => ⟨hx.1, hpheight.2.trans_lt hx.2⟩)
  obtain ⟨T, hT, hcard, hpnot, hconv, hC, hpatch, hpatchBd⟩ :=
    exists_convex_slab_cell_of_ne_closedStar K hK hdim hreg ℓ hℓ hinj hp hab hpheight hgap hg hgBd
        hne
  have hSlab := isPLSphere_frontier_slab_of_heightIndex_eq_zero K hK hS hdim hreg hconn
    ℓ hℓ hinj hzero hab hbelow habove
  have hKW : K.space ∩ ℓ ⁻¹' Icc a b ⊆ W :=
    Analysis.Convex.subset_of_isCompact_of_frontier_subset_open_convex
      ((isPolyhedron_space K).isCompact.inter_right (isClosed_Icc.preimage ℓ.continuous))
      hW hWconv (hSlab.nonempty.mono hSW) hSW
  obtain ⟨H, hH, hfix, hfixS, himage⟩ := exists_isPLHomeomorphOn_sphere_surgery_of_convex I
    hSlab hC hconv hpatch hpatchBd hW
    ((inter_subset_inter_left _ (K.convexHull_subset_space hT)).trans hKW)
  exact ⟨T, hT, hcard, hpnot, H, hH, hfix, hfixS, himage⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end HeightSlabSurgery

section HeightStarDeletion
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_free_disk_cell_deletion_sequence_to_closedStar
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hdim : Module.finrank ℝ E = 3) (hreg : closure (interior K.space) = K.space)
    (ℓ : E →ₗ[ℝ] ℝ) (hinj : InjOn ℓ K.vertices) {p : E} (hp : {p} ∈ K.faces)
    (hD : IsPLBall 2 (K.space ∩ {x | ℓ x = ℓ p})) :
    ∃ L R : Geometry.SimplicialComplex ℝ E,
      IsPLDiskDecomposition L (heightSectionCells 2 K ℓ (ℓ p)) ∧
      L.space = K.space ∩ {x | ℓ x = ℓ p} ∧
      IsPLDiskDecomposition R ((heightSectionCells 2 K ℓ (ℓ p)).filter (fun C => C ⊆ closedStar K
          p)) ∧
      R.space = closedStar K p ∩ {x | ℓ x = ℓ p} ∧
      Relation.ReflTransGen (IsFreeDiskCellDeletion (closedStar K p ∩ {x | ℓ x = ℓ p}))
        (L, heightSectionCells 2 K ℓ (ℓ p))
        (R, (heightSectionCells 2 K ℓ (ℓ p)).filter (fun C => C ⊆ closedStar K p)) := by
  classical
  obtain ⟨L, _, hLspace, hL⟩ := exists_isPLDiskDecomposition_heightSectionCells K hdim hreg ℓ hinj
      (ℓ p) hD
  have hcover := biUnion_heightSectionCells_subset_closedStar_eq K hdim hreg ℓ hinj hp hD
  obtain ⟨R, cs, hR, hRspace, hsub, hcs, hsequence⟩ := hL.exists_free_disk_cell_deletion_sequence
    (Finset.filter_subset (fun C => C ⊆ closedStar K p) _)
    (isPLBall_closedStar_inter_fiber K hp ℓ hD) hcover.symm
  have heq : cs = (heightSectionCells 2 K ℓ (ℓ p)).filter (fun C => C ⊆ closedStar K p) := by
    apply Finset.Subset.antisymm _ hsub
    intro C hC
    refine Finset.mem_filter.mpr ⟨hcs hC, ?_⟩
    intro x hx
    exact (hRspace ▸ hR.cell_subset hC hx).1
  rw [heq] at hR hsequence
  exact ⟨L, R, hL, hLspace, hR, hRspace, hsequence⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end HeightStarDeletion

section HeightCellDeletion
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem fiber_subcomplexGeneratedBy_eq_closure_sdiff
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hdim : Module.finrank ℝ E = 3) (hreg : closure (interior K.space) = K.space)
    {T : Finset E} (hT : T ∈ K.faces) (hTcard : T.card = 4)
    (ℓ : E →ₗ[ℝ] ℝ) (hinj : InjOn ℓ K.vertices) {r : ℝ} (havoid : ∀ v ∈ T, ℓ v ≠ r) :
    (subcomplexGeneratedBy K {s | ¬s ⊆ T}).space ∩ {x | ℓ x = r} =
      closure ((K.space ∩ {x | ℓ x = r}) \ (convexHull ℝ (T : Set E) ∩ {x | ℓ x = r})) := by
  let R := subcomplexGeneratedBy K {s | ¬s ⊆ T}
  let _ : Finite R.faces := (subcomplexGeneratedBy_faces_finite K _).to_subtype
  have hRK : R.faces ⊆ K.faces := subcomplexGeneratedBy_faces_subset K _
  have hRspace : R.space = closure (K.space \ convexHull ℝ (T : Set E)) :=
    (closure_space_sdiff_convexHull_eq_subcomplexGeneratedBy K K Subset.rfl hT).symm
  have hRreg : closure (interior R.space) = R.space := by
    rw [hRspace]
    exact Topology.closure_interior_closure_sdiff hreg (T.finite_toSet.isCompact_convexHull
        ℝ).isClosed
  apply Subset.antisymm
  · rintro x ⟨hxR, hxr⟩
    by_cases hxT : x ∈ convexHull ℝ (T : Set E)
    · have hxnot : x ∉ K.vertices := by
        intro hxv
        exact havoid x ((Geometry.SimplicialComplex.vertex_mem_convexHull_iff (K := K) hxv hT).mp hxT) hxr
      obtain ⟨U, hU, hUcard, hxU⟩ := exists_face_card_eq_finrank_succ_of_mem_closure R
        isOpen_interior interior_subset (hRreg.symm.subset hxR)
      have hUcard' : U.card = 4 := by simpa only [hdim] using hUcard
      have hUT : U ≠ T := by
        intro heq
        obtain ⟨V, ⟨hV, hVT⟩, hUV, -⟩ := hU
        have hVcard := card_le_finrank_succ_of_mem_faces K hV
        have hUVeq : U = V := Finset.eq_of_subset_of_card_le hUV (by omega)
        exact hVT (hUVeq.symm.trans heq).subset
      have hverts : (U : Set E) ⊆ K.vertices := fun v hv =>
        K.down_closed (hRK hU) (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
      have hcross : (∃ v ∈ U, ℓ v < r) ∧ ∃ w ∈ U, r < ℓ w := by
        rcases convexHull_inter_fiber_eq_singleton_or_exists_lt_and_gt U (R.indep hU)
          ℓ (hinj.mono hverts) ⟨x, hxU, hxr⟩ with ⟨v, hv, heq⟩ | hcross
        · have hxv : x = v := heq.subset ⟨hxU, hxr⟩
          exact (hxnot (hxv.symm ▸ hverts hv)).elim
        · exact hcross
      let D := convexHull ℝ (U : Set E) ∩ {y | ℓ y = r}
      let C := convexHull ℝ (T : Set E) ∩ {y | ℓ y = r}
      have hD : IsPLBall 2 D := isPLBall_convexHull_inter_fiber_of_affineIndependent
        U (R.indep hU) hUcard' ℓ.toAffineMap hcross.1 hcross.2
      have hdiff : D \ (D ∩ C) = D \ C := by
        ext y
        simp only [mem_sdiff, mem_inter_iff]
        tauto
      have hdense : closure (D \ C) = D := by
        rcases isPLBall_zero_or_one_inter_face_fibers K (hRK hU) hT hUcard'.le hTcard.le hUT
          ℓ hinj r ⟨x, ⟨hxU, hxr⟩, hxT, hxr⟩ with hI | hI
        · change IsPLBall 0 (D ∩ C) at hI
          simpa only [hdiff] using hD.closure_sdiff_eq_of_isPLBall hI inter_subset_left (by decide)
        · change IsPLBall 1 (D ∩ C) at hI
          simpa only [hdiff] using hD.closure_sdiff_eq_of_isPLBall hI inter_subset_left (by decide)
      exact closure_mono (sdiff_subset_sdiff_left
        (inter_subset_inter_left _ (K.convexHull_subset_space (hRK hU)))) (hdense.symm.subset ⟨hxU,
            hxr⟩)
    · exact subset_closure ⟨⟨space_mono_of_faces_subset hRK hxR, hxr⟩, fun hx => hxT hx.1⟩
  · apply closure_minimal _ ((isPolyhedron_space R).isClosed.inter
      (isClosed_eq ℓ.continuous_of_finiteDimensional continuous_const))
    rintro x ⟨⟨hxK, hxr⟩, hxT⟩
    exact ⟨hRspace.symm.subset (subset_closure ⟨hxK, fun hx => hxT ⟨hx, hxr⟩⟩), hxr⟩

omit [FiniteDimensional ℝ E] in
open Classical in
theorem heightSectionCells_erase_subset_subcomplexGeneratedBy {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {T : Finset E}
    (hTcard : T.card = n + 2) (ℓ : E →ₗ[ℝ] ℝ) (r : ℝ) :
    (heightSectionCells n K ℓ r).erase (convexHull ℝ (T : Set E) ∩ {x | ℓ x = r}) ⊆
      @heightSectionCells E _ _ n (subcomplexGeneratedBy K {s | ¬s ⊆ T})
        (subcomplexGeneratedBy_faces_finite K _).to_subtype ℓ r := by
  let _ : Finite (subcomplexGeneratedBy K {s | ¬s ⊆ T}).faces :=
    (subcomplexGeneratedBy_faces_finite K _).to_subtype
  intro C hC
  obtain ⟨hneq, hCmem⟩ := Finset.mem_erase.mp hC
  obtain ⟨U, hU, hUcard, hlow, hhigh, hCeq⟩ := mem_heightSectionCells_iff.mp hCmem
  apply mem_heightSectionCells_iff.mpr
  refine ⟨U, ⟨U, ⟨hU, ?_⟩, Finset.Subset.rfl, K.nonempty_of_mem_faces hU⟩, hUcard, hlow, hhigh,
      hCeq⟩
  intro hUT
  have heq : U = T := Finset.eq_of_subset_of_card_le hUT (by omega)
  exact hneq (hCeq.trans (congrArg (fun V : Finset E => convexHull ℝ (V : Set E) ∩ {x | ℓ x = r})
      heq))

end DifferentialGeometry.Topology.PiecewiseLinear
end HeightCellDeletion

section RegionCellPush
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem frontier_closure_sdiff_eq_of_isPLSphere_frontier
    {P C : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsPolyhedron P)
    (hreg : closure (interior P) = P) (hS : IsPLSphere 2 (frontier P))
    (hC : IsPLBall 3 C) (hCP : C ⊆ P) (hpatch : IsPLBall 2 (frontier P ∩ C)) :
    frontier (closure (P \ C)) = closure (frontier P \ C) ∪ closure (frontier C \ frontier P) := by
  classical
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  obtain ⟨K, hKfin, hKspace⟩ := hP.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsCombinatorialManifoldWithBoundary 3 K :=
    isCombinatorialManifoldWithBoundary_of_isPLSphere_frontier K (by simp)
    (by rwa [hKspace]) (by rwa [hKspace])
  have hKfront : frontier K.space = (boundaryComplex 3 K).space :=
    frontier_space_eq_boundaryComplex_space_of_finrank (by simp) K hK
  have hCK : C ⊆ K.space := hCP.trans hKspace.symm.subset
  have hpatchK : IsPLBall 2 (C ∩ (boundaryComplex 3 K).space) := by
    rw [← hKfront, hKspace, inter_comm]
    exact hpatch
  obtain ⟨R, hRfin, hR, hRspace⟩ := hK.exists_isCombinatorialManifoldWithBoundary_closure_sdiff hC
      hCK hpatchK
  let _ : Finite R.faces := hRfin.to_subtype
  obtain ⟨A, hAfin, hAspace⟩ := hC.isPolyhedron.exists_simplicialComplex
  let _ : Finite A.faces := hAfin.to_subtype
  have hA : IsPLBall 3 A.space := hAspace.symm ▸ hC
  have hAfront : frontier A.space = (boundaryComplex 3 A).space :=
    frontier_space_eq_boundaryComplex_space_of_finrank (by simp) A
        hA.isCombinatorialManifoldWithBoundary
  have hRfront : frontier R.space = (boundaryComplex 3 R).space :=
    frontier_space_eq_boundaryComplex_space_of_finrank (by simp) R hR
  have hformula := boundaryComplex_space_of_closure_sdiff K A R hK
    hA.isCombinatorialManifoldWithBoundary (hAspace.subset.trans hCK) hR (by rwa [hAspace])
  rw [← hRfront, ← hKfront, ← hAfront, hRspace, hKspace, hAspace] at hformula
  exact hformula

theorem exists_isPLHomeomorphOn_frontier_closure_sdiff_of_convex (I : SchoenfliesInput)
    {P C W : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsPolyhedron P)
    (hreg : closure (interior P) = P) (hS : IsPLSphere 2 (frontier P))
    (hC : IsPLBall 3 C) (hconv : Convex ℝ C) (hCP : C ⊆ P)
    (hpatch : IsPLBall 2 (frontier P ∩ C))
    (hW : IsOpen W) (hWconv : Convex ℝ W) (hSW : frontier P ⊆ W) :
    ∃ H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn H univ univ ∧ EqOn H id Wᶜ ∧ EqOn H id (closure (frontier P \ C)) ∧
      H '' frontier P = frontier (closure (P \ C)) := by
  have hPW : P ⊆ W := Analysis.Convex.subset_of_isCompact_of_frontier_subset_open_convex
    hP.isCompact hW hWconv (hS.nonempty.mono hSW) hSW
  have hpatchBd : frontier P ∩ C ⊆ frontier C := by
    rintro x ⟨hxP, hxC⟩
    exact ⟨subset_closure hxC, fun hint => hxP.2 (interior_mono hCP hint)⟩
  obtain ⟨H, hH, hfix, hfixS, himage⟩ := exists_isPLHomeomorphOn_sphere_surgery_of_convex
    I hS hC hconv hpatch hpatchBd hW (hCP.trans hPW)
  rw [← frontier_closure_sdiff_eq_of_isPLSphere_frontier hP hreg hS hC hCP hpatch] at himage
  exact ⟨H, hH, hfix, hfixS, himage⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end RegionCellPush

section FaceProjection
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem IsHPolytope.eventually_mem_iff_sub_smul_of_openSimplex
    {P : Set E} (hP : IsHPolytope P) {s : Finset E} {x : E} (hx : x ∈ Analysis.Convex.openSimplex s)
    (hsP : convexHull ℝ (s : Set E) ⊆ P) {u v : E} (hu : u ∈ s) (hv : v ∈ s)
    {f : E → ℝ} (hf : ContinuousAt f x) (hfx : f x = 0) :
    ∀ᶠ y in 𝓝 x, y ∈ P ↔ y - f y • (v - u) ∈ P := by
  obtain ⟨_, ι, hι, l, c, hP_eq⟩ := hP
  let _ : Finite ι := hι
  have hxP : ∀ i, l i x ≤ c i := by
    have h := hsP (DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull s hx)
    rwa [hP_eq] at h
  have hsbound (i : ι) (w : E) (hw : w ∈ s) : l i w ≤ c i :=
    (hP_eq ▸ hsP (subset_convexHull ℝ _ hw)) i
  have hproj : ContinuousAt (fun y => y - f y • (v - u)) x := continuousAt_id.sub (hf.smul
      continuousAt_const)
  have hprojx : x - f x • (v - u) = x := by rw [hfx, zero_smul, sub_zero]
  have hineq : ∀ i : ι, ∀ᶠ y in 𝓝 x, l i y ≤ c i ↔ l i (y - f y • (v - u)) ≤ c i := by
    intro i
    by_cases hactive : l i x = c i
    · have hvertices := (affineMap_eq_iff_of_mem_openSimplex_of_le (l i).toAffineMap hx (hsbound
        i)).mp hactive
      change ∀ w ∈ s, l i w = c i at hvertices
      have hdir : l i (v - u) = 0 := by rw [map_sub, hvertices v hv, hvertices u hu, sub_self]
      exact Filter.Eventually.of_forall fun y => by rw [map_sub, map_smul, hdir, smul_zero,
          sub_zero]
    · have hstrict : l i x < c i := lt_of_le_of_ne (hxP i) hactive
      have hnear : ∀ᶠ y in 𝓝 x, l i y < c i :=
        (isOpen_lt (l i).continuous_of_finiteDimensional continuous_const).mem_nhds hstrict
      have hnear' : ∀ᶠ y in 𝓝 x, l i (y - f y • (v - u)) < c i :=
        (by simpa only [ContinuousAt, hprojx] using hproj : Filter.Tendsto (fun y => y - f y • (v -
            u)) (𝓝 x) (𝓝 x)).eventually hnear
      filter_upwards [hnear, hnear'] with y hy hy'
      exact iff_of_true hy.le hy'.le
  filter_upwards [Filter.eventually_all.mpr hineq] with y hy
  rw [hP_eq]
  exact forall_congr' hy

theorem eventually_mem_space_iff_sub_smul_of_mem_openSimplex
    (K L : Geometry.SimplicialComplex ℝ E) [Finite L.faces] (hLK : L.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ K.faces) {x : E} (hx : x ∈ Analysis.Convex.openSimplex s)
    {u v : E} (hu : u ∈ s) (hv : v ∈ s)
    {f : E → ℝ} (hf : ContinuousAt f x) (hfx : f x = 0) :
    ∀ᶠ y in 𝓝 x, y ∈ L.space ↔ y - f y • (v - u) ∈ L.space := by
  have hproj : ContinuousAt (fun y => y - f y • (v - u)) x := continuousAt_id.sub (hf.smul
      continuousAt_const)
  have hprojx : x - f x • (v - u) = x := by rw [hfx, zero_smul, sub_zero]
  have hface : ∀ t : L.faces, ∀ᶠ y in 𝓝 x,
      y ∈ convexHull ℝ (t.val : Set E) ↔ y - f y • (v - u) ∈ convexHull ℝ (t.val : Set E) := by
    intro t
    have hT := isHPolytope_convexHull_of_affineIndependent t.val (L.indep t.property)
    by_cases hxt : x ∈ convexHull ℝ (t.val : Set E)
    · have hst := face_subset_of_mem_openSimplex_of_mem_convexHull K hs (hLK t.property) hx hxt
      exact hT.eventually_mem_iff_sub_smul_of_openSimplex hx (convexHull_mono (Finset.coe_subset.mpr
          hst)) hu hv hf hfx
    · have hnear : ∀ᶠ y in 𝓝 x, y ∉ convexHull ℝ (t.val : Set E) :=
        hT.isClosed.isOpen_compl.mem_nhds hxt
      have hnear' : ∀ᶠ y in 𝓝 x, y - f y • (v - u) ∉ convexHull ℝ (t.val : Set E) :=
        (by simpa only [ContinuousAt, hprojx] using hproj : Filter.Tendsto (fun y => y - f y • (v -
            u)) (𝓝 x) (𝓝 x)).eventually hnear
      filter_upwards [hnear, hnear'] with y hy hy'
      exact iff_of_false hy hy'
  filter_upwards [Filter.eventually_all.mpr hface] with y hy
  constructor
  · intro hyL
    obtain ⟨t, ht, hyt⟩ := L.mem_space_iff.mp hyL
    exact L.convexHull_subset_space ht ((hy ⟨t, ht⟩).mp hyt)
  · intro hyL
    obtain ⟨t, ht, hyt⟩ := L.mem_space_iff.mp hyL
    exact L.convexHull_subset_space ht ((hy ⟨t, ht⟩).mpr hyt)

theorem mem_interior_space_iff_mem_nhdsWithin_fiber
    (K L : Geometry.SimplicialComplex ℝ E) [Finite L.faces] (hLK : L.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ K.faces) {x : E} (hx : x ∈ Analysis.Convex.openSimplex s)
    {u v : E} (hu : u ∈ s) (hv : v ∈ s) (ℓ : E →ₗ[ℝ] ℝ) (hℓuv : ℓ v ≠ ℓ u) :
    x ∈ interior L.space ↔ (L.space ∩ {y | ℓ y = ℓ x}) ∈ 𝓝[{y | ℓ y = ℓ x}] x := by
  let f : E → ℝ := fun y => (ℓ y - ℓ x) / (ℓ v - ℓ u)
  have hf : ContinuousAt f x := (ℓ.continuous_of_finiteDimensional.continuousAt.sub
      continuousAt_const).div_const _
  have hfx : f x = 0 := by simp only [f, sub_self, zero_div]
  have hprojection := eventually_mem_space_iff_sub_smul_of_mem_openSimplex K L hLK hs hx hu hv hf
      hfx
  have hheight (y : E) : ℓ (y - f y • (v - u)) = ℓ x := by
    rw [map_sub, map_smul, map_sub, smul_eq_mul]
    change ℓ y - ((ℓ y - ℓ x) / (ℓ v - ℓ u)) * (ℓ v - ℓ u) = ℓ x
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hℓuv), sub_sub_cancel]
  have hprojx : x - f x • (v - u) = x := by rw [hfx, zero_smul, sub_zero]
  have hprojcont : ContinuousAt (fun y => y - f y • (v - u)) x :=
    continuousAt_id.sub (hf.smul continuousAt_const)
  have hcont : Filter.Tendsto (fun y => y - f y • (v - u)) (𝓝 x) (𝓝 x) := by
    simpa only [ContinuousAt, hprojx] using hprojcont
  have hwithin : Filter.Tendsto (fun y => y - f y • (v - u)) (𝓝 x) (𝓝[{y | ℓ y = ℓ x}] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcont, Filter.Eventually.of_forall hheight⟩
  constructor
  · intro hint
    exact Filter.inter_mem (nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hint))
        self_mem_nhdsWithin
  · intro hsection
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hprojection, hwithin hsection] with y hy hy'
    exact hy.mpr hy'.1

end DifferentialGeometry.Topology.PiecewiseLinear
end FaceProjection

section FiberBoundary
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLHomeomorphOn.mem_nhdsWithin_fiber_iff_notMem_image_boundary {n : ℕ}
    (hdimE : Module.finrank ℝ E = n + 2) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    {D : Set E} {g : (Fin (n + 2) → ℝ) → E} (hg : IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) D)
    {r : ℝ} (hDr : D ⊆ {x | ℓ x = r}) {q : E} (hq : q ∈ D) :
    D ∈ 𝓝[{x | ℓ x = r}] q ↔ q ∉ g '' stdSimplexBoundary (n + 1) := by
  refine ⟨?_, hg.mem_nhdsWithin_fiber_of_notMem_image_boundary hdimE ℓ hℓ hDr hq⟩
  intro hDnhds hqB
  have hD : IsPLBall (n + 1) D := ⟨g, hg⟩
  obtain ⟨e, π, hleft, hfixed, hheight⟩ := exists_affine_coordinates_of_linear_fiber
    (show Module.finrank ℝ E = (n + 1) + 1 by omega) ℓ hℓ r
  have hπinj : InjOn π D := by
    intro x hx y hy heq
    have h := congrArg e heq
    rwa [(hfixed x).mpr (hDr hx), (hfixed y).mpr (hDr hy)] at h
  have hπ : IsPLHomeomorphOn π D (π '' D) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hD.isPolyhedron
      ((isPiecewiseAffineOn_of_affine π.toAffineMap isOpen_univ).mono_of_isPolyhedron
          hD.isPolyhedron (subset_univ D))
      ⟨fun x hx => mem_image_of_mem π hx, hπinj, fun _ hy => hy⟩
  have hecont : Filter.Tendsto e (𝓝 (π q)) (𝓝 q) := by
    simpa only [ContinuousAt, (hfixed q).mpr (hDr hq)] using
      (show ContinuousAt e (π q) from e.continuous_of_finiteDimensional.continuousAt)
  have hewithin : Filter.Tendsto e (𝓝 (π q)) (𝓝[{x | ℓ x = r}] q) :=
    tendsto_nhdsWithin_iff.mpr ⟨hecont, Filter.Eventually.of_forall hheight⟩
  have hπqint : π q ∈ interior (π '' D) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hewithin hDnhds] with y hy
    exact ⟨e y, hy, hleft y⟩
  have hπqBd : π q ∈ frontier (π '' D) := by
    rw [← (hg.trans hπ).image_stdSimplexBoundary]
    obtain ⟨z, hz, rfl⟩ := hqB
    exact ⟨z, hz, rfl⟩
  exact hπqBd.2 hπqint

open Classical in
theorem mem_frontier_space_iff_mem_boundaryComplex_fiber {n : ℕ}
    (K A L : Geometry.SimplicialComplex ℝ E) [Finite A.faces] [Finite L.faces]
    (hAK : A.faces ⊆ K.faces) (hdim : Module.finrank ℝ E = n + 2)
    (hL : IsPLBall (n + 1) L.space) {s : Finset E} (hs : s ∈ K.faces)
    {x : E} (hx : x ∈ Analysis.Convex.openSimplex s) (hxA : x ∈ A.space)
    {u v : E} (hu : u ∈ s) (hv : v ∈ s) (ℓ : E →ₗ[ℝ] ℝ) (hℓuv : ℓ v ≠ ℓ u)
    (hLspace : L.space = A.space ∩ {y | ℓ y = ℓ x}) :
    x ∈ frontier A.space ↔ x ∈ (boundaryComplex (n + 1) L).space := by
  have hℓ : ℓ ≠ 0 := by
    intro h
    apply hℓuv
    simp only [h, LinearMap.zero_apply]
  obtain ⟨g, hg⟩ := hL
  have hBd : (boundaryComplex (n + 1) L).space = g '' stdSimplexBoundary (n + 1) := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex L hg,
        simplexBoundary_stdVertices_space]
  have hxL : x ∈ L.space := hLspace.symm ▸ ⟨hxA, rfl⟩
  have hLH : L.space ⊆ {y | ℓ y = ℓ x} := by rw [hLspace]; exact inter_subset_right
  have hrelative := hg.mem_nhdsWithin_fiber_iff_notMem_image_boundary hdim ℓ hℓ hLH hxL
  have hinterior := mem_interior_space_iff_mem_nhdsWithin_fiber K A hAK hs hx hu hv ℓ hℓuv
  rw [← hLspace] at hinterior
  have hiff := hinterior.trans hrelative
  constructor
  · intro hfront
    by_contra hnot
    exact hfront.2 (hiff.mpr (by rwa [← hBd]))
  · intro hboundary
    exact ⟨subset_closure hxA, fun hint => hiff.mp hint (hBd ▸ hboundary)⟩

open Classical in
theorem mem_frontier_space_iff_mem_boundaryComplex_fiber_of_injOn {n : ℕ}
    (K A L : Geometry.SimplicialComplex ℝ E) [Finite A.faces] [Finite L.faces]
    (hAK : A.faces ⊆ K.faces) (hdim : Module.finrank ℝ E = n + 2)
    (hL : IsPLBall (n + 1) L.space) (ℓ : E →ₗ[ℝ] ℝ) (hinj : InjOn ℓ K.vertices)
    {r : ℝ} (hLspace : L.space = A.space ∩ {y | ℓ y = r})
    {x : E} (hxA : x ∈ A.space) (hxr : ℓ x = r) (hxnot : x ∉ K.vertices) :
    x ∈ frontier A.space ↔ x ∈ (boundaryComplex (n + 1) L).space := by
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex K (space_mono_of_faces_subset hAK hxA)
  have hcard : 1 < s.card := by
    by_contra hsmall
    have hpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces hs)
    have hone : s.card = 1 := by omega
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hone
    have hxu : x = u := eq_of_mem_openSimplex_singleton hxs
    exact hxnot (hxu.symm ▸ hs)
  obtain ⟨u, v, hu, hv, huv⟩ := Finset.one_lt_card_iff.mp hcard
  have hvert (w : E) (hw : w ∈ s) : w ∈ K.vertices :=
    K.down_closed hs (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)
  have hheight : ℓ v ≠ ℓ u := fun heq => huv (hinj (hvert v hv) (hvert u hu) heq).symm
  exact mem_frontier_space_iff_mem_boundaryComplex_fiber K A L hAK hdim hL hs hxs hxA hu hv ℓ
      hheight
    (by simpa only [hxr] using hLspace)

end DifferentialGeometry.Topology.PiecewiseLinear
end FiberBoundary

section SubcomplexSlab
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem isPLBall_frontier_slab_inter_cell_of_isFreeDiskCell
    (K A : Geometry.SimplicialComplex ℝ E) [Finite A.faces]
    (hAK : A.faces ⊆ K.faces) (hdim : Module.finrank ℝ E = 3)
    {T : Finset E} (hT : T ∈ A.faces) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K.vertices) {a b r : ℝ} (hab : a < b) (hr : r ∈ Icc a b)
    (hvertices : ∀ v ∈ T, ℓ v < a ∨ b < ℓ v)
    {L : Geometry.SimplicialComplex ℝ E} {cells : Finset (Set E)}
    (hL : IsPLDiskDecomposition L cells) (hLspace : L.space = A.space ∩ {x | ℓ x = r})
    (hC : convexHull ℝ (T : Set E) ∩ {x | ℓ x = r} ∈ cells)
    (hfree : IsFreeDiskCell L (convexHull ℝ (T : Set E) ∩ {x | ℓ x = r})) :
    IsPLBall 2 (frontier (A.space ∩ ℓ ⁻¹' Icc a b) ∩
      (convexHull ℝ (T : Set E) ∩ ℓ ⁻¹' Icc a b)) := by
  classical
  let _ : Finite L.faces := hL.finite_faces.to_subtype
  let B := restrict K (frontier A.space)
  have hB : B.space = frontier A.space := restrict_space_frontier_of_faces_subset K A hAK
  have htrace : (convexHull ℝ (T : Set E) ∩ {x | ℓ x = r}) ∩ (boundaryComplex 2 L).space =
      (convexHull ℝ (T : Set E) ∩ {x | ℓ x = r}) ∩ B.space := by
    ext x
    by_cases hx : x ∈ convexHull ℝ (T : Set E) ∩ {x | ℓ x = r}
    · have hxnot : x ∉ K.vertices := by
        intro hxv
        have hxT := (Geometry.SimplicialComplex.vertex_mem_convexHull_iff (K := K) hxv (hAK hT)).mp hx.1
        rcases hvertices x hxT with hxa | hbx
        · exact hxa.not_ge (hx.2.symm ▸ hr.1)
        · exact hbx.not_ge (hx.2.symm ▸ hr.2)
      have hiff := mem_frontier_space_iff_mem_boundaryComplex_fiber_of_injOn K A L hAK
        hdim hL.isPLBall ℓ.toLinearMap hinj hLspace (A.convexHull_subset_space hT hx.1) hx.2 hxnot
      simp only [mem_inter_iff, hx, true_and, hB]
      exact hiff.symm
    · simp only [mem_inter_iff, hx, false_and]
  have hpatch := isPLBall_slab_patch_of_isFreeDiskCell K B (restrict_faces_subset K _)
    (hAK hT) ℓ.toLinearMap hab hr hvertices hL htrace hC hfree
  rw [Topology.frontier_inter_preimage_Icc_of_ne_zero (isPolyhedron_space A).isClosed ℓ hℓ hab.le]
  convert hpatch using 1
  ext x
  have hmem (hx : x ∈ convexHull ℝ (T : Set E)) : x ∈ A.space ∧ x ∈ K.space :=
    ⟨A.convexHull_subset_space hT hx, K.convexHull_subset_space (hAK hT) hx⟩
  simp only [hB, mem_inter_iff, mem_union, mem_preimage, mem_Icc, mem_insert_iff,
    mem_singleton_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hside | hends, hx, habx⟩
    · exact ⟨⟨hx, habx⟩, Or.inl hside⟩
    · exact ⟨⟨hx, habx⟩, Or.inr ⟨(hmem hx).2, hends.2⟩⟩
  · rintro ⟨⟨hx, habx⟩, hside | hends⟩
    · exact ⟨Or.inl hside, hx, habx⟩
    · exact ⟨Or.inr ⟨(hmem hx).1, hends.2⟩, hx, habx⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end SubcomplexSlab

section SlabCellDeletion
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem exists_isPLHomeomorphOn_slab_of_free_disk_cell_deletion (I : SchoenfliesInput)
    (K A : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite A.faces]
    (hAK : A.faces ⊆ K.faces) (hreg : closure (interior A.space) = A.space)
    (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    {p : EuclideanSpace ℝ (Fin 3)} {a b : ℝ} (hab : a < b) (hpheight : ℓ p ∈ Icc a b)
    (hgap : ∀ v ∈ K.vertices, v ≠ p → ℓ v < a ∨ b < ℓ v)
    {P Q : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)) × Finset (Set (EuclideanSpace ℝ
        (Fin 3)))}
    (hstep : IsFreeDiskCellDeletion (closedStar K p ∩ {x | ℓ x = ℓ p}) P Q)
    (hPspace : P.1.space = A.space ∩ {x | ℓ x = ℓ p})
    (hcells : P.2 ⊆ heightSectionCells 2 A ℓ.toLinearMap (ℓ p))
    (hS : IsPLSphere 2 (frontier (A.space ∩ ℓ ⁻¹' Icc a b)))
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) (hWconv : Convex ℝ W)
    (hSW : frontier (A.space ∩ ℓ ⁻¹' Icc a b) ⊆ W) :
    ∃ B : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)), ∃ hBfin : B.faces.Finite,
      B.faces ⊆ A.faces ∧ closure (interior B.space) = B.space ∧
      (∀ s ∈ A.faces, p ∈ s → s ∈ B.faces) ∧
      Q.1.space = B.space ∩ {x | ℓ x = ℓ p} ∧ IsPLDiskDecomposition Q.1 Q.2 ∧
      Q.2 ⊆ @heightSectionCells _ _ _ 2 B hBfin.to_subtype ℓ.toLinearMap (ℓ p) ∧
      ∃ H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
        IsPLHomeomorphOn H univ univ ∧ EqOn H id Wᶜ ∧
        H '' frontier (A.space ∩ ℓ ⁻¹' Icc a b) = frontier (B.space ∩ ℓ ⁻¹' Icc a b) := by
  classical
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  obtain ⟨hdec, C, hC, hnot, hfree, hQcomplex, hQcells⟩ := hstep
  let _ : Finite P.1.faces := hdec.finite_faces.to_subtype
  obtain ⟨T, hT, hTcard, -, -, hCeq⟩ := mem_heightSectionCells_iff.mp (hcells hC)
  have hpnot : p ∉ T := by
    intro hpT
    apply hnot
    rw [hCeq]
    rintro x ⟨hxT, hxp⟩
    exact ⟨mem_iUnion₂.mpr ⟨T, ⟨hAK hT, subset_convexHull ℝ _ hpT⟩, hxT⟩, hxp⟩
  have hvertices : ∀ v ∈ T, ℓ v < a ∨ b < ℓ v := fun v hv =>
    hgap v (K.down_closed (hAK hT) (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty
        v))
      (fun h => hpnot (h ▸ hv))
  have havoidT : ∀ v ∈ T, ℓ v ≠ a ∧ ℓ v ≠ b := by
    intro v hv
    rcases hvertices v hv with hlow | hhigh
    · exact ⟨hlow.ne, (hlow.trans hab).ne⟩
    · exact ⟨(hab.trans hhigh).ne', hhigh.ne'⟩
  let B := subcomplexGeneratedBy A {s | ¬s ⊆ T}
  have hBfin : B.faces.Finite := subcomplexGeneratedBy_faces_finite A _
  let _ : Finite B.faces := hBfin.to_subtype
  have hBA : B.faces ⊆ A.faces := subcomplexGeneratedBy_faces_subset A _
  have hBspace : B.space = closure (A.space \ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 3)))) :=
    (closure_space_sdiff_convexHull_eq_subcomplexGeneratedBy A A Subset.rfl hT).symm
  have hBreg : closure (interior B.space) = B.space := by
    rw [hBspace]
    exact Topology.closure_interior_closure_sdiff hreg (T.finite_toSet.isCompact_convexHull
        ℝ).isClosed
  have hkeep : ∀ s ∈ A.faces, p ∈ s → s ∈ B.faces := by
    intro s hs hps
    exact ⟨s, ⟨hs, fun hst => hpnot (hst hps)⟩, Finset.Subset.rfl, A.nonempty_of_mem_faces hs⟩
  have hnew := hdec.erase_of_isFreeDiskCell hC hfree
  have hQdec : IsPLDiskDecomposition Q.1 Q.2 := by rwa [hQcomplex, hQcells]
  have hQspace : Q.1.space = closure (P.1.space \ C) := by
    rw [hQcomplex]
    exact hnew.space_eq.trans (hdec.closure_sdiff_cell_eq_biUnion_erase hC).symm
  have hfiber : Q.1.space = B.space ∩ {x | ℓ x = ℓ p} := by
    rw [hQspace, hPspace, hCeq]
    exact (fiber_subcomplexGeneratedBy_eq_closure_sdiff A (by simp) hreg hT hTcard ℓ.toLinearMap
      (hinj.mono (fun _ hv => hAK hv)) (fun v hv => by
        rcases hvertices v hv with hlow | hhigh
        · exact (hlow.trans_le hpheight.1).ne
        · exact (hpheight.2.trans_lt hhigh).ne')).symm
  have hQheight : Q.2 ⊆ heightSectionCells 2 B ℓ.toLinearMap (ℓ p) := by
    intro D hD
    rw [hQcells] at hD
    have hDmem := Finset.mem_erase.mp hD
    apply heightSectionCells_erase_subset_subcomplexGeneratedBy A hTcard ℓ.toLinearMap (ℓ p)
    rw [← hCeq]
    exact Finset.mem_erase.mpr ⟨hDmem.1, hcells hDmem.2⟩
  let Z := convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 3))) ∩ ℓ ⁻¹' Icc a b
  have hZpoly : IsHPolytope Z :=
    (isHPolytope_convexHull_of_affineIndependent T (A.indep hT)).inter_preimage isHPolytope_Icc
        ℓ.toLinearMap.toAffineMap
  have hZne : Z.Nonempty := by
    obtain ⟨x, hx⟩ := (hdec.cell_isPLBall C hC).nonempty
    rw [hCeq] at hx
    exact ⟨x, hx.1, by change a ≤ ℓ x ∧ ℓ x ≤ b; have hxp : ℓ x = ℓ p := hx.2; rw [hxp]; exact
        hpheight⟩
  have hZ : IsPLBall 3 Z := by
    have h := hZpoly.isPLBall (interior_convexHull_inter_slab_nonempty T (A.indep hT)
      (by simpa using hTcard) ℓ.toLinearMap.toAffineMap hab
      havoidT hZne)
    simpa using h
  have hpatch := isPLBall_frontier_slab_inter_cell_of_isFreeDiskCell K A hAK (by simp) hT ℓ hℓ hinj
      hab
    hpheight hvertices hdec hPspace (hCeq ▸ hC) (hCeq ▸ hfree)
  have hslabpoly : IsPolyhedron (A.space ∩ ℓ ⁻¹' Icc a b) :=
    (isPolyhedron_space A).inter_preimage isHPolytope_Icc.isPolyhedron ℓ.toLinearMap.toAffineMap
  have hD : IsPLBall 2 (A.space ∩ {x | ℓ.toLinearMap x = ℓ.toLinearMap p}) := hPspace ▸
      hdec.isPLBall
  have hslabreg := closure_interior_space_inter_slab_of_isPLBall_fiber A hreg ℓ.toLinearMap
    (hinj.mono (fun _ hv => hAK hv)) hab hpheight (fun v hv => hgap v (hAK hv)) hD
  obtain ⟨H, hH, hfix, -, himage⟩ := exists_isPLHomeomorphOn_frontier_closure_sdiff_of_convex I
    hslabpoly hslabreg hS hZ hZpoly.convex (inter_subset_inter_left _ (A.convexHull_subset_space
        hT))
    hpatch hW hWconv hSW
  have hBD : IsPLBall 2 (B.space ∩ {x | ℓ.toLinearMap x = ℓ.toLinearMap p}) := hfiber ▸
      hQdec.isPLBall
  have hBslabreg := closure_interior_space_inter_slab_of_isPLBall_fiber B hBreg ℓ.toLinearMap
    (hinj.mono (fun _ hv => hAK (hBA hv))) hab hpheight
    (fun v hv => hgap v (hAK (hBA hv))) hBD
  have hTball : IsPLBall 3 (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 3)))) :=
    isPLBall_convexHull_of_affineIndependent T (A.indep hT) hTcard
  have hslabeq : closure ((A.space ∩ ℓ ⁻¹' Icc a b) \ Z) = B.space ∩ ℓ ⁻¹' Icc a b := by
    rw [hBspace] at hBslabreg ⊢
    exact Topology.closure_inter_sdiff_eq_inter_closure_sdiff (isPolyhedron_space A).isClosed
      (isClosed_Icc.preimage ℓ.continuous) hTball.closure_interior hBslabreg
  rw [hslabeq] at himage
  exact ⟨B, hBfin, hBA, hBreg, hkeep, hfiber, hQdec, hQheight, H, hH, hfix, himage⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end SlabCellDeletion

section SlabDeletionSequence
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem exists_isPLHomeomorphOn_slab_of_free_disk_cell_deletion_sequence (I : SchoenfliesInput)
    (K A : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite A.faces]
    (hAK : A.faces ⊆ K.faces) (hreg : closure (interior A.space) = A.space)
    (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    {p : EuclideanSpace ℝ (Fin 3)} {a b : ℝ} (hab : a < b) (hpheight : ℓ p ∈ Icc a b)
    (hgap : ∀ v ∈ K.vertices, v ≠ p → ℓ v < a ∨ b < ℓ v)
    {P Q : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)) × Finset (Set (EuclideanSpace ℝ
        (Fin 3)))}
    (hsequence : Relation.ReflTransGen (IsFreeDiskCellDeletion (closedStar K p ∩ {x | ℓ x = ℓ p})) P
        Q)
    (hdec : IsPLDiskDecomposition P.1 P.2) (hPspace : P.1.space = A.space ∩ {x | ℓ x = ℓ p})
    (hcells : P.2 ⊆ heightSectionCells 2 A ℓ.toLinearMap (ℓ p))
    (hS : IsPLSphere 2 (frontier (A.space ∩ ℓ ⁻¹' Icc a b)))
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) (hWconv : Convex ℝ W)
    (hSW : frontier (A.space ∩ ℓ ⁻¹' Icc a b) ⊆ W) :
    ∃ B : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)), ∃ hBfin : B.faces.Finite,
      B.faces ⊆ A.faces ∧ closure (interior B.space) = B.space ∧
      (∀ s ∈ A.faces, p ∈ s → s ∈ B.faces) ∧
      Q.1.space = B.space ∩ {x | ℓ x = ℓ p} ∧ IsPLDiskDecomposition Q.1 Q.2 ∧
      Q.2 ⊆ @heightSectionCells _ _ _ 2 B hBfin.to_subtype ℓ.toLinearMap (ℓ p) ∧
      ∃ H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
        IsPLHomeomorphOn H univ univ ∧ EqOn H id Wᶜ ∧
        H '' frontier (A.space ∩ ℓ ⁻¹' Icc a b) = frontier (B.space ∩ ℓ ⁻¹' Icc a b) := by
  classical
  induction hsequence using Relation.ReflTransGen.head_induction_on generalizing A with
  | refl =>
      refine ⟨A, Set.toFinite A.faces, Subset.rfl, hreg, fun _ hs _ => hs, hPspace, hdec, hcells,
        Homeomorph.refl _, ?_, fun _ _ => rfl, ?_⟩
      · exact ⟨bijOn_id univ, isPiecewiseAffineOn_id isOpen_univ,
          (isPiecewiseAffineOn_id isOpen_univ).congr fun _ hx => (bijOn_id univ).invOn_invFunOn.1
              hx⟩
      · exact image_id _
  | @head P R hstep hseq ih =>
      obtain ⟨B, hBfin, hBA, hBreg, hkeep, hRspace, hRdec, hRcells, H, hH, hHfix, hHimage⟩ :=
        exists_isPLHomeomorphOn_slab_of_free_disk_cell_deletion I K A hAK hreg ℓ hℓ hinj
          hab hpheight hgap hstep hPspace hcells hS hW hWconv hSW
      let _ : Finite B.faces := hBfin.to_subtype
      have hBpoly : IsPLSphere 2 (frontier (B.space ∩ ℓ ⁻¹' Icc a b)) := by
        rw [← hHimage]
        exact hS.of_isPLHomeomorphOn (hH.restrict hS.isPolyhedron (subset_univ _))
      have hBW : frontier (B.space ∩ ℓ ⁻¹' Icc a b) ⊆ W := by
        rw [← hHimage]
        rintro _ ⟨x, hx, rfl⟩
        by_contra hnot
        have heq : H x = x := H.injective (hHfix hnot)
        exact hnot (heq.symm ▸ hSW hx)
      obtain ⟨C, hCfin, hCB, hCreg, hkeepC, hQspace, hQdec, hQcells, G, hG, hGfix, hGimage⟩ :=
        ih B (hBA.trans hAK) hBreg hRdec hRspace hRcells hBpoly hBW
      refine ⟨C, hCfin, hCB.trans hBA, hCreg, fun s hs hp => hkeepC s (hkeep s hs hp) hp,
        hQspace, hQdec, hQcells, H.trans G, hH.trans hG, ?_, ?_⟩
      · intro x hx
        change G (H x) = x
        rw [hHfix hx]
        exact hGfix hx
      · change (G ∘ H) '' _ = _
        rw [image_comp, hHimage, hGimage]

theorem exists_isPLHomeomorphOn_frontier_slab_closedStar (I : SchoenfliesInput)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hS : IsPLSphere 2 (frontier K.space))
    (hreg : closure (interior K.space) = K.space) (hconn : IsPreconnected (interior K.space))
    (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex (frontier K.space) ℓ = 0)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : {p} ∈ K.faces) {a b : ℝ} (hab : a < b) (hpheight : ℓ p ∈
        Icc a b)
    (hgap : ∀ v ∈ K.vertices, v ≠ p → ℓ v < a ∨ b < ℓ v)
    (hbelow : ∃ x ∈ frontier K.space, ℓ x < a) (habove : ∃ y ∈ frontier K.space, b < ℓ y)
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) (hWconv : Convex ℝ W)
    (hSW : frontier (K.space ∩ ℓ ⁻¹' Icc a b) ⊆ W) :
    ∃ H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn H univ univ ∧ EqOn H id Wᶜ ∧
      H '' frontier (K.space ∩ ℓ ⁻¹' Icc a b) = frontier (closedStar K p ∩ ℓ ⁻¹' Icc a b) := by
  classical
  obtain ⟨_, _, _, _, g, hg, -⟩ := exists_isPLDiskDecomposition_fiber_of_heightIndex_eq_zero K hK hS
    (by simp) hreg hconn ℓ hℓ hinj hzero (ℓ p)
    (hbelow.imp fun _ hx => ⟨hx.1, hx.2.trans_le hpheight.1⟩)
    (habove.imp fun _ hx => ⟨hx.1, hpheight.2.trans_lt hx.2⟩)
  obtain ⟨L, R, hL, hLspace, -, hRspace, hsequence⟩ :=
    exists_free_disk_cell_deletion_sequence_to_closedStar K (by simp) hreg ℓ.toLinearMap hinj hp ⟨g,
        hg⟩
  have hslab := isPLSphere_frontier_slab_of_heightIndex_eq_zero K hK hS (by simp) hreg hconn
    ℓ hℓ hinj hzero hab hbelow habove
  obtain ⟨B, hBfin, hBK, -, hkeep, hfiber, -, -, H, hH, hfix, himage⟩ :=
    exists_isPLHomeomorphOn_slab_of_free_disk_cell_deletion_sequence I K K Subset.rfl hreg ℓ hℓ hinj
      hab hpheight hgap hsequence hL hLspace Subset.rfl hslab hW hWconv hSW
  have hstar : closedStar K p ⊆ B.space := by
    intro x hx
    obtain ⟨T, ⟨hT, hpT⟩, hxT⟩ := mem_iUnion₂.mp hx
    exact B.convexHull_subset_space (hkeep T hT ((Geometry.SimplicialComplex.vertex_mem_convexHull_iff (K := K) hp hT).mp
        hpT)) hxT
  have hfiber' : B.space ∩ {x | ℓ.toLinearMap x = ℓ.toLinearMap p} ⊆ closedStar K p := by
    intro x hx
    exact (hRspace.subset (hfiber.symm.subset hx)).1
  have heq := inter_slab_eq_closedStar_inter_of_fiber_subset K B hBK hp hstar ℓ.toLinearMap
    hpheight hgap hfiber'
  change B.space ∩ ℓ ⁻¹' Icc a b = closedStar K p ∩ ℓ ⁻¹' Icc a b at heq
  rw [heq] at himage
  exact ⟨H, hH, hfix, himage⟩
end DifferentialGeometry.Topology.PiecewiseLinear
end SlabDeletionSequence

section SlabEmbedding
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isSimplyEmbedded_frontier_slab_of_heightIndex_eq_zero_of_vertex_lower (I : SchoenfliesInput)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hS : IsPLSphere 2 (frontier K.space))
    (hreg : closure (interior K.space) = K.space) (hconn : IsPreconnected (interior K.space))
    (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex (frontier K.space) ℓ = 0)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : {p} ∈ K.faces) {b : ℝ} (hpb : ℓ p < b)
    (hgap : ∀ v ∈ K.vertices, v ≠ p → ℓ v < ℓ p ∨ b < ℓ v)
    (hbelow : ∃ x ∈ frontier K.space, ℓ x < ℓ p) (habove : ∃ y ∈ frontier K.space, b < ℓ y) :
    IsSimplyEmbedded (frontier (K.space ∩ ℓ ⁻¹' Icc (ℓ p) b)) := by
  classical
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  have hslab := isPLSphere_frontier_slab_of_heightIndex_eq_zero K hK hS (by simp) hreg hconn
    ℓ hℓ hinj hzero hpb hbelow habove
  obtain ⟨_, _, _, _, g, hg, -⟩ := exists_isPLDiskDecomposition_fiber_of_heightIndex_eq_zero
    K hK hS (by simp) hreg hconn ℓ hℓ hinj hzero (ℓ p) hbelow
    (habove.imp fun _ hx => ⟨hx.1, hpb.trans hx.2⟩)
  refine ⟨hslab, ?_⟩
  intro W hWconv hW hSW
  obtain ⟨H, hH, hfix, himage⟩ := exists_isPLHomeomorphOn_frontier_slab_closedStar I K hK hS
    hreg hconn ℓ hℓ hinj hzero hp hpb ⟨le_rfl, hpb.le⟩ hgap hbelow habove hW hWconv hSW
  have hnew : IsPLSphere 2 (frontier (closedStar K p ∩ ℓ ⁻¹' Icc (ℓ p) b)) := by
    rw [← himage]
    exact hslab.of_isPLHomeomorphOn (hH.restrict hslab.isPolyhedron (subset_univ _))
  obtain ⟨L, hL, hLfin, hLball, hcone⟩ := exists_isPLBall_coneComplex_eq_closedStar_slab
    K hK (by simp) ℓ hℓ hinj hp hpb hgap ⟨g, hg⟩ hnew
  have hsimple : IsSimplyEmbedded (frontier (coneComplex hL).space) := by
    convert I.isSimplyEmbedded_frontier_coneComplex L p hL hLfin hLball using 1
    congr 1
    ext x
    simp only [mem_coneComplex_space_iff]
  rw [hcone] at hsimple
  have hnewW : frontier (closedStar K p ∩ ℓ ⁻¹' Icc (ℓ p) b) ⊆ W := by
    rw [← himage]
    rintro _ ⟨x, hx, rfl⟩
    by_contra hnot
    have heq : H x = x := H.injective (hfix hnot)
    exact hnot (heq.symm ▸ hSW hx)
  obtain ⟨T, G, hT, hcard, hG, hGimage, hGfix⟩ := hsimple.2 W hWconv hW hnewW
  refine ⟨T, H.trans G, hT, hcard, hH.trans hG, ?_, ?_⟩
  · change (G ∘ H) '' _ = _
    rw [image_comp, himage, hGimage]
  · intro x hx
    change G (H x) = x
    rw [hfix hx]
    exact hGfix hx

theorem isSimplyEmbedded_frontier_slab_of_heightIndex_eq_zero_of_vertex_upper (I : SchoenfliesInput)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hS : IsPLSphere 2 (frontier K.space))
    (hreg : closure (interior K.space) = K.space) (hconn : IsPreconnected (interior K.space))
    (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex (frontier K.space) ℓ = 0)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : {p} ∈ K.faces) {a : ℝ} (hap : a < ℓ p)
    (hgap : ∀ v ∈ K.vertices, v ≠ p → ℓ v < a ∨ ℓ p < ℓ v)
    (hbelow : ∃ x ∈ frontier K.space, ℓ x < a) (habove : ∃ y ∈ frontier K.space, ℓ p < ℓ y) :
    IsSimplyEmbedded (frontier (K.space ∩ ℓ ⁻¹' Icc a (ℓ p))) := by
  have hzero' : heightIndex (frontier K.space) (-ℓ) = 0 := by
    have heq : heightIndex (frontier K.space) (-ℓ) = heightIndex (frontier K.space) ℓ := by
      change heightIndex (frontier K.space) (fun x => -ℓ x) = heightIndex (frontier K.space) ℓ
      have hsing : heightSingularPoints (frontier K.space) (fun x => -ℓ x) =
          heightSingularPoints (frontier K.space) ℓ := by
        ext x
        simp only [heightSingularPoints, neg_inj]
      rw [heightIndex, heightIndex, hsing]
      apply tsum_congr
      intro x
      simp only [levelPolygons, neg_inj]
    exact heq.trans hzero
  have hinj' : InjOn (-ℓ) K.vertices :=
    fun _ hx _ hy h => hinj hx hy (neg_injective h)
  have hgap' : ∀ v ∈ K.vertices, v ≠ p → (-ℓ) v < (-ℓ) p ∨ -a < (-ℓ) v := by
    intro v hv hne
    rcases hgap v hv hne with h | h
    · exact Or.inr (neg_lt_neg h)
    · exact Or.inl (neg_lt_neg h)
  have h := isSimplyEmbedded_frontier_slab_of_heightIndex_eq_zero_of_vertex_lower I K hK hS hreg
      hconn
    (-ℓ) (neg_ne_zero.mpr hℓ) hinj' hzero' hp (neg_lt_neg hap) hgap'
    (habove.imp fun _ hx => ⟨hx.1, neg_lt_neg hx.2⟩)
    (hbelow.imp fun _ hx => ⟨hx.1, neg_lt_neg hx.2⟩)
  have hset : (-ℓ) ⁻¹' Icc ((-ℓ) p) (-a) = ℓ ⁻¹' Icc a (ℓ p) := by
    ext x
    simp only [mem_preimage, mem_Icc, neg_apply, neg_le_neg_iff]
    exact and_comm
  rwa [hset] at h

end DifferentialGeometry.Topology.PiecewiseLinear
end SlabEmbedding

section SublevelGluing
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isSimplyEmbedded_frontier_sublevel_of_slab (I : SchoenfliesInput)
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsClosed P)
    (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) {a b : ℝ} (hab : a < b)
    (hleft : IsSimplyEmbedded (frontier (P ∩ ℓ ⁻¹' Iic a)))
    (hslab : IsSimplyEmbedded (frontier (P ∩ ℓ ⁻¹' Icc a b)))
    {g : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hg : IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (P ∩ {x | ℓ x = a}))
    (hgb : g '' stdSimplexBoundary 2 = frontier P ∩ {x | ℓ x = a}) :
    IsSimplyEmbedded (frontier (P ∩ ℓ ⁻¹' Iic b)) := by
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro h
    apply hℓ
    ext x
    exact congrArg (fun f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ => f x) h
  have h := I.isSimplyEmbedded_union_sdiff_diskInterior _ _ _ g ℓ.toLinearMap a
    hleft hslab hg hlinear inter_subset_right (Topology.frontier_sublevel_inter_frontier_slab hP ℓ
        hℓ hab.le)
  rw [hgb] at h
  rwa [Topology.frontier_sublevel_slab_union_sdiff hP ℓ hℓ hab] at h

theorem isSimplyEmbedded_frontier_of_sublevel_superlevel (I : SchoenfliesInput)
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsClosed P)
    (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (a : ℝ)
    (hleft : IsSimplyEmbedded (frontier (P ∩ ℓ ⁻¹' Iic a)))
    (hright : IsSimplyEmbedded (frontier (P ∩ ℓ ⁻¹' Ici a)))
    {g : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hg : IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (P ∩ {x | ℓ x = a}))
    (hgb : g '' stdSimplexBoundary 2 = frontier P ∩ {x | ℓ x = a}) :
    IsSimplyEmbedded (frontier P) := by
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro h
    apply hℓ
    ext x
    exact congrArg (fun f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ => f x) h
  have h := I.isSimplyEmbedded_union_sdiff_diskInterior _ _ _ g ℓ.toLinearMap a
    hleft hright hg hlinear inter_subset_right (Topology.frontier_sublevel_inter_frontier_superlevel
        hP ℓ hℓ a)
  rw [hgb] at h
  rwa [Topology.frontier_sublevel_union_superlevel_sdiff hP ℓ hℓ a] at h

end DifferentialGeometry.Topology.PiecewiseLinear
end SublevelGluing

section SublevelEmbedding
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isSimplyEmbedded_frontier_sublevel_of_lt_other_vertices (I : SchoenfliesInput)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) {p : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hp : p ∈ K.vertices) (hpr : ℓ p < r)
    (hother : ∀ v ∈ K.vertices, v ≠ p → r < ℓ v)
    (hD : IsPLBall 2 (K.space ∩ {x | ℓ x = r})) :
    IsSimplyEmbedded (frontier (K.space ∩ ℓ ⁻¹' Iic r)) := by
  classical
  obtain ⟨L, hLfin, hspace⟩ := hD.isPolyhedron.exists_simplicialComplex
  have hL : IsConeBase p L := isConeBase_of_subset_fiber ℓ L (hspace.trans_le inter_subset_right)
      hpr.ne
  have hcone : K.space ∩ ℓ ⁻¹' Iic r = (coneComplex hL).space := by
    convert inter_le_eq_coneComplex_space_of_lt_other_vertices K ℓ.toAffineMap hp hpr hother L hL
        hspace using 1
    · ext x
      rfl
    · ext x
      simp only [mem_coneComplex_space_iff]
  rw [hcone]
  convert I.isSimplyEmbedded_frontier_coneComplex L p hL hLfin (hspace.symm ▸ hD) using 1

theorem isSimplyEmbedded_frontier_superlevel_of_other_vertices_lt (I : SchoenfliesInput)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) {p : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hp : p ∈ K.vertices) (hpr : r < ℓ p)
    (hother : ∀ v ∈ K.vertices, v ≠ p → ℓ v < r)
    (hD : IsPLBall 2 (K.space ∩ {x | ℓ x = r})) :
    IsSimplyEmbedded (frontier (K.space ∩ ℓ ⁻¹' Ici r)) := by
  have hD' : IsPLBall 2 (K.space ∩ {x | (-ℓ) x = -r}) := by
    simpa only [LinearMap.neg_apply, neg_inj] using hD
  have h := isSimplyEmbedded_frontier_sublevel_of_lt_other_vertices I K (-ℓ) hp (neg_lt_neg hpr)
    (fun v hv hne => neg_lt_neg (hother v hv hne)) hD'
  have hset : (-ℓ) ⁻¹' Iic (-r) = ℓ ⁻¹' Ici r := by
    ext x
    simp only [mem_preimage, mem_Iic, mem_Ici, LinearMap.neg_apply, neg_le_neg_iff]
  rwa [hset] at h

theorem isSimplyEmbedded_frontier_sublevel_of_heightIndex_eq_zero (I : SchoenfliesInput)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hS : IsPLSphere 2 (frontier K.space))
    (hreg : closure (interior K.space) = K.space) (hconn : IsPreconnected (interior K.space))
    (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex (frontier K.space) ℓ = 0) (r : ℝ)
    (hbelow : ∃ x ∈ frontier K.space, ℓ x < r) (habove : ∃ y ∈ frontier K.space, r < ℓ y) :
    IsSimplyEmbedded (frontier (K.space ∩ ℓ ⁻¹' Iic r)) := by
  classical
  have hcompact := (isPolyhedron_space K).isCompact
  let V := (SimplicialComplex.finite_vertices K).toFinset
  have hV (v : EuclideanSpace ℝ (Fin 3)) : v ∈ V ↔ v ∈ K.vertices := Set.Finite.mem_toFinset _
  have hfiber (a : ℝ) (ha : ∃ x ∈ frontier K.space, ℓ x < a)
      (hb : ∃ x ∈ frontier K.space, a < ℓ x) :
      ∃ g : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3),
        IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (K.space ∩ {x | ℓ x = a}) ∧
        g '' stdSimplexBoundary 2 = frontier K.space ∩ {x | ℓ x = a} := by
    obtain ⟨_, _, _, _, g, hg, hgb⟩ := exists_isPLDiskDecomposition_fiber_of_heightIndex_eq_zero
      K hK hS (by simp) hreg hconn ℓ hℓ hinj hzero a ha hb
    exact ⟨g, hg, hgb⟩
  have hrec : ∀ n : ℕ, ∀ a : ℝ, (V.filter (fun v => ℓ v ≤ a)).card = n →
      (∃ x ∈ frontier K.space, ℓ x < a) → (∃ x ∈ frontier K.space, a < ℓ x) →
      IsSimplyEmbedded (frontier (K.space ∩ ℓ ⁻¹' Iic a)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro b hn hbelowB haboveB
      obtain ⟨x, hx, hxb⟩ := hbelowB
      obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp (hcompact.isClosed.frontier_subset hx)
      obtain ⟨v, hv, hvb⟩ : ∃ v ∈ s, ℓ v < b := by
        by_contra h
        push Not at h
        have hge : b ≤ ℓ x := convexHull_min (t := ℓ.toLinearMap ⁻¹' Ici b) (fun v hv => h v hv)
          ((convex_Ici b).linear_preimage ℓ.toLinearMap) hxs
        exact hxb.not_ge hge
      have hvK : v ∈ K.vertices := K.down_closed hs (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)
      let U := V.filter (fun v => ℓ v ≤ b)
      have hvU : v ∈ U := Finset.mem_filter.mpr ⟨(hV v).mpr hvK, hvb.le⟩
      obtain ⟨p, hpU, hpmax⟩ := U.exists_max_image ℓ ⟨v, hvU⟩
      have hpK : p ∈ K.vertices := (hV p).mp (Finset.mem_filter.mp hpU).1
      have hpb : ℓ p ≤ b := (Finset.mem_filter.mp hpU).2
      by_cases hrest : (U.erase p).Nonempty
      · obtain ⟨q, hq, hqmax⟩ := (U.erase p).exists_max_image ℓ hrest
        have hqU := Finset.mem_of_mem_erase hq
        have hqK : q ∈ K.vertices := (hV q).mp (Finset.mem_filter.mp hqU).1
        have hqp : ℓ q < ℓ p := lt_of_le_of_ne (hpmax q hqU)
          (fun h => (Finset.ne_of_mem_erase hq) (hinj hqK hpK h))
        obtain ⟨a, hqa, hap⟩ := exists_between hqp
        have hab : a < b := hap.trans_le hpb
        have hbelowA : ∃ x ∈ frontier K.space, ℓ x < a :=
          (Analysis.Convex.exists_mem_frontier_apply_lt_iff hcompact ℓ a).mpr
            ⟨q, K.vertices_subset_space hqK, hqa⟩
        have haboveA : ∃ x ∈ frontier K.space, a < ℓ x :=
          haboveB.imp fun _ hx => ⟨hx.1, hab.trans hx.2⟩
        have hsmallsub : V.filter (fun v => ℓ v ≤ a) ⊆ U := by
          intro v hv
          have hv' := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨hv'.1, hv'.2.trans hab.le⟩
        have hpnot : p ∉ V.filter (fun v => ℓ v ≤ a) := fun h =>
          hap.not_ge (Finset.mem_filter.mp h).2
        have hsmall : (V.filter (fun v => ℓ v ≤ a)).card < n := by
          rw [← hn]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hsmallsub, fun h => hpnot (h.symm ▸ hpU)⟩)
        have hleft := ih _ hsmall a rfl hbelowA haboveA
        have hgap (w : EuclideanSpace ℝ (Fin 3)) (hw : w ∈ K.vertices) (hwp : w ≠ p) :
            ℓ w < a ∨ b < ℓ w := by
          by_cases hwb : ℓ w ≤ b
          · exact Or.inl ((hqmax w (Finset.mem_erase.mpr
              ⟨hwp, Finset.mem_filter.mpr ⟨(hV w).mpr hw, hwb⟩⟩)).trans_lt hqa)
          · exact Or.inr (lt_of_not_ge hwb)
        have hbelowP : ∃ x ∈ frontier K.space, ℓ x < ℓ p :=
          hbelowA.imp fun _ hx => ⟨hx.1, hx.2.trans hap⟩
        have haboveP : ∃ x ∈ frontier K.space, ℓ p < ℓ x :=
          haboveB.imp fun _ hx => ⟨hx.1, hpb.trans_lt hx.2⟩
        have hslab := isSimplyEmbedded_frontier_slab_of_heightIndex_eq_zero_of_vertex_upper I K hK
            hS
          hreg hconn ℓ hℓ hinj hzero hpK hap
          (fun w hw hwp => (hgap w hw hwp).imp_right (fun h => hpb.trans_lt h)) hbelowA haboveP
        obtain ⟨ga, hga, hgaB⟩ := hfiber a hbelowA haboveA
        have hleftP := isSimplyEmbedded_frontier_sublevel_of_slab I hcompact.isClosed ℓ hℓ hap hleft
            hslab hga hgaB
        rcases hpb.lt_or_eq with hpb | hpb
        · have hslab' := isSimplyEmbedded_frontier_slab_of_heightIndex_eq_zero_of_vertex_lower I K
            hK hS
            hreg hconn ℓ hℓ hinj hzero hpK hpb
            (fun w hw hwp => (hgap w hw hwp).imp_left (fun h => h.trans hap)) hbelowP haboveB
          obtain ⟨gp, hgp, hgpB⟩ := hfiber (ℓ p) hbelowP haboveP
          exact isSimplyEmbedded_frontier_sublevel_of_slab I hcompact.isClosed ℓ hℓ hpb hleftP
              hslab' hgp hgpB
        · exact hpb ▸ hleftP
      · have hvp : v = p := by
          by_contra h
          exact hrest ⟨v, Finset.mem_erase.mpr ⟨h, hvU⟩⟩
        have hother : ∀ w ∈ K.vertices, w ≠ p → b < ℓ w := by
          intro w hw hwp
          by_contra h
          exact hrest ⟨w, Finset.mem_erase.mpr ⟨hwp,
            Finset.mem_filter.mpr ⟨(hV w).mpr hw, le_of_not_gt h⟩⟩⟩
        obtain ⟨gb, hgb, -⟩ := hfiber b ⟨x, hx, hxb⟩ haboveB
        exact isSimplyEmbedded_frontier_sublevel_of_lt_other_vertices I K ℓ.toLinearMap hpK
          (hvp ▸ hvb) hother ⟨gb, hgb⟩
  exact hrec _ r rfl hbelow habove

end DifferentialGeometry.Topology.PiecewiseLinear
end SublevelEmbedding

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isSimplyEmbedded_frontier_of_heightIndex_eq_zero (I : SchoenfliesInput)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hS : IsPLSphere 2 (frontier K.space))
    (hreg : closure (interior K.space) = K.space) (hconn : IsPreconnected (interior K.space))
    (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex (frontier K.space) ℓ = 0) : IsSimplyEmbedded (frontier K.space) := by
  classical
  have hcompact := (isPolyhedron_space K).isCompact
  have hne : K.space.Nonempty := hS.nonempty.mono hcompact.isClosed.frontier_subset
  obtain ⟨v₀, -, p, hp, hbound, -, -⟩ := exists_extreme_height_fibers K hne ℓ.toLinearMap hinj
  obtain ⟨s, hs, hps, hcard⟩ := hK.exists_face_superset_card_eq hp
  have hpS : p ∈ s := hps (Finset.mem_singleton_self p)
  have herase : (s.erase p).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hpS, hcard]
    norm_num)
  obtain ⟨v, hv⟩ := herase
  have hvK : v ∈ K.vertices := K.down_closed hs
    (Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase hv)) (Finset.singleton_nonempty v)
  obtain ⟨q, hq, hqmax⟩ := Set.exists_max_image (K.vertices \ {p}) ℓ
    (SimplicialComplex.finite_vertices K).sdiff ⟨v, hvK, Finset.ne_of_mem_erase hv⟩
  have hqp : ℓ q < ℓ p := lt_of_le_of_ne (hbound q (K.vertices_subset_space hq.1)).2
    (fun h => hq.2 (hinj hq.1 hp h))
  obtain ⟨r, hqr, hrp⟩ := exists_between hqp
  have hother : ∀ v ∈ K.vertices, v ≠ p → ℓ v < r :=
    fun v hv hvp => (hqmax v ⟨hv, hvp⟩).trans_lt hqr
  have hbelow : ∃ x ∈ frontier K.space, ℓ x < r :=
    (Analysis.Convex.exists_mem_frontier_apply_lt_iff hcompact ℓ r).mpr
      ⟨q, K.vertices_subset_space hq.1, hqr⟩
  have habove : ∃ x ∈ frontier K.space, r < ℓ x :=
    (Analysis.Convex.exists_mem_frontier_lt_apply_iff hcompact ℓ r).mpr
      ⟨p, K.vertices_subset_space hp, hrp⟩
  obtain ⟨-, -, -, -, g, hg, hgb⟩ := exists_isPLDiskDecomposition_fiber_of_heightIndex_eq_zero
    K hK hS (by simp) hreg hconn ℓ hℓ hinj hzero r hbelow habove
  have hleft := isSimplyEmbedded_frontier_sublevel_of_heightIndex_eq_zero I K hK hS hreg hconn
    ℓ hℓ hinj hzero r hbelow habove
  have hright := isSimplyEmbedded_frontier_superlevel_of_other_vertices_lt I K ℓ.toLinearMap hp
    hrp hother ⟨g, hg⟩
  exact isSimplyEmbedded_frontier_of_sublevel_superlevel I hcompact.isClosed ℓ hℓ r hleft hright hg
      hgb

theorem isSimplyEmbedded_of_heightIndex_eq_zero (I : SchoenfliesInput)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsPLSphere 2 K.space) (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices) (hzero : heightIndex K.space ℓ = 0) :
    IsSimplyEmbedded K.space := by
  obtain ⟨R, f, hRfin, hRman, -, hRfront, hRcl, hRconn, -, -, hfne, hfinj, hfzero, -⟩ :=
    exists_filling_injOn_vertices_of_heightIndex_eq_zero K hK (by simp) ℓ hℓ hinj hzero
      (show (0 : ℝ) < 1 by norm_num)
  let _ : Finite R.faces := hRfin.to_subtype
  have hS : IsPLSphere 2 (frontier R.space) := hRfront.symm ▸ hK
  have hzeroR : heightIndex (frontier R.space) f = 0 := by rwa [hRfront]
  have h := isSimplyEmbedded_frontier_of_heightIndex_eq_zero I R hRman hS hRcl
    hRconn.isPreconnected f hfne hfinj hzeroR
  rwa [hRfront] at h

theorem isSimplyEmbedded_of_isPLSphere_two (I : SchoenfliesInput)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsPLSphere 2 S) : IsSimplyEmbedded S := by
  apply isSimplyEmbedded_of_heightIndex_zero_case I ?_ hS
  intro K hKfin hK ℓ hℓ hinj hzero
  let _ : Finite K.faces := hKfin
  exact isSimplyEmbedded_of_heightIndex_eq_zero I K hK ℓ hℓ hinj hzero

theorem exists_isPLBall_of_isPLSphere_two (I : SchoenfliesInput)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsPLSphere 2 S) :
    ∃ B : Set (EuclideanSpace ℝ (Fin 3)), IsPLBall 3 B ∧ frontier B = S ∧ Bornology.IsBounded B :=
        by
  obtain ⟨B, hB, hfront, hbounded, -⟩ :=
    exists_hasPushProperty_of_isSimplyEmbedded (isSimplyEmbedded_of_isPLSphere_two I hS)
  exact ⟨B, hB, hfront, hbounded⟩

end DifferentialGeometry.Topology.PiecewiseLinear
