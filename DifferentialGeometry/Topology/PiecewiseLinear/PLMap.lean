/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.PiecewiseLinear.Manifold
import DifferentialGeometry.Topology.PiecewiseLinear.PLImage
import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphApproximation

open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {n m p : ℕ} {M N P : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin p)) P]

theorem IsPLAt.comp_isPLWithinAt {f : M → N} {g : N → P} {s : Set M} {x : M}
    (hg : IsPLAt m p g (f x)) (hf : IsPLWithinAt n m f s x) :
    IsPLWithinAt n p (g ∘ f) s x := by
  let e := chartAt (EuclideanSpace ℝ (Fin n)) x
  let e' := chartAt (EuclideanSpace ℝ (Fin m)) (f x)
  let e'' := chartAt (EuclideanSpace ℝ (Fin p)) (g (f x))
  have hx : x ∈ e.source := mem_chart_source _ _
  have hfx : f x ∈ e'.source := mem_chart_source _ _
  have hgc : ContinuousAt g (f x) := by
    have hc := hg.continuousWithinAt
    rw [continuousWithinAt_univ] at hc
    exact hc
  refine ⟨hgc.comp_continuousWithinAt hf.continuousWithinAt, ?_⟩
  have hgcoord : IsPiecewiseAffineWithinAt (e'' ∘ g ∘ e'.symm) univ (e' (f x)) := by
    have hc := hg.prop
    simp only [preimage_univ] at hc
    exact hc
  have hpoint : (e' ∘ f ∘ e.symm) (e x) = e' (f x) := by
    change e' (f (e.symm (e x))) = e' (f x)
    rw [e.left_inv hx]
  rw [← hpoint] at hgcoord
  have hcomp := hgcoord.comp hf.prop
  rw [preimage_univ, inter_univ] at hcomp
  have hfc : ContinuousWithinAt f s (e.symm (e x)) := by
    rw [e.left_inv hx]
    exact hf.continuousWithinAt
  have hc : ContinuousWithinAt (f ∘ e.symm) (e.symm ⁻¹' s) (e x) :=
    hfc.comp (e.continuousAt_symm (e.map_source hx)).continuousWithinAt (fun _ hz => hz)
  have hneigh : e'.source ∈ 𝓝 (f (e.symm (e x))) := by
    rw [e.left_inv hx]
    exact e'.open_source.mem_nhds hfx
  have hevent : ∀ᶠ z in 𝓝[e.symm ⁻¹' s] (e x), f (e.symm z) ∈ e'.source :=
    hc.preimage_mem_nhdsWithin hneigh
  refine piecewiseAffineProperty_localInvariantProp.congr_nhdsWithin ?_ ?_ hcomp
  · filter_upwards [hevent] with z hz
    change e'' (g (e'.symm (e' (f (e.symm z))))) = e'' (g (f (e.symm z)))
    rw [e'.left_inv hz]
  · change e'' (g (e'.symm (e' (f (e.symm (e x)))))) = e'' (g (f (e.symm (e x))))
    rw [e.left_inv hx, e'.left_inv hfx]

theorem IsPL.comp_isPLOn {f : M → N} {g : N → P} {s : Set M}
    (hg : IsPL m p g) (hf : IsPLOn n m f s) : IsPLOn n p (g ∘ f) s :=
  fun x hx => IsPLAt.comp_isPLWithinAt (hg (f x)) (hf x hx)

theorem IsPL.comp {f : M → N} {g : N → P} (hg : IsPL m p g) (hf : IsPL n m f) :
    IsPL n p (g ∘ f) := fun x => IsPLAt.comp_isPLWithinAt (hg (f x)) (hf x)

open Classical in
theorem IsPLOn.piecewise_postcomp_of_isClosed {f : M → N} {h : N → N} {A B : Set M}
    (hf : IsPLOn n m f (A ∪ B)) (hh : IsPL m m h) (hA : IsClosed A) (hB : IsClosed B)
    (hfix : ∀ x ∈ A ∩ B, ∀ᶠ y in 𝓝 (f x), h y = y) :
    IsPLOn n m (A.piecewise (h ∘ f) f) (A ∪ B) := by
  intro x hx
  by_cases hxA : x ∈ A
  · by_cases hxB : x ∈ B
    · have hevent : ∀ᶠ z in 𝓝[A ∪ B] x, h (f z) = f z :=
        (hf x hx).continuousWithinAt.eventually (hfix x ⟨hxA, hxB⟩)
      apply piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_eventuallyEq_of_mem
        (hf x hx) _ hx
      filter_upwards [hevent] with z hz
      by_cases hzA : z ∈ A
      · rw [piecewise_eq_of_mem A (h ∘ f) f hzA]
        exact hz
      · exact piecewise_eq_of_notMem A (h ∘ f) f hzA
    · apply piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_eventuallyEq_of_mem
        ((hh.comp_isPLOn hf) x hx) _ hx
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hB.isOpen_compl.mem_nhds
          hxB)]
        with z hz hzB
      exact piecewise_eq_of_mem A (h ∘ f) f (hz.resolve_right hzB)
  · apply piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_eventuallyEq_of_mem
      (hf x hx) _ hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hA.isOpen_compl.mem_nhds hxA)] with z hz
    exact piecewise_eq_of_notMem A (h ∘ f) f hz

theorem IsPLWithinAt.mono_of_isPolyhedron {f : EuclideanSpace ℝ (Fin n) → N}
    {s t : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hf : IsPLWithinAt n m f s x) (ht : IsPolyhedron t) (hts : t ⊆ s) : IsPLWithinAt n m f t x := by
  refine ⟨hf.continuousWithinAt.mono hts, ?_⟩
  have hcoord := hf.prop
  change IsPiecewiseAffineWithinAt ((chartAt (EuclideanSpace ℝ (Fin m)) (f x)) ∘ f) s x at hcoord
  exact hcoord.mono_of_isPolyhedron ht hts

theorem IsPLOn.mono_of_isPolyhedron {f : EuclideanSpace ℝ (Fin n) → N}
    {s t : Set (EuclideanSpace ℝ (Fin n))} (hf : IsPLOn n m f s)
    (ht : IsPolyhedron t) (hts : t ⊆ s) : IsPLOn n m f t :=
  fun x hx => IsPLWithinAt.mono_of_isPolyhedron (hf x (hts hx)) ht hts

theorem isPLOn_iff_isPiecewiseAffineOn_comp_chart
    {f : EuclideanSpace ℝ (Fin n) → N} {s : Set (EuclideanSpace ℝ (Fin n))}
    (e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin m)))
    (he : e ∈ (plGroupoid m).maximalAtlas N) (hmap : MapsTo f s e.source) :
    IsPLOn n m f s ↔ IsPiecewiseAffineOn (e ∘ f) s := by
  constructor
  · intro hf x hx
    have hc := (isPLWithinAt_iff_of_mem_maximalAtlas
      (StructureGroupoid.chart_mem_maximalAtlas (plGroupoid n) x) (mem_chart_source _ x)
      he (hmap hx)).mp (hf x hx)
    exact hc.2
  · intro hf
    have hcont : ContinuousOn f s :=
      (e.continuousOn_symm.comp hf.continuousOn (fun x hx => e.map_source (hmap hx))).congr
        (fun x hx => (e.left_inv (hmap hx)).symm)
    intro x hx
    apply (isPLWithinAt_iff_of_mem_maximalAtlas
      (StructureGroupoid.chart_mem_maximalAtlas (plGroupoid n) x) (mem_chart_source _ x)
      he (hmap hx)).mpr
    exact ⟨hcont x hx, hf x hx⟩

theorem IsPLOn.exists_isPLHomeomorphOn_chart_image
    {f : EuclideanSpace ℝ (Fin n) → N} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hf : IsPLOn n m f s) (hs : IsPolyhedron s) (hinj : InjOn f s)
    (e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin m)))
    (he : e ∈ (plGroupoid m).maximalAtlas N) (hmap : MapsTo f s e.source) :
    ∃ L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m)),
      L.faces.Finite ∧ L.space = (e ∘ f) '' s ∧ IsPLHomeomorphOn (e ∘ f) s L.space ∧
        L.space ⊆ e.target := by
  obtain ⟨K, hKfinite, hKs⟩ := hs.exists_simplicialComplex
  have : Finite K.faces := hKfinite.to_subtype
  have hcoord : IsPiecewiseAffineOn (e ∘ f) K.space := by
    rw [hKs]
    exact (isPLOn_iff_isPiecewiseAffineOn_comp_chart e he hmap).mp hf
  have hinjcoord : InjOn (e ∘ f) K.space := by
    rw [hKs]
    exact e.injOn.comp hinj hmap
  obtain ⟨L, hLfinite, hLspace, hL⟩ := exists_isPLHomeomorphOn_image K hcoord hinjcoord
  rw [hKs] at hLspace hL
  refine ⟨L, hLfinite, hLspace, hL, ?_⟩
  rw [hLspace]
  rintro z ⟨x, hx, rfl⟩
  exact e.map_source (hmap hx)

end DifferentialGeometry.Topology.PiecewiseLinear

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
private theorem compact_polyhedron_of_local_polyhedra {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Set E} (hQ : IsCompact Q)
    (hlocal : ∀ x ∈ Q, ∃ P : Set E, IsPolyhedron P ∧ Q =ᶠ[𝓝 x] P) :
    IsPolyhedron Q := by
  choose P hP hQP using fun x : Q => hlocal x x.property
  choose C hC hCsub hCnhds using fun x : Q =>
    exists_isHPolytope_subset_mem_nhds (hQP x)
  have hcover : Q ⊆ ⋃ x : Q, interior (C x) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hCnhds ⟨x, hx⟩)⟩
  obtain ⟨t, ht⟩ := hQ.elim_finite_subcover (fun x : Q => interior (C x))
    (fun _ => isOpen_interior) hcover
  have heq : Q = ⋃ x : t, P x ∩ C x := by
    apply Subset.antisymm
    · intro y hy
      obtain ⟨x, hxt, hyC⟩ := mem_iUnion₂.mp (ht hy)
      exact mem_iUnion.mpr ⟨⟨x, hxt⟩,
        (hCsub x (interior_subset hyC)).mp hy, interior_subset hyC⟩
    · refine iUnion_subset fun x => ?_
      rintro y ⟨hyP, hyC⟩
      exact (hCsub x hyC).mpr hyP
  rw [heq]
  exact IsPolyhedron.iUnion fun x : t => (hP x).inter (hC x).isPolyhedron

open Classical in
theorem isPolyhedron_inter_preimage_of_isPLHomeomorphInto {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {v f : EuclideanSpace ℝ (Fin n) → M} {Q S : Set (EuclideanSpace ℝ (Fin n))}
    (hv : IsPLHomeomorphInto n v Q) (hf : IsPLOn n n f S)
    (hcompact : IsCompact (S ∩ f ⁻¹' (v '' Q))) :
    IsPolyhedron (S ∩ f ⁻¹' (v '' Q)) := by
  apply compact_polyhedron_of_local_polyhedra hcompact
  intro x hx
  let e := chartAt (EuclideanSpace ℝ (Fin n)) (f x)
  have hfx : f x ∈ e.source := mem_chart_source _ _
  have hInv := hv.isPLOn_inverse hv.injOn.leftInvOn_invFunOn (f x) hx.2
  change ChartedSpace.LiftPropWithinAt (piecewiseAffineProperty n n)
    (Function.invFunOn v Q) (v '' Q) (f x) at hInv
  rw [StructureGroupoid.liftPropWithinAt_self_target] at hInv
  obtain ⟨-, ι, hι, C, A, hC, hCnhds⟩ := hInv
  let _ := hι
  let R : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i, C i
  have hR : IsPolyhedron R := ⟨ι, hι, C, fun i => (hC i).1, rfl⟩
  have hRsub : R ⊆ e.symm ⁻¹' (v '' Q) := iUnion_subset fun i => (hC i).2.1
  obtain ⟨V, hV, hxV, hVR⟩ := mem_nhdsWithin.mp hCnhds
  have hcoord := (hf x hx.1).prop
  change IsPiecewiseAffineWithinAt (e ∘ f) S x at hcoord
  obtain ⟨κ, hκ, D, B, hD, hDnhds⟩ := hcoord
  let _ := hκ
  let P : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i, D i ∩ B i ⁻¹' R
  have hP : IsPolyhedron P := IsPolyhedron.iUnion fun i =>
    (hD i).1.isPolyhedron.inter_preimage hR (B i)
  refine ⟨P, hP, ?_⟩
  have hsource : f ⁻¹' e.source ∈ 𝓝[S] x :=
    (hf x hx.1).continuousWithinAt.preimage_mem_nhdsWithin
      (e.open_source.mem_nhds hfx)
  have htarget : (e ∘ f) ⁻¹' V ∈ 𝓝[S] x :=
    (hf x hx.1).prop.continuousWithinAt.preimage_mem_nhdsWithin (hV.mem_nhds hxV)
  have hgood : (⋃ i, D i) ∩ f ⁻¹' e.source ∩ (e ∘ f) ⁻¹' V ∈ 𝓝[S] x :=
    Filter.inter_mem (Filter.inter_mem hDnhds hsource) htarget
  obtain ⟨O, hO, hOsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hgood
  filter_upwards [hO] with z hzO
  apply propext
  constructor
  · rintro ⟨hzS, hzQ⟩
    have hzgood := hOsub ⟨hzO, hzS⟩
    obtain ⟨i, hzi⟩ := mem_iUnion.mp hzgood.1.1
    have heq : B i z = e (f z) := ((hD i).2.2 hzi).symm
    refine mem_iUnion.mpr ⟨i, hzi, ?_⟩
    change B i z ∈ R
    rw [heq]
    apply hVR ⟨hzgood.2, ?_⟩
    change e.symm (e (f z)) ∈ v '' Q
    simpa only [mem_preimage, e.left_inv hzgood.1.2] using hzQ
  · intro hzP
    obtain ⟨i, hzi, hzBi⟩ := mem_iUnion.mp hzP
    have hzS : z ∈ S := (hD i).2.1 hzi
    have hzgood := hOsub ⟨hzO, hzS⟩
    have heq : B i z = e (f z) := ((hD i).2.2 hzi).symm
    have hzR : e (f z) ∈ R := heq ▸ hzBi
    refine ⟨hzS, ?_⟩
    simpa only [mem_preimage, e.left_inv hzgood.1.2] using hRsub hzR

end DifferentialGeometry.Topology.PiecewiseLinear
