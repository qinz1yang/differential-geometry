module

public import DifferentialGeometry.Geometry.Comparison.Soul.SliceTangent
public import DifferentialGeometry.Geometry.Geodesic.Flow.FiniteMetric
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Basic
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Notation.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Neighborhoods

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold Bundle
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

section SliceDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

def IsEmbeddedSliceOfOrder (I : ModelWithCorners ℝ E H) (k : WithTop ℕ∞) (d : ℕ) (S : Set M) : Prop :=
  ∀ x ∈ S, ∃ (c : PartialDiffeomorph I 𝓘(ℝ, E) M E k) (A : AffineSubspace ℝ E),
    FiniteDimensional ℝ A.direction ∧ x ∈ c.source ∧
      Module.finrank ℝ A.direction = d ∧ c.toPartialEquiv.IsImage S (A : Set E)

def sliceDimsOfOrder (I : ModelWithCorners ℝ E H) (k : WithTop ℕ∞) (C : Set M) : Set ℕ :=
  {d | ∃ S : Set M, S.Nonempty ∧ S ⊆ C ∧ IsEmbeddedSliceOfOrder I k d S}

def maxSliceDimOfOrder (I : ModelWithCorners ℝ E H) (k : WithTop ℕ∞) (C : Set M) : ℕ :=
  sSup (sliceDimsOfOrder I k C)

def maxSliceLocusOfOrder (I : ModelWithCorners ℝ E H) (k : WithTop ℕ∞) (C : Set M) : Set M :=
  {x | ∃ S : Set M, x ∈ S ∧ S ⊆ C ∧ IsEmbeddedSliceOfOrder I k (maxSliceDimOfOrder I k C) S}

def relBoundaryOfOrder (I : ModelWithCorners ℝ E H) (k : WithTop ℕ∞) (C : Set M) : Set M :=
  C \ maxSliceLocusOfOrder I k C

theorem isEmbeddedSliceOfOrder_top_iff {d : ℕ} {S : Set M} :
    IsEmbeddedSliceOfOrder I ∞ d S ↔ IsEmbeddedSlice I d S :=
  Iff.rfl

private def restrictChart {k : WithTop ℕ∞} (c : PartialDiffeomorph I 𝓘(ℝ, E) M E k) (U : Set M) :
    PartialDiffeomorph I 𝓘(ℝ, E) M E k where
  __ := c.toOpenPartialHomeomorph.restr U
  contMDiffOn_toFun := c.contMDiffOn_toFun.mono inter_subset_left
  contMDiffOn_invFun := c.contMDiffOn_invFun.mono inter_subset_left

namespace IsEmbeddedSliceOfOrder

variable {k : WithTop ℕ∞} {d : ℕ} {S : Set M}

theorem of_le {k' : WithTop ℕ∞} (hS : IsEmbeddedSliceOfOrder I k d S) (h : k' ≤ k) :
    IsEmbeddedSliceOfOrder I k' d S := by
  intro x hx
  obtain ⟨c, A, hA, hxc, hdim, himage⟩ := hS x hx
  exact ⟨DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.ofLE c h, A, hA, hxc, hdim, himage⟩

theorem of_isEmbeddedSlice {k : ℕ∞} (hS : IsEmbeddedSlice I d S) :
    IsEmbeddedSliceOfOrder I (k : WithTop ℕ∞) d S :=
  of_le (k := ∞) hS (by exact_mod_cast le_top)

theorem of_affineSubspace (A : AffineSubspace ℝ E) [FiniteDimensional ℝ A.direction] :
    IsEmbeddedSliceOfOrder 𝓘(ℝ, E) k (Module.finrank ℝ A.direction) (A : Set E) := by
  intro x _
  exact ⟨(Diffeomorph.refl 𝓘(ℝ, E) E k).toPartialDiffeomorph, A, inferInstance, mem_univ x, rfl,
    fun _ _ => Iff.rfl⟩

theorem inter_open {U : Set M} (hS : IsEmbeddedSliceOfOrder I k d S) (hU : IsOpen U) :
    IsEmbeddedSliceOfOrder I k d (S ∩ U) := by
  intro x hx
  obtain ⟨c, A, hA, hxc, hdim, himage⟩ := hS x hx.1
  refine ⟨restrictChart c U, A, hA, ⟨hxc, ?_⟩, hdim, ?_⟩
  · rw [hU.interior_eq]
    exact hx.2
  · intro y hy
    change c y ∈ (A : Set E) ↔ y ∈ S ∩ U
    have hyU : y ∈ U := interior_subset hy.2
    simpa only [mem_inter_iff, hyU, and_true] using himage.apply_mem_iff hy.1

theorem image {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    (hS : IsEmbeddedSliceOfOrder I k d S) (f : PartialDiffeomorph I J M N k)
    (hsub : S ⊆ f.source) : IsEmbeddedSliceOfOrder J k d (f '' S) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨c, A, hA, hxc, hdim, himage⟩ := hS x hx
  refine ⟨f.symm.trans c, A, hA, ?_, hdim, ?_⟩
  · refine ⟨f.map_source' (hsub hx), ?_⟩
    change f.toPartialEquiv.symm (f.toPartialEquiv x) ∈ c.source
    rw [f.toPartialEquiv.left_inv (hsub hx)]
    exact hxc
  · intro z hz
    change c (f.symm z) ∈ (A : Set E) ↔ z ∈ f '' S
    have hzc : f.toPartialEquiv.symm z ∈ c.source := hz.2
    constructor
    · intro h
      exact ⟨f.symm z, (himage.apply_mem_iff hzc).1 h, f.toPartialEquiv.right_inv hz.1⟩
    · rintro ⟨w, hw, rfl⟩
      apply (himage.apply_mem_iff hzc).2
      rw [f.toPartialEquiv.left_inv (hsub hw)]
      exact hw

theorem of_germ
    (h : ∀ x ∈ S, ∃ N U : Set M, IsEmbeddedSliceOfOrder I k d N ∧ IsOpen U ∧
      x ∈ U ∧ x ∈ N ∧ U ∩ S = U ∩ N) : IsEmbeddedSliceOfOrder I k d S := by
  intro x hx
  obtain ⟨N, U, hN, hU, hxU, hxN, heq⟩ := h x hx
  obtain ⟨c, A, hA, hxc, hdim, himage⟩ := hN x hxN
  refine ⟨restrictChart c U, A, hA, ⟨hxc, ?_⟩, hdim, ?_⟩
  · rwa [hU.interior_eq]
  · intro y hy
    change c y ∈ (A : Set E) ↔ y ∈ S
    have hyU : y ∈ U := interior_subset hy.2
    have he : y ∈ S ↔ y ∈ N := by
      simpa only [mem_inter_iff, hyU, true_and] using Set.ext_iff.1 heq y
    exact (himage.apply_mem_iff hy.1).trans he.symm

theorem dim_le [FiniteDimensional ℝ E] (hS : IsEmbeddedSliceOfOrder I k d S) (hne : S.Nonempty) :
    d ≤ Module.finrank ℝ E := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨c, A, -, -, hdim, -⟩ := hS x hx
  rw [← hdim]
  exact A.direction.finrank_le

theorem isOpen [FiniteDimensional ℝ E] (hS : IsEmbeddedSliceOfOrder I k (Module.finrank ℝ E) S) :
    IsOpen S := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨c, A, -, hxc, hdim, himage⟩ := hS x hx
  have hxA : c x ∈ A := (himage.apply_mem_iff hxc).2 hx
  have hdir : A.direction = ⊤ := Submodule.eq_top_of_finrank_eq hdim
  have htop : A = ⊤ := (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨c x, hxA⟩).1 hdir
  apply Filter.mem_of_superset (c.open_source.mem_nhds hxc)
  intro y hy
  apply (himage.apply_mem_iff hy).1
  rw [htop]
  exact AffineSubspace.mem_top ℝ E (c y)

theorem isLocallyClosed (hS : IsEmbeddedSliceOfOrder I k d S) : IsLocallyClosed S := by
  apply isLocallyClosed_iff_isLocallyClosedAt.mpr
  intro x hx
  apply isLocallyClosedAt_iff_exists_isClosed_preimage_val.mpr
  obtain ⟨c, A, hA, hxc, -, himage⟩ := hS x hx
  let : FiniteDimensional ℝ A.direction := hA
  refine ⟨c.source, c.open_source.mem_nhds hxc, ?_⟩
  have heq : (Subtype.val : c.source → M) ⁻¹' S =
      (c.source.domRestrict (c : M → E)) ⁻¹' (A : Set E) := by
    ext y
    exact (himage.apply_mem_iff y.property).symm
  rw [heq]
  exact A.isClosed_of_finiteDimensional.preimage c.contMDiffOn_toFun.continuousOn.domRestrict

section Chart

variable [I.Boundaryless] [IsManifold I ∞ M]

theorem singleton {k : ℕ∞} (x : M) : IsEmbeddedSliceOfOrder I (k : WithTop ℕ∞) 0 ({x} : Set M) := by
  intro y hy
  have hyx : y = x := hy
  subst y
  let c : PartialDiffeomorph I 𝓘(ℝ, E) M E (k : WithTop ℕ∞) :=
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.ofLE
      (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.extChartAt I ∞ x) (by exact_mod_cast le_top)
  let A := AffineSubspace.mk' (c x) (⊥ : Submodule ℝ E)
  have hx : x ∈ c.source := mem_extChartAt_source x
  refine ⟨c, A, ?_, hx, ?_, ?_⟩
  · dsimp [A]
    rw [AffineSubspace.direction_mk']
    infer_instance
  · rw [AffineSubspace.direction_mk', finrank_bot]
  · intro y hy
    change c y ∈ AffineSubspace.mk' (c x) (⊥ : Submodule ℝ E) ↔ y ∈ ({x} : Set M)
    rw [AffineSubspace.mem_mk', Submodule.mem_bot, vsub_eq_zero_iff_eq, mem_singleton_iff]
    exact ⟨c.toPartialEquiv.injOn hy hx, congrArg c⟩

theorem of_isOpen [FiniteDimensional ℝ E] {k : ℕ∞} (hS : IsOpen S) :
    IsEmbeddedSliceOfOrder I (k : WithTop ℕ∞) (Module.finrank ℝ E) S := by
  intro x hx
  let c : PartialDiffeomorph I 𝓘(ℝ, E) M E (k : WithTop ℕ∞) :=
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.ofLE
      (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.extChartAt I ∞ x) (by exact_mod_cast le_top)
  refine ⟨restrictChart c S, ⊤, inferInstance, ⟨mem_extChartAt_source x, ?_⟩, ?_, ?_⟩
  · rwa [hS.interior_eq]
  · rw [AffineSubspace.direction_top, finrank_top]
  · intro y hy
    exact ⟨fun _ => interior_subset hy.2, fun _ => AffineSubspace.mem_top ℝ E _⟩

end Chart

end IsEmbeddedSliceOfOrder

section MaxSlice

variable [FiniteDimensional ℝ E] {k : WithTop ℕ∞}

omit [FiniteDimensional ℝ E] in
theorem maxSliceLocusOfOrder_subset {C : Set M} : maxSliceLocusOfOrder I k C ⊆ C := by
  rintro x ⟨S, hx, hsub, -⟩
  exact hsub hx

omit [FiniteDimensional ℝ E] in
theorem subset_maxSliceLocusOfOrder {C S : Set M} (hSC : S ⊆ C)
    (hS : IsEmbeddedSliceOfOrder I k (maxSliceDimOfOrder I k C) S) :
    S ⊆ maxSliceLocusOfOrder I k C :=
  fun _ hx => ⟨S, hx, hSC, hS⟩

theorem sliceDimsOfOrder_bddAbove (C : Set M) : BddAbove (sliceDimsOfOrder I k C) := by
  refine ⟨Module.finrank ℝ E, ?_⟩
  rintro d ⟨S, hne, -, hS⟩
  exact hS.dim_le hne

theorem le_maxSliceDimOfOrder {C : Set M} {d : ℕ} (hd : d ∈ sliceDimsOfOrder I k C) :
    d ≤ maxSliceDimOfOrder I k C :=
  le_csSup (sliceDimsOfOrder_bddAbove (I := I) C) hd

theorem maxSliceDimOfOrder_le (C : Set M) : maxSliceDimOfOrder I k C ≤ Module.finrank ℝ E := by
  apply csSup_le'
  rintro d ⟨S, hne, -, hS⟩
  exact hS.dim_le hne

theorem maxSliceDimOfOrder_mono {C D : Set M} (h : C ⊆ D) :
    maxSliceDimOfOrder I k C ≤ maxSliceDimOfOrder I k D := by
  apply csSup_le' (fun d hd => ?_)
  obtain ⟨S, hne, hSC, hS⟩ := hd
  exact le_maxSliceDimOfOrder (I := I) ⟨S, hne, hSC.trans h, hS⟩

section Chart

variable [I.Boundaryless] [IsManifold I ∞ M] {k : ℕ∞}

omit [FiniteDimensional ℝ E] in
theorem sliceDimsOfOrder_nonempty {C : Set M} (hC : C.Nonempty) :
    (sliceDimsOfOrder I (k : WithTop ℕ∞) C).Nonempty := by
  obtain ⟨x, hx⟩ := hC
  exact ⟨0, {x}, singleton_nonempty x, singleton_subset_iff.2 hx,
    IsEmbeddedSliceOfOrder.singleton x⟩

theorem exists_maxSliceOfOrder {C : Set M} (hC : C.Nonempty) :
    ∃ S : Set M, S.Nonempty ∧ S ⊆ C ∧
      IsEmbeddedSliceOfOrder I (k : WithTop ℕ∞) (maxSliceDimOfOrder I (k : WithTop ℕ∞) C) S :=
  Nat.sSup_mem (sliceDimsOfOrder_nonempty (I := I) hC) (sliceDimsOfOrder_bddAbove (I := I) C)

theorem maxSliceLocusOfOrder_nonempty {C : Set M} (hC : C.Nonempty) :
    (maxSliceLocusOfOrder I (k : WithTop ℕ∞) C).Nonempty := by
  obtain ⟨S, ⟨x, hx⟩, hsub, hS⟩ := exists_maxSliceOfOrder (I := I) (k := k) hC
  exact ⟨x, S, hx, hsub, hS⟩

end Chart

end MaxSlice

section RelBoundary

variable {k : WithTop ℕ∞}

theorem mem_relBoundaryOfOrder {C : Set M} {x : M} :
    x ∈ relBoundaryOfOrder I k C ↔ x ∈ C ∧ x ∉ maxSliceLocusOfOrder I k C :=
  Iff.rfl

theorem relBoundaryOfOrder_subset {C : Set M} : relBoundaryOfOrder I k C ⊆ C :=
  sdiff_subset

theorem union_maxSliceLocusOfOrder_relBoundaryOfOrder {C : Set M} :
    maxSliceLocusOfOrder I k C ∪ relBoundaryOfOrder I k C = C :=
  union_sdiff_cancel maxSliceLocusOfOrder_subset

theorem relBoundaryOfOrder_eq_empty_iff {C : Set M} :
    relBoundaryOfOrder I k C = ∅ ↔ maxSliceLocusOfOrder I k C = C :=
  Set.sdiff_eq_empty.trans
    ⟨fun h => Subset.antisymm maxSliceLocusOfOrder_subset h, fun h => h.ge⟩

end RelBoundary

end SliceDefs

section TotallyGeodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def IsTotallyGeodesicFinite {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (Z : Set M) : Prop :=
  ∀ x ∈ Z, ∀ v ∈ sliceTangent I Z x, ∃ δ > 0, ∀ t ∈ Ioo (-δ) δ,
    (g.geodesicFlow (⟨x, v⟩ : TangentBundle I M) t).proj ∈ Z

omit [I.Boundaryless] in
theorem isTotallyGeodesicFinite_empty {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) :
    IsTotallyGeodesicFinite g (∅ : Set M) :=
  fun _ hx => hx.elim

theorem IsTotallyGeodesicFinite.of_isOpen [T2Space M] {r : ℕ∞} (hr : 1 ≤ r)
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    {Z : Set M} (hZ : IsOpen Z) : IsTotallyGeodesicFinite g Z := by
  intro x hx v _
  have hcont : ContinuousAt (fun t : ℝ => (g.geodesicFlow (⟨x, v⟩ : TangentBundle I M) t).proj) 0 :=
    (g.hasMFDerivAt_geodesicFlow_proj hr (g.mem_geodesicFlowDomain_zero hr _)).continuousAt
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), (g.geodesicFlow (⟨x, v⟩ : TangentBundle I M) t).proj ∈ Z := by
    apply hcont.preimage_mem_nhds
    rw [g.geodesicFlow_zero hr]
    exact hZ.mem_nhds hx
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hmem
  refine ⟨δ, hδ, fun t ht => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  exact ht

end TotallyGeodesic

end DifferentialGeometry.Geometry.Comparison.FiniteSoul


noncomputable section

open Set Manifold Bundle
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem maxSliceDimOfOrder_of_isOpen {k : ℕ∞} {U : Set M} (hU : IsOpen U) (hne : U.Nonempty) :
    maxSliceDimOfOrder I (k : WithTop ℕ∞) U = Module.finrank ℝ E :=
  le_antisymm (maxSliceDimOfOrder_le U)
    (le_maxSliceDimOfOrder ⟨U, hne, subset_rfl, IsEmbeddedSliceOfOrder.of_isOpen hU⟩)

theorem maxSliceLocusOfOrder_of_isOpen {k : ℕ∞} {U : Set M} (hU : IsOpen U) :
    maxSliceLocusOfOrder I (k : WithTop ℕ∞) U = U := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact Subset.antisymm maxSliceLocusOfOrder_subset (empty_subset _)
  refine Subset.antisymm maxSliceLocusOfOrder_subset (subset_maxSliceLocusOfOrder subset_rfl ?_)
  rw [maxSliceDimOfOrder_of_isOpen hU hne]
  exact IsEmbeddedSliceOfOrder.of_isOpen hU

theorem relBoundaryOfOrder_of_isOpen {k : ℕ∞} {U : Set M} (hU : IsOpen U) :
    relBoundaryOfOrder I (k : WithTop ℕ∞) U = ∅ :=
  relBoundaryOfOrder_eq_empty_iff.2 (maxSliceLocusOfOrder_of_isOpen hU)

theorem isTotallyGeodesicFinite_univ [T2Space M] {r : ℕ∞} (hr : 1 ≤ r)
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _)) :
    IsTotallyGeodesicFinite g (univ : Set M) :=
  IsTotallyGeodesicFinite.of_isOpen hr g isOpen_univ

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
theorem isEmbeddedSliceOfOrder_affineSubspace_of_smooth {k : ℕ∞} (A : AffineSubspace ℝ E)
    [FiniteDimensional ℝ A.direction] :
    IsEmbeddedSliceOfOrder 𝓘(ℝ, E) (k : WithTop ℕ∞) (Module.finrank ℝ A.direction) (A : Set E) :=
  IsEmbeddedSliceOfOrder.of_isEmbeddedSlice
    (isEmbeddedSliceOfOrder_top_iff.1 (IsEmbeddedSliceOfOrder.of_affineSubspace A))

end DifferentialGeometry.Geometry.Comparison.FiniteSoul
