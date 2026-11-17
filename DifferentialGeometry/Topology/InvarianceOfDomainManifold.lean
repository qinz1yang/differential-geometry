/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import DifferentialGeometry.Topology.FixedPoint.Brouwer

@[expose] public section

open Set
open scoped Topology

namespace DifferentialGeometry.Topology

theorem invariance_of_domain_isOpen_image {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) {f : E → E} (hf : ContinuousOn f U)
    (hinj : Set.InjOn f U) : IsOpen (f '' U) :=
  invariance_of_domain_open_map f U hU hf hinj

theorem invariance_of_domain_isOpen_image_of_finrank_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContinuousOn f U)
    (hinj : Set.InjOn f U) : IsOpen (f '' U) := by
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] H := ContinuousLinearEquiv.ofFinrankEq (by simp [H])
  let d : F ≃L[ℝ] H := ContinuousLinearEquiv.ofFinrankEq (by simpa [H] using hdim.symm)
  let V := e.symm ⁻¹' U
  let g : H → H := d ∘ f ∘ e.symm
  have hV : IsOpen V := hU.preimage e.symm.continuous
  have hg : ContinuousOn g V := d.continuous.comp_continuousOn
    (hf.comp e.symm.continuous.continuousOn (fun _ hx => hx))
  have hinjg : InjOn g V := by
    intro x hx y hy hxy
    exact e.symm.injective (hinj hx hy (d.injective hxy))
  have hopen := invariance_of_domain_isOpen_image hV hg hinjg
  have himage : g '' V = d '' (f '' U) := by
    change (d ∘ f ∘ e.symm) '' (e.symm ⁻¹' U) = _
    rw [image_comp, image_comp, e.symm.surjective.image_preimage]
  rw [himage] at hopen
  have hpre := hopen.preimage d.continuous
  simpa only [d.injective.preimage_image] using hpre

theorem hasInvarianceOfDomain_of_continuousLinearEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [HasInvarianceOfDomain E] (L : E ≃L[ℝ] F) : HasInvarianceOfDomain F := by
  refine ⟨fun {x s f} hCont hs hsub => ?_⟩
  let g : PartialEquiv E E :=
    { toFun := fun z => L.symm (f (L z))
      invFun := fun z => L.symm (f.symm (L z))
      source := L ⁻¹' f.source
      target := L ⁻¹' f.target
      map_source' := fun z hz => by simpa using f.map_source hz
      map_target' := fun z hz => by simpa using f.map_target hz
      left_inv' := fun z hz => by simp [f.left_inv hz]
      right_inv' := fun z hz => by simp [f.right_inv hz] }
  have hgc : ContinuousOn g g.source := by
    have h1 : ContinuousOn (fun z : E => f (L z)) (L ⁻¹' f.source) :=
      hCont.comp L.continuous.continuousOn (fun z hz => hz)
    exact L.symm.continuous.comp_continuousOn h1
  have hs' : L.symm '' s ∈ nhds (L.symm x) :=
    L.symm.toHomeomorph.isOpenMap.image_mem_nhds hs
  have hsub' : L.symm '' s ⊆ g.source := by
    rintro _ ⟨y, hy, rfl⟩
    change L (L.symm y) ∈ f.source
    simpa using hsub hy
  have h := HasInvarianceOfDomain.invariance_of_domain hgc hs' hsub'
  have himg : g '' (L.symm '' s) = L.symm '' (f '' s) := by
    ext z
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨f y, ⟨y, hy, rfl⟩, by simp [g]⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨L.symm y, ⟨y, hy, rfl⟩, by simp [g]⟩
  have hgx : g (L.symm x) = L.symm (f x) := by simp [g]
  rw [himg, hgx] at h
  have h2 := L.toHomeomorph.isOpenMap.image_mem_nhds h
  have h3 : L '' (L.symm '' (f '' s)) = f '' s := by
    ext w
    simp
  have h4 : L (L.symm (f x)) = f x := by simp
  simpa [h3, h4] using h2

theorem hasInvarianceOfDomain_of_continuousLinearEquiv_symm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [HasInvarianceOfDomain F] (L : E ≃L[ℝ] F) : HasInvarianceOfDomain E :=
  hasInvarianceOfDomain_of_continuousLinearEquiv L.symm

theorem isOpen_image_interior_of_injective_continuous {E F H M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace F N]
    [HasInvarianceOfDomain E] (I : ModelWithCorners ℝ E H)
    (hE : Module.finrank ℝ E = Module.finrank ℝ F) {e : M → N}
    (he : Continuous e) (hinj : Function.Injective e) :
    IsOpen (e '' I.interior M) := by
  let L : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq hE
  let hF : HasInvarianceOfDomain F := hasInvarianceOfDomain_of_continuousLinearEquiv L
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  let φ := chartAt H x
  have hxφ : x ∈ φ.source := mem_chart_source H x
  have hy₀ : I (φ x) ∈ interior (range I) :=
    (isInteriorPoint_iff_any_chart I hxφ).mp hx
  let U₀ : Set E := interior (range I) ∩ I.symm ⁻¹' φ.target
  have hU₀ : IsOpen U₀ :=
    isOpen_interior.inter (φ.open_target.preimage I.continuous_symm)
  have hy₀U : I (φ x) ∈ U₀ := ⟨hy₀, by simpa using φ.map_source hxφ⟩
  let U : Set F := L.symm ⁻¹' U₀
  have hU : IsOpen U := hU₀.preimage L.symm.continuous
  let ρ : E → M := fun z => φ.symm (I.symm z)
  have hρc : ContinuousOn ρ U₀ := by
    refine φ.continuousOn_symm.comp I.continuous_symm.continuousOn ?_
    intro z hz
    exact hz.2
  have hρi : InjOn ρ U₀ := by
    intro z hz z' hz' h
    have h1 : I (φ (ρ z)) = z := by
      have : φ (ρ z) = I.symm z := φ.right_inv hz.2
      rw [this]
      exact I.right_inv (interior_subset hz.1)
    have h2 : I (φ (ρ z')) = z' := by
      have : φ (ρ z') = I.symm z' := φ.right_inv hz'.2
      rw [this]
      exact I.right_inv (interior_subset hz'.1)
    rw [← h1, ← h2, h]
  let f : U → N := fun z => e (ρ (L.symm z.1))
  have hfc : Continuous f := by
    refine he.comp ?_
    have : ContinuousOn (fun z : F => ρ (L.symm z)) U :=
      hρc.comp L.symm.continuous.continuousOn (fun z hz => hz)
    exact this.comp_continuous continuous_subtype_val (fun z => z.2)
  have hfi : Function.Injective f := by
    intro z z' h
    have := hρi (show L.symm z.1 ∈ U₀ from z.2)
      (show L.symm z'.1 ∈ U₀ from z'.2) (hinj h)
    exact Subtype.ext (L.symm.injective this)
  have hopen : IsOpen (range f) :=
    isOpen_range_of_isOpen_of_continuous_injective
      (modelWithCornersSelf ℝ F) hU f hfc hfi
  have hrange : range f ⊆ e '' (I.interior M) := by
    rintro _ ⟨z, rfl⟩
    refine ⟨ρ (L.symm z.1), ?_, rfl⟩
    have hz : L.symm z.1 ∈ U₀ := z.2
    have hmem : ρ (L.symm z.1) ∈ φ.source := φ.map_target hz.2
    have : I.IsInteriorPoint (ρ (L.symm z.1)) := by
      refine (isInteriorPoint_iff_any_chart I hmem).mpr ?_
      have h1 : φ (ρ (L.symm z.1)) = I.symm (L.symm z.1) := φ.right_inv hz.2
      rw [h1, I.right_inv (interior_subset hz.1)]
      exact hz.1
    exact this
  have hxmem : e x ∈ range f := by
    refine ⟨⟨L (I (φ x)), by simpa [U] using hy₀U⟩, ?_⟩
    change e (ρ (L.symm (L (I (φ x))))) = e x
    simp only [ContinuousLinearEquiv.symm_apply_apply, ρ]
    rw [I.left_inv, φ.left_inv hxφ]
  exact Filter.mem_of_superset (hopen.mem_nhds hxmem) hrange

theorem image_interior_mem_nhds_of_injective_continuous {E F H M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace F N]
    [HasInvarianceOfDomain E] (I : ModelWithCorners ℝ E H)
    (hE : Module.finrank ℝ E = Module.finrank ℝ F) {e : M → N}
    (he : Continuous e) (hinj : Function.Injective e)
    {x : M} (hx : I.IsInteriorPoint x) :
    e '' I.interior M ∈ 𝓝 (e x) :=
  (isOpen_image_interior_of_injective_continuous I hE he hinj).mem_nhds ⟨x, hx, rfl⟩

theorem isOpen_image_interior_of_finrank_three {E H M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [HasInvarianceOfDomain E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (hE : Module.finrank ℝ E = 3) {e : M → N}
    (he : Continuous e) (hinj : Function.Injective e) : IsOpen (e '' (I.interior M)) :=
  isOpen_image_interior_of_injective_continuous
    (F := EuclideanSpace ℝ (Fin 3)) I (by simp [hE]) he hinj

theorem image_interior_mem_nhds_of_finrank_three {E H M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [HasInvarianceOfDomain E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (hE : Module.finrank ℝ E = 3) {e : M → N}
    (he : Continuous e) (hinj : Function.Injective e) {x : M} (hx : I.IsInteriorPoint x) :
    e '' (I.interior M) ∈ 𝓝 (e x) :=
  image_interior_mem_nhds_of_injective_continuous
    (F := EuclideanSpace ℝ (Fin 3)) I (by simp [hE]) he hinj hx

theorem isOpen_image_of_continuousOn_injOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace E M₁]
    [TopologicalSpace M₂] [ChartedSpace E M₂]
    {U : Set M₁} (hU : IsOpen U) {f : M₁ → M₂}
    (hf : ContinuousOn f U) (hinj : Set.InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x, hx, rfl⟩
  let c : OpenPartialHomeomorph M₁ E := chartAt E x
  let W : Set E := c.target ∩ c.symm ⁻¹' U
  have hWopen : IsOpen W := c.isOpen_inter_preimage_symm hU
  let g : W → M₂ := fun z ↦ f (c.symm z.1)
  have hgcont : Continuous g := by
    have hcomp : ContinuousOn (f ∘ c.symm) W :=
      hf.comp (c.continuousOn_symm.mono inter_subset_left) (fun z hz ↦ hz.2)
    exact hcomp.domRestrict
  have hginj : Function.Injective g := by
    intro z w hzw
    apply Subtype.ext
    exact c.symm.injOn z.2.1 w.2.1 (hinj z.2.2 w.2.2 hzw)
  have hopen : IsOpen (range g) :=
    isOpen_range_of_isOpen_of_continuous_injective
      (modelWithCornersSelf ℝ E) hWopen g hgcont hginj
  have hxsource : x ∈ c.source := mem_chart_source E x
  have hcxW : c x ∈ W := by
    refine ⟨c.map_source hxsource, ?_⟩
    change c.symm (c x) ∈ U
    rwa [c.left_inv hxsource]
  have hpoint : f x ∈ range g :=
    ⟨⟨c x, hcxW⟩, congrArg f (c.left_inv hxsource)⟩
  apply Filter.mem_of_superset (hopen.mem_nhds hpoint)
  rintro z ⟨w, rfl⟩
  exact ⟨c.symm w.1, w.2.2, rfl⟩

theorem isOpenMap_of_continuous_injective {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace E M₁]
    [TopologicalSpace M₂] [ChartedSpace E M₂] {f : M₁ → M₂}
    (hf : Continuous f) (hinj : Function.Injective f) : IsOpenMap f := by
  intro U hU
  exact isOpen_image_of_continuousOn_injOn (E := E) hU hf.continuousOn hinj.injOn

theorem surjective_of_continuous_injective {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace E M₁] [CompactSpace M₁] [Nonempty M₁]
    [TopologicalSpace M₂] [ChartedSpace E M₂] [T2Space M₂] [ConnectedSpace M₂]
    {f : M₁ → M₂} (hf : Continuous f) (hinj : Function.Injective f) : Function.Surjective f := by
  have hopen : IsOpen (range f) := by
    rw [← image_univ]
    exact isOpenMap_of_continuous_injective (E := E) hf hinj univ isOpen_univ
  have hclopen : IsClopen (range f) := ⟨(isCompact_range hf).isClosed, hopen⟩
  exact range_eq_univ.mp (hclopen.eq_univ (range_nonempty f))

theorem isOpen_range_of_isOpen_of_continuous_injective_real {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {U : Set E} (hU : IsOpen U) (f : U → M)
    (hf : Continuous f) (hinj : Function.Injective f) : IsOpen (range f) :=
  isOpen_range_of_isOpen_of_continuous_injective I hU f hf hinj

theorem isOpen_range_of_isOpen_of_isEmbedding_real {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {U : Set E} (hU : IsOpen U) (f : U → M)
    (hf : _root_.Topology.IsEmbedding f) : IsOpen (range f) :=
  isOpen_range_of_isOpen_of_continuous_injective_real I hU f hf.continuous hf.injective

theorem isInteriorPoint_iff_any_chart_real {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {x : M} {f : OpenPartialHomeomorph M H} (hf : x ∈ f.source) :
    I.IsInteriorPoint x ↔ I (f x) ∈ interior (range I) :=
  isInteriorPoint_iff_any_chart I hf

theorem isBoundaryPoint_iff_any_chart_real {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {x : M} {f : OpenPartialHomeomorph M H} (hf : x ∈ f.source) :
    I.IsBoundaryPoint x ↔ I (f x) ∈ frontier (range I) :=
  isBoundaryPoint_iff_any_chart I hf

instance hasInvarianceOfDomain_prod_fin1_real :
    HasInvarianceOfDomain ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) :=
  hasInvarianceOfDomain_of_continuousLinearEquiv_symm
    (ContinuousLinearEquiv.ofFinrankEq (F := EuclideanSpace ℝ (Fin 3)) (by simp [Module.finrank_prod]))

end DifferentialGeometry.Topology
