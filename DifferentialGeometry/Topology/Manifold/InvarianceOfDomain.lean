module

public import DifferentialGeometry.Topology.InvarianceOfDomainManifold
public import DifferentialGeometry.Topology.Manifold.InteriorChart

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N]

include E

theorem isOpen_range_of_continuous_injOn_open {U : Set M} (hU : IsOpen U)
    {f : U → N} (hf : Continuous f) (hinj : Function.Injective f) :
    IsOpen (range f) := by
  classical
  by_cases hne : U.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    let g : M → N := Function.extend Subtype.val f (fun _ => f ⟨x₀, hx₀⟩)
    have hg (x : U) : g x.1 = f x :=
      Function.Injective.extend_apply Subtype.val_injective f _ x
    have hcont : ContinuousOn g U := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert hf using 1
      ext x
      exact hg x
    have hinj' : InjOn g U := by
      intro x hx y hy hxy
      have hx' : g x = f ⟨x, hx⟩ := hg ⟨x, hx⟩
      have hy' : g y = f ⟨y, hy⟩ := hg ⟨y, hy⟩
      have hfxy : f ⟨x, hx⟩ = f ⟨y, hy⟩ := hx'.symm.trans (hxy.trans hy')
      exact congrArg Subtype.val (hinj (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hfxy)
    have hopen : IsOpen (g '' U) :=
      isOpen_image_of_continuousOn_injOn (E := E) hU hcont hinj'
    have hrange : range f = g '' U := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.1, x.2, hg x⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, (hg ⟨x, hx⟩).symm⟩
    rwa [hrange]
  · have hUe : U = ∅ := not_nonempty_iff_eq_empty.mp hne
    have hrange : range f = ∅ := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact hne ⟨x.1, hUe ▸ x.2⟩
      · intro hy
        exact hy.elim
    rw [hrange]
    exact isOpen_empty

end DifferentialGeometry.Topology

open Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

theorem isOpen_image_of_continuousOn_injOn_of_finrank_eq
    {E F X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] [ChartedSpace E X]
    [TopologicalSpace Y] [ChartedSpace F Y]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {U : Set X} (hU : IsOpen U) {f : X → Y}
    (hf : ContinuousOn f U) (hinj : InjOn f U) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hxU, rfl⟩
  let c : OpenPartialHomeomorph X E := chartAt E x
  let d : OpenPartialHomeomorph Y F := chartAt F (f x)
  have hxc : x ∈ c.source := mem_chart_source E x
  have hxds : f x ∈ d.source := mem_chart_source F (f x)
  let V : Set X := (U ∩ f ⁻¹' d.source) ∩ c.source
  have hV : IsOpen V := (hf.isOpen_inter_preimage hU d.open_source).inter c.open_source
  have hxV : x ∈ V := ⟨⟨hxU, hxds⟩, hxc⟩
  let W : Set E := c.target ∩ c.symm ⁻¹' V
  have hW : IsOpen W := c.isOpen_inter_preimage_symm hV
  have hcxW : c x ∈ W := by
    refine ⟨c.map_source hxc, ?_⟩
    change c.symm (c x) ∈ V
    rw [c.left_inv hxc]
    exact hxV
  let g : E → F := fun z => d (f (c.symm z))
  have hfc : ContinuousOn (fun z => f (c.symm z)) W :=
    hf.comp (c.continuousOn_symm.mono inter_subset_left)
      (fun z hz => hz.2.1.1)
  have hgcont : ContinuousOn g W :=
    d.continuousOn.comp hfc (fun z hz => hz.2.1.2)
  have hginj : InjOn g W := by
    intro z hz z' hz' h
    have h1 : f (c.symm z) = f (c.symm z') :=
      d.injOn hz.2.1.2 hz'.2.1.2 h
    have h2 : c.symm z = c.symm z' :=
      hinj hz.2.1.1 hz'.2.1.1 h1
    exact c.symm.injOn hz.1 hz'.1 h2
  have hopen : IsOpen (g '' W) :=
    invariance_of_domain_isOpen_image_of_finrank_eq hdim hW hgcont hginj
  have hsub : g '' W ⊆ d.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact d.map_source hz.2.1.2
  have hT : IsOpen (d.symm '' (g '' W)) :=
    d.symm.isOpen_image_of_subset_source hopen hsub
  have hpoint : f x ∈ d.symm '' (g '' W) := by
    refine ⟨g (c x), ⟨c x, hcxW, rfl⟩, ?_⟩
    change d.symm (d (f (c.symm (c x)))) = f x
    rw [c.left_inv hxc]
    exact d.left_inv hxds
  refine Filter.mem_of_superset (hT.mem_nhds hpoint) ?_
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  refine ⟨c.symm z, hz.2.1.1, ?_⟩
  exact (d.left_inv hz.2.1.2).symm

theorem isOpen_image_of_continuousOn_injOn_of_finrank_eq_of_isInterior
    {E F H G X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {U : Set X} (hU : IsOpen U) (hUint : U ⊆ I.interior X)
    {f : X → Y} (hf : ContinuousOn f U) (hinj : InjOn f U)
    (hint : ∀ x ∈ U, J.IsInteriorPoint (f x)) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hxU, rfl⟩
  let c := DifferentialGeometry.Manifold.interiorChart I ∞ x
  let d : OpenPartialHomeomorph Y F :=
    (DifferentialGeometry.Manifold.interiorChart J ∞ (f x)).toOpenPartialHomeomorph
  have hxc : x ∈ c.source :=
    (DifferentialGeometry.Manifold.mem_interiorChart_source_iff I ∞ x).mpr (hUint hxU)
  have hxds : f x ∈ d.source :=
    (DifferentialGeometry.Manifold.mem_interiorChart_source_iff J ∞ (f x)).mpr (hint x hxU)
  let V : Set X := (U ∩ f ⁻¹' d.source) ∩ c.source
  have hV : IsOpen V := (hf.isOpen_inter_preimage hU d.open_source).inter c.open_source
  have hxV : x ∈ V := ⟨⟨hxU, hxds⟩, hxc⟩
  let W : Set E := c.target ∩ c.symm ⁻¹' V
  have hW : IsOpen W := c.toOpenPartialHomeomorph.isOpen_inter_preimage_symm hV
  have hcxW : c x ∈ W := by
    refine ⟨c.map_source hxc, ?_⟩
    have hl : c.symm (c x) = x := c.toPartialEquiv.left_inv hxc
    change c.symm (c x) ∈ V
    rw [hl]
    exact hxV
  let g : E → F := fun z => d (f (c.symm z))
  have hfc : ContinuousOn (fun z => f (c.symm z)) W :=
    hf.comp (c.contMDiffOn_invFun.continuousOn.mono inter_subset_left)
      (fun z hz => hz.2.1.1)
  have hgcont : ContinuousOn g W :=
    d.continuousOn.comp hfc (fun z hz => hz.2.1.2)
  have hginj : InjOn g W := by
    intro z hz z' hz' h
    have h1 : f (c.symm z) = f (c.symm z') :=
      d.injOn hz.2.1.2 hz'.2.1.2 h
    have h2 : c.symm z = c.symm z' :=
      hinj hz.2.1.1 hz'.2.1.1 h1
    exact c.toPartialEquiv.symm.injOn hz.1 hz'.1 h2
  have hopen : IsOpen (g '' W) :=
    invariance_of_domain_isOpen_image_of_finrank_eq hdim hW hgcont hginj
  have hsub : g '' W ⊆ d.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact d.map_source hz.2.1.2
  have hT : IsOpen (d.symm '' (g '' W)) :=
    d.symm.isOpen_image_of_subset_source hopen hsub
  have hpoint : f x ∈ d.symm '' (g '' W) := by
    refine ⟨g (c x), ⟨c x, hcxW, rfl⟩, ?_⟩
    have hl : c.symm (c x) = x := c.toPartialEquiv.left_inv hxc
    change d.symm (d (f (c.symm (c x)))) = f x
    rw [hl]
    exact d.left_inv hxds
  refine Filter.mem_of_superset (hT.mem_nhds hpoint) ?_
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  refine ⟨c.symm z, hz.2.1.1, ?_⟩
  exact (d.left_inv hz.2.1.2).symm

theorem isOpen_image_of_injOn {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] (hdim : Module.finrank ℝ E₁ = 3)
    {X M : Type*} [TopologicalSpace X] [ChartedSpace E₁ X]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {U : Set X} (hU : IsOpen U) {f : X → M} (hf : ContinuousOn f U) (hinj : InjOn f U) :
    IsOpen (f '' U) := by
  have hdim' : Module.finrank ℝ E₁ =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simpa using hdim
  exact isOpen_image_of_continuousOn_injOn_of_finrank_eq hdim' hU hf hinj

namespace IsOpenMapOn

theorem image_of_injective_immersion
    {E H F G M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    {f : M → N} {U : Set M}
    (hU : IsOpen U) (hUint : U ⊆ I.interior M)
    (hf : ContMDiffOn I J 1 f U) (hinj : InjOn f U)
    (himm : ∀ x ∈ U, Injective (mfderiv I J f x))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    IsOpen (f '' U) := by
  have hint : ∀ x ∈ U, J.IsInteriorPoint (f x) := by
    intro x hx
    exact ((hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      |>.isInteriorPoint_of_surjective_mfderiv
        ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp (himm x hx))
        (hUint hx)
  exact isOpen_image_of_continuousOn_injOn_of_finrank_eq_of_isInterior (I := I) (J := J)
    hdim hU hUint hf.continuousOn hinj hint

end IsOpenMapOn

end DifferentialGeometry.Topology.Manifold
