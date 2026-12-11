module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Separation.Hausdorff
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Topology.Neighborhoods

public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold Topology Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

theorem Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {n : WithTop ℕ∞}
    {f g : M → N} {x : M} (h : f =ᶠ[𝓝 x] g)
    (hg : IsLocalDiffeomorphAt I J n g x) : IsLocalDiffeomorphAt I J n f x := by
  obtain ⟨φ, hx, hφ⟩ := hg
  obtain ⟨W, hWsub, hWopen, hxW⟩ := mem_nhds_iff.mp h
  have hsm : ∀ y ∈ φ.toPartialEquiv.source ∩ W, f y = φ.toPartialEquiv.toFun y :=
    fun y hy => (hWsub hy.2).trans (hφ hy.1)
  refine ⟨{ toFun := f,
            invFun := φ.toPartialEquiv.invFun,
            source := φ.toPartialEquiv.source ∩ W,
            target := φ.toPartialEquiv.toFun '' (φ.toPartialEquiv.source ∩ W),
            map_source' := fun y hy => ⟨y, hy, (hsm y hy).symm⟩,
            map_target' := fun y hy => by
              obtain ⟨z, hz, rfl⟩ := hy
              rw [φ.toPartialEquiv.left_inv' hz.1]
              exact hz,
            left_inv' := fun y hy => by
              rw [hsm y hy]
              exact φ.toPartialEquiv.left_inv' hy.1,
            right_inv' := fun y hy => by
              obtain ⟨z, hz, rfl⟩ := hy
              rw [φ.toPartialEquiv.left_inv' hz.1]
              exact hsm z hz,
            open_source := φ.open_source.inter hWopen,
            open_target := φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
              (φ.open_source.inter hWopen) inter_subset_left,
            contMDiffOn_toFun := (φ.contMDiffOn_toFun.mono inter_subset_left).congr
              (fun y hy => hsm y hy),
            contMDiffOn_invFun := φ.contMDiffOn_invFun.mono
              (by rintro z ⟨w, hw, rfl⟩; exact φ.map_source hw.1) },
    ⟨hx, hxW⟩, fun y hy => rfl⟩

theorem isLocalDiffeomorphAt_invFunOn {E F H H' M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace H' N] [Nonempty M]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    {f : M → N} {W : Set M} (hW : IsOpen W) (hinj : InjOn f W) {x : M} (hx : x ∈ W)
    (hf : IsLocalDiffeomorphAt I J ∞ f x) :
    IsLocalDiffeomorphAt J I ∞ (invFunOn f W) (f x) := by
  obtain ⟨Φ, hxΦ, hEq⟩ := hf
  have hS : IsOpen (Φ.source ∩ W) := Φ.open_source.inter hW
  have hT : IsOpen (Φ '' (Φ.source ∩ W)) :=
    Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hS inter_subset_left
  have hfx : f x = Φ x := hEq hxΦ
  have hmem : f x ∈ Φ '' (Φ.source ∩ W) := ⟨x, ⟨hxΦ, hx⟩, hfx.symm⟩
  refine DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq ?_
    (Φ.symm.isLocalDiffeomorphAt _ _ ∞ (show f x ∈ Φ.target from hfx ▸ Φ.map_source hxΦ))
  filter_upwards [hT.mem_nhds hmem] with y hy
  obtain ⟨a, ⟨ha, haW⟩, rfl⟩ := hy
  have e1 : invFunOn f W (Φ a) = a := by
    rw [← hEq ha]
    exact hinj.leftInvOn_invFunOn haW
  rw [e1]
  exact (Φ.left_inv ha).symm

theorem Topology.Manifold.LocalDiffeomorph.OpenPartialHomeomorph.isLocalDiffeomorphAt_of_contMDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {n : WithTop ℕ∞}
    {e : OpenPartialHomeomorph M N}
    (he : ContMDiffOn I J n e e.source) (he' : ContMDiffOn J I n e.symm e.target)
    {x : M} (hx : x ∈ e.source) : IsLocalDiffeomorphAt I J n e x :=
  ⟨{ toPartialEquiv := e.toPartialEquiv,
     open_source := e.open_source,
     open_target := e.open_target,
     contMDiffOn_toFun := he,
     contMDiffOn_invFun := he' }, hx, fun _ _ => rfl⟩

theorem Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {n : WithTop ℕ∞}
    {f : M → N} {U : Set M}
    (hf : IsLocalDiffeomorphOn I J n f U) (hU : IsOpen U) (hne : U.Nonempty)
    (hinj : Set.InjOn f U) :
    ∃ Φ : PartialDiffeomorph I J M N n,
      Φ.toPartialEquiv.source = U ∧ Φ.toPartialEquiv.target = f '' U ∧ Φ.toFun = f := by
  classical
  let g : N → M := fun y =>
    if h : ∃ x ∈ U, f x = y then Classical.choose h else Classical.choose hne
  have hg_val : ∀ {y : N} (h : ∃ x ∈ U, f x = y), g y = Classical.choose h :=
    fun h => dite_eq_left h
  have hg_mem : ∀ {y : N} (h : ∃ x ∈ U, f x = y), g y ∈ U := fun h =>
    hg_val h ▸ (Classical.choose_spec h).1
  have hg_of : ∀ {y : N} (h : ∃ x ∈ U, f x = y), f (g y) = y := fun h =>
    hg_val h ▸ (Classical.choose_spec h).2
  have hleft : ∀ x ∈ U, g (f x) = x := by
    intro x hx
    have h : ∃ x' ∈ U, f x' = f x := ⟨x, hx, rfl⟩
    exact hinj (hg_mem h) hx (hg_of h)
  refine ⟨{ toFun := f,
             invFun := g,
             source := U,
             target := f '' U,
             map_source' := fun x hx => ⟨x, hx, rfl⟩,
             map_target' := fun y hy => hg_mem hy,
             left_inv' := fun x hx => hleft x hx,
             right_inv' := fun y hy => hg_of hy,
             open_source := hU,
             open_target := ?_,
             contMDiffOn_toFun := hf.contMDiffOn,
             contMDiffOn_invFun := ?_ }, rfl, rfl, rfl⟩
  · refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    obtain ⟨x, hxU, rfl⟩ := hy
    obtain ⟨Φ, hxΦ, hEq⟩ := hf ⟨x, hxU⟩
    have hV : x ∈ U ∩ Φ.source := ⟨hxU, hxΦ⟩
    have himg : f '' (U ∩ Φ.source) = Φ.toFun '' (U ∩ Φ.source) := by
      apply Set.image_congr
      intro w hw
      exact hEq hw.2
    have hnhds : f '' (U ∩ Φ.source) ∈ 𝓝 (f x) := by
      rw [himg]
      exact (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (hU.inter Φ.open_source) inter_subset_right).mem_nhds
        ⟨x, hV, (hEq hxΦ).symm⟩
    exact Filter.mem_of_superset hnhds (by
      rintro z ⟨w, hw, rfl⟩
      exact ⟨w, hw.1, rfl⟩)
  · intro y hy
    obtain ⟨x, hxU, rfl⟩ := hy
    have hloc := hf ⟨x, hxU⟩
    have hcont : ContinuousAt hloc.localInverse (f x) :=
      hloc.contMDiffAt_localInverse.continuousAt
    have hmemU : hloc.localInverse (f x) ∈ U := by
      rw [hloc.localInverse_left_inv hloc.localInverse_mem_target]
      exact hxU
    have hZ : {z : N | hloc.localInverse z ∈ U} ∈ 𝓝 (f x) :=
      hcont.preimage_mem_nhds (hU.mem_nhds hmemU)
    have hZsrc : hloc.localInverse.source ∈ 𝓝 (f x) :=
      hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source
    have heq : g =ᶠ[𝓝 (f x)] hloc.localInverse := by
      filter_upwards [hZ, hZsrc] with z hzU hzsrc
      have hrep : f (hloc.localInverse z) = z := hloc.localInverse_right_inv hzsrc
      have h1 : g z ∈ U := hg_mem ⟨hloc.localInverse z, hzU, hrep⟩
      exact hinj h1 hzU (by rw [hg_of ⟨hloc.localInverse z, hzU, hrep⟩, hrep])
    exact (heq.contMDiffAt_iff.mpr hloc.contMDiffAt_localInverse).contMDiffWithinAt

theorem Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N]
    {n : WithTop ℕ∞} {f : M → N} {K : Set M}
    (hf : IsLocalDiffeomorphOn I J n f K) (hK : IsCompact K)
    (hne : K.Nonempty) (hinj : Set.InjOn f K) :
    ∃ Φ : PartialDiffeomorph I J M N n, K ⊆ Φ.source ∧ Φ.toFun = f := by
  obtain ⟨U, hU, hKU, hUi⟩ := hinj.exists_isOpen_superset hK
    (fun x hx => (hf ⟨x, hx⟩).contMDiffAt.continuousAt) (by
      intro x hx
      obtain ⟨φ, hxφ, hφ⟩ := hf ⟨x, hx⟩
      refine ⟨φ.source, φ.open_source.mem_nhds hxφ, ?_⟩
      intro y hy z hz h
      apply φ.toPartialEquiv.injOn hy hz
      rwa [← hφ hy, ← hφ hz])
  let V : Set M := {x | IsLocalDiffeomorphAt I J n f x}
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨φ, hxφ, hφ⟩ := hx
    exact Filter.mem_of_superset (φ.open_source.mem_nhds hxφ)
      (fun y hy => ⟨φ, hy, hφ⟩)
  have hKV : K ⊆ V := fun x hx => hf ⟨x, hx⟩
  obtain ⟨φ, hsrc, _, hφ⟩ :=
    IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
      (show IsLocalDiffeomorphOn I J n f (U ∩ V) from fun x => x.property.2)
      (hU.inter hV) (hne.mono (subset_inter hKU hKV)) (hUi.mono inter_subset_left)
  exact ⟨φ, hsrc.symm ▸ subset_inter hKU hKV, hφ⟩

theorem isLocalDiffeomorphAt_of_partialDiffeomorph_comp_eq {E E' E'' H H' H'' X M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ E'' H''}
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace M] [ChartedSpace H' M]
    [TopologicalSpace N] [ChartedSpace H'' N]
    (map : M → N) (A : PartialDiffeomorph I J X M ∞)
    (c : PartialDiffeomorph I K X N ∞) {p : X} (hpA : p ∈ A.source) (hpc : p ∈ c.source)
    (heq : ∀ q ∈ A.source ∩ c.source, map (A q) = c q) :
    IsLocalDiffeomorphAt J K ∞ map (A p) := by
  have e : (A.symm.toPartialEquiv : M → X) (A.toPartialEquiv p) = p := A.left_inv hpA
  have h1 : IsLocalDiffeomorphAt J I ∞ A.symm (A p) :=
    A.symm.isLocalDiffeomorphAt _ _ _ (A.map_source hpA)
  have h2 : IsLocalDiffeomorphAt I K ∞ c (A.symm (A p)) := by
    rw [e]
    exact c.isLocalDiffeomorphAt _ _ _ hpc
  refine DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq ?_ (h1.comp _ _ h2)
  have hopen : IsOpen (A.target ∩ A.symm ⁻¹' c.source) :=
    A.toOpenPartialHomeomorph.isOpen_inter_preimage_symm c.open_source
  have hmem : A p ∈ A.target ∩ A.symm ⁻¹' c.source := by
    refine ⟨A.map_source hpA, ?_⟩
    change (A.symm.toPartialEquiv : M → X) (A.toPartialEquiv p) ∈ c.source
    rw [e]
    exact hpc
  filter_upwards [hopen.mem_nhds hmem] with y hy
  have e' : (A.toPartialEquiv : X → M) (A.symm.toPartialEquiv y) = y := A.right_inv hy.1
  have h := heq (A.symm y) ⟨A.map_target hy.1, hy.2⟩
  change map ((A.toPartialEquiv : X → M) (A.symm.toPartialEquiv y)) = _ at h
  rw [e'] at h
  exact h

end DifferentialGeometry
