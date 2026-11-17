module

public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Opens
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Neighborhoods

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
variable {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners Real F H'}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
theorem isLocalDiffeomorph_restrict_open
    {f : M → N} (U : Opens M)
    (hf : IsLocalDiffeomorphOn I J ∞ f U) :
    IsLocalDiffeomorph I J ∞ (fun x : U => f x) := by
  intro x
  obtain ⟨Φ, hxΦ, hΦeq⟩ := hf x
  let hU : Nonempty U := ⟨x⟩
  let e : OpenPartialHomeomorph U N :=
    Φ.toOpenPartialHomeomorph.subtypeRestr hU
  let Ψ : PartialDiffeomorph I J U N ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := by
        intro y hy
        have hyΦ : (y : M) ∈ Φ.source := by
          change y ∈ (Φ.toOpenPartialHomeomorph.subtypeRestr hU).source at hy
          rw [OpenPartialHomeomorph.subtypeRestr_source] at hy
          exact hy
        have hΦ :
            ContMDiffAt I J ∞ (Φ : M → N) (y : M) :=
          Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hyΦ)
        have hrest :
            ContMDiffAt I J ∞ (fun z : U => (Φ : M → N) z) y :=
          contMDiffAt_subtype_iff.mpr hΦ
        change ContMDiffWithinAt I J ∞ (fun z : U => (Φ : M → N) z) e.source y
        exact hrest.contMDiffWithinAt
      contMDiffOn_invFun := by
        intro y hy
        have hyΦ : y ∈ Φ.target :=
          Φ.toOpenPartialHomeomorph.subtypeRestr_target_subset hU hy
        have hΦ :
            ContMDiffAt J I ∞ (Φ.symm : N → M) y :=
          Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hyΦ)
        have heq :
            (Φ.symm : N → M) =ᶠ[𝓝 y]
              (fun z => ((e.symm : N → U) z : M)) :=
          Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hy) fun z hz => by
            have h := Φ.toOpenPartialHomeomorph.subtypeRestr_symm_eqOn hU hz
            change (Φ.symm z : M) = ((e.symm z : U) : M)
            exact h
        have hcoe :
            ContMDiffAt J I ∞
              (fun z => ((e.symm : N → U) z : M)) y :=
          hΦ.congr_of_eventuallyEq heq.symm
        have hsub :
            ContMDiffAt J I ∞ (e.symm : N → U) y :=
          codRestr_contMDiffAt
            (V := U) (fun z => ((e.symm : N → U) z).property) hcoe
        exact hsub.contMDiffWithinAt }
  refine ⟨Ψ, ?_, ?_⟩
  · change x ∈ (Φ.toOpenPartialHomeomorph.subtypeRestr hU).source
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact hxΦ
  · intro y hy
    have hyΦ : (y : M) ∈ Φ.source := by
      change y ∈ (Φ.toOpenPartialHomeomorph.subtypeRestr hU).source at hy
      rw [OpenPartialHomeomorph.subtypeRestr_source] at hy
      exact hy
    change f y = e y
    change f y = Φ y
    exact hΦeq hyΦ

omit [IsManifold I ∞ M] in
theorem isLocalDiffeomorph_subtype_val (U : Opens M) :
    IsLocalDiffeomorph I I ∞ (Subtype.val : U → M) :=
  isLocalDiffeomorph_restrict_open U
    ((Diffeomorph.refl I M ∞).isLocalDiffeomorph.isLocalDiffeomorphOn U)

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace Real G]
variable {H'' : Type*} [TopologicalSpace H'']
  {K : ModelWithCorners Real G H''}
variable {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
theorem isLocalDiffeomorph_comp
    {k : WithTop ℕ∞} {f : M → N} {g : N → P}
    (hg : IsLocalDiffeomorph J K k g)
    (hf : IsLocalDiffeomorph I J k f) :
    IsLocalDiffeomorph I K k (g ∘ f) := by
  intro x
  obtain ⟨Φ, hxΦ, hfΦ⟩ := hf x
  obtain ⟨Ψ, hfxΨ, hgΨ⟩ := hg (f x)
  have hΦxΨ : Φ x ∈ Ψ.source := by
    rw [← hfΦ hxΦ]
    exact hfxΨ
  let e : OpenPartialHomeomorph M P :=
    Φ.toOpenPartialHomeomorph.trans Ψ.toOpenPartialHomeomorph
  let Θ : PartialDiffeomorph I K M P k :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := by
        rw [show e.source =
            Φ.source ∩ Φ ⁻¹' Ψ.source by
          exact OpenPartialHomeomorph.trans_source _ _]
        exact Ψ.contMDiffOn_toFun.comp
          (Φ.contMDiffOn_toFun.mono inter_subset_left)
          (fun _ hy => hy.2)
      contMDiffOn_invFun := by
        rw [show e.target =
            Ψ.target ∩ Ψ.symm ⁻¹' Φ.target by
          exact OpenPartialHomeomorph.trans_target _ _]
        exact Φ.contMDiffOn_invFun.comp
          (Ψ.contMDiffOn_invFun.mono inter_subset_left)
          (fun _ hy => hy.2) }
  refine ⟨Θ, ?_, ?_⟩
  · change x ∈ e.source
    rw [show e.source =
        Φ.source ∩ Φ ⁻¹' Ψ.source by
      exact OpenPartialHomeomorph.trans_source _ _]
    exact ⟨hxΦ, hΦxΨ⟩
  · intro y hy
    change y ∈ e.source at hy
    have hy' : y ∈ Φ.source ∩ Φ ⁻¹' Ψ.source := by
      rwa [show e.source =
          Φ.source ∩ Φ ⁻¹' Ψ.source by
        exact OpenPartialHomeomorph.trans_source _ _] at hy
    change g (f y) = e y
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      hfΦ hy'.1, hgΨ hy'.2]
    rfl

end DifferentialGeometry

namespace DifferentialGeometry.Topology.Manifold

open Set Filter Function
open scoped ContDiff

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]

theorem isOpen_image_of_isLocalDiffeomorphAt {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : ∀ x ∈ U, IsLocalDiffeomorphAt I J ∞ f x) : IsOpen (f '' U) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨Φ, hxΦ, hΦ⟩ := hf x hx
  have himg : Φ '' (Φ.source ∩ U) ⊆ f '' U := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz.2, hΦ hz.1⟩
  refine Filter.mem_of_superset ?_ himg
  rw [hΦ hxΦ]
  exact (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (Φ.open_source.inter hU)
    inter_subset_left).mem_nhds ⟨x, ⟨hxΦ, hx⟩, rfl⟩

end DifferentialGeometry.Topology.Manifold
