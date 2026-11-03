module

public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

@[expose] public section

noncomputable section

open Bundle Manifold Set

open scoped Manifold Topology ContDiff

namespace Bundle.Trivialization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommMonoid (V x)] [∀ x, Module ℝ (V x)]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]

theorem differentiableAt_section_iff_chart
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    (sigma : (x : M) → V x) {α x : M}
    (hx_source : x ∈ (chartAt H α).source)
    (hx_base : x ∈ e.baseSet)
    (hx_int : extChartAt I α x ∈ interior ((extChartAt I α).target : Set E)) :
    MDifferentiableAt I (I.prod (modelWithCornersSelf ℝ F))
      (fun y : M => TotalSpace.mk' F (E := V) y (sigma y)) x ↔
    DifferentiableAt ℝ
      ((fun y : M => (e (TotalSpace.mk' F (E := V) y (sigma y))).2) ∘
        (extChartAt I α).symm)
      (extChartAt I α x) := by
  classical
  let fE : M → F := fun y => (e (TotalSpace.mk' F (E := V) y (sigma y))).2
  let φ := extChartAt I α
  let y₀ : E := φ x
  let gE : E → F := fE ∘ φ.symm
  have hsrc_extChart : x ∈ φ.source := by
    rw [extChartAt_source]
    exact hx_source
  have hsrc_nhds : φ.source ∈ 𝓝 x := extChartAt_source_mem_nhds' (I := I) hsrc_extChart
  have hfE_eqOn : ∀ y, y ∈ φ.source → fE y = gE (φ y) := by
    intro y hy
    change fE y = fE (φ.symm (φ y))
    rw [φ.left_inv hy]
  have hφ_mdiff : MDifferentiableAt I 𝓘(ℝ, E) φ x :=
    mdifferentiableAt_extChartAt (I := I) (x := α) hx_source
  constructor
  · intro hσ
    have hrepr : MDifferentiableAt I 𝓘(ℝ, F) fE x :=
      (e.mdifferentiableAt_section_iff (IB := I) sigma hx_base).mp hσ
    have hpb := mdifferentiableAt_iff_source_of_mem_source (I := I)
      (E' := F) (I' := 𝓘(ℝ, F)) (x := α) (f := fE) hx_source
    have hwithin : MDifferentiableWithinAt 𝓘(ℝ, E) 𝓘(ℝ, F) gE (range I) y₀ :=
      hpb.mp hrepr
    have htgt_subset : (extChartAt I α).target ⊆ range I :=
      extChartAt_target_subset_range α
    have hint_open : IsOpen (interior ((extChartAt I α).target : Set E)) := isOpen_interior
    have hrange_nhds : range I ∈ 𝓝 y₀ :=
      Filter.mem_of_superset (hint_open.mem_nhds hx_int) (interior_subset.trans htgt_subset)
    rw [mdifferentiableWithinAt_iff_differentiableWithinAt] at hwithin
    exact hwithin.differentiableAt hrange_nhds
  · intro hgE_diff
    have hgE_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) gE y₀ :=
      hgE_diff.mdifferentiableAt
    have hcomp : MDifferentiableAt I 𝓘(ℝ, F) (gE ∘ φ) x :=
      hgE_mdiff.comp x hφ_mdiff
    have hev : (gE ∘ φ) =ᶠ[𝓝 x] fE := by
      filter_upwards [hsrc_nhds] with y hy
      exact (hfE_eqOn y hy).symm
    have hrepr : MDifferentiableAt I 𝓘(ℝ, F) fE x :=
      hcomp.congr_of_eventuallyEq hev.symm
    exact (e.mdifferentiableAt_section_iff (IB := I) sigma hx_base).mpr hrepr

theorem mfderiv_section_eq_fderiv
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    (sigma : (x : M) → V x) {α x : M}
    (hx_source : x ∈ (chartAt H α).source)
    (hx_base : x ∈ e.baseSet)
    (hx_int : extChartAt I α x ∈ interior ((extChartAt I α).target : Set E))
    (hσ : MDifferentiableAt I (I.prod (modelWithCornersSelf ℝ F))
      (fun y : M => TotalSpace.mk' F (E := V) y (sigma y)) x)
    (v : TangentSpace I x) :
    mfderiv I (modelWithCornersSelf ℝ F)
      (fun y : M => (e (TotalSpace.mk' F (E := V) y (sigma y))).2) x v =
    fderiv ℝ
      ((fun y : M => (e (TotalSpace.mk' F (E := V) y (sigma y))).2) ∘
        (extChartAt I α).symm)
      (extChartAt I α x)
      ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x v) := by
  classical
  let fE : M → F := fun y => (e (TotalSpace.mk' F (E := V) y (sigma y))).2
  let φ := extChartAt I α
  let y₀ : E := φ x
  let gE : E → F := fE ∘ φ.symm
  have hfE_eqOn : ∀ y, y ∈ φ.source → fE y = gE (φ y) := by
    intro y hy
    change fE y = fE (φ.symm (φ y))
    rw [φ.left_inv hy]
  have hsrc_extChart : x ∈ φ.source := by
    rw [extChartAt_source]
    exact hx_source
  have hsrc_nhds : φ.source ∈ 𝓝 x := extChartAt_source_mem_nhds' (I := I) hsrc_extChart
  have hev : fE =ᶠ[𝓝 x] gE ∘ φ := by
    filter_upwards [hsrc_nhds] with y hy
    exact hfE_eqOn y hy
  have hmfderiv_eq :
      mfderiv I 𝓘(ℝ, F) fE x = mfderiv I 𝓘(ℝ, F) (gE ∘ φ) x :=
    Filter.EventuallyEq.mfderiv_eq hev
  have hφ_mdiff : MDifferentiableAt I 𝓘(ℝ, E) φ x :=
    mdifferentiableAt_extChartAt (I := I) (x := α) hx_source
  have hgE_diff : DifferentiableAt ℝ gE y₀ :=
    (differentiableAt_section_iff_chart (I := I) e sigma hx_source hx_base hx_int).mp hσ
  have hgE_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) gE y₀ :=
    hgE_diff.mdifferentiableAt
  have hchain :
      mfderiv I 𝓘(ℝ, F) (gE ∘ φ) x =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) gE (φ x)).comp (mfderiv I 𝓘(ℝ, E) φ x) :=
    mfderiv_comp x hgE_mdiff hφ_mdiff
  have hmf_to_fderiv :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) gE (φ x) = fderiv ℝ gE (φ x) :=
    mfderiv_eq_fderiv (𝕜 := ℝ) (E := E) (E' := F) (f := gE) (x := φ x)
  have htriv_eq :
      mfderiv I 𝓘(ℝ, E) (extChartAt I α) x =
        (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x :=
    (TangentBundle.continuousLinearMapAt_trivializationAt (𝕜 := ℝ) (I := I)
      (x₀ := α) (x := x) hx_source).symm
  rw [hmfderiv_eq, hchain, hmf_to_fderiv]
  change (fderiv ℝ gE (φ x))
        ((mfderiv I 𝓘(ℝ, E) (extChartAt I α) x) v) =
      fderiv ℝ gE y₀
        ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x v)
  rw [htriv_eq]
  rfl

end Bundle.Trivialization
