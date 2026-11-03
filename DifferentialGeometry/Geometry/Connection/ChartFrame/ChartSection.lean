module

public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import DifferentialGeometry.Analysis.Integration.Measure.Chart.Density
public import DifferentialGeometry.Geometry.Bundle.SectionMFDeriv

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

def chartESectionRepr (α : M) (σ : Π x : M, TangentSpace I x) (x : M) : E :=
  (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x (σ x)

omit [FiniteDimensional ℝ E] in
lemma chartE_section_repr_def (α : M) (σ : Π x : M, TangentSpace I x) :
    chartESectionRepr (I := I) α σ =
      fun x : M =>
        (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x (σ x) :=
  rfl

omit [FiniteDimensional ℝ E] in
lemma chartE_section_repr_apply
    (α : M) (σ : Π x : M, TangentSpace I x) (x : M) :
    chartESectionRepr (I := I) α σ x =
      (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x (σ x) := rfl

omit [FiniteDimensional ℝ E] in
lemma chartE_section_repr_eq_trivialization_snd
    (α : M) (σ : Π x : M, TangentSpace I x) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    chartESectionRepr (I := I) α σ x =
      (trivializationAt E (TangentSpace I) α ⟨x, σ x⟩).2 := by
  classical
  unfold chartESectionRepr
  set T : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)) :=
    trivializationAt E (TangentSpace I) α
  rw [T.apply_eq_prod_continuousLinearEquivAt ℝ x hx (σ x)]
  rw [show (x, (T.continuousLinearEquivAt ℝ x hx) (σ x)).2 =
        T.continuousLinearEquivAt ℝ x hx (σ x) from rfl]
  rw [show (T.continuousLinearEquivAt ℝ x hx (σ x) : E) =
          T.continuousLinearMapAt ℝ x (σ x) from
        congrFun (T.coe_continuousLinearEquivAt_eq (R := ℝ) hx) (σ x)]

variable (I) in
omit [FiniteDimensional ℝ E] in
theorem mdifferentiableWithinAt_section_iff_chartE
    (α : M) (σ : Π x : M, TangentSpace I x) {u : Set M} {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    MDiffAt[u] (T% σ) x ↔ MDiffAt[u] (chartESectionRepr (I := I) α σ) x := by
  classical
  have hiff :=
    Bundle.Trivialization.mdifferentiableWithinAt_section_iff (𝕜 := ℝ) I (u := u)
      (e := trivializationAt E (TangentSpace I) α) σ hx
  refine hiff.trans ?_
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine h.congr_of_eventuallyEq (f₁ := chartESectionRepr (I := I) α σ) ?_ ?_
    · filter_upwards
        [mem_nhdsWithin_of_mem_nhds
          ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hx)] with y hy
      exact chartE_section_repr_eq_trivialization_snd (I := I) α σ hy
    · exact chartE_section_repr_eq_trivialization_snd (I := I) α σ hx
  · refine h.congr_of_eventuallyEq
        (f₁ := fun y => (trivializationAt E (TangentSpace I) α ⟨y, σ y⟩).2) ?_ ?_
    · filter_upwards
        [mem_nhdsWithin_of_mem_nhds
          ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hx)] with y hy
      exact (chartE_section_repr_eq_trivialization_snd (I := I) α σ hy).symm
    · exact (chartE_section_repr_eq_trivialization_snd (I := I) α σ hx).symm

variable (I) in
omit [FiniteDimensional ℝ E] in
theorem mdifferentiableAt_section_iff_chartE
    (α : M) (σ : Π x : M, TangentSpace I x) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    MDiffAt (T% σ) x ↔ MDiffAt (chartESectionRepr (I := I) α σ) x := by
  classical
  rw [← mdifferentiableWithinAt_univ, ← mdifferentiableWithinAt_univ]
  exact mdifferentiableWithinAt_section_iff_chartE I α σ hx

omit [FiniteDimensional ℝ E] in
private lemma mdifferentiableAt_iff_pullback_of_mem_source
    (α : M) (f : M → E) {x : M} (hx : x ∈ (chartAt H α).source) :
    MDiffAt f x ↔
      MDiffAt[range I] (f ∘ (extChartAt I α).symm) (extChartAt I α x) :=
  mdifferentiableAt_iff_source_of_mem_source (x := α) (x' := x) hx

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma mdifferentiableWithinAt_range_iff_differentiableAt_of_interior
    {α : M} {f : E → E} {y : E}
    (hy_int : y ∈ interior ((extChartAt I α).target : Set E)) :
    MDifferentiableWithinAt 𝓘(ℝ, E) 𝓘(ℝ, E) f (range I) y ↔ DifferentiableAt ℝ f y := by
  classical
  have htgt : (extChartAt I α).target ⊆ range I := extChartAt_target_subset_range α
  have hint_open : IsOpen (interior ((extChartAt I α).target : Set E)) := isOpen_interior
  have hrange_nhds : range I ∈ 𝓝 y :=
    Filter.mem_of_superset (hint_open.mem_nhds hy_int)
      (interior_subset.trans htgt)
  rw [mdifferentiableWithinAt_iff_differentiableWithinAt]
  exact ⟨fun h => h.differentiableAt hrange_nhds, fun h => h.differentiableWithinAt⟩

variable (I) in
omit [FiniteDimensional ℝ E] in
theorem mdifferentiableAt_section_iff_chartE_fderiv
    (α : M) (σ : Π x : M, TangentSpace I x) {x : M}
    (hx_source : x ∈ (chartAt H α).source)
    (hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (hx_int : extChartAt I α x ∈ interior ((extChartAt I α).target : Set E)) :
    MDiffAt (T% σ) x ↔
      DifferentiableAt ℝ
        (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm)
        (extChartAt I α x) := by
  classical
  rw [mdifferentiableAt_section_iff_chartE I α σ hx_base]
  rw [mdifferentiableAt_iff_pullback_of_mem_source α
      (chartESectionRepr (I := I) α σ) hx_source]
  exact mdifferentiableWithinAt_range_iff_differentiableAt_of_interior (α := α) hx_int

variable (I) in
omit [FiniteDimensional ℝ E] in
theorem contMDiffWithinAt_section_iff_chartE
    {k : ℕ∞} (α : M) (σ : Π x : M, TangentSpace I x) {u : Set M} {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    ContMDiffWithinAt I (I.prod 𝓘(ℝ, E)) k (T% σ) u x ↔
      ContMDiffWithinAt I 𝓘(ℝ, E) k (chartESectionRepr (I := I) α σ) u x := by
  classical
  have hiff :=
    Bundle.Trivialization.contMDiffWithinAt_section (𝕜 := ℝ) (IB := I)
      (n := (k : WithTop ℕ∞)) (s := σ) (a := u)
      (e := trivializationAt E (TangentSpace I) α) hx
  refine hiff.trans ?_
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine h.congr_of_eventuallyEq (f₁ := chartESectionRepr (I := I) α σ) ?_ ?_
    · filter_upwards
        [mem_nhdsWithin_of_mem_nhds
          ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hx)] with y hy
      exact (chartE_section_repr_eq_trivialization_snd (I := I) α σ hy)
    · exact chartE_section_repr_eq_trivialization_snd (I := I) α σ hx
  · refine h.congr_of_eventuallyEq
        (f₁ := fun y => (trivializationAt E (TangentSpace I) α ⟨y, σ y⟩).2) ?_ ?_
    · filter_upwards
        [mem_nhdsWithin_of_mem_nhds
          ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hx)] with y hy
      exact (chartE_section_repr_eq_trivialization_snd (I := I) α σ hy).symm
    · exact (chartE_section_repr_eq_trivialization_snd (I := I) α σ hx).symm

variable (I) in
omit [FiniteDimensional ℝ E] in
theorem contMDiffAt_section_iff_chartE
    {k : ℕ∞} (α : M) (σ : Π x : M, TangentSpace I x) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) k (T% σ) x ↔
      ContMDiffAt I 𝓘(ℝ, E) k (chartESectionRepr (I := I) α σ) x := by
  classical
  rw [← contMDiffWithinAt_univ, ← contMDiffWithinAt_univ]
  exact contMDiffWithinAt_section_iff_chartE I α σ hx

variable (I) in
omit [FiniteDimensional ℝ E] in
theorem mfderiv_section_eq_chartE_fderiv
    (α : M) (σ : Π x : M, TangentSpace I x) {x : M}
    (hx_source : x ∈ (chartAt H α).source)
    (hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (hx_int : extChartAt I α x ∈ interior ((extChartAt I α).target : Set E))
    (hσ : MDiffAt (T% σ) x)
    (v : TangentSpace I x) :
    (mfderiv I 𝓘(ℝ, E) (chartESectionRepr (I := I) α σ) x) v =
      fderiv ℝ (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm)
        (extChartAt I α x)
        ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x v) := by
  classical
  have hgen := Bundle.Trivialization.mfderiv_section_eq_fderiv (I := I)
    (e := trivializationAt E (TangentSpace I) α) (sigma := σ)
    hx_source hx_base hx_int hσ v
  have hrepr : (fun y : M =>
      ((trivializationAt E (TangentSpace I) α)
        (TotalSpace.mk' E y (σ y))).2) =ᶠ[𝓝 x] chartESectionRepr (I := I) α σ := by
    filter_upwards [(trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hx_base]
      with y hy
    exact (chartE_section_repr_eq_trivialization_snd (I := I) α σ hy).symm
  rw [hrepr.mfderiv_eq] at hgen
  have hsrc_extChart : x ∈ (extChartAt I α).source := by
    rw [extChartAt_source]
    exact hx_source
  have hx_chart : (extChartAt I α).symm (extChartAt I α x) ∈ (chartAt H α).source := by
    rw [(extChartAt I α).left_inv hsrc_extChart]
    exact hx_source
  have hsrc_symm : (extChartAt I α).symm ⁻¹' (chartAt H α).source ∈
      𝓝 (extChartAt I α x) :=
    (continuousAt_extChartAt_symm' (I := I) (by simpa using hsrc_extChart)).preimage_mem_nhds
      ((chartAt H α).open_source.mem_nhds hx_chart)
  have hcomp : ((fun y : M =>
      ((trivializationAt E (TangentSpace I) α)
        (TotalSpace.mk' E y (σ y))).2) ∘ (extChartAt I α).symm) =ᶠ[𝓝 (extChartAt I α x)]
      (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm) := by
    filter_upwards [hsrc_symm] with y hy
    have hbase : (extChartAt I α).symm y ∈
        (trivializationAt E (TangentSpace I) α).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hy
    exact (chartE_section_repr_eq_trivialization_snd (I := I) α σ hbase).symm
  rw [hcomp.fderiv_eq] at hgen
  have hx_repr : ((trivializationAt E (TangentSpace I) α)
      (TotalSpace.mk' E x (σ x))).2 = chartESectionRepr (I := I) α σ x :=
    hrepr.self_of_nhds
  have hgen' : (mfderiv I 𝓘(ℝ, E) (chartESectionRepr (I := I) α σ) x) v =
      fderiv ℝ (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm)
        (extChartAt I α x)
        ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x v) := by
    rw [hx_repr] at hgen
    change (mfderiv I 𝓘(ℝ, E) (chartESectionRepr (I := I) α σ) x) v =
      fderiv ℝ (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm)
        (extChartAt I α x)
        ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x v) at hgen
    exact hgen
  exact hgen'

variable (I) in
omit [FiniteDimensional ℝ E] in
theorem contDiffOn_chartE_pullback_of_contMDiff_section
    {k : ℕ∞} (α : M) (σ : Π x : M, TangentSpace I x)
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, E)) k (T% σ)) :
    ContDiffOn ℝ k
      (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm)
      ((extChartAt I α) ''
        ((chartAt H α).source ∩ (trivializationAt E (TangentSpace I) α).baseSet) ∩
        (extChartAt I α).target) := by
  classical
  intro y hy
  obtain ⟨⟨x, ⟨hx_source, hx_base⟩, hx_eq⟩, hy_target⟩ := hy
  subst hx_eq
  set fE := chartESectionRepr (I := I) α σ
  set φ := extChartAt I α
  have hfE_at : ContMDiffAt I 𝓘(ℝ, E) k fE x :=
    (contMDiffAt_section_iff_chartE I α σ hx_base).mp (hσ x)
  have hxφ_source : x ∈ φ.source := by rw [extChartAt_source]; exact hx_source
  have hxφ_target : φ x ∈ φ.target := φ.map_source hxφ_source
  have hxφ_inv : φ.symm (φ x) = x := φ.left_inv hxφ_source
  have hsymm_at : ContMDiffWithinAt 𝓘(ℝ, E) I (k : WithTop ℕ∞) φ.symm φ.target (φ x) := by
    have hsymm_on_inf : ContMDiffOn 𝓘(ℝ, E) I (∞ : WithTop ℕ∞) φ.symm φ.target :=
      contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := α)
    have hsymm_on : ContMDiffOn 𝓘(ℝ, E) I (k : WithTop ℕ∞) φ.symm φ.target :=
      hsymm_on_inf.of_le (by exact_mod_cast le_top)
    exact hsymm_on (φ x) hxφ_target
  have hcomp_at : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, E) k (fE ∘ φ.symm) φ.target (φ x) := by
    have hfE_at' : ContMDiffAt I 𝓘(ℝ, E) k fE (φ.symm (φ x)) := by
      rw [hxφ_inv]; exact hfE_at
    exact hfE_at'.comp_contMDiffWithinAt (φ x) hsymm_at
  rw [contMDiffWithinAt_iff_contDiffWithinAt] at hcomp_at
  refine hcomp_at.mono ?_
  exact inter_subset_right

variable (I) in
abbrev trivToE (α x : M) : TangentSpace I x →L[ℝ] E :=
  (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x

variable (I) in
abbrev trivFromE (α x : M) : E →L[ℝ] TangentSpace I x :=
  (trivializationAt E (TangentSpace I) α).symmL ℝ x

variable (I) in
omit [FiniteDimensional ℝ E] in
lemma trivFromE_trivToE
    (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (v : TangentSpace I x) :
    trivFromE (I := I) α x (trivToE (I := I) α x v) = v :=
  (trivializationAt E (TangentSpace I) α).symmL_continuousLinearMapAt (R := ℝ) hx v

variable (I) in
omit [FiniteDimensional ℝ E] in
lemma trivToE_trivFromE
    (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (w : E) :
    trivToE (I := I) α x (trivFromE (I := I) α x w) = w :=
  (trivializationAt E (TangentSpace I) α).continuousLinearMapAt_symmL (R := ℝ) hx w

omit [FiniteDimensional ℝ E] in
@[simp] lemma chartE_section_repr_eq_trivToE
    (α : M) (σ : Π x : M, TangentSpace I x) (x : M) :
    chartESectionRepr (I := I) α σ x = trivToE (I := I) α x (σ x) := rfl

omit [FiniteDimensional ℝ E] in
lemma chartE_section_repr_add
    (α : M) (σ τ : Π x : M, TangentSpace I x) (x : M) :
    chartESectionRepr (I := I) α (σ + τ) x =
      chartESectionRepr (I := I) α σ x + chartESectionRepr (I := I) α τ x := by
  classical
  unfold chartESectionRepr
  rw [Pi.add_apply, map_add]

omit [FiniteDimensional ℝ E] in
lemma chartE_section_repr_smul
    (α : M) (c : ℝ) (σ : Π x : M, TangentSpace I x) (x : M) :
    chartESectionRepr (I := I) α (c • σ) x = c • chartESectionRepr (I := I) α σ x := by
  classical
  unfold chartESectionRepr
  rw [Pi.smul_apply, map_smul]

omit [FiniteDimensional ℝ E] in
lemma chartE_section_repr_smul_function
    (α : M) (f : M → ℝ) (σ : Π x : M, TangentSpace I x) (x : M) :
    chartESectionRepr (I := I) α (fun y => f y • σ y) x =
      f x • chartESectionRepr (I := I) α σ x := by
  classical
  unfold chartESectionRepr
  rw [map_smul]

omit [FiniteDimensional ℝ E] in
lemma chartE_section_repr_zero (α : M) (x : M) :
    chartESectionRepr (I := I) α (fun _ => (0 : TangentSpace I _)) x = 0 := by
  classical
  unfold chartESectionRepr
  rw [map_zero]

variable (I) in
omit [FiniteDimensional ℝ E] in
theorem contMDiffOn_trivFromE_comp
    {α : M} {W : Set (ℝ × E)} {g : ℝ → E → E}
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) W) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M =>
        (TotalSpace.mk' E q.2 ((trivFromE (I := I) α q.2) (g q.1 (extChartAt I α q.2))) :
          TangentBundle I M))
      {q : ℝ × M | q.2 ∈ (chartAt H α).source ∧ (q.1, extChartAt I α q.2) ∈ W} := by
  classical
  set S : Set (ℝ × M) :=
    {q : ℝ × M | q.2 ∈ (chartAt H α).source ∧ (q.1, extChartAt I α q.2) ∈ W}
  set e : Trivialization E (π E (TangentSpace I : M → Type _)) :=
    trivializationAt E (TangentSpace I) α
  set Y : ℝ → ∀ x : M, TangentSpace I x :=
    fun t x => (trivFromE (I := I) α x) (g t (extChartAt I α x))
  have hbase : ∀ q ∈ S, q.2 ∈ e.baseSet := by
    intro q hq
    rw [TangentBundle.trivializationAt_baseSet]
    exact hq.1
  have hmaps : Set.MapsTo
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (Y q.1 q.2) : TangentBundle I M)) S e.source := by
    intro q hq
    rw [Trivialization.mem_source]
    exact hbase q hq
  have hiff := e.contMDiffOn_iff (n := ∞) (IM := 𝓘(ℝ, ℝ).prod I) (IB := I)
    (f := fun q : ℝ × M => (TotalSpace.mk' E q.2 (Y q.1 q.2) : TangentBundle I M)) hmaps
  have hgextM :
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (Function.uncurry g) W := by
    rw [← contMDiffOn_iff_contDiffOn, ← chartedSpaceSelf_prod, modelWithCornersSelf_prod] at hg
    exact hg
  have hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (q.1, extChartAt I α q.2)) S := by
    refine ContMDiffOn.prodMk contMDiffOn_fst ?_
    refine (contMDiffOn_extChartAt (I := I) (n := ∞) (x := α)).comp contMDiffOn_snd ?_
    intro q hq; exact hq.1
  have hread : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞
      (fun q : ℝ × M => g q.1 (extChartAt I α q.2)) S :=
    hgextM.comp hΦ fun q hq => hq.2
  refine (hiff.mpr ⟨contMDiffOn_snd, ?_⟩)
  refine hread.congr ?_
  intro q hq
  have hq2 : q.2 ∈ e.baseSet := hbase q hq
  change (e (TotalSpace.mk' E q.2 (Y q.1 q.2))).2 = g q.1 (extChartAt I α q.2)
  rw [← chartE_section_repr_eq_trivialization_snd (I := I) α (Y q.1) hq2]
  change trivToE (I := I) α q.2
      ((trivFromE (I := I) α q.2) (g q.1 (extChartAt I α q.2))) = g q.1 (extChartAt I α q.2)
  rw [trivToE_trivFromE (I := I) α hq2]

omit [FiniteDimensional ℝ E] in
theorem mfderiv_eq_fderiv_extChartAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} {α : M} {x : M}
    (hx_source : x ∈ (chartAt H α).source)
    (hx_int : extChartAt I α x ∈ interior ((extChartAt I α).target : Set E))
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, F) f x v =
      fderiv ℝ (f ∘ (extChartAt I α).symm) (extChartAt I α x)
        (Connection.trivToE (I := I) α x v) := by
  classical
  set φ := extChartAt I α
  set g : E → F := f ∘ φ.symm
  have hf_eqOn : ∀ y, y ∈ φ.source → f y = g (φ y) := by
    intro y hy
    change f y = f (φ.symm (φ y))
    rw [φ.left_inv hy]
  have hsrc_extChart : x ∈ φ.source := by
    rw [extChartAt_source]
    exact hx_source
  have hsrc_nhds : φ.source ∈ 𝓝 x := extChartAt_source_mem_nhds' (I := I) hsrc_extChart
  have hev : f =ᶠ[𝓝 x] g ∘ φ := by
    filter_upwards [hsrc_nhds] with y hy
    exact hf_eqOn y hy
  have hmfderiv_eq :
      mfderiv I 𝓘(ℝ, F) f x = mfderiv I 𝓘(ℝ, F) (g ∘ φ) x :=
    Filter.EventuallyEq.mfderiv_eq hev
  have hφ_mdiff : MDifferentiableAt I 𝓘(ℝ, E) φ x :=
    mdifferentiableAt_extChartAt (I := I) (x := α) hx_source
  have hxφ_target : φ x ∈ φ.target := φ.map_source hsrc_extChart
  have hxφ_inv : φ.symm (φ x) = x := φ.left_inv hsrc_extChart
  have hsymm_within :
      MDifferentiableWithinAt 𝓘(ℝ, E) I φ.symm (range I) (φ x) :=
    mdifferentiableWithinAt_extChartAt_symm (I := I) (x := α) hxφ_target
  have hrange_nhds : range I ∈ 𝓝 (φ x) := by
    have hint_open : IsOpen (interior ((extChartAt I α).target : Set E)) := isOpen_interior
    exact Filter.mem_of_superset
      (Filter.mem_of_superset (hint_open.mem_nhds hx_int) interior_subset)
      (extChartAt_target_subset_range α)
  have hg_within :
      MDifferentiableWithinAt 𝓘(ℝ, E) 𝓘(ℝ, F) g (range I) (φ x) :=
    MDifferentiableAt.comp_mdifferentiableWithinAt_of_eq
      (I' := I) (I'' := 𝓘(ℝ, F)) (g := f) (f := φ.symm)
      (s := range I) (x := φ x) (y := x)
      hf hsymm_within hxφ_inv
  have hg_at : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) g (φ x) :=
    hg_within.mdifferentiableAt hrange_nhds
  have hchain :
      mfderiv I 𝓘(ℝ, F) (g ∘ φ) x =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g (φ x)).comp (mfderiv I 𝓘(ℝ, E) φ x) :=
    mfderiv_comp x hg_at hφ_mdiff
  have hg_diff : DifferentiableAt ℝ g (φ x) :=
    hg_at.differentiableAt
  have hmf_to_fderiv :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g (φ x) = fderiv ℝ g (φ x) :=
    mfderiv_eq_fderiv (𝕜 := ℝ) (E := E) (E' := F) (f := g) (x := φ x)
  have htriv_eq :
      mfderiv I 𝓘(ℝ, E) (extChartAt I α) x =
        (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x :=
    (TangentBundle.continuousLinearMapAt_trivializationAt (𝕜 := ℝ) (I := I)
      (x₀ := α) (x := x) hx_source).symm
  rw [hmfderiv_eq, hchain, hmf_to_fderiv]
  change (fderiv ℝ g (φ x))
        ((mfderiv I 𝓘(ℝ, E) (extChartAt I α) x) v) =
      fderiv ℝ g (φ x)
        ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x v)
  rw [htriv_eq]
  rfl


variable (I) in
omit [FiniteDimensional ℝ E] in
theorem mfderiv_scalar_eq_chart_fderiv
    (α : M) (f : M → ℝ) {x : M}
    (hx_source : x ∈ (chartAt H α).source)
    (hx_int : extChartAt I α x ∈ interior ((extChartAt I α).target : Set E))
    (hf : MDiffAt f x)
    (v : TangentSpace I x) :
    mvfderiv (I := I) f x v =
      fderiv ℝ (f ∘ (extChartAt I α).symm) (extChartAt I α x)
        (trivToE (I := I) α x v) := by
  rw [mvfderiv, ContinuousLinearMap.comp_apply]
  exact mfderiv_eq_fderiv_extChartAt (I := I) hx_source hx_int hf v

end Connection
end Geometry
end DifferentialGeometry
