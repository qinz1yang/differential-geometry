module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

open Function Set
open scoped ContDiff Manifold Topology

namespace Manifold

variable {E E' F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' G}
  {f : M → N} {x : M}

namespace IsImmersionAtOfComplement

noncomputable def localRetraction (h : IsImmersionAtOfComplement F I J ∞ f x) : N → M :=
  fun y => (h.domChart.extend I).symm ((h.equiv.symm ((h.codChart.extend J) y)).1)

theorem contMDiffAt_localRetraction [I.Boundaryless]
    (h : IsImmersionAtOfComplement F I J ∞ f x) :
    ContMDiffAt J I ∞ h.localRetraction (f x) := by
  have hxsrc : x ∈ (h.domChart.extend I).source := by
    simpa only [OpenPartialHomeomorph.extend_source] using h.mem_domChart_source
  have hxtgt : (h.domChart.extend I) x ∈ (h.domChart.extend I).target :=
    (h.domChart.extend I).map_source hxsrc
  have hleft : (h.domChart.extend I).symm ((h.domChart.extend I) x) = x :=
    (h.domChart.extend I).left_inv hxsrc
  have hbase := h.writtenInCharts hxtgt
  have hfx : (h.codChart.extend J) (f x) = h.equiv ((h.domChart.extend I) x, 0) := by
    simpa only [Function.comp_apply, hleft] using hbase
  have hcoord : (h.equiv.symm ((h.codChart.extend J) (f x))).1 =
      (h.domChart.extend I) x := by
    rw [hfx, h.equiv.symm_apply_apply]
  have hcod : ContMDiffAt J 𝓘(ℝ, E') ∞ (h.codChart.extend J) (f x) :=
    h.codChart.contMDiffAt_extend h.codChart_mem_maximalAtlas h.mem_codChart_source
  have hlin : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E) ∞
      (fun z : E' => (h.equiv.symm z).1) ((h.codChart.extend J) (f x)) :=
    ContDiffAt.contMDiffAt
      (ContDiff.contDiffAt (contDiff_fst.comp h.equiv.symm.contDiff))
  have hdom : ContMDiffAt 𝓘(ℝ, E) I ∞ ((h.domChart.extend I).symm)
      (h.equiv.symm ((h.codChart.extend J) (f x))).1 := by
    rw [hcoord]
    refine (contMDiffOn_extend_symm h.domChart_mem_maximalAtlas).contMDiffAt ?_
    rw [← OpenPartialHomeomorph.extend_target']
    exact (OpenPartialHomeomorph.isOpen_extend_target (f := h.domChart) (I := I)).mem_nhds hxtgt
  exact hdom.comp (f x) (hlin.comp (f x) hcod)

theorem localRetraction_comp_eventuallyEq
    (h : IsImmersionAtOfComplement F I J ∞ f x) :
    h.localRetraction ∘ f =ᶠ[𝓝 x] id := by
  filter_upwards [h.domChart.open_source.mem_nhds h.mem_domChart_source] with y hy
  have hysrc : y ∈ (h.domChart.extend I).source := by
    simpa only [OpenPartialHomeomorph.extend_source] using hy
  have hytgt : (h.domChart.extend I) y ∈ (h.domChart.extend I).target :=
    (h.domChart.extend I).map_source hysrc
  have hbase := h.writtenInCharts hytgt
  have hleft : (h.domChart.extend I).symm ((h.domChart.extend I) y) = y :=
    (h.domChart.extend I).left_inv hysrc
  have hfy : (h.codChart.extend J) (f y) = h.equiv ((h.domChart.extend I) y, 0) := by
    simpa only [Function.comp_apply, hleft] using hbase
  change (h.domChart.extend I).symm ((h.equiv.symm ((h.codChart.extend J) (f y))).1) = y
  rw [hfy, h.equiv.symm_apply_apply]
  exact hleft

theorem injective_mfderiv_localRetraction [I.Boundaryless]
    (h : IsImmersionAtOfComplement F I J ∞ f x) :
    Function.Injective (mfderiv I J f x) := by
  let r := h.localRetraction
  have hr : MDifferentiableAt J I r (f x) :=
    (h.contMDiffAt_localRetraction).mdifferentiableAt (by simp)
  have he : MDifferentiableAt I J f x := h.contMDiffAt.mdifferentiableAt (by simp)
  have hcomp : mfderiv I I (r ∘ f) x =
      (mfderiv J I r (f x)).comp (mfderiv I J f x) := mfderiv_comp x hr he
  have hid : mfderiv I I (r ∘ f) x =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
    rw [(h.localRetraction_comp_eventuallyEq).mfderiv_eq]
    exact mfderiv_id
  have hleftInverse : (mfderiv J I r (f x)).comp (mfderiv I J f x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := hcomp.symm.trans hid
  intro v w hvw
  have hv := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => L v) hleftInverse
  have hw := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => L w) hleftInverse
  simp only [ContinuousLinearMap.id_apply] at hv hw
  exact hv.symm.trans ((congrArg _ hvw).trans hw)

theorem finrank_range_mfderiv_localRetraction [I.Boundaryless] [FiniteDimensional ℝ E]
    (h : IsImmersionAtOfComplement F I J ∞ f x) :
    Module.finrank ℝ (LinearMap.range (mfderiv I J f x).toLinearMap) =
      Module.finrank ℝ E := by
  rw [LinearMap.finrank_range_of_inj h.injective_mfderiv_localRetraction]
  rfl

end IsImmersionAtOfComplement

namespace IsImmersionAtOfComplement

variable {E E' F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {f : M → E'} {x : M}

omit [FiniteDimensional ℝ E] in
theorem injective_mvfderiv_localRetraction
    (h : IsImmersionAtOfComplement F I (modelWithCornersSelf ℝ E') ∞ f x) :
    Function.Injective (mvfderiv I f x) := by
  change Function.Injective ((NormedSpace.fromTangentSpace (f x)).toContinuousLinearMap.comp
    (mfderiv I (modelWithCornersSelf ℝ E') f x))
  exact (NormedSpace.fromTangentSpace (f x)).injective.comp h.injective_mfderiv_localRetraction

omit [FiniteDimensional ℝ E] in
theorem finrank_range_mvfderiv_localRetraction
    (h : IsImmersionAtOfComplement F I (modelWithCornersSelf ℝ E') ∞ f x) :
    Module.finrank ℝ (LinearMap.range (mvfderiv I f x).toLinearMap) =
      Module.finrank ℝ E := by
  rw [LinearMap.finrank_range_of_inj h.injective_mvfderiv_localRetraction]
  rfl

end IsImmersionAtOfComplement

theorem IsImmersionAtOfComplement.exists_localRetraction_and_finrank_mfderiv
    [I.Boundaryless] [FiniteDimensional ℝ E]
    (h : IsImmersionAtOfComplement F I J ∞ f x) :
    (∃ r : N → M, ContMDiffAt J I ∞ r (f x) ∧ r ∘ f =ᶠ[𝓝 x] id) ∧
    Function.Injective (mfderiv I J f x) ∧
    Module.finrank ℝ (LinearMap.range (mfderiv I J f x).toLinearMap) = Module.finrank ℝ E :=
  ⟨⟨h.localRetraction, h.contMDiffAt_localRetraction,
    h.localRetraction_comp_eventuallyEq⟩,
    h.injective_mfderiv_localRetraction, h.finrank_range_mfderiv_localRetraction⟩

theorem IsSmoothEmbedding.exists_localRetraction_and_finrank_mfderiv
    {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    {e : M → F} (he : IsSmoothEmbedding I (modelWithCornersSelf ℝ F) ∞ e) (x : M) :
    (∃ r : F → M, ContMDiffAt (modelWithCornersSelf ℝ F) I ∞ r (e x) ∧
      r ∘ e =ᶠ[𝓝 x] id) ∧
    Function.Injective (mfderiv I (modelWithCornersSelf ℝ F) e x) ∧
    Module.finrank ℝ (LinearMap.range (mfderiv I (modelWithCornersSelf ℝ F) e x).toLinearMap) =
      Module.finrank ℝ E := by
  let h := (he.isImmersion.isImmersionAt x).isImmersionAtOfComplement_complement
  exact h.exists_localRetraction_and_finrank_mfderiv

end Manifold

namespace Manifold

variable {E E' H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} {f : M → E'} {x : M}

theorem finrank_orthogonal_range_mvfderiv_of_injective
    (hf : Function.Injective (mvfderiv I f x)) :
    Module.finrank ℝ (LinearMap.range (mvfderiv I f x).toLinearMap)ᗮ =
      Module.finrank ℝ E' - Module.finrank ℝ E := by
  have hsum := (LinearMap.range (mvfderiv I f x).toLinearMap).finrank_add_finrank_orthogonal
  have hrange : Module.finrank ℝ (LinearMap.range (mvfderiv I f x).toLinearMap) =
      Module.finrank ℝ E := by
    rw [LinearMap.finrank_range_of_inj hf]
    rfl
  rw [hrange] at hsum
  omega

end Manifold
