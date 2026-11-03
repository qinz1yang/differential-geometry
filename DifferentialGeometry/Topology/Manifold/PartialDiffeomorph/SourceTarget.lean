module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold Topology Filter
open scoped Manifold ContDiff Topology

namespace PartialDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

noncomputable def sourceTargetDiffeomorph
    (e : PartialDiffeomorph I J M N ∞) :
    Diffeomorph I J (⟨e.source, e.open_source⟩ : TopologicalSpace.Opens M)
      (⟨e.target, e.open_target⟩ : TopologicalSpace.Opens N) ∞ := by
  let s : TopologicalSpace.Opens M := ⟨e.source, e.open_source⟩
  let t : TopologicalSpace.Opens N := ⟨e.target, e.open_target⟩
  change Diffeomorph I J s t ∞
  refine
    { toEquiv := e.toPartialEquiv.toEquiv
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · have hbase : ContMDiff I J ∞ (fun x : s => (e (x : M) : N)) := by
      intro x
      exact (contMDiffAt_subtype_iff (U := s) (f := fun y : M => e y) (x := x)).2
        (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds x.2))
    exact (ContMDiff.subtypeVal_comp_iff t (fun x : s => (⟨e (x : M),
      e.toPartialEquiv.map_source x.2⟩ : t))).mp (by
        simpa only [Function.comp_def] using hbase)
  · have hbase : ContMDiff J I ∞ (fun y : t => (e.symm (y : N) : M)) := by
      intro y
      exact (contMDiffAt_subtype_iff (I := J) (I' := I) (U := t)
        (f := fun z : N => e.symm z) (x := y)).2
        (e.symm.contMDiffOn_toFun.contMDiffAt (e.open_target.mem_nhds y.2))
    exact (ContMDiff.subtypeVal_comp_iff (I := J) (I' := I) s
      (fun y : t => (⟨e.symm (y : N), e.symm.toPartialEquiv.map_source y.2⟩ : s))).mp (by
        simpa only [Function.comp_def] using hbase)

end PartialDiffeomorph
