module

public import Mathlib.Topology.VectorBundle.Basic

@[expose] public section

noncomputable section

open Bundle

namespace Bundle.Trivialization

variable {A B F : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  [FiberBundle F E]

theorem continuousWithinAt_continuousLinearMapAt
    (e : Trivialization F (Bundle.TotalSpace.proj (F := F) (E := E)))
    [e.IsLinear ℝ] {S : Set A} {a0 : A} {f : A → B}
    {v : ∀ a, E (f a)}
    (hf : ContinuousWithinAt f S a0)
    (hv : ContinuousWithinAt (fun a => TotalSpace.mk' F (f a) (v a)) S a0)
    (hbase : f a0 ∈ e.baseSet) :
    ContinuousWithinAt
      (fun a => e.continuousLinearMapAt ℝ (f a) (v a)) S a0 := by
  have hmem : (⟨f a0, v a0⟩ : TotalSpace F E) ∈ e.source := e.mem_source.mpr hbase
  have hcont : ContinuousAt e (⟨f a0, v a0⟩ : TotalSpace F E) :=
    e.continuousOn.continuousAt (e.open_source.mem_nhds hmem)
  have hcomp : ContinuousWithinAt
      (fun a => e (⟨f a, v a⟩ : TotalSpace F E)) S a0 :=
    hcont.tendsto.comp hv
  refine hcomp.snd.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hf.eventually (e.open_baseSet.mem_nhds hbase)] with a ha
    exact e.continuousLinearMapAt_apply_of_mem (R := ℝ) ha (v a)
  · exact e.continuousLinearMapAt_apply_of_mem (R := ℝ) hbase (v a0)

end Bundle.Trivialization
