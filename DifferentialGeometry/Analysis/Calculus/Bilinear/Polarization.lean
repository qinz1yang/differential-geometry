module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.ContinuousOn

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem continuousOn_bilinear_apply_of_symm
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : X → E →L[ℝ] E →L[ℝ] ℝ} {S : Set X} {v w : X → E}
    (hsymm : ∀ x a b, B x a b = B x b a)
    (hv : ContinuousOn (fun x => B x (v x) (v x)) S)
    (hw : ContinuousOn (fun x => B x (w x) (w x)) S)
    (hvw : ContinuousOn (fun x => B x (v x + w x) (v x + w x)) S) :
    ContinuousOn (fun x => B x (v x) (w x)) S := by
  have hcont : ContinuousOn (fun x : X =>
      (B x (v x + w x) (v x + w x) - B x (v x) (v x) - B x (w x) (w x)) / 2) S :=
    ((hvw.sub hv).sub hw).div_const 2
  refine hcont.congr ?_
  intro x hx
  simp only [map_add, add_apply]
  rw [hsymm x (w x) (v x)]
  ring

end DifferentialGeometry.Analysis
