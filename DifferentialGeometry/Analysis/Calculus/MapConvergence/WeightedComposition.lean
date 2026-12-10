module

public import DifferentialGeometry.Analysis.Calculus.MapConvergence.Bilinear
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition
public import Mathlib.Analysis.Normed.Operator.Mul

public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis.Calculus.MapConvergence

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem mapCInfConvergenceOnCompacts_smul_comp [ProperSpace F]
    {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    {f : ℕ → E → F} {g : ℕ → F → G} {a : ℕ → E → ℝ}
    {fInf : E → F} {gInf : F → G} {aInf : E → ℝ}
    (hf : MapCInfConvergenceOnCompacts U f fInf)
    (hg : MapCInfConvergenceOnCompacts V g gInf)
    (ha : MapCInfConvergenceOnCompacts U a aInf)
    (hfC : ∀ n, ContDiffOn ℝ (∞ : WithTop ℕ∞) (f n) U)
    (hfInfC : ContDiffOn ℝ (∞ : WithTop ℕ∞) fInf U)
    (hgC : ∀ n, ContDiffOn ℝ (∞ : WithTop ℕ∞) (g n) V)
    (hgInfC : ContDiffOn ℝ (∞ : WithTop ℕ∞) gInf V)
    (haC : ∀ n, ContDiffOn ℝ (∞ : WithTop ℕ∞) (a n) U)
    (haInfC : ContDiffOn ℝ (∞ : WithTop ℕ∞) aInf U)
    (hmaps : ∀ n x, x ∈ U → f n x ∈ V)
    (hmapsInf : ∀ x, x ∈ U → fInf x ∈ V) :
    MapCInfConvergenceOnCompacts U
      (fun n x => a n x • g n (f n x)) (fun x => aInf x • gInf (fInf x)) := by
  have hgf : MapCInfConvergenceOnCompacts U
      (fun n x => g n (f n x)) (fun x => gInf (fInf x)) :=
    MapCInfConvergenceOnCompacts.comp hU hV hf hg hfC hfInfC hgC hgInfC hmapsInf hmaps
  intro K hK hKU p
  have haK := ha K hK hKU p
  have hgfK := hgf K hK hKU p
  have hle : ((p : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by exact_mod_cast le_top
  have hsmul := MapCPConvergenceOn.bilinear
    (ContinuousLinearMap.lsmul ℝ ℝ) hK haK hgfK
    (fun x hx => (haInfC.contDiffAt (hU.mem_nhds (hKU hx))).of_le hle)
    (fun x hx => (hgInfC.comp hfInfC hmapsInf).contDiffAt
      (hU.mem_nhds (hKU hx)) |>.of_le hle)
    (Filter.Eventually.of_forall fun n x hx =>
      (haC n).contDiffAt (hU.mem_nhds (hKU hx)) |>.of_le hle)
    (Filter.Eventually.of_forall fun n x hx =>
      (hgC n).comp (hfC n) (fun y hy => hmaps n y hy) |>.contDiffAt
        (hU.mem_nhds (hKU hx)) |>.of_le hle)
  simpa only [ContinuousLinearMap.lsmul_apply] using hsmul

end DifferentialGeometry.Analysis.Calculus.MapConvergence
