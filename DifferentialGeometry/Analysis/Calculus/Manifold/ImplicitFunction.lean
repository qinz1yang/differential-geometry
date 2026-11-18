module

public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import DifferentialGeometry.Topology.Manifold.SubmersionOpenMap

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Bundle Manifold Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis

theorem exists_nonneg_gt_near {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] {F T : M → ℝ} {x : M}
    (hF : ContMDiffAt I 𝓘(ℝ, ℝ) 1 F x) (hT : ContMDiffAt I 𝓘(ℝ, ℝ) 1 T x)
    (hs : Surjective (fun v : TangentSpace I x =>
      (mfderiv I 𝓘(ℝ, ℝ) F x v, mfderiv I 𝓘(ℝ, ℝ) T x v)))
    (hF0 : 0 ≤ F x) {O : Set M} (hO : O ∈ 𝓝 x) : ∃ y ∈ O, 0 ≤ F y ∧ T x < T y := by
  obtain ⟨y, hyO, hyF, hyT⟩ :=
    DifferentialGeometry.Topology.exists_ge_and_gt_of_surjective_mfderiv_prod (I := I)
      hF hT hs hO
  exact ⟨y, hyO, hF0.trans hyF, hyT⟩

end DifferentialGeometry.Analysis
