module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapMargins
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.FineMarginOfNeck

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M} {x : M}

theorem fineMarginGood_of_cap {η η' C1 C2 C1' C2' m : ℝ} (hη : 13000 * η ≤ η')
    (hη' : η' < 1 / 11) (hC1 : C1 + Real.sqrt C2 ≤ C1') (hC2 : 1200 * C2 ≤ C2')
    (hm : m ≤ 1 / (10 * C1 * Real.sqrt C2)) (W : SpatialCanonicalWitness g η C1 C2 x)
    (hW : W.capTubeHasNeckChart η) (hcap : ∃ c d, W.alternative = SpatialCanonicalAlternative.cap c d) :
    ∃ W' : SpatialCanonicalWitness g η' C1' C2' x, W'.capTubeHasNeckChart η' ∧ W'.HasMargins m := by
  obtain ⟨W₁, hW₁, hM₁, -⟩ := exists_hasMargins_of_cap hη hη' W hW hcap hm
  exact ⟨W₁.enlargeConstants hC1 hC2, hW₁.enlarge_constants hC1 hC2, hM₁.enlarge_constants hC1 hC2⟩

theorem fineGood_implies_fineMarginGood {η η' C1 C2 C1' C2' m : ℝ}
    (hη : 13000 * η ≤ η') (hη' : η' < 1 / 11) (hC1 : max C1 9 + Real.sqrt C2 ≤ C1')
    (hC2 : 1200 * C2 ≤ C2') (hm : m ≤ 1 / 20) (hm' : m ≤ 1 / (10 * C1 * Real.sqrt C2))
    (hgood : ∃ W : SpatialCanonicalWitness g η C1 C2 x, W.capTubeHasNeckChart η) :
    (∃ W' : SpatialCanonicalWitness g η' C1' C2' x, W'.capTubeHasNeckChart η' ∧ W'.HasMargins m) ∨
      ∃ W : SpatialCanonicalWitness g η C1 C2 x, W.capTubeHasNeckChart η ∧
        W.domain.carrier = connectedComponent x := by
  obtain ⟨W, hW⟩ := hgood
  have hηpos : 0 < η := W.eps_pos
  have hC2one : 1 ≤ C2 := W.one_le_comparison_constant
  have hsq : 0 ≤ Real.sqrt C2 := Real.sqrt_nonneg _
  have hηle : η ≤ η' := by linarith
  have hC1n : max C1 9 ≤ C1' := by linarith
  have hC1c : C1 + Real.sqrt C2 ≤ C1' := by linarith [le_max_left C1 9]
  have hC2n : C2 ≤ C2' := by linarith
  cases hA : W.alternative with
  | neck data =>
    exact Or.inl (fineMarginGood_of_neck hηle hη' hC1n hC2n hm W ⟨data, hA⟩)
  | cap data deep =>
    exact Or.inl (fineMarginGood_of_cap hη hη' hC1c hC2 hm' W hW ⟨data, deep, hA⟩)
  | positive whole data sec => exact Or.inr ⟨W, hW, whole⟩
  | round whole data => exact Or.inr ⟨W, hW, whole⟩

theorem whole_of_not_fineMarginGood {η η' C1 C2 C1' C2' m : ℝ}
    (hη : 13000 * η ≤ η') (hη' : η' < 1 / 11) (hC1 : max C1 9 + Real.sqrt C2 ≤ C1')
    (hC2 : 1200 * C2 ≤ C2') (hm : m ≤ 1 / 20) (hm' : m ≤ 1 / (10 * C1 * Real.sqrt C2))
    (hbad : ¬ ∃ W' : SpatialCanonicalWitness g η' C1' C2' x,
      W'.capTubeHasNeckChart η' ∧ W'.HasMargins m)
    (W : SpatialCanonicalWitness g η C1 C2 x) (hW : W.capTubeHasNeckChart η) :
    W.domain.carrier = connectedComponent x := by
  cases hA : W.alternative with
  | neck data =>
    exact absurd (fineMarginGood_of_neck (by linarith [W.eps_pos]) hη'
      (by linarith [Real.sqrt_nonneg C2]) (by linarith [W.one_le_comparison_constant]) hm W
      ⟨data, hA⟩) hbad
  | cap data deep =>
    exact absurd (fineMarginGood_of_cap hη hη'
      (by linarith [le_max_left C1 9]) hC2 hm' W hW ⟨data, deep, hA⟩) hbad
  | positive whole data sec => exact whole
  | round whole data => exact whole

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature
open Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Neck

universe u

namespace MetricCutCapEvent

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} {E : MetricCutCapEvent P Q a s}
  {p : P.Carrier} {q : Q.Carrier} {ηfine ηout C1' C2 m : ℝ} {k : ℕ}

theorem frequently_whole_of_not_witness (D : E.BufferedFootprintData p q ηout C1' C2 m k)
    (hle : ηfine ≤ neckModelTolerance (ηout / 2)) {η C1 C2f : ℝ} (hη : 13000 * η ≤ ηfine)
    (hC1 : max C1 9 + Real.sqrt C2f ≤ C1') (hC2 : 1200 * C2f ≤ C2) (hm : m ≤ 1 / 20)
    (hm' : m ≤ 1 / (10 * C1 * Real.sqrt C2f)) {C1out C2out : ℝ} (h1 : 2 * C1' ≤ C1out)
    (h2 : 1000 * C2 ≤ C2out)
    (hnot : ¬ ∃ W : SpatialCanonicalWitness E.outputMetric ηout C1out C2out q,
      W.capTubeHasNeckChart ηout) :
    ∃ᶠ n in atTop, ∀ W : SpatialCanonicalWitness (E.incoming.flow.base.metric (D.v n)) η C1 C2f p,
      W.capTubeHasNeckChart η → W.domain.carrier = connectedComponent p := by
  have hfine : ηfine < 1 / 11 := by
    have := (hle.trans (neckModelTolerance_le _))
    linarith [D.ηout_lt]
  exact (frequently_not_fineMargin D hle h1 h2 hnot).mono fun n hn W hW =>
    whole_of_not_fineMarginGood hη hfine hC1 hC2 hm hm' hn W hW

end MetricCutCapEvent

end DifferentialGeometry.RicciFlow.Surgery.Topology
