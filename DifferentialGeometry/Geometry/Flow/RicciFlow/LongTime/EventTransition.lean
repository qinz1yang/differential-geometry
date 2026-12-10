module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.FineMarginOfCap
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RoundComponentTransfer

public section

set_option autoImplicit false


open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {x : M}

theorem alt_posOrRound_of_not_fineMarginGood {η₁ η' C1₁ C2₁ C1' C2' m : ℝ}
    (hη : 13000 * η₁ ≤ η') (hη' : η' < 1 / 11) (hC1 : max C1₁ 9 + Real.sqrt C2₁ ≤ C1')
    (hC2 : 1200 * C2₁ ≤ C2') (hm : m ≤ 1 / 20) (hm' : m ≤ 1 / (10 * C1₁ * Real.sqrt C2₁))
    (hbad : ¬ ∃ W' : Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g η' C1' C2' x,
      W'.capTubeHasNeckChart η' ∧ W'.HasMargins m)
    (W : Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g η₁ C1₁ C2₁ x) (hW : W.capTubeHasNeckChart η₁) :
    (∃ wh d sc, W.alternative = Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.positive wh d sc) ∨ ∃ wh R, W.alternative = Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.round wh R := by
  cases hA : W.alternative with
  | neck data =>
    exact absurd (fineMarginGood_of_neck (by linarith [W.eps_pos]) hη'
      (by linarith [Real.sqrt_nonneg C2₁]) (by linarith [W.one_le_comparison_constant]) hm W
      ⟨data, hA⟩) hbad
  | cap data deep =>
    exact absurd (fineMarginGood_of_cap hη hη'
      (by linarith [le_max_left C1₁ 9]) hC2 hm' W hW ⟨data, deep, hA⟩) hbad
  | positive whole data sec => exact Or.inl ⟨whole, data, sec, rfl⟩
  | round whole data => exact Or.inr ⟨whole, data, rfl⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Neck

universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : MetricCutCapEvent P Q a s}
  {p : P.Carrier} {q : Q.Carrier}

theorem htrans_event (hcross : E.RegularCrossing p q)
    (htube : ∀ i, Disjoint (connectedComponent p)
      (Set.range (E.transition.trace.tubes.tube i)))
    {ε C1f C2f m : ℝ} {kk : ℕ} (D : E.BufferedFootprintData p q ε C1f C2f m kk)
    {η₁ C1₁ C2₁ C1 C2 : ℝ} (hε : 0 < ε) (hη₁ : 0 < η₁)
    (hη : 13000 * η₁ ≤ neckModelTolerance (ε / 2))
    (hsmall : η₁ ≤ Geometry.Metric.backgroundJetSmallness DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ⌈ε⁻¹⌉₊) (hC1₁ : 1 ≤ C1₁) (hC2₁ : 1 ≤ C2₁)
    (hC1f : max C1₁ 9 + Real.sqrt C2₁ ≤ C1f) (hC2f : 1200 * C2₁ ≤ C2f) (hm : m ≤ 1 / 20)
    (hm' : m ≤ 1 / (10 * C1₁ * Real.sqrt C2₁)) (h1 : 2 * C1f ≤ C1) (h2 : 1000 * C2f ≤ C2)
    (hnot : ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness E.outputMetric ε C1 C2 q, W.capTubeHasNeckChart ε) :
    ∃ᶠ n in atTop, ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (E.incoming.flow.metric (D.v n))
      η₁ C1₁ C2₁ p, W.capTubeHasNeckChart η₁ := by
  have : neckModelTolerance (ε / 2) < 1 / 11 := by
    have := neckModelTolerance_le (ε / 2)
    linarith [D.ηout_lt]
  have hA := frequently_not_fineMargin D (le_refl (neckModelTolerance (ε / 2))) h1 h2 hnot
  intro hev
  have hev' : ∀ᶠ n in atTop, ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
      (E.incoming.flow.metric (D.v n)) η₁ C1₁ C2₁ p, W.capTubeHasNeckChart η₁ :=
    hev.mono fun n hn => not_not.mp hn
  have hη₁ε : η₁ < ε := by
    have := neckModelTolerance_le (ε / 2)
    linarith
  have hε1 : ε < 1 := by linarith [D.ηout_lt]
  have hC1out : 2 * C1₁ ≤ C1 := by linarith [le_max_left C1₁ 9, Real.sqrt_nonneg C2₁]
  have hC2out : 1000 * C2₁ ≤ C2 := by linarith
  have hposround : ∃ᶠ n in atTop, ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
      (E.incoming.flow.metric (D.v n)) η₁ C1₁ C2₁ p,
      (∃ wh d sc, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.positive wh d sc) ∨ ∃ wh R, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.round wh R := by
    refine (hA.and_eventually hev').mono fun n ⟨hbad, W, hW⟩ => ⟨W, ?_⟩
    exact DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.alt_posOrRound_of_not_fineMarginGood (g := E.incoming.flow.metric (D.v n))
      hη (by linarith) hC1f hC2f hm hm' hbad W hW
  by_cases hR : ∃ᶠ n in atTop, ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
      (E.incoming.flow.metric (D.v n)) η₁ C1₁ C2₁ p, ∃ wh R, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.round wh R
  · obtain ⟨W, hW, -⟩ := E.wholeComponent_round_transfer hcross htube D.v_mem D.v_tendsto
      D.Q_pos hC1₁ hC2₁ hR hη₁ hη₁ε (by linarith [D.ηout_lt]) hsmall hC1out hC2out
    exact hnot ⟨W, hW⟩
  · rw [not_frequently] at hR
    have hP : ∃ᶠ n in atTop, ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
        (E.incoming.flow.metric (D.v n)) η₁ C1₁ C2₁ p,
        ∃ wh d sc, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.positive wh d sc := by
      refine (hposround.and_eventually hR).mono fun n ⟨⟨W, hW⟩, hnR⟩ => ⟨W, ?_⟩
      rcases hW with hpos | hrd
      · exact hpos
      · exact absurd ⟨W, hrd⟩ hnR
    obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_of_frequently_atTop hP
    obtain ⟨W, hW, -⟩ := E.wholeComponent_positive_transfer hcross htube
      (v := fun n => D.v (φ n)) (fun n => D.v_mem (φ n))
      (D.v_tendsto.comp hφ.tendsto_atTop) D.Q_pos hC1₁ hC2₁ (Eventually.of_forall hφP) hε hε1
      hC1out hC2out
    exact hnot ⟨W, hW⟩



end DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
