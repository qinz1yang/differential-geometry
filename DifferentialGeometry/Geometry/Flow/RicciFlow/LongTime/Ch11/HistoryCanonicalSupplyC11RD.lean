import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.HistoryCanonicalTransportC11RD
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.CanonicalConstantsC11RD
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.A12OfSuppliesC11S
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffParameterGluing

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem parameter_compat_of_successors_C11RD (p : ℕ → CutoffParameters)
    (hnext : ∀ n : ℕ, ∀ t : ℝ, t ≤ (n : ℝ) →
      (p (n + 1)).delta t = (p n).delta t ∧
      (p (n + 1)).neckRadius t = (p n).neckRadius t ∧
      (p (n + 1)).protectedRadius t = (p n).protectedRadius t) :
    ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc (0 : ℝ) (m : ℝ),
      (p m).delta t = (p n).delta t ∧ (p m).neckRadius t = (p n).neckRadius t ∧
      (p m).protectedRadius t = (p n).protectedRadius t := by
  intro m n hmn t ht
  induction n, hmn using Nat.le_induction with
  | base => exact ⟨rfl, rfl, rfl⟩
  | succ n hmn ih =>
    have htn : t ≤ (n : ℝ) := ht.2.trans (by exact_mod_cast hmn)
    obtain ⟨hd, hr, hp⟩ := hnext n t htn
    exact ⟨ih.1.trans hd.symm, ih.2.1.trans hr.symm, ih.2.2.trans hp.symm⟩

theorem historyCanonicalSupply_of_diagonal_C11RD {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (p : ℕ → CutoffParameters)
    (hcompat : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc (0 : ℝ) (m : ℝ),
      (p m).delta t = (p n).delta t ∧ (p m).neckRadius t = (p n).neckRadius t ∧
      (p m).protectedRadius t = (p n).protectedRadius t) {ε C1 C2 : ℝ}
    (hobs : ∀ (n : ℕ) (t : Icc (0 : ℝ) (F.tower.history n).toHistory.horizon)
      (x : ((F.tower.history n).toHistory.stageAt t).Carrier),
      ((p n).neckRadius t ^ 2)⁻¹ < metricScalarAt
        ((F.tower.history n).toHistory.stageMetric
          ((F.tower.history n).toHistory.activeStage t) t) x →
      ∃ W : SpatialCanonicalWitness
        ((F.tower.history n).toHistory.stageMetric
          ((F.tower.history n).toHistory.activeStage t) t) ε C1 C2 x,
        W.capTubeHasNeckChart ε) :
    HistoryCanonicalSupply_C11S F (CutoffParameters.diagonal p).neckRadius ε C1 C2 := by
  intro n t x hx
  have ht : (t : ℝ) ∈ Icc (0 : ℝ) (n : ℝ) :=
    ⟨t.2.1, t.2.2.trans (F.tower.horizon_eq n).le⟩
  rw [(CutoffParameters.diagonal_eq_on_prefix p hcompat n ht).2.1] at hx
  exact hobs n t x hx

theorem historyCanonicalSupply_of_states_C11RD {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (p : ℕ → CutoffParameters)
    (hcompat : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc (0 : ℝ) (m : ℝ),
      (p m).delta t = (p n).delta t ∧ (p m).neckRadius t = (p n).neckRadius t ∧
      (p m).protectedRadius t = (p n).protectedRadius t)
    (Hs : ℕ → RetainedCoreHistory.{u}) (a : ∀ n, Icc (0 : ℝ) (Hs n).horizon) (E : ℕ → ℝ)
    (hF : ∀ n, F.tower.history n = (Hs n).restrict (a n)) (haE : ∀ n, ((a n : ℝ)) < E n)
    {ε C1 C2 : ℝ}
    (hstate : ∀ (n : ℕ) (t : Icc (0 : ℝ) (Hs n).toHistory.horizon), (t : ℝ) < E n →
      ∀ x : ((Hs n).toHistory.stageAt t).Carrier,
        ((p n).neckRadius t ^ 2)⁻¹ < metricScalarAt
          ((Hs n).toHistory.stageMetric ((Hs n).toHistory.activeStage t) t) x →
        ∃ W : SpatialCanonicalWitness
          ((Hs n).toHistory.stageMetric ((Hs n).toHistory.activeStage t) t) ε C1 C2 x,
          W.capTubeHasNeckChart ε) :
    HistoryCanonicalSupply_C11S F (CutoffParameters.diagonal p).neckRadius ε C1 C2 := by
  refine historyCanonicalSupply_of_diagonal_C11RD F p hcompat ?_
  intro n
  have key : ∀ J : RetainedCoreHistory.{u}, J = (Hs n).restrict (a n) →
      ∀ (t : Icc (0 : ℝ) J.toHistory.horizon) (x : (J.toHistory.stageAt t).Carrier),
        ((p n).neckRadius t ^ 2)⁻¹ < metricScalarAt
          (J.toHistory.stageMetric (J.toHistory.activeStage t) t) x →
        ∃ W : SpatialCanonicalWitness
          (J.toHistory.stageMetric (J.toHistory.activeStage t) t) ε C1 C2 x,
          W.capTubeHasNeckChart ε := by
    rintro J rfl
    exact canonical_restrict_C11RD (Hs n) (a n) (p n).neckRadius (E n) (haE n) (hstate n)
  exact key _ (hF n)

theorem historyCanonicalSupply_of_chain_C11RD {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (ps : ℕ → CutoffParameters)
    (H : ℕ → RetainedCoreHistory.{u}) (E Q b : ℕ → ℝ) {ε C1 C2 : ℝ}
    (hE0 : E 0 = 0) (hHE : ∀ n, (H n).horizon = E n)
    (hEnonneg : ∀ n, 0 ≤ E n) (hEB : ∀ n, E n < E (n + 1)) (hbE : ∀ n, b n ≤ E n)
    (hprefix : ∀ n, (H n).toHistory.IsPrefixOf (H (n + 1)).toHistory)
    (hpast : ∀ n (t : ℝ), t ≤ E n →
      (ps (n + 1)).delta t = (ps n).delta t ∧
      (ps (n + 1)).neckRadius t = (ps n).neckRadius t ∧
      (ps (n + 1)).protectedRadius t = (ps n).protectedRadius t)
    (hthr : ∀ n (t : ℝ), E n ≤ t → t < E (n + 1) → Q n ≤ ((ps (n + 1)).neckRadius t ^ 2)⁻¹)
    (closed : ∀ n, ∀ T : Icc (0 : ℝ) (H (n + 1)).horizon, (T : ℝ) < (H (n + 1)).horizon →
      ∀ t : Icc (0 : ℝ) ((H (n + 1)).restrict T).toHistory.horizon, b n ≤ (t : ℝ) →
        ∀ x : (((H (n + 1)).restrict T).toHistory.stageAt t).Carrier,
          Q n < metricScalarAt
            (((H (n + 1)).restrict T).toHistory.stageMetric
              (((H (n + 1)).restrict T).toHistory.activeStage t) t) x →
          ∃ W : SpatialCanonicalWitness
            (((H (n + 1)).restrict T).toHistory.stageMetric
              (((H (n + 1)).restrict T).toHistory.activeStage t) t) ε C1 C2 x,
            W.capTubeHasNeckChart ε)
    (a : ∀ n, Icc (0 : ℝ) (H (n + 1)).horizon) (ha : ∀ n, ((a n : ℝ)) = n)
    (hnE : ∀ n : ℕ, (n : ℝ) < E (n + 1))
    (hF : ∀ n, F.tower.history n = (H (n + 1)).restrict (a n)) :
    HistoryCanonicalSupply_C11S F
      (CutoffParameters.diagonal (fun n => ps (n + 1))).neckRadius ε C1 C2 := by
  have hchain := canonical_chain_C11RD H (fun n => (ps n).neckRadius) E Q b hE0 hHE hEnonneg hEB
    hbE hprefix (fun n t ht => (hpast n t ht).2.1) hthr closed
  refine historyCanonicalSupply_of_states_C11RD F (fun n => ps (n + 1))
    (parameter_compat_of_successors_C11RD _ fun n t ht => hpast (n + 1) t
      (ht.trans (hnE n).le))
    (fun n => H (n + 1)) a (fun n => E (n + 1)) hF (fun n => by rw [ha n]; exact hnE n) ?_
  intro n
  exact hchain (n + 1)

theorem canonicalSupply_of_chain_C11RD {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (ps : ℕ → CutoffParameters)
    (H : ℕ → RetainedCoreHistory.{u}) (E Q b : ℕ → ℝ) {ε C1 C2 : ℝ}
    (hE0 : E 0 = 0) (hHE : ∀ n, (H n).horizon = E n)
    (hEnonneg : ∀ n, 0 ≤ E n) (hEB : ∀ n, E n < E (n + 1)) (hbE : ∀ n, b n ≤ E n)
    (hprefix : ∀ n, (H n).toHistory.IsPrefixOf (H (n + 1)).toHistory)
    (hpast : ∀ n (t : ℝ), t ≤ E n →
      (ps (n + 1)).delta t = (ps n).delta t ∧
      (ps (n + 1)).neckRadius t = (ps n).neckRadius t ∧
      (ps (n + 1)).protectedRadius t = (ps n).protectedRadius t)
    (hthr : ∀ n (t : ℝ), E n ≤ t → t < E (n + 1) → Q n ≤ ((ps (n + 1)).neckRadius t ^ 2)⁻¹)
    (closed : ∀ n, ∀ T : Icc (0 : ℝ) (H (n + 1)).horizon, (T : ℝ) < (H (n + 1)).horizon →
      ∀ t : Icc (0 : ℝ) ((H (n + 1)).restrict T).toHistory.horizon, b n ≤ (t : ℝ) →
        ∀ x : (((H (n + 1)).restrict T).toHistory.stageAt t).Carrier,
          Q n < metricScalarAt
            (((H (n + 1)).restrict T).toHistory.stageMetric
              (((H (n + 1)).restrict T).toHistory.activeStage t) t) x →
          ∃ W : SpatialCanonicalWitness
            (((H (n + 1)).restrict T).toHistory.stageMetric
              (((H (n + 1)).restrict T).toHistory.activeStage t) t) ε C1 C2 x,
            W.capTubeHasNeckChart ε)
    (a : ∀ n, Icc (0 : ℝ) (H (n + 1)).horizon) (ha : ∀ n, ((a n : ℝ)) = n)
    (hnE : ∀ n : ℕ, (n : ℝ) < E (n + 1))
    (hF : ∀ n, F.tower.history n = (H (n + 1)).restrict (a n)) :
    CanonicalSupply_C11S F (CutoffParameters.diagonal (fun n => ps (n + 1))).neckRadius
      ε C1 C2 :=
  canonicalSupply_of_history_C11S F _ ε C1 C2
    (historyCanonicalSupply_of_chain_C11RD F ps H E Q b hE0 hHE hEnonneg hEB hbE hprefix hpast
      hthr closed a ha hnE hF)

end DifferentialGeometry.RicciFlow.LongTime
