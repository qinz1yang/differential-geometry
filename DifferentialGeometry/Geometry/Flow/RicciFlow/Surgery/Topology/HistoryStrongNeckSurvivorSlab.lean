module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Locality
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable (H : ObservedHistory.{u}) (first k : Fin (H.eventCount + 1)) (hle : first ≤ k)

private local instance : SigmaCompactSpace (H.backwardSurvivorDomain first k hle) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorDomain first k hle).isOpen)

theorem exists_backwardSurvivor_incomingSlab_flow {s : ℝ}
    (G : (H.stage k).IncomingSlab (H.time k) s)
    (hinit : G.flow.metric (H.time k) = H.initialMetric k) :
    ∃ gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorDomain first k hle),
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ k),
        ∀ τ ∈ Icc (H.time j.castSucc) (H.time j.succ),
          gflow τ = H.backwardSurvivorSlabMetric first k hle j hf hl τ) ∧
      (∀ τ ∈ Ico (H.time k) s,
        gflow τ = (G.flow.metric τ).restrictOpen (H.backwardSurvivorDomain first k hle)) ∧
      IsSolutionOn ({ metric := gflow } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorDomain first k hle)) (Analysis.TimeInterval.RealTimeInterval.closedOpen (H.time first) s
            ((H.time_strictMono.monotone hle).trans_lt G.lt)) := by
  rcases eq_or_lt_of_le hle with he | hlt
  · subst he
    refine ⟨fun τ => (G.flow.metric τ).restrictOpen (H.backwardSurvivorDomain first first hle),
      ?_, fun _ _ => rfl, ?_⟩
    · intro j hf hl
      exact absurd (hl.trans hf) (not_le.mpr j.castSucc_lt_succ)
    · exact DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.isSolutionOn_restrictOpen G.flow
        G.equation _
  obtain ⟨F, hslabs, hstages, hsm, hsol⟩ := H.exists_backwardSurvivor_isSolutionOn first k hlt
  let gR : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorDomain first k hlt.le) :=
    fun τ => (G.flow.metric τ).restrictOpen (H.backwardSurvivorDomain first k hlt.le)
  have ha : H.time first < H.time k := H.time_strictMono hlt
  have hb : H.time k < s := G.lt
  have hR : ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)) ∞
      (fun q : ℝ × H.backwardSurvivorDomain first k hlt.le => (⟨q.2, (gR q.1).inner q.2⟩ :
        TotalSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] ℝ)))
      (Ico (H.time k) s ×ˢ univ) :=
    G.smoothUpTo.restrictOpen_jointContMDiffOn (H.backwardSurvivorDomain first k hlt.le)
  have hpdeL : ∀ τ ∈ Ioo (H.time first) (H.time k), ∀ x : H.backwardSurvivorDomain first k hlt.le,
      ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
      HasDerivAt (fun σ => (F σ).inner x v w) (-2 * ricciTensor (F τ) x v w) τ := by
    intro τ hτ x v w
    have hd := (hsol.equation ⟨τ, hτ⟩ x v w).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
    change HasDerivAt (fun σ => (F σ).inner x v w) (-2 * metricRicciAt (F τ) x (vec2 v w)) τ at hd
    erw [metricRicciAt_apply_eq_ricciTensor (F τ) x v w] at hd
    exact hd
  have hpdeR : ∀ τ ∈ Ioo (H.time k) s, ∀ x : H.backwardSurvivorDomain first k hlt.le,
      ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
      HasDerivAt (fun σ => (gR σ).inner x v w) (-2 * ricciTensor (gR τ) x v w) τ := by
    intro τ hτ x v w
    have hd := (G.equation.equation ⟨τ, hτ⟩ x.val v w).hasDerivAt (Ico_mem_nhds hτ.1 hτ.2)
    change HasDerivAt (fun σ => (G.flow.metric σ).inner x.val v w)
      (-2 * metricRicciAt (G.flow.metric τ) x.val (vec2 v w)) τ at hd
    erw [metricRicciAt_apply_eq_ricciTensor (G.flow.metric τ) x.val v w] at hd
    dsimp only [gR]
    rw [Geometry.Curvature.ricciTensor_restrictOpen]
    simpa only [SmoothRiemannianMetric.restrictOpen_inner, mfderiv_subtype_val_apply] using hd
  have hmatch : F (H.time k) = gR (H.time k) := by
    rw [hstages k hlt.le le_rfl, H.backwardSurvivorInitialMetric_last]
    dsimp only [gR]
    rw [hinit]
  let gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorDomain first k hlt.le) :=
    fun τ => if τ ≤ H.time k then F τ else gR τ
  have hseam : ∀ b' : ℝ, (hb'1 : H.time k < b') → b' < s →
      IsSolutionOn ({ metric := gflow } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorDomain first k hlt.le)) (Analysis.TimeInterval.RealTimeInterval.closed (H.time first) b' (ha.trans hb'1).le) := by
    intro b' hb'1 hb'2
    exact isSolutionOn_ite_of_ricciFlow F gR ha hb'1 hsm
      (hR.mono (prod_mono (Icc_subset_Ico_right hb'2) subset_rfl)) hpdeL
      (fun τ hτ => hpdeR τ ⟨hτ.1, hτ.2.trans hb'2⟩) hmatch
  refine ⟨gflow, ?_, ?_, ?_⟩
  · intro j hf hl τ hτ
    have hτk : τ ≤ H.time k := hτ.2.trans (H.time_strictMono.monotone hl)
    simp only [gflow, ite_eq_left hτk]
    exact hslabs j hf hl τ hτ
  · intro τ hτ
    by_cases hc : τ ≤ H.time k
    · have he : τ = H.time k := le_antisymm hc hτ.1
      subst he
      simp only [gflow, ite_eq_left le_rfl]
      exact hmatch
    · simp only [gflow, ite_eq_right hc]
      rfl
  · apply isSolutionOn_of_local_time_restrictions
      ({ metric := gflow } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (M := H.backwardSurvivorDomain first k hlt.le))
    intro t ht
    obtain ⟨b', htb', hb's⟩ : ∃ b', max t (H.time k) < b' ∧ b' < s :=
      exists_between (max_lt ht.2 hb)
    have ht_lt : t < b' := (le_max_left _ _).trans_lt htb'
    have hk_lt : H.time k < b' := (le_max_right _ _).trans_lt htb'
    have hfirstb' : H.time first < b' := lt_of_le_of_lt ht.1 ht_lt
    refine ⟨Iio b', isOpen_Iio, ht_lt,
      Analysis.TimeInterval.RealTimeInterval.closedOpen (H.time first) b' hfirstb', ?_, ?_, ?_⟩
    · intro τ hτ
      exact ⟨hτ.1.1, hτ.2⟩
    · intro τ hτ
      exact ⟨hτ.1.1, hτ.2⟩
    · exact isSolutionOn_timeRestrict
        (S := ({ metric := gflow } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
          (M := H.backwardSurvivorDomain first k hlt.le)))
        (D' := Analysis.TimeInterval.RealTimeInterval.closedOpen (H.time first) b' hfirstb')
        (hseam b' hk_lt hb's)
        (fun τ hτ => ⟨hτ.1, hτ.2.le⟩) subset_rfl

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
