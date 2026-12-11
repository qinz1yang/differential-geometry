module

public import DifferentialGeometry.Topology.Morse.NormalForm.Manifold
public import DifferentialGeometry.Topology.Morse.Strip.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.LinearAlgebra.QuadraticForm.Signature
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.Pseudo.Pi
import all Mathlib.Topology.Neighborhoods

@[expose] public section

open scoped Topology Manifold ContDiff
open Set Filter
open DifferentialGeometry.Topology.Morse.Attachment.ModelCell (morseNorm morseNormalForm)

namespace DifferentialGeometry.Topology

noncomputable section

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (Fin n → ℝ) H}

structure MorseNormalChart (I : ModelWithCorners ℝ (Fin n → ℝ) H) (f : M → ℝ) (p : M) where
  k : ℕ
  hk : k ≤ n
  hkidx : morseIndex I f p = k
  χ : OpenPartialHomeomorph (Fin n → ℝ) M
  R : ℝ
  R' : ℝ
  r₀ : ℝ
  hr₀ : 0 < r₀
  hr₀R : 4 * r₀ < R
  normalFormRadius_lt_chartBallRadius : R < R'
  hχ0 : χ 0 = p
  hball : Metric.ball 0 R' ⊆ χ.source
  hsrc : ∀ y, morseNorm n y ≤ R → y ∈ χ.source
  hnorm : ∀ y, morseNorm n y ≤ R → f (χ y) = morseNormalForm hk (f p) y
  hχ : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ χ (Metric.ball 0 R')
  hχsymm : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ χ.symm (χ '' Metric.ball 0 R')

section

variable {f : M → ℝ}

theorem morseIndex_le (p : M) : morseIndex I f p ≤ n := by
  have h1 : morseIndex I f p = sigPos (-(hessianAt I f p)) := rfl
  rw [h1]
  have := sigPos_le_finrank (-(hessianAt I f p))
  rwa [Module.finrank_fin_fun] at this

end

theorem exists_morseNormalChart_of_isNondegenerateCriticalPointAt
    [I.Boundaryless] [IsManifold I ∞ M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {p : M}
    (hnd : DifferentialGeometry.Topology.Morse.IsNondegenerateCriticalPointAt I f p)
    {O : Set M} (hO : IsOpen O) (hpO : p ∈ O) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ d : MorseNormalChart I f p, d.R ≤ R₀ ∧ 8 * d.r₀ < d.R ∧
      d.χ '' Metric.ball 0 d.R' ⊆ O := by
  have hk : morseIndex I f p ≤ n := morseIndex_le (I := I) p
  obtain ⟨R, hR, Φ, h0src, -, hΦ0, hsrc, hnorm, -, -, R', hR', hΦ, hΦsymm⟩ :=
    DifferentialGeometry.Topology.Morse.morse_lemma I f hf p (morseIndex I f p) hk
      hnd rfl
  have hnhds : Φ.source ∩ Φ ⁻¹' O ∈ 𝓝 (0 : Fin n → ℝ) := by
    refine inter_mem (Φ.open_source.mem_nhds h0src) ?_
    exact (Φ.continuousAt h0src).preimage_mem_nhds (hO.mem_nhds (hΦ0 ▸ hpO))
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.1 hnhds
  set Rs := min R' ρ with hRsdef
  have hRspos : 0 < Rs := lt_min hR' hρ
  set Rn := min R₀ (min R (Rs / 2)) with hRndef
  have hRnpos : 0 < Rn := lt_min hR₀ (lt_min hR (by positivity))
  have hRnR : Rn ≤ R := (min_le_right _ _).trans (min_le_left _ _)
  have hRnRs : Rn < Rs := by
    have : Rn ≤ Rs / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact lt_of_le_of_lt this (half_lt_self hRspos)
  have hballsub : Metric.ball (0 : Fin n → ℝ) Rs ⊆ Φ.source ∩ Φ ⁻¹' O :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hρsub
  refine ⟨{ k := morseIndex I f p
            hk := hk
            hkidx := rfl
            χ := Φ
            R := Rn
            R' := Rs
            r₀ := Rn / 16
            hr₀ := by positivity
            hr₀R := by linarith
            normalFormRadius_lt_chartBallRadius := hRnRs
            hχ0 := hΦ0
            hball := hballsub.trans inter_subset_left
            hsrc := fun y hy => hsrc y (hy.trans hRnR)
            hnorm := fun y hy => hnorm y (hy.trans hRnR)
            hχ := hΦ.mono (Metric.ball_subset_ball (min_le_left _ _))
            hχsymm := hΦsymm.mono (image_mono (Metric.ball_subset_ball (min_le_left _ _))) },
    min_le_left _ _, ?_, ?_⟩
  · dsimp only
    linarith
  rintro x ⟨y, hy, rfl⟩
  exact (hballsub hy).2

namespace Morse

theorem exists_pairwiseDisjoint_morseNormalCharts [T2Space M] [I.Boundaryless]
    [IsManifold I ∞ M] {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {crit : Finset M}
    (hcrit : ∀ p ∈ crit, DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f p)
    (hnd : ∀ p ∈ crit,
      DifferentialGeometry.Topology.Morse.IsNondegenerateCriticalPointAt I f p)
    {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ chart : ∀ p ∈ crit, MorseNormalChart I f p,
      (∀ p hp, (chart p hp).R ≤ R₀) ∧
      (∀ p hp, 8 * (chart p hp).r₀ < (chart p hp).R) ∧
      (∀ p hp q hq, p ≠ q →
        Disjoint ((chart p hp).χ '' Metric.ball 0 (chart p hp).R')
          ((chart q hq).χ '' Metric.ball 0 (chart q hq).R')) := by
  classical
  obtain ⟨U, hU, hUdisj⟩ := crit.finite_toSet.t2_separation
  have hex : ∀ p (hp : p ∈ crit), ∃ d : MorseNormalChart I f p,
      d.R ≤ R₀ ∧ 8 * d.r₀ < d.R ∧ d.χ '' Metric.ball 0 d.R' ⊆ U p := by
    intro p hp
    have hnd' : DifferentialGeometry.Topology.Morse.IsNondegenerateCriticalPointAt I f p :=
      ⟨hcrit p hp, (hnd p hp).2⟩
    exact exists_morseNormalChart_of_isNondegenerateCriticalPointAt hf hnd'
      (hU p).2 (hU p).1 hR₀
  choose chart hchart using hex
  refine ⟨chart, fun p hp => (hchart p hp).1, fun p hp => (hchart p hp).2.1, ?_⟩
  intro p hp q hq hpq
  exact (hUdisj (by exact_mod_cast hp) (by exact_mod_cast hq) hpq).mono
    (hchart p hp).2.2 (hchart q hq).2.2

end Morse

end

end DifferentialGeometry.Topology
