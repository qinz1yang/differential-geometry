module

public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.PiLp
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleParameterNorm
public import DifferentialGeometry.Topology.LoopSpace.Loops
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Algebra.ProperAction.Basic
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.Instances.ZMultiples
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

@[expose] public section

noncomputable section

open Set
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N : ℕ}

local instance CompactLoopEmbedding.instNeZeroNatFinrankReal_differentialGeometry : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

@[instance_reducible] def ambientJetTopology (D : Type*)
    (jet : D → ℝ → EuclideanSpace ℝ (Fin N)) : TopologicalSpace D :=
  TopologicalSpace.generateFrom {U : Set D |
    ∃ c : D, ∃ m : ℕ, ∃ ε : ℝ, 0 < ε ∧
      U = {d | ∀ x ∈ Icc (0 : ℝ) 1,
        ‖iteratedDeriv m (jet d) x - iteratedDeriv m (jet c) x‖ < ε}}

private theorem continuous_of_ambientJet_bound
    {D F : Type*} [NormedAddCommGroup F]
    (jet : D → ℝ → EuclideanSpace ℝ (Fin N))
    (f : D → F) (m : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ c d ε, 0 < ε →
      (∀ j ≤ m, ∀ x ∈ Icc (0 : ℝ) 1,
        ‖iteratedDeriv j (jet d) x - iteratedDeriv j (jet c) x‖ ≤ ε) →
      ‖f d - f c‖ ≤ C * ε) :
    @Continuous _ _ (ambientJetTopology (N := N) D jet) inferInstance f := by
  let : TopologicalSpace D := ambientJetTopology (N := N) D jet
  apply continuous_iff_continuousAt.mpr
  intro c
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  have hpos : 0 < C + 1 := by positivity
  have hδ : 0 < ε / (C + 1) := div_pos hε hpos
  have hevent : ∀ᶠ d in 𝓝 c, ∀ j ∈ Finset.range (m + 1),
      ∀ x ∈ Icc (0 : ℝ) 1,
        ‖iteratedDeriv j (jet d) x - iteratedDeriv j (jet c) x‖ < ε / (C + 1) := by
    apply (Finset.eventually_all _).mpr
    intro j _
    have hopen : IsOpen {d : D | ∀ x ∈ Icc (0 : ℝ) 1,
        ‖iteratedDeriv j (jet d) x - iteratedDeriv j (jet c) x‖ < ε / (C + 1)} :=
      TopologicalSpace.isOpen_generateFrom_of_mem
        ⟨c, j, ε / (C + 1), hδ, rfl⟩
    exact hopen.mem_nhds (by intro x hx; simpa only [sub_self, norm_zero] using hδ)
  filter_upwards [hevent] with d hd
  rw [dist_eq_norm]
  refine (hbound c d _ hδ ?_).trans_lt ?_
  · intro j hj x hx
    exact (hd j (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj)) x hx).le
  · calc
      C * (ε / (C + 1)) < (C + 1) * (ε / (C + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) hδ
      _ = ε := mul_div_cancel₀ _ (ne_of_gt hpos)

omit [IsManifold I ∞ M] in
theorem continuous_sobolevClass_of_smoothImmersion
    {D : Type*} (e : DifferentialGeometry.RicciFlow.Extinction.Width.SmoothLoopEmbedding
      (I := I) (Q := M) N)
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (sigma : ℝ)
    (map : D → AddCircle (1 : ℝ) → M)
    (phi : Fin N → D → C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯)
    (hmap : ∀ d, ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun y : ℝ => map d (y : AddCircle (1 : ℝ))))
    (hphi : ∀ (i : Fin N) (d : D) (y : ℝ),
      (phi i d : AddCircle (1 : ℝ) → ℝ) (y : AddCircle (1 : ℝ)) =
        e.map (map d (y : AddCircle (1 : ℝ))) i) :
    @Continuous _ _ (ambientJetTopology (N := N) D
      (fun d y => e.map (map d y))) inferInstance
      (fun d => WithLp.toLp 2
        (fun i => ccTensorToHs g 0 sigma (scalarCc g (phi i d)))) := by
  let : TopologicalSpace D := ambientJetTopology (N := N) D (fun d y => e.map (map d y))
  have hcoord : ∀ i : Fin N, Continuous
      (fun d => ccTensorToHs g 0 sigma (scalarCc g (phi i d))) := by
    intro i
    obtain ⟨m, C, hC, hbound⟩ :=
      AddCircle.exists_norm_sub_ccTensorToHs_le_iteratedDeriv g sigma
    apply continuous_of_ambientJet_bound (fun d y => e.map (map d y)) _ m C hC
    intro c d ε hε hcd
    apply hbound _ _ ε hε.le
    intro j hj x hx
    have hd : ContDiff ℝ ∞ (fun y : ℝ => e.map (map d (y : AddCircle (1 : ℝ)))) :=
      contMDiff_iff_contDiff.mp (e.smooth.comp (hmap d))
    have hc : ContDiff ℝ ∞ (fun y : ℝ => e.map (map c (y : AddCircle (1 : ℝ)))) :=
      contMDiff_iff_contDiff.mp (e.smooth.comp (hmap c))
    have hphid : (fun y : ℝ => (phi i d : AddCircle (1 : ℝ) → ℝ)
        (y : AddCircle (1 : ℝ))) = fun y : ℝ => e.map (map d (y : AddCircle (1 : ℝ))) i :=
      funext (hphi i d)
    have hphic : (fun y : ℝ => (phi i c : AddCircle (1 : ℝ) → ℝ)
        (y : AddCircle (1 : ℝ))) = fun y : ℝ => e.map (map c (y : AddCircle (1 : ℝ))) i :=
      funext (hphi i c)
    simp only [scalar0_scalarCc]
    rw [hphid, hphic]
    exact (PiLp.norm_iteratedDeriv_apply_sub_le
      (hd.of_le (by exact_mod_cast le_top)).contDiffAt
      (hc.of_le (by exact_mod_cast le_top)).contDiffAt i).trans (hcd j hj x hx)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin N => TensorHs g 0 0 sigma)).comp
    (continuous_pi hcoord)

end DifferentialGeometry.Analysis.Sobolev

end
