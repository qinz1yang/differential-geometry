module

public import DifferentialGeometry.Analysis.Sobolev.CompactLoopEmbedding
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Algebra.ProperAction.Basic
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.Instances.ZMultiples
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

@[expose] public section

noncomputable section

open Set
open DifferentialGeometry.Analysis.Spectral
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N : ℕ}

local instance Immersion.instNeZeroNatFinrankReal_differentialGeometry : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

omit [IsManifold I ∞ M] in
theorem continuous_ambientSobolev
    {D : Type*} (e : DifferentialGeometry.RicciFlow.Extinction.Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (s : ℝ)
    (map : D → AddCircle (1 : ℝ) → M)
    (phi : Fin N → D → C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯)
    (hmap : ∀ d, ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun y : ℝ => map d (y : AddCircle (1 : ℝ))))
    (hphi : ∀ (i : Fin N) (d : D) (y : ℝ),
      (phi i d : AddCircle (1 : ℝ) → ℝ) (y : AddCircle (1 : ℝ)) =
        e.map (map d (y : AddCircle (1 : ℝ))) i) :
    @Continuous _ _ (ambientJetTopology (N := N) D
      (fun d y => e.map (map d y))) inferInstance
      (fun d => WithLp.toLp 2
        (fun i => ccTensorToHs g 0 s (scalarCc g (phi i d)))) :=
  continuous_sobolevClass_of_smoothImmersion e g s map phi hmap hphi

end DifferentialGeometry.Analysis.Sobolev

end
