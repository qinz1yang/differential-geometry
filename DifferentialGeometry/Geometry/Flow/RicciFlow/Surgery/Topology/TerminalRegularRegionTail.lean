module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTerminalConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SphericalCappingCompletion
public import DifferentialGeometry.Topology.Compactness.LocallyUniformBound
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.DenselyOrdered
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Topology

def boundaryFrameReversingData (P : OrientedThreeStage.{u})
    (T : SphericalTubeSystem P.toClosedOrientedManifold)
    (attaching : T.Boundary → Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2) : Prop :=
  ∀ (b : T.Boundary) (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v w : TangentSpace (𝓡 2) z),
    let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        P.toClosedOrientedManifold.Carrier :=
      T.boundarySphere b ∘ attaching b
    let _ : FiniteDimensional ℝ (TangentSpace (𝓡 3) (f z)) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
    let d := mfderiv (𝓡 2) (𝓡 3) f z
    let e := mfderiv (𝓡 2) (𝓡 3)
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        EuclideanSpace ℝ (Fin 3)) z
    (0 < ((P.toClosedOrientedManifold.orientation.orientation (f z)).someBasis (by
      change Fintype.card (Fin 3) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))
      simp)).det
      (Fin.cons (T.outwardVector b (attaching b z))
          (Fin.cons (d v) (Fin.cons (d w) ![])))) ↔
      (if b.2 then (1 : ℝ) else -1) *
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
          (Fin.cons z.1 (Fin.cons (e v) (Fin.cons (e w) ![]))) < 0

namespace OrientedThreeStage

variable {P : OrientedThreeStage.{u}}

namespace IncomingSlab

variable {a s : ℝ} (G : P.IncomingSlab a s)

def HasTerminalCurvatureBound : Prop :=
  ∃ a' ∈ Ico a s, ∃ K : ℝ, 0 ≤ K ∧
    ∀ x : P.Carrier, ∀ t ∈ Ico a' s, G.riemannNorm t x ≤ K

theorem terminalRegularRegion_eq_univ_of_hasTerminalCurvatureBound
    (h : G.HasTerminalCurvatureBound) : G.terminalRegularRegion = univ := by
  obtain ⟨a', ha', K, hK, hb⟩ := h
  apply eq_univ_of_forall
  intro x
  exact ⟨univ, isOpen_univ, mem_univ x, a', ha', K, hK, fun y _ t ht => hb y t ht⟩

theorem hasTerminalCurvatureBound_of_terminalRegularRegion_eq_univ
    (h : G.terminalRegularRegion = univ) : G.HasTerminalCurvatureBound := by
  have hloc : ∀ x : P.Carrier, ∃ U ∈ 𝓝 x, ∃ d ∈ Ico a s, ∃ K : ℝ,
      ∀ t ∈ Ioo d s, ∀ y ∈ U, G.riemannNorm t y ≤ K := by
    intro x
    have hx : x ∈ G.terminalRegularRegion := by
      rw [h]
      exact mem_univ x
    obtain ⟨U, hU, hxU, d, hd, K, _hK, hb⟩ := hx
    exact ⟨U, hU.mem_nhds hxU, d, hd, K, fun t ht y hy => hb y hy t ⟨ht.1.le, ht.2⟩⟩
  obtain ⟨d, hd, K, hK⟩ :=
    DifferentialGeometry.Topology.exists_forall_le_of_locally_eventually_le
      (X := P.Carrier) (f := fun t y => G.riemannNorm t y) (a := a) (s := s) G.lt hloc
  let e : ℝ := (d + s) / 2
  have hde : d < e := by dsimp [e]; linarith [hd.2]
  have hes : e < s := by dsimp [e]; linarith [hd.2]
  refine ⟨e, ⟨hd.1.trans hde.le, hes⟩, max K 0, le_max_right _ _, ?_⟩
  intro y t ht
  exact (hK t ⟨hde.trans_le ht.1, ht.2⟩ y).trans (le_max_left _ _)

theorem terminalRegularRegion_eq_univ_iff_hasTerminalCurvatureBound :
    G.terminalRegularRegion = univ ↔ G.HasTerminalCurvatureBound :=
  ⟨G.hasTerminalCurvatureBound_of_terminalRegularRegion_eq_univ,
    G.terminalRegularRegion_eq_univ_of_hasTerminalCurvatureBound⟩

theorem not_hasTerminalCurvatureBound_of_singularEndpoint (h : G.SingularEndpoint) :
    ¬ G.HasTerminalCurvatureBound := by
  rintro ⟨a', ha', K, hK, hb⟩
  obtain ⟨t, ht, x, hx⟩ := h (K + 1) (by linarith) a' ha'
  exact absurd (hb x t ⟨ht.1.le, ht.2⟩) (not_le.mpr (by linarith))

theorem hasTerminalCurvatureBound_of_forall_bound_Icc
    {a' : ℝ} (ha' : a' ∈ Ico a s) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x : P.Carrier, ∀ t ∈ Icc a' s, G.riemannNorm t x ≤ K) :
    G.HasTerminalCurvatureBound :=
  ⟨a', ha', K, hK, fun x t ht => h x t ⟨ht.1, ht.2.le⟩⟩

theorem le_riemannNorm_at_right_of_hasTerminalCurvatureBound
    (h : G.HasTerminalCurvatureBound) {x : P.Carrier}
    (hcont : Tendsto (fun t : ℝ => G.riemannNorm t x) (𝓝[<] s) (𝓝 (G.riemannNorm s x))) :
    ∃ K : ℝ, 0 ≤ K ∧ G.riemannNorm s x ≤ K := by
  obtain ⟨a', ha', K, hK, hb⟩ := h
  exact ⟨K, hK, le_of_tendsto hcont (by
    filter_upwards [Ioo_mem_nhdsLT ha'.2] with t ht
    exact hb x t ⟨ht.1.le, ht.2⟩)⟩

theorem subset_terminalRegularRegion_of_forall_bound_Icc
    {U : Set P.Carrier} (hU : IsOpen U) {a' : ℝ} (ha' : a' ∈ Ico a s) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ y ∈ U, ∀ t ∈ Icc a' s, G.riemannNorm t y ≤ K) :
    U ⊆ G.terminalRegularRegion := by
  intro y hy
  exact ⟨U, hU, hy, a', ha', K, hK, fun z hz t ht => h z hz t ⟨ht.1, ht.2.le⟩⟩

theorem mapsTo_terminalRegularRegion_of_hasTerminalCurvatureBound
    (h : G.HasTerminalCurvatureBound) {A : Type*} (f : A → P.Carrier) (u : Set A) :
    MapsTo f u G.terminalRegularRegion := by
  rw [G.terminalRegularRegion_eq_univ_of_hasTerminalCurvatureBound h]
  exact fun _ _ => Set.mem_univ _

end IncomingSlab

theorem ClosedSlab.hasTerminalCurvatureBound {u v : ℝ} (G : P.ClosedSlab u v) :
    (G.restrictIncoming le_rfl G.lt le_rfl).HasTerminalCurvatureBound :=
  (IncomingSlab.terminalRegularRegion_eq_univ_iff_hasTerminalCurvatureBound _).mp
    (G.terminalRegularRegion_eq_univ P)

theorem IncomingSlab.hasTerminalCurvatureBound_of_eq_closedSlabRestriction {u v : ℝ}
    (H : P.ClosedSlab u v) {G' : P.IncomingSlab u v}
    (h : H.restrictIncoming le_rfl H.lt le_rfl = G') : G'.HasTerminalCurvatureBound :=
  h ▸ H.hasTerminalCurvatureBound

namespace SmoothCutCapTransition

variable {P Q D N : OrientedThreeStage.{u}}

theorem retained_terminal_of_hasTerminalCurvatureBound (X : SmoothCutCapTransition P Q D N)
    {a s : ℝ} (G : P.IncomingSlab a s) (h : G.HasTerminalCurvatureBound) :
    ∀ x : X.trace.tubes.core, x ∈ X.trace.retainedCore → x.1 ∈ G.terminalRegularRegion :=
  fun x _ => by
    rw [G.terminalRegularRegion_eq_univ_of_hasTerminalCurvatureBound h]
    exact Set.mem_univ x.1

theorem boundaryFrameReversing_of_isEmpty_index (X : SmoothCutCapTransition P Q D N)
    [IsEmpty X.trace.tubes.Index] : X.boundaryFrameReversing :=
  haveI : IsEmpty (SphericalTubeSystem.ofSmoothCutCapTransition X).Index := ‹_›
  fun b _ _ _ => isEmptyElim b.1

theorem boundaryFrameReversing_iff_data (X : SmoothCutCapTransition P Q D N) :
    X.boundaryFrameReversing ↔
      boundaryFrameReversingData P (SphericalTubeSystem.ofSmoothCutCapTransition X)
        X.attaching :=
  Iff.rfl

end SmoothCutCapTransition

end OrientedThreeStage

end DifferentialGeometry.RicciFlow.Surgery.Topology
