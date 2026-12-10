module

public import DifferentialGeometry.Geometry.Neck.SpatialTolerance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}

def SpatialOrderedNeckChain.monoEps {eps eps' : ℝ} {V : Set M}
    (c : SpatialOrderedNeckChain g eps V) (heps : eps ≤ eps') (hsmall : eps' < 1 / 11) :
    SpatialOrderedNeckChain g eps' V where
  count := c.count
  count_pos := c.count_pos
  centers := c.centers
  necks := fun i => (c.necks i).mono heps hsmall
  lo := c.lo
  hi := c.hi
  lo_lt_hi := c.lo_lt_hi
  inside := c.inside
  swept_eq := c.swept_eq
  transition_increasing := c.transition_increasing

def SpatialLocalNeck.monoEps {eps eps' : ℝ} {x : M} {U : Set M}
    (L : SpatialLocalNeck g eps x U) (heps : eps ≤ eps') (hsmall : eps' < 1 / 11) :
    SpatialLocalNeck g eps' x U where
  neck := L.neck.mono heps hsmall
  region_eq := L.region_eq
  boundary_eq := L.boundary_eq

def SpatialLocalCap.monoEps {eps eps' : ℝ} {x : M} {U : Set M}
    (C : SpatialLocalCap g eps x U) (heps : eps ≤ eps') (hsmall : eps' < 1 / 11) :
    SpatialLocalCap g eps' x U where
  core := C.core
  core_inside := C.core_inside
  center_inside := C.center_inside
  coreModel := C.coreModel
  tube := C.tube
  tubeMap := C.tubeMap
  tube_domain := C.tube_domain
  tube_eq := C.tube_eq
  union_eq := C.union_eq
  overlap_eq := C.overlap_eq
  inner_boundary := C.inner_boundary
  outer_boundary := C.outer_boundary
  boundary_eq := C.boundary_eq
  boundaries_disjoint := C.boundaries_disjoint
  chain := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialOrderedNeckChain.monoEps C.chain heps hsmall
  coreBoundaryMap := C.coreBoundaryMap
  core_boundary_eq := C.core_boundary_eq

def SpatialRoundComponent.monoEps {eps eps' : ℝ} {x : M} {U : Set M}
    (R : SpatialRoundComponent g eps x U) (hpos : 0 < eps) (heps : eps ≤ eps') :
    SpatialRoundComponent g eps' x U := by
  letI : TopologicalSpace R.Z := R.topology
  letI : ChartedSpace ThreeSpace R.Z := R.charted
  letI : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ R.Z := R.smooth
  letI : T2Space R.Z := R.t2
  letI : CompactSpace R.Z := R.compact
  letI : ConnectedSpace R.Z := R.connected
  exact
    { Z := R.Z
      topology := R.topology
      charted := R.charted
      smooth := R.smooth
      t2 := R.t2
      compact := R.compact
      connected := R.connected
      metric := R.metric
      p := R.p
      scalar_one := R.scalar_one
      constant_curvature := R.constant_curvature
      map := R.map
      source_eq := R.source_eq
      target_eq := R.target_eq
      center_eq := R.center_eq
      Q_pos := R.Q_pos
      comparison := DifferentialGeometry.Geometry.Neck.MetricComparisonOn.mono R.comparison (subset_refl _)
        (Nat.ceil_mono (inv_anti₀ hpos heps)) heps
      metric_bounds := R.metric_bounds }

def SpatialCanonicalAlternative.monoEps {eps eps' C : ℝ} {x : M} {U : Set M}
    (A : SpatialCanonicalAlternative g eps C x U) (hpos : 0 < eps) (heps : eps ≤ eps')
    (hsmall : eps' < 1 / 11) : SpatialCanonicalAlternative g eps' C x U := by
  cases A with
  | neck data => exact .neck (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalNeck.monoEps data heps hsmall)
  | cap data deep => exact .cap (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.monoEps data heps hsmall) deep
  | positive whole data sec => exact SpatialCanonicalAlternative.positive whole data sec
  | round whole data => exact .round whole (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialRoundComponent.monoEps data hpos heps)

omit [T2Space M] [SigmaCompactSpace M] in
@[simp] theorem SpatialCanonicalAlternative.monoEps_requiresVolume {eps eps' C : ℝ} {x : M}
    {U : Set M} (A : SpatialCanonicalAlternative g eps C x U) (hpos : 0 < eps)
    (heps : eps ≤ eps') (hsmall : eps' < 1 / 11) :
    (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.monoEps A hpos heps hsmall).requiresVolume = A.requiresVolume := by
  cases A <;> rfl

def SpatialCanonicalWitness.monoEps {eps eps' C1 C2 : ℝ} {x : M}
    (W : SpatialCanonicalWitness g eps C1 C2 x) (heps : eps ≤ eps') (hsmall : eps' < 1 / 11) :
    SpatialCanonicalWitness g eps' C1 C2 x where
  Q_pos := W.Q_pos
  eps_pos := W.eps_pos.trans_le heps
  eps_lt_one := lt_trans hsmall (by norm_num)
  domain := W.domain
  center_inside := W.center_inside
  radius := W.radius
  radius_lower := W.radius_lower
  radius_upper := W.radius_upper
  ball_inside := W.ball_inside
  inside_ball := W.inside_ball
  scalar_bounds := W.scalar_bounds
  rm_bound := W.rm_bound
  alternative := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.monoEps W.alternative W.eps_pos heps hsmall
  volume := by
    intro hv
    exact W.volume (by
      simpa only [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.monoEps_requiresVolume] using hv)
  gradient := W.gradient

theorem SpatialCanonicalWitness.capTubeHasNeckChart.mono_eps {eps eps' C1 C2 alpha alpha' : ℝ}
    {x : M} {W : SpatialCanonicalWitness g eps C1 C2 x} (h : W.capTubeHasNeckChart alpha)
    (heps : eps ≤ eps') (hsmall : eps' < 1 / 11) (halpha : alpha ≤ alpha')
    (halpha' : alpha' < 1 / 11) :
    (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.monoEps W heps hsmall).capTubeHasNeckChart alpha' := by
  intro cap depth heq
  change DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.monoEps W.alternative W.eps_pos heps hsmall = SpatialCanonicalAlternative.cap cap depth
    at heq
  cases halt : W.alternative with
  | neck data =>
    rw [halt] at heq
    cases heq
  | cap data deep =>
    rw [halt] at heq
    change SpatialCanonicalAlternative.cap (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.monoEps data heps hsmall) deep =
      SpatialCanonicalAlternative.cap cap depth at heq
    have hcap : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.monoEps data heps hsmall = cap :=
      SpatialCanonicalAlternative.cap.inj heq
    subst cap
    obtain ⟨v, nk, hnk⟩ := h data deep halt
    refine ⟨v, nk.mono halpha halpha', ?_⟩
    exact hnk
  | positive whole data sec =>
    rw [halt] at heq
    cases heq
  | round whole data =>
    rw [halt] at heq
    cases heq

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u

namespace OrientedThreeStage.IncomingSlab

end OrientedThreeStage.IncomingSlab

namespace RetainedCoreHistory

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
