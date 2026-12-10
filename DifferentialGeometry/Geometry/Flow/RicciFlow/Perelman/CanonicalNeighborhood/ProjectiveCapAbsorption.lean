module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapCollarDepth
public import DifferentialGeometry.Geometry.Neck.ProjectivePresentation
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.BallComplementCylinder
import all Mathlib.Algebra.Group.Action.Pi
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
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Instances.Quotient
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

public section

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
  {eps t : ℝ} {x : M} {U : Set M}

theorem LocalCap.exists_ball_complement_chart_of_core_ball_complement_chart
    (cap : LocalCap S D eps x t U)
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace ThreeSpace Z] [T2Space Z] [CompactSpace Z]
    (b : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ThreeSpace Z ∞)
    (P : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Z M ∞)
    (hb : closedBall (0 : ThreeSpace) 1 ⊆ b.source)
    (hP : (b '' ball (0 : ThreeSpace) 1)ᶜ ⊆ P.source)
    (hcore : P '' (b '' ball (0 : ThreeSpace) 1)ᶜ = cap.core.carrier) :
    ∃ (B : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Z M ∞)
      (F : ThreeSpace ≃ₘ⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ ThreeSpace),
      F '' closedBall (0 : ThreeSpace) 1 = closedBall (0 : ThreeSpace) 1 ∧
      ((b ∘ F) '' ball (0 : ThreeSpace) (1 / 2))ᶜ ⊆ B.source ∧
      B '' ((b ∘ F) '' ball (0 : ThreeSpace) (1 / 2))ᶜ = U ∧
      EqOn B P (b '' ball (0 : ThreeSpace) 1)ᶜ ∧
      (∀ q : Sphere 2, ∀ a ∈ Icc (0 : ℝ) 1,
        B (b (F ((1 - a / 2) • (q : ThreeSpace)))) = cap.tubeMap (q, a)) ∧
      ∃ V : Set Geometry.Neck.Cylinder, IsOpen V ∧ univ ×ˢ Icc (0 : ℝ) 1 ⊆ V ∧
        EqOn (fun q => B (b (F ((1 - q.2 / 2) • (q.1 : ThreeSpace))))) cap.tubeMap V := by
  have hK : IsCompact (b '' ball (0 : ThreeSpace) 1)ᶜ :=
    (b.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans hb)).isClosed_compl.isCompact
  have hboundary : P '' (b '' sphere (0 : ThreeSpace) 1) =
      range (fun q : Sphere 2 => cap.tubeMap (q, 0)) := by
    rw [DifferentialGeometry.Topology.Manifold.image_sphere_eq_frontier_of_ball_complement
      b P hb hK hP, hcore, ← cap.inner_boundary]
    ext y
    constructor
    · rintro ⟨⟨q, a⟩, ha, rfl⟩
      have ha0 : a = 0 := ha.2
      exact ⟨q, by rw [ha0]⟩
    · rintro ⟨q, rfl⟩
      exact ⟨(q, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  obtain ⟨B, F, hF, hBs, hBi, hBP, hBT, V, hVo, hVs, hBV⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_ball_complement_chart_of_ball_complement_and_cylinder
      b P cap.tubeMap hb hP cap.tube_domain hboundary
      (fun q a ha hm => (cap.tube_map_mem_core_iff ha).mp (hcore ▸ hm))
  refine ⟨B, F, hF, hBs, ?_, hBP, hBT, V, hVo, hVs, hBV⟩
  rw [hBi, hcore, cap.tube_eq, ← cap.union_eq]

theorem LocalCap.exists_projective_model_of_core_projective_chart
    (cap : LocalCap S D eps x t U)
    {Z : Type u} [TopologicalSpace Z] [ChartedSpace ThreeSpace Z]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Z] [T2Space Z] [CompactSpace Z]
    (pr : DifferentialGeometry.Topology.ThreeManifold.ProjectivePresentation Z)
    (b : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ThreeSpace Z ∞)
    (P : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Z M ∞)
    (hb : closedBall (0 : ThreeSpace) 1 ⊆ b.source)
    (hP : (b '' ball (0 : ThreeSpace) 1)ᶜ ⊆ P.source)
    (hcore : P '' (b '' ball (0 : ThreeSpace) 1)ᶜ = cap.core.carrier) :
    ∃ (e : RealProjectiveThreeSpace ≃ₘ⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ Z),
      (∀ a : Sphere 3, e (realProjectiveSpaceQuotientMap a) = pr.quotient a) ∧
      ∃ (b' : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ThreeSpace Z ∞)
      (B : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Z M ∞)
      (F : ThreeSpace ≃ₘ⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ ThreeSpace),
      (∀ z, b' z = b (F ((1 / 2 : ℝ) • z))) ∧
      F '' closedBall (0 : ThreeSpace) 1 = closedBall (0 : ThreeSpace) 1 ∧
      closedBall (0 : ThreeSpace) 2 ⊆ b'.source ∧
      (b' '' ball (0 : ThreeSpace) 1)ᶜ ⊆ B.source ∧
      B '' (b' '' ball (0 : ThreeSpace) 1)ᶜ = U ∧
      EqOn B P (b '' ball (0 : ThreeSpace) 1)ᶜ ∧
      (∀ q : Sphere 2, ∀ a ∈ Icc (0 : ℝ) 1,
        B (b' ((2 - a) • (q : ThreeSpace))) = cap.tubeMap (q, a)) ∧
      Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore U) ∧
      ∃ V : Set Geometry.Neck.Cylinder, IsOpen V ∧ univ ×ˢ Icc (0 : ℝ) 1 ⊆ V ∧
        EqOn (fun q => B (b' ((2 - q.2) • (q.1 : ThreeSpace)))) cap.tubeMap V := by
  obtain ⟨e, he⟩ := pr.exists_realProjectiveThree_diffeomorph
  refine ⟨e, he, ?_⟩
  obtain ⟨B, F, hF, hBs, hBi, hBP, hBT, V, hVo, hVs, hBV⟩ :=
    cap.exists_ball_complement_chart_of_core_ball_complement_chart b P hb hP hcore
  let D : ThreeSpace ≃ₘ[ℝ] ThreeSpace :=
    (LinearEquiv.smulOfNeZero ℝ ThreeSpace (1 / 2 : ℝ) (by norm_num)).toContinuousLinearEquiv.toDiffeomorph
  let b' := (D.toPartialDiffeomorph.trans F.toPartialDiffeomorph).trans b
  have hb' : closedBall (0 : ThreeSpace) 2 ⊆ b'.source := by
    intro z hz
    refine ⟨⟨mem_univ _, mem_univ _⟩, hb ?_⟩
    apply hF.subset
    refine ⟨(1 / 2 : ℝ) • z, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul]
    have hn := mem_closedBall_zero_iff.mp hz
    norm_num
    linarith
  have hball : b' '' ball (0 : ThreeSpace) 1 =
      (b ∘ F) '' ball (0 : ThreeSpace) (1 / 2) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(1 / 2 : ℝ) • z, ?_, rfl⟩
      rw [mem_ball_zero_iff, norm_smul]
      have hn := mem_ball_zero_iff.mp hz
      norm_num
      linarith
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(2 : ℝ) • z, ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul]
        have hn := mem_ball_zero_iff.mp hz
        norm_num
        linarith
      · change b (F ((1 / 2 : ℝ) • ((2 : ℝ) • z))) = b (F z)
        rw [smul_smul]
        norm_num
  have hb's : (b' '' ball (0 : ThreeSpace) 1)ᶜ ⊆ B.source := hball.symm ▸ hBs
  have hbi : B '' (b' '' ball (0 : ThreeSpace) 1)ᶜ = U := hball.symm ▸ hBi
  refine ⟨b', B, F, fun _ => rfl, hF, hb', hb's, hbi, hBP, ?_,
    ⟨DifferentialGeometry.Topology.ThreeManifold.CapCore.projective Z pr b' hb' B hb's hbi⟩, V, hVo, hVs, ?_⟩
  · intro q a ha
    change B (b (F ((1 / 2 : ℝ) • ((2 - a) • (q : ThreeSpace))))) = _
    have heq : (1 / 2 : ℝ) • ((2 - a) • (q : ThreeSpace)) =
        (1 - a / 2) • (q : ThreeSpace) := by rw [smul_smul]; congr 1; ring
    rw [heq]
    exact hBT q a ha
  · intro q hq
    change B (b (F ((1 / 2 : ℝ) • ((2 - q.2) • (q.1 : ThreeSpace))))) = _
    have heq : (1 / 2 : ℝ) • ((2 - q.2) • (q.1 : ThreeSpace)) =
        (1 - q.2 / 2) • (q.1 : ThreeSpace) := by rw [smul_smul]; congr 1; ring
    rw [heq]
    exact hBV hq

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
