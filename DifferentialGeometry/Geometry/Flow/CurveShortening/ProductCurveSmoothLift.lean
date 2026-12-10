module

public import DifferentialGeometry.Analysis.Normed.LinearMap
public import DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCoveringMap
public import DifferentialGeometry.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.Manifold.AddCircle.PeriodicExtension
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [CompleteSpace E] in
theorem contMDiff_fst_quotientProductAtlas (A : QuotientProductAtlas I M) [I.Boundaryless] :
    letI := A.charts
    letI := A.smoothManifold
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) I ∞
      (Prod.fst : M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle → M) := by
  let := A.charts
  let := A.smoothManifold
  intro z
  obtain ⟨w, hw⟩ := surjective_productCoverProjection (M := M) z
  obtain ⟨Φ, hwΦ, hEqΦ⟩ := isLocalDiffeomorph_productCoverProjection (I := I) (M := M) A w
  have hzΦ : z ∈ Φ.target := by
    rw [← hw, hEqΦ hwΦ]
    exact Φ.toPartialEquiv.map_source hwΦ
  have hsmooth : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞
      (Prod.fst : M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle → M) Φ.target := by
    refine ((contMDiff_fst (I := I) (J := 𝓘(ℝ, ℝ)) (M := M) (N := ℝ)).comp_contMDiffOn
      Φ.symm.contMDiffOn_toFun).congr (fun z' hz' => ?_)
    have h1 : Φ (Φ.symm z') = z' := Φ.toPartialEquiv.right_inv hz'
    have h2 : productCoverProjection (Φ.symm z') = Φ (Φ.symm z') :=
      hEqΦ (Φ.toPartialEquiv.map_target hz')
    change Prod.fst z' = Prod.fst ((Φ.symm : M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle → M × ℝ) z')
    calc Prod.fst z' = Prod.fst (Φ (Φ.symm z')) := by rw [h1]
      _ = Prod.fst (productCoverProjection (Φ.symm z')) := by rw [h2]
      _ = Prod.fst (Φ.symm z') := rfl
  exact hsmooth.contMDiffAt (Φ.open_target.mem_nhds hzΦ)

omit [CompleteSpace E] in
theorem contMDiff_snd_quotientProductAtlas (A : QuotientProductAtlas I M) [I.Boundaryless] :
    letI := A.charts
    letI := A.smoothManifold
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (Prod.snd : M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle → DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) := by
  let := A.charts
  let := A.smoothManifold
  intro z
  obtain ⟨w, hw⟩ := surjective_productCoverProjection (M := M) z
  obtain ⟨Φ, hwΦ, hEqΦ⟩ := isLocalDiffeomorph_productCoverProjection (I := I) (M := M) A w
  have hzΦ : z ∈ Φ.target := by
    rw [← hw, hEqΦ hwΦ]
    exact Φ.toPartialEquiv.map_source hwΦ
  have hsmooth : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (Prod.snd : M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle → DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) Φ.target := by
    refine (AddCircle.contMDiff_coe.comp_contMDiffOn
      ((contMDiff_snd (I := I) (J := 𝓘(ℝ, ℝ)) (M := M) (N := ℝ)).comp_contMDiffOn
        Φ.symm.contMDiffOn_toFun)).congr (fun z' hz' => ?_)
    have h1 : Φ (Φ.symm z') = z' := Φ.toPartialEquiv.right_inv hz'
    have h3 : productCoverProjection (Φ.symm z') = Φ (Φ.symm z') :=
      hEqΦ (Φ.toPartialEquiv.map_target hz')
    calc (Prod.snd : M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle → DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) z'
        = Prod.snd (Φ (Φ.symm z')) := by rw [h1]
      _ = Prod.snd (productCoverProjection (Φ.symm z')) := by rw [h3]
      _ = (((Φ.symm : M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle → M × ℝ) z').2 :
          DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) := rfl
  exact hsmooth.contMDiffAt (Φ.open_target.mem_nhds hzΦ)

namespace ProductCurve

omit [CompleteSpace E] in
theorem projection_smoothOn_of_map_smoothOn (A : QuotientProductAtlas I M) [I.Boundaryless]
    (c : ProductCurve M) (J : Set ℝ)
    (hm : letI := A.charts
      letI := A.smoothManifold
      c.map.SmoothOn (I := I.prod 𝓘(ℝ, ℝ)) J) :
    c.projection.SmoothOn (I := I) J := by
  let := A.charts
  let := A.smoothManifold
  refine ((contMDiff_fst_quotientProductAtlas (I := I) (M := M) A).comp_contMDiffOn hm).congr
    (fun p _ => ?_)
  rfl

omit [CompleteSpace E] in
theorem contDiffOn_height_of_map_smoothOn_of_continuousOn (A : QuotientProductAtlas I M)
    [I.Boundaryless] (c : ProductCurve M) (J : Set ℝ)
    (hyc : ContinuousOn (fun p : ℝ × ℝ => c.y p.1 p.2) (univ ×ˢ J))
    (hm : letI := A.charts
      letI := A.smoothManifold
      c.map.SmoothOn (I := I.prod 𝓘(ℝ, ℝ)) J) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => c.y p.1 p.2) (univ ×ˢ J) := by
  let := A.charts
  let := A.smoothManifold
  refine DifferentialGeometry.Topology.contDiffOn_of_contMDiffOn_addCircle_lift ?_ (fun p => c.lift_eq p.1 p.2) hyc
  refine ((contMDiff_snd_quotientProductAtlas (I := I) (M := M) A).comp_contMDiffOn hm).congr
    (fun p _ => ?_)
  rfl

omit [CompleteSpace E] in
theorem coverSmoothLift_of_continuousOn_height (A : QuotientProductAtlas I M)
    [I.Boundaryless] (c : ProductCurve M) (J : Set ℝ)
    (hyc : ContinuousOn (fun p : ℝ × ℝ => c.y p.1 p.2) (univ ×ˢ J)) :
    CoverSmoothLift A c J := by
  intro hm
  exact ⟨c.projection_smoothOn_of_map_smoothOn A J hm,
    c.contDiffOn_height_of_map_smoothOn_of_continuousOn A J hyc hm⟩

end ProductCurve

def circleHeightJumpCurve : ProductCurve ℝ where
  map := fun _ t => (0, (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))
  y := fun _ t => t + (if 0 ≤ t then 1 else 0)
  degree := 0
  lift_eq := by
    intro x t
    have hk : (((if 0 ≤ t then (1 : ℝ) else 0) : ℝ) : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) = 0 := by
      by_cases h : 0 ≤ t
      · rw [ite_eq_left h, AddCircle.coe_period]
      · rw [ite_eq_right h, AddCircle.coe_zero]
    rw [AddCircle.coe_add, hk, add_zero]
  increment := by
    intro x t
    simp [Int.cast_zero]

private def circleHeightJump (p : ℝ × ℝ) : ℝ :=
  circleHeightJumpCurve.y p.1 p.2

private theorem circleHeightJump_not_continuousAt_zero :
    ¬ ContinuousAt circleHeightJump ((0 : ℝ), (0 : ℝ)) := by
  intro hca
  have h1 : circleHeightJump ((0 : ℝ), (0 : ℝ)) = 1 := by
    simp [circleHeightJump, circleHeightJumpCurve]
  have htend : Filter.Tendsto circleHeightJump (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 (1 : ℝ)) := by
    have := hca.tendsto
    rwa [h1] at this
  have hct : Filter.Tendsto (fun t : ℝ => circleHeightJump (0, t)) (𝓝 (0 : ℝ))
      (𝓝 (1 : ℝ)) :=
    htend.comp ((continuous_const.prodMk continuous_id).tendsto (0 : ℝ))
  have hA : {t : ℝ | 1 / 2 < circleHeightJump (0, t)} ∈ 𝓝 (0 : ℝ) :=
    hct.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨ε, hεpos, hε⟩ := Metric.mem_nhds_iff.mp hA
  have hhalf : 0 < ε / 2 := by linarith
  have ht : -(ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, show (-(ε / 2) - 0 : ℝ) = -(ε / 2) from by ring]
    rw [abs_neg, abs_of_pos hhalf]
    linarith
  have hgt : (1 : ℝ) / 2 < circleHeightJump (0, -(ε / 2)) := hε ht
  have hval : circleHeightJump (0, -(ε / 2)) = -(ε / 2) := by
    simp only [circleHeightJump, circleHeightJumpCurve]
    rw [ite_eq_right (by linarith : ¬ ((0 : ℝ) ≤ -(ε / 2))), add_zero]
  linarith

theorem not_contDiffOn_height_circleHeightJumpCurve :
    ¬ ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => circleHeightJumpCurve.y p.1 p.2)
      ((univ : Set ℝ) ×ˢ (univ : Set ℝ)) := by
  intro h
  exact circleHeightJump_not_continuousAt_zero (h.continuousOn.continuousAt (by simp))

theorem not_coverSmoothLift_circleHeightJumpCurve (A : QuotientProductAtlas 𝓘(ℝ, ℝ) ℝ) :
    ¬ ProductCurve.CoverSmoothLift A circleHeightJumpCurve Set.univ := by
  let := A.charts
  let := A.smoothManifold
  intro h
  have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => ((0 : ℝ), p.2)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact ContMDiff.prodMap contMDiff_const contMDiff_id
  have hm : circleHeightJumpCurve.map.SmoothOn (I := (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      Set.univ := by
    refine ((A.cover_smooth.comp hg).contMDiffOn).congr (fun p _ => ?_)
    rfl
  exact not_contDiffOn_height_circleHeightJumpCurve (h hm).2

end DifferentialGeometry.Geometry.Flow.CurveShortening
