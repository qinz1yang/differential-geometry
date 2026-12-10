module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceCopy
public import DifferentialGeometry.Geometry.Neck.StandardCap.GrowingInitialCylinderCharts
public import DifferentialGeometry.Geometry.Neck.CylinderExhaustion
public import DifferentialGeometry.Topology.Exhaustion
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Atlas
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow

abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.C := Metric.sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1 × ℝ
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.CylinderModel := (𝓡 2).prod 𝓘(ℝ)
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q := cylinderReferenceCopy.Q

def cylinderReferenceOpenCylinder (L : ℝ) : Opens DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q :=
  ⟨cylinderReferenceCopy.equiv.symm ⁻¹' (openCylinder L : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.C),
    (openCylinder L).isOpen.preimage cylinderReferenceCopy.equiv.symm.continuous⟩

theorem cylinderReferenceOpenCylinder_eq_image (L : ℝ) :
    (cylinderReferenceOpenCylinder L : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q) =
      cylinderReferenceCopy.equiv '' (openCylinder L : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.C) := by
  ext q
  constructor
  · intro hq
    exact ⟨cylinderReferenceCopy.equiv.symm q, hq,
      cylinderReferenceCopy.equiv.apply_symm_apply q⟩
  · rintro ⟨p, hp, rfl⟩
    change cylinderReferenceCopy.equiv.symm (cylinderReferenceCopy.equiv p) ∈ openCylinder L
    rw [Diffeomorph.symm_apply_apply]
    exact hp

theorem cylinderReferenceOpenCylinder_mono :
    Monotone (fun L : ℝ => (cylinderReferenceOpenCylinder L : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q)) := by
  intro L K hLK q hq
  change -K < (cylinderReferenceCopy.equiv.symm q).2 ∧
    (cylinderReferenceCopy.equiv.symm q).2 < K
  exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

theorem cylinderReferenceOpenCylinder_exhausts :
    ExhaustsByOpen (fun k : ℕ =>
      (cylinderReferenceOpenCylinder ((k : ℝ) + 1) : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q)) where
  isOpen k := (cylinderReferenceOpenCylinder ((k : ℝ) + 1)).isOpen
  mono_step k := cylinderReferenceOpenCylinder_mono (by
    simp only [Nat.cast_add, Nat.cast_one]
    linarith)
  subset := by
    intro K hK
    obtain ⟨L, _hL, hKL⟩ := compact_subset_openCylinder
      (hK.image cylinderReferenceCopy.equiv.symm.continuous)
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt L
    refine ⟨k₀, ?_⟩
    intro k hk q hq
    have hp := hKL (mem_image_of_mem cylinderReferenceCopy.equiv.symm hq)
    have hk' : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
    change -((k : ℝ) + 1) < (cylinderReferenceCopy.equiv.symm q).2 ∧
      (cylinderReferenceCopy.equiv.symm q).2 < (k : ℝ) + 1
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩

theorem cylinderReferenceOpenCylinder_basepoint_mem {L : ℝ} (hL : 0 < L) :
    cylinderPointedReference.basepoint ∈ cylinderReferenceOpenCylinder L := by
  change cylinderReferenceCopy.equiv.symm
    (cylinderReferenceCopy.equiv (spherePoint, 0)) ∈ openCylinder L
  rw [cylinderReferenceCopy.equiv.symm_apply_apply]
  exact ⟨neg_neg_of_pos hL, hL⟩

theorem finiteCylinder_subset_polar_source (O : (EuclideanSpace ℝ (Fin 3)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3)))
    {a L : ℝ} (hfit : transitionEnd + L ≤ a) :
    (openCylinder L : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.C) ⊆ (StandardCap.initialPolarDiffeomorph O a).source := by
  intro p hp
  rw [StandardCap.initialPolarDiffeomorph_source]
  change 0 < a + p.2
  linarith [hp.1, transitionEnd_pos]

def finiteInitialPolar (O : (EuclideanSpace ℝ (Fin 3)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3))) (a L : ℝ)
    (hfit : transitionEnd + L ≤ a) : PartialDiffeomorph DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.CylinderModel (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.C (EuclideanSpace ℝ (Fin 3)) ∞ :=
  DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.ofOpenPartialHomeomorphRestr
    (StandardCap.initialPolarDiffeomorph O a).toOpenPartialHomeomorph
    (openCylinder L : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.C) (openCylinder L).isOpen
    (finiteCylinder_subset_polar_source O hfit)
    ((StandardCap.initialPolarDiffeomorph O a).contMDiffOn_toFun.mono
      (finiteCylinder_subset_polar_source O hfit))
    ((StandardCap.initialPolarDiffeomorph O a).contMDiffOn_invFun.mono (by
      rintro _ ⟨p, hp, rfl⟩
      exact (StandardCap.initialPolarDiffeomorph O a).map_source'
        (finiteCylinder_subset_polar_source O hfit hp)))

def cylinderReferenceInitialMap (O : (EuclideanSpace ℝ (Fin 3)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3))) (a L : ℝ)
    (hfit : transitionEnd + L ≤ a) : PartialDiffeomorph (𝓡 3) (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q (EuclideanSpace ℝ (Fin 3)) ∞ :=
  cylinderReferenceCopy.equiv.symm.toPartialDiffeomorph.trans
    (finiteInitialPolar O a L hfit)

theorem cylinderReferenceInitialMap_apply (O : (EuclideanSpace ℝ (Fin 3)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3))) (a L : ℝ)
    (hfit : transitionEnd + L ≤ a) (q : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q) :
    cylinderReferenceInitialMap O a L hfit q =
      StandardCap.initialPolarDiffeomorph O a (cylinderReferenceCopy.equiv.symm q) := by
  rw [cylinderReferenceInitialMap, PartialDiffeomorph.trans_toPartialEquiv,
    OpenPartialHomeomorph.trans_toPartialEquiv, PartialEquiv.trans_apply]
  rfl

theorem cylinderReferenceInitialMap_symm_apply (O : (EuclideanSpace ℝ (Fin 3)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3))) (a L : ℝ)
    (hfit : transitionEnd + L ≤ a) (x : (EuclideanSpace ℝ (Fin 3))) :
    (cylinderReferenceInitialMap O a L hfit).symm x =
      cylinderReferenceCopy.equiv ((StandardCap.initialPolarDiffeomorph O a).symm x) := by
  rw [cylinderReferenceInitialMap, PartialDiffeomorph.symm_toPartialEquiv,
    PartialDiffeomorph.trans_toPartialEquiv]
  change ((cylinderReferenceCopy.equiv.symm.toPartialDiffeomorph.toOpenPartialHomeomorph.trans
    (finiteInitialPolar O a L hfit).toOpenPartialHomeomorph).symm :
      (EuclideanSpace ℝ (Fin 3)) → cylinderReferenceCopy.Q) x = _
  rw [OpenPartialHomeomorph.coe_trans_symm]
  rfl

theorem cylinderReferenceInitialMap_source (O : (EuclideanSpace ℝ (Fin 3)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3))) (a L : ℝ)
    (hfit : transitionEnd + L ≤ a) :
    (cylinderReferenceInitialMap O a L hfit).source =
      (cylinderReferenceOpenCylinder L : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q) := by
  ext q
  change (q ∈ (univ : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q) ∧ cylinderReferenceCopy.equiv.symm q ∈ openCylinder L) ↔
    cylinderReferenceCopy.equiv.symm q ∈ openCylinder L
  simp only [mem_univ, true_and]

theorem cylinderReferenceInitialMap_target (O : (EuclideanSpace ℝ (Fin 3)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3))) (a L : ℝ)
    (hfit : transitionEnd + L ≤ a) :
    (cylinderReferenceInitialMap O a L hfit).target =
      (StandardCap.initialCylinderImage O a L hfit : Set (EuclideanSpace ℝ (Fin 3))) := by
  ext x
  change (x ∈ (StandardCap.initialCylinderImage O a L hfit : Set (EuclideanSpace ℝ (Fin 3))) ∧
    (StandardCap.initialPolarDiffeomorph O a).symm x ∈ (univ : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.C)) ↔
      x ∈ (StandardCap.initialCylinderImage O a L hfit : Set (EuclideanSpace ℝ (Fin 3)))
  simp only [mem_univ, and_true]

theorem cylinderReferenceInitialMap_target_shell (O : (EuclideanSpace ℝ (Fin 3)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3))) (a L : ℝ)
    (hfit : transitionEnd + L ≤ a) :
    (cylinderReferenceInitialMap O a L hfit).target =
      {x : (EuclideanSpace ℝ (Fin 3)) | a - L < ‖x‖ ∧ ‖x‖ < a + L} := by
  rw [cylinderReferenceInitialMap_target, StandardCap.initialCylinderImage_eq_shell]

private theorem cylinderReferenceInitialMap_mfderiv (O : (EuclideanSpace ℝ (Fin 3)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3))) (a L : ℝ)
    (hfit : transitionEnd + L ≤ a) (q : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q)
    (hq : q ∈ cylinderReferenceOpenCylinder L) (v : TangentSpace (𝓡 3) q) :
    mfderiv (𝓡 3) (𝓡 3) (cylinderReferenceInitialMap O a L hfit) q v =
      mfderiv DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.CylinderModel (𝓡 3) (StandardCap.initialPolarDiffeomorph O a) (cylinderReferenceCopy.equiv.symm q)
        (mfderiv (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.CylinderModel cylinderReferenceCopy.equiv.symm q v) := by
  change mfderiv (𝓡 3) (𝓡 3)
    (StandardCap.initialPolarDiffeomorph O a ∘ cylinderReferenceCopy.equiv.symm) q v = _
  rw [mfderiv_comp q
    ((StandardCap.initialPolarDiffeomorph O a).mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0)
      (finiteCylinder_subset_polar_source O hfit hq))
    (cylinderReferenceCopy.equiv.symm.contMDiff.mdifferentiableAt (by decide)),
    ContinuousLinearMap.comp_apply]

theorem cylinderReferenceInitialMap_metric_inner (O : (EuclideanSpace ℝ (Fin 3)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3))) (a L : ℝ)
    (hfit : transitionEnd + L ≤ a) (q : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q)
    (hq : q ∈ cylinderReferenceOpenCylinder L) (v w : TangentSpace (𝓡 3) q) :
    Neck.metric.inner (cylinderReferenceInitialMap O a L hfit q)
      (mfderiv (𝓡 3) (𝓡 3) (cylinderReferenceInitialMap O a L hfit) q v)
      (mfderiv (𝓡 3) (𝓡 3) (cylinderReferenceInitialMap O a L hfit) q w) =
        cylinderReferenceMetric.inner q v w := by
  let Ψ := cylinderReferenceInitialMap O a L hfit
  let p := cylinderReferenceCopy.equiv.symm q
  let dv := mfderiv (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.CylinderModel cylinderReferenceCopy.equiv.symm q v
  let dw := mfderiv (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.CylinderModel cylinderReferenceCopy.equiv.symm q w
  have hv := cylinderReferenceInitialMap_mfderiv O a L hfit q hq v
  have hw := cylinderReferenceInitialMap_mfderiv O a L hfit q hq w
  have htup :
      ((Ψ q : (EuclideanSpace ℝ (Fin 3))), (mfderiv (𝓡 3) (𝓡 3) Ψ q v : (EuclideanSpace ℝ (Fin 3))),
        (mfderiv (𝓡 3) (𝓡 3) Ψ q w : (EuclideanSpace ℝ (Fin 3)))) =
      ((StandardCap.initialPolarDiffeomorph O a p : (EuclideanSpace ℝ (Fin 3))),
        (mfderiv DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.CylinderModel (𝓡 3) (StandardCap.initialPolarDiffeomorph O a) p dv : (EuclideanSpace ℝ (Fin 3))),
        (mfderiv DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.CylinderModel (𝓡 3) (StandardCap.initialPolarDiffeomorph O a) p dw : (EuclideanSpace ℝ (Fin 3)))) :=
    Prod.ext (cylinderReferenceInitialMap_apply O a L hfit q) (Prod.ext hv hw)
  have hs := congrArg (fun z : (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) =>
    Neck.metric.inner z.1 z.2.1 z.2.2) htup
  have hi := StandardCap.initialPolarDiffeomorph_metric_inner O a p
    (by dsimp only [p]; linarith [hq.1]) dv dw
  exact hs.trans (hi.trans (cylinderReferenceMetric_inner q v w).symm)

theorem cylinderReferenceInitialMap_pullback (O : (EuclideanSpace ℝ (Fin 3)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3))) (a L : ℝ)
    (hfit : transitionEnd + L ≤ a) :
    let Ψ := cylinderReferenceInitialMap O a L hfit
    let U := cylinderReferenceOpenCylinder L
    let hU : (U : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q) ⊆ Ψ.source :=
      (cylinderReferenceInitialMap_source O a L hfit).symm.subset
    let V : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Ψ '' (U : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q), image_opens_isOpen Ψ hU⟩
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (Neck.metric.restrictOpen V)
      (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Ψ hU) = cylinderReferenceMetric.restrictOpen U := by
  let Ψ := cylinderReferenceInitialMap O a L hfit
  let U : Opens DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q := cylinderReferenceOpenCylinder L
  have hU : (U : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q) ⊆ Ψ.source :=
    (cylinderReferenceInitialMap_source O a L hfit).symm.subset
  let V : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Ψ '' (U : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q), image_opens_isOpen Ψ hU⟩
  let e : U ≃ₘ⟮𝓡 3, 𝓡 3⟯ V := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Ψ hU
  have h : DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (Neck.metric.restrictOpen V)
      e = cylinderReferenceMetric.restrictOpen U := by
    apply SmoothRiemannianMetric.ext_inner
    intro q v w
    have hv : (mfderiv (𝓡 3) (𝓡 3) e q v : (EuclideanSpace ℝ (Fin 3))) =
        mfderiv (𝓡 3) (𝓡 3) Ψ q.val v :=
      DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Ψ hU q v
    have hw : (mfderiv (𝓡 3) (𝓡 3) e q w : (EuclideanSpace ℝ (Fin 3))) =
        mfderiv (𝓡 3) (𝓡 3) Ψ q.val w :=
      DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Ψ hU q w
    have hs := congrArg₂ (fun u z : (EuclideanSpace ℝ (Fin 3)) =>
      Neck.metric.inner (Ψ q.val) u z) hv hw
    have hi := cylinderReferenceInitialMap_metric_inner O a L hfit q.val q.property v w
    have hp := DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner
      (Neck.metric.restrictOpen V) e q v w
    exact hp.trans (hs.trans hi)
  exact h

theorem cylinderReferenceInitialMap_image (O : (EuclideanSpace ℝ (Fin 3)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3))) (a L : ℝ)
    (hfit : transitionEnd + L ≤ a) :
    cylinderReferenceInitialMap O a L hfit '' (cylinderReferenceOpenCylinder L : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q) =
      (StandardCap.initialCylinderImage O a L hfit : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [← cylinderReferenceInitialMap_source O a L hfit]
  exact (cylinderReferenceInitialMap O a L hfit).toPartialEquiv.image_source_eq_target.trans
    (cylinderReferenceInitialMap_target O a L hfit)

theorem cylinderReferenceInitialMap_pointed_of_distance (x : (EuclideanSpace ℝ (Fin 3))) (L : ℝ) (hL : 0 < L)
    (hx : transitionEnd + L ≤
      (riemannianEDistOf Neck.metric 0 x).toReal) :
    ∃ hfit : transitionEnd + L ≤ ‖x‖,
      cylinderPointedReference.basepoint ∈
        (cylinderReferenceInitialMap (StandardCap.pointedInitialRotation x) ‖x‖ L hfit).source ∧
      cylinderReferenceInitialMap (StandardCap.pointedInitialRotation x) ‖x‖ L hfit
        cylinderPointedReference.basepoint = x := by
  have hfit : transitionEnd + L ≤ ‖x‖ := by rwa [StandardCap.distance_zero] at hx
  refine ⟨hfit, ?_, ?_⟩
  · rw [cylinderReferenceInitialMap_source]
    exact cylinderReferenceOpenCylinder_basepoint_mem hL
  · change cylinderReferenceInitialMap (StandardCap.pointedInitialRotation x) ‖x‖ L hfit
      (cylinderReferenceCopy.equiv (spherePoint, 0)) = x
    rw [cylinderReferenceInitialMap_apply]
    rw [cylinderReferenceCopy.equiv.symm_apply_apply]
    exact StandardCap.pointedInitialRotation_center x

end DifferentialGeometry.RicciFlow

end
