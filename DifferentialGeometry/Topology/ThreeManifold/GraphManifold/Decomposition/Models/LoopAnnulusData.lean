module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ArcAnnulus
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopArcSublevel

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Metric Manifold DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def loopBallAnnulusNative (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
    Set.Icc (0 : ℝ) 1) : SphereCarrier.{0} :=
  loopBallAnnulus (Surface.sphereTwoCircleHomeomorph q.1,q.2)

theorem loopBallAnnulusNative_continuous : Continuous loopBallAnnulusNative :=
  loopBallAnnulus_continuous.comp
    ((Surface.sphereTwoCircleHomeomorph.continuous.comp continuous_fst).prodMk continuous_snd)

theorem loopBallAnnulusNative_injective : Function.Injective loopBallAnnulusNative := by
  intro q r he
  have hp := loopBallAnnulus_injective he
  apply Prod.ext
  · exact Surface.sphereTwoCircleHomeomorph.injective (congrArg Prod.fst hp)
  · exact congrArg (fun v : Circle × Set.Icc (0 : ℝ) 1 => v.2) hp

theorem loopBallAnnulusNative_range :
    Set.range loopBallAnnulusNative = Set.range loopBallAnnulus := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨(Surface.sphereTwoCircleHomeomorph q.1,q.2),rfl⟩
  · rintro ⟨⟨θ,t⟩,rfl⟩
    exact ⟨(Surface.sphereTwoCircleHomeomorph.symm θ,t),
      congrArg (fun θ' : Circle => loopBallAnnulus (θ',t))
        (Surface.sphereTwoCircleHomeomorph.apply_symm_apply θ)⟩

theorem loopBallAnnulusNative_projection (q : Metric.sphere
    (0 : EuclideanSpace ℝ (Fin 2)) 1 × Set.Icc (0 : ℝ) 1) :
    ∃ hd : loopBallAnnulusNative q ∈ loopCircleDomain,
      loopCircleProjection ⟨loopBallAnnulusNative q,hd⟩ = loopBallArcBase q.2 :=
  ⟨loopBallAnnulus_domain (Surface.sphereTwoCircleHomeomorph q.1) q.2,
    loopBallAnnulus_projection (Surface.sphereTwoCircleHomeomorph q.1) q.2⟩

theorem loopBallAnnulusNative_end (b : Bool) :
    loopBallAnnulusNative '' {q | q.2 = iccEnd b} =
      Set.range (fun θ : Circle => loopBallAnnulus (θ,iccEnd b)) := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨Surface.sphereTwoCircleHomeomorph q.1,
      (congrArg (fun t : Set.Icc (0 : ℝ) 1 =>
        loopBallAnnulus (Surface.sphereTwoCircleHomeomorph q.1,t)) hq).symm⟩
  · rintro ⟨θ,rfl⟩
    exact ⟨(Surface.sphereTwoCircleHomeomorph.symm θ,iccEnd b),rfl,
      congrArg (fun θ' : Circle => loopBallAnnulus (θ',iccEnd b))
        (Surface.sphereTwoCircleHomeomorph.apply_symm_apply θ)⟩

theorem loopBallAnnulus_projection_range :
    Set.range loopBallAnnulus = loopCircleLift (Set.range loopBallArcBase) := by
  ext p
  constructor
  · rintro ⟨⟨θ,t⟩,rfl⟩
    refine ⟨⟨loopBallAnnulus (θ,t),loopBallAnnulus_domain θ t⟩,?_,rfl⟩
    exact ⟨t,(loopBallAnnulus_projection θ t).symm⟩
  · rintro ⟨q,⟨t,ht⟩,he⟩
    have hf : p ∈ loopCircleLift {loopBallArcBase t} := ⟨q,ht.symm,he⟩
    rw [← loopBallAnnulus_fibre t] at hf
    obtain ⟨u,_,hup⟩ := hf
    exact ⟨u,hup⟩

theorem loopBallAnnulusNative_region (q : Metric.sphere
    (0 : EuclideanSpace ℝ (Fin 2)) 1 × Set.Icc (0 : ℝ) 1) :
    loopBallAnnulusNative q ∈ loopCircleRegion := by
  let θ := Surface.sphereTwoCircleHomeomorph q.1
  refine ⟨⟨loopBallAnnulusNative q,loopBallAnnulus_domain θ q.2⟩,?_,rfl⟩
  change loopCircleProjection ⟨loopBallAnnulus (θ,q.2),loopBallAnnulus_domain θ q.2⟩
    ∈ loopCircleCornerBase
  exact (loopBallAnnulus_projection θ q.2).symm ▸ loopBallArcBase_cornerBase q.2

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
