module

public import DifferentialGeometry.Topology.ThreeManifold.StandardSphere.CliffordCoordinates.Basic
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing
public import DifferentialGeometry.Topology.ThreeManifold.StandardSphere
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import DifferentialGeometry.Topology.ThreeManifold.StandardSphere.Clifford
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold
universe u

attribute [local instance 1001] EuclideanSpace.instFactEqNatFinrankFin finrank_real_complex_fact'

theorem isOpen_signedCollarSource : IsOpen signedCollarSource :=
  (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)

def cliffordSeam : PartialDiffeomorph signedCollarModel (𝓡 3) (Torus × ℝ) SphereCarrier.{u} ∞ where
  toFun := cliffordSeamMap
  invFun := cliffordSeamInv
  source := signedCollarSource
  target := cliffordSeamTarget
  map_source' := by
    intro p hp
    refine ⟨?_, ?_⟩
    · rw [sphereFirst_cliffordSeamMap]
      exact smul_ne_zero (seamFirst_pos hp.1).ne' (Circle.coe_ne_zero _)
    · rw [sphereSecond_cliffordSeamMap]
      exact smul_ne_zero (seamSecond_pos hp.2).ne' (Circle.coe_ne_zero _)
  map_target' := fun p hp => cliffordHeight_mem_Ioo hp
  left_inv' := by
    intro p hp
    obtain ⟨⟨v, w⟩, s⟩ := p
    have hs : seamClamp s = s := seamClamp_of_mem hp.1.le hp.2.le
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact unitOf_smul (seamFirst_pos hp.1) v
    · exact unitOf_smul (seamSecond_pos hp.2) w
    · change cliffordHeight (cliffordSeamMap (((v, w), s) : Torus × ℝ)) = s
      rw [cliffordHeight_cliffordSeamMap, hs]
  right_inv' := by
    intro p hp
    apply sphere_ext
    · change seamFirst (cliffordHeight p) • (unitOf (sphereFirst p) : ℂ) = sphereFirst p
      rw [seamFirst_cliffordHeight hp, norm_smul_unitOf]
    · change seamSecond (cliffordHeight p) • (unitOf (sphereSecond p) : ℂ) = sphereSecond p
      rw [seamSecond_cliffordHeight hp, norm_smul_unitOf]
  open_source := isOpen_signedCollarSource
  open_target := isOpen_cliffordSeamTarget
  contMDiffOn_toFun := by
    have hsnd : ContMDiffOn signedCollarModel 𝓘(ℝ, ℝ) ∞ (fun p : Torus × ℝ => p.2)
        signedCollarSource := contMDiff_snd.contMDiffOn
    refine contMDiffOn_of_sphereFirst_sphereSecond isOpen_signedCollarSource ?_ ?_
    · simp only [sphereFirst_cliffordSeamMap]
      exact contMDiffOn_smul_of_real
        (contDiffOn_seamFirst.contMDiffOn.comp hsnd (fun p hp => hp))
        (contMDiff_circle_coe.comp (contMDiff_fst.comp contMDiff_fst)).contMDiffOn
    · simp only [sphereSecond_cliffordSeamMap]
      exact contMDiffOn_smul_of_real
        (contDiffOn_seamSecond.contMDiffOn.comp hsnd (fun p hp => hp))
        (contMDiff_circle_coe.comp (contMDiff_snd.comp contMDiff_fst)).contMDiffOn
  contMDiffOn_invFun := by
    refine ContMDiffOn.prodMk (ContMDiffOn.prodMk ?_ ?_) contMDiff_cliffordHeight.contMDiffOn
    · exact contMDiffOn_unitOf.comp contMDiff_sphereFirst.contMDiffOn (fun p hp => hp.1)
    · exact contMDiffOn_unitOf.comp contMDiff_sphereSecond.contMDiffOn (fun p hp => hp.2)

theorem cliffordSeam_apply (p : Torus × ℝ) : cliffordSeam.{u} p = cliffordSeamMap p := rfl

theorem cliffordSeam_source : cliffordSeam.{u}.source = signedCollarSource := rfl

theorem cliffordSeam_target : cliffordSeam.{u}.target = cliffordSeamTarget := rfl

theorem cliffordHeight_regular (p : SphereCarrier.{u}) (hp : cliffordHeight p = 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) cliffordHeight p ≠ 0 := by
  have hmem : p ∈ cliffordSeamTarget := by
    have h₁ := norm_sphereFirst_sq_eq p
    have h₂ := norm_sphereSecond_sq_eq p
    rw [hp] at h₁ h₂
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h, norm_zero] at h₁
      norm_num at h₁
    · rw [h, norm_zero] at h₂
      norm_num at h₂
  let t := cliffordSeamInv p
  have ht : t ∈ cliffordSeam.{u}.source := cliffordSeam.{u}.map_target hmem
  have hpt : cliffordSeam.{u} t = p := cliffordSeam.{u}.right_inv hmem
  intro hzero
  have heq : (cliffordHeight ∘ cliffordSeam.{u}) =ᶠ[𝓝 t] Prod.snd := by
    filter_upwards [cliffordSeam.{u}.open_source.mem_nhds ht] with q hq
    change cliffordHeight (cliffordSeamMap q) = q.2
    rw [cliffordHeight_cliffordSeamMap, seamClamp_of_mem hq.1.le hq.2.le]
  have hz : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) cliffordHeight (cliffordSeam.{u} t) = 0 := by
    rw [hpt]
    exact hzero
  have hcomp := mfderiv_comp t
    (contMDiff_cliffordHeight.mdifferentiableAt (by simp) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ)
      cliffordHeight (cliffordSeam.{u} t))
    (cliffordSeam.{u}.mdifferentiableAt (by simp) ht)
  rw [heq.mfderiv_eq, mfderiv_snd, hz, ContinuousLinearMap.zero_comp] at hcomp
  have h1 := DFunLike.congr_fun hcomp ((0 : TangentSpace torusModel t.1), (1 : ℝ))
  have h2 : (1 : ℝ) = 0 := h1
  norm_num at h2

end DifferentialGeometry.Topology.ThreeManifold
