module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Topology.Constructions
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import DifferentialGeometry.Geometry.Metric.SourceTangent
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothExtension
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDiskTrace

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N]

theorem exists_open_inter_boundary_image_eq {f : M → N} (hf : Topology.IsEmbedding f)
    {F : Set M} (hFsub : F ⊆ I.boundary M)
    (hF : IsOpen (Subtype.val ⁻¹' F : Set (I.boundary M))) :
    ∃ O : Set N, IsOpen O ∧ O ∩ f '' (I.boundary M) = f '' F := by
  obtain ⟨U, hU, hUF⟩ := isOpen_induced_iff.1 hF
  obtain ⟨O, hO, hOU⟩ := hf.isInducing.isOpen_iff.1 hU
  refine ⟨O, hO, ?_⟩
  ext z
  constructor
  · rintro ⟨hzO, p, hp, rfl⟩
    have hpU : p ∈ U := by
      rw [← hOU]
      exact hzO
    have hpF : p ∈ F := by
      have h : (⟨p, hp⟩ : I.boundary M) ∈ Subtype.val ⁻¹' U := hpU
      rw [hUF] at h
      exact h
    exact ⟨p, hpF, rfl⟩
  · rintro ⟨p, hpF, rfl⟩
    have hp : p ∈ I.boundary M := hFsub hpF
    refine ⟨?_, p, hp, rfl⟩
    have hpU : p ∈ U := by
      have h : (⟨p, hp⟩ : I.boundary M) ∈ Subtype.val ⁻¹' U := by
        rw [hUF]
        exact hpF
      exact h
    have : p ∈ f ⁻¹' O := by
      rw [hOU]
      exact hpU
    exact this

namespace Topology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem isSmoothEmbeddedLoop_diskBoundary_of_isEmbedding
    {u : C(closedDisk, M)} {U : ℂ → M}
    (hu : Topology.IsEmbedding u)
    (hU : Geometry.SmoothDiskExtension (E := E) u U)
    (himm : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z)) :
    Geometry.IsSmoothEmbeddedLoop (E := E) (diskTrace u) := by
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞
      (fun t : ℝ => diskTrace u (t : loopCircle)) :=
    (Geometry.SmoothDiskExtension.smoothUpToBoundary hU).trace
  obtain ⟨heq, N, hN, hDN, hUs⟩ := hU
  have hboundary : Topology.IsEmbedding diskBoundary := by
    apply Topology.IsEmbedding.of_comp diskBoundary.continuous continuous_subtype_val
    change Topology.IsEmbedding (fun θ : loopCircle => (AddCircle.toCircle θ : ℂ))
    have heq' :
        (fun θ : loopCircle => (AddCircle.toCircle θ : ℂ)) =
          (Subtype.val : Circle → ℂ) ∘
            (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero) := by
      funext θ
      exact congrArg Subtype.val
        (AddCircle.homeomorphCircle_apply one_ne_zero θ).symm
    rw [heq']
    exact Topology.IsEmbedding.subtypeVal.comp
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).isEmbedding
  refine ⟨hsmooth, ?_, ?_⟩
  · simpa [diskTrace] using hu.comp hboundary
  · intro t
    let b : ℝ → ℂ := fun s => circleMap 0 1 (2 * Real.pi * s)
    have hb (s : ℝ) : b s = (diskBoundary (s : loopCircle) : ℂ) := by
      simp [b, circleMap, diskBoundary_coe]
    have hbmem (s : ℝ) : b s ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [hb]
      exact (diskBoundary (s : loopCircle)).property
    have htrace' : U ∘ b = fun s : ℝ => u (diskBoundary (s : loopCircle)) := by
      funext s
      rw [Function.comp_apply, hb s]
      exact heq (diskBoundary (s : loopCircle))
    have hbder : HasDerivAt b
        ((2 * Real.pi) • (circleMap 0 1 (2 * Real.pi * t) * Complex.I)) t := by
      have hscale : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      exact (hasDerivAt_circleMap 0 1 (2 * Real.pi * t)).scomp t hscale
    have hUt : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (b t) :=
      (hUs.contMDiffAt (hN.mem_nhds (hDN (hbmem t)))).mdifferentiableAt (by simp)
    have hv := congrArg
      (fun p : TangentBundle (𝓘(ℝ, E)) M => (p.2 : E))
      (Geometry.tangent_velocity_comp hUt hbder.differentiableAt)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (U ∘ b) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (b t) (deriv b t) at hv
    erw [htrace', hbder.deriv] at hv
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      (fun s : ℝ => u (diskBoundary (s : loopCircle))) t (1 : ℝ) ≠ 0
    intro hzero
    have hvec : (2 * Real.pi) •
        (circleMap 0 1 (2 * Real.pi * t) * Complex.I) = (0 : ℂ) :=
      (himm _ (hbmem t)) (hv.symm.trans (hzero.trans (map_zero _).symm))
    have hcircle : circleMap 0 1 (2 * Real.pi * t) ≠ (0 : ℂ) :=
      circleMap_ne_center one_ne_zero
    exact (smul_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      (mul_ne_zero hcircle Complex.I_ne_zero)) hvec

end Topology

end DifferentialGeometry
