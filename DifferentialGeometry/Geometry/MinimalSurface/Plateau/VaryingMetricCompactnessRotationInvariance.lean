module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.Rotation
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Manifold
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]

def loopShift (d : ℝ) : C(loopCircle, loopCircle) :=
  ⟨fun t => t + (d : loopCircle), continuous_id.add continuous_const⟩

theorem isWeaklyMonotoneOnce_loopShift (d : ℝ) :
    DifferentialGeometry.Topology.LoopSpace.IsWeaklyMonotoneOnce (loopShift d) := by
  refine ⟨fun t => t + d, continuous_id.add continuous_const, fun t => ?_,
    Or.inl ⟨fun a b hab => by linarith, fun t => by ring⟩⟩
  change ((t + d : ℝ) : loopCircle) = (t : loopCircle) + (d : loopCircle)
  rfl

theorem rotation_exp_neg_cancel (d : ℝ) (z : ℂ) :
    rotation (Circle.exp (2 * Real.pi * -d)) (rotation (Circle.exp (2 * Real.pi * d)) z) = z := by
  rw [rotation_apply, rotation_apply, ← mul_assoc, Circle.coe_exp, Circle.coe_exp,
    ← Complex.exp_add]
  have h : (↑(2 * Real.pi * -d) * Complex.I + ↑(2 * Real.pi * d) * Complex.I : ℂ) = 0 := by
    push_cast
    ring
  rw [h, Complex.exp_zero, one_mul]

theorem rotation_exp_cancel_neg (d : ℝ) (z : ℂ) :
    rotation (Circle.exp (2 * Real.pi * d)) (rotation (Circle.exp (2 * Real.pi * -d)) z) = z := by
  have h := rotation_exp_neg_cancel (-d) z
  rwa [neg_neg] at h

theorem rotatedDiskMap_rotatedDiskMap_neg (w : C(closedDisk, N)) (d : ℝ) :
    MinimalSurface.Plateau.Energy.rotatedDiskMap (MinimalSurface.Plateau.Energy.rotatedDiskMap w (Circle.exp (2 * Real.pi * -d)))
      (Circle.exp (2 * Real.pi * d)) = w := by
  ext z
  rw [MinimalSurface.Plateau.Energy.rotatedDiskMap_apply, MinimalSurface.Plateau.Energy.rotatedDiskMap_apply]
  congr 1
  apply Subtype.ext
  exact rotation_exp_neg_cancel d z

theorem rotated_local_quasi_min (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (γ : freeLoop N)
    (u : C(closedDisk, N)) {Λ : ℝ}
    (hqm : ∀ (c : ℂ) (s : ℝ) (w : C(closedDisk, N)) (Lw : ℝ≥0),
      (∀ z z', riemannianEDistOf g (w z) (w z') ≤ (Lw : ℝ≥0∞) * edist z z') →
      DiskWeakJordanTrace γ w → (∀ z : closedDisk, s ≤ dist (z : ℂ) c → w z = u z) →
      (∫ z in closedBall (0 : ℂ) 1 ∩ closedBall c s,
        diskMapEnergyDensity g (diskExtension u) z) ≤
        Λ * ∫ z in closedBall (0 : ℂ) 1 ∩ closedBall c s,
          diskMapEnergyDensity g (diskExtension w) z) (d : ℝ) :
    ∀ (c : ℂ) (s : ℝ) (w : C(closedDisk, N)) (Lw : ℝ≥0),
      (∀ z z', riemannianEDistOf g (w z) (w z') ≤ (Lw : ℝ≥0∞) * edist z z') →
      DiskWeakJordanTrace γ w →
      (∀ z : closedDisk, s ≤ dist (z : ℂ) c →
        w z = MinimalSurface.Plateau.Energy.rotatedDiskMap u (Circle.exp (2 * Real.pi * d)) z) →
      (∫ z in closedBall (0 : ℂ) 1 ∩ closedBall c s,
        diskMapEnergyDensity g (diskExtension (MinimalSurface.Plateau.Energy.rotatedDiskMap u (Circle.exp (2 * Real.pi * d))))
          z) ≤
        Λ * ∫ z in closedBall (0 : ℂ) 1 ∩ closedBall c s,
          diskMapEnergyDensity g (diskExtension w) z := by
  intro c s w Lw hwL hwΓ hwout
  set ζ := Circle.exp (2 * Real.pi * d) with hζ
  set ζ' := Circle.exp (2 * Real.pi * -d) with hζ'
  set w' := MinimalSurface.Plateau.Energy.rotatedDiskMap w ζ' with hw'
  have hw'L := riemannian_lipschitz_rotatedDiskMap g hwL ζ'
  have hw'Γ : DiskWeakJordanTrace γ w' := by
    obtain ⟨σ, hσ, htr⟩ := hwΓ
    refine ⟨σ.comp (loopShift (-d)), hσ.comp (isWeaklyMonotoneOnce_loopShift (-d)), ?_⟩
    ext θ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    change w' (diskBoundary (t : loopCircle)) = γ (σ ((t : loopCircle) + ((-d : ℝ) : loopCircle)))
    rw [hw', MinimalSurface.Plateau.Energy.rotatedDiskMap_diskBoundary]
    have h := congrArg (fun f : freeLoop N => f ((-d + t : ℝ) : loopCircle)) htr
    change w (diskBoundary ((-d + t : ℝ) : loopCircle)) = γ (σ ((-d + t : ℝ) : loopCircle)) at h
    rw [h]
    congr 2
    rw [add_comm (-d) t]
    rfl
  have hw'out : ∀ z : closedDisk, s ≤ dist (z : ℂ) (rotation ζ c) → w' z = u z := by
    intro z hz
    rw [hw', MinimalSurface.Plateau.Energy.rotatedDiskMap_apply]
    have hd : s ≤ dist (rotation ζ' (z : ℂ)) c := by
      have hiso := (rotation ζ').isometry.dist_eq (z : ℂ) (rotation ζ c)
      rw [hζ', hζ, rotation_exp_neg_cancel] at hiso
      rw [hζ']
      linarith
    rw [hwout _ hd, MinimalSurface.Plateau.Energy.rotatedDiskMap_apply]
    congr 1
    apply Subtype.ext
    exact rotation_exp_cancel_neg d z
  have hmain := hqm (rotation ζ c) s w' Lw hw'L hw'Γ hw'out
  have hpre : rotation ζ ⁻¹' (closedBall (0 : ℂ) 1 ∩ closedBall (rotation ζ c) s) =
      closedBall (0 : ℂ) 1 ∩ closedBall c s := by
    ext z
    simp only [mem_preimage, mem_inter_iff, mem_closedBall, dist_zero_right,
      LinearIsometryEquiv.norm_map, (rotation ζ).isometry.dist_eq]
  have hsub : closedBall (0 : ℂ) 1 ∩ closedBall (rotation ζ c) s ⊆ closedBall (0 : ℂ) 1 :=
    inter_subset_left
  have hu := integral_diskMapEnergyDensity_rotatedDiskMap_preimage g u ζ hsub
  have hw := integral_diskMapEnergyDensity_rotatedDiskMap_preimage g w' ζ hsub
  rw [hpre] at hu hw
  rw [hw', rotatedDiskMap_rotatedDiskMap_neg] at hw
  rw [hu, hw]
  exact hmain

end DifferentialGeometry.Geometry
