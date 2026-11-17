module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Geometry.Manifold.Immersion
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Product
public import DifferentialGeometry.Analysis.Calculus.Inverse.LocalDiffeomorph
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1NecksProfiles
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1NecksSlices
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalSplitting

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance diskChartsNeckCoordinates : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance diskSmoothNeckCoordinates : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

local instance diskChartsSuccNeckCoordinates :
    ChartedSpace (EuclideanHalfSpace (1 + 1)) (ClosedCell (1 + 1)) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

def planePolar : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
    ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ) (Circle × (ℝ × ℝ)) ∞ where
  toFun q := (planeUnit q.1, (‖q.1‖, q.2))
  invFun p := (p.2.1 • planeOfCircle p.1, p.2.2)
  source := {q | q.1 ≠ 0}
  target := {p | 0 < p.2.1}
  map_source' q hq := by
    change 0 < ‖q.1‖
    exact norm_pos_iff.mpr hq
  map_target' p hp := by
    change p.2.1 • planeOfCircle p.1 ≠ 0
    exact smul_ne_zero (ne_of_gt hp) (by
      intro h0
      have := norm_planeOfCircle_eq_one p.1
      rw [h0, norm_zero] at this
      exact zero_ne_one this)
  left_inv' q hq := by
    change (‖q.1‖ • planeOfCircle (planeUnit q.1), q.2) = q
    rw [norm_smul_planeOfCircle_planeUnit hq]
  right_inv' p hp := by
    have hp' : 0 < p.2.1 := hp
    change (planeUnit (p.2.1 • planeOfCircle p.1), (‖p.2.1 • planeOfCircle p.1‖, p.2.2)) = p
    rw [planeUnit_smul_planeOfCircle hp', norm_smul, norm_planeOfCircle_eq_one, mul_one,
      Real.norm_of_nonneg hp'.le]
  open_source := isOpen_ne.preimage continuous_fst
  open_target := isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  contMDiffOn_toFun := by
    have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 1) ∞
        (fun q : EuclideanSpace ℝ (Fin 2) × ℝ => planeUnit q.1) {q | q.1 ≠ 0} :=
      contMDiffOn_planeUnit.comp contDiff_fst.contMDiff.contMDiffOn (fun q hq => hq)
    have h2 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun q : EuclideanSpace ℝ (Fin 2) × ℝ => (‖q.1‖, q.2)) {q | q.1 ≠ 0} := by
      intro q hq
      exact (((contDiffAt_norm ℝ hq).comp q contDiffAt_fst).prodMk
        contDiffAt_snd).contMDiffAt.contMDiffWithinAt
    exact h1.prodMk h2
  contMDiffOn_invFun := by
    have hpl : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun p : Circle × (ℝ × ℝ) => planeOfCircle p.1) :=
      Complex.orthonormalBasisOneI.repr.contDiff.contMDiff.comp
        (contMDiff_circle_coe.comp contMDiff_fst)
    exact ((contDiff_fst.contMDiff.comp contMDiff_snd).smul hpl).prodMk_space
      (contDiff_snd.contMDiff.comp contMDiff_snd) |>.contMDiffOn

theorem planePolar_apply (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    planePolar q = (planeUnit q.1, (‖q.1‖, q.2)) :=
  rfl

theorem planePolar_source : planePolar.source = {q | q.1 ≠ 0} :=
  rfl

theorem isLocalDiffeomorphAt_rimCoord {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ x, 0 < deriv f x) (p : Circle × (ℝ × ℝ)) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) ∞
      (Prod.map id (Prod.map (fun r : ℝ => f (8 * (r - 1))) id)) p :=
  ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.1).prodMap
    (DifferentialGeometry.Analysis.isLocalDiffeomorphAt_prodMap_of_pos_deriv hf hfd p.2)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
