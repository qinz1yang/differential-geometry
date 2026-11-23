module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusCircleChart
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function _root_.Metric Bundle
open scoped Manifold ContDiff Topology ENNReal

open DifferentialGeometry.FlatTorus

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

section Lines

variable (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {R : ℝ} (hR : 0 < R) {β : ℕ → ℝ} (hβ2 : 0 < β 2)
  (hβ2s : β 2 ≤ 1 / 10 ^ 7) (hLp : 8 * R / β 2 ≤ FlatTorus.planePeriod Λ)

include hR hβ2 hβ2s hLp in
theorem mem_ellDom_of_norm_lt (j : DifferentialGeometry.FlatTorus.Tor Λ) {y : E3}
    (hy : ‖y - torLift Λ j‖ < 4 * 10 ^ 7 * R) :
    y ∈ ellDom Λ (torLift Λ j) := by
  have hLp' := torLp_ge Λ hR hβ2 hβ2s hLp
  change ‖FlatTorus.planeL (y - torLift Λ j)‖ < _
  have := FlatTorus.norm_planeL_le (y - torLift Λ j)
  linarith

include hR hβ2 hβ2s hLp in
theorem torEta_line (j : DifferentialGeometry.FlatTorus.Tor Λ) (xt v : E3) {D : ℝ} (hD0 : 0 ≤ D)
    (hx : ‖xt - torLift Λ j‖ < 200 * R) (hv : ‖v‖ = R) (hD : D < 2010200) :
    torEta Λ R j (DifferentialGeometry.FlatTorus.torPi Λ (xt + D • v)) - torEta Λ R j (DifferentialGeometry.FlatTorus.torPi Λ xt) =
      D • (R⁻¹ • FlatTorus.planeL v) := by
  have hDv : ‖D • v‖ ≤ 2010200 * R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hD0, hv]
    exact mul_le_mul_of_nonneg_right hD.le hR.le
  have hx' := mem_ellDom_of_norm_lt Λ hR hβ2 hβ2s hLp j (y := xt) (by linarith)
  have hy' := mem_ellDom_of_norm_lt Λ hR hβ2 hβ2s hLp j (y := xt + D • v) (by
    have := norm_add_le (xt - torLift Λ j) (D • v)
    rw [show xt + D • v - torLift Λ j = xt - torLift Λ j + D • v by abel]
    linarith)
  rw [torEta, torEta, ell_torPi Λ hx', ell_torPi Λ hy', ← smul_sub,
    ← map_sub, show xt + D • v - torLift Λ j - (xt - torLift Λ j) = D • v by abel,
    map_smul, smul_comm]

include hR hβ2 hβ2s hLp in
theorem mfderiv_torEta (j : DifferentialGeometry.FlatTorus.Tor Λ) (xt : E3) (hx : ‖xt - torLift Λ j‖ < 200 * R)
    (u : E3) :
    mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (torEta Λ R j) (DifferentialGeometry.FlatTorus.torPi Λ xt)
      (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) xt u) = R⁻¹ • FlatTorus.planeL u := by
  have hmem := mem_ellDom_of_norm_lt Λ hR hβ2 hβ2s hLp j (y := xt) (by linarith)
  have hell : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (ell Λ (torLift Λ j))
      (DifferentialGeometry.FlatTorus.torPi Λ xt) :=
    ((contMDiffOn_ell Λ (torLift Λ j)).contMDiffAt
      ((isOpen_image_ellDom Λ (torLift Λ j)).mem_nhds ⟨xt, hmem, rfl⟩)).mdifferentiableAt
      (by simp)
  have hpi : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) xt :=
    ((DifferentialGeometry.FlatTorus.contMDiff_torPi Λ) xt).mdifferentiableAt (by simp)
  have hev : (ell Λ (torLift Λ j) ∘ DifferentialGeometry.FlatTorus.torPi Λ) =ᶠ[nhds xt]
      fun z : E3 => FlatTorus.planeL (z - torLift Λ j) := by
    filter_upwards [(isOpen_lt (FlatTorus.planeL.continuous.comp (continuous_id.sub continuous_const)).norm continuous_const).mem_nhds hmem] with z hz
    exact ell_torPi Λ hz
  have hcomp := mfderiv_comp xt hell hpi
  have hD : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (ell Λ (torLift Λ j) ∘ DifferentialGeometry.FlatTorus.torPi Λ) xt =
      (FlatTorus.planeL : E3 →L[ℝ] ℝ²) := by
    rw [hev.mfderiv_eq, mfderiv_eq_fderiv]
    exact ((FlatTorus.planeL.hasFDerivAt.comp xt
      ((hasFDerivAt_id xt).sub_const (torLift Λ j)))).fderiv
  have h1 := DFunLike.congr_fun hcomp u
  rw [hD] at h1
  have hscalar :
      mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (torEta Λ R j) (DifferentialGeometry.FlatTorus.torPi Λ xt) =
        R⁻¹ • mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²)
          (ell Λ (torLift Λ j)) (DifferentialGeometry.FlatTorus.torPi Λ xt) :=
    const_smul_mfderiv hell R⁻¹
  exact (DFunLike.congr_fun hscalar
    (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) xt u)).trans
    (congrArg (fun a : ℝ² => R⁻¹ • a) h1).symm

end Lines

end DifferentialGeometry.Geometry.Collapse
