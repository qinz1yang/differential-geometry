module

public import DifferentialGeometry.Geometry.Thurston.ScrewLift
import all DifferentialGeometry.Geometry.Thurston.Models.ConeModel
import all DifferentialGeometry.Geometry.Thurston.Models.CoordinateMetrics

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

def planeCrossC (v w : ℂ) : ℝ := v.re * w.im - v.im * w.re

theorem fibreTranslation_isometry (m : DifferentialGeometry.Geometry.ConnectionModel) (s : ℝ) :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric m.coneProfile.metric (DifferentialGeometry.Geometry.fibreTranslation s) =
      m.coneProfile.metric :=
  DifferentialGeometry.Geometry.screwDiffeomorph_isometry _ 0 s

theorem recentre_flat_apply (m : DifferentialGeometry.Geometry.ConnectionModel) (hm : m.baseCurvature ≤ 0)
    (hflat : m.baseCurvature = 0) (v x : DifferentialGeometry.Geometry.ModelCoordinates) :
    DifferentialGeometry.Geometry.recentre m hm v x =
      x + v + DifferentialGeometry.Geometry.fibreShift (-m.connectionCurvature * (v 0 * x 1 - v 1 * x 0) / 2) ∧
    (DifferentialGeometry.Geometry.recentre m hm v).symm x =
      x - v - DifferentialGeometry.Geometry.fibreShift (-m.connectionCurvature * (v 0 * x 1 - v 1 * x 0) / 2) := by
  cases m
  · constructor
    · change DifferentialGeometry.Geometry.shearMap 0 (DifferentialGeometry.Geometry.shearMap (-0) x + (DifferentialGeometry.Geometry.shearMap (-0) v - DifferentialGeometry.Geometry.shearMap (-0) 0)) = _
      ext i; fin_cases i <;> simp [DifferentialGeometry.Geometry.shearMap, DifferentialGeometry.Geometry.ConnectionModel.connectionCurvature]
    · change DifferentialGeometry.Geometry.shearMap 0 (DifferentialGeometry.Geometry.shearMap (-0) x - (DifferentialGeometry.Geometry.shearMap (-0) v - DifferentialGeometry.Geometry.shearMap (-0) 0)) = _
      ext i; fin_cases i <;> simp [DifferentialGeometry.Geometry.shearMap, DifferentialGeometry.Geometry.ConnectionModel.connectionCurvature]
  · norm_num [DifferentialGeometry.Geometry.ConnectionModel.baseCurvature] at hflat
  · norm_num [DifferentialGeometry.Geometry.ConnectionModel.baseCurvature] at hflat
  · constructor
    · change DifferentialGeometry.Geometry.shearMap 1 (DifferentialGeometry.Geometry.coordinateShift .nil (DifferentialGeometry.Geometry.shearMap (-1) 0) (DifferentialGeometry.Geometry.shearMap (-1) v)
        (DifferentialGeometry.Geometry.shearMap (-1) x)) = _
      ext i; fin_cases i <;>
        simp [DifferentialGeometry.Geometry.shearMap, DifferentialGeometry.Geometry.coordinateShift, DifferentialGeometry.Geometry.coordinateShiftLinear,
          DifferentialGeometry.Geometry.ConnectionModel.connectionCurvature] <;> ring
    · change DifferentialGeometry.Geometry.shearMap 1 (DifferentialGeometry.Geometry.coordinateShift .nil (DifferentialGeometry.Geometry.shearMap (-1) v) (DifferentialGeometry.Geometry.shearMap (-1) 0)
        (DifferentialGeometry.Geometry.shearMap (-1) x)) = _
      ext i; fin_cases i <;>
        simp [DifferentialGeometry.Geometry.shearMap, DifferentialGeometry.Geometry.coordinateShift, DifferentialGeometry.Geometry.coordinateShiftLinear,
          DifferentialGeometry.Geometry.ConnectionModel.connectionCurvature]
      ring
  · norm_num [DifferentialGeometry.Geometry.ConnectionModel.baseCurvature] at hflat
  · norm_num [DifferentialGeometry.Geometry.ConnectionModel.baseCurvature] at hflat

theorem screwAt_flat_apply (m : DifferentialGeometry.Geometry.ConnectionModel) (hm : m.baseCurvature ≤ 0)
    (hflat : m.baseCurvature = 0) (v : DifferentialGeometry.Geometry.ModelCoordinates) (p : ℕ+) (q : ℤ) (ℓ : ℝ)
    (x : DifferentialGeometry.Geometry.ModelCoordinates) :
    DifferentialGeometry.Geometry.screwAt m hm v p q ℓ x =
      !₂[v 0 + Real.cos (-2 * Real.pi / p) * (x 0 - v 0) -
          Real.sin (-2 * Real.pi / p) * (x 1 - v 1),
        v 1 + Real.sin (-2 * Real.pi / p) * (x 0 - v 0) + Real.cos (-2 * Real.pi / p) * (x 1 - v 1),
        x 2 + -ℓ * q / p - m.connectionCurvature *
          (v 0 * (Real.sin (-2 * Real.pi / p) * (x 0 - v 0) +
              Real.cos (-2 * Real.pi / p) * (x 1 - v 1) - (x 1 - v 1)) -
            v 1 * (Real.cos (-2 * Real.pi / p) * (x 0 - v 0) -
              Real.sin (-2 * Real.pi / p) * (x 1 - v 1) - (x 0 - v 0))) / 2] := by
  change DifferentialGeometry.Geometry.recentre m hm v (DifferentialGeometry.Geometry.screwDiffeomorph (-2 * Real.pi / p) (-ℓ * q / p)
    ((DifferentialGeometry.Geometry.recentre m hm v).symm x)) = _
  rw [(recentre_flat_apply m hm hflat v x).2, DifferentialGeometry.Geometry.screwDiffeomorph_apply,
    (recentre_flat_apply m hm hflat v _).1]
  ext i
  fin_cases i <;> simp [DifferentialGeometry.Geometry.fibreShift] <;> ring

theorem planeOf_screwAt_flat (m : DifferentialGeometry.Geometry.ConnectionModel) (hm : m.baseCurvature ≤ 0)
    (hflat : m.baseCurvature = 0) (v : DifferentialGeometry.Geometry.ModelCoordinates) (p : ℕ+) (q : ℤ) (ℓ : ℝ)
    (x : DifferentialGeometry.Geometry.ModelCoordinates) :
    SolidTorus.planeOf (DifferentialGeometry.Geometry.screwAt m hm v p q ℓ x) =
      SolidTorus.planeOf v + (Circle.exp (-2 * Real.pi / p) : ℂ) * (SolidTorus.planeOf x - SolidTorus.planeOf v) := by
  have hre : (Circle.exp (-2 * Real.pi / p) : ℂ).re = Real.cos (-2 * Real.pi / p) := by
    rw [Circle.coe_exp]; exact Complex.exp_ofReal_mul_I_re _
  have him : (Circle.exp (-2 * Real.pi / p) : ℂ).im = Real.sin (-2 * Real.pi / p) := by
    rw [Circle.coe_exp]; exact Complex.exp_ofReal_mul_I_im _
  rw [screwAt_flat_apply m hm hflat]
  apply Complex.ext <;>
    simp only [SolidTorus.planeOf_re, SolidTorus.planeOf_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.sub_re, Complex.sub_im, hre, him] <;> simp <;> ring

theorem screwAt_flat_two (m : DifferentialGeometry.Geometry.ConnectionModel) (hm : m.baseCurvature ≤ 0)
    (hflat : m.baseCurvature = 0) (v : DifferentialGeometry.Geometry.ModelCoordinates) (p : ℕ+) (q : ℤ) (ℓ : ℝ)
    (x : DifferentialGeometry.Geometry.ModelCoordinates) :
    DifferentialGeometry.Geometry.screwAt m hm v p q ℓ x 2 =
      x 2 - ℓ * q / p - m.connectionCurvature *
        planeCrossC (SolidTorus.planeOf v) ((Circle.exp (-2 * Real.pi / p) : ℂ) * (SolidTorus.planeOf x - SolidTorus.planeOf v) -
          (SolidTorus.planeOf x - SolidTorus.planeOf v)) / 2 := by
  have hre : (Circle.exp (-2 * Real.pi / p) : ℂ).re = Real.cos (-2 * Real.pi / p) := by
    rw [Circle.coe_exp]; exact Complex.exp_ofReal_mul_I_re _
  have him : (Circle.exp (-2 * Real.pi / p) : ℂ).im = Real.sin (-2 * Real.pi / p) := by
    rw [Circle.coe_exp]; exact Complex.exp_ofReal_mul_I_im _
  rw [screwAt_flat_apply m hm hflat]
  simp only [planeCrossC, SolidTorus.planeOf_re, SolidTorus.planeOf_im, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, hre, him]
  simp
  ring

theorem planeOf_fibreTranslation (s : ℝ) (x : DifferentialGeometry.Geometry.ModelCoordinates) :
    SolidTorus.planeOf (DifferentialGeometry.Geometry.fibreTranslation s x) = SolidTorus.planeOf x := by
  rw [DifferentialGeometry.Geometry.fibreTranslation_apply, SolidTorus.planeOf_add_fibreShift]

theorem fibreTranslation_two (s : ℝ) (x : DifferentialGeometry.Geometry.ModelCoordinates) :
    DifferentialGeometry.Geometry.fibreTranslation s x 2 = x 2 + s := by
  rw [DifferentialGeometry.Geometry.fibreTranslation_apply]
  simp [DifferentialGeometry.Geometry.fibreShift]

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
