module

public import DifferentialGeometry.Geometry.Collapse.CuspBoundary

public section

noncomputable section

open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold
open scoped ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem boundaryVolumeCollapsed_of_curvatureRadius_floor (W : CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) {w R : ℝ} (hw : 0 < w) (hR : 0 < R)
    (hfloor : ∀ p, ENNReal.ofReal boundaryBufferDistance < distanceToBoundary W g p →
      ENNReal.ofReal R ≤ CurvatureRadius.curvatureRadius g p)
    (hvolume : (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure W.model W.Carrier g) univ ≤
      ENNReal.ofReal (w * R ^ 3)) : boundaryVolumeCollapsed W g w := by
  intro p hp r hr hrad
  have hf := hfloor p hp
  rw [hrad] at hf
  have hRr := ENNReal.toReal_mono (by simp) hf
  rw [ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal hr.le] at hRr
  have hpow := pow_le_pow_left₀ hR.le hRr 3
  exact (measure_mono (subset_univ _)).trans (hvolume.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow hw.le)))

end DifferentialGeometry.Geometry.Collapse
