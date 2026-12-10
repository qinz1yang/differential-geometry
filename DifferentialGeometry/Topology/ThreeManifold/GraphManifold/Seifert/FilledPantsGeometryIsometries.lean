module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PantsGeometry
public import DifferentialGeometry.Geometry.Hyperbolic.CoordinateIsometries

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

def pairingDiffeo (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val) (t : ℝ) :
    ModelCoordinates ≃ₘ⟮𝓡 3, 𝓡 3⟯ ModelCoordinates where
  toFun := mobiusLogMap g t
  invFun := mobiusLogMap g⁻¹ (-t)
  left_inv p := by
    rw [mobiusLogMap_mobiusLogMap, inv_mul_cancel, add_neg_cancel, mobiusLogMap_one]
  right_inv p := by
    rw [mobiusLogMap_mobiusLogMap, mul_inv_cancel, neg_add_cancel, mobiusLogMap_one]
  contMDiff_toFun := (contDiff_mobiusLogMap hg t).contMDiff
  contMDiff_invFun := (contDiff_mobiusLogMap (by simpa using hg) (-t)).contMDiff

theorem pairingDiffeo_apply (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val) (t : ℝ)
    (p : ModelCoordinates) : pairingDiffeo g hg t p = mobiusLogMap g t p := rfl

theorem pairingDiffeo_trans (g h : GL (Fin 2) ℝ) (hg : 0 < g.det.val) (hh : 0 < h.det.val)
    (s t : ℝ) (p : ModelCoordinates) :
    pairingDiffeo g hg s (pairingDiffeo h hh t p) =
      pairingDiffeo (g * h) (by rw [map_mul, Units.val_mul]; exact mul_pos hg hh) (t + s) p :=
  mobiusLogMap_mobiusLogMap g h s t p

theorem pullbackMetric_pairingDiffeo (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val) (t : ℝ) :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (coordinateModelMetric .hyperbolicProduct) (pairingDiffeo g hg t) =
      coordinateModelMetric .hyperbolicProduct := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hfun : ((pairingDiffeo g hg t : ModelCoordinates ≃ₘ⟮𝓡 3, 𝓡 3⟯ ModelCoordinates) :
      ModelCoordinates → ModelCoordinates) = mobiusLogMap g t := rfl
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner, hfun]
  exact mobiusLogMap_isometry hg t x v w

def flipLinear : ModelCoordinates →ₗ[ℝ] ModelCoordinates where
  toFun p := !₂[-p 0, p 1, -p 2]
  map_add' p q := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c p := by
    ext i
    fin_cases i <;> simp


theorem flipCLM_apply (p : ModelCoordinates) : (LinearMap.toContinuousLinearMap flipLinear) p = !₂[-p 0, p 1, -p 2] := rfl

def flipMap (c : ℝ) (p : ModelCoordinates) : ModelCoordinates := (LinearMap.toContinuousLinearMap flipLinear) p + !₂[0, 0, c]

theorem flipMap_zero (c : ℝ) (p : ModelCoordinates) : flipMap c p 0 = -p 0 := by
  simp [flipMap, flipCLM_apply]

theorem flipMap_one (c : ℝ) (p : ModelCoordinates) : flipMap c p 1 = p 1 := by
  simp [flipMap, flipCLM_apply]

theorem flipMap_two (c : ℝ) (p : ModelCoordinates) : flipMap c p 2 = c - p 2 := by
  simp [flipMap, flipCLM_apply]
  ring

theorem flipMap_flipMap (c : ℝ) (p : ModelCoordinates) : flipMap c (flipMap c p) = p := by
  ext i
  fin_cases i
  · simp [flipMap_zero]
  · simp [flipMap_one]
  · simp [flipMap_two]

theorem contDiff_flipMap (c : ℝ) : ContDiff ℝ ∞ (flipMap c) :=
  (LinearMap.toContinuousLinearMap flipLinear).contDiff.add contDiff_const

theorem hasFDerivAt_flipMap (c : ℝ) (p : ModelCoordinates) :
    HasFDerivAt (flipMap c) (LinearMap.toContinuousLinearMap flipLinear) p :=
  (LinearMap.toContinuousLinearMap flipLinear).hasFDerivAt.add_const _

def foldFlip (c : ℝ) : ModelCoordinates ≃ₘ⟮𝓡 3, 𝓡 3⟯ ModelCoordinates where
  toFun := flipMap c
  invFun := flipMap c
  left_inv := flipMap_flipMap c
  right_inv := flipMap_flipMap c
  contMDiff_toFun := (contDiff_flipMap c).contMDiff
  contMDiff_invFun := (contDiff_flipMap c).contMDiff

theorem foldFlip_apply (c : ℝ) (p : ModelCoordinates) : foldFlip c p = flipMap c p := rfl

theorem coordinateInner_flipMap (c : ℝ) (p v w : ModelCoordinates) :
    coordinateInner .hyperbolicProduct (flipMap c p) ((LinearMap.toContinuousLinearMap flipLinear) v) ((LinearMap.toContinuousLinearMap flipLinear) w) =
      coordinateInner .hyperbolicProduct p v w := by
  simp only [coordinateInner, coordinateCoframe, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, flipMap_one,
    flipCLM_apply]
  simp

theorem pullbackMetric_foldFlip (c : ℝ) :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (coordinateModelMetric .hyperbolicProduct) (foldFlip c) =
      coordinateModelMetric .hyperbolicProduct := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hfun : ((foldFlip c : ModelCoordinates ≃ₘ⟮𝓡 3, 𝓡 3⟯ ModelCoordinates) :
      ModelCoordinates → ModelCoordinates) = flipMap c := rfl
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner, hfun, mfderiv_eq_fderiv, (hasFDerivAt_flipMap c x).fderiv]
  exact (coordinateModelMetric_inner _ _ _ _).trans
    ((coordinateInner_flipMap c x v w).trans (coordinateModelMetric_inner _ _ _ _).symm)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
