module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.CutPieceBallsApplications

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology.ThreeManifold Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem curvatureRadius_le_sub_one_of_negative_planes {W : CompactCarrier.{u}}
    (h : SmoothRiemannianMetric W.model W.Carrier) (p : W.Carrier)
    (hD : ENNReal.ofReal 10 < distanceToBoundary W h p)
    (hneg : ∀ η : ℝ, 0 < η → ∃ q : W.Carrier,
      riemannianEDistOf h p q ≤ ENNReal.ofReal ((distanceToBoundary W h p).toReal - 1 + η) ∧
        ¬ SectionalBoundedBelowAt h q (-(1 / 81 : ℝ))) :
    CurvatureRadius.curvatureRadius h p ≤ distanceToBoundary W h p - 1 := by
  by_cases htop : distanceToBoundary W h p = ⊤
  · rw [htop]; simp
  have hdfin := lt_top_iff_ne_top.mpr htop
  set D := distanceToBoundary W h p with hDdef
  have hd10 : (10 : ℝ) < D.toReal := by
    have := (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) htop).mp hD
    exact this
  have hDeq : D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal htop).symm
  have hsub : D - 1 = ENNReal.ofReal (D.toReal - 1) := by
    rw [hDeq, ← _root_.ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    simp
  rw [hsub]
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨q, hq, hsec⟩ := hneg ε (by exact_mod_cast hε)
  have hR : (0 : ℝ) < D.toReal - 1 + ε := by
    have : (0 : ℝ) < ε := by exact_mod_cast hε
    linarith
  have hle := CurvatureRadius.curvatureRadius_le_of_not_sectionalBoundedBelowAt h hR hq (by
    intro hb
    apply hsec
    refine hb.mono ?_
    have h9 : (9 : ℝ) < D.toReal - 1 + ε := by
      have : (0 : ℝ) < ε := by exact_mod_cast hε
      linarith
    have : (81 : ℝ) ≤ (D.toReal - 1 + ε) ^ 2 := by nlinarith
    have : ((D.toReal - 1 + ε) ^ 2)⁻¹ ≤ (1 / 81 : ℝ) := by
      rw [one_div]; exact inv_anti₀ (by norm_num) this
    linarith)
  refine hle.trans ?_
  exact ENNReal.ofReal_add_le.trans (by rw [ENNReal.ofReal_coe_nnreal])

namespace LateCutFamily

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}
  {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} {slices : ℕ → RegularSlice F.observation}

theorem cutPiece_interior_scale_ambient (L : DifferentialGeometry.RicciFlow.LongTime.LateCutFamily F K slices) (j : ℕ)
    (C : ConnectedComponents (slices j).stage.Carrier)
    (i : Fin (L.decomposition j C).components.count)
    (p : ((L.decomposition j C).component i).Carrier)
    (hlt : CurvatureRadius.curvatureRadius (L.metric j C i) p <
      distanceToBoundary ((L.decomposition j C).component i) (L.metric j C i) p) :
    CurvatureRadius.curvatureRadius ((slices j).componentMetric C) (cutPieceMap (L.decomposition j C) i p) =
        CurvatureRadius.curvatureRadius (L.metric j C i) p ∧
      ∀ r : ℝ, 0 < r → ENNReal.ofReal r ≤ CurvatureRadius.curvatureRadius (L.metric j C i) p →
        cutPieceMap (L.decomposition j C) i '' riemannianBallOf (L.metric j C i) p r =
            riemannianBallOf ((slices j).componentMetric C)
              (cutPieceMap (L.decomposition j C) i p) r ∧
          DifferentialGeometry.Geometry.Measure.ballVolume (L.metric j C i) p r =
            DifferentialGeometry.Geometry.Measure.ballVolume ((slices j).componentMetric C)
              (cutPieceMap (L.decomposition j C) i p) r ∧
          ∀ k : ℕ, ∀ q ∈ riemannianBallOf (L.metric j C i) p r,
            curvatureDerivativeNorm (L.metric j C i) k q =
              curvatureDerivativeNorm ((slices j).componentMetric C) k
                (cutPieceMap (L.decomposition j C) i q) := by
  refine ⟨(DifferentialGeometry.RicciFlow.LongTime.LateCutFamily.cutPiece_curvatureRadius_eq_of_lt L j C i p hlt),
    fun r hr hrR => ?_⟩
  have hd : ENNReal.ofReal r <
      distanceToBoundary ((L.decomposition j C).component i) (L.metric j C i) p :=
    lt_of_le_of_lt hrR hlt
  obtain ⟨h1, -, h3, h4⟩ := DifferentialGeometry.RicciFlow.LongTime.LateCutFamily.cutPiece_ball_tests L j C i p hd
  exact ⟨h1, h3, h4⟩

end LateCutFamily

end DifferentialGeometry.RicciFlow.LongTime
