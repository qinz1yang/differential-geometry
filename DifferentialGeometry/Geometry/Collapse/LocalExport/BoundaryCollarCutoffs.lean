module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspCollarPinching
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollar
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLocalization

public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison

namespace DifferentialGeometry.Geometry.Collapse

universe u

namespace BoundaryCollar

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
  {K : ℕ} {A : ℝ → ℝ} {w₀ ε : ℝ} (P : BoundaryCollar W g K A w₀ ε) (i : Fin P.cusp.count)

theorem curvatureRadius_mem_Ico {p : CuspHalfSpace} (hp : p.2.val 0 ≤ 96) :
    1 ≤ CurvatureRadius.curvatureRadius g ((P.cusp.collar i).toFun p) ∧
      CurvatureRadius.curvatureRadius g ((P.cusp.collar i).toFun p) < 3 :=
  (P.cusp.collar i).curvatureRadius_mem_Ico (P.threshold.trans (by norm_num))
    (fun q hq _ u w => P.pinching i q hq u w) hp

theorem zero_ball_localization {c : W.Carrier} {r : ℝ} (hr : 0 < r) {p : CuspHalfSpace}
    (hp : p.2.val 0 ≤ 91) (hpc : (P.cusp.collar i).toFun p ∈ riemannianBallOf g c r)
    (hlower : SectionalBoundedBelowAt g ((P.cusp.collar i).toFun p) (-(1 / (60 * r) ^ 2)))
    (hc : ENNReal.ofReal boundaryBufferDistance < distanceToBoundary W g c) :
    r < 1 / 20 ∧ ∀ y ∈ riemannianBallOf g c r, ∃ q ∈ cuspDomain,
      (P.cusp.collar i).toFun q = y ∧ 6 < q.2.val 0 ∧ q.2.val 0 < 93 ∧
      5 < P.height i y ∧ P.height i y < 95 ∧
      ∀ u w : TangentSpace W.model y, metricRm04StandardAt g y u w w u ≤
        -(1 / 8) * (g.inner y u u * g.inner y w w - g.inner y u w ^ 2) := by
  have hpd : p ∈ cuspDomain := lt_of_le_of_lt hp (by norm_num [cuspDepth])
  obtain ⟨v, w, hvw⟩ := exists_carrier_gram_pos W g ((P.cusp.collar i).toFun p)
  obtain ⟨-, h20, hball⟩ := boundary_localization W g hr v w hvw hlower
    (P.pinching i p hpd v w).2 hc
  refine ⟨h20, fun y hy => ?_⟩
  have hpc' : riemannianEDistOf g ((P.cusp.collar i).toFun p) c < ENNReal.ofReal r := by
    rw [riemannianEDistOf_comm]
    exact hpc
  have hy' : riemannianEDistOf g c y < ENNReal.ofReal r := hy
  have hlt : riemannianEDistOf g ((P.cusp.collar i).toFun p) y < 1 := by
    calc riemannianEDistOf g ((P.cusp.collar i).toFun p) y
        ≤ riemannianEDistOf g ((P.cusp.collar i).toFun p) c + riemannianEDistOf g c y :=
          riemannianEDistOf_triangle g _ _ _
      _ < ENNReal.ofReal r + ENNReal.ofReal r := ENNReal.add_lt_add hpc' hy'
      _ = ENNReal.ofReal (r + r) := (ENNReal.ofReal_add hr.le hr.le).symm
      _ ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
  obtain ⟨q, hq, rfl, h6, h93, hη5, hη95⟩ := P.buffer i p y hp hlt (hball _ hy)
  exact ⟨q, hq, rfl, h6, h93, hη5, hη95, fun u w => (P.pinching i q hq u w).2⟩

end BoundaryCollar

theorem BoundaryCollar.exists_collar_cutoffs_of_hypotheses {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {A : ℝ → ℝ} {w₀ : ℝ}
    (h : boundaryCollapseHypotheses W g K A w₀) (hK : 2 ≤ K) (hw : w₀ ≤ 1 / 6408) :
    ∃ P : BoundaryCollar W g K A w₀ 1, ∀ i : Fin P.cusp.count,
      ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (P.cutoff i) ∧ (∀ x, P.cutoff i x ∈ Icc (0 : ℝ) 1) ∧
      tsupport (P.cutoff i) ⊆
        (P.cusp.collar i).toFun '' {p : CuspHalfSpace | 19 ≤ p.2.val 0 ∧ p.2.val 0 ≤ 91} ∧
      (∀ x, P.cutoff i x ≠ 0 → 20 < P.height i x ∧ P.height i x < 90) ∧
      ∀ p : CuspHalfSpace, 31 ≤ p.2.val 0 → p.2.val 0 ≤ 79 →
        P.cutoff i ((P.cusp.collar i).toFun p) = 1 := by
  obtain ⟨P⟩ := nonempty_of_hypotheses h hK hw one_pos le_rfl
  refine ⟨P, fun i => ⟨P.contMDiff_cutoff i, P.cutoff_mem_Icc i, ?_, fun x hx => ?_,
    fun p h31 h79 => P.cutoff_eq_one i (by linarith) (by linarith)⟩⟩
  · refine (P.tsupport_cutoff_subset i).trans ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, ⟨by linarith [hp.1], by linarith [hp.2]⟩, rfl⟩
  · refine P.height_mem_of_block_ne_zero i fun h0 => hx ?_
    change (P.block i x).2 = 0
    rw [h0]
    rfl

end DifferentialGeometry.Geometry.Collapse
