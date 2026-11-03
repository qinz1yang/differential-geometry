module

public import DifferentialGeometry.Geometry.Collapse.CutPieceBalls
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Function Manifold Bundle
open scoped ContDiff Manifold Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Boundary

open DifferentialGeometry.Geometry.Collapse

universe u

variable (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)

theorem coe_pieceInterior_top :
    ((W.pieceInterior ⊤ : TopologicalSpace.Opens W.Carrier) : Set W.Carrier) =
      W.model.interior W.Carrier := by
  ext x
  simp [CompactCarrier.pieceInterior, CompactCarrier.interior, Manifold.intrinsicInterior]

private theorem upperSemicontinuous_distanceToBoundary_aux :
    UpperSemicontinuous (distanceToBoundary W g) := by
  have hcont : ∀ q : W.model.boundary W.Carrier,
      Continuous fun p : W.Carrier => riemannianEDistOf g p q := by
    intro q
    simp_rw [riemannianEDistOf_comm g _ (q : W.Carrier)]
    exact continuous_riemannianEDist g q
  exact upperSemicontinuous_iInf fun q => (hcont q).upperSemicontinuous

theorem mem_interior_of_distanceToBoundary_pos {y : W.Carrier}
    (hy : 0 < distanceToBoundary W g y) : W.model.IsInteriorPoint y := by
  change y ∈ W.model.interior W.Carrier
  rw [← W.model.compl_boundary]
  intro hb
  have h := distanceToBoundary_le_riemannianEDistOf W g (p := y) hb
  rw [riemannianEDistOf_self] at h
  exact (lt_irrefl _) (hy.trans_le h)

theorem isCompact_le_distanceToBoundary {c : ℝ} (hc : 0 < c) :
    IsCompact {x : W.pieceInterior ⊤ | ENNReal.ofReal c ≤ distanceToBoundary W g x} := by
  have hS : IsClosed {y : W.Carrier | ENNReal.ofReal c ≤ distanceToBoundary W g y} :=
    (upperSemicontinuous_distanceToBoundary_aux W g).isClosed_preimage (ENNReal.ofReal c)
  have hsub : {y : W.Carrier | ENNReal.ofReal c ≤ distanceToBoundary W g y} ⊆
      range (Subtype.val : W.pieceInterior ⊤ → W.Carrier) := by
    intro y hy
    have hpos : 0 < distanceToBoundary W g y :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hc) hy
    have hyi : y ∈ W.model.interior W.Carrier :=
      mem_interior_of_distanceToBoundary_pos W g hpos
    rw [← coe_pieceInterior_top W] at hyi
    exact ⟨⟨y, hyi⟩, rfl⟩
  exact Topology.IsInducing.subtypeVal.isCompact_preimage' hS.isCompact hsub

theorem ofReal_add_lt_distanceToBoundary {p x : W.Carrier} {r c : ℝ} (hr : 0 ≤ r)
    (hc : 0 ≤ c) (hp : ENNReal.ofReal (r + c) ≤ distanceToBoundary W g p)
    (hx : x ∈ riemannianBallOf g p r) :
    ENNReal.ofReal c < distanceToBoundary W g x := by
  by_contra hle
  push Not at hle
  have hpx : riemannianEDistOf g p x < ENNReal.ofReal r := hx
  have htri := distanceToBoundary_le_add W g p x
  have hlt : distanceToBoundary W g x + riemannianEDistOf g p x <
      ENNReal.ofReal c + ENNReal.ofReal r :=
    ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle) hle hpx
  rw [← ENNReal.ofReal_add hc hr, add_comm c r] at hlt
  exact (lt_irrefl _) ((hp.trans htri).trans_lt hlt)

theorem upperSemicontinuous_distanceToBoundary :
    UpperSemicontinuous (distanceToBoundary W g) ∧
      (∀ x, 0 < distanceToBoundary W g x → W.model.IsInteriorPoint x) ∧
      (∀ c > 0,
        IsCompact {x : W.pieceInterior ⊤ | ENNReal.ofReal c ≤ distanceToBoundary W g x}) ∧
      (∀ p x, distanceToBoundary W g p ≤
        riemannianEDistOf g p x + distanceToBoundary W g x) ∧
      (∀ p x r c, 0 ≤ r → 0 ≤ c →
        ENNReal.ofReal (r + c) ≤ distanceToBoundary W g p →
        x ∈ riemannianBallOf g p r → ENNReal.ofReal c < distanceToBoundary W g x) := by
  refine ⟨upperSemicontinuous_distanceToBoundary_aux W g,
    fun x hx => mem_interior_of_distanceToBoundary_pos W g hx,
    fun c hc => isCompact_le_distanceToBoundary W g hc, ?_, ?_⟩
  · intro p x
    simpa only [add_comm] using distanceToBoundary_le_add W g p x
  · intro p x r c hr hc hp hx
    exact ofReal_add_lt_distanceToBoundary W g hr hc hp hx


theorem distance_to_boundary_gt_of_dist_lt
    {X : Type*} [PseudoMetricSpace X] (D : X → ℝ≥0∞)
    (hD : ∀ p x, D p ≤ D x + ENNReal.ofReal (dist p x))
    (q a : X) {ρq ρi Δ : ℝ} (hΔ : 0 < Δ)
    (hqa : dist q a < 5 * Δ * ρi)
    (hρ : ρi < 2 * ρq)
    (hreq : 10 * Δ * ρq < (D q).toReal / 3)
    (h35 : ENNReal.ofReal 35 ≤ D q) :
    ENNReal.ofReal (2 / 3 * (D q).toReal) < D a ∧
      ENNReal.ofReal (70 / 3) < D a := by
  have h2 : D q ≤ D a + ENNReal.ofReal (dist q a) := hD q a
  by_cases hat : D a = ⊤
  · rw [hat]
    exact ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  have hsum : D a + ENNReal.ofReal (dist q a) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hat, ENNReal.ofReal_ne_top⟩
  have hqt : D q ≠ ⊤ := ne_top_of_le_ne_top hsum h2
  have h2r : (D q).toReal ≤ (D a).toReal + dist q a := by
    have h := ENNReal.toReal_mono hsum h2
    rwa [ENNReal.toReal_add hat ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal dist_nonneg] at h
  have h35r : 35 ≤ (D q).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hqt).mp h35
  have hda : dist q a < 10 * Δ * ρq := by
    nlinarith
  have hlt : 2 / 3 * (D q).toReal < (D a).toReal := by
    linarith
  rw [← ENNReal.ofReal_toReal hat]
  refine ⟨(ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr hlt,
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr (by linarith)⟩

end DifferentialGeometry.Geometry.Boundary
