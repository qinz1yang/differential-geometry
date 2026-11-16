module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CapSeamScalarGluePort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CapWindowLocalInversePort

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Bundle Manifold Function
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def capPhysicalScalarConstant (Λ : ℝ) : ℝ≥0 :=
  ⟨max 1 (Λ * (Real.pi / Neck.StandardCap.standardCapL +
    Real.sqrt 2 * capRadialDerivativeConstant)),
    zero_le_one.trans (le_max_left _ _)⟩

private theorem scalar_inverse_constant_cancel
    {P Q : OrientedThreeStage.{u}} {a s : ℝ} {E : MetricCutCapEvent P Q a s}
    {fixed : StaticCapScaffold} {D η : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
    (S : E.PresentedStaticCap fixed D m η b) (Λ : ℝ) :
    ((S.boundaryExtensionConstant + S.neck.annulusDerivativeConstant : ℝ≥0) : ℝ) *
      (Λ * Real.sqrt S.neck.scale) =
        Λ * (Real.pi / Neck.StandardCap.standardCapL + Real.sqrt 2 * capRadialDerivativeConstant) := by
  change (Real.pi / (Neck.StandardCap.standardCapL * Real.sqrt S.neck.scale) +
    Real.sqrt 2 * capRadialDerivativeConstant / Real.sqrt S.neck.scale) *
      (Λ * Real.sqrt S.neck.scale) = _
  calc
    _ = ((Real.pi / Neck.StandardCap.standardCapL + Real.sqrt 2 * capRadialDerivativeConstant) /
        Real.sqrt S.neck.scale) * (Λ * Real.sqrt S.neck.scale) := by
      rw [add_div, div_div]
    _ = Λ * (((Real.pi / Neck.StandardCap.standardCapL + Real.sqrt 2 * capRadialDerivativeConstant) /
        Real.sqrt S.neck.scale) * Real.sqrt S.neck.scale) := mul_left_comm _ _ _
    _ = _ := by rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr S.neck.scale_pos).ne']

theorem exists_uniform_local_physical_scalar_glue_on_closed_core :
    ∃ C : ℝ≥0, 1 ≤ C ∧
      ∀ {P Q : OrientedThreeStage.{u}} {a s : ℝ} {E : MetricCutCapEvent P Q a s}
        {fixed : StaticCapScaffold} {D η : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
        (S : E.PresentedStaticCap fixed D m η b)
        (hOld : E.old = E.transition.trace.retainedCore),
        S.witness.HasRadialCoordinates → S.hasCanonicalWindow → η ≤ 1 / 2 →
        Neck.StandardCap.standardCapL + 1 ≤ D → ∀ (p : E.incoming.terminalRegularOpen) (R : ℝ≥0),
        ∃ (f φ : ThreeSpace → ℝ),
          LipschitzWith S.boundaryExtensionConstant f ∧
          (∀ (x : ThreeSpace) (hx : x ∈ standardCapWindow D) (hc : x ∈ standardCapClosedCore),
            S.inclusion (S.witness.window ⟨x, hx⟩) =
              S.inclusion (S.witness.capChart ⟨x, hc⟩) ∧ φ x = f x) ∧
          (∀ (x : neckRetainedCollar S.delta)
            (hx : (Neck.StandardCap.standardCapL + x.val.2) • (x.val.1 : ThreeSpace) ∈ standardCapWindow D),
            (Neck.StandardCap.standardCapL + x.val.2) • (x.val.1 : ThreeSpace) ∈ capSeamOpen →
            S.inclusion (S.witness.window
              ⟨(Neck.StandardCap.standardCapL + x.val.2) • (x.val.1 : ThreeSpace), hx⟩) =
                E.oldOutput (S.collarOldPoint hOld x) ∧
            φ ((Neck.StandardCap.standardCapL + x.val.2) • (x.val.1 : ThreeSpace)) =
              (min (riemannianEDistOf E.terminal.metric
                (E.oldTerminal (S.collarOldPoint hOld x)) p) (R : ℝ≥0∞)).toReal) ∧
          ∀ x₀ : standardCapWindow D, ‖x₀.val‖ ≤ Neck.StandardCap.standardCapL →
            ∃ (U : TopologicalSpace.Opens Q.Carrier) (Ψ : Q.Carrier → ℝ),
              S.window x₀ ∈ U ∧
              (∀ y ∈ U, ∀ z ∈ U,
                edist (Ψ y) (Ψ z) ≤ (C : ℝ≥0∞) * riemannianEDistOf E.outputMetric y z) ∧
              (∀ x : standardCapWindow D, S.window x ∈ U → Ψ (S.window x) = φ x.val) ∧
              (U : Set Q.Carrier) ⊆
                S.window '' {x : standardCapWindow D | x.val ∈ Metric.ball x₀.val Neck.capSeamWidth} := by
  obtain ⟨Λ, _, hinverse⟩ := exists_uniform_local_window_inverse_on_closed_core.{u}
  refine ⟨capPhysicalScalarConstant Λ, ?_, ?_⟩
  · change (1 : ℝ) ≤ max 1 (Λ * (Real.pi / Neck.StandardCap.standardCapL +
      Real.sqrt 2 * capRadialDerivativeConstant))
    exact le_max_left _ _
  intro P Q a s E fixed D η m b S hOld hcoord hcanonical hη hD p R
  obtain ⟨f, φ, hf, hinside, hretained, hlocal⟩ :=
    S.exists_local_scalar_glue_on_cap hOld hcoord p R
  let K : ℝ≥0 := S.boundaryExtensionConstant + S.neck.annulusDerivativeConstant
  refine ⟨f, φ, hf, hinside, hretained, ?_⟩
  intro x₀ hx₀
  have hbuffer : ∃ r : ℝ, 0 < r ∧ r ≤ Neck.capSeamWidth ∧
      LipschitzOnWith K φ (Metric.ball x₀.val r) := by
    rcases lt_or_eq_of_le hx₀ with hstrict | hseam
    · let r : ℝ := min Neck.capSeamWidth ((Neck.StandardCap.standardCapL - ‖x₀.val‖) / 2)
      have hr : 0 < r := lt_min Neck.capSeamWidth_pos (by linarith)
      have hrwidth : r ≤ Neck.capSeamWidth := min_le_left _ _
      have hrgap : r ≤ (Neck.StandardCap.standardCapL - ‖x₀.val‖) / 2 := min_le_right _ _
      have hφ (x : ThreeSpace) (hx : x ∈ Metric.ball x₀.val r) : φ x = f x := by
        have hd := Metric.mem_ball.mp hx
        have hn := norm_le_norm_add_norm_sub' x x₀.val
        rw [← dist_eq_norm] at hn
        have hxnorm : ‖x‖ ≤ Neck.StandardCap.standardCapL := by linarith
        have hxwindow : x ∈ standardCapWindow D := by
          change ‖x‖ < D + 1
          linarith
        have hxcore : x ∈ standardCapClosedCore := by
          simpa only [standardCapClosedCore, Metric.mem_closedBall, dist_zero_right] using hxnorm
        exact (hinside x hxwindow hxcore).2
      refine ⟨r, hr, hrwidth, ?_⟩
      intro x hx y hy
      rw [hφ x hx, hφ y hy]
      have hK : S.boundaryExtensionConstant ≤ K := le_add_of_nonneg_right zero_le
      exact (hf x y).trans (mul_le_mul' (ENNReal.coe_le_coe.mpr hK) le_rfl)
    · exact ⟨Neck.capSeamWidth, Neck.capSeamWidth_pos, le_rfl, hlocal x₀.val hseam⟩
  obtain ⟨r, hr, hrwidth, hφ⟩ := hbuffer
  obtain ⟨U, χ, hcenter, hrepr, hpullback, hχ⟩ :=
    hinverse S hcanonical hη hD x₀ hx₀ r hr hrwidth
  have hfactor : (K : ℝ≥0∞) * ENNReal.ofReal (Λ * Real.sqrt S.neck.scale) ≤
      (capPhysicalScalarConstant Λ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal (p := K), ← ENNReal.ofReal_mul K.coe_nonneg,
      scalar_inverse_constant_cancel S Λ]
    exact ENNReal.ofReal_le_coe.mpr (le_max_right _ _)
  have hcoords (y : Q.Carrier) (hy : y ∈ U) : χ y ∈ Metric.ball x₀.val r := by
    obtain ⟨x, hx, _, hball⟩ := hrepr y hy
    exact hx ▸ hball
  refine ⟨U, φ ∘ χ, hcenter, ?_, ?_, ?_⟩
  · intro y hy z hz
    calc
      edist ((φ ∘ χ) y) ((φ ∘ χ) z) ≤ (K : ℝ≥0∞) * edist (χ y) (χ z) :=
        hφ (hcoords y hy) (hcoords z hz)
      _ ≤ (K : ℝ≥0∞) * (ENNReal.ofReal (Λ * Real.sqrt S.neck.scale) *
          riemannianEDistOf E.outputMetric y z) := mul_le_mul' le_rfl (hχ y hy z hz)
      _ = ((K : ℝ≥0∞) * ENNReal.ofReal (Λ * Real.sqrt S.neck.scale)) *
          riemannianEDistOf E.outputMetric y z := (mul_assoc _ _ _).symm
      _ ≤ (capPhysicalScalarConstant Λ : ℝ≥0∞) *
          riemannianEDistOf E.outputMetric y z := mul_le_mul' hfactor le_rfl
  · intro x hx
    exact congrArg φ (hpullback x hx)
  · intro y hy
    obtain ⟨x, _, hxy, hball⟩ := hrepr y hy
    exact ⟨x, Metric.mem_ball.mpr ((Metric.mem_ball.mp hball).trans_le hrwidth), hxy⟩

theorem exists_uniform_local_physical_scalar_glue :
    ∃ C : ℝ≥0, 1 ≤ C ∧
      ∀ {P Q : OrientedThreeStage.{u}} {a s : ℝ} {E : MetricCutCapEvent P Q a s}
        {fixed : StaticCapScaffold} {D η : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
        (S : E.PresentedStaticCap fixed D m η b)
        (hOld : E.old = E.transition.trace.retainedCore),
        S.witness.HasRadialCoordinates → S.hasCanonicalWindow → η ≤ 1 / 2 →
        Neck.StandardCap.standardCapL + 1 ≤ D → ∀ (p : E.incoming.terminalRegularOpen) (R : ℝ≥0),
        ∃ (f φ : ThreeSpace → ℝ),
          LipschitzWith S.boundaryExtensionConstant f ∧
          (∀ (x : ThreeSpace) (hx : x ∈ standardCapWindow D) (hc : x ∈ standardCapClosedCore),
            S.inclusion (S.witness.window ⟨x, hx⟩) =
              S.inclusion (S.witness.capChart ⟨x, hc⟩) ∧ φ x = f x) ∧
          (∀ (x : neckRetainedCollar S.delta)
            (hx : (Neck.StandardCap.standardCapL + x.val.2) • (x.val.1 : ThreeSpace) ∈ standardCapWindow D),
            (Neck.StandardCap.standardCapL + x.val.2) • (x.val.1 : ThreeSpace) ∈ capSeamOpen →
            S.inclusion (S.witness.window
              ⟨(Neck.StandardCap.standardCapL + x.val.2) • (x.val.1 : ThreeSpace), hx⟩) =
                E.oldOutput (S.collarOldPoint hOld x) ∧
            φ ((Neck.StandardCap.standardCapL + x.val.2) • (x.val.1 : ThreeSpace)) =
              (min (riemannianEDistOf E.terminal.metric
                (E.oldTerminal (S.collarOldPoint hOld x)) p) (R : ℝ≥0∞)).toReal) ∧
          ∀ x₀ : standardCapWindow D, ‖x₀.val‖ = Neck.StandardCap.standardCapL →
            ∃ (U : TopologicalSpace.Opens Q.Carrier) (Ψ : Q.Carrier → ℝ),
              S.window x₀ ∈ U ∧
              (∀ y ∈ U, ∀ z ∈ U,
                edist (Ψ y) (Ψ z) ≤ (C : ℝ≥0∞) * riemannianEDistOf E.outputMetric y z) ∧
              (∀ x : standardCapWindow D, S.window x ∈ U → Ψ (S.window x) = φ x.val) ∧
              (U : Set Q.Carrier) ⊆
                S.window '' {x : standardCapWindow D | x.val ∈ Metric.ball x₀.val Neck.capSeamWidth} := by
  obtain ⟨C, hC, hmake⟩ := exists_uniform_local_physical_scalar_glue_on_closed_core.{u}
  refine ⟨C, hC, ?_⟩
  intro P Q a s E fixed D η m b S hOld hcoord hcanonical hη hD p R
  obtain ⟨f, φ, hf, hinside, hretained, hlocal⟩ :=
    hmake S hOld hcoord hcanonical hη hD p R
  exact ⟨f, φ, hf, hinside, hretained, fun x₀ hx₀ => hlocal x₀ hx₀.le⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
