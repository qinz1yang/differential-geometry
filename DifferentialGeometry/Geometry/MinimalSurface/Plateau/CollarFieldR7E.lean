import Mathlib.Analysis.Calculus.BumpFunction.Basic
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Metric.LieDerivative.Cartan
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Operator.Gradient
import DifferentialGeometry.Geometry.Operator.Hessian

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter Metric
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]

def collarProfile (lo hi ε : ℝ) (hlohi : lo ≤ hi) (hε : 0 < ε) :
    ContDiffBump ((lo + hi) / 2 : ℝ) :=
  ⟨(hi - lo) / 2 + ε, (hi - lo) / 2 + 2 * ε, by linarith, by linarith⟩

theorem collarProfile_eq_one {lo hi ε : ℝ} (hlohi : lo ≤ hi) (hε : 0 < ε) {s : ℝ}
    (h1 : lo - ε ≤ s) (h2 : s ≤ hi + ε) : collarProfile lo hi ε hlohi hε s = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  rw [mem_closedBall, Real.dist_eq, abs_le]
  change -((hi - lo) / 2 + ε) ≤ s - (lo + hi) / 2 ∧ s - (lo + hi) / 2 ≤ (hi - lo) / 2 + ε
  constructor <;> linarith

theorem collarProfile_tsupport {lo hi ε : ℝ} (hlohi : lo ≤ hi) (hε : 0 < ε) {s : ℝ}
    (hs : s ∈ tsupport (collarProfile lo hi ε hlohi hε)) : lo - 2 * ε ≤ s ∧ s ≤ hi + 2 * ε := by
  rw [ContDiffBump.tsupport_eq, mem_closedBall, Real.dist_eq, abs_le] at hs
  change -((hi - lo) / 2 + 2 * ε) ≤ s - (lo + hi) / 2 ∧ s - (lo + hi) / 2 ≤ (hi - lo) / 2 + 2 * ε
    at hs
  constructor <;> linarith [hs.1, hs.2]

theorem exists_regular_band (G : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    {ρ : N → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) {lo hi η : ℝ} (hlohi : lo ≤ hi)
    (hη : 0 < η) (hcpt : IsCompact {x | ρ x ≤ hi + η})
    (hreg : ∀ x, lo ≤ ρ x → ρ x ≤ hi → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ x ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ η ∧ ∀ x, lo - 2 * ε ≤ ρ x → ρ x ≤ hi + 2 * ε →
      0 < normGradSqFun G ρ x := by
  exact exists_pos_normGradSq_on_band (I := 𝓘(ℝ, E)) G hρ hlohi hη hcpt hreg

theorem contMDiff_collarCoeff (G : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    {ρ : N → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hsupp : ∀ x, ρ x ∈ tsupport β → 0 < normGradSqFun G ρ x) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => -β (ρ x) / normGradSqFun G ρ x) := by
  intro x
  by_cases hx : ρ x ∈ tsupport β
  · exact ((hβ.contMDiff.comp hρ).neg.contMDiffAt).div₀
      (normGradSqFun_contMDiff G hρ).contMDiffAt (hsupp x hx).ne'
  · have hopen : IsOpen {y | ρ y ∉ tsupport β} :=
      (isClosed_tsupport β).isOpen_compl.preimage hρ.continuous
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hx] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy]
    simp

def collarField (G : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    {ρ : N → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hsupp : ∀ x, ρ x ∈ tsupport β → 0 < normGradSqFun G ρ x) :
    Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : N → Type _)⟯ :=
  ⟨fun x => (-β (ρ x) / normGradSqFun G ρ x) • gradFun G ρ x,
    (contMDiff_collarCoeff G hρ hβ hsupp).smul_section
      (Connection.gradFun_contMDiff_total_section G hρ)⟩

section Field

variable (G : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    {ρ : N → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hsupp : ∀ x, ρ x ∈ tsupport β → 0 < normGradSqFun G ρ x)

theorem collarField_apply (x : N) :
    collarField G hρ hβ hsupp x = (-β (ρ x) / normGradSqFun G ρ x) • gradFun G ρ x := rfl

theorem beta_eq_zero_of_normGradSq_eq_zero {G : SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {ρ : N → ℝ} {β : ℝ → ℝ} (hsupp : ∀ x, ρ x ∈ tsupport β → 0 < normGradSqFun G ρ x)
    {x : N} (hx : normGradSqFun G ρ x = 0) : β (ρ x) = 0 := by
  by_contra hne
  have h := hsupp x (subset_tsupport β hne)
  rw [hx] at h
  exact lt_irrefl _ h

theorem mfderiv_collarField (x : N) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ x (collarField G hρ hβ hsupp x) = -β (ρ x) := by
  rw [collarField_apply, map_smul, ← inner_gradFun G ρ x (gradFun G ρ x)]
  change (-β (ρ x) / normGradSqFun G ρ x) * normGradSqFun G ρ x = -β (ρ x)
  by_cases hn : normGradSqFun G ρ x = 0
  · rw [hn, beta_eq_zero_of_normGradSq_eq_zero hsupp hn]
    simp
  · field_simp

theorem inner_collarField (x : N) (w : TangentSpace 𝓘(ℝ, E) x) :
    G.inner x (collarField G hρ hβ hsupp x) w =
      (-β (ρ x) / normGradSqFun G ρ x) * G.inner x (gradFun G ρ x) w := by
  rw [collarField_apply, map_smul]
  rfl

theorem inner_collarField_eq_zero (x : N) (w : TangentSpace 𝓘(ℝ, E) x)
    (hw : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ x w = 0) :
    G.inner x (collarField G hρ hβ hsupp x) w = 0 := by
  rw [inner_collarField, inner_gradFun, hw]
  exact mul_zero (-β (ρ x) / normGradSqFun G ρ x)

theorem tsupport_collarField_subset :
    tsupport (collarField G hρ hβ hsupp : (x : N) → TangentSpace 𝓘(ℝ, E) x) ⊆
      ρ ⁻¹' tsupport β := by
  apply closure_minimal _ ((isClosed_tsupport β).preimage hρ.continuous)
  intro x hx
  by_contra hxs
  apply hx
  change (-β (ρ x) / normGradSqFun G ρ x) • gradFun G ρ x = 0
  rw [image_eq_zero_of_notMem_tsupport hxs]
  simp

theorem lieDerivMetric_collarField [T2Space N] (x : N) (w : TangentSpace 𝓘(ℝ, E) x)
    (hw : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ x w = 0) :
    RicciFlow.DeTurck.lieDerivMetric G (collarField G hρ hβ hsupp) x w w =
      2 * ((-β (ρ x) / normGradSqFun G ρ x) * hessFun G ρ x w w) := by
  rw [show collarField G hρ hβ hsupp =
      smulGradSection G ρ (fun y => -β (ρ y) / normGradSqFun G ρ y)
        hρ (contMDiff_collarCoeff G hρ hβ hsupp) from rfl]
  exact lieDerivMetric_gradField_eq_two_hess (I := 𝓘(ℝ, E)) G hρ
    (fun y => -β (ρ y) / normGradSqFun G ρ y)
    (contMDiff_collarCoeff G hρ hβ hsupp) x w hw

end Field

end DifferentialGeometry.Geometry
