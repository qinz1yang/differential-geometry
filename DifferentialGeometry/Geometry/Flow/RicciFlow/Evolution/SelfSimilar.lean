module

public import DifferentialGeometry.Geometry.Metric.Pullback.Flow
public import DifferentialGeometry.Geometry.Metric.LieDerivative.Cartan
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling
public import DifferentialGeometry.Geometry.Metric.Scaling
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Evolution

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.LieDerivative
open DifferentialGeometry.Geometry.Metric.LieDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

private theorem lieDerivMetric_scaleMetric
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) (v w : TangentSpace I x) :
    lieDerivMetric (I := I) (scaleMetric (I := I) c hc g) V x v w =
      c * lieDerivMetric (I := I) g V x v w := by
  have hcartan (g' : SmoothRiemannianMetric I M) :=
    cartan_formula_for_lie_deriv_metric (I := I) g' V x v w
  rw [hcartan, hcartan]
  have hcov : leviCivitaConnection (I := I) (scaleMetric (I := I) c hc g) =
      leviCivitaConnection (I := I) g := by
    exact lcConn_scaleMetric (I := I) c hc g
  rw [hcov]
  simp only [scaleMetric_inner]
  ring

theorem selfSimilarRicciFlow_slice_equation
    (J : Set Real) (hJopen : IsOpen J)
    (gbar : SmoothRiemannianMetric I M)
    (g : Real → SmoothRiemannianMetric I M)
    (c : Real → Real) (hcSmooth : ContDiffOn Real ∞ c J)
    (hc : ∀ t ∈ J, 0 < c t)
    (Phi : Real → M ≃ₘ⟮I, I⟯ M)
    (V : Real → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hPhiDeriv : ∀ t ∈ J, ∀ x : M,
      HasMFDerivAt 𝓘(Real, Real) I (fun s : Real => (Phi s : M → M) x) t
        ((1 : Real →L[Real] Real).smulRight
          (mfderiv I I (Phi t : M → M) x (V t x))))
    (hPhiJoint : ContMDiffOn (𝓘(Real, Real).prod I) I ∞
      (fun q : Real × M => (Phi q.1 : M → M) q.2) (J ×ˢ Set.univ))
    (hself : ∀ (t : Real) (ht : t ∈ J),
      g t = scaleMetric (I := I) (c t) (hc t ht)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric gbar (Phi t)))
    (hRicciFlow : ∀ t ∈ J, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivAt (fun s : Real => (g s).inner x v w)
        ((-2 : Real) * ricciTensor (I := I) (g t) x v w) t)
    {t : Real} (ht : t ∈ J) (x : M) (v w : TangentSpace I x) :
    ricciTensor (I := I) (g t) x v w +
        (1 / 2 : Real) * lieDerivMetric (I := I) (g t) (V t) x v w =
      (-(deriv c t) / (2 * c t)) * (g t).inner x v w := by
  classical
  let pullbackInner : Real → Real := fun s =>
    (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric gbar (Phi s)).inner x v w
  have hpullback : HasDerivAt pullbackInner
      (lieDerivMetric (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric gbar (Phi t))
        (V t) x v w) t := by
    exact DifferentialGeometry.Geometry.Metric.hasDerivAt_pullbackMetric_eq_lieDerivMetric
      (I := I) J hJopen gbar Phi V hPhiDeriv hPhiJoint ht x v w
  have hcAt : ContDiffAt Real ∞ c t :=
    (hcSmooth t ht).contDiffAt (hJopen.mem_nhds ht)
  have hcderiv : HasDerivAt c (deriv c t) t :=
    (hcAt.differentiableAt (by simp)).hasDerivAt
  have hproduct := hcderiv.mul hpullback
  have hmetricEq :
      (fun s : Real => (g s).inner x v w) =ᶠ[nhds t]
        (fun s : Real => c s * pullbackInner s) := by
    filter_upwards [hJopen.eventually_mem ht] with s hs
    rw [hself s hs, scaleMetric_inner]
  have hselfDeriv := hproduct.congr_of_eventuallyEq hmetricEq
  have hderivEq := (hRicciFlow t ht x v w).unique hselfDeriv
  have hcne : c t ≠ 0 := ne_of_gt (hc t ht)
  have hmetricValue : (g t).inner x v w = c t * pullbackInner t := by
    rw [hself t ht, scaleMetric_inner]
  have hlieValue :
      lieDerivMetric (I := I) (g t) (V t) x v w =
        c t * lieDerivMetric (I := I)
          (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric gbar (Phi t)) (V t) x v w := by
    rw [hself t ht]
    exact lieDerivMetric_scaleMetric
      (I := I) (c t) (hc t ht)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric gbar (Phi t)) (V t) x v w
  let R : Real := ricciTensor (I := I) (g t) x v w
  let L : Real := lieDerivMetric (I := I)
    (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric gbar (Phi t)) (V t) x v w
  let P : Real := pullbackInner t
  change -2 * R = deriv c t * P + c t * L at hderivEq
  have halgebra : R + (1 / 2) * (c t * L) =
      -(deriv c t) / 2 * P := by
    linarith
  have hright : -(deriv c t) / 2 * P =
      (-(deriv c t) / (2 * c t)) * (c t * P) := by
    field_simp [hcne]
  calc
    ricciTensor (I := I) (g t) x v w +
          (1 / 2 : Real) * lieDerivMetric (I := I) (g t) (V t) x v w =
        R + (1 / 2) * (c t * L) := by rw [hlieValue]
    _ = -(deriv c t) / 2 * P := halgebra
    _ = (-(deriv c t) / (2 * c t)) * (c t * P) := hright
    _ = (-(deriv c t) / (2 * c t)) * (g t).inner x v w := by
      rw [hmetricValue]

end DifferentialGeometry.RicciFlow.Evolution
