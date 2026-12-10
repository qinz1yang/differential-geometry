module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.RiemannianMetric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.Euclidean
public import DifferentialGeometry.Geometry.Geodesic.Naturality.Homothety
public import DifferentialGeometry.Geometry.Geodesic.Naturality.LocalIsometry.Geodesic

public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Geodesic.Equation
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.FlatTorus

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem isGeodesic_euclidean_line (x v : E3) :
    IsGeodesic (I := 𝓘(ℝ, E3)) (euclideanMetric (E := E3)) (fun t : ℝ => x + t • v) := by
  intro t
  have hcl : chartLocalCurve (I := 𝓘(ℝ, E3)) (fun t : ℝ => x + t • v) t =
      fun s : ℝ => x + s • v := by
    funext s
    simp [chartLocalCurve_def]
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v s := fun s => by
    have h := ((hasDerivAt_id s).smul_const v).const_add x
    rwa [one_smul] at h
  have hder : deriv (fun s : ℝ => x + s • v) = fun _ => v := funext fun s => (hd s).deriv
  refine ⟨(hd t).continuousAt, v, 0, ?_, ?_, ?_, ?_⟩
  · rw [hcl]; exact hd t
  · filter_upwards with s
    rw [hcl]; exact (hd s).differentiableAt.hasDerivAt
  · rw [hcl, hder]; exact hasDerivAt_const t v
  · rw [DifferentialGeometry.Geometry.Connection.chartChristoffelContraction_euclideanMetric]
    simp

theorem isGeodesic_torPi_line (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {c : ℝ} (hc : 0 < c) (x v : E3) :
    IsGeodesic (I := 𝓘(ℝ, E3)) (scaleMetric c hc (DifferentialGeometry.FlatTorus.torMetric Λ))
      (fun t : ℝ => DifferentialGeometry.FlatTorus.torPi Λ (x + t • v)) := by
  have hcne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  have hE : IsGeodesic (I := 𝓘(ℝ, E3)) (scaleMetric c hc (euclideanMetric (E := E3)))
      (fun t : ℝ => x + t • v) := by
    have hid : IsLocalDiffeomorph 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (id : E3 → E3) := by
      simpa using (Diffeomorph.refl 𝓘(ℝ, E3) E3 ∞).isLocalDiffeomorph
    have hmetric : ∀ (y : E3) (a b : TangentSpace 𝓘(ℝ, E3) y),
        (scaleMetric c hc (euclideanMetric (E := E3))).inner (id y)
          (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (id : E3 → E3) y a)
          (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (id : E3 → E3) y b) =
          c * (euclideanMetric (E := E3)).inner y a b := by
      intro y a b
      simp only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply, scaleMetric_inner]
    have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) ∞
        (fun t : ℝ => x + t • (Real.sqrt c • v)) := by
      exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
    have h := DifferentialGeometry.Geometry.Geodesic.Naturality.isGeodesic_map_of_pullbackMetric_eq_const_mul (I := 𝓘(ℝ, E3)) (J := 𝓘(ℝ, E3))
      (F := id) hid (euclideanMetric (E := E3))
      (scaleMetric c hc (euclideanMetric (E := E3))) hc hmetric
      (γ := fun t : ℝ => x + t • (Real.sqrt c • v)) hsm
      (isGeodesic_euclidean_line x (Real.sqrt c • v))
    have hfun : (fun t : ℝ => id ((fun t : ℝ => x + t • (Real.sqrt c • v))
        (t / Real.sqrt c))) = (fun t : ℝ => x + t • v) := by
      funext t
      simp only [id_eq, smul_smul]
      rw [div_mul_cancel₀ t hcne]
    simpa only [hfun] using h
  have hpres : ∀ (y : E3) (a b : TangentSpace 𝓘(ℝ, E3) y),
      (scaleMetric c hc (euclideanMetric (E := E3))).inner y a b =
        (scaleMetric c hc (DifferentialGeometry.FlatTorus.torMetric Λ)).inner (DifferentialGeometry.FlatTorus.torPi Λ y)
          (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) y a)
          (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) y b) := by
    intro y a b
    change c * (euclideanMetric (E := E3)).inner y a b =
      c * (DifferentialGeometry.FlatTorus.torMetric Λ).inner (DifferentialGeometry.FlatTorus.torPi Λ y)
        (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) y a)
        (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) y b)
    apply congrArg (fun r : ℝ => c * r)
    rw [← localPullMetric_inner (DifferentialGeometry.FlatTorus.torMetric Λ) (DifferentialGeometry.FlatTorus.torPi Λ)
      (DifferentialGeometry.FlatTorus.torPi_isLocalDiffeomorph Λ), DifferentialGeometry.FlatTorus.torMetric_localPull]
  have h := DifferentialGeometry.Geometry.Geodesic.Naturality.LocalIsometry.geoOn_map_localIso (I := 𝓘(ℝ, E3)) (J := 𝓘(ℝ, E3))
    (scaleMetric c hc (euclideanMetric (E := E3))) (scaleMetric c hc (DifferentialGeometry.FlatTorus.torMetric Λ))
    (DifferentialGeometry.FlatTorus.torPi_isLocalDiffeomorph Λ) hpres (γ := fun t : ℝ => x + t • v) (s := univ)
    isOpen_univ
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    (hE.isGeodesicOn univ)
  exact fun t => h t (mem_univ t)

end DifferentialGeometry.FlatTorus
