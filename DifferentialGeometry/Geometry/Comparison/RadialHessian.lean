module

public import DifferentialGeometry.Geometry.Comparison.DistanceIndex
public import DifferentialGeometry.Geometry.Curvature.Coordinates.RiemannTensorBridge

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Filter Function Manifold Set
open scoped ContDiff Manifold Matrix Topology

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian

open Exponential
open Variation
open CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

theorem intrinsicJacobi_endpoint_deriv_le_of_nonneg_curvature
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u w : TangentSpace I p) (L : Real)
    (hL : 0 < L)
    (hu : g.inner p u u = 1)
    (huw : g.inner p u w = 0)
    (hmin : ∀ η : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 η (Set.Icc 0 L) →
      η 0 = p →
      η L = intrinsicGeodesic (I := I) g hEnorm p u L →
      arcLength (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u) 0 L ≤
        arcLength (I := I) g η 0 L)
    (hsec : ∀ t ∈ Set.Icc (0 : Real) L,
      ∀ Z : TangentSpace I
          (intrinsicGeodesic (I := I) g hEnorm p u t),
        0 ≤ metricRm04StandardAt (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u t) Z
          (curveVelocity (I := I)
            (intrinsicGeodesic (I := I) g hEnorm p u) t)
          (curveVelocity (I := I)
            (intrinsicGeodesic (I := I) g hEnorm p u) t) Z) :
    let γ : Real → M := intrinsicGeodesic (I := I) g hEnorm p u
    let J := intrinsicJacobi (I := I) g hEnorm p u w
    g.inner (γ L) (covDerivAlong (I := I) g γ J L) (J L) ≤
      g.inner (γ L) (J L) (J L) / L := by
  classical
  let : TopologicalSpace (TotalSpace E (TangentSpace I : M → Type _)) := inferInstance
  dsimp only
  let γ := intrinsicGeodesic (I := I) g hEnorm p u
  let J := intrinsicJacobi (I := I) g hEnorm p u w
  have hγ : ContMDiff 𝓘(Real, Real) I ∞ γ := intrinsicGeodesic_contMDiff (I := I) g hEnorm p u
  have hgeo : Geodesic.IsGeodesic (I := I) g γ := intrinsicGeodesic_isGeodesic (I := I) g hEnorm p u
  have hunit0 : g.inner (γ 0) (curveVelocity (I := I) γ 0) (curveVelocity (I := I) γ 0) = 1 :=
    (intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p u 0).trans hu
  obtain ⟨F, hFdiff, hFpar, hFON, hFperp, hFbundle⟩ :=
    exists_parallel_perp_frame (I := I) g γ hγ hL (hgeo.isGeodesicOn (Icc 0 L)) hunit0
  let e : Fin (Module.finrank Real E - 1) → ∀ t, TangentSpace I (γ t) := fun i => (F i).toFun
  let c := perpCoeff (I := I) g e J L
  let z : Real → EuclideanSpace Real (Fin (Module.finrank Real E - 1)) := fun t => (t / L) • c
  let dz : Real → EuclideanSpace Real (Fin (Module.finrank Real E - 1)) := fun _ => (1 / L) • c
  have hz : ContDiff Real ∞ z := (contDiff_id.div_const L).smul_const c
  have hdz : deriv z = dz := by
    funext t
    exact (((hasDerivAt_id t).div_const L).smul_const c).deriv
  have hbound := intrinsicJacobi_endpoint_indexForm_le_of_minimizing
    (I := I) g hEnorm p u w L hL hu huw hmin e hFdiff hFpar hFON hFperp hFbundle
    (fun t => t / L) (contDiff_id.div_const L) (by simp) (div_self hL.ne')
  dsimp only at hbound
  have hidx := perpLift_indexForm (I := I) g γ e z z 0 L
    (fun t _ => hz.differentiable (by simp) t) (fun t _ => hz.differentiable (by simp) t)
    (fun i t ht => hFdiff i t (by simpa [uIcc_of_le hL.le] using ht))
    (fun i t ht => hFpar i t (by simpa [uIcc_of_le hL.le] using ht))
    (fun t ht => hFON t (by simpa [uIcc_of_le hL.le] using ht))
  rw [hdz] at hidx
  have hbound' : g.inner (γ L) (covDerivAlong (I := I) g γ J L) (J L) ≤
      DifferentialGeometry.Analysis.ODE.indexForm (perpCurvOp (I := I) g γ e) 0 L z dz z dz :=
    hbound.trans_eq hidx
  have hnorm : inner Real c c = g.inner (γ L) (J L) (J L) := by
    have hspeed : 0 < g.inner (γ L) (curveVelocity (I := I) γ L) (curveVelocity (I := I) γ L) := by
      have heq : g.inner (γ L) (curveVelocity (I := I) γ L) (curveVelocity (I := I) γ L) = 1 :=
        (intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p u L).trans hu
      rw [heq]
      exact zero_lt_one
    have hperp : g.inner (γ L) (J L) (curveVelocity (I := I) γ L) = 0 := by
      rw [g.symm]
      exact intrinsicJacobi_perp_ne (I := I) g hEnorm p u w hL.ne' huw
    have hlift := perpLift_coeff (I := I) g e J L (by rw [Fintype.card_fin]) hspeed
      (fun i => hFperp L ⟨hL.le, le_rfl⟩ i) hperp
      (fun i j => hFON L ⟨hL.le, le_rfl⟩ i j)
    have hinner := perpLift_inner (I := I) g e c c L (fun i j => hFON L ⟨hL.le, le_rfl⟩ i j)
    change g.inner (γ L) (perpFrameLift (I := I) e (perpCoeff (I := I) g e J) L)
      (perpFrameLift (I := I) e (perpCoeff (I := I) g e J) L) = inner Real c c at hinner
    rw [hlift] at hinner
    exact hinner.symm
  have hcurv (t) (ht : t ∈ Icc (0 : Real) L) :
      0 ≤ inner Real (perpCurvOp (I := I) g γ e t (z t)) (z t) := by
    rw [perpCurv_inner (I := I) g γ e (z t) (z t) t]
    have : (leviCivitaConnection (I := I) g).ContMDiffCovariantDerivative ∞ := by
      rw [← LeviCivita_eq_leviCivitaConnection (I := I) g]
      infer_instance
    change 0 ≤ g.inner (γ t)
      ((riemannOp (leviCivitaConnection (I := I) g) (γ t))
        (perpFrameLift (I := I) e z t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t))
      (perpFrameLift (I := I) e z t)
    rw [g.symm]
    have hriem := eq_inner_riem (I := I) g (γ t)
      (perpFrameLift (I := I) e z t) (curveVelocity (I := I) γ t)
      (curveVelocity (I := I) γ t) (perpFrameLift (I := I) e z t)
    simp only [LeviCivita_eq_leviCivitaConnection (I := I) g] at hriem
    rw [← hriem]
    exact hsec t ht _
  have hint : IntervalIntegrable (DifferentialGeometry.Analysis.ODE.indexIntegrand
      (perpCurvOp (I := I) g γ e) z dz z dz) MeasureTheory.volume 0 L :=
    DifferentialGeometry.Analysis.ODE.intInt_indexIntegrand
      (perpCurv_smooth (I := I) g γ hγ e hFbundle).continuous.continuousOn
      hz.continuous.continuousOn continuousOn_const hz.continuous.continuousOn continuousOn_const
  have hmono := intervalIntegral.integral_mono_on hL.le hint
    (intervalIntegrable_const (c := (1 / L) ^ 2 * inner Real c c))
    (fun t ht => by
      dsimp only [DifferentialGeometry.Analysis.ODE.indexIntegrand, dz]
      rw [real_inner_smul_left, real_inner_smul_right]
      rw [pow_two, mul_assoc]
      exact sub_le_self _ (hcurv t ht))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  have halg : L * ((1 / L) ^ 2 * inner Real c c) = g.inner (γ L) (J L) (J L) / L := by
    rw [hnorm]
    field_simp
  rw [halg] at hmono
  exact hbound'.trans hmono

theorem _root_.DifferentialGeometry.Analysis.bilinear_le_of_orthogonal_decomposition
    {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
    (Q : F →L[Real] F →L[Real] Real)
    (T : F →ₗ[Real] F →ₗ[Real] Real)
    (Y Z V : F) (a L : Real)
    (hY : Y = Z + a • V) (hL : 0 < L)
    (hZZ : T Z Z ≤ Q Z Z / L)
    (hZV : T Z V = 0) (hVZ : T V Z = 0) (hVV : T V V = 0)
    (hQZV : Q Z V = 0) (hQVZ : Q V Z = 0) (hQVV : 0 ≤ Q V V) :
    T Y Y ≤ Q Y Y / L := by
  have hT : T Y Y = T Z Z := by
    rw [hY]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hZV, hVZ, hVV, smul_zero, add_zero]
  have hQ : Q Y Y = Q Z Z + a ^ 2 * Q V V := by
    rw [hY]
    simp only [map_add, map_smul, add_apply, smul_apply, hQZV, hQVZ,
      smul_eq_mul, mul_zero, add_zero, zero_add]
    rw [pow_two, mul_assoc]
  have hnorm : Q Z Z ≤ Q Y Y := by
    rw [hQ]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg a) hQVV)
  exact hT.trans_le (hZZ.trans ((div_le_div_iff_of_pos_right hL).2 hnorm))

end Riemannian
end Geometry
end DifferentialGeometry

end
