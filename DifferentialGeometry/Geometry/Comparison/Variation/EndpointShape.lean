module

public import DifferentialGeometry.Geometry.Comparison.HopfRinow.GeodesicSpeedBound
public import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.CurvatureCommutation

public section

noncomputable section

open Set Filter Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison

open DifferentialGeometry.Geometry.Comparison.Variation.Coordinates
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison.HopfRinow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem launch_sq_deriv
    (g : SmoothRiemannianMetric I M) (p : M) (u w : E) :
    HasDerivAt
      (fun s : ℝ => g.inner p (u + s • w) (u + s • w))
      (2 * g.inner p u w) 0 := by
  let gp : E →L[ℝ] E →L[ℝ] ℝ := g.inner p
  have hexpand :
      (fun s : ℝ => g.inner p (u + s • w) (u + s • w)) =
        fun s : ℝ =>
          gp u u + s * (gp u w + gp w u) + s ^ 2 * gp w w := by
    funext s
    change gp (u + s • w) (u + s • w) = _
    simp only [map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul]
    ring
  rw [hexpand]
  have hconst : HasDerivAt (fun _ : ℝ => gp u u) 0 0 :=
    hasDerivAt_const 0 _
  have hlinear :
      HasDerivAt (fun s : ℝ => s * (gp u w + gp w u))
        (gp u w + gp w u) 0 := by
    simpa using
      (hasDerivAt_id (0 : ℝ)).mul_const (gp u w + gp w u)
  have hquad : HasDerivAt (fun s : ℝ => s ^ 2 * gp w w) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (gp w w)
  have hsum :
      HasDerivAt
        (fun s : ℝ =>
          gp u u + s * (gp u w + gp w u) + s ^ 2 * gp w w)
        (gp u w + gp w u) 0 := by
    have hraw : HasDerivAt
        (((fun _ : ℝ => gp u u) + fun s => s * (gp u w + gp w u)) +
          fun s => s ^ 2 * gp w w) (gp u w + gp w u) 0 :=
      ((hconst.add hlinear).add hquad).congr_deriv (by simp)
    refine hraw.congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun s => rfl
  have hsymm : gp w u = gp u w := g.symm p w u
  have hvalue : (2 : ℝ) * gp u w = gp u w + gp w u := by
    rw [hsymm]
    ring
  exact hvalue ▸ hsum

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
theorem covDerivAlong_normalized_longitudinal_eq
    {g : SmoothRiemannianMetric I M} {F : ℝ → ℝ → M} {p : M} {u w : TangentSpace I p}
    (hF : IsSmoothVariation (I := I) F)
    (hF0 : ∀ s : ℝ, F s 0 = p)
    (hV0 : ∀ s : ℝ,
      mfderiv (𝓘(ℝ, ℝ)) I (fun t : ℝ => F s t) 0 (1 : ℝ) = u + s • w)
    (hgeo : ∀ s : ℝ, IsGeodesic (I := I) g (fun t : ℝ => F s t))
    (hu : 0 < g.inner p u u) :
    let γ : ℝ → M := fun t => F 0 t
    let J : ∀ t, TangentSpace I (γ t) := fun t =>
      mfderiv (𝓘(ℝ, ℝ)) I (fun s : ℝ => F s t) 0 (1 : ℝ)
    let V : ∀ s, TangentSpace I (F s 1) := fun s =>
      mfderiv (𝓘(ℝ, ℝ)) I (fun t : ℝ => F s t) 1 (1 : ℝ)
    covDerivAlong (I := I) g (fun s : ℝ => F s 1)
        (fun s => (Real.sqrt (g.inner (F s 1) (V s) (V s)))⁻¹ • V s) 0 =
      (Real.sqrt (g.inner p u u))⁻¹ • covDerivAlong (I := I) g γ J 1
        - (g.inner p u w / (Real.sqrt (g.inner p u u)) ^ 3) • V 0 := by
  dsimp only
  let γ : ℝ → M := fun t => F 0 t
  let η : ℝ → M := fun s => F s 1
  let J : ∀ t, TangentSpace I (γ t) := fun t =>
    mfderiv (𝓘(ℝ, ℝ)) I (fun s : ℝ => F s t) 0 (1 : ℝ)
  let V : ∀ s, TangentSpace I (η s) := fun s =>
    mfderiv (𝓘(ℝ, ℝ)) I (fun t : ℝ => F s t) 1 (1 : ℝ)
  let a : ℝ → ℝ := fun s =>
    Real.sqrt (g.inner (F s 1) (V s) (V s))
  have hVdiff : DifferentiableAt ℝ (chartRepAt (I := I) η V 0) 0 := by
    change DifferentiableAt ℝ
      (chartRepAt (I := I) (fun s : ℝ => F s 1)
        (fun s : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun t : ℝ => F s t) 1 (1 : ℝ)) 0) 0
    exact Variation.Covariant.slice_longitudinalField_transverse_chartRep_differentiableAt
      (I := I) F hF 1
  have hspeed_eq : ∀ s : ℝ,
      g.inner (F s 1) (V s) (V s) =
        g.inner p (u + s • w) (u + s • w) := by
    intro s
    have hslice : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun t : ℝ => F s t) univ := by
      have hincl : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 8
          (fun t : ℝ => (s, t)) :=
        contMDiff_const.prodMk contMDiff_id
      exact ((hF : ContMDiff _ _ _ _).comp hincl).contMDiffOn.of_le (by norm_num)
    have hconst := isGeodesicOn_speedSq_const (I := I) g
      (γ := fun t : ℝ => F s t) (s := univ) (t₀ := 1) (t₁ := 0)
      isOpen_univ (fun t _ => hgeo s t) hslice (by simp)
    change g.inner (F s 1)
        (mfderiv (𝓘(ℝ, ℝ)) I (fun t : ℝ => F s t) 1 (1 : ℝ))
        (mfderiv (𝓘(ℝ, ℝ)) I (fun t : ℝ => F s t) 1 (1 : ℝ)) =
      g.inner p (u + s • w) (u + s • w)
    calc
      _ = g.inner (F s 0)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun t : ℝ => F s t) 0 (1 : ℝ))
          (mfderiv (𝓘(ℝ, ℝ)) I (fun t : ℝ => F s t) 0 (1 : ℝ)) := hconst
      _ = g.inner p (u + s • w) (u + s • w) := by
        rw [hF0 s]
        exact congrArg₂ (fun x y => g.inner p x y) (hV0 s) (hV0 s)
  have hspeed : HasDerivAt (fun s : ℝ => g.inner (F s 1) (V s) (V s))
      (2 * g.inner p u w) 0 :=
    (launch_sq_deriv (I := I) g p (u : E) (w : E)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hspeed_eq)
  have hsq_ne : g.inner (F 0 1) (V 0) (V 0) ≠ 0 := by
    have h := hspeed_eq 0
    rw [h]
    simpa only [zero_smul, add_zero] using hu.ne'
  have ha0_eq : a 0 = Real.sqrt (g.inner p u u) := by
    change Real.sqrt (g.inner (F 0 1) (V 0) (V 0)) =
      Real.sqrt (g.inner p u u)
    rw [hspeed_eq 0]
    simp only [zero_smul, add_zero]
  have ha : HasDerivAt a
      ((2 * g.inner p u w) / (2 * Real.sqrt (g.inner p u u))) 0 := by
    change HasDerivAt
      (fun s : ℝ => Real.sqrt (g.inner (F s 1) (V s) (V s)))
      ((2 * g.inner p u w) / (2 * Real.sqrt (g.inner p u u))) 0
    rw [← ha0_eq]
    exact hspeed.sqrt hsq_ne
  have ha0 : a 0 ≠ 0 := by
    rw [ha0_eq]
    exact Real.sqrt_ne_zero'.mpr hu
  have hainv : HasDerivAt (fun s : ℝ => (a s)⁻¹)
      (-((2 * g.inner p u w) /
          (2 * Real.sqrt (g.inner p u u))) / (a 0) ^ 2) 0 :=
    ha.inv ha0
  have hsmul :=
    Connection.ParallelTransport.Derivative.covDerivAlong_smulFun (I := I) g η (fun s => (a s)⁻¹) V 0
      hainv.differentiableAt hVdiff
  rw [hainv.deriv] at hsmul
  have hcomm' :
      covDerivAlong (I := I) g η V 0 =
        covDerivAlong (I := I) g γ J 1 := by
    have h := Variation.FirstVariation.commute_ds_dt_intrinsic (I := I) g F hF 1
    change covDerivAlong (I := I) g η V 0 =
      covDerivAlong (I := I) g γ J 1 at h
    exact h
  have ha0_eq' : a 0 = Real.sqrt (g.inner p u u) := ha0_eq
  simp only [ha0_eq'] at hsmul
  have hroot_ne : Real.sqrt (g.inner p u u) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr hu
  have hcoef :
      -((2 * g.inner p u w) /
          (2 * Real.sqrt (g.inner p u u))) /
          (Real.sqrt (g.inner p u u)) ^ 2 =
        -(g.inner p u w /
          (Real.sqrt (g.inner p u u)) ^ 3) := by
    field_simp [hroot_ne]
  have halgebra :
      (-((2 * g.inner p u w) / (2 * Real.sqrt (g.inner p u u))) /
          (Real.sqrt (g.inner p u u)) ^ 2) • V 0 +
          (Real.sqrt (g.inner p u u))⁻¹ •
            covDerivAlong (I := I) g η V 0 =
        (Real.sqrt (g.inner p u u))⁻¹ •
            covDerivAlong (I := I) g η V 0 -
          (g.inner p u w / (Real.sqrt (g.inner p u u)) ^ 3) • V 0 := by
    rw [hcoef, neg_smul]
    abel
  calc
    _ = (-((2 * g.inner p u w) / (2 * Real.sqrt (g.inner p u u))) /
          (Real.sqrt (g.inner p u u)) ^ 2) • V 0 +
          (Real.sqrt (g.inner p u u))⁻¹ •
            covDerivAlong (I := I) g η V 0 := hsmul
    _ = (Real.sqrt (g.inner p u u))⁻¹ •
            covDerivAlong (I := I) g η V 0 -
          (g.inner p u w / (Real.sqrt (g.inner p u u)) ^ 3) • V 0 := halgebra
    _ = _ := by rw [hcomm']

end DifferentialGeometry.Geometry.Comparison
