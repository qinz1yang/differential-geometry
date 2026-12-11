module

public import DifferentialGeometry.Geometry.Connection.SectionAlongSmooth
public import DifferentialGeometry.Geometry.Metric.SmoothTangentScaling
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

open DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology Bundle

open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation

namespace DifferentialGeometry.Geometry.Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def speed (g : SmoothRiemannianMetric I M) (c : ℝ → M) (x : ℝ) : ℝ :=
  Real.sqrt (g.inner (c x) (mfderiv 𝓘(ℝ, ℝ) I c x (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I c x (1 : ℝ)))

def unitTangent (g : SmoothRiemannianMetric I M) (c : ℝ → M) (x : ℝ) :
    TangentSpace I (c x) :=
  (speed g c x)⁻¹ • mfderiv 𝓘(ℝ, ℝ) I c x (1 : ℝ)

def Ds (g : SmoothRiemannianMetric I M) (c : ℝ → M)
    (V : ∀ x, TangentSpace I (c x)) (x : ℝ) : TangentSpace I (c x) :=
  (speed g c x)⁻¹ • covDerivAlong g c V x

def curvatureVector (g : SmoothRiemannianMetric I M) (c : ℝ → M) (x : ℝ) :
    TangentSpace I (c x) :=
  Ds g c (unitTangent g c) x

def curvatureSq (g : SmoothRiemannianMetric I M) (c : ℝ → M) (x : ℝ) : ℝ :=
  g.inner (c x) (curvatureVector g c x) (curvatureVector g c x)

def ds (g : SmoothRiemannianMetric I M) (c : ℝ → M) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (speed g c x)⁻¹ * deriv f x

def normalCurvatureDerivative (g : SmoothRiemannianMetric I M) (c : ℝ → M)
    (x : ℝ) : TangentSpace I (c x) :=
  Ds g c (curvatureVector g c) x + curvatureSq g c x • unitTangent g c x

omit [FiniteDimensional ℝ E] in
theorem contMDiff_velocity {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun x => velocityLift (𝕜 := ℝ) (I := I) c x) := by
  intro x
  exact hc.contMDiffAt.velocityLift (m := ∞) (by simp)

omit [FiniteDimensional ℝ E] in
theorem contDiff_speed (g : SmoothRiemannianMetric I M) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hi : ∀ x, mfderiv 𝓘(ℝ, ℝ) I c x (1 : ℝ) ≠ 0) :
    ContDiff ℝ ∞ (speed g c) := by
  have hvel := contMDiff_velocity (I := I) hc
  have hinner : ContDiff ℝ ∞
      (fun x => g.inner (c x) (mfderiv 𝓘(ℝ, ℝ) I c x (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I c x (1 : ℝ))) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have hs : ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun s => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (c s)
          (g.inner (c s) (mfderiv 𝓘(ℝ, ℝ) I c s (1 : ℝ))
            (mfderiv 𝓘(ℝ, ℝ) I c s (1 : ℝ)))) x := by
      apply ContMDiffAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E)
      · exact g.contMDiff.contMDiffAt.comp x hc.contMDiffAt
      · exact hvel.contMDiffAt
      · exact hvel.contMDiffAt
    exact (contMDiffAt_totalSpace_iff.mp hs).2.contDiffAt
  change ContDiff ℝ ∞ (fun x => Real.sqrt
    (g.inner (c x) (mfderiv 𝓘(ℝ, ℝ) I c x (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I c x (1 : ℝ))))
  exact hinner.sqrt (fun x => ne_of_gt (g.pos (c x) (mfderiv 𝓘(ℝ, ℝ) I c x (1 : ℝ)) (hi x)))

omit [FiniteDimensional ℝ E] in
theorem contMDiff_unitTangent (g : SmoothRiemannianMetric I M) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hi : ∀ x, mfderiv 𝓘(ℝ, ℝ) I c x (1 : ℝ) ≠ 0) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (c x) (unitTangent g c x)) := by
  have hs := (contDiff_speed g hc hi).inv
    (fun x => ne_of_gt (Real.sqrt_pos.mpr (g.pos (c x) (mfderiv 𝓘(ℝ, ℝ) I c x (1 : ℝ)) (hi x))))
  have hvel := contMDiff_velocity (I := I) hc
  intro x
  change ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞
    (fun y => TotalSpace.mk' E (velocityLift (𝕜 := ℝ) (I := I) c y).proj
      ((speed g c y)⁻¹ • (velocityLift (𝕜 := ℝ) (I := I) c y).snd)) x
  exact contMDiffAt_tangent_smul (J := 𝓘(ℝ, ℝ)) (a := fun y => (speed g c y)⁻¹)
    (v := fun y => velocityLift (𝕜 := ℝ) (I := I) c y) (x := x)
    hs.contMDiff.contMDiffAt (hvel x)

theorem contMDiff_curvatureVector [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c)
    (hi : ∀ x, mfderiv 𝓘(ℝ, ℝ) I c x (1 : ℝ) ≠ 0) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (c x) (curvatureVector g c x)) := by
  have hT := contMDiff_unitTangent g hc hi
  have hDT := contMDiff_covDerivAlong g hT
  have hs := (contDiff_speed g hc hi).inv
    (fun x => ne_of_gt (Real.sqrt_pos.mpr (g.pos (c x) (mfderiv 𝓘(ℝ, ℝ) I c x (1 : ℝ)) (hi x))))
  intro x
  simpa only [curvatureVector, Ds] using
    contMDiffAt_tangent_smul (J := 𝓘(ℝ, ℝ)) (a := fun y => (speed g c y)⁻¹)
      (v := fun y => TotalSpace.mk' E (c y) (covDerivAlong g c (unitTangent g c) y))
      (x := x) hs.contMDiff.contMDiffAt (hDT x)

theorem contDiff_curvatureSq [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c)
    (hi : ∀ x, mfderiv 𝓘(ℝ, ℝ) I c x (1 : ℝ) ≠ 0) :
    ContDiff ℝ ∞ (curvatureSq g c) := by
  have hH := contMDiff_curvatureVector g hc hi
  have hinner : ContDiff ℝ ∞
      (fun x => g.inner (c x) (curvatureVector g c x) (curvatureVector g c x)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have hs : ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun s => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (c s)
          (g.inner (c s) (curvatureVector g c s) (curvatureVector g c s))) x := by
      apply ContMDiffAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E)
      · exact g.contMDiff.contMDiffAt.comp x hc.contMDiffAt
      · exact hH.contMDiffAt
      · exact hH.contMDiffAt
    exact (contMDiffAt_totalSpace_iff.mp hs).2.contDiffAt
  change ContDiff ℝ ∞ (fun x => g.inner (c x) (curvatureVector g c x) (curvatureVector g c x))
  exact hinner

theorem inner_curvatureVector_unitTangent [I.Boundaryless] {g : SmoothRiemannianMetric I M}
    {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c)
    (hi : ∀ x, mfderiv 𝓘(ℝ, ℝ) I c x (1 : ℝ) ≠ 0) (x : ℝ) :
    g.inner (c x) (unitTangent g c x) (unitTangent g c x) = 1 ∧
    g.inner (c x) (curvatureVector g c x) (unitTangent g c x) = 0 ∧
    g.inner (c x) (Ds g c (curvatureVector g c) x) (unitTangent g c x) =
      -curvatureSq g c x := by
  have hT := contMDiff_unitTangent g hc hi
  have hH := contMDiff_curvatureVector g hc hi
  have hTdiff (y : ℝ) : DifferentiableAt ℝ (chartRepAt (I := I) c (unitTangent g c) y) y :=
    Connection.ParallelTransport.Derivative.differentiableAt_chartRepAt_of_contMDiffAt_two (I := I) (γ := c)
      (V := unitTangent g c) (t := y) ((hT.contMDiffAt (x := y)).of_le (by norm_num))
  have hHdiff (y : ℝ) : DifferentiableAt ℝ (chartRepAt (I := I) c (curvatureVector g c) y) y :=
    Connection.ParallelTransport.Derivative.differentiableAt_chartRepAt_of_contMDiffAt_two (I := I) (γ := c)
      (V := curvatureVector g c) (t := y) ((hH.contMDiffAt (x := y)).of_le (by norm_num))
  have hunit (y : ℝ) :
      g.inner (c y) (unitTangent g c y) (unitTangent g c y) = 1 := by
    have hs : speed g c y ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (g.pos (c y) (mfderiv 𝓘(ℝ, ℝ) I c y (1 : ℝ)) (hi y)))
    have hsq : speed g c y ^ 2 =
        g.inner (c y) (mfderiv 𝓘(ℝ, ℝ) I c y (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I c y (1 : ℝ)) :=
      Real.sq_sqrt (g.pos (c y) (mfderiv 𝓘(ℝ, ℝ) I c y (1 : ℝ)) (hi y)).le
    simp only [unitTangent, map_smul, smul_apply, smul_eq_mul]
    rw [← hsq]
    field_simp [hs]
  have hdT := inner_deriv_at (I := I) (n := ∞) (by simp) g c
    (unitTangent g c) (unitTangent g c) x hc.contMDiffAt (hTdiff x) (hTdiff x)
  have heqT : (fun y => g.inner (c y) (unitTangent g c y) (unitTangent g c y)) = fun _ => 1 :=
    funext hunit
  rw [heqT] at hdT
  have hzT := hdT.unique (hasDerivAt_const x (1 : ℝ))
  rw [g.symm (c x) (unitTangent g c x)] at hzT
  have hzeroT_all (y : ℝ) : g.inner (c y) (covDerivAlong g c (unitTangent g c) y)
      (unitTangent g c y) = 0 := by
    have hd := inner_deriv_at (I := I) (n := ∞) (by simp) g c
      (unitTangent g c) (unitTangent g c) y hc.contMDiffAt (hTdiff y) (hTdiff y)
    rw [heqT] at hd
    have hz := hd.unique (hasDerivAt_const y (1 : ℝ))
    rw [g.symm (c y) (unitTangent g c y)] at hz
    linarith
  have hzeroT := hzeroT_all x
  have horth (y : ℝ) :
      g.inner (c y) (curvatureVector g c y) (unitTangent g c y) = 0 := by
    change g.inner (c y) ((speed g c y)⁻¹ • covDerivAlong g c (unitTangent g c) y)
      (unitTangent g c y) = 0
    rw [map_smul, smul_apply, smul_eq_mul, hzeroT_all y, mul_zero]
  have hdH := inner_deriv_at (I := I) (n := ∞) (by simp) g c
    (curvatureVector g c) (unitTangent g c) x hc.contMDiffAt (hHdiff x) (hTdiff x)
  have heqH : (fun y => g.inner (c y) (curvatureVector g c y) (unitTangent g c y)) =
      fun _ => 0 := funext horth
  rw [heqH] at hdH
  have hzH := hdH.unique (hasDerivAt_const x (0 : ℝ))
  have hspeed_ne : speed g c x ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (g.pos (c x) (mfderiv 𝓘(ℝ, ℝ) I c x (1 : ℝ)) (hi x)))
  have hDT : covDerivAlong g c (unitTangent g c) x = speed g c x • curvatureVector g c x := by
    change covDerivAlong g c (unitTangent g c) x =
      speed g c x • ((speed g c x)⁻¹ • covDerivAlong g c (unitTangent g c) x)
    rw [smul_smul, mul_inv_cancel₀ hspeed_ne, one_smul]
  have hcross : g.inner (c x) (curvatureVector g c x)
      (covDerivAlong g c (unitTangent g c) x) = speed g c x * curvatureSq g c x := by
    rw [hDT, (g.inner (c x) (curvatureVector g c x)).map_smul, smul_eq_mul, curvatureSq]
  have hzH' : g.inner (c x) (covDerivAlong g c (curvatureVector g c) x)
      (unitTangent g c x) + speed g c x * curvatureSq g c x = 0 := by
    simpa only [hcross, add_comm] using hzH
  have hzH'' : g.inner (c x) (covDerivAlong g c (curvatureVector g c) x)
      (unitTangent g c x) = -(speed g c x * curvatureSq g c x) := by linarith
  refine ⟨hunit x, horth x, ?_⟩
  calc
    g.inner (c x) (Ds g c (curvatureVector g c) x) (unitTangent g c x)
        = (speed g c x)⁻¹ *
            g.inner (c x) (covDerivAlong g c (curvatureVector g c) x) (unitTangent g c x) := by
          simp only [Ds, map_smul, smul_apply, smul_eq_mul]
    _ = -curvatureSq g c x := by
          rw [hzH'']
          field_simp [hspeed_ne]

theorem normSq_normalCurvatureDerivative [I.Boundaryless] {g : SmoothRiemannianMetric I M}
    {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c)
    (hi : ∀ x, mfderiv 𝓘(ℝ, ℝ) I c x (1 : ℝ) ≠ 0) (x : ℝ) :
    g.inner (c x) (Ds g c (curvatureVector g c) x) (Ds g c (curvatureVector g c) x) =
      g.inner (c x) (normalCurvatureDerivative g c x) (normalCurvatureDerivative g c x) +
        curvatureSq g c x ^ 2 ∧
    g.inner (c x) (normalCurvatureDerivative g c x) (curvatureVector g c x) =
      (1 / 2) * ds g c (fun y => g.inner (c y) (curvatureVector g c y)
        (curvatureVector g c y)) x ∧
    (ds g c (fun y => g.inner (c y) (curvatureVector g c y) (curvatureVector g c y)) x) ^ 2 ≤
      4 * curvatureSq g c x * g.inner (c x) (normalCurvatureDerivative g c x)
        (normalCurvatureDerivative g c x) := by
  have hgeom := inner_curvatureVector_unitTangent (I := I) (g := g) hc hi x
  have hT := contMDiff_unitTangent g hc hi
  have hH := contMDiff_curvatureVector g hc hi
  have hHdiff : DifferentiableAt ℝ (chartRepAt (I := I) c (curvatureVector g c) x) x :=
    Connection.ParallelTransport.Derivative.differentiableAt_chartRepAt_of_contMDiffAt_two (I := I) (γ := c)
      (V := curvatureVector g c) (t := x) ((hH.contMDiffAt (x := x)).of_le (by norm_num))
  have hspeed_ne : speed g c x ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (g.pos (c x) (mfderiv 𝓘(ℝ, ℝ) I c x (1 : ℝ)) (hi x)))
  have hfirst :
      g.inner (c x) (Ds g c (curvatureVector g c) x) (Ds g c (curvatureVector g c) x) =
        g.inner (c x) (normalCurvatureDerivative g c x) (normalCurvatureDerivative g c x) +
          curvatureSq g c x ^ 2 := by
    simp only [normalCurvatureDerivative, map_add, add_apply, map_smul, smul_apply,
      smul_eq_mul]
    rw [g.symm (c x) (unitTangent g c x) (Ds g c (curvatureVector g c) x),
      g.symm (c x) (unitTangent g c x) (unitTangent g c x), hgeom.2.2, hgeom.1]
    ring
  have hdH := inner_deriv_at (I := I) (n := ∞) (by simp) g c
    (curvatureVector g c) (curvatureVector g c) x hc.contMDiffAt hHdiff hHdiff
  have hderiv : deriv (fun y => g.inner (c y) (curvatureVector g c y)
      (curvatureVector g c y)) x =
      2 * g.inner (c x) (covDerivAlong g c (curvatureVector g c) x)
        (curvatureVector g c x) := by
    rw [hdH.deriv,
      g.symm (c x) (covDerivAlong g c (curvatureVector g c) x) (curvatureVector g c x)]
    ring
  have hsecond :
      g.inner (c x) (normalCurvatureDerivative g c x) (curvatureVector g c x) =
        (1 / 2) * ds g c (fun y => g.inner (c y) (curvatureVector g c y)
          (curvatureVector g c y)) x := by
    simp only [normalCurvatureDerivative, ds, map_add, add_apply, map_smul, smul_apply,
      smul_eq_mul]
    rw [g.symm (c x) (unitTangent g c x) (curvatureVector g c x), hgeom.2.1, hderiv]
    simp only [curvatureVector, Ds, map_smul, smul_apply, smul_eq_mul]
    field_simp [hspeed_ne]
    ring
  have hcs := DifferentialGeometry.SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq
    (I := I) (M := M) g (c x) (normalCurvatureDerivative g c x) (curvatureVector g c x)
  have hthird :
      (ds g c (fun y => g.inner (c y) (curvatureVector g c y) (curvatureVector g c y)) x) ^ 2 ≤
        4 * curvatureSq g c x * g.inner (c x) (normalCurvatureDerivative g c x)
          (normalCurvatureDerivative g c x) := by
    rw [show (ds g c (fun y => g.inner (c y) (curvatureVector g c y)
        (curvatureVector g c y)) x) ^ 2 =
        4 * (g.inner (c x) (normalCurvatureDerivative g c x)
          (curvatureVector g c x)) ^ 2 by rw [hsecond]; ring]
    rw [curvatureSq]
    nlinarith [hcs]
  exact ⟨hfirst, hsecond, hthird⟩

end DifferentialGeometry.Geometry.Curve
