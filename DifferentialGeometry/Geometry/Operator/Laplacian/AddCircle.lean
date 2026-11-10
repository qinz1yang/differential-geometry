module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.AddCircle
public import DifferentialGeometry.Geometry.Operator.Laplacian.OneDimensional
public import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
open Filter
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

namespace AddCircle

private abbrev toReal {t : ℝ} (v : TangentSpace 𝓘(ℝ) t) : ℝ :=
  NormedSpace.fromTangentSpace (𝕜 := ℝ) (v := t) v

private noncomputable def lineMetric
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    SmoothRiemannianMetric 𝓘(ℝ) ℝ :=
  localPullMetric g (fun t : ℝ => (t : AddCircle (1 : ℝ))) isLocalDiffeomorph_coe

private theorem lineMetric_isometry
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (x : ℝ)
    (v w : TangentSpace 𝓘(ℝ) x) :
    (lineMetric g).inner x v w =
      g.inner (x : AddCircle (1 : ℝ))
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => (t : AddCircle (1 : ℝ))) x v)
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => (t : AddCircle (1 : ℝ))) x w) := by
  rw [lineMetric, localPullMetric_inner]

private theorem lineMetric_coefficient
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (x : ℝ)
    (v w : TangentSpace 𝓘(ℝ) x) :
    (lineMetric g).inner x v w =
      g.inner (x : AddCircle (1 : ℝ))
        (parameterTangent (x : AddCircle (1 : ℝ)))
        (parameterTangent (x : AddCircle (1 : ℝ))) * toReal v * toReal w := by
  rw [lineMetric_isometry]
  have hv : ((toReal v : ℝ) : TangentSpace 𝓘(ℝ) x) = v := by
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (v := x)).symm (toReal v) = v
    rw [show toReal v =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (v := x)) v by rfl]
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hw : ((toReal w : ℝ) : TangentSpace 𝓘(ℝ) x) = w := by
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (v := x)).symm (toReal w) = w
    rw [show toReal w =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (v := x)) w by rfl]
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hflat : flatMetric.inner (x : AddCircle (1 : ℝ))
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => (t : AddCircle (1 : ℝ))) x
        ((toReal v : ℝ) : TangentSpace 𝓘(ℝ) x))
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => (t : AddCircle (1 : ℝ))) x
        ((toReal w : ℝ) : TangentSpace 𝓘(ℝ) x)) =
      toReal v * toReal w :=
    flatMetric_inner_mfderiv_coe x (toReal v) (toReal w)
  rw [hv, hw] at hflat
  have hg_flat : g.inner (x : AddCircle (1 : ℝ))
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => (t : AddCircle (1 : ℝ))) x v)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => (t : AddCircle (1 : ℝ))) x w) =
      metricCoefficient g (x : AddCircle (1 : ℝ)) *
        flatMetric.inner (x : AddCircle (1 : ℝ))
          (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => (t : AddCircle (1 : ℝ))) x v)
          (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => (t : AddCircle (1 : ℝ))) x w) := by
    rw [← metricOfCoefficient_metricCoefficient g, metricOfCoefficient_inner,
      metricCoefficient_metricOfCoefficient]
  rw [hg_flat, hflat]
  rw [metricCoefficient_apply]
  change ((g.inner (x : AddCircle (1 : ℝ))
      (parameterTangent (x : AddCircle (1 : ℝ)))
      (parameterTangent (x : AddCircle (1 : ℝ)))) * (toReal v * toReal w)) =
    ((g.inner (x : AddCircle (1 : ℝ))
      (parameterTangent (x : AddCircle (1 : ℝ)))
      (parameterTangent (x : AddCircle (1 : ℝ)))) * toReal v * toReal w)
  ring


theorem gradientFun_parameterTangent
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (f : AddCircle (1 : ℝ) → ℝ) (z : AddCircle (1 : ℝ)) :
    gradientFun g f z =
      ((show ℝ from mvfderiv 𝓘(ℝ, ℝ) f z (parameterTangent z)) /
        g.inner z (parameterTangent z) (parameterTangent z)) • parameterTangent z := by
  apply inner_parameterTangent_injective g z
  dsimp only
  rw [inner_gradientFun, map_smul, smul_apply]
  change _ = (_ / _) * _
  rw [div_mul_cancel₀ _ (parameterTangent_inner_pos g z).ne']

theorem divergence_parameterTangent
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (z : AddCircle (1 : ℝ)) :
    divergence (leviCivitaConnection g) parameterTangent z =
      (show ℝ from mvfderiv 𝓘(ℝ, ℝ)
        (fun y => g.inner y (parameterTangent y) (parameterTangent y)) z
        (parameterTangent z)) / (2 * g.inner z (parameterTangent z) (parameterTangent z)) := by
  let q : AddCircle (1 : ℝ) → ℝ := fun y =>
    g.inner y (parameterTangent y) (parameterTangent y)
  have heq : ((leviCivitaConnection g).toFun parameterTangent z).toLinearMap =
      (((2 * q z)⁻¹ • mvfderiv 𝓘(ℝ, ℝ) q z).toLinearMap).smulRight
        (parameterTangent z) := by
    apply LinearMap.ext
    intro v
    change (leviCivitaConnection g).toFun parameterTangent z v = _
    rw [← LeviCivita_eq_leviCivitaConnection (I := 𝓘(ℝ, ℝ)) g]
    rw [LeviCivita_parameterTangent]
    change (_ / (2 * q z)) • parameterTangent z =
      ((2 * q z)⁻¹ * _) • parameterTangent z
    rw [div_eq_mul_inv, mul_comm]
    rfl
  rw [divergence, heq, LinearMap.trace_smulRight]
  change (2 * q z)⁻¹ * _ = _ / (2 * q z)
  rw [div_eq_mul_inv, mul_comm]
  rfl

theorem laplacian_parameterTangent
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {f : AddCircle (1 : ℝ) → ℝ} {z : AddCircle (1 : ℝ)}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 f z) :
    laplacian (leviCivitaConnection g) g f z =
      (g.inner z (parameterTangent z) (parameterTangent z))⁻¹ *
        (show ℝ from mvfderiv 𝓘(ℝ, ℝ)
          (fun y => mvfderiv 𝓘(ℝ, ℝ) f y (parameterTangent y)) z
          (parameterTangent z)) -
        (show ℝ from mvfderiv 𝓘(ℝ, ℝ)
          (fun y => g.inner y (parameterTangent y) (parameterTangent y)) z
          (parameterTangent z)) /
            (2 * (g.inner z (parameterTangent z) (parameterTangent z)) ^ 2) *
              (show ℝ from mvfderiv 𝓘(ℝ, ℝ) f z (parameterTangent z)) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  let q : AddCircle (1 : ℝ) → ℝ := fun y =>
    g.inner y (parameterTangent y) (parameterTangent y)
  let F : ℝ → ℝ := fun t => f (t : AddCircle (1 : ℝ))
  have hcoe : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 2 (fun t : ℝ => (t : AddCircle (1 : ℝ))) x :=
    contMDiff_coe.contMDiffAt.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have hF : ContDiffAt ℝ 2 F x := (hf.comp x hcoe).contDiffAt
  let U : Set ℝ := Set.Ioo (x - 1 / 2) (x + 1 / 2)
  have hUopen : IsOpen U := isOpen_Ioo
  have hxU : x ∈ U := by
    constructor <;> norm_num
  have hinj : Set.InjOn (fun t : ℝ => (t : AddCircle (1 : ℝ))) U := by
    intro y hy z hz hyz
    dsimp only [U] at hy hz
    have hyI : y ∈ Set.Ico (x - 1 / 2) (x - 1 / 2 + 1) := by
      simpa only [show x - 1 / 2 + 1 = x + 1 / 2 by ring] using Set.Ioo_subset_Ico_self hy
    have hzI : z ∈ Set.Ico (x - 1 / 2) (x - 1 / 2 + 1) := by
      simpa only [show x - 1 / 2 + 1 = x + 1 / 2 by ring] using Set.Ioo_subset_Ico_self hz
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hyI hzI).mp hyz
  obtain ⟨Φ, hΦsrc, _, hΦfun⟩ :=
    DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
      (isLocalDiffeomorph_coe.isLocalDiffeomorphOn U) hUopen ⟨x, hxU⟩ hinj
  have hxΦ : x ∈ Φ.source := by rwa [hΦsrc]
  have hmetric : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace 𝓘(ℝ) y,
      (lineMetric g).inner y v w =
        g.inner (Φ y) (mfderiv 𝓘(ℝ) 𝓘(ℝ) Φ y v) (mfderiv 𝓘(ℝ) 𝓘(ℝ) Φ y w) := by
    filter_upwards with y
    intro v w
    rw [hΦfun]
    exact lineMetric_isometry g y v w
  have hfΦ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 f (Φ x) := by
    simpa only [hΦfun] using hf
  have hlip : laplacian (leviCivitaConnection (lineMetric g)) (lineMetric g) F x =
      laplacian (leviCivitaConnection g) g f (x : AddCircle (1 : ℝ)) := by
    simpa only [F, hΦfun, Function.comp_def] using
      DifferentialGeometry.Geometry.Operator.laplacian_eq_of_partialDiffeomorph_inner (g := lineMetric g) (h := g)
        Φ hxΦ hmetric (f := f) hfΦ
  have h1 := laplacian_of_metricCoefficient (lineMetric g) (fun t : ℝ => q (t : AddCircle (1 : ℝ)))
    (fun t v w => lineMetric_coefficient g t v w)
    (fun t => parameterTangent_inner_pos g (t : AddCircle (1 : ℝ))) hF
  calc
    laplacian (leviCivitaConnection g) g f (x : AddCircle (1 : ℝ)) =
        laplacian (leviCivitaConnection (lineMetric g)) (lineMetric g) F x := hlip.symm
    _ = (q (x : AddCircle (1 : ℝ)))⁻¹ * deriv (deriv F) x -
        deriv (fun t : ℝ => q (t : AddCircle (1 : ℝ))) x /
        (2 * (q (x : AddCircle (1 : ℝ))) ^ 2) * deriv F x := h1
    _ = (g.inner (x : AddCircle (1 : ℝ)) (parameterTangent (x : AddCircle (1 : ℝ)))
          (parameterTangent (x : AddCircle (1 : ℝ))))⁻¹ *
        (show ℝ from mvfderiv 𝓘(ℝ, ℝ)
          (fun y => mvfderiv 𝓘(ℝ, ℝ) f y (parameterTangent y))
          (x : AddCircle (1 : ℝ)) (parameterTangent (x : AddCircle (1 : ℝ)))) -
        (show ℝ from mvfderiv 𝓘(ℝ, ℝ)
          (fun y => g.inner y (parameterTangent y) (parameterTangent y))
          (x : AddCircle (1 : ℝ)) (parameterTangent (x : AddCircle (1 : ℝ)))) /
            (2 * (g.inner (x : AddCircle (1 : ℝ)) (parameterTangent (x : AddCircle (1 : ℝ)))
              (parameterTangent (x : AddCircle (1 : ℝ)))) ^ 2) *
              (show ℝ from mvfderiv 𝓘(ℝ, ℝ) f (x : AddCircle (1 : ℝ))
                (parameterTangent (x : AddCircle (1 : ℝ)))) := by
      rw [deriv_deriv_comp_coe_of_contMDiffAt hf,
        deriv_comp_coe (hf.mdifferentiableAt (by decide)),
        deriv_comp_coe ((contMDiff_parameterTangent_inner g).mdifferentiableAt (by decide))]
      dsimp only [q, F]
      rfl

theorem laplacian_coe
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {f : AddCircle (1 : ℝ) → ℝ} {x : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 f (x : AddCircle (1 : ℝ))) :
    laplacian (leviCivitaConnection g) g f (x : AddCircle (1 : ℝ)) =
      (g.inner (x : AddCircle (1 : ℝ)) (parameterTangent (x : AddCircle (1 : ℝ)))
        (parameterTangent (x : AddCircle (1 : ℝ))))⁻¹ *
          deriv (deriv (fun t : ℝ => f (t : AddCircle (1 : ℝ)))) x -
        deriv (fun t : ℝ => g.inner (t : AddCircle (1 : ℝ))
          (parameterTangent (t : AddCircle (1 : ℝ)))
          (parameterTangent (t : AddCircle (1 : ℝ)))) x /
            (2 * (g.inner (x : AddCircle (1 : ℝ)) (parameterTangent (x : AddCircle (1 : ℝ)))
              (parameterTangent (x : AddCircle (1 : ℝ)))) ^ 2) *
                deriv (fun t : ℝ => f (t : AddCircle (1 : ℝ))) x := by
  rw [deriv_deriv_comp_coe_of_contMDiffAt hf,
    deriv_comp_coe ((contMDiff_parameterTangent_inner g).mdifferentiableAt (by decide)),
    deriv_comp_coe (hf.mdifferentiableAt (by decide))]
  exact laplacian_parameterTangent g hf

noncomputable def laplacianPrincipalCoefficient
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯ :=
  ⟨fun z => (metricCoefficient g z)⁻¹,
    (metricCoefficient g).contMDiff.inv₀ (fun z => (metricCoefficient_pos g z).ne')⟩

noncomputable def laplacianDriftCoefficient
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯ where
  val z := -(show ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (metricCoefficient g) z
    (parameterTangent z)) / (2 * metricCoefficient g z ^ 2)
  property := by
    have hD := contMDiff_mfderiv_parameterTangent (m := ∞)
      (metricCoefficient g).contMDiff (by simp) le_rfl
    exact hD.neg.div₀ (contMDiff_const.mul ((metricCoefficient g).contMDiff.pow 2))
      (fun z => mul_ne_zero two_ne_zero (pow_ne_zero 2 (metricCoefficient_pos g z).ne'))

theorem laplacianPrincipalCoefficient_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (z : AddCircle (1 : ℝ)) :
    laplacianPrincipalCoefficient g z = (metricCoefficient g z)⁻¹ := rfl

theorem laplacianDriftCoefficient_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (z : AddCircle (1 : ℝ)) :
    laplacianDriftCoefficient g z =
      -(show ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (metricCoefficient g) z
        (parameterTangent z)) / (2 * metricCoefficient g z ^ 2) := rfl

@[simp] theorem laplacianPrincipalCoefficient_metricOfCoefficient
    (a : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯) (ha : ∀ z, 0 < a z)
    (z : AddCircle (1 : ℝ)) :
    laplacianPrincipalCoefficient (metricOfCoefficient a ha) z = (a z)⁻¹ := by
  rw [laplacianPrincipalCoefficient_apply, metricCoefficient_metricOfCoefficient]

@[simp] theorem laplacianDriftCoefficient_metricOfCoefficient
    (a : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯) (ha : ∀ z, 0 < a z)
    (z : AddCircle (1 : ℝ)) :
    laplacianDriftCoefficient (metricOfCoefficient a ha) z =
      -(show ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) a z (parameterTangent z)) /
        (2 * a z ^ 2) := by
  rw [laplacianDriftCoefficient_apply, metricCoefficient_metricOfCoefficient]

theorem laplacian_eq_principal_add_drift
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {f : AddCircle (1 : ℝ) → ℝ} {z : AddCircle (1 : ℝ)}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 f z) :
    laplacian (leviCivitaConnection g) g f z =
      laplacianPrincipalCoefficient g z *
        (show ℝ from mvfderiv 𝓘(ℝ, ℝ)
          (fun y => mvfderiv 𝓘(ℝ, ℝ) f y (parameterTangent y)) z (parameterTangent z)) +
      laplacianDriftCoefficient g z *
        (show ℝ from mvfderiv 𝓘(ℝ, ℝ) f z (parameterTangent z)) := by
  rw [laplacian_parameterTangent g hf, laplacianPrincipalCoefficient_apply,
    laplacianDriftCoefficient_apply]
  rw [neg_div, neg_mul, sub_eq_add_neg]
  rfl

theorem gradientFun_flatMetric (f : AddCircle (1 : ℝ) → ℝ) (z : AddCircle (1 : ℝ)) :
    gradientFun flatMetric f z =
      (show ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f z (parameterTangent z)) • parameterTangent z := by
  rw [gradientFun_parameterTangent, flatMetric_parameterTangent_unit, div_one]
  rfl

theorem laplacian_flatMetric
    {f : AddCircle (1 : ℝ) → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 f)
    (z : AddCircle (1 : ℝ)) :
    laplacian (leviCivitaConnection flatMetric) flatMetric f z =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (fun y => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f y (parameterTangent y)) z (parameterTangent z) := by
  rw [laplacian_parameterTangent flatMetric (hf z)]
  have heq : (fun y => flatMetric.inner y (parameterTangent y) (parameterTangent y)) =
      fun _ => (1 : ℝ) := funext flatMetric_parameterTangent_unit
  rw [heq, mvfderiv_const, flatMetric_parameterTangent_unit]
  change 1⁻¹ * _ - (0 : ℝ) / (2 * 1 ^ 2) * _ = _
  simp only [inv_one, one_mul, zero_div, zero_mul, sub_zero]
  rfl

theorem laplacian_flatMetric_coe
    {f : AddCircle (1 : ℝ) → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 f) (x : ℝ) :
    laplacian (leviCivitaConnection flatMetric) flatMetric f (x : AddCircle (1 : ℝ)) =
      deriv (deriv (fun t : ℝ => f (t : AddCircle (1 : ℝ)))) x := by
  rw [laplacian_flatMetric hf]
  exact (deriv_deriv_comp_coe hf x).symm

@[simp] theorem laplacianPrincipalCoefficient_graphMetric
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); 𝓘(ℝ, F), F⟯) (z : AddCircle (1 : ℝ)) :
    laplacianPrincipalCoefficient (graphMetric f) z =
      (1 + ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) f z (parameterTangent z)‖ ^ 2)⁻¹ := by
  rw [laplacianPrincipalCoefficient_apply, metricCoefficient_graphMetric,
    graphMetricCoefficient_apply]

end AddCircle
