module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import DifferentialGeometry.Geometry.Metric.CompactExistence
public import DifferentialGeometry.Geometry.Metric.Conformal.Basic
public import DifferentialGeometry.Geometry.Metric.Euclidean
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Topology.Manifold.AddCircle.ParameterDerivative

@[expose] public section

section

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
open DifferentialGeometry

namespace AddCircle

def auxiliaryMetric : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) :=
  Classical.choice (DifferentialGeometry.Geometry.nonempty_smoothRiemannianMetric_of_compact
    (I := 𝓘(ℝ, ℝ)))

theorem parameterTangent_inner_pos
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (z : AddCircle (1 : ℝ)) :
    0 < g.inner z (parameterTangent z) (parameterTangent z) :=
  g.pos z _ (parameterTangent_ne_zero z)

theorem contMDiff_parameterTangent_inner
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun z => g.inner z (parameterTangent z) (parameterTangent z)) := by
  have hh := ContMDiff.clm_bundle_apply₂ (F₁ := ℝ) (F₂ := ℝ)
    g.contMDiff contMDiff_parameterTangent contMDiff_parameterTangent
  intro x
  have hx := hh x
  rw [contMDiffAt_totalSpace_iff] at hx
  exact hx.2

noncomputable def metricCoefficient
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯ :=
  ⟨fun z => g.inner z (parameterTangent z) (parameterTangent z),
    contMDiff_parameterTangent_inner g⟩

theorem metricCoefficient_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (z : AddCircle (1 : ℝ)) :
    metricCoefficient g z = g.inner z (parameterTangent z) (parameterTangent z) := rfl

theorem metricCoefficient_pos
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (z : AddCircle (1 : ℝ)) :
    0 < metricCoefficient g z := by
  exact parameterTangent_inner_pos g z

theorem inner_parameterTangent_injective
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (z : AddCircle (1 : ℝ)) :
    Function.Injective (fun v : TangentSpace 𝓘(ℝ, ℝ) z =>
      g.inner z v (parameterTangent z)) := by
  intro v w h
  change g.inner z v (parameterTangent z) = g.inner z w (parameterTangent z) at h
  apply sub_eq_zero.mp
  have hz : g.inner z (v - w) (parameterTangent z) = 0 := by
    rw [map_sub, sub_apply, h, sub_self]
  obtain ⟨a, ha⟩ := exists_smul_parameterTangent z (v - w)
  rw [← ha, map_smul, smul_apply] at hz
  change a * g.inner z (parameterTangent z) (parameterTangent z) = 0 at hz
  have ha0 : a = 0 := (mul_eq_zero.mp hz).resolve_right (parameterTangent_inner_pos g z).ne'
  rw [← ha, ha0, zero_smul]

def flatMetric : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) where
  inner z := (auxiliaryMetric.inner z (parameterTangent z) (parameterTangent z))⁻¹ •
    auxiliaryMetric.inner z
  symm z := (scaleMetric _ (inv_pos.mpr (parameterTangent_inner_pos auxiliaryMetric z)) auxiliaryMetric).symm z
  pos z := (scaleMetric _ (inv_pos.mpr (parameterTangent_inner_pos auxiliaryMetric z)) auxiliaryMetric).pos z
  isVonNBounded z := (scaleMetric _ (inv_pos.mpr (parameterTangent_inner_pos auxiliaryMetric z)) auxiliaryMetric).isVonNBounded z
  contMDiff := by
    have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (fun z => (auxiliaryMetric.inner z (parameterTangent z) (parameterTangent z))⁻¹) :=
      (contMDiff_parameterTangent_inner auxiliaryMetric).inv₀
        (fun z => (parameterTangent_inner_pos auxiliaryMetric z).ne')
    exact hs.smul_section auxiliaryMetric.contMDiff

theorem exists_flatMetric_edist_le :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x y : AddCircle (1 : ℝ),
      riemannianEDistOf flatMetric x y ≤ ENNReal.ofReal D := by
  let intrinsic := inducedMetricSpace flatMetric
  let intrinsicPseudo : PseudoMetricSpace (AddCircle (1 : ℝ)) := intrinsic.toPseudoMetricSpace
  let intrinsicEMetric : PseudoEMetricSpace (AddCircle (1 : ℝ)) := intrinsic.toPseudoEMetricSpace
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp
    (isCompact_univ : IsCompact (univ : Set (AddCircle (1 : ℝ)))).isBounded
  refine ⟨max D 0, le_max_right D 0, ?_⟩
  intro x y
  have hb := (hD (mem_univ x) (mem_univ y)).trans (le_max_left D 0)
  exact (ENNReal.ofReal_toReal (riemannianEDistOf_ne_top flatMetric x y)).symm.trans_le
    (ENNReal.ofReal_le_ofReal hb)

theorem flatMetric_parameterTangent_unit (z : AddCircle (1 : ℝ)) :
    flatMetric.inner z (parameterTangent z) (parameterTangent z) = 1 := by
  change (auxiliaryMetric.inner z (parameterTangent z) (parameterTangent z))⁻¹ *
    auxiliaryMetric.inner z (parameterTangent z) (parameterTangent z) = 1
  exact inv_mul_cancel₀ (parameterTangent_inner_pos auxiliaryMetric z).ne'

def metricOfCoefficient (a : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯)
    (ha : ∀ z, 0 < a z) : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) :=
  conformalMetric flatMetric ⟨fun z => Real.log (a z) / 2, by
    have hlog : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun z => Real.log (a z)) := by
      intro z
      exact (Real.contDiffAt_log.2 (ha z).ne').comp_contMDiffAt a.contMDiff.contMDiffAt
    exact hlog.div_const 2⟩

@[simp] theorem metricOfCoefficient_inner
    (a : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯) (ha : ∀ z, 0 < a z)
    (z : AddCircle (1 : ℝ)) (v w : TangentSpace 𝓘(ℝ, ℝ) z) :
    (metricOfCoefficient a ha).inner z v w = a z * flatMetric.inner z v w := by
  change Real.exp (2 * (Real.log (a z) / 2)) * _ = _
  rw [show 2 * (Real.log (a z) / 2) = Real.log (a z) by ring, Real.exp_log (ha z)]
  rfl

@[simp] theorem metricCoefficient_metricOfCoefficient
    (a : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯) (ha : ∀ z, 0 < a z) :
    metricCoefficient (metricOfCoefficient a ha) = a := by
  ext z
  rw [metricCoefficient_apply, metricOfCoefficient_inner, flatMetric_parameterTangent_unit,
    mul_one]

theorem metricCoefficient_injective : Function.Injective metricCoefficient := by
  intro g h heq
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  obtain ⟨a, rfl⟩ := exists_smul_parameterTangent z v
  obtain ⟨b, rfl⟩ := exists_smul_parameterTangent z w
  have hz := congrArg (fun f : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯ => f z) heq
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← metricCoefficient_apply, ← metricCoefficient_apply, hz]

@[simp] theorem metricOfCoefficient_metricCoefficient
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    metricOfCoefficient (metricCoefficient g) (metricCoefficient_pos g) = g := by
  apply metricCoefficient_injective
  exact metricCoefficient_metricOfCoefficient _ _

theorem eq_flatMetric_of_parameterTangent_unit
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (h : ∀ z, g.inner z (parameterTangent z) (parameterTangent z) = 1) :
    g = flatMetric := by
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  obtain ⟨a, rfl⟩ := exists_smul_parameterTangent z v
  obtain ⟨b, rfl⟩ := exists_smul_parameterTangent z w
  simp only [map_smul, smul_apply, smul_eq_mul, h, flatMetric_parameterTangent_unit]

set_option backward.isDefEq.respectTransparency false in
theorem flatMetric_inner_mfderiv_coe (x a b : ℝ) :
    flatMetric.inner (x : AddCircle (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => (t : AddCircle (1 : ℝ))) x a)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => (t : AddCircle (1 : ℝ))) x b) = a * b := by
  have ha : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun t : ℝ => (t : AddCircle (1 : ℝ))) x a = a • parameterTangent (x : AddCircle (1 : ℝ)) := by
    rw [parameterTangent_coe, ← map_smul]
    congr 1
    change a = a * 1
    exact (mul_one a).symm
  have hb : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun t : ℝ => (t : AddCircle (1 : ℝ))) x b = b • parameterTangent (x : AddCircle (1 : ℝ)) := by
    rw [parameterTangent_coe, ← map_smul]
    congr 1
    change b = b * 1
    exact (mul_one b).symm
  rw [ha, hb, (flatMetric.inner (x : AddCircle (1 : ℝ))).map_smul, smul_apply,
    (flatMetric.inner (x : AddCircle (1 : ℝ)) (parameterTangent (x : AddCircle (1 : ℝ)))).map_smul]
  change a * (b * _) = a * b
  rw [flatMetric_parameterTangent_unit, mul_one]

section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def graphMetricCoefficient (f : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); 𝓘(ℝ, F), F⟯) :
    C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯ :=
  ⟨fun z => 1 + ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) f z (parameterTangent z)‖ ^ 2,
    contMDiff_const.add ((contDiff_norm_sq ℝ).contMDiff.comp
      (contMDiff_mfderiv_parameterTangent f.contMDiff (m := ∞) (by simp) le_rfl))⟩

@[simp] theorem graphMetricCoefficient_apply
    (f : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); 𝓘(ℝ, F), F⟯) (z : AddCircle (1 : ℝ)) :
    graphMetricCoefficient f z =
      1 + ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) f z (parameterTangent z)‖ ^ 2 := rfl

theorem graphMetricCoefficient_pos
    (f : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); 𝓘(ℝ, F), F⟯) (z : AddCircle (1 : ℝ)) :
    0 < graphMetricCoefficient f z := by
  rw [graphMetricCoefficient_apply]
  positivity

def graphMetric (f : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); 𝓘(ℝ, F), F⟯) :
    SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) :=
  metricOfCoefficient (graphMetricCoefficient f) (graphMetricCoefficient_pos f)

@[simp] theorem metricCoefficient_graphMetric
    (f : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); 𝓘(ℝ, F), F⟯) :
    metricCoefficient (graphMetric f) = graphMetricCoefficient f :=
  metricCoefficient_metricOfCoefficient _ _

theorem graphMetric_inner
    (f : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); 𝓘(ℝ, F), F⟯) (z : AddCircle (1 : ℝ))
    (v w : TangentSpace 𝓘(ℝ, ℝ) z) :
    (graphMetric f).inner z v w = flatMetric.inner z v w +
      inner ℝ (show F from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) f z v)
        (show F from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) f z w) := by
  obtain ⟨a, rfl⟩ := exists_smul_parameterTangent z v
  obtain ⟨b, rfl⟩ := exists_smul_parameterTangent z w
  rw [graphMetric, metricOfCoefficient_inner, graphMetricCoefficient_apply]
  let D : TangentSpace 𝓘(ℝ, ℝ) z →L[ℝ] F := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) f z
  change (1 + ‖D (parameterTangent z)‖ ^ 2) *
    flatMetric.inner z (a • parameterTangent z) (b • parameterTangent z) =
      flatMetric.inner z (a • parameterTangent z) (b • parameterTangent z) +
        inner ℝ (D (a • parameterTangent z)) (D (b • parameterTangent z))
  simp only [map_smul, smul_apply, smul_eq_mul, flatMetric_parameterTangent_unit,
    inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq]
  ring

end

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem mfderiv_graph_injective
    (f : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); 𝓘(ℝ, F), F⟯)
    (z : AddCircle (1 : ℝ)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F))
      (fun y => (y, f y)) z) := by
  intro v w hvw
  have hgraph : ∀ v, mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F))
      (fun y => (y, f y)) z v = (v, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) f z v) := by
    intro v
    erw [mfderiv_prodMk mdifferentiableAt_id (f.contMDiff.mdifferentiableAt (by simp)),
      mfderiv_id]
    rfl
  rw [hgraph v, hgraph w] at hvw
  exact congrArg Prod.fst hvw

end

section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

theorem graphMetric_eq_pullbackOfImmersion
    (f : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); 𝓘(ℝ, F), F⟯) :
    graphMetric f = (flatMetric.prod (euclideanMetric (E := F))).pullbackOfImmersion
      (fun z => (z, f z)) (contMDiff_id.prodMk f.contMDiff) (mfderiv_graph_injective f) := by
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  have hgraph : ∀ v, mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F))
      (fun y => (y, f y)) z v = (v, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) f z v) := by
    intro v
    erw [mfderiv_prodMk mdifferentiableAt_id (f.contMDiff.mdifferentiableAt (by simp)),
      mfderiv_id]
    rfl
  rw [graphMetric_inner, SmoothRiemannianMetric.pullbackOfImmersion_inner,
    hgraph v, hgraph w]
  erw [SmoothRiemannianMetric.prod_inner, euclideanMetric_inner]
  rfl

end

end AddCircle

end

end
