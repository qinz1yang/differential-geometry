module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import DifferentialGeometry.Geometry.Metric.Product
public import DifferentialGeometry.Geometry.Operator.Gradient.Basic
public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import DifferentialGeometry.Geometry.TensorField.Defs

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

def lineMetric : SmoothRiemannianMetric 𝓘(ℝ) ℝ where
  inner := (riemannianMetricVectorSpace ℝ).inner
  symm := (riemannianMetricVectorSpace ℝ).symm
  pos := (riemannianMetricVectorSpace ℝ).pos
  isVonNBounded := (riemannianMetricVectorSpace ℝ).isVonNBounded
  contMDiff := (riemannianMetricVectorSpace ℝ).contMDiff.of_le le_top

def cylinderMetric (g : SmoothRiemannianMetric I M) :
    SmoothRiemannianMetric (I.prod 𝓘(ℝ)) (M × ℝ) := g.prod lineMetric

@[simp] theorem cylinderMetric_inner (g : SmoothRiemannianMetric I M) (x : M × ℝ)
    (v w : TangentSpace (I.prod 𝓘(ℝ)) x) :
    (cylinderMetric g).inner x v w = g.inner x.1 v.1 w.1 + v.2 * w.2 := by
  rw [cylinderMetric, SmoothRiemannianMetric.prod_inner]
  change _ + w.2 * v.2 = _
  rw [mul_comm w.2 v.2]

def cylinderAxis (x : M × ℝ) : TangentSpace (I.prod 𝓘(ℝ)) x := (0, 1)

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem contMDiff_cylinderAxis :
    ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)).tangent ∞
      (fun x : M × ℝ ↦ (⟨x, cylinderAxis x⟩ : TangentBundle (I.prod 𝓘(ℝ)) (M × ℝ))) := by
  have h0 : ContMDiff I I.tangent ∞
      (fun x : M ↦ (⟨x, 0⟩ : TangentBundle I M)) := contMDiff_zeroSection ℝ (TangentSpace I)
  have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞
      (fun t : ℝ ↦ (⟨t, 1⟩ : TangentBundle 𝓘(ℝ) ℝ)) := by
    intro t
    rw [contMDiffAt_section]
    convert (contMDiffAt_const (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (c := (1 : ℝ)) (x := t)) using 1
    funext s
    simp only [TangentBundle.trivializationAt_apply, mfld_simps]
    change (fderivWithin ℝ id Set.univ s) (1 : ℝ) = 1
    rw [fderivWithin_id uniqueDiffWithinAt_univ]
    rfl
  exact (contMDiff_equivTangentBundleProd_symm (I := I) (I' := 𝓘(ℝ))
    (M := M) (M' := ℝ)).comp (h0.prodMap h1)

theorem cylinderMetric_axis_inner (g : SmoothRiemannianMetric I M) (x : M × ℝ)
    (v : TangentSpace (I.prod 𝓘(ℝ)) x) :
    (cylinderMetric g).inner x (cylinderAxis x) v =
      mvfderiv (I.prod 𝓘(ℝ)) Prod.snd x v := by
  rw [cylinderMetric_inner]
  have hz : g.inner x.1 (0 : TangentSpace I x.1) v.1 = 0 := by
    rw [map_zero (g.inner x.1)]
    rfl
  change g.inner x.1 (0 : TangentSpace I x.1) v.1 + (1 : ℝ) * v.2 = _
  calc
    _ = v.2 := by rw [hz]; ring
    _ = mvfderiv (I.prod 𝓘(ℝ)) Prod.snd x v := by
      change v.2 = (show ℝ from mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ) Prod.snd x v)
      rw [mfderiv_snd]
      rfl

theorem cylinderMetric_axis_unit (g : SmoothRiemannianMetric I M) (x : M × ℝ) :
    (cylinderMetric g).inner x (cylinderAxis x) (cylinderAxis x) = 1 := by
  rw [cylinderMetric_inner]
  change g.inner x.1 (0 : TangentSpace I x.1) 0 + (1 : ℝ) * 1 = 1
  simp

theorem gradFun_height_eq_cylinderAxis (g : SmoothRiemannianMetric I M) (x : M × ℝ) :
    gradFun (cylinderMetric g) Prod.snd x = cylinderAxis x := by
  let m := cylinderMetric g
  let z := gradFun m Prod.snd x - cylinderAxis x
  have htest (v : TangentSpace (I.prod 𝓘(ℝ)) x) :
      m.inner x (gradFun m Prod.snd x) v - m.inner x (cylinderAxis x) v = 0 := by
    rw [inner_gradFun, cylinderMetric_axis_inner]
    change mvfderiv (I.prod 𝓘(ℝ)) Prod.snd x v - mvfderiv (I.prod 𝓘(ℝ)) Prod.snd x v = 0
    exact sub_self _
  have hz : m.inner x z z = 0 := by
    change m.inner x (gradFun m Prod.snd x - cylinderAxis x) z = 0
    rw [map_sub (m.inner x), sub_apply]
    exact htest z
  have he : z = 0 := by
    by_contra hn
    exact (ne_of_gt (m.pos x z hn)) hz
  exact sub_eq_zero.mp he

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private theorem cylinder_height_mfderiv_snd (γ : ℝ → M × ℝ)
    (hγ : ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ)) 1 γ) (t : ℝ) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => (γ s).2) t 1 =
      (mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ)) γ t 1).2 := by
  change mfderiv 𝓘(ℝ) 𝓘(ℝ) (Prod.snd ∘ γ) t 1 = _
  rw [mfderiv_comp t mdifferentiableAt_snd (hγ.mdifferentiable (by simp) t),
    mfderiv_snd]
  rfl

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem cylinder_height_enorm_le (g : SmoothRiemannianMetric I M)
    (q : M × ℝ) (v : TangentSpace (I.prod 𝓘(ℝ)) q) :
    letI : RiemannianBundle (TangentSpace (I.prod 𝓘(ℝ)) : M × ℝ → Type _) :=
      ⟨(cylinderMetric g).toRiemannianMetric⟩
    ‖(v.2 : ℝ)‖ₑ ≤ ‖v‖ₑ := by
  let : RiemannianBundle (TangentSpace (I.prod 𝓘(ℝ)) : M × ℝ → Type _) :=
    ⟨(cylinderMetric g).toRiemannianMetric⟩
  have hnonneg (u : TangentSpace I q.1) : 0 ≤ g.inner q.1 u u := by
    by_cases hu : u = 0
    · subst u
      rw [map_zero (g.inner q.1)]
      exact le_rfl
    · exact (g.pos q.1 u hu).le
  have hg := hnonneg (v.1 : TangentSpace I q.1)
  calc
    ‖(v.2 : ℝ)‖ₑ = ENNReal.ofReal |v.2| := by
      rw [← ofReal_norm, Real.norm_eq_abs]
    _ ≤ ENNReal.ofReal (Real.sqrt ((cylinderMetric g).inner q v v)) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.le_sqrt_of_sq_le
      rw [cylinderMetric_inner, sq_abs, pow_two]
      exact le_add_of_nonneg_left hg
    _ = ‖v‖ₑ := by
      rw [← ofReal_norm, norm_eq_sqrt_real_inner]
      rfl

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem edist_snd_le_riemannianEDist_cylinderMetric (g : SmoothRiemannianMetric I M)
    (x y : M × ℝ) :
    edist x.2 y.2 ≤ riemannianEDistOf (cylinderMetric g) x y := by
  let : RiemannianBundle (TangentSpace (I.prod 𝓘(ℝ)) : M × ℝ → Type _) :=
    ⟨(cylinderMetric g).toRiemannianMetric⟩
  have hnorm (q : M × ℝ) (v : TangentSpace (I.prod 𝓘(ℝ)) q) :
      ‖(v.2 : ℝ)‖ₑ ≤ ‖v‖ₑ := cylinder_height_enorm_le g q v
  change edist x.2 y.2 ≤ riemannianEDist (I.prod 𝓘(ℝ)) x y
  by_contra h
  obtain ⟨γ, hγ0, hγ1, hγ, hlen, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt (lt_of_not_ge h)
      (a := (0 : ℝ)) (b := 1) zero_lt_one
  have hη : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (fun t : ℝ => (γ t).2) := hγ.snd
  have hproj : pathELength 𝓘(ℝ) (fun t : ℝ => (γ t).2) 0 1 ≤
      pathELength (I.prod 𝓘(ℝ)) γ 0 1 := by
    simp only [pathELength_eq_lintegral_mfderiv_Icc]
    apply lintegral_mono
    intro t
    dsimp only
    rw [enorm_tangentSpace_vectorSpace, cylinder_height_mfderiv_snd γ hγ]
    exact hnorm (γ t) _
  have hdist : edist x.2 y.2 ≤
      pathELength 𝓘(ℝ) (fun t : ℝ => (γ t).2) 0 1 := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ))]
    exact riemannianEDist_le_pathELength hη.contMDiffOn
      (congrArg Prod.snd hγ0) (congrArg Prod.snd hγ1) zero_le_one
  exact (not_lt_of_ge (hdist.trans hproj)) hlen

end DifferentialGeometry.Geometry.Metric
