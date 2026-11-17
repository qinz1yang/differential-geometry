module

public import DifferentialGeometry.Geometry.Hyperbolic.CuspCurvatureFields
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.FiniteJetRestriction
public import DifferentialGeometry.Topology.Manifold.EuclideanHalfSpace.Instances
public import DifferentialGeometry.Topology.Manifold.HalfLine

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Hyperbolic

abbrev CuspHalfSpace := Topology.Torus × EuclideanHalfSpace 1

def cuspDepth : ℝ := 100

def cuspDomain : Set CuspHalfSpace := {p | p.2.val 0 < cuspDepth}

structure HyperbolicCusp where
  torusMetric : SmoothRiemannianMetric torusModel Topology.Torus
  torus_flat : ∀ (p : Topology.Torus) (v w : TangentSpace torusModel p),
    metricRm04StandardAt torusMetric p v w w v = 0
  metric : SmoothRiemannianMetric halfCollarModel CuspHalfSpace
  metric_formula : ∀ (p : CuspHalfSpace) (v w : TangentSpace halfCollarModel p),
    metric.inner p v w = v.2 0 * w.2 0 +
      Real.exp (-p.2.val 0) * torusMetric.inner p.1 v.1 w.1

theorem cusp_constant_sectional_curvature (H : HyperbolicCusp)
    (p : CuspHalfSpace) (v w : TangentSpace halfCollarModel p) :
    metricRm04StandardAt H.metric p v w w v =
      -(1 / 4 : ℝ) * (H.metric.inner p v v * H.metric.inner p w w -
        H.metric.inner p v w ^ 2) := by
  exact cusp_constant_sectional_curvature_of_fields H.torusMetric H.torus_flat H.metric
    H.metric_formula p v w

theorem HyperbolicCusp.inner_le_exp_frozen (Hc : HyperbolicCusp) {p : CuspHalfSpace}
    {z₀ a : ℝ} (hz : |p.2.val 0 - z₀| ≤ a) (v : TangentSpace halfCollarModel p) :
    Real.exp (-a) * (v.2 0 ^ 2 + Real.exp (-z₀) * Hc.torusMetric.inner p.1 v.1 v.1) ≤
        Hc.metric.inner p v v ∧
      Hc.metric.inner p v v ≤
        Real.exp a * (v.2 0 ^ 2 + Real.exp (-z₀) * Hc.torusMetric.inner p.1 v.1 v.1) := by
  have hq : 0 ≤ Hc.torusMetric.inner p.1 v.1 v.1 := metric_inner_self_nonneg _ _ _
  have hv : 0 ≤ v.2 0 ^ 2 := sq_nonneg _
  have ha : 0 ≤ a := (abs_nonneg _).trans hz
  obtain ⟨hz1, hz2⟩ := abs_le.mp hz
  have he1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he2 : 1 ≤ Real.exp a := Real.one_le_exp ha
  have hlow : Real.exp (-a) * Real.exp (-z₀) ≤ Real.exp (-p.2.val 0) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hup : Real.exp (-p.2.val 0) ≤ Real.exp a * Real.exp (-z₀) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [Hc.metric_formula]
  constructor
  · have h1 : Real.exp (-a) * v.2 0 ^ 2 ≤ v.2 0 * v.2 0 := by nlinarith
    have h2 : Real.exp (-a) * Real.exp (-z₀) * Hc.torusMetric.inner p.1 v.1 v.1 ≤
        Real.exp (-p.2.val 0) * Hc.torusMetric.inner p.1 v.1 v.1 :=
      mul_le_mul_of_nonneg_right hlow hq
    nlinarith
  · have h1 : v.2 0 * v.2 0 ≤ Real.exp a * v.2 0 ^ 2 := by nlinarith
    have h2 : Real.exp (-p.2.val 0) * Hc.torusMetric.inner p.1 v.1 v.1 ≤
        Real.exp a * Real.exp (-z₀) * Hc.torusMetric.inner p.1 v.1 v.1 :=
      mul_le_mul_of_nonneg_right hup hq
    nlinarith


theorem vertical_mem_cuspDomain {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ cuspDepth)
    {p : Topology.Torus × ℝ} (hp : p ∈ (univ : Set Topology.Torus) ×ˢ Ioo a b) :
    ((p.1, halfSpaceOneLift p.2) : CuspHalfSpace) ∈ cuspDomain ∧
      0 < ((p.1, halfSpaceOneLift p.2) : CuspHalfSpace).2.val 0 := by
  have h0 : ((p.1, halfSpaceOneLift p.2) : CuspHalfSpace).2.val 0 = p.2 := by
    change (halfSpaceOneLift p.2).1 0 = p.2
    change max p.2 0 = p.2
    rw [max_eq_left (ha.trans hp.2.1.le)]
  refine ⟨?_, ?_⟩
  · change ((p.1, halfSpaceOneLift p.2) : CuspHalfSpace).2.val 0 < cuspDepth
    rw [h0]
    exact hp.2.2.trans_le hb
  · rw [h0]
    exact ha.trans_lt hp.2.1

theorem injective_mfderiv_cuspVertical {p : Topology.Torus × ℝ} (hp : 0 < p.2) :
    Injective (mfderiv (torusModel.prod 𝓘(ℝ, ℝ)) halfCollarModel
      (fun p : Topology.Torus × ℝ => (p.1, halfSpaceOneLift p.2)) p) := by
  have hcv : ContMDiffOn (torusModel.prod 𝓘(ℝ, ℝ)) halfCollarModel ∞
      (fun p : Topology.Torus × ℝ => (p.1, halfSpaceOneLift p.2)) (univ ×ˢ Ici 0) :=
    contMDiff_fst.contMDiffOn.prodMk
      (contMDiffOn_halfSpaceOneLift.comp contMDiff_snd.contMDiffOn fun _ hp => hp.2)
  let P : Topology.Torus × ℝ → CuspHalfSpace := fun p => (p.1, halfSpaceOneLift p.2)
  let Q : CuspHalfSpace → Topology.Torus × ℝ := fun q => (q.1, q.2.1 0)
  have hQ : ContMDiff halfCollarModel (torusModel.prod 𝓘(ℝ, ℝ)) ∞ Q :=
    contMDiff_fst.prodMk (contMDiff_halfSpaceOneCoordinate.comp contMDiff_snd)
  have hO : IsOpen ((univ : Set Topology.Torus) ×ˢ Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hpO : p ∈ (univ : Set Topology.Torus) ×ˢ Ioi (0 : ℝ) := ⟨mem_univ _, hp⟩
  have hP : MDifferentiableAt (torusModel.prod 𝓘(ℝ, ℝ)) halfCollarModel P p :=
    ((hcv.mono (prod_mono subset_rfl Ioi_subset_Ici_self)).contMDiffAt
      (hO.mem_nhds hpO)).mdifferentiableAt (by simp)
  have hQd : MDifferentiableAt halfCollarModel (torusModel.prod 𝓘(ℝ, ℝ)) Q (P p) :=
    (hQ (P p)).mdifferentiableAt (by simp)
  have hev : Q ∘ P =ᶠ[𝓝 p] id := Filter.eventuallyEq_of_mem (hO.mem_nhds hpO) fun q hq => by
    change (q.1, (halfSpaceOneLift q.2).1 0) = q
    change (q.1, max q.2 0) = q
    rw [max_eq_left (le_of_lt hq.2)]
  have hid : mfderiv (torusModel.prod 𝓘(ℝ, ℝ)) (torusModel.prod 𝓘(ℝ, ℝ)) (Q ∘ P) p =
      ContinuousLinearMap.id ℝ _ :=
    ((hasMFDerivAt_id p).congr_of_eventuallyEq_abuse hev).mfderiv
  rw [mfderiv_comp p hQd hP] at hid
  intro v w hvw
  have h := congrArg (fun T => T v) hid
  have h' := congrArg (fun T => T w) hid
  simp only [ContinuousLinearMap.comp_apply] at h h'
  change mfderiv _ _ P p v = mfderiv _ _ P p w at hvw
  exact h.symm.trans ((congrArg (mfderiv halfCollarModel (torusModel.prod 𝓘(ℝ, ℝ)) Q (P p))
    hvw).trans h')

theorem extChartAt_halfCollarModel_height (p q : CuspHalfSpace) :
    (extChartAt halfCollarModel p q).2 0 = q.2.val 0 := rfl

theorem range_halfCollarModel : range halfCollarModel =
    {x : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) |
      0 ≤ x.2 0} := by
  rw [ModelWithCorners.range_prod, ModelWithCorners.range_eq_univ,
    range_modelWithCornersEuclideanHalfSpace]
  ext x
  simp

theorem halfSpaceOneLift_one_mem_cuspDomain (x : Topology.Torus) :
    ((x, halfSpaceOneLift 1) : CuspHalfSpace) ∈ cuspDomain ∧
      ((x, halfSpaceOneLift 1) : CuspHalfSpace).2.val 0 ≤ 98 := by
  have h1 : ((x, halfSpaceOneLift 1) : CuspHalfSpace).2.val 0 = 1 := by
    change (halfSpaceOneLift 1).val 0 = 1
    change max 1 0 = 1
    rw [max_eq_left zero_le_one]
  refine ⟨?_, by rw [h1]; norm_num⟩
  change ((x, halfSpaceOneLift 1) : CuspHalfSpace).2.val 0 < cuspDepth
  rw [h1]
  norm_num [cuspDepth]


private theorem isOpen_cuspDomain_hyperbolic : IsOpen cuspDomain := by
  change IsOpen ((fun p : CuspHalfSpace => p.2.val 0) ⁻¹' Iio cuspDepth)
  exact isOpen_Iio.preimage (by fun_prop)

theorem iterated_norm_congr (H : HyperbolicCusp) {s : ℕ}
    (A A' : (x : CuspHalfSpace) → Tensor0SSpace s halfCollarModel x)
    (hAA : ∀ z ∈ cuspDomain, A z = A' z) (k : ℕ) {p : CuspHalfSpace} (hp : p ∈ cuspDomain) :
    tensor0SFiberNorm H.metric p (s + k) (iteratedMetricCovariantDerivative H.metric s A k p) =
      tensor0SFiberNorm H.metric p (s + k) (iteratedMetricCovariantDerivative H.metric s A' k p) := by
  let U : Opens CuspHalfSpace := ⟨cuspDomain, isOpen_cuspDomain_hyperbolic⟩
  have h1 := tensor0SFiberNorm_iteratedMetricCovariantDerivative_restrictOpen H.metric
    U A k ⟨p, hp⟩
  have h2 := tensor0SFiberNorm_iteratedMetricCovariantDerivative_restrictOpen H.metric
    U A' k ⟨p, hp⟩
  have hfun : (fun z : U => Tensor0SSpace.ofModel (I := halfCollarModel)
        (x := z) (Tensor0SSpace.toModel (A (z : CuspHalfSpace)))) =
      (fun z : U => Tensor0SSpace.ofModel (I := halfCollarModel)
        (x := z) (Tensor0SSpace.toModel (A' (z : CuspHalfSpace)))) := by
    funext z
    rw [hAA z z.2]
  rw [← h1, ← h2, hfun]

end DifferentialGeometry.Geometry.Hyperbolic
