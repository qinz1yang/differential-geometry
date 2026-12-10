module

public import DifferentialGeometry.Geometry.Collapse.CuspEmbeddingBallContainment
public import DifferentialGeometry.Geometry.Curvature.ConstantSectional
public import DifferentialGeometry.Geometry.Curvature.NegativeSectionalStability
public import DifferentialGeometry.Geometry.Collapse.CuspEmbeddingRegularity
public import DifferentialGeometry.Geometry.Collapse.CuspEmbeddingFiniteJet
public import DifferentialGeometry.Geometry.Collapse.CuspNaturality
public import DifferentialGeometry.Geometry.Curvature.Bounds.MetricPerturbation
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Curvature.Metric.ConstantSectionalDerivatives
public import DifferentialGeometry.Geometry.Curvature.Metric.ConstantSectionalNorm
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormRestriction
public import DifferentialGeometry.Geometry.Hyperbolic.CuspWarpedCurvature
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction
public import DifferentialGeometry.Geometry.Metric.Pullback.FiniteCovariantJets
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.CompactExtension
public import DifferentialGeometry.Topology.Manifold.EuclideanHalfSpace.Instances

open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric.Pullback

@[expose] public section

set_option autoImplicit false

noncomputable section

section

open DifferentialGeometry DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.ThreeManifold Bundle Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

private theorem collarLocalization_gram_div_identity (A C D : ℝ) (hA : A ≠ 0) :
    A * (D - C / A * C - C / A * (C - C / A * A)) = A * D - C ^ 2 := by
  field_simp
  ring

theorem exists_collar_localization_of_distanceToBoundary_le
    {K : ℕ} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g (K + 4) δ) (hδ : δ ≤ 1 / 10000)
    (p : W.Carrier) (hp : distanceToBoundary W g p ≤ ENNReal.ofReal 10) :
    ∃ (i : Fin B.count) (y : Topology.Torus),
      (B.collar i).toFun (y, halfZero) ∈ W.model.boundary W.Carrier ∧
      (B.collar i).toFun (y, halfZero) ∈ B.component i ∧
      riemannianEDistOf g p ((B.collar i).toFun (y, halfZero)) < ENNReal.ofReal 11 ∧
      CurvatureRadius.curvatureRadius g p ≤ ENNReal.ofReal 13 ∧
      ∀ r : ℝ, 0 < r → ENNReal.ofReal r < CurvatureRadius.curvatureRadius g p →
        r < 13 ∧ riemannianClosedBallOf g p r ⊆
          (B.collar i).toFun '' {x : CuspHalfSpace | x.2.val 0 < 25} := by
  classical
  have hnear : distanceToBoundary W g p < ENNReal.ofReal 11 :=
    hp.trans_lt (by norm_num)
  obtain ⟨b, hb⟩ := iInf_lt_iff.mp hnear
  have hbcover : b.val ∈ ⋃ i, B.component i := by
    rw [B.covers]
    exact b.property
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hbcover
  have hrange : b.val ∈ Set.range (fun y : Topology.Torus => (B.collar i).toFun (y, halfZero)) := by
    rwa [(B.collar i).boundary_image]
  obtain ⟨y, hy⟩ := hrange
  let e := B.collar i
  let z : CuspHalfSpace := (y, halfSpaceOneLift 1)
  have hzheight : z.2.val 0 = 1 := by
    change max (1 : ℝ) 0 = 1
    norm_num
  have hz : z ∈ cuspDomain := by
    change z.2.val 0 < cuspDepth
    rw [hzheight]
    norm_num [cuspDepth]
  have hzpos : 0 < z.2.val 0 := by rw [hzheight]; norm_num
  have hzero : halfSpaceOneLift 0 = halfZero := by
    apply Subtype.ext
    apply (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).injective
    change max (0 : ℝ) 0 = 0
    norm_num
  have hδ0 : 0 ≤ δ := (Real.sqrt_nonneg _).trans (e.metric_error 0 (by omega) z hz)
  have hvertical : riemannianEDistOf g (e.toFun (y, halfZero)) (e.toFun z) <
      ENNReal.ofReal 2 := by
    have hd := (e.vertical_path_length_and_distance_le y
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num [cuspDepth] : (1 : ℝ) < cuspDepth)).2
    have hsqrt : Real.sqrt (1 + δ) < 2 := by
      have hs := Real.sqrt_lt_sqrt (by linarith only [hδ0] : 0 ≤ 1 + δ)
        (by linarith only [hδ] : 1 + δ < 4)
      norm_num at hs
      exact hs
    have hd' : riemannianEDistOf g (e.toFun (y, halfZero)) (e.toFun z) ≤
        ENNReal.ofReal (Real.sqrt (1 + δ)) := by
      simpa only [hzero, sub_zero, mul_one] using hd
    exact hd'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hsqrt)
  have hbase : riemannianEDistOf g p (e.toFun (y, halfZero)) <
      ENNReal.ofReal 11 := by
    simpa only [e, hy] using hb
  have hdist : riemannianEDistOf g p (e.toFun z) < ENNReal.ofReal 13 := by
    calc
      _ ≤ riemannianEDistOf g p (e.toFun (y, halfZero)) +
          riemannianEDistOf g (e.toFun (y, halfZero)) (e.toFun z) :=
        riemannianEDistOf_triangle g _ _ _
      _ < ENNReal.ofReal 11 + ENNReal.ofReal 2 := ENNReal.add_lt_add hbase hvertical
      _ = ENNReal.ofReal 13 := by norm_num
  have hsec : ¬ SectionalBoundedBelowAt g (e.toFun z) (-((13 : ℝ) ^ 2)⁻¹) := by
    have hdim : Module.finrank ℝ (TangentSpace halfCollarModel z) = 3 := by
      change Module.finrank ℝ
        ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
          EuclideanSpace ℝ (Fin 1)) = 3
      norm_num [Module.finrank_prod, finrank_euclideanSpace_fin]
    obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis e.cusp.metric z
    let i₀ : Fin (Module.finrank ℝ (TangentSpace halfCollarModel z)) :=
      ⟨0, by rw [hdim]; norm_num⟩
    let i₁ : Fin (Module.finrank ℝ (TangentSpace halfCollarModel z)) :=
      ⟨1, by rw [hdim]; norm_num⟩
    let u := basis i₀
    let v := basis i₁
    have hu : e.cusp.metric.inner z u u = 1 := (hON i₀ i₀).trans (ite_eq_left rfl)
    have hv : e.cusp.metric.inner z v v = 1 := (hON i₁ i₁).trans (ite_eq_left rfl)
    have huv : e.cusp.metric.inner z u v = 0 := by
      have hne : i₀ ≠ i₁ := by
        intro h
        have hv := congrArg Fin.val h
        norm_num [i₀, i₁] at hv
      exact (hON i₀ i₁).trans (ite_eq_right hne)
    have hu0 : u ≠ 0 := by
      intro h
      rw [h] at hu
      simp only [map_zero, zero_ne_one] at hu
    have hvsmul (c : ℝ) : v ≠ c • u := by
      intro h
      have hc : c = 0 := by
        simpa only [h, map_smul, smul_eq_mul, hu, mul_one] using huv
      rw [hc, zero_smul] at h
      rw [h] at hv
      simp only [map_zero, zero_ne_one] at hv
    let a := mfderiv halfCollarModel W.model e.toFun z u
    let b' := mfderiv halfCollarModel W.model e.toFun z v
    have ha0 : a ≠ 0 := by
      intro h
      apply hu0
      apply e.immersion z hz
      simpa only [map_zero] using h
    have hbsmul (c : ℝ) : b' ≠ c • a := by
      intro h
      apply hvsmul c
      apply e.immersion z hz
      simpa only [map_smul] using h
    have haa : 0 < g.inner (e.toFun z) a a := g.pos _ _ ha0
    let c := g.inner (e.toFun z) a b' / g.inner (e.toFun z) a a
    have hw : b' - c • a ≠ 0 := by
      intro h
      exact hbsmul c (sub_eq_zero.mp h)
    have hgram_eq : g.inner (e.toFun z) a a *
        g.inner (e.toFun z) (b' - c • a) (b' - c • a) =
        g.inner (e.toFun z) a a * g.inner (e.toFun z) b' b' -
          g.inner (e.toFun z) a b' ^ 2 := by
      dsimp only [c]
      simp only [map_sub, map_smul, sub_apply,
        smul_apply, smul_eq_mul]
      rw [g.symm (e.toFun z) b' a]
      exact collarLocalization_gram_div_identity _ _ _ (ne_of_gt haa)
    have hgram : 0 < g.inner (e.toFun z) a a * g.inner (e.toFun z) b' b' -
        g.inner (e.toFun z) a b' ^ 2 := by
      rw [← hgram_eq]
      exact mul_pos haa (g.pos _ _ hw)
    have hcurv := e.metricRm04_lt_neg_one_eighth_of_positive_height
      (by omega) hδ z hz hzpos u v hu hv huv
    change metricRm04StandardAt g (e.toFun z) a b' b' a <
      -(1 / 8 : ℝ) * (g.inner (e.toFun z) a a * g.inner (e.toFun z) b' b' -
        g.inner (e.toFun z) a b' ^ 2) at hcurv
    intro h
    have hplane := h a b'
    have hcurv' : metricRm04At g (e.toFun z) (vec4 a b' b' a) <
        -(1 / 8 : ℝ) * (g.inner (e.toFun z) a a * g.inner (e.toFun z) b' b' -
          g.inner (e.toFun z) a b' ^ 2) := hcurv
    exact (not_lt_of_ge hplane) (hcurv'.trans
      (mul_lt_mul_of_pos_right
        (by norm_num : -(1 / 8 : ℝ) < -((13 : ℝ) ^ 2)⁻¹) hgram))
  have hR : CurvatureRadius.curvatureRadius g p ≤ ENNReal.ofReal 13 :=
    CurvatureRadius.curvatureRadius_le_of_not_sectionalBoundedBelowAt g (by norm_num) hdist.le hsec
  have hδ1 : δ < 1 := by linarith only [hδ]
  have hden : 0 < 1 - δ := sub_pos.mpr hδ1
  have hinv : (1 - δ)⁻¹ ≤ (100 : ℝ) / 99 := by
    rw [inv_eq_one_div, div_le_iff₀ hden]
    linarith only [hδ]
  have hmargin : (24 : ℝ) ≤ 25 / Real.sqrt ((1 - δ)⁻¹) := by
    have hspos : 0 < Real.sqrt ((1 - δ)⁻¹) := Real.sqrt_pos.mpr (inv_pos.mpr hden)
    have hsbound : Real.sqrt ((1 - δ)⁻¹) ≤ (25 : ℝ) / 24 := by
      apply (Real.sqrt_le_left (by norm_num)).mpr
      exact hinv.trans (by norm_num)
    apply (le_div_iff₀ hspos).mpr
    linarith only [hsbound]
  have hcapture : riemannianBallOf g (e.toFun (y, halfZero)) 24 ⊆
      e.toFun '' {x : CuspHalfSpace | x.2.val 0 < 25} := by
    exact e.riemannianBallOf_subset_image_height_lt_of_lt_one hδ1
      (p := (y, halfZero)) (H := 25) (r := 24)
      (by change (0 : ℝ) < 25; norm_num) (by norm_num [cuspDepth])
      (by change (24 : ℝ) ≤ (25 - 0) / Real.sqrt ((1 - δ)⁻¹)
          simpa only [sub_zero] using hmargin)
  refine ⟨i, y, ?_, ?_, hbase, hR, ?_⟩
  · simpa only [hy] using b.property
  · exact ((B.collar i).boundary_image ▸ Set.mem_range_self y :)
  · intro r hr hrho
    have hr13 : r < 13 :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mp (hrho.trans_le hR)
    refine ⟨hr13, ?_⟩
    intro q hq
    apply hcapture
    change riemannianEDistOf g (e.toFun (y, halfZero)) q < ENNReal.ofReal 24
    have hbcomm : riemannianEDistOf g (e.toFun (y, halfZero)) p <
        ENNReal.ofReal 11 := by
      rw [riemannianEDistOf_comm]
      exact hbase
    have hq13 : riemannianEDistOf g p q < ENNReal.ofReal 13 :=
      hq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hr13)
    calc
      _ ≤ riemannianEDistOf g (e.toFun (y, halfZero)) p + riemannianEDistOf g p q :=
        riemannianEDistOf_triangle g _ _ _
      _ < ENNReal.ofReal 11 + ENNReal.ofReal 13 := ENNReal.add_lt_add hbcomm hq13
      _ = ENNReal.ofReal 24 := by norm_num

end DifferentialGeometry.Geometry.Collapse

end

section

open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Topology.ThreeManifold Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Geometry.Collapse

universe u

private abbrev fixedCuspInterior : Opens CuspHalfSpace :=
  Manifold.intrinsicInterior halfCollarModel ∞ (by simp)

private local instance : SigmaCompactSpace fixedCuspInterior :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen halfCollarModel fixedCuspInterior.isOpen)

private theorem cusp_reference_derivative_norm_le_one
    (H : HyperbolicCusp) (j : ℕ) (p : CuspHalfSpace) :
    curvatureDerivativeNorm H.metric j p ≤ 1 := by
  cases j with
  | zero =>
      have hdim : Module.finrank ℝ (TangentSpace halfCollarModel p) = 3 := by
        change Module.finrank ℝ
          ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
            EuclideanSpace ℝ (Fin 1)) = 3
        simp
      exact curvatureDerivativeNorm_zero_le_one_of_constant_sectional_neg_quarter
        H.metric p hdim ((DifferentialGeometry.Geometry.Hyperbolic.cusp_constant_sectional_curvature H) p)
  | succ j =>
      have hzero (k : ℕ) : iterCov H.metric 4 (metricRm04 H.metric) (k + 1) = 0 := by
        induction k with
        | zero =>
            change covStep H.metric 4 (metricRm04 H.metric) = 0
            exact Curvature.Metric.covStep_metricRm04_eq_zero_of_constant_sectional H.metric
              (-(1 / 4 : ℝ)) (DifferentialGeometry.Geometry.Hyperbolic.cusp_constant_sectional_curvature H)
        | succ k ih => rw [iterCov_succ, ih, covStep_zero]
      have hz : iterCov H.metric 4 (metricRm04 H.metric) (j + 1) p = 0 := by
        rw [hzero j]
        rfl
      simp only [curvatureDerivativeNorm, tensor0SFiberNorm,
        iteratedMetricCovariantDerivative_metricRm04At_eq_iteratedCurvatureTensor, iteratedCurvatureTensor_eq_iterCov]
      rw [hz, (normSq0S_eq_zero_iff H.metric p (4 + (j + 1)) 0).mpr rfl,
        Real.sqrt_zero]
      norm_num

private theorem exists_same_carrier_pullback_metric
    {W : CompactCarrier.{u}} (g : SmoothRiemannianMetric W.model W.Carrier)
    (H : HyperbolicCusp)
    (Φ : PartialDiffeomorph halfCollarModel W.model CuspHalfSpace W.Carrier ∞)
    {p : CuspHalfSpace} (hp : p ∈ Φ.source) :
    ∃ (q : SmoothRiemannianMetric halfCollarModel CuspHalfSpace)
      (O : Opens CuspHalfSpace),
      p ∈ O ∧ (O : Set CuspHalfSpace) ⊆ Φ.source ∧
      ∀ z ∈ O, ∀ a b : TangentSpace halfCollarModel z,
        q.inner z a b = g.inner (Φ z)
          (mfderiv halfCollarModel W.model Φ z a)
          (mfderiv halfCollarModel W.model Φ z b) := by
  have hK : ({Φ p} : Set W.Carrier) ⊆ Φ.symm.source := by
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact Φ.map_source' hp
  obtain ⟨q, U, hKU, _, hmetric, _⟩ :=
    Φ.symm.exists_metric_preserving_on_neighborhood_of_is_compact
      g H.metric isCompact_singleton hK
  let O : Opens CuspHalfSpace :=
    ⟨Φ.source ∩ (Φ : CuspHalfSpace → W.Carrier) ⁻¹' U,
      Φ.toOpenPartialHomeomorph.isOpen_inter_preimage U.isOpen⟩
  refine ⟨q, O, ⟨hp, hKU (by simp)⟩, fun _ hz => hz.1, ?_⟩
  intro z hz a b
  have hzsource : z ∈ Φ.source := hz.1
  have hzd := Φ.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0) hzsource
  have hyd := Φ.symm.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    (Φ.map_source' hzsource)
  have heq : (Φ.symm : W.Carrier → CuspHalfSpace) ∘ Φ =ᶠ[𝓝 z] id := by
    filter_upwards [Φ.open_source.mem_nhds hzsource] with y hy
    exact Φ.left_inv' hy
  have hinverse (v : TangentSpace halfCollarModel z) :
      mfderiv W.model halfCollarModel Φ.symm (Φ z)
        (mfderiv halfCollarModel W.model Φ z v) = v := by
    have hc := mfderiv_comp_apply z hyd hzd v
    rw [heq.mfderiv_eq, mfderiv_id] at hc
    exact hc.symm
  have hg := hmetric (Φ z) hz.2 (mfderiv halfCollarModel W.model Φ z a)
    (mfderiv halfCollarModel W.model Φ z b)
  rw [hinverse a, hinverse b] at hg
  exact (congrArg (fun y : CuspHalfSpace => q.inner y a b)
    (Φ.left_inv' hzsource)).symm.trans hg.symm

private theorem curvatureDerivativeNorm_eq_of_local_pullback
    {W : CompactCarrier.{u}} (g : SmoothRiemannianMetric W.model W.Carrier)
    (q : SmoothRiemannianMetric halfCollarModel CuspHalfSpace)
    (Φ : PartialDiffeomorph halfCollarModel W.model CuspHalfSpace W.Carrier ∞)
    (O : Opens CuspHalfSpace) (hO : (O : Set CuspHalfSpace) ⊆ Φ.source)
    (hmetric : ∀ z ∈ O, ∀ a b : TangentSpace halfCollarModel z,
      q.inner z a b = g.inner (Φ z)
        (mfderiv halfCollarModel W.model Φ z a)
        (mfderiv halfCollarModel W.model Φ z b))
    (j : ℕ) (p : O) :
    curvatureDerivativeNorm q j p.val = curvatureDerivativeNorm g j (Φ p.val) := by
  let : SigmaCompactSpace O := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen halfCollarModel O.isOpen)
  let V : Opens W.Carrier :=
    ⟨(Φ : CuspHalfSpace → W.Carrier) '' (O : Set CuspHalfSpace), image_opens_isOpen Φ hO⟩
  let D : Diffeomorph halfCollarModel W.model O V ∞ := Φ.toOpensDiffeo hO
  have hDmetric (z : O) (a b : TangentSpace halfCollarModel z) :
      (q.restrictOpen O).inner z a b = (g.restrictOpen V).inner (D z)
        (mfderiv halfCollarModel W.model D z a)
        (mfderiv halfCollarModel W.model D z b) := by
    change q.inner z.val a b = g.inner (Φ z.val)
      (mfderiv halfCollarModel W.model (Φ.toOpensDiffeo hO) z a)
      (mfderiv halfCollarModel W.model (Φ.toOpensDiffeo hO) z b)
    rw [PartialDiffeomorph.mfderiv_toOpensDiffeo,
      PartialDiffeomorph.mfderiv_toOpensDiffeo]
    exact hmetric z.val z.property a b
  have hn := curvatureDerivativeNorm_of_injective_local_isometry
    (q.restrictOpen O) (g.restrictOpen V) D D.isLocalDiffeomorph D.injective hDmetric j p
  rw [curvatureDerivativeNorm_restrictOpen, curvatureDerivativeNorm_restrictOpen] at hn
  exact hn

theorem exists_bound_curvatureDerivativeNorm_of_cuspEmbedding (K : ℕ) :
    ∃ C > 0, ∀ (W : CompactCarrier.{u})
      (g : SmoothRiemannianMetric W.model W.Carrier)
      {L : ℕ} {δ : ℝ} {X : Set W.Carrier}
      (e : CuspEmbedding W g L δ X),
      K + 2 ≤ L → δ ≤ 1 / 2 →
      ∀ j : ℕ, j ≤ K → ∀ p ∈ cuspDomain, 0 < p.2.val 0 →
        curvatureDerivativeNorm g j (e.toFun p) ≤ C := by
  classical
  choose B hB hbound using fun j : ℕ =>
    exists_pos_bound_intrinsic_curvature_derivative_of_metric_error
      (I := halfCollarModel) (M := fixedCuspInterior) j (1 / 2 : ℝ) 1 (by norm_num)
  let C := 1 + ∑ i ∈ Finset.range (K + 1), B i
  have hsum : 0 ≤ ∑ i ∈ Finset.range (K + 1), B i :=
    Finset.sum_nonneg (fun i _ => (hB i).le)
  refine ⟨C, by dsimp only [C]; linarith, ?_⟩
  intro W g L δ X e hL hδ j hj p hp hpos
  have hpint : halfCollarModel.IsInteriorPoint p := by
    change p ∈ (torusModel.prod (𝓡∂ 1)).interior (Topology.Torus × EuclideanHalfSpace 1)
    rw [ModelWithCorners.interior_prod]
    refine ⟨BoundarylessManifold.isInteriorPoint, ?_⟩
    change (𝓡∂ 1).IsInteriorPoint p.2
    simpa only [ModelWithCorners.IsInteriorPoint, extChartAt_self_apply,
      interior_range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq,
      modelWithCornersEuclideanHalfSpace_apply] using hpos
  have hepint : W.model.IsInteriorPoint (e.toFun p) := by
    rw [W.model.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hb
    exact (ne_of_gt hpos) ((e.boundary_preimage hp).mp hb)
  obtain ⟨Φ, hpΦ, _, _, hΦp, _, hΦjets⟩ :=
    e.exists_partialDiffeomorph_eq_finiteJet hp hpos
  obtain ⟨q, O, hpO, hO, hmetric⟩ :=
    exists_same_carrier_pullback_metric g e.cusp Φ hpΦ
  have hdomain : IsOpen cuspDomain := isOpen_lt
    ((EuclideanSpace.proj 0).continuous.comp
      (continuous_subtype_val.comp continuous_snd)) continuous_const
  have hf : ContMDiffAt halfCollarModel W.model (j + 2 + 1) e.toFun p :=
    (e.contMDiffOn.contMDiffAt (hdomain.mem_nhds hp)).of_le
      (by exact_mod_cast (show j + 2 + 1 ≤ L + 1 by omega))
  have hΦ : ContMDiffAt halfCollarModel W.model (j + 2 + 1) Φ p :=
    (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hpΦ)).of_le (by simp)
  have hgerm : ∀ᶠ z in 𝓝 p, q.inner z = localPullInner g Φ z := by
    filter_upwards [O.isOpen.mem_nhds hpO] with z hz
    ext a b
    exact hmetric z hz a b
  have herror (k : ℕ) (hk : k ≤ j + 2) :
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm k q e.cusp.metric e.cusp.metric p ≤ 1 / 2 := by
    rw [metricDerivNorm_eq_raw_pullbackError_of_map_jets (n := j + 2)
      g e.cusp.metric q hpint hepint hΦp.symm hf hΦ
      (fun i hi => (hΦjets i (by omega)).symm) hgerm k hk]
    exact (e.metric_error k (by omega) p hp).trans hδ
  let pP : fixedCuspInterior := ⟨p, hpint⟩
  let G := e.cusp.metric.restrictOpen fixedCuspInterior
  let qP := q.restrictOpen fixedCuspInterior
  have hsmall (k : ℕ) (hk : k ≤ j + 2) : DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm k qP G G pP ≤ 1 / 2 := by
    dsimp only [qP, G]
    rw [DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction.metricDerivNorm_restrictOpen]
    exact herror k hk
  have hreference : ∀ s ≤ j, Real.sqrt (normSq0S G pP (4 + s)
      (iterCov G 4 (metricRm04 G) s pP)) ≤ 1 := by
    intro s _
    have hc : curvatureDerivativeNorm G s pP ≤ 1 := by
      dsimp only [G]
      rw [curvatureDerivativeNorm_restrictOpen]
      exact cusp_reference_derivative_norm_le_one e.cusp s p
    simpa only [curvatureDerivativeNorm, tensor0SFiberNorm,
      iteratedMetricCovariantDerivative_metricRm04At_eq_iteratedCurvatureTensor, iteratedCurvatureTensor_eq_iterCov] using hc
  have hq : curvatureDerivativeNorm q j p ≤ B j := by
    have hb : curvatureDerivativeNorm qP j pP ≤ B j := by
      simpa only [curvatureDerivativeNorm, tensor0SFiberNorm,
        iteratedMetricCovariantDerivative_metricRm04At_eq_iteratedCurvatureTensor, iteratedCurvatureTensor_eq_iterCov] using
        hbound j G qP pP hsmall hreference
    dsimp only [qP] at hb
    rwa [curvatureDerivativeNorm_restrictOpen] at hb
  have htransport := curvatureDerivativeNorm_eq_of_local_pullback
    g q Φ O hO hmetric j (⟨p, hpO⟩ : O)
  rw [hΦp] at htransport
  have hBj : B j ≤ C := by
    have hle : B j ≤ ∑ i ∈ Finset.range (K + 1), B i :=
      Finset.single_le_sum (fun i _ => (hB i).le) (Finset.mem_range.mpr (by omega))
    dsimp only [C]
    linarith
  calc
    curvatureDerivativeNorm g j (e.toFun p) = curvatureDerivativeNorm q j p :=
      htransport.symm
    _ ≤ C := hq.trans hBj

end DifferentialGeometry.Geometry.Collapse

end

open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.ThreeManifold Set
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem exists_bound_curvatureDerivativeNorm_of_cuspEmbedding_allPoints (K : ℕ) :
    ∃ C > 0, ∀ (W : CompactCarrier.{u})
      (g : SmoothRiemannianMetric W.model W.Carrier)
      {L : ℕ} {δ : ℝ} {X : Set W.Carrier}
      (e : CuspEmbedding W g L δ X),
      K + 2 ≤ L → δ ≤ 1 / 2 →
      ∀ k : ℕ, k ≤ K → ∀ p ∈ cuspDomain,
        curvatureDerivativeNorm g k (e.toFun p) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_curvatureDerivativeNorm_of_cuspEmbedding K
  refine ⟨C, hC, ?_⟩
  intro W g L δ X e hL hδ k hk p hp
  by_contra hnot
  have hdomain : IsOpen cuspDomain := isOpen_lt
    ((EuclideanSpace.proj 0).continuous.comp
      (continuous_subtype_val.comp continuous_snd)) continuous_const
  let U : Set CuspHalfSpace := cuspDomain ∩
    e.toFun ⁻¹' {x : W.Carrier | C < curvatureDerivativeNorm g k x}
  have hU : IsOpen U := e.contMDiffOn.continuousOn.isOpen_inter_preimage hdomain
    (isOpen_lt continuous_const (continuous_curvatureDerivativeNorm g k))
  have hpU : p ∈ U := ⟨hp, lt_of_not_ge hnot⟩
  obtain ⟨q, hqU, hqint⟩ := mem_closure_iff.mp
    ((ModelWithCorners.dense_interior halfCollarModel) p) U hU hpU
  change q ∈ (torusModel.prod (𝓡∂ 1)).interior
    (Topology.Torus × EuclideanHalfSpace 1) at hqint
  rw [ModelWithCorners.interior_prod] at hqint
  have hqhalf : (𝓡∂ 1).IsInteriorPoint q.2 := hqint.2
  have hqpos : 0 < q.2.val 0 := by
    simpa only [ModelWithCorners.IsInteriorPoint, extChartAt_self_apply,
      interior_range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq,
      modelWithCornersEuclideanHalfSpace_apply] using hqhalf
  exact (not_lt_of_ge (hbound W g e hL hδ k hk q hqU.1 hqpos)) hqU.2

theorem exists_bound_curvatureDerivativeNorm_near_cuspidalBoundary (K : ℕ) :
    ∃ A > 0, ∀ (W : CompactCarrier.{u})
      (g : SmoothRiemannianMetric W.model W.Carrier) {δ : ℝ}
      (_ : NearlyCuspidalBoundary W g (K + 4) δ),
      δ ≤ 1 / 10000 →
      ∀ p : W.Carrier, distanceToBoundary W g p ≤ ENNReal.ofReal 10 →
      ∀ r : ℝ, 0 < r → ENNReal.ofReal r < CurvatureRadius.curvatureRadius g p →
      ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianClosedBallOf g p r,
        curvatureDerivativeNorm g k q ≤ A * (r ^ (k + 2))⁻¹ := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_bound_curvatureDerivativeNorm_of_cuspEmbedding_allPoints K
  refine ⟨C * (13 : ℝ) ^ (K + 2), mul_pos hC (by positivity), ?_⟩
  intro W g δ B hδ p hp r hr hradius k hk q hq
  obtain ⟨i, _y, _hboundary, _hcomponent, _hdist, _hR, hballs⟩ :=
    exists_collar_localization_of_distanceToBoundary_le B hδ p hp
  obtain ⟨hr13, hball⟩ := hballs r hr hradius
  obtain ⟨z, hz, rfl⟩ := hball hq
  have hzdomain : z ∈ cuspDomain :=
    hz.trans (by norm_num [cuspDepth] : (25 : ℝ) < cuspDepth)
  have hnorm : curvatureDerivativeNorm g k ((B.collar i).toFun z) ≤ C :=
    hbound W g (B.collar i) (by omega) (hδ.trans (by norm_num)) k hk z hzdomain
  have hpower : r ^ (k + 2) ≤ (13 : ℝ) ^ (K + 2) :=
    (pow_le_pow_left₀ hr.le hr13.le _).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 13) (Nat.add_le_add_right hk 2))
  rw [le_mul_inv_iff₀ (pow_pos hr _)]
  exact (mul_le_mul_of_nonneg_right hnorm (pow_nonneg hr.le _)).trans
    (mul_le_mul_of_nonneg_left hpower hC.le)

end DifferentialGeometry.Geometry.Collapse
