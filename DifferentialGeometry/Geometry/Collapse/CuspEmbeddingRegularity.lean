module

public import DifferentialGeometry.Geometry.Collapse.CuspEmbeddingFiniteJet
public import DifferentialGeometry.Geometry.Collapse.CuspNaturality
public import DifferentialGeometry.Geometry.Curvature.ConstantSectional
public import DifferentialGeometry.Geometry.Curvature.NegativeSectionalStability
public import DifferentialGeometry.Geometry.Hyperbolic.CuspWarpedCurvature
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction
public import DifferentialGeometry.Geometry.Metric.Pullback.FiniteCovariantJets
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.CompactExtension
public import DifferentialGeometry.Topology.Manifold.EuclideanHalfSpace.Instances
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Geometry.Manifold.WhitneyEmbedding
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspBoundaryInverse
public import DifferentialGeometry.Topology.Manifold.Diffeomorph.InvFunOnSmoothTwo
public import DifferentialGeometry.Geometry.Collapse.CuspEmbeddingOpenImage
public import DifferentialGeometry.Geometry.Hyperbolic.ThinBoundaryDensity

open DifferentialGeometry.Geometry.Metric.Pullback

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric DifferentialGeometry.Topology.ThreeManifold Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

private theorem exists_same_carrier_pullback_metric
    {W : CompactCarrier.{u}} (g : SmoothRiemannianMetric W.model W.Carrier)
    (H : HyperbolicCusp)
    (Φ : PartialDiffeomorph halfCollarModel W.model CuspHalfSpace W.Carrier ∞)
    {p : CuspHalfSpace} (hp : p ∈ Φ.source) :
    ∃ (q : SmoothRiemannianMetric halfCollarModel CuspHalfSpace)
      (O : TopologicalSpace.Opens CuspHalfSpace),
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
  let O : TopologicalSpace.Opens CuspHalfSpace :=
    ⟨Φ.source ∩ (Φ : CuspHalfSpace → W.Carrier) ⁻¹' U,
      Φ.toOpenPartialHomeomorph.isOpen_inter_preimage U.isOpen⟩
  refine ⟨q, O, ⟨hp, hKU (by simp)⟩, fun _ hz => hz.1, ?_⟩
  intro z hz a b
  have hzsource : z ∈ Φ.source := hz.1
  have hzd : MDifferentiableAt halfCollarModel W.model Φ z :=
    (Φ.contMDiffOn_toFun.contMDiffAt
      (Φ.open_source.mem_nhds hzsource)).mdifferentiableAt (by simp)
  have hyd : MDifferentiableAt W.model halfCollarModel Φ.symm (Φ z) :=
    (Φ.contMDiffOn_invFun.contMDiffAt
      (Φ.open_target.mem_nhds (Φ.map_source' hzsource))).mdifferentiableAt (by simp)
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

private theorem cusp_metricRm04_lt_neg_one_eighth_of_small_errors
    (H : HyperbolicCusp) (q : SmoothRiemannianMetric halfCollarModel CuspHalfSpace)
    {δ : ℝ} (hδ : δ ≤ 1 / 10000) (p : CuspHalfSpace)
    (hpint : halfCollarModel.IsInteriorPoint p)
    (herror : ∀ k ≤ 2, metricDerivNorm k q H.metric H.metric p ≤ δ)
    (u v : TangentSpace halfCollarModel p)
    (hu : H.metric.inner p u u = 1) (hv : H.metric.inner p v v = 1)
    (huv : H.metric.inner p u v = 0) :
    metricRm04StandardAt q p u v v u <
      -(1 / 8 : ℝ) * (q.inner p u u * q.inner p v v - q.inner p u v ^ 2) := by
  let P := Manifold.intrinsicInterior halfCollarModel ∞ (by simp) (M := CuspHalfSpace)
  let : SigmaCompactSpace P := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen halfCollarModel P.isOpen)
  let pP : P := ⟨p, hpint⟩
  let G := H.metric.restrictOpen P
  let qP := q.restrictOpen P
  have hsmall (k : ℕ) (hk : k ≤ 2) : metricDerivNorm k qP G G pP ≤ δ := by
    dsimp only [qP, G]
    rw [DerivativeNorm.Restriction.metricDerivNorm_restrictOpen]
    exact herror k hk
  have hunitU : G.inner pP u u = 1 := hu
  have hunitV : G.inner pP v v = 1 := hv
  have horth : G.inner pP u v = 0 := huv
  have hreference (a b : TangentSpace halfCollarModel pP) :
      metricRm04StandardAt G pP a b b a =
        -(1 / 4 : ℝ) * (G.inner pP a a * G.inner pP b b - G.inner pP a b ^ 2) := by
    dsimp only [G]
    rw [metricRm04StandardAt_restrictOpen]
    simp only [mfderiv_subtype_val_apply, SmoothRiemannianMetric.restrictOpen_inner]
    exact DifferentialGeometry.Geometry.Hyperbolic.cusp_constant_sectional_curvature H p a b
  have hcurv : metricRm04StandardAt G pP u v v u ≤ -(1 / 4 : ℝ) := by
    refine (hreference u v).le.trans ?_
    rw [hunitU, hunitV, horth]
    norm_num
  have hmodel : Real.sqrt (G.inner pP (riemannOp (leviCivitaConnection G) pP u v v)
      (riemannOp (leviCivitaConnection G) pP u v v)) ≤ 2 := by
    refine (sqrt_inner_riemannOp_self_eq_abs_of_constant_sectional_numerator
      G pP (-(1 / 4 : ℝ)) hreference u v hunitU hunitV horth).trans_le ?_
    norm_num
  have hδ0 : 0 ≤ δ := (Real.sqrt_nonneg _).trans (hsmall 0 (by norm_num))
  have hbudget : δ * (360 + (2 : ℝ)) + (1 / 8 : ℝ) * (1 + δ) ^ 2 < 1 / 4 := by
    have hquad : δ ^ 2 ≤ δ / 10000 := by
      nlinarith only [mul_nonneg hδ0 (sub_nonneg.mpr hδ)]
    have hsq : (1 + δ) ^ 2 = 1 + 2 * δ + δ ^ 2 := by ring
    rw [hsq]
    linarith only [hδ, hquad]
  have hnegative := metricRm04_lt_neg_mul_gram_of_small_metric_derivatives
    qP G pP (eps := δ) (c := 1 / 4) (a := 1 / 8) (K := 2) (by linarith only [hδ, hδ0]) (by norm_num)
    hsmall u v hunitU hunitV hcurv hmodel hbudget
  have hnegative' : metricRm04StandardAt q p u v v u <
      -(1 / 8 : ℝ) * (q.inner p u u * q.inner p v v - q.inner p u v ^ 2) := by
    dsimp only [qP] at hnegative
    have hres := metricRm04StandardAt_restrictOpen q P pP u v v u
    rw [hres, mfderiv_subtype_val_apply P pP u, mfderiv_subtype_val_apply P pP v] at hnegative
    exact hnegative
  exact hnegative'

theorem CuspEmbedding.metricRm04_lt_neg_one_eighth_of_positive_height
    {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
    {K : ℕ} {δ : ℝ} {X : Set W.Carrier}
    (e : CuspEmbedding W g K δ X) (hK : 2 ≤ K) (hδ : δ ≤ 1 / 10000)
    (p : CuspHalfSpace) (hp : p ∈ cuspDomain) (hpos : 0 < p.2.val 0)
    (u v : TangentSpace halfCollarModel p)
    (hu : e.cusp.metric.inner p u u = 1)
    (hv : e.cusp.metric.inner p v v = 1)
    (huv : e.cusp.metric.inner p u v = 0) :
    let a := mfderiv halfCollarModel W.model e.toFun p u
    let b := mfderiv halfCollarModel W.model e.toFun p v
    metricRm04StandardAt g (e.toFun p) a b b a <
      -(1 / 8 : ℝ) *
        (g.inner (e.toFun p) a a * g.inner (e.toFun p) b b -
          g.inner (e.toFun p) a b ^ 2) := by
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
  obtain ⟨Φ, hpΦ, _, _, hΦp, hΦD, hΦjets⟩ :=
    e.exists_partialDiffeomorph_eq_finiteJet hp hpos
  obtain ⟨q, O, hpO, hO, hmetric⟩ :=
    exists_same_carrier_pullback_metric g e.cusp Φ hpΦ
  have hdomain : IsOpen cuspDomain := isOpen_lt
    ((EuclideanSpace.proj 0).continuous.comp
      (continuous_subtype_val.comp continuous_snd)) continuous_const
  have hf : ContMDiffAt halfCollarModel W.model (2 + 1 : ℕ) e.toFun p :=
    (e.contMDiffOn.contMDiffAt (hdomain.mem_nhds hp)).of_le
      (by exact_mod_cast Nat.add_le_add_right hK 1)
  have hΦ : ContMDiffAt halfCollarModel W.model (2 + 1 : ℕ) Φ p :=
    (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hpΦ)).of_le (by simp)
  have hjets : ∀ j ≤ 2 + 1,
      iteratedFDeriv ℝ j
          (extChartAt W.model (e.toFun p) ∘ e.toFun ∘ (extChartAt halfCollarModel p).symm)
          (extChartAt halfCollarModel p p) =
        iteratedFDeriv ℝ j
          (extChartAt W.model (e.toFun p) ∘ Φ ∘ (extChartAt halfCollarModel p).symm)
          (extChartAt halfCollarModel p p) := by
    intro j hj
    exact (hΦjets j (hj.trans (Nat.add_le_add_right hK 1))).symm
  have hmetricGerm : ∀ᶠ z in 𝓝 p, q.inner z = localPullInner g Φ z := by
    filter_upwards [O.isOpen.mem_nhds hpO] with z hz
    ext a b
    exact hmetric z hz a b
  have herror (k : ℕ) (hk : k ≤ 2) :
      metricDerivNorm k q e.cusp.metric e.cusp.metric p ≤ δ := by
    exact (metricDerivNorm_eq_raw_pullbackError_of_map_jets g e.cusp.metric q
      hpint hepint hΦp.symm hf hΦ hjets hmetricGerm k hk).trans_le
        (e.metric_error k (hk.trans hK) p hp)
  have hnegative' := cusp_metricRm04_lt_neg_one_eighth_of_small_errors e.cusp q hδ p hpint
    herror u v hu hv huv
  have hcurvature : metricRm04StandardAt q p u v v u =
      metricRm04StandardAt g (e.toFun p)
        (mfderiv halfCollarModel W.model e.toFun p u)
        (mfderiv halfCollarModel W.model e.toFun p v)
        (mfderiv halfCollarModel W.model e.toFun p v)
        (mfderiv halfCollarModel W.model e.toFun p u) := by
    have h : metricRm04StandardAt q p u v v u =
        metricRm04StandardAt g (Φ p)
          (mfderiv halfCollarModel W.model (Φ : CuspHalfSpace → W.Carrier) p u)
          (mfderiv halfCollarModel W.model (Φ : CuspHalfSpace → W.Carrier) p v)
          (mfderiv halfCollarModel W.model (Φ : CuspHalfSpace → W.Carrier) p v)
          (mfderiv halfCollarModel W.model (Φ : CuspHalfSpace → W.Carrier) p u) :=
      metricRm04StandardAt_eq_of_partialDiffeomorph_restriction Φ O hO q g
        (fun z a b => hmetric z.val z.property a b) (⟨p, hpO⟩ : O) u v v u
    exact h.trans (congrArg₂
      (fun (y : W.Carrier)
        (D : TangentSpace halfCollarModel p →L[ℝ] TangentSpace W.model (e.toFun p)) =>
        metricRm04StandardAt g y (D u) (D v) (D v) (D u)) hΦp hΦD)
  have hinner (a b : TangentSpace halfCollarModel p) :
      q.inner p a b = g.inner (e.toFun p)
        (mfderiv halfCollarModel W.model e.toFun p a)
        (mfderiv halfCollarModel W.model e.toFun p b) := by
    have h : q.inner p a b = g.inner (Φ p)
        (mfderiv halfCollarModel W.model (Φ : CuspHalfSpace → W.Carrier) p a)
        (mfderiv halfCollarModel W.model (Φ : CuspHalfSpace → W.Carrier) p b) :=
      hmetric p hpO a b
    exact h.trans (congrArg₂
      (fun (y : W.Carrier)
        (D : TangentSpace halfCollarModel p →L[ℝ] TangentSpace W.model (e.toFun p)) =>
        g.inner y (D a) (D b)) hΦp hΦD)
  calc
    metricRm04StandardAt g (e.toFun p)
        (mfderiv halfCollarModel W.model e.toFun p u)
        (mfderiv halfCollarModel W.model e.toFun p v)
        (mfderiv halfCollarModel W.model e.toFun p v)
        (mfderiv halfCollarModel W.model e.toFun p u) =
        metricRm04StandardAt q p u v v u := hcurvature.symm
    _ < -(1 / 8 : ℝ) * (q.inner p u u * q.inner p v v - q.inner p u v ^ 2) := hnegative'
    _ = _ := congrArg (fun x : ℝ => -(1 / 8 : ℝ) * x)
      (congrArg₂ (fun x y : ℝ => x - y)
        (congrArg₂ (fun x y : ℝ => x * y) (hinner u u) (hinner v v))
        (congrArg (fun x : ℝ => x ^ 2) (hinner u v)))

end DifferentialGeometry.Geometry.Collapse

open Bundle Set Filter Function DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "Ec" => (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
  {δ : ℝ} {X : Set W.Carrier}

theorem CuspEmbedding.contMDiffOn_invFunOn_two (e : CuspEmbedding W g K δ X) (hK : 1 ≤ K) :
    ContMDiffOn W.model halfCollarModel 2 (invFunOn e.toFun cuspDomain)
      (e.toFun '' cuspDomain) :=
  Topology.Manifold.contMDiffOn_invFunOn_two_of_isInvertible_mfderiv isOpen_cuspDomain
    (e.contMDiffOn.of_le (by exact_mod_cast Nat.add_le_add_right hK 1)) e.injOn_cuspDomain
    (fun _ hV hVo => e.isOpen_image hVo hV) fun _ hp => e.isInvertible_mfderiv hp

theorem CuspEmbedding.contMDiffOn_height_invFunOn_two (e : CuspEmbedding W g K δ X)
    (hK : 1 ≤ K) :
    ContMDiffOn W.model 𝓘(ℝ, ℝ) 2 (fun y => (invFunOn e.toFun cuspDomain y).2.val 0)
      (e.toFun '' cuspDomain) := by
  have hz : ContMDiff halfCollarModel 𝓘(ℝ, ℝ) 2
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ∘ (𝓡∂ 1) ∘
        Prod.snd) :=
    (ContinuousLinearMap.contMDiff _).comp ((𝓡∂ 1).contMDiff.comp
      (contMDiff_snd (M := Topology.Torus) (N := EuclideanHalfSpace 1)))
  exact hz.comp_contMDiffOn (e.contMDiffOn_invFunOn_two hK)

theorem CuspEmbedding.mfderiv_invFunOn_comp_mfderiv (e : CuspEmbedding W g K δ X)
    {q : CuspHalfSpace} (hq : q ∈ cuspDomain) (v : TangentSpace halfCollarModel q) :
    mfderiv W.model halfCollarModel (invFunOn e.toFun cuspDomain) (e.toFun q)
        (mfderiv halfCollarModel W.model e.toFun q v) = v := by
  have heq : e.toFun q ∈ e.toFun '' cuspDomain := mem_image_of_mem _ hq
  have hinvd : MDifferentiableAt W.model halfCollarModel (invFunOn e.toFun cuspDomain)
      (e.toFun q) :=
    (e.contMDiffOn_invFunOn.contMDiffAt
      (e.isOpen_image_openness.mem_nhds heq)).mdifferentiableAt one_ne_zero
  have hed : MDifferentiableAt halfCollarModel W.model e.toFun q :=
    (e.contMDiffOn.contMDiffAt (isOpen_cuspDomain.mem_nhds hq)).mdifferentiableAt (by simp)
  have hloc : (invFunOn e.toFun cuspDomain ∘ e.toFun) =ᶠ[𝓝 q] id := by
    filter_upwards [isOpen_cuspDomain.mem_nhds hq] with r hr
    exact e.injOn_cuspDomain.leftInvOn_invFunOn hr
  have h := mfderiv_comp_apply q hinvd hed v
  rw [hloc.mfderiv_eq, mfderiv_id] at h
  exact h.symm

theorem CuspEmbedding.mfderiv_invFunOn_inverse (e : CuspEmbedding W g K δ X)
    {q : CuspHalfSpace} (hq : q ∈ cuspDomain) :
    (mfderiv W.model halfCollarModel (invFunOn e.toFun cuspDomain) (e.toFun q) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ]
          ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1))).inverse =
      (mfderiv halfCollarModel W.model e.toFun q :
        ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨A₀, hA⟩ := e.isInvertible_mfderiv hq
  let A : ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 3) := A₀
  let L : ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) := mfderiv halfCollarModel W.model e.toFun q
  let Mi : EuclideanSpace ℝ (Fin 3) →L[ℝ]
      ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) :=
    mfderiv W.model halfCollarModel (invFunOn e.toFun cuspDomain) (e.toFun q)
  have hML : ∀ v, Mi (L v) = v := fun v => e.mfderiv_invFunOn_comp_mfderiv hq v
  have hAL : (A : ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1))
      →L[ℝ] EuclideanSpace ℝ (Fin 3)) = L := hA
  have hMi : Mi = (A.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ]
      ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1))) := by
    refine ContinuousLinearMap.ext fun u => ?_
    have h := hML (A.symm u)
    rw [← hAL] at h
    simpa using h
  change Mi.inverse = L
  rw [hMi, ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.symm_symm]
  exact hAL

theorem CuspEmbedding.mpullback_invFunOn_apply (e : CuspEmbedding W g K δ X)
    {q : CuspHalfSpace} (hq : q ∈ cuspDomain)
    (V : (r : CuspHalfSpace) → TangentSpace halfCollarModel r) :
    VectorField.mpullback W.model halfCollarModel (invFunOn e.toFun cuspDomain) V (e.toFun q) =
      mfderiv halfCollarModel W.model e.toFun q (V q) := by
  have hinvq : invFunOn e.toFun cuspDomain (e.toFun q) = q :=
    e.injOn_cuspDomain.leftInvOn_invFunOn hq
  rw [VectorField.mpullback_apply]
  change (mfderiv W.model halfCollarModel (invFunOn e.toFun cuspDomain) (e.toFun q) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ]
          ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1))).inverse
      (V (invFunOn e.toFun cuspDomain (e.toFun q))) = _
  rw [e.mfderiv_invFunOn_inverse hq, hinvq]

theorem CuspEmbedding.contMDiffAt_tangent_pushforward (e : CuspEmbedding W g K δ X) (hK : 1 ≤ K)
    {p : CuspHalfSpace} (hp : p ∈ cuspDomain)
    {V : (q : CuspHalfSpace) → TangentSpace halfCollarModel q}
    (hV : ContMDiffAt halfCollarModel
      (halfCollarModel.prod 𝓘(ℝ, (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
        EuclideanSpace ℝ (Fin 1))) 1
      (fun q => (⟨q, V q⟩ : TotalSpace ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
        EuclideanSpace ℝ (Fin 1)) (TangentSpace halfCollarModel))) p) :
    ContMDiffAt halfCollarModel (W.model.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 1
      (fun q => (⟨e.toFun q, mfderiv halfCollarModel W.model e.toFun q (V q)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 3)) (TangentSpace W.model))) p := by
  have he : ContMDiffAt halfCollarModel W.model 2 e.toFun p :=
    (e.contMDiffOn.contMDiffAt (isOpen_cuspDomain.mem_nhds hp)).of_le
      (by exact_mod_cast Nat.add_le_add_right hK 1)
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨he.of_le one_le_two, ?_⟩
  have hVc := (contMDiffAt_totalSpace_iff.mp hV).2
  have hc := (he.mfderiv_const (m := 1) (by norm_num)).clm_apply hVc
  refine hc.congr_of_eventuallyEq ?_
  have hbp : p ∈ (trivializationAt Ec (TangentSpace halfCollarModel) p).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' p
  have hbe : e.toFun p ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace W.model) (e.toFun p)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' (e.toFun p)
  filter_upwards [(trivializationAt Ec (TangentSpace halfCollarModel) p).open_baseSet.mem_nhds hbp,
    he.continuousAt.preimage_mem_nhds
      ((trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace W.model) (e.toFun p)).open_baseSet.mem_nhds hbe)]
    with q hq hq'
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    id_eq]
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hq,
    Bundle.Trivialization.symmL_continuousLinearMapAt (R := ℝ) _ hq,
    ← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hq']

theorem CuspEmbedding.contMDiffAt_pullback_inner (e : CuspEmbedding W g K δ X) (hK : 1 ≤ K)
    {p : CuspHalfSpace} (hp : p ∈ cuspDomain)
    {U U' : (q : CuspHalfSpace) → TangentSpace halfCollarModel q}
    (hU : ContMDiffAt halfCollarModel
      (halfCollarModel.prod 𝓘(ℝ, (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
        EuclideanSpace ℝ (Fin 1))) 1
      (fun q => (⟨q, U q⟩ : TotalSpace ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
        EuclideanSpace ℝ (Fin 1)) (TangentSpace halfCollarModel))) p)
    (hU' : ContMDiffAt halfCollarModel
      (halfCollarModel.prod 𝓘(ℝ, (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
        EuclideanSpace ℝ (Fin 1))) 1
      (fun q => (⟨q, U' q⟩ : TotalSpace ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
        EuclideanSpace ℝ (Fin 1)) (TangentSpace halfCollarModel))) p) :
    ContMDiffAt halfCollarModel 𝓘(ℝ, ℝ) 1
      (fun q => g.inner (e.toFun q) (mfderiv halfCollarModel W.model e.toFun q (U q))
        (mfderiv halfCollarModel W.model e.toFun q (U' q))) p := by
  have he : ContMDiffAt halfCollarModel W.model 2 e.toFun p :=
    (e.contMDiffOn.contMDiffAt (isOpen_cuspDomain.mem_nhds hp)).of_le
      (by exact_mod_cast Nat.add_le_add_right hK 1)
  have hg : ContMDiffAt halfCollarModel
      (W.model.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) 1
      (fun q => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (E := fun b : W.Carrier => TangentSpace W.model b →L[ℝ] TangentSpace W.model b →L[ℝ] ℝ)
        (e.toFun q) (g.inner (e.toFun q))) p :=
    (g.contMDiff.of_le (by simp)).contMDiffAt.comp p (he.of_le one_le_two)
  have h_total := ContMDiffAt.clm_bundle_apply₂
    (E₁ := fun b : W.Carrier => TangentSpace W.model b)
    (E₂ := fun b : W.Carrier => TangentSpace W.model b)
    (E₃ := fun _ : W.Carrier => ℝ)
    (b := fun q => e.toFun q)
    (ψ := fun q => g.inner (e.toFun q))
    hg (e.contMDiffAt_tangent_pushforward hK hp hU) (e.contMDiffAt_tangent_pushforward hK hp hU')
  rw [contMDiffAt_totalSpace_iff] at h_total
  exact h_total.2

theorem CuspEmbedding.contMDiffAt_invFunOn_two (e : CuspEmbedding W g K δ X) (hK : 1 ≤ K)
    {q : CuspHalfSpace} (hq : q ∈ cuspDomain) :
    ContMDiffAt W.model halfCollarModel 2 (invFunOn e.toFun cuspDomain) (e.toFun q) :=
  (e.contMDiffOn_invFunOn_two hK).contMDiffAt
    (e.isOpen_image_openness.mem_nhds (mem_image_of_mem _ hq))

theorem CuspEmbedding.isInvertible_mfderiv_invFunOn (e : CuspEmbedding W g K δ X)
    {q : CuspHalfSpace} (hq : q ∈ cuspDomain) :
    (mfderiv W.model halfCollarModel (invFunOn e.toFun cuspDomain) (e.toFun q)).IsInvertible := by
  obtain ⟨A₀, hA⟩ := e.isInvertible_mfderiv hq
  let A : Ec ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := A₀
  have hAL : ∀ v, A v = mfderiv halfCollarModel W.model e.toFun q v := fun v => by
    rw [← hA]
    rfl
  let Mi : EuclideanSpace ℝ (Fin 3) →L[ℝ] Ec :=
    mfderiv W.model halfCollarModel (invFunOn e.toFun cuspDomain) (e.toFun q)
  refine ⟨A.symm, ?_⟩
  refine ContinuousLinearMap.ext fun u => ?_
  have h : Mi (A (A.symm u)) = A.symm u := by
    rw [hAL]
    exact e.mfderiv_invFunOn_comp_mfderiv hq (A.symm u)
  have h2 : Mi (A (A.symm u)) = Mi u := congrArg Mi (A.apply_symm_apply u)
  exact (h.symm.trans h2)

theorem CuspEmbedding.mvfderiv_comp_invFunOn (e : CuspEmbedding W g K δ X)
    {q : CuspHalfSpace} (hq : q ∈ cuspDomain) {φ : CuspHalfSpace → ℝ}
    (hφ : MDifferentiableAt halfCollarModel 𝓘(ℝ, ℝ) φ q) (a : TangentSpace halfCollarModel q) :
    mvfderiv W.model (φ ∘ invFunOn e.toFun cuspDomain) (e.toFun q)
        (mfderiv halfCollarModel W.model e.toFun q a) =
      mvfderiv halfCollarModel φ q a := by
  have heq : e.toFun q ∈ e.toFun '' cuspDomain := mem_image_of_mem _ hq
  have hinvd : MDifferentiableAt W.model halfCollarModel (invFunOn e.toFun cuspDomain)
      (e.toFun q) :=
    (e.contMDiffOn_invFunOn.contMDiffAt
      (e.isOpen_image_openness.mem_nhds heq)).mdifferentiableAt one_ne_zero
  have hed : MDifferentiableAt halfCollarModel W.model e.toFun q :=
    (e.contMDiffOn.contMDiffAt (isOpen_cuspDomain.mem_nhds hq)).mdifferentiableAt (by simp)
  have hinvq : invFunOn e.toFun cuspDomain (e.toFun q) = q :=
    e.injOn_cuspDomain.leftInvOn_invFunOn hq
  have hφ' : MDifferentiableAt halfCollarModel 𝓘(ℝ, ℝ) φ
      (invFunOn e.toFun cuspDomain (e.toFun q)) := by
    rw [hinvq]
    exact hφ
  have hg : MDifferentiableAt W.model 𝓘(ℝ, ℝ) (φ ∘ invFunOn e.toFun cuspDomain) (e.toFun q) :=
    hφ'.comp (e.toFun q) hinvd
  have hloc : ((φ ∘ invFunOn e.toFun cuspDomain) ∘ e.toFun) =ᶠ[𝓝 q] φ := by
    filter_upwards [isOpen_cuspDomain.mem_nhds hq] with r hr
    simp only [comp_apply, e.injOn_cuspDomain.leftInvOn_invFunOn hr]
  have h := mvfderiv_comp_apply q hg hed a
  rw [← h]
  unfold mvfderiv
  rw [hloc.mfderiv_eq, hloc.eq_of_nhds]
  rfl

end DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Collapse

open Set TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
  DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Metric.Convergence
  DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}} {H : FiniteVolumeHyperbolicModel.{u}}
  (T : HyperbolicTruncation H) (i : Fin T.count)

theorem rawNorm_eq_all (g : SmoothRiemannianMetric W.model W.Carrier)
    (f : H.Carrier → W.Carrier) (Uo : Opens H.Carrier)
    (hrange : ∀ p ∈ cuspDomain, T.cuspMap i p ∈ Uo)
    (hf : ContMDiffOn (𝓡 3) W.model ∞ f Uo)
    (himm : ∀ y ∈ Uo, Function.Injective (mfderiv (𝓡 3) W.model f y)) (k : ℕ)
    (p : CuspHalfSpace) (hp : p ∈ cuspDomain) :
    tensor0SFiberNorm (T.cusp i).metric p (2 + k)
        (iteratedMetricCovariantDerivative (T.cusp i).metric 2
          (Metric.Pullback.rawPullbackError g (T.cusp i).metric (f ∘ T.cuspMap i)) k p) =
      tensor0SFiberNorm H.metric (T.cuspMap i p) (2 + k)
        (iteratedMetricCovariantDerivative H.metric 2
          (Metric.Pullback.rawPullbackError g H.metric f) k (T.cuspMap i p)) := by
  classical
  have hrangeD : ∀ y ∈ (DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens : Set CuspHalfSpace), T.cuspMap i y ∈ Uo := hrange
  have hfe : ContMDiffOn halfCollarModel W.model ∞ (f ∘ T.cuspMap i) DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens :=
    hf.comp (T.cuspEmbedding i).contMDiff.contMDiffOn hrangeD
  have himme : ∀ y ∈ (DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens : Set CuspHalfSpace),
      Function.Injective (mfderiv halfCollarModel W.model (f ∘ T.cuspMap i) y) := by
    intro y hy v w h
    have hyU : T.cuspMap i y ∈ Uo := hrangeD y hy
    have hfd : MDifferentiableAt (𝓡 3) W.model f (T.cuspMap i y) :=
      (hf.contMDiffAt (Uo.isOpen.mem_nhds hyU)).mdifferentiableAt (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
    have hφd : MDifferentiableAt halfCollarModel (𝓡 3) (T.cuspMap i) y :=
      (T.cuspEmbedding i).contMDiff.mdifferentiableAt (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
    rw [mfderiv_comp y hfd hφd] at h
    exact injective_mfderiv_cuspMap T i y (himm _ hyU h)
  have hcusp := fun x : DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens =>
    Metric.Pullback.rawNorm_eq_metricDerivNorm g (T.cusp i).metric (f ∘ T.cuspMap i) DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens hfe
      himme k x
  have hH := fun y : Uo =>
    Metric.Pullback.rawNorm_eq_metricDerivNorm g H.metric f Uo hf himm k y
  let A : DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens → ℝ := fun x => metricDerivNorm k
    (g.pullbackOfImmersion (I := halfCollarModel) (fun z : DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens => (f ∘ T.cuspMap i) z)
      (Metric.Pullback.contMDiff_restrict _ _ hfe) (fun z => by
        intro v w hvw
        exact himme z z.property
          ((Metric.Pullback.mfderiv_comp_val _ _ hfe z v).symm.trans
            (hvw.trans (Metric.Pullback.mfderiv_comp_val _ _ hfe z w)))))
    ((T.cusp i).metric.restrictOpen DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens)
    ((T.cusp i).metric.restrictOpen DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens) x
  let B : Uo → ℝ := fun y => metricDerivNorm k
    (g.pullbackOfImmersion (I := 𝓡 3) (fun z : Uo => f z) (Metric.Pullback.contMDiff_restrict _ _ hf)
      (fun z => by
        intro v w hvw
        exact himm z z.property
          ((Metric.Pullback.mfderiv_comp_val _ _ hf z v).symm.trans
            (hvw.trans (Metric.Pullback.mfderiv_comp_val _ _ hf z w)))))
    (H.metric.restrictOpen Uo) (H.metric.restrictOpen Uo) y
  have hA : Continuous A := Metric.Pullback.continuous_metricDerivNorm _ _ _ k
  have hB : Continuous B := Metric.Pullback.continuous_metricDerivNorm _ _ _ k
  let ι : DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens → Uo := fun x => ⟨T.cuspMap i x, hrangeD _ x.2⟩
  have hι : Continuous ι :=
    Continuous.subtype_mk ((T.cuspEmbedding i).contMDiff.continuous.comp continuous_subtype_val) _
  have hAB : A = B ∘ ι := by
    have hcl : closure {y : DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens | 0 < (y : CuspHalfSpace).2.val 0} = univ :=
      eq_univ_of_forall DifferentialGeometry.Geometry.Hyperbolic.dense_interior_cuspDomain
    have hclosed : IsClosed {x : DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens | A x = (B ∘ ι) x} :=
      isClosed_eq hA (hB.comp hι)
    have hsub : {y : DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens | 0 < (y : CuspHalfSpace).2.val 0} ⊆
        {x : DifferentialGeometry.Geometry.Hyperbolic.cuspDomainOpens | A x = (B ∘ ι) x} := by
      intro y hy
      have hyI : (y : CuspHalfSpace) ∈ cuspInterior :=
        ⟨hy, y.2⟩
      have h1 := interior_rawNorm_eq T i g f Uo hrange hf himm k ⟨y, hyI⟩
      have h2 := hcusp y
      have h3 := hH (ι y)
      change A y = B (ι y)
      change _ = _ at h2
      exact (h2.symm.trans (h1.trans h3)).symm.symm
    have := closure_minimal hsub hclosed
    rw [hcl] at this
    funext x
    exact this (mem_univ x)
  have := congrFun hAB ⟨p, hp⟩
  exact (hcusp ⟨p, hp⟩).trans (this.trans (hH (ι ⟨p, hp⟩)).symm)

theorem cuspMetricErrorBound_of_H (g : SmoothRiemannianMetric W.model W.Carrier)
    (K : ℕ) (δ : ℝ) (f : H.Carrier → W.Carrier) (Uo : Opens H.Carrier)
    (hrange : ∀ p ∈ cuspDomain, T.cuspMap i p ∈ Uo)
    (hf : ContMDiffOn (𝓡 3) W.model ∞ f Uo)
    (himm : ∀ y ∈ Uo, Function.Injective (mfderiv (𝓡 3) W.model f y))
    (herr : ∀ k : ℕ, k ≤ K → ∀ p ∈ cuspDomain,
      tensor0SFiberNorm H.metric (T.cuspMap i p) (2 + k)
        (iteratedMetricCovariantDerivative H.metric 2
          (Metric.Pullback.rawPullbackError g H.metric f) k (T.cuspMap i p)) ≤ δ) :
    cuspMetricErrorBound g K δ (T.cusp i) (f ∘ T.cuspMap i) := fun k hk p hp =>
  (rawNorm_eq_all T i g f Uo hrange hf himm k p hp).trans_le (herr k hk p hp)

end DifferentialGeometry.Geometry.Collapse
