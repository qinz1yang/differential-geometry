module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BufferedTransfer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessProjection
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.PartialDiffeomorph (image_riemannianBall_eq_of_isometric_on_compact_ball)

universe u

section Margins

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold ThreeSpaceModel ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {eps C1 C2 m alpha : ℝ}

theorem exists_hasMargins_cast_metric {g g' : SmoothRiemannianMetric ThreeSpaceModel M} (hg : g = g')
    {x : M} (W : SpatialCanonicalWitness g eps C1 C2 x) (hW : W.capTubeHasNeckChart alpha)
    (hM : W.HasMargins m) :
    ∃ W' : SpatialCanonicalWitness g' eps C1 C2 x, W'.capTubeHasNeckChart alpha ∧
      W'.HasMargins m ∧ W'.radius = W.radius := by
  subst hg
  exact ⟨W, hW, hM, rfl⟩

theorem exists_hasMargins_cast_point {g : SmoothRiemannianMetric ThreeSpaceModel M} {p q : M}
    (hpq : p = q) (W : SpatialCanonicalWitness g eps C1 C2 p) (hW : W.capTubeHasNeckChart alpha)
    (hM : W.HasMargins m) :
    ∃ W' : SpatialCanonicalWitness g eps C1 C2 q, W'.capTubeHasNeckChart alpha ∧
      W'.HasMargins m := by
  subst hpq
  exact ⟨W, hW, hM⟩

theorem hasMargins_scaleMetric {g : SmoothRiemannianMetric ThreeSpaceModel M} {x : M}
    (c : ℝ) (hc : 0 < c) {W : SpatialCanonicalWitness g eps C1 C2 x} (h : W.HasMargins m) :
    (W.scaleMetric c hc).HasMargins m := by
  obtain ⟨hshape, hrad, hin, hout, hdeep⟩ := h
  have halt : (W.scaleMetric c hc).alternative = W.alternative.scaleMetric c hc := rfl
  have hQ := W.Q_pos
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsQ : 0 < Real.sqrt (metricScalarAt g x) := Real.sqrt_pos.mpr hQ
  have hroot : Real.sqrt (metricScalarAt (DifferentialGeometry.scaleMetric c hc g) x) =
      Real.sqrt (metricScalarAt g x) / Real.sqrt c := by
    rw [metricScalarAt_scaleMetric, Real.sqrt_mul (inv_nonneg.mpr hc.le), Real.sqrt_inv,
      inv_mul_eq_div]
  have hdiv : ∀ a : ℝ, a / Real.sqrt (metricScalarAt (DifferentialGeometry.scaleMetric c hc g) x) =
      Real.sqrt c * (a / Real.sqrt (metricScalarAt g x)) := by
    intro a
    rw [hroot]
    field_simp
  have hball : ∀ ρ : ℝ, riemannianBallOf (I := ThreeSpaceModel) (DifferentialGeometry.scaleMetric c hc g) x
      (Real.sqrt c * ρ) = riemannianBallOf (I := ThreeSpaceModel) g x ρ :=
    fun ρ => DifferentialGeometry.riemannianBallOf_scaleMetric c hc g x ρ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [halt]
    rcases hshape with ⟨n, hn⟩ | ⟨cc, d, hcd⟩
    · exact Or.inl ⟨_, by rw [hn]; rfl⟩
    · exact Or.inr ⟨_, _, by rw [hcd]; rfl⟩
  · change (1 + m) / Real.sqrt (metricScalarAt (DifferentialGeometry.scaleMetric c hc g) x) ≤
      Real.sqrt c * W.radius
    rw [hdiv]
    exact mul_le_mul_of_nonneg_left hrad hsc.le
  · change riemannianBallOf (I := ThreeSpaceModel) (DifferentialGeometry.scaleMetric c hc g) x
      ((1 + m) * (Real.sqrt c * W.radius)) ⊆ W.domain.carrier
    rw [show (1 + m) * (Real.sqrt c * W.radius) = Real.sqrt c * ((1 + m) * W.radius) by ring,
      hball]
    exact hin
  · change W.domain.carrier ⊆ riemannianBallOf (I := ThreeSpaceModel)
      (DifferentialGeometry.scaleMetric c hc g) x ((2 - m) * (Real.sqrt c * W.radius))
    rw [show (2 - m) * (Real.sqrt c * W.radius) = Real.sqrt c * ((2 - m) * W.radius) by ring,
      hball]
    exact hout
  · intro cc d heq
    rw [halt] at heq
    cases hW : W.alternative with
    | neck data =>
      rw [hW] at heq
      cases heq
    | cap data deep =>
      rw [hW] at heq
      change SpatialCanonicalAlternative.cap (data.scaleMetric c hc) (deep_scaleMetric c hc deep) =
        SpatialCanonicalAlternative.cap cc d at heq
      cases heq
      intro y hy
      rw [hdiv, metricDistance_scaleMetric]
      exact mul_le_mul_of_nonneg_left (hdeep data deep hW y hy) hsc.le
    | positive whole data sec =>
      rw [hW] at heq
      cases heq
    | round whole data =>
      rw [hW] at heq
      cases heq

omit [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem domain_subset_of_ball_subset {h : SmoothRiemannianMetric ThreeSpaceModel N} {x : N}
    (W : SpatialCanonicalWitness h eps C1 C2 x) {S : Set N} {R : ℝ} (hR : 2 * W.radius < R)
    (hsrc : riemannianClosedBallOf h x R ⊆ S) : W.domain.carrier ⊆ S := by
  have hr : 0 < W.radius :=
    (inv_pos.mpr (Real.sqrt_pos.mpr W.Q_pos)).trans_le W.radius_lower
  refine W.inside_ball.trans (fun y hy => hsrc ?_)
  exact le_of_lt (lt_trans hy ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hR))

omit [SigmaCompactSpace M] in
theorem metricDistance_le_image {g : SmoothRiemannianMetric ThreeSpaceModel M}
    {h : SmoothRiemannianMetric ThreeSpaceModel N} {x : N} (W : SpatialCanonicalWitness h eps C1 C2 x)
    (e : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace ThreeSpaceModel z,
      g.inner (e z) (mfderiv ThreeSpaceModel ThreeSpaceModel e z v) (mfderiv ThreeSpaceModel ThreeSpaceModel e z w) = h.inner z v w)
    {R : ℝ} (hR : 2 * W.radius < R) (hcpt : IsCompact (riemannianClosedBallOf h x R))
    (hsrc : riemannianClosedBallOf h x R ⊆ e.source) :
    ∀ y ∈ W.domain.carrier, metricDistance h x y ≤ metricDistance g (e x) (e y) := by
  have hr : 0 < W.radius :=
    (inv_pos.mpr (Real.sqrt_pos.mpr W.Q_pos)).trans_le W.radius_lower
  have hdom := domain_subset_of_ball_subset W hR hsrc
  have hB2 := image_riemannianBall_eq_of_isometric_on_compact_ball h g e x
    (by linarith : 0 < 2 * W.radius) hR hcpt hsrc (fun z hz v => hiso z (hsrc hz) v v)
  intro y hy
  apply metricDistance_le_of_isometryOn e hiso hcpt hsrc (hdom hy)
  have hy2 : e y ∈ riemannianBallOf g (e x) (2 * W.radius) := by
    rw [← hB2]
    exact ⟨y, W.inside_ball hy, rfl⟩
  exact lt_trans hy2 ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hR)

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem pushforward_shape {g : SmoothRiemannianMetric ThreeSpaceModel M}
    {h : SmoothRiemannianMetric ThreeSpaceModel N} {C : ℝ} {x : N} {V : Set N}
    (A : SpatialCanonicalAlternative h eps C x V) (e : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace ThreeSpaceModel z,
      g.inner (e z) (mfderiv ThreeSpaceModel ThreeSpaceModel e z v) (mfderiv ThreeSpaceModel ThreeSpaceModel e z w) = h.inner z v w)
    (hV : V ⊆ e.source) (hVc : IsCompact V)
    (hdist : ∀ y ∈ V, metricDistance h x y ≤ metricDistance g (e x) (e y))
    (hneck : ∀ n, A = .neck n → ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, n.neck.map z ∈ e.source)
    (hcap : ∀ c d, A = .cap c d →
      ∀ i, ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, (c.chain.necks i).map z ∈ e.source)
    (hshape : (∃ n, A = .neck n) ∨ ∃ c d, A = .cap c d) :
    (∃ n, A.pushforward e hiso hV hVc hdist hneck hcap = .neck n) ∨
      ∃ c d, A.pushforward e hiso hV hVc hdist hneck hcap = .cap c d := by
  cases A with
  | neck data => exact Or.inl ⟨_, rfl⟩
  | cap data deep => exact Or.inr ⟨_, _, rfl⟩
  | positive whole data sec =>
    rcases hshape with ⟨_, hn⟩ | ⟨_, _, hn⟩ <;> cases hn
  | round whole data =>
    rcases hshape with ⟨_, hn⟩ | ⟨_, _, hn⟩ <;> cases hn

theorem hasMargins_pushforward {g : SmoothRiemannianMetric ThreeSpaceModel M}
    {h : SmoothRiemannianMetric ThreeSpaceModel N} {x : N} {W : SpatialCanonicalWitness h eps C1 C2 x}
    (hM : W.HasMargins m) (hm0 : 0 < m) (hm1 : m ≤ 1 / 2) (e : PartialDiffeomorph ThreeSpaceModel ThreeSpaceModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace ThreeSpaceModel z,
      g.inner (e z) (mfderiv ThreeSpaceModel ThreeSpaceModel e z v) (mfderiv ThreeSpaceModel ThreeSpaceModel e z w) = h.inner z v w)
    {R : ℝ} (hR : 2 * W.radius < R) (hcpt : IsCompact (riemannianClosedBallOf h x R))
    (hsrc : riemannianClosedBallOf h x R ⊆ e.source)
    (hneck : ∀ n, W.alternative = .neck n →
      ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, n.neck.map z ∈ e.source)
    (hcap : ∀ c d, W.alternative = .cap c d →
      ∀ i, ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, (c.chain.necks i).map z ∈ e.source) :
    (W.pushforward e hiso hR hcpt hsrc hneck hcap).HasMargins m := by
  obtain ⟨hshape, hrad, hin, hout, hdeep⟩ := hM
  have hr : 0 < W.radius :=
    (inv_pos.mpr (Real.sqrt_pos.mpr W.Q_pos)).trans_le W.radius_lower
  have hdom : W.domain.carrier ⊆ e.source := domain_subset_of_ball_subset W hR hsrc
  have hdist := metricDistance_le_image W e hiso hR hcpt hsrc
  have hx : x ∈ e.source := hdom (interior_subset W.center_inside)
  have hRx := metricScalarAt_eq_of_isometryOn e hiso hx
  have halt : (W.pushforward e hiso hR hcpt hsrc hneck hcap).alternative =
      W.alternative.pushforward e hiso hdom W.domain.compact hdist hneck hcap := rfl
  have hquad : ∀ z ∈ riemannianClosedBallOf h x R, ∀ v : TangentSpace ThreeSpaceModel z,
      g.inner (e z) (mfderiv ThreeSpaceModel ThreeSpaceModel e z v) (mfderiv ThreeSpaceModel ThreeSpaceModel e z v) = h.inner z v v :=
    fun z hz v => hiso z (hsrc hz) v v
  have hB : ∀ ρ : ℝ, 0 < ρ → ρ < R →
      (e : N → M) '' riemannianBallOf h x ρ = riemannianBallOf g (e x) ρ :=
    fun ρ hρ hρR => image_riemannianBall_eq_of_isometric_on_compact_ball
      h g e x hρ hρR hcpt hsrc hquad
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [halt]
    exact pushforward_shape _ e hiso hdom W.domain.compact hdist hneck hcap hshape
  · change (1 + m) / Real.sqrt (metricScalarAt g (e x)) ≤ W.radius
    rw [hRx]
    exact hrad
  · change riemannianBallOf (I := ThreeSpaceModel) g (e x) ((1 + m) * W.radius) ⊆ e '' W.domain.carrier
    rw [← hB _ (by positivity) (by nlinarith)]
    exact image_mono hin
  · change e '' W.domain.carrier ⊆ riemannianBallOf (I := ThreeSpaceModel) g (e x) ((2 - m) * W.radius)
    rw [← hB _ (by nlinarith) (by nlinarith)]
    exact image_mono hout
  · intro cap depth heq
    rw [halt] at heq
    obtain ⟨data, deep, hA, htube⟩ := SpatialCanonicalAlternative.pushforward_eq_cap heq
    intro y hy
    rw [← cap.tube_eq] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [htube z, hRx]
    have hw : data.tubeMap z ∈ data.tube := data.tube_eq ▸ ⟨z, hz, rfl⟩
    have hwd : data.tubeMap z ∈ W.domain.carrier :=
      (subset_union_right.trans data.union_eq.ge) hw
    exact (hdeep data deep hA _ hw).trans (hdist _ hwd)

end Margins

section RestrictOpen

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]

local instance SpatialWitnessRestriction.instSigmaCompactSpaceSubtypeMemOpensOfChartedSpaceThreeSpace {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [SigmaCompactSpace M] (U : Opens M) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeSpaceModel U.isOpen)

omit [SigmaCompactSpace M] in
theorem scaleMetric_restrictOpen_eq (g : SmoothRiemannianMetric ThreeSpaceModel M) (W : Opens M) {c : ℝ}
    (hc : 0 < c) :
    scaleMetric c hc (g.restrictOpen W) = (scaleMetric c hc g).restrictOpen W :=
  DifferentialGeometry.scaleMetric_restrictOpen g W hc

theorem exists_spatialCanonicalWitness_of_canonicalWitness_restrictOpen_margins
    [CompactSpace M] (g : SmoothRiemannianMetric ThreeSpaceModel M) {R : ℝ} (hR : 0 < R) (U : Opens M)
    (x : U) (hQ : metricScalarAt g x.val = R) {L : ℝ} (hL : -L ≤ 0)
    (h : ℝ → SmoothRiemannianMetric ThreeSpaceModel U) (hh0 : h 0 = scaleMetric R hR (g.restrictOpen U))
    {ε C m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1 / 2)
    (K : CanonicalWitness ({ base.metric := h } : SolutionOn (I := ThreeSpaceModel) (M := U)
      (RealTimeInterval.closed (-L) 0 hL)) ε C C x 0)
    (hK : K.capTubeHasNeckChart ε) (hKm : K.toSpatial.HasMargins m)
    (hball : riemannianClosedBallOf (scaleMetric R hR g) x.val (2 * C + 1) ⊆ U) :
    ∃ W : SpatialCanonicalWitness g ε C C x.val, W.capTubeHasNeckChart ε ∧ W.HasMargins m := by
  set g' : SmoothRiemannianMetric ThreeSpaceModel M := scaleMetric R hR g with hg'
  have hpull : h 0 = localPullMetric g' Subtype.val (isLocalDiffeomorph_subtype_val U) := by
    rw [hh0, scaleMetric_restrictOpen_eq, localPullMetric_subtype_val]
  have hscal : metricScalarAt (h 0) x = 1 := by
    rw [hh0, Geometry.Curvature.metricScalarAt_scaleMetric, metricScalarAt_restrictOpen, hQ,
      inv_mul_cancel₀ hR.ne']
  have hrad0 : K.toSpatial.radius ≤ C := by
    have h1 := K.radius_upper
    change K.radius ≤ C / Real.sqrt (metricScalarAt (h 0) x) at h1
    rw [hscal, Real.sqrt_one, div_one] at h1
    exact h1
  obtain ⟨W₀, hW₀, hM₀, hr₀⟩ := exists_hasMargins_cast_metric hpull K.toSpatial
    (K.capTubeHasNeckChart_toSpatial hK) hKm
  have hrad : W₀.radius ≤ C := hr₀ ▸ hrad0
  have hR' : 2 * W₀.radius < 2 * C + 1 := by linarith
  have hcl : IsCompact (riemannianClosedBallOf g' x.val (2 * C + 1)) :=
    (Geometry.Metric.isClosed_riemannianClosedBallOf g' x.val _).isCompact
  have hpre : IsCompact {z : U | z.val ∈ riemannianClosedBallOf g' x.val (2 * C + 1)} :=
    _root_.Topology.IsInducing.subtypeVal.isCompact_preimage' hcl
      (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hball)
  have hcpt : IsCompact (riemannianClosedBallOf
      (localPullMetric g' Subtype.val (isLocalDiffeomorph_subtype_val U)) x (2 * C + 1)) := by
    refine hpre.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _) ?_
    intro z hz
    change riemannianEDistOf _ _ _ ≤ _ at hz ⊢
    rw [localPullMetric_subtype_val] at hz
    exact (riemannianEDistOf_le_restrictOpen g' U x z).trans hz
  have hloc : IsLocalDiffeomorph ThreeSpaceModel ThreeSpaceModel ∞ (Subtype.val : U → M) := isLocalDiffeomorph_subtype_val U
  obtain ⟨e, hes, -, hef⟩ := IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
    (hloc.isLocalDiffeomorphOn univ) isOpen_univ
    ⟨x, trivial⟩ Subtype.val_injective.injOn
  have hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace ThreeSpaceModel z,
      g'.inner (e z) (mfderiv ThreeSpaceModel ThreeSpaceModel e z v) (mfderiv ThreeSpaceModel ThreeSpaceModel e z w) =
        (localPullMetric g' Subtype.val (isLocalDiffeomorph_subtype_val U)).inner z v w := by
    intro z _ v w
    rw [hef, localPullMetric_inner]
  have hmem : ∀ y : U, y ∈ e.source := fun y => hes ▸ mem_univ y
  let W₁ := W₀.pushforward e hiso hR' hcpt (fun y _ => hmem y) (fun _ _ z _ => hmem _)
    (fun _ _ _ _ z _ => hmem _)
  have hW₁ : W₁.capTubeHasNeckChart ε :=
    hW₀.pushforward e hiso hR' hcpt (fun y _ => hmem y) _ _ fun _ _ _ _ _ _ z _ => hmem _
  have hM₁ : W₁.HasMargins m :=
    hasMargins_pushforward hM₀ hm0 hm1 e hiso hR' hcpt (fun y _ => hmem y) _ _
  have heq : scaleMetric R⁻¹ (inv_pos.mpr hR) g' = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [hg', scaleMetric_inner, scaleMetric_inner, inv_mul_cancel_left₀ hR.ne']
  obtain ⟨W₂, hW₂, hM₂, -⟩ := exists_hasMargins_cast_metric heq
    (W₁.scaleMetric R⁻¹ (inv_pos.mpr hR)) (hW₁.scaleMetric R⁻¹ (inv_pos.mpr hR))
    (hasMargins_scaleMetric R⁻¹ (inv_pos.mpr hR) hM₁)
  have hex : e x = x.val := by rw [hef]
  exact exists_hasMargins_cast_point hex W₂ hW₂ hM₂

end RestrictOpen

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature
open Perelman.CanonicalNeighborhood.FiniteHorn

universe u

local instance SpatialWitnessRestriction.instSigmaCompactSpaceSubtypeMemOpensOfChartedSpaceThreeSpace {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [SigmaCompactSpace M] (U : Opens M) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeSpaceModel U.isOpen)

namespace MetricCutCapEvent

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} {E : MetricCutCapEvent P Q a s}
  {p : P.Carrier} {q : Q.Carrier} {ηfine ηout C m : ℝ} {k : ℕ}

def BufferedTransferData.ofRestrictOpenMargins
    (D : E.BufferedFootprintData p q ηout C C m k)
    (hle : ηfine ≤ neckModelTolerance (ηout / 2))
    (hrec : ∀ᶠ n in atTop, ∃ (U : Opens P.Carrier) (hp : p ∈ U)
      (hR : 0 < metricScalarAt (E.incoming.flow.base.metric (D.v n)) p) (L : ℝ) (hL : -L ≤ 0)
      (h : ℝ → SmoothRiemannianMetric ThreeSpaceModel U)
      (_ : h 0 = scaleMetric _ hR ((E.incoming.flow.base.metric (D.v n)).restrictOpen U))
      (K : CanonicalWitness ({ base.metric := h } : SolutionOn (I := ThreeSpaceModel) (M := U)
        (RealTimeInterval.closed (-L) 0 hL)) ηfine C C ⟨p, hp⟩ 0),
      K.capTubeHasNeckChart ηfine ∧ K.toSpatial.HasMargins m ∧
        riemannianClosedBallOf (scaleMetric _ hR (E.incoming.flow.base.metric (D.v n))) p
          (2 * C + 1) ⊆ U) :
    E.BufferedTransferData p q ηfine ηout C C m k :=
  BufferedTransferData.ofFootprint D hle (hrec.mono fun _ ⟨U, hp, hR, _, hL, h, hh0,
    K, hK, hKm, hball⟩ =>
      exists_spatialCanonicalWitness_of_canonicalWitness_restrictOpen_margins _ hR U
        ⟨p, hp⟩ rfl hL h hh0 D.m_pos D.m_le K hK hKm hball)

end MetricCutCapEvent

end DifferentialGeometry.RicciFlow.Surgery.Topology
