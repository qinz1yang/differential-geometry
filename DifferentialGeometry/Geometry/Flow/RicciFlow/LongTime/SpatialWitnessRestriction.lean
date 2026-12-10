module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BufferedTransfer.Defs
public import DifferentialGeometry.Geometry.Metric.Distance.Scaling
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.PartialDiffeomorph
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessProjection
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.RicciRestriction
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorph (image_riemannianBall_eq_of_isometric_on_compact_ball)
open DifferentialGeometry.Geometry.Neck

universe u

section Margins

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {eps C1 C2 m alpha : ℝ}

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.exists_hasMargins_cast_metric {g g' : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} (hg : g = g')
    {x : M} (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 x) (hW : W.capTubeHasNeckChart alpha)
    (hM : W.HasMargins m) :
    ∃ W' : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g' eps C1 C2 x, W'.capTubeHasNeckChart alpha ∧
      W'.HasMargins m ∧ W'.radius = W.radius := by
  subst hg
  exact ⟨W, hW, hM, rfl⟩

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.exists_hasMargins_cast_point {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {p q : M}
    (hpq : p = q) (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 p) (hW : W.capTubeHasNeckChart alpha)
    (hM : W.HasMargins m) :
    ∃ W' : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 q, W'.capTubeHasNeckChart alpha ∧
      W'.HasMargins m := by
  subst hpq
  exact ⟨W, hW, hM⟩

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.hasMargins_scaleMetric {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {x : M}
    (c : ℝ) (hc : 0 < c) {W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 x} (h : W.HasMargins m) :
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
  have hball : ∀ ρ : ℝ, riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (DifferentialGeometry.scaleMetric c hc g) x
      (Real.sqrt c * ρ) = riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x ρ :=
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
  · change riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (DifferentialGeometry.scaleMetric c hc g) x
      ((1 + m) * (Real.sqrt c * W.radius)) ⊆ W.domain.carrier
    rw [show (1 + m) * (Real.sqrt c * W.radius) = Real.sqrt c * ((1 + m) * W.radius) by ring,
      hball]
    exact hin
  · change W.domain.carrier ⊆ riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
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
      change DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap (data.scaleMetric c hc) (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.deep_scaleMetric c hc deep) =
        DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap cc d at heq
      cases heq
      intro y hy
      rw [hdiv, DifferentialGeometry.Geometry.Neck.metricDistance, Geometry.riemannianEDistOf_toReal_scaleMetric]
      exact mul_le_mul_of_nonneg_left (hdeep data deep hW y hy) hsc.le
    | positive whole data sec =>
      rw [hW] at heq
      cases heq
    | round whole data =>
      rw [hW] at heq
      cases heq

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.pushforward_shape {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    {h : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N} {C : ℝ} {x : N} {V : Set N}
    (A : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative h eps C x V) (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      g.inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) = h.inner z v w)
    (hV : V ⊆ e.source) (hVc : IsCompact V)
    (hdist : ∀ y ∈ V, DifferentialGeometry.Geometry.Neck.metricDistance h x y ≤ DifferentialGeometry.Geometry.Neck.metricDistance g (e x) (e y))
    (hneck : ∀ n, A = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck n → ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, n.neck.map z ∈ e.source)
    (hcap : ∀ c d, A = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap c d →
      ∀ i, ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, (c.chain.necks i).map z ∈ e.source)
    (hshape : (∃ n, A = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck n) ∨ ∃ c d, A = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap c d) :
    (∃ n, A.pushforward e hiso hV hVc hdist hneck hcap = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck n) ∨
      ∃ c d, A.pushforward e hiso hV hVc hdist hneck hcap = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap c d := by
  cases A with
  | neck data => exact Or.inl ⟨_, rfl⟩
  | cap data deep => exact Or.inr ⟨_, _, rfl⟩
  | positive whole data sec =>
    rcases hshape with ⟨_, hn⟩ | ⟨_, _, hn⟩ <;> cases hn
  | round whole data =>
    rcases hshape with ⟨_, hn⟩ | ⟨_, _, hn⟩ <;> cases hn

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.hasMargins_pushforward {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    {h : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N} {x : N} {W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness h eps C1 C2 x}
    (hM : W.HasMargins m) (hm0 : 0 < m) (hm1 : m ≤ 1 / 2) (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      g.inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) = h.inner z v w)
    {R : ℝ} (hR : 2 * W.radius < R) (hcpt : IsCompact (riemannianClosedBallOf h x R))
    (hsrc : riemannianClosedBallOf h x R ⊆ e.source)
    (hneck : ∀ n, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck n →
      ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, n.neck.map z ∈ e.source)
    (hcap : ∀ c d, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap c d →
      ∀ i, ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, (c.chain.necks i).map z ∈ e.source) :
    (W.pushforward e hiso hR hcpt hsrc hneck hcap).HasMargins m := by
  obtain ⟨hshape, hrad, hin, hout, hdeep⟩ := hM
  have hr : 0 < W.radius :=
    (inv_pos.mpr (Real.sqrt_pos.mpr W.Q_pos)).trans_le W.radius_lower
  have hdom : W.domain.carrier ⊆ e.source := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.domain_subset_of_ball_subset W hR hsrc
  have hdist := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.metricDistance_le_image W e hiso hR hcpt hsrc
  have hx : x ∈ e.source := hdom (interior_subset W.center_inside)
  have hRx := metricScalarAt_eq_of_isometryOn e hiso hx
  have halt : (W.pushforward e hiso hR hcpt hsrc hneck hcap).alternative =
      W.alternative.pushforward e hiso hdom W.domain.compact hdist hneck hcap := rfl
  have hquad : ∀ z ∈ riemannianClosedBallOf h x R, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      g.inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) = h.inner z v v :=
    fun z hz v => hiso z (hsrc hz) v v
  have hB : ∀ ρ : ℝ, 0 < ρ → ρ < R →
      (e : N → M) '' riemannianBallOf h x ρ = riemannianBallOf g (e x) ρ :=
    fun ρ hρ hρR => image_riemannianBall_eq_of_isometric_on_compact_ball
      h g e x hρ hρR hcpt hsrc hquad
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [halt]
    exact DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.pushforward_shape _ e hiso hdom W.domain.compact hdist hneck hcap hshape
  · change (1 + m) / Real.sqrt (metricScalarAt g (e x)) ≤ W.radius
    rw [hRx]
    exact hrad
  · change riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g (e x) ((1 + m) * W.radius) ⊆ e '' W.domain.carrier
    rw [← hB _ (by positivity) (by nlinarith)]
    exact image_mono hin
  · change e '' W.domain.carrier ⊆ riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g (e x) ((2 - m) * W.radius)
    rw [← hB _ (by nlinarith) (by nlinarith)]
    exact image_mono hout
  · intro cap depth heq
    rw [halt] at heq
    obtain ⟨data, deep, hA, htube⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.pushforward_eq_cap heq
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

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]

open scoped TopologicalSpace.Opens

theorem exists_spatialCanonicalWitness_of_canonicalWitness_restrictOpen_margins
    [CompactSpace M] (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) {R : ℝ} (hR : 0 < R) (U : Opens M)
    (x : U) (hQ : metricScalarAt g x.val = R) {L : ℝ} (hL : -L ≤ 0)
    (h : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U) (hh0 : h 0 = scaleMetric R hR (g.restrictOpen U))
    {ε C m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1 / 2)
    (K : Perelman.CanonicalNeighborhood.CanonicalWitness ({ metric := h } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U)) (Analysis.TimeInterval.RealTimeInterval.closed (-L) 0 hL) ε C C x 0)
    (hK : K.capTubeHasNeckChart ε) (hKm : K.toSpatial.HasMargins m)
    (hball : riemannianClosedBallOf (scaleMetric R hR g) x.val (2 * C + 1) ⊆ U) :
    ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g ε C C x.val, W.capTubeHasNeckChart ε ∧ W.HasMargins m := by
  set g' : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M := scaleMetric R hR g with hg'
  have hpull : h 0 = localPullMetric g' Subtype.val (isLocalDiffeomorph_subtype_val U) := by
    rw [hh0, DifferentialGeometry.scaleMetric_restrictOpen g U hR, localPullMetric_subtype_val]
  have hscal : metricScalarAt (h 0) x = 1 := by
    rw [hh0, Geometry.Curvature.metricScalarAt_scaleMetric, metricScalarAt_restrictOpen, hQ,
      inv_mul_cancel₀ hR.ne']
  have hrad0 : K.toSpatial.radius ≤ C := by
    have h1 := K.radius_upper
    change K.radius ≤ C / Real.sqrt (metricScalarAt (h 0) x) at h1
    rw [hscal, Real.sqrt_one, div_one] at h1
    exact h1
  obtain ⟨W₀, hW₀, hM₀, hr₀⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.exists_hasMargins_cast_metric hpull K.toSpatial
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
  have hloc : IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (Subtype.val : U → M) := isLocalDiffeomorph_subtype_val U
  obtain ⟨e, hes, -, hef⟩ := DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
    (hloc.isLocalDiffeomorphOn univ) isOpen_univ
    ⟨x, trivial⟩ Subtype.val_injective.injOn
  have hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      g'.inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) =
        (localPullMetric g' Subtype.val (isLocalDiffeomorph_subtype_val U)).inner z v w := by
    intro z _ v w
    rw [hef, localPullMetric_inner]
  have hmem : ∀ y : U, y ∈ e.source := fun y => hes ▸ mem_univ y
  let W₁ := W₀.pushforward e hiso hR' hcpt (fun y _ => hmem y) (fun _ _ z _ => hmem _)
    (fun _ _ _ _ z _ => hmem _)
  have hW₁ : W₁.capTubeHasNeckChart ε :=
    hW₀.pushforward e hiso hR' hcpt (fun y _ => hmem y) _ _ fun _ _ _ _ _ _ z _ => hmem _
  have hM₁ : W₁.HasMargins m :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.hasMargins_pushforward hM₀ hm0 hm1 e hiso hR' hcpt (fun y _ => hmem y) _ _
  have heq : scaleMetric R⁻¹ (inv_pos.mpr hR) g' = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [hg', scaleMetric_inner, scaleMetric_inner, inv_mul_cancel_left₀ hR.ne']
  obtain ⟨W₂, hW₂, hM₂, -⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.exists_hasMargins_cast_metric heq
    (W₁.scaleMetric R⁻¹ (inv_pos.mpr hR)) (hW₁.scaleMetric R⁻¹ (inv_pos.mpr hR))
    (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.hasMargins_scaleMetric R⁻¹ (inv_pos.mpr hR) hM₁)
  have hex : e x = x.val := by rw [hef]
  exact DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.exists_hasMargins_cast_point hex W₂ hW₂ hM₂

end RestrictOpen

end DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.BufferedTransferData
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature
open Perelman.CanonicalNeighborhood

universe u

open scoped TopologicalSpace.Opens

namespace MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : MetricCutCapEvent P Q a s}
  {p : P.Carrier} {q : Q.Carrier} {ηfine ηout C m : ℝ} {k : ℕ}

def _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.BufferedTransferData.ofRestrictOpenMargins
    (D : E.BufferedFootprintData p q ηout C C m k)
    (hle : ηfine ≤ Geometry.Neck.neckModelTolerance (ηout / 2))
    (hrec : ∀ᶠ n in atTop, ∃ (U : Opens P.Carrier) (hp : p ∈ U)
      (hR : 0 < metricScalarAt (E.incoming.flow.metric (D.v n)) p) (L : ℝ) (hL : -L ≤ 0)
      (h : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U)
      (_ : h 0 = scaleMetric _ hR ((E.incoming.flow.metric (D.v n)).restrictOpen U))
      (K : CanonicalWitness ({ metric := h } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U)) (Analysis.TimeInterval.RealTimeInterval.closed (-L) 0 hL) ηfine C C ⟨p, hp⟩ 0),
      K.capTubeHasNeckChart ηfine ∧ K.toSpatial.HasMargins m ∧
        riemannianClosedBallOf (scaleMetric _ hR (E.incoming.flow.metric (D.v n))) p
          (2 * C + 1) ⊆ U) :
    E.BufferedTransferData p q ηfine ηout C C m k :=
  BufferedTransferData.ofFootprint D hle (hrec.mono fun _ ⟨U, hp, hR, _, hL, h, hh0,
    K, hK, hKm, hball⟩ =>
      LongTime.exists_spatialCanonicalWitness_of_canonicalWitness_restrictOpen_margins _ hR U
        ⟨p, hp⟩ rfl hL h hh0 D.m_pos D.m_le K hK hKm hball)

end MetricCutCapEvent

end DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.BufferedTransferData
