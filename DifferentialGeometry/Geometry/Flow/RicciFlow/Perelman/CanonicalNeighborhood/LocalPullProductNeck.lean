module

public import DifferentialGeometry.Geometry.Comparison.OpenEmbeddingBallCapture
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessProductChart
public import DifferentialGeometry.Geometry.Metric.BilinearPerturbation
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Embedding
public import DifferentialGeometry.Geometry.Metric.OpenEmbeddingPullback
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.NatCast
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.RingTheory.TotallySplit
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Manifold Function
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Topology.Homotopy.LoopModel
open TopologicalSpace (Opens)

universe u

variable {M Y : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M] [TopologicalSpace Y] [ChartedSpace ThreeSpace Y]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Y] [T2Space Y]
  {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [T2Space N]
  [ConnectedSpace N] [SigmaCompactSpace N]

omit [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Y] [T2Space Y] in
private def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.diffeomorphOfOpensEq {U₁ U₂ : Opens Y} (h : U₁ = U₂) : U₁ ≃ₘ⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ U₂ :=
  h ▸ Diffeomorph.refl DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U₁ ∞

omit [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Y] [T2Space Y] in
private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.diffeomorphOfOpensEq_val {U₁ U₂ : Opens Y} (h : U₁ = U₂) (x : U₁) :
    ((diffeomorphOfOpensEq h x : U₂) : Y) = x := by
  subst h
  rfl

omit [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Y] [T2Space Y] in
private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.mfderiv_diffeomorphOfOpensEq {U₁ U₂ : Opens Y} (h : U₁ = U₂) (x : U₁)
    (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) : mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (diffeomorphOfOpensEq h) x v = v := by
  subst h
  change mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Diffeomorph.refl DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U₁ ∞) x v = v
  rw [Diffeomorph.coe_refl, mfderiv_id]
  rfl

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.localPullProduct_inner_lower_arithmetic
    {a b η : ℝ} (ha : 0 ≤ a) (hη : η ≤ 1 / 8) (hbound : (1 - η) * a ≤ b) :
    a ≤ 2 * b := by
  have hhalf : (1 / 2 : ℝ) ≤ 1 - η := by linarith only [hη]
  have hhalfBound := (mul_le_mul_of_nonneg_right hhalf ha).trans hbound
  linarith only [hhalfBound]

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.exists_localNeck_of_localPull_product_close
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (gY : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Y)
    {V : Opens Y} {Fm : V → M} (hFm : IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Fm) (hinj : Injective Fm)
    (h : SmoothRiemannianMetric J N) (hdim : Module.finrank ℝ F = 2)
    (e : (N × ℝ) ≃ₘ⟮J.prod 𝓘(ℝ), DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ Y)
    (hemetric : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross gY e = h.prod (euclideanMetric (E := ℝ)))
    (z : V) {r η : ℝ} (hr : 0 < r) (hη : η ≤ 1 / 8)
    (hcpt : IsCompact (riemannianClosedBallOf gY z.val r))
    (hsub : riemannianClosedBallOf gY z.val r ⊆ V)
    (hclose : ∀ w : V, w.val ∈ riemannianClosedBallOf gY z.val r → ∀ m : ℕ, m ≤ 2 →
      metricDerivNorm m (localPullMetric g Fm hFm) (gY.restrictOpen V) (gY.restrictOpen V) w ≤ η)
    {epsc eps C1 C2 : ℝ} (W : SpatialCanonicalWitness g epsc C1 C2 (Fm z))
    (hW : W.capTubeHasNeckChart eps) (heps : eps ≤ 1 / 1000)
    (hsmall : 720 * η < C2⁻¹ * metricScalarAt g (Fm z) / 16)
    (hrad : 2 * Real.sqrt 2 * (C1 / Real.sqrt (metricScalarAt g (Fm z))) < r) :
    ∃ neck : SpatialLocalNeck g epsc (Fm z) W.domain.carrier,
      W.alternative = SpatialCanonicalAlternative.neck neck := by
  let _ : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hlower : ∀ w : V, w.val ∈ riemannianClosedBallOf gY z.val r → ∀ u : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel w,
      gY.inner w.val u u ≤ Real.sqrt 2 ^ 2 *
        g.inner (Fm w) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Fm w u) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Fm w u) := by
    intro w hw u
    have hb := Geometry.Metric.inner_bounds_of_metricDerivNorm_le (gY.restrictOpen V)
      (localPullMetric g Fm hFm) w (hclose w hw 0 (Nat.zero_le _)) u
    rw [SmoothRiemannianMetric.restrictOpen_inner, localPullMetric_inner] at hb
    rw [Real.sq_sqrt (by norm_num)]
    exact localPullProduct_inner_lower_arithmetic (metric_inner_self_nonneg gY w.val u) hη hb.1
  have himg := DifferentialGeometry.Geometry.Comparison.ball_subset_image_of_metric_lower_on_opens g gY V Fm hFm hinj z
    hr hsq2 hcpt hsub hlower
  have hQ := W.Q_pos
  have hdom : W.domain.carrier ⊆ riemannianBallOf g (Fm z) (r / Real.sqrt 2) := by
    intro w hw
    refine (W.inside_ball hw).trans_le (ENNReal.ofReal_le_ofReal ?_)
    refine (mul_le_mul_of_nonneg_left W.radius_upper (by norm_num)).trans
      ((le_div_iff₀ hsq2).mpr ?_)
    nlinarith only [hrad]
  let O : Opens (N × ℝ) := ⟨e ⁻¹' (V : Set Y), V.isOpen.preimage e.continuous⟩
  have hOsrc : (O : Set (N × ℝ)) ⊆ e.toPartialDiffeomorph.source := Set.subset_univ _
  let d₁ := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo e.toPartialDiffeomorph hOsrc
  have himgO : (⟨(e.toPartialDiffeomorph : N × ℝ → Y) '' (O : Set (N × ℝ)),
      image_opens_isOpen e.toPartialDiffeomorph hOsrc⟩ : Opens Y) = V := by
    apply Opens.ext
    change (e : N × ℝ → Y) '' (e ⁻¹' (V : Set Y)) = V
    exact Set.image_preimage_eq _ e.surjective
  let ι : O ≃ₘ⟮J.prod 𝓘(ℝ), DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ V := d₁.trans (diffeomorphOfOpensEq himgO)
  have hιval : ∀ o : O, ((ι o : V) : Y) = e o.val := by
    intro o
    change ((diffeomorphOfOpensEq himgO (d₁ o) : V) : Y) = e o.val
    rw [diffeomorphOfOpensEq_val]
    rfl
  have hιmfd : ∀ (o : O) (v : TangentSpace (J.prod 𝓘(ℝ)) o),
      mfderiv (J.prod 𝓘(ℝ)) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ι o v = mfderiv (J.prod 𝓘(ℝ)) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e o.val v := by
    intro o v
    have hcomp : mfderiv (J.prod 𝓘(ℝ)) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ι o v =
        mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (diffeomorphOfOpensEq himgO) (d₁ o) (mfderiv (J.prod 𝓘(ℝ)) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel d₁ o v) := by
      have h1 := mfderiv_comp o ((diffeomorphOfOpensEq himgO).mdifferentiable (by decide) (d₁ o))
        (d₁.mdifferentiable (by decide) o)
      rw [show ((diffeomorphOfOpensEq himgO) ∘ d₁ : O → V) = ι from
        (Diffeomorph.coe_trans d₁ (diffeomorphOfOpensEq himgO)).symm] at h1
      exact DFunLike.congr_fun h1 v
    rw [hcomp, mfderiv_diffeomorphOfOpensEq, DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo]
    rfl
  let q : O → M := fun o => Fm (ι o)
  have hq : IsLocalDiffeomorph (J.prod 𝓘(ℝ)) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ q :=
    isLocalDiffeomorph_comp hFm ι.isLocalDiffeomorph
  have hqinj : Injective q := hinj.comp ι.injective
  have hfdim : Module.finrank ℝ (F × ℝ) = Module.finrank ℝ ThreeSpace := by
    simp only [Module.finrank_prod, hdim, Module.finrank_self]
    simp [ThreeSpace]
  have hqemb := Topology.Manifold.localDiffeomorph_isSmoothEmbedding_of_injective hq hqinj
  obtain ⟨V', Φ, hV', hΦ, hΦsymm, hmetric⟩ :=
    Geometry.Metric.exists_diffeomorph_onto_range_pullback_eq_immersionInducedMetric g
      hqemb.isImmersion hqinj
      hfdim
  have hpre : ∀ w ∈ W.domain.carrier, ∃ x : V, x.val ∈ riemannianClosedBallOf gY z.val r ∧
      Fm x = w := by
    intro w hw
    obtain ⟨x, hx, hxw⟩ := himg (hdom hw)
    exact ⟨x, hx, hxw⟩
  have hcapV : W.domain.carrier ⊆ V' := by
    intro w hw
    rw [hV']
    obtain ⟨x, -, hxw⟩ := hpre w hw
    exact ⟨ι.symm x, by change Fm (ι (ι.symm x)) = w; rw [ι.apply_symm_apply]; exact hxw⟩
  have hpull : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g.restrictOpen V') Φ =
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (localPullMetric g Fm hFm) ι := by
    rw [hmetric]
    apply SmoothRiemannianMetric.ext_inner
    intro o v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, localPullMetric_inner]
    have hd : ∀ u : TangentSpace (J.prod 𝓘(ℝ)) o, mfderiv (J.prod 𝓘(ℝ)) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel q o u =
        mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Fm (ι o) (mfderiv (J.prod 𝓘(ℝ)) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ι o u) := by
      intro u
      have h1 := mfderiv_comp o (hFm.contMDiff.mdifferentiableAt (by decide) (x := ι o))
        (ι.mdifferentiable (by decide) o)
      exact DFunLike.congr_fun h1 u
    exact congrArg₂ (fun a b => g.inner (q o) a b) (hd v) (hd w)
  have hprodO : (h.prod (euclideanMetric (E := ℝ))).restrictOpen O =
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (gY.restrictOpen V) ι := by
    apply SmoothRiemannianMetric.ext_inner
    intro o v w
    rw [SmoothRiemannianMetric.restrictOpen_inner, ← hemetric,
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner (gY.restrictOpen V) ι,
      SmoothRiemannianMetric.restrictOpen_inner, hιmfd, hιmfd, hιval]
    exact DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner gY e o.val v w
  let _ : SigmaCompactSpace O := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (J.prod 𝓘(ℝ)) O.isOpen)
  let _ : IsManifold (J.prod 𝓘(ℝ)) 1 O := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold (J.prod 𝓘(ℝ)) 2 O := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold (J.prod 𝓘(ℝ)) ((∞ : WithTop ℕ∞) + 1) O := by
    simpa using (inferInstance : IsManifold (J.prod 𝓘(ℝ)) ∞ O)
  let _ : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 V := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 2 V := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ((∞ : WithTop ℕ∞) + 1) V := by
    simpa using (inferInstance : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ V)
  refine DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.exists_localNeck_of_product_chart W hW heps h hdim O V' Φ hcapV
    (by linarith only [hη]) hsmall ?_
  intro w hw m hm
  rw [hpull, hprodO, Naturality.metricDerivNorm_pullbackCross]
  obtain ⟨x, hx, hxw⟩ := hpre w.val hw
  have hxι : ι (Φ.symm w) = x := by
    apply hinj
    change q (Φ.symm w) = Fm x
    rw [hΦsymm w, hxw]
  rw [hxι]
  exact hclose x hx m hm

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
