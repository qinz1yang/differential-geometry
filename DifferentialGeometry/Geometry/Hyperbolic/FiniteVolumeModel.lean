module

public import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
public import DifferentialGeometry.Analysis.Calculus.DyadicSmoothing
public import DifferentialGeometry.Geometry.Measure.VolumeComparison
public import DifferentialGeometry.Geometry.Measure.OpenSubtypeVolume
public import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance
public import DifferentialGeometry.Geometry.Metric.Pullback.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Riemannian.Covering
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.Component
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormCompatibility
public import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
public import DifferentialGeometry.Geometry.Curvature.SectionalOrthonormalization
public import DifferentialGeometry.Geometry.Hyperbolic.Rigidity
public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Metric.CompletenessPullback
public import DifferentialGeometry.Geometry.Metric.Volume.UniformBallVolume
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Topology.Manifold.ConnectedComponent
public import DifferentialGeometry.Topology.Manifold.Orientation
public import DifferentialGeometry.Topology.Manifold.SmallDiffeomorph
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationPullback
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Topology
open Set Filter
open Manifold
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Hyperbolic
universe u

structure FiniteVolumeHyperbolicModel where
  Carrier : Type u
  [topology : TopologicalSpace Carrier]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Carrier]
  [smooth : IsManifold (𝓡 3) ∞ Carrier]
  [hausdorff : T2Space Carrier]
  [sigmaCompact : SigmaCompactSpace Carrier]
  [connected : ConnectedSpace Carrier]
  orientation : ManifoldOrientation (𝓡 3) Carrier 3
  metric : SmoothRiemannianMetric (𝓡 3) Carrier
  basepoint : Carrier
  curvature : hasConstantSectionalCurvature metric (-(1 / 4 : ℝ))
  complete : DifferentialGeometry.RiemannianMetricComplete metric
  finite_volume : Integral.Measure.riemannianVolumeMeasure (𝓡 3) Carrier metric univ < ⊤

attribute [instance] FiniteVolumeHyperbolicModel.topology FiniteVolumeHyperbolicModel.charts FiniteVolumeHyperbolicModel.smooth
  FiniteVolumeHyperbolicModel.hausdorff FiniteVolumeHyperbolicModel.sigmaCompact FiniteVolumeHyperbolicModel.connected

theorem FiniteVolumeHyperbolicModel.isCompact_closedBall
    (H : FiniteVolumeHyperbolicModel.{u}) (ρ : ℝ) :
    IsCompact {x : H.Carrier | riemannianEDistOf H.metric H.basepoint x ≤ ENNReal.ofReal ρ} := by
  have : LocallyCompactSpace H.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) H.Carrier
  let : TopologicalSpace.MetrizableSpace H.Carrier :=
    Manifold.metrizableSpace (𝓡 3) H.Carrier
  have hc := DifferentialGeometry.Geometry.RiemannianMetricComplete.isCompact_intrinsicClosedBall_connectedComponent
    H.metric H.complete.1 H.basepoint (connectedComponentPoint (I := 𝓡 3) H.basepoint) ρ
  have himg := hc.image continuous_subtype_val
  convert himg using 1
  ext x
  have hx : x ∈ (connectedComponentOpen (I := 𝓡 3) H.basepoint : Set H.Carrier) := by
    simp [connectedComponentOpen]
  simp only [Set.mem_ofPred_eq, mem_image]
  constructor
  · intro h
    exact ⟨⟨x, hx⟩, h, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy

theorem FiniteVolumeHyperbolicModel.exists_ball_of_isCompact
    {H : FiniteVolumeHyperbolicModel.{u}} {S : Set H.Carrier} (hS : IsCompact S) :
    ∃ R : ℝ, 0 < R ∧ S ⊆ riemannianBallOf H.metric H.basepoint R := by
  let B : ℕ → Set H.Carrier := fun n => riemannianBallOf H.metric H.basepoint (n : ℝ)
  have hcover : S ⊆ ⋃ n, B n := by
    intro x _
    have hfin : riemannianEDistOf H.metric H.basepoint x ≠ ⊤ :=
      riemannianEDistOf_ne_top H.metric H.basepoint x
    obtain ⟨n, hn⟩ := exists_nat_gt (riemannianEDistOf H.metric H.basepoint x).toReal
    refine mem_iUnion.mpr ⟨n, ?_⟩
    change riemannianEDistOf H.metric H.basepoint x < ENNReal.ofReal (n : ℝ)
    have hq : (0 : ℝ) < n := lt_of_le_of_lt ENNReal.toReal_nonneg hn
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hq).mpr hn
  have hmono : Monotone B := fun m n h =>
    riemannianBallOf_mono _ _ (Nat.cast_le.mpr h)
  obtain ⟨n, hn⟩ := hS.elim_directed_cover B
    (fun n => Geometry.Metric.isOpen_riemannianBallOf H.metric H.basepoint (n : ℝ)) hcover hmono.directed_le
  refine ⟨(n : ℝ) + 1, by positivity, hn.trans ?_⟩
  exact riemannianBallOf_mono _ _ (by linarith)

theorem FiniteVolumeHyperbolicModel.exists_uniform_ball_volume
    (H : FiniteVolumeHyperbolicModel.{u}) (R : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ v : ℝ, 0 < v ∧ ∀ y ∈ riemannianBallOf H.metric H.basepoint R,
      ENNReal.ofReal v ≤ DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 3)
        H.Carrier H.metric (riemannianBallOf H.metric y ρ) := by
  obtain ⟨v, hv, hvol⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_pos_le_ballVolume_of_isCompact H.metric
      (FiniteVolumeHyperbolicModel.isCompact_closedBall H R) hρ
  refine ⟨v, hv, fun y hy => hvol y ?_⟩
  change riemannianEDistOf H.metric H.basepoint y ≤ ENNReal.ofReal R
  exact le_of_lt hy

theorem FiniteVolumeHyperbolicModel.exists_orthonormal_pair
    (H : FiniteVolumeHyperbolicModel.{u}) (y : H.Carrier) :
    ∃ u v : TangentSpace (𝓡 3) y, H.metric.inner y u u = 1 ∧ H.metric.inner y v v = 1 ∧
      H.metric.inner y u v = 0 := by
  let v : TangentSpace (𝓡 3) y := EuclideanSpace.single 0 1
  let w : TangentSpace (𝓡 3) y := EuclideanSpace.single 1 1
  have hli : LinearIndependent ℝ ![v, w] := by
    have h := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent
    have hinj : Function.Injective (![0, 1] : Fin 2 → Fin 3) := by decide
    have h2 := h.comp (![0, 1] : Fin 2 → Fin 3) hinj
    have heq : (![v, w] : Fin 2 → TangentSpace (𝓡 3) y) =
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis ∘ (![0, 1] : Fin 2 → Fin 3) := by
      funext i
      fin_cases i
      · exact (EuclideanSpace.basisFun_apply (Fin 3) ℝ 0).symm
      · exact (EuclideanSpace.basisFun_apply (Fin 3) ℝ 1).symm
    rw [heq]
    exact h2
  obtain ⟨u, q, hu, hq, huq, -⟩ :=
    DifferentialGeometry.Geometry.exists_orthonormal_pair_sectional_quotient H.metric y v w hli
  exact ⟨u, q, hu, hq, huq⟩

theorem FiniteVolumeHyperbolicModel.exists_curvDerivNorm_bound_on_ball
    (H : FiniteVolumeHyperbolicModel.{u}) (ρ : ℝ) (j : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : H.Carrier, riemannianEDistOf H.metric H.basepoint z ≤ ENNReal.ofReal ρ →
      ∀ s ≤ j, curvDerivNorm s H.metric z ≤ A := by
  have hK := FiniteVolumeHyperbolicModel.isCompact_closedBall H ρ
  have hb : ∀ s : ℕ, ∃ C : ℝ, ∀ z ∈ {x : H.Carrier | riemannianEDistOf H.metric H.basepoint x ≤
      ENNReal.ofReal ρ}, ‖curvDerivNorm s H.metric z‖ ≤ C := fun s => by
    have hcont : Continuous (fun z => curvDerivNorm s H.metric z) := by
      have : (fun z => curvDerivNorm s H.metric z) = curvatureDerivativeNorm H.metric s :=
        funext fun z => (curvatureDerivativeNorm_eq_curvDerivNorm H.metric s z).symm
      rw [this]; exact continuous_curvatureDerivativeNorm H.metric s
    exact hK.exists_bound_of_continuousOn hcont.continuousOn
  choose C hC using hb
  refine ⟨∑ s ∈ Finset.range (j + 1), max (C s) 0, Finset.sum_nonneg fun _ _ => le_max_right _ _, ?_⟩
  intro z hz s hs
  have h1 : curvDerivNorm s H.metric z ≤ C s := (le_abs_self _).trans (by simpa using hC s z hz)
  exact h1.trans ((le_max_left _ _).trans
    (Finset.single_le_sum (f := fun s => max (C s) 0) (fun _ _ => le_max_right _ _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hs))))


theorem FiniteVolumeHyperbolicModel.mem_image_ball_of_lower_metric_bound
    (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    [T3Space N] (G : SmoothRiemannianMetric (𝓡 3) N) (f : H.Carrier → N)
    (U : TopologicalSpace.Opens H.Carrier)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (U : Set H.Carrier))
    (hinj : Set.InjOn f (U : Set H.Carrier)) {δ : ℝ} (hδ : δ < 1)
    (hlow : ∀ p ∈ (U : Set H.Carrier), ∀ w : TangentSpace (𝓡 3) p,
      (1 - δ) * H.metric.inner p w w ≤
        G.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p w) (mfderiv (𝓡 3) (𝓡 3) f p w))
    {R L A : ℝ} (hL : 0 < L)
    (hRU : riemannianClosedBallOf H.metric H.basepoint R ⊆ (U : Set H.Carrier))
    (hAL : A < L * Real.sqrt (1 - δ)) {y : N}
    (hy : ∃ q ∈ riemannianBallOf H.metric H.basepoint (R - L),
      riemannianEDistOf G (f q) y < ENNReal.ofReal A) :
    y ∈ f '' riemannianBallOf H.metric H.basepoint R := by
  obtain ⟨q, hq, hd⟩ := hy
  let : LocallyCompactSpace H.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) H.Carrier
  let : RegularSpace H.Carrier := inferInstance
  have hsq : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr (by linarith)
  have hc : A / Real.sqrt (1 - δ) < L := by
    rw [div_lt_iff₀ hsq]
    linarith
  set R' : ℝ := (A / Real.sqrt (1 - δ) + (R - L) + R) / 2 with hR'
  have hR1 : A / Real.sqrt (1 - δ) + (R - L) < R' := by rw [hR']; linarith
  have hR2 : R' < R := by rw [hR']; linarith
  have hRU' : riemannianClosedBallOf H.metric H.basepoint R' ⊆ (U : Set H.Carrier) :=
    (riemannianClosedBallOf_mono H.metric H.basepoint hR2.le).trans hRU
  have hcompact : IsCompact (riemannianClosedBallOf H.metric H.basepoint R') :=
    H.complete.closedEBall_isCompact H.basepoint R'
  have hcover := DifferentialGeometry.Geometry.Riemannian.ball_subset_image_of_lower_metric_bound
    H.metric G f U.isOpen hf hinj rfl hδ hcompact hRU' hlow hq hR1
  obtain ⟨x, hx, rfl⟩ := hcover hd
  refine ⟨x, ?_, rfl⟩
  have hRL : 0 < R - L := ENNReal.ofReal_pos.mp (lt_of_le_of_lt (by simp) hq)
  have hR0 : 0 < R := by linarith
  exact lt_of_le_of_lt hx ((ENNReal.ofReal_lt_ofReal_iff hR0).mpr hR2)

theorem edist_le_two (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (gb : SmoothRiemannianMetric (𝓡 3) N) (f : H.Carrier → N)
    (U : TopologicalSpace.Opens H.Carrier)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (U : Set H.Carrier))
    (hinj : Set.InjOn f (U : Set H.Carrier))
    (hlow : ∀ p ∈ (U : Set H.Carrier), ∀ w : TangentSpace (𝓡 3) p,
      (1 / 4 : ℝ) * H.metric.inner p w w ≤
        gb.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p w) (mfderiv (𝓡 3) (𝓡 3) f p w))
    (hup : ∀ p ∈ (U : Set H.Carrier), ∀ w : TangentSpace (𝓡 3) p,
      gb.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p w) (mfderiv (𝓡 3) (𝓡 3) f p w) ≤
        3 * H.metric.inner p w w)
    {ρ : ℝ} (hρU : riemannianBallOf H.metric H.basepoint ρ ⊆ (U : Set H.Carrier))
    {y : H.Carrier} (hy : y ∈ riemannianBallOf H.metric H.basepoint ρ) :
    riemannianEDistOf gb (f H.basepoint) (f y) ≤
      ENNReal.ofReal 2 * riemannianEDistOf H.metric H.basepoint y := by
  obtain ⟨Φ, hs, -, hΦ⟩ :=
    Geometry.Metric.exists_partialDiffeomorph_of_injOn_of_metric_lower H.metric gb
      U.isOpen hf hinj rfl (c := fun _ => 1 - 3 / 4) (fun _ _ => by norm_num)
      (fun p hp w => by
        have := hlow p hp w
        norm_num
        linarith)
  have hfin : riemannianEDistOf H.metric H.basepoint y < ENNReal.ofReal ρ := hy
  have hdtop : riemannianEDistOf H.metric H.basepoint y ≠ ⊤ := ne_top_of_lt hfin
  have hρ0 : 0 < ρ := by
    by_contra hneg
    rw [not_lt] at hneg
    rw [ENNReal.ofReal_of_nonpos hneg] at hfin
    exact absurd hfin (not_lt_zero)
  have hdr : (riemannianEDistOf H.metric H.basepoint y).toReal < ρ :=
    ENNReal.toReal_lt_of_lt_ofReal hfin
  have hd0 : 0 ≤ (riemannianEDistOf H.metric H.basepoint y).toReal := ENNReal.toReal_nonneg
  set R'' : ℝ := ((riemannianEDistOf H.metric H.basepoint y).toReal + ρ) / 2 with hR''
  have hR''0 : 0 < R'' := by rw [hR'']; linarith
  have hR''ρ : R'' < ρ := by rw [hR'']; linarith
  have hsub : riemannianClosedBallOf H.metric H.basepoint R'' ⊆ riemannianBallOf H.metric H.basepoint ρ :=
    fun z hz => lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff hρ0).mpr hR''ρ)
  have hsource : riemannianClosedBallOf H.metric H.basepoint R'' ⊆ Φ.source :=
    fun z hz => hs ▸ hρU (hsub hz)
  have hupper : ∀ z ∈ riemannianClosedBallOf H.metric H.basepoint R'', ∀ v : TangentSpace (𝓡 3) z,
      gb.inner (Φ z) (mfderiv (𝓡 3) (𝓡 3) (Φ : H.Carrier → N) z v)
        (mfderiv (𝓡 3) (𝓡 3) (Φ : H.Carrier → N) z v) ≤ 2 ^ 2 * H.metric.inner z v v := by
    intro z hz v
    rw [hΦ]
    have h1 := hup z (hρU (hsub hz)) v
    have h2 := metric_inner_self_nonneg H.metric z v
    nlinarith
  have hy' : riemannianEDistOf H.metric H.basepoint y < ENNReal.ofReal R'' :=
    lt_of_eq_of_lt (ENNReal.ofReal_toReal hdtop).symm
      ((ENNReal.ofReal_lt_ofReal_iff hR''0).mpr (by rw [hR'']; linarith))
  have key := Geometry.Metric.Comparison.edistOf_map_le_of_metric_upper_on_ball
    H.metric gb Φ H.basepoint y hR''0 (by norm_num : (0 : ℝ) < 2) hsource hupper hy'
  rw [hΦ] at key
  exact key

theorem volume_lower (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    [T2Space N] [SigmaCompactSpace N] (gb : SmoothRiemannianMetric (𝓡 3) N) (f : H.Carrier → N)
    (U : TopologicalSpace.Opens H.Carrier)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (U : Set H.Carrier))
    (hinj : Set.InjOn f (U : Set H.Carrier))
    (hlow : ∀ p ∈ (U : Set H.Carrier), ∀ w : TangentSpace (𝓡 3) p,
      (1 / 4 : ℝ) * H.metric.inner p w w ≤
        gb.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p w) (mfderiv (𝓡 3) (𝓡 3) f p w))
    {S : Set H.Carrier} (hS : IsOpen S) (hSU : S ⊆ (U : Set H.Carrier)) :
    ENNReal.ofReal (1 / 8) *
        DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 3) H.Carrier H.metric S ≤
      DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 3) N gb (f '' S) := by
  classical
  let : MeasurableSpace H.Carrier := borel _
  have : BorelSpace H.Carrier := ⟨rfl⟩
  let : MeasurableSpace N := borel _
  have : BorelSpace N := ⟨rfl⟩
  let : MeasurableSpace U := borel _
  have : BorelSpace U := ⟨rfl⟩
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 3) U.isOpen)
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) :=
    hf.comp_contMDiff contMDiff_subtype_val (fun x => x.2)
  have hmd : ∀ x : U, MDifferentiableAt (𝓡 3) (𝓡 3) f x.val := fun x =>
    (hf.mdifferentiableOn (by simp) x.val x.2).mdifferentiableAt (U.isOpen.mem_nhds x.2)
  have hcomp : ∀ x : U, mfderiv (𝓡 3) (𝓡 3) (fun x : U => f x) x =
      (mfderiv (𝓡 3) (𝓡 3) f x.val).comp (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → _) x) :=
    fun x => mfderiv_comp x (hmd x) (hasMFDerivAt_subtype_val (I := 𝓡 3) U x).mdifferentiableAt
  have hfx : ∀ (x : U) (v : TangentSpace (𝓡 3) x),
      mfderiv (𝓡 3) (𝓡 3) (fun x : U => f x) x v = mfderiv (𝓡 3) (𝓡 3) f x.val v := by
    intro x v
    rw [hcomp x]
    simp only [ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply]
  have hf' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) := by
    refine isLocalDiffeomorph_of_injective_mfderiv _ hsm (fun x v w hvw => ?_) rfl
    by_contra hne
    have hne' : v - w ≠ 0 := sub_ne_zero.mpr hne
    have h1 := hlow x.val x.2 (v - w)
    have hz : mfderiv (𝓡 3) (𝓡 3) f x.val (v - w) = 0 := by
      rw [← hfx, map_sub, hvw, sub_self]
    rw [hz] at h1
    have h2 := H.metric.pos x.val (v - w) hne'
    have h3 : gb.inner (f x.val) (0 : TangentSpace (𝓡 3) (f x.val))
        (0 : TangentSpace (𝓡 3) (f x.val)) = 0 := by simp
    rw [h3] at h1
    nlinarith
  have hinj' : Function.Injective (fun x : U => f x) := fun x y hxy =>
    Subtype.ext (hinj x.2 y.2 hxy)
  have hSopen : IsOpen ((Subtype.val : U → _) ⁻¹' S) := hS.preimage continuous_subtype_val
  have hcomp' : ∀ x ∈ (Subtype.val ⁻¹' S : Set U), ∀ v : TangentSpace (𝓡 3) x,
      (1 / 4 : ℝ) * (H.metric.restrictOpen U).inner x v v ≤
        gb.inner (f x) (mfderiv (𝓡 3) (𝓡 3) (fun x : U => f x) x v)
          (mfderiv (𝓡 3) (𝓡 3) (fun x : U => f x) x v) := by
    intro x hx v
    rw [hfx]
    change (1 / 4 : ℝ) * H.metric.inner x.val v v ≤ _
    exact hlow x.val x.2 v
  have hle := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_le_image_of_metric_lower
    (g := H.metric.restrictOpen U) (h := gb) (f := fun x : U => f x) hf' hinj'
    hSopen.measurableSet (c := 1 / 4) (by norm_num) hcomp'
  have himg : (fun x : U => f x) '' (Subtype.val ⁻¹' S) = f '' S := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.val, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hSU hx⟩, hx, rfl⟩
  have hS2 := Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset
    H.metric U hS.measurableSet hSU
  rw [himg, hS2] at hle
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hsqrt : Real.sqrt ((1 / 4 : ℝ) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) = 1 / 8 := by
    rw [hrank]
    rw [show (1 / 4 : ℝ) ^ 3 = (1 / 8) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  simpa only [hsqrt] using hle

theorem FiniteVolumeHyperbolicModel.exists_slice_in_ball (H : FiniteVolumeHyperbolicModel.{u}) {T : ℝ} (hT : 0 < T)
    (ρ : ℕ → ℝ) (hρm : Monotone ρ) (hρ : Tendsto ρ atTop atTop)
    (Ω : TopologicalSpace.Opens (ℝ × H.Carrier))
    (hΩ : ∀ m : ℕ, ∃ τ : ℝ, ∀ t, τ < t →
      riemannianBallOf H.metric H.basepoint m ⊆ sourceSlice Ω t) :
    ∃ Ω'' : TopologicalSpace.Opens (ℝ × H.Carrier), Ω'' ≤ Ω ∧
      (∀ m : ℕ, ∃ τ : ℝ, ∀ t, τ < t →
        riemannianBallOf H.metric H.basepoint m ⊆ sourceSlice Ω'' t) ∧
      ∀ t, T ≤ t → (sourceSlice Ω'' t : Set H.Carrier) ⊆
        riemannianBallOf H.metric H.basepoint (ρ (dyadicIndex T t)) := by
  let Ub : ℕ → TopologicalSpace.Opens H.Carrier := fun j =>
    ⟨riemannianBallOf H.metric H.basepoint (ρ j),
      Geometry.Metric.isOpen_riemannianBallOf H.metric H.basepoint (ρ j)⟩
  let Ωe := exhaustionSpaceTime Ub (fun j => dyadicTime T j)
  refine ⟨Ω ⊓ Ωe, inf_le_left, ?_, ?_⟩
  · intro m
    obtain ⟨τ, hτ⟩ := hΩ m
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (hρ.eventually (Filter.eventually_ge_atTop (m : ℝ)))
    refine ⟨max τ (dyadicTime T N), fun t ht p hp => ?_⟩
    refine ⟨hτ t ((le_max_left _ _).trans_lt ht) hp, ?_⟩
    exact exhaustionSpaceTime_contains Ub (fun j => dyadicTime T j) N
      ((le_max_right _ _).trans_lt ht)
      (riemannianBallOf_mono _ _ (hN N le_rfl) hp)
  · intro t ht p hp
    have hp2 : (t, p) ∈ ⋃ n, Ioi (dyadicTime T n) ×ˢ (Ub n : Set H.Carrier) := hp.2
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hp2
    exact riemannianBallOf_mono _ _ (hρm (le_dyadicIndex hT j hj.1.le)) hj.2

section SmallModel

open DifferentialGeometry.RicciFlow.Surgery.Topology MeasureTheory

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_small_hyperbolic_model
    (L : PointedRiemannianManifold.{u, 0, 0} ThreeModel) [ConnectedSpace L.M]
    (O : ManifoldOrientation ThreeModel L.M 3)
    (hc : MetricComplete L) (hcurv : hasConstantSectionalCurvature L.metric (-(1 / 4 : ℝ)))
    (hvol : Integral.Measure.riemannianVolumeMeasure ThreeModel L.M L.metric univ < ⊤) :
    ∃ H : FiniteVolumeHyperbolicModel.{0}, ∃ e : H.Carrier ≃ₘ⟮ThreeModel, ThreeModel⟯ L.M,
      e H.basepoint = L.basepoint ∧ H.metric = Diffeomorph.pullbackMetricCross L.metric e := by
  obtain ⟨N, tN, cN, sN, ⟨e⟩⟩ := DifferentialGeometry.Manifold.exists_small_diffeomorph
    (I := ThreeModel) (M := L.M) (ContinuousLinearEquiv.refl ℝ ThreeSpace)
  let : TopologicalSpace N := tN
  let : ChartedSpace ThreeSpace N := cN
  let : IsManifold ThreeModel ∞ N := sN
  let : T2Space N := e.toHomeomorph.symm.t2Space
  let : SigmaCompactSpace N := e.toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  let : ConnectedSpace N := e.toHomeomorph.connectedSpace_iff.mpr inferInstance
  let O' : Topology.Manifold.SmoothOrientation ThreeModel L.M :=
    Topology.Manifold.smoothOrientationOfManifoldOrientation ThreeModel (by
      simpa only [ThreeSpace, finrank_euclideanSpace_fin] using O)
  let oN := Topology.Manifold.pullbackSmoothOrientation ThreeModel ThreeModel e e.contMDiff
    (fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).bijective) O'
  obtain ⟨ON, _⟩ := Topology.Manifold.exists_manifoldOrientation_eq_of_smoothOrientation ThreeModel oN
  have hgcomplete : DifferentialGeometry.RiemannianMetricComplete L.metric :=
    ⟨MetricComplete.complete L hc⟩
  let H : FiniteVolumeHyperbolicModel.{0} :=
    { Carrier := N
      topology := tN
      charts := cN
      smooth := sN
      hausdorff := inferInstance
      sigmaCompact := inferInstance
      connected := inferInstance
      orientation := by simpa only [ThreeSpace, finrank_euclideanSpace_fin] using ON
      metric := Diffeomorph.pullbackMetricCross L.metric e
      basepoint := e.symm L.basepoint
      curvature := by
        intro x v w hvw
        rw [DifferentialGeometry.Geometry.Riemannian.sectionalCurvature_pullbackMetricCross]
        refine hcurv _ _ _ ?_
        let A := e.mfderivToContinuousLinearEquiv (by simp) x
        have h := hvw.map' A.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr A.injective)
        convert h using 1
        ext i
        fin_cases i <;> rfl
      complete := Geometry.Metric.riemannianMetricComplete_pullbackMetricCross hgcomplete e
      finite_volume := by
        let : MeasurableSpace L.M := borel L.M
        let : BorelSpace L.M := ⟨rfl⟩
        let : MeasurableSpace N := borel N
        let : BorelSpace N := ⟨rfl⟩
        rw [Integral.Measure.riemannianVolumeMeasure_pullback_cross L.metric e,
          Measure.map_apply e.symm.continuous.measurable MeasurableSet.univ]
        exact hvol }
  exact ⟨H, e, e.apply_symm_apply _, rfl⟩

end SmallModel

end DifferentialGeometry.Geometry.Hyperbolic
