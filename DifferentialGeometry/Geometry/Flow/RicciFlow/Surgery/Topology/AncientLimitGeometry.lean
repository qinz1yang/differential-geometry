module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitWitnesses
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.ScalarDerivative
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Curvature.ScalarGradientTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedModelCanonicalWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.ClosedWindow
public import DifferentialGeometry.Topology.Manifold.OpenTarget
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricFamilyShift
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ReferenceChange
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialScalarBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientPointedFlowLimitBoundedCurvature
public import DifferentialGeometry.Analysis.Calculus.DifferentialInequalityStability
public import DifferentialGeometry.Geometry.Metric.Isometry.PartialDiffeomorph
public import DifferentialGeometry.Geometry.Metric.BallChain
public import DifferentialGeometry.Geometry.Neck.SpatialTolerance
public import DifferentialGeometry.Topology.Connected.MonotoneCover
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientLimitTransfer
public import DifferentialGeometry.Geometry.Neck.ScalarBounds
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.OpenEmbedding
public import DifferentialGeometry.Topology.Sequences.ExceptionalSetApproximation
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.Basic
public import DifferentialGeometry.Geometry.Metric.Pullback.LocalDistance
public import DifferentialGeometry.Geometry.Neck.RelativeNeckPath

@[expose] public section

section TracedRegionAncientLimitDerivativeCutoffSource

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace ObservedHistory

theorem abs_derivWithin_scalar_le_of_survivor_maps_of_lt (H : ObservedHistory.{u})
    (t : Icc (0 : ℝ) H.horizon) {R θ t₀ q qD C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hqD : q ≤ R * qD) {W : TopologicalSpace.Opens (H.stageAt t).Carrier}
    {h : ℝ → SmoothRiemannianMetric ThreeModel W}
    (a : Icc (0 : ℝ) H.horizon) (ha : (a : ℝ) = t - θ / R)
    (f : (j : H.StageInterval (H.activeStage a) (H.activeStage t)) → W →
      (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (hp : ∀ s ∈ Icc (-θ) 0, ∀ j : H.StageInterval (H.activeStage a) (H.activeStage t),
      (t : ℝ) + s / R ∈ H.stageDomain j.val →
        h s = scaleMetric R hR
          (localPullMetric (H.stageMetric j.val ((t : ℝ) + s / R)) (f j) (hf j)))
    (hstage : ∀ v : Icc (0 : ℝ) H.horizon, (v : ℝ) < t₀ → H.time (H.activeStage v) < v →
      ∀ p : (H.stageAt v).Carrier, q < metricScalarAt (H.stageMetric (H.activeStage v) v) p →
        |derivWithin (fun v' => metricScalarAt (H.stageMetric (H.activeStage v) v') p)
          (Iic (v : ℝ)) v| ≤ C * metricScalarAt (H.stageMetric (H.activeStage v) v) p ^ 2)
    {s : ℝ} (hs : s ∈ Ioc (-θ) 0) (hst₀ : (t : ℝ) + s / R < t₀)
    (hreg : ∀ hv : (t : ℝ) + s / R ∈ Icc (0 : ℝ) H.horizon,
      H.time (H.activeStage ⟨_, hv⟩) < (t : ℝ) + s / R)
    (z : W) (hz : qD < metricScalarAt (h s) z) :
    |derivWithin (fun s' => metricScalarAt (h s') z) (Iic s) s| ≤
      C * metricScalarAt (h s) z ^ 2 := by
  have hvI : (t : ℝ) + s / R ∈ Icc (a : ℝ) t := by
    have h1 : -θ / R ≤ s / R := div_le_div_of_nonneg_right hs.1.le hR.le
    have h2 : s / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs.2 hR.le
    rw [neg_div] at h1
    constructor <;> linarith
  let v : Icc (0 : ℝ) H.horizon := ⟨(t : ℝ) + s / R, a.2.1.trans hvI.1, hvI.2.trans t.2.2⟩
  have hav : a ≤ v := hvI.1
  have hvt : v ≤ t := hvI.2
  have hreg' := hreg v.2
  let j : H.StageInterval (H.activeStage a) (H.activeStage t) :=
    ⟨H.activeStage v, H.activeStage_mono hav, H.activeStage_mono hvt⟩
  have hlow : H.time (H.activeStage v) - t < s / R := by
    change H.time (H.activeStage v) < (t : ℝ) + s / R at hreg'
    linarith
  have hlowR : (H.time (H.activeStage v) - t) * R < s := by
    rwa [lt_div_iff₀ hR] at hlow
  have hev : ∀ᶠ s' in 𝓝[Iic s] s, h s' = scaleMetric R hR
      (localPullMetric (H.stageMetric j.val ((t : ℝ) + s' / R)) (f j) (hf j)) := by
    filter_upwards [Ioc_mem_nhdsLE (max_lt hs.1 hlowR)] with s' hs'
    have h1 : -θ < s' := (le_max_left _ _).trans_lt hs'.1
    have h2 : (H.time (H.activeStage v) - t) * R < s' := (le_max_right _ _).trans_lt hs'.1
    refine hp s' ⟨h1.le, hs'.2.trans hs.2⟩ j
      (H.mem_stageDomain_activeStage_of_le v ?_ ?_)
    · have : H.time (H.activeStage v) - t < s' / R := by rwa [lt_div_iff₀ hR]
      linarith
    · change (t : ℝ) + s' / R ≤ (t : ℝ) + s / R
      have := div_le_div_of_nonneg_right hs'.2 hR.le
      linarith
  have hs0 := hp s ⟨hs.1.le, hs.2⟩ j (H.activeStage_mem v)
  have hRz : metricScalarAt (h s) z =
      R⁻¹ * metricScalarAt (H.stageMetric j.val ((t : ℝ) + s / R)) (f j z) := by
    rw [hs0, metricScalarAt_scaleMetric, metricScalarAt_localPull]
  have hqz : q < metricScalarAt (H.stageMetric (H.activeStage v) v) (f j z) := by
    have h1 : R * qD < R * metricScalarAt (h s) z := mul_lt_mul_of_pos_left hz hR
    rw [hRz, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at h1
    exact hqD.trans_lt h1
  exact DifferentialGeometry.Geometry.Curvature.abs_derivWithin_scalar_le_of_scaleMetric_localPullMetric (hf j) hR hC hev hs0 z
    (hstage v hst₀ hreg' (f j z) hqz)

end ObservedHistory

namespace RetainedCoreHistory

variable (H : RetainedCoreHistory.{u})

theorem abs_derivWithin_stageMetric_scalar_le_of_derivative_bounds_of_lt {Ctime : NNReal}
    {qcan t₀ : ℝ} {t : Icc (0 : ℝ) H.toHistory.horizon} (ht₀ : t₀ ≤ t)
    (hslabs : H.EventSlabsDerivative Ctime qcan (H.toHistory.activeStage t))
    (hcurrent : ∀ j : Fin H.eventCount, j.castSucc = H.toHistory.activeStage t →
      (H.toHistory.event j).incoming.DerivativeBoundBefore Ctime qcan t₀)
    (hfinal : ∀ h : H.time (Fin.last H.eventCount) < H.horizon,
      H.toHistory.activeStage t = Fin.last H.eventCount →
      ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore Ctime qcan t₀)
    (v : Icc (0 : ℝ) H.toHistory.horizon) (hvt : (v : ℝ) < t₀)
    (hv : H.toHistory.time (H.toHistory.activeStage v) < v)
    (p : (H.toHistory.stageAt v).Carrier)
    (hq : qcan < metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage v) v) p) :
    |derivWithin (fun v' => metricScalarAt
        (H.toHistory.stageMetric (H.toHistory.activeStage v) v') p) (Iic (v : ℝ)) v| ≤
      Ctime * metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage v) v) p ^ 2 := by
  have hmono : H.toHistory.activeStage v ≤ H.toHistory.activeStage t :=
    H.toHistory.activeStage_mono (show (v : ℝ) ≤ t from (hvt.trans_le ht₀).le)
  have hmem := H.toHistory.activeStage_mem v
  change (H.toHistory.stage (H.toHistory.activeStage v)).Carrier at p
  generalize H.toHistory.activeStage v = k at hmono hv hmem p hq ⊢
  cases k using Fin.lastCases with
  | last =>
    have hlt : H.time (Fin.last H.eventCount) < H.horizon := hv.trans_le v.2.2
    have hkt : H.toHistory.activeStage t = Fin.last H.eventCount :=
      le_antisymm (Fin.le_last _) hmono
    have hval : ∀ v' : ℝ, metricScalarAt (H.toHistory.stageMetric (Fin.last H.eventCount) v') p =
        ((H.finalSlab hlt).restrictIncoming le_rfl hlt le_rfl).flow.scalar v' p := by
      intro v'
      rw [ObservedHistory.stageMetric_last_of_lt (h := hlt)]
      rfl
    simp only [hval] at hq ⊢
    exact hfinal hlt hkt p v ⟨hv, hvt⟩ hq
  | cast i =>
    have hnext : (v : ℝ) < H.time i.succ := by
      simp only [ObservedHistory.stageDomain, Fin.lastCases_castSucc] at hmem
      exact hmem.2
    have hval : ∀ v' : ℝ, metricScalarAt (H.toHistory.stageMetric i.castSucc v') p =
        (H.toHistory.event i).incoming.flow.scalar v' p := by
      intro v'
      rw [ObservedHistory.stageMetric_castSucc_apply]
      rfl
    simp only [hval] at hq ⊢
    rcases hmono.lt_or_eq with hlt | heq
    · exact hslabs i hlt p v ⟨hv, hnext⟩ hq
    · exact hcurrent i heq p v ⟨hv, hvt⟩ hq

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

end TracedRegionAncientLimitDerivativeCutoffSource

section AncientLimitCanonicalWitnessSource

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology
open KappaSolutions
open DifferentialGeometry.Geometry.Neck

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

theorem canonical_bounds_of_canonicalWitness_of_scalar_derivative_bounds {M : Type u}
    [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M]
    [SigmaCompactSpace M] {D : RealTimeInterval} {S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D}
    {ε C C1 C2 τ₀ τmin a t : ℝ} {Ctime Cgrad : ℝ≥0} {x : M} (h1 : C ≤ C1) (h2 : C ≤ C2)
    (h3 : C ≤ Ctime) (h4 : C ≤ Cgrad) (hτ : τ₀ ≤ τmin) (hR : 0 ≤ S.scalar t x)
    (hwit : τ₀ ≤ S.scalar t x * (t - a) →
      ∃ K : CanonicalWitness S ε C C x t, K.capTubeHasNeckChart ε)
    (hder : |derivWithin (fun v => S.scalar v x) (Iic t) t| ≤ C * S.scalar t x ^ 2)
    (hgrad : ∀ v : TangentSpace Topology.Manifold.ThreeSpaceModel x, |scalarDifferential S t x v| ≤
      C * S.scalar t x * Real.sqrt (S.scalar t x) * Real.sqrt ((S.base.metric t).inner x v v)) :
    (τmin ≤ S.scalar t x * (t - a) →
      ∃ K : CanonicalWitness S ε C1 C2 x t, K.capTubeHasNeckChart ε) ∧
    |derivWithin (fun v => S.scalar v x) (Iic t) t| ≤ Ctime * S.scalar t x ^ 2 ∧
    ∀ v : TangentSpace Topology.Manifold.ThreeSpaceModel x, |scalarDifferential S t x v| ≤
      Cgrad * S.scalar t x * Real.sqrt (S.scalar t x) *
        Real.sqrt ((S.base.metric t).inner x v v) := by
  refine ⟨fun hage => ?_, hder.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)), fun v => ?_⟩
  · obtain ⟨K, hK⟩ := hwit (hτ.trans hage)
    exact ⟨K.enlargeConstants h1 h2, hK.enlarge_constants h1 h2⟩
  · refine (hgrad v).trans ?_
    have hnn : 0 ≤ S.scalar t x * Real.sqrt (S.scalar t x) *
        Real.sqrt ((S.base.metric t).inner x v v) := by positivity
    calc C * S.scalar t x * Real.sqrt (S.scalar t x) * Real.sqrt ((S.base.metric t).inner x v v)
        = C * (S.scalar t x * Real.sqrt (S.scalar t x) *
          Real.sqrt ((S.base.metric t).inner x v v)) := by ring
      _ ≤ Cgrad * (S.scalar t x * Real.sqrt (S.scalar t x) *
          Real.sqrt ((S.base.metric t).inner x v v)) := mul_le_mul_of_nonneg_right h4 hnn
      _ = _ := by ring

section Limit

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private theorem isLocalDiffeomorph_restrict_open {L M : Type u} [TopologicalSpace L]
    [ChartedSpace ThreeSpace L] [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    (Φ : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel L M ∞)
    (V : Opens L) (hV : (V : Set L) ⊆ Φ.source) :
    IsLocalDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ∞ (fun y : V => Φ y) :=
  DifferentialGeometry.isLocalDiffeomorph_restrict_open V
    (fun y => Φ.isLocalDiffeomorphAt Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ∞ (hV y.property))

private theorem localPullMetric_restrictOpen_eq_of_val_comp {L M : Type u} [TopologicalSpace L]
    [ChartedSpace ThreeSpace L] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ L] [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [T2Space L]
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M) (V : Opens L) (W : Opens M) (φ : V → W)
    (hφ : IsLocalDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ∞ φ) (p : V → M) (hp : IsLocalDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ∞ p)
    (heq : ∀ z, ((φ z : W) : M) = p z) :
    localPullMetric (g.restrictOpen W) φ hφ = localPullMetric g p hp := by
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  rw [localPullMetric_inner, localPullMetric_inner]
  have hfun : p = Subtype.val ∘ φ := funext fun z => (heq z).symm
  have hd : ∀ u, mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel p z u = mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel φ z u := by
    intro u
    rw [hfun, DifferentialGeometry.Topology.mfderiv_subtypeVal_comp W φ z]
    rfl
  rw [hd, hd, ← heq z]
  rfl

private theorem rescaledMetric_congr_scale {M : Type u} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] {D : RealTimeInterval}
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D) (t : ℝ) {Q Q' : ℝ} (hQ : 0 < Q) (hQ' : 0 < Q')
    (h : Q = Q') : rescaledMetric S t Q hQ = rescaledMetric S t Q' hQ' := by
  subst h
  rfl

theorem exists_canonicalWitness_of_ancient_pointed_flow_limit
    {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 11) :
    ∃ C τ₀ : ℝ, 1 ≤ C ∧ 0 < τ₀ ∧
    ∀ (X : PointedRiemannianSeq.{u, 0, 0} Topology.Manifold.ThreeSpaceModel) (D : ℕ → RealTimeInterval)
      (S : ∀ n, SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := (X.obj n).M) (D n)) (t R : ℕ → ℝ)
      (hR : ∀ n, 0 < R n), (∀ n, IsSolutionOn (S n)) →
      (∀ n, (S n).scalar (t n) (X.obj n).basepoint = R n) →
      (∀ n, (X.obj n).metric = scaleMetric (R n) (hR n) ((S n).base.metric (t n))) →
      (∀ᶠ n in atTop, Icc (t n - τ₀ / R n) (t n) ⊆ (D n).carrier ∧
        Ioo (t n - τ₀ / R n) (t n) ⊆ (D n).regular) →
    ∀ (W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M)
      (h : ∀ k n, ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (W k n)),
      (∀ k : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Icc (-((k + 2 : ℕ) : ℝ)) 0,
        t n + s / R n ∈ (D n).carrier →
        h k n s = scaleMetric (R n) (hR n) (((S n).base.metric (t n + s / R n)).restrictOpen
          (W k n))) →
    ∀ (f : ℕ → ℕ), StrictMono f → ∀ (P : PointedRiemannianManifold.{u, 0, 0} Topology.Manifold.ThreeSpaceModel)
      (F : PointedRiemannianConvergenceMaps X P f), MetricComplete P →
      (∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
        riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint r ⊆ F.target n) →
    ∀ (V : ℕ → Opens P.M) (N : ℕ → ℕ),
      (∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2)) →
      (∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j) →
    ∀ (φ : ∀ k j, N k ≤ j → V k → W k (f j))
      (hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ∞ (φ k j hj)),
      (∀ k j (hj : N k ≤ j) (z : V k),
        ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z) →
    ∀ (G : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P.M)
      (hG : IsSolutionOn ({ base.metric := G } :
        SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M) ancientTimeInterval)), G 0 = P.metric →
    ∀ ψ : ℕ → ℕ, StrictMono ψ →
      (∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
        ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
          metricDerivNormSupOn K p
            (localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi))
            ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η) →
    ∀ κ : ℝ, IsAncientKappaSolution κ (flowOfMetric ancientTimeInterval P G hG) →
      PointedFlowScalarAtBase (flowOfMetric ancientTimeInterval P G hG) 1 →
      TangentOrientationSection P.M →
      ∀ᶠ i in atTop, ∃ K : CanonicalWitness (S (f (ψ i))) ε C C (X.obj (f (ψ i))).basepoint
        (t (f (ψ i))), K.capTubeHasNeckChart ε := by
  obtain ⟨C, δ, hC, hδ, hδ1, htr⟩ :=
    exists_uniform_canonicalWitness_with_cap_neck_charts_of_windowedModelWitness.{u} hε hsmall
  refine ⟨C, δ⁻¹ + 1, hC, by positivity, ?_⟩
  intro X D S t R hR hS hRdef hX hage W h hid f hf P F hPc hcap V N hV hVF φ hφ hφF G hG hG0
    ψ hψ hconv κ hanc hbase o
  set T : ℝ := δ⁻¹
  set rad : ℝ := modelRadius δ
  have hT : 0 < T := inv_pos.mpr hδ
  have hrad : 0 < rad := inv_pos.mpr (Real.sqrt_pos.mpr hδ)
  have hθ : (0 : ℝ) ≤ T + 1 := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * (rad + 1) + T + 1)
  have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hk2 : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
  have hKV : riemannianClosedBallOf P.metric P.basepoint (rad + 1) ⊆ (V k : Set P.M) := by
    rw [hV k]
    intro y hy
    refine lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
    rw [hk1]
    linarith
  have hKsub : riemannianClosedBallOf P.metric P.basepoint rad ⊆
      riemannianClosedBallOf P.metric P.basepoint (rad + 1) :=
    riemannianClosedBallOf_mono _ _ (by linarith)
  have hcomplete : DifferentialGeometry.RiemannianMetricComplete (I := Topology.Manifold.ThreeSpaceModel) P.metric :=
    ⟨MetricComplete.complete P hPc⟩
  have hKc : IsCompact (riemannianClosedBallOf P.metric P.basepoint rad) :=
    hcomplete.closedEBall_isCompact _ _
  have hfψ : Tendsto (fun i => f (ψ i)) atTop atTop := (hf.comp hψ).tendsto_atTop
  have hev : ∀ᶠ i in atTop, N k ≤ ψ i ∧
      (Icc (t (f (ψ i)) - (δ⁻¹ + 1) / R (f (ψ i))) (t (f (ψ i))) ⊆ (D (f (ψ i))).carrier ∧
        Ioo (t (f (ψ i)) - (δ⁻¹ + 1) / R (f (ψ i))) (t (f (ψ i))) ⊆ (D (f (ψ i))).regular) ∧
      (∀ s ∈ Icc (-((k + 2 : ℕ) : ℝ)) 0, t (f (ψ i)) + s / R (f (ψ i)) ∈ (D (f (ψ i))).carrier →
        h k (f (ψ i)) s = scaleMetric (R (f (ψ i))) (hR _)
          (((S (f (ψ i))).base.metric (t (f (ψ i)) + s / R (f (ψ i)))).restrictOpen
            (W k (f (ψ i))))) ∧
      riemannianClosedBallOf (X.obj (f (ψ i))).metric (X.obj (f (ψ i))).basepoint rad ⊆
        F.target (ψ i) := by
    refine ((hψ.tendsto_atTop.eventually (eventually_ge_atTop (N k))).and
      ((hfψ.eventually hage).and ((hfψ.eventually (hid k)).and
        (hψ.tendsto_atTop.eventually (hcap rad hrad))))).mono ?_
    intro i hi
    exact hi
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hev
  set m : ℕ → ℕ := fun i => ψ (i + i₀)
  have hm : ∀ i, i₀ ≤ i + i₀ := fun i => Nat.le_add_left _ _
  have hsrc : ∀ i, (V k : Set P.M) ⊆ (F.partialDiffeomorph (m i)).source :=
    fun i => hVF k (m i) (hi₀ _ (hm i)).1
  let p : ∀ i, V k → (X.obj (f (m i))).M := fun i y => F.partialDiffeomorph (m i) y
  have hp : ∀ i, IsLocalDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ∞ (p i) := fun i =>
    isLocalDiffeomorph_restrict_open (F.partialDiffeomorph (m i)) (V k) (hsrc i)
  have hcarw : ∀ i, Icc (t (f (m i)) - (T + 1) / R (f (m i))) (t (f (m i))) ⊆
      (D (f (m i))).carrier := fun i => (hi₀ _ (hm i)).2.1.1
  have hregw : ∀ i, Ioo (t (f (m i)) - (T + 1) / R (f (m i))) (t (f (m i))) ⊆
      (D (f (m i))).regular := fun i => (hi₀ _ (hm i)).2.1.2
  let Sw : ∀ i, SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := V k)
      (RealTimeInterval.closed (-(T + 1)) 0 (neg_nonpos.mpr hθ)) := fun i =>
    ((S (f (m i))).parabolicClosedWindow (t (f (m i))) (R (f (m i))) (T + 1) (hR _)
      hθ).localPullback (p i) (hp i)
  have hSw : ∀ i, IsSolutionOn (Sw i) := fun i =>
    (isSolutionOn_parabolicClosedWindow (S (f (m i))) (hS _) (hR _) hθ (hcarw i)
      (hregw i)).localPullback (p i) (hp i)
  let Glim : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M)
      (RealTimeInterval.closed (-(T + 1)) 0 (neg_nonpos.mpr hθ)) :=
    ({ base.metric := G } : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M) ancientTimeInterval).timeRestrict _
  have hGlim : IsSolutionOn Glim :=
    isSolutionOn_timeRestrict hG (fun s hs => (show s ≤ 0 from hs.2))
      (fun s hs => (show s < 0 from hs.2))
  have hpair : ∀ i s, ∀ x : V k, ∀ v w : TangentSpace Topology.Manifold.ThreeSpaceModel x,
      ((Sw i).base.metric s).inner x v w =
        (rescaledMetric (S (f (m i))) (t (f (m i))) (R (f (m i))) (hR _) s).inner
          (F.partialDiffeomorph (m i) x)
          (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (F.partialDiffeomorph (m i)) (x : P.M) v)
          (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (F.partialDiffeomorph (m i)) (x : P.M) w) := by
    intro i s x v w
    change (localPullMetric _ (p i) (hp i)).inner x v w = _
    rw [localPullMetric_inner,
      show mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (p i) x =
          mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (F.partialDiffeomorph (m i)) (x : P.M) from
        DifferentialGeometry.mfderiv_restrict_open (F.partialDiffeomorph (m i)) (V k) x]
    rfl
  have hconvW : ∀ K : Set (V k), IsCompact K → ∀ r : ℕ, ∀ e : ℝ, 0 < e →
      ∃ N' : ℕ, ∀ i ≥ N', ∀ s ∈ Icc (-T) 0,
        metricDerivNormSupOn K r ((Sw i).base.metric s)
          ((Glim.base.metric s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < e := by
    intro K hK r e he
    obtain ⟨j₀, hj⟩ := hconv k K hK r e he
    refine ⟨j₀, fun i hi s hs => ?_⟩
    obtain ⟨hk', hb⟩ := hj (i + i₀) (by omega)
    have hRi := hR (f (m i))
    have hs' : s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0 := ⟨by rw [hk1]; linarith [hs.1], hs.2⟩
    have hs2 : s ∈ Icc (-((k + 2 : ℕ) : ℝ)) 0 := ⟨by rw [hk2]; linarith [hs.1], hs.2⟩
    have hmem : t (f (m i)) + s / R (f (m i)) ∈ (D (f (m i))).carrier := by
      apply hcarw i
      have h1 : -(T + 1) / R (f (m i)) ≤ s / R (f (m i)) :=
        div_le_div_of_nonneg_right (by linarith [hs.1]) hRi.le
      have h2 : s / R (f (m i)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs.2 hRi.le
      rw [neg_div] at h1
      constructor <;> linarith
    have heqh := (hi₀ _ (hm i)).2.2.1 s hs2 hmem
    have heq : (Sw i).base.metric s =
        localPullMetric (h k (f (m i)) s) (φ k (m i) hk') (hφ k (m i) hk') := by
      rw [heqh, DifferentialGeometry.scaleMetric_restrictOpen
        ((S (f (m i))).base.metric (t (f (m i)) + s / R (f (m i))))
        (W k (f (m i))) (hR (f (m i)))]
      exact (localPullMetric_restrictOpen_eq_of_val_comp _ (V k) (W k (f (m i))) _ _ (p i)
        (hp i) (fun z => hφF k (m i) hk' z)).symm
    rw [heq]
    exact hb s hs'
  have hcmp := eventually_metricComparisonOn_of_local_flow_convergence (V k) Sw hSw Glim hGlim
    (a := -(T + 1)) (c := -T) (b := 0) (by linarith) (by linarith) rfl (fun _ hx => hx)
    (P.metric.restrictOpen (V k)) hconvW
    (fun i => rescaledMetric (S (f (m i))) (t (f (m i))) (R (f (m i))) (hR _))
    (fun i => (F.partialDiffeomorph (m i) : P.M → (X.obj (f (m i))).M)) hpair
    (uniqueDiffOn_Icc (show -T < 0 by linarith)) subset_rfl hKc (hKsub.trans hKV)
    (modelOrder δ) hδ
  have hwit : ∀ i, Nonempty (Geometry.Metric.Comparison.MetricComparisonOn Glim.base.metric
      (rescaledMetric (S (f (m i))) (t (f (m i))) (R (f (m i))) (hR _))
      (F.partialDiffeomorph (m i) : P.M → (X.obj (f (m i))).M)
      (riemannianClosedBallOf P.metric P.basepoint rad) (Icc (-T) 0) (modelOrder δ) δ) →
      ∃ K : CanonicalWitness (S (f (m i))) ε C C (X.obj (f (m i))).basepoint (t (f (m i))),
        K.capTubeHasNeckChart ε := by
    rintro i ⟨cmp⟩
    have hRn := hR (f (m i))
    have hQ : 0 < (S (f (m i))).scalar (t (f (m i))) (X.obj (f (m i))).basepoint := by
      rw [hRdef]
      exact hRn
    have hresc : rescaledMetric (S (f (m i))) (t (f (m i)))
        ((S (f (m i))).scalar (t (f (m i))) (X.obj (f (m i))).basepoint) hQ =
        rescaledMetric (S (f (m i))) (t (f (m i))) (R (f (m i))) hRn :=
      rescaledMetric_congr_scale _ _ _ _ (hRdef _)
    have hwin : (δ * (S (f (m i))).scalar (t (f (m i))) (X.obj (f (m i))).basepoint)⁻¹ ≤
        (T + 1) / R (f (m i)) := by
      rw [hRdef, mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hRn.le)
    have hwin' : Icc (t (f (m i)) -
        (δ * (S (f (m i))).scalar (t (f (m i))) (X.obj (f (m i))).basepoint)⁻¹) (t (f (m i))) ⊆
        Icc (t (f (m i)) - (T + 1) / R (f (m i))) (t (f (m i))) :=
      Icc_subset_Icc_left (by linarith)
    have hreg' : Ioo (t (f (m i)) -
        (δ * (S (f (m i))).scalar (t (f (m i))) (X.obj (f (m i))).basepoint)⁻¹) (t (f (m i))) ⊆
        (D (f (m i))).regular :=
      (Ioo_subset_Ioo_left (by linarith)).trans (hregw i)
    have hbase0 : rescaledMetric (S (f (m i))) (t (f (m i))) (R (f (m i))) hRn 0 =
        (X.obj (f (m i))).metric := by
      rw [hX]
      simp only [rescaledMetric, parabolicTime, zero_div, add_zero]
    have hT1 : 0 ≤ (T + 1) / R (f (m i)) := div_nonneg hθ hRn.le
    let Wit : WindowedModelWitness δ κ (S (f (m i))) (X.obj (f (m i))).basepoint
        (t (f (m i))) :=
      { eps_pos := hδ
        eps_lt_one := hδ1
        time_mem := hcarw i ⟨by linarith, le_rfl⟩
        scalar_pos := hQ
        window_mem := hwin'.trans (hcarw i)
        model := flowOfMetric ancientTimeInterval P G hG
        model_ancient := hanc
        model_scalar_base := hbase
        embedding := F.partialDiffeomorph (m i)
        buffered_ball := by
          change riemannianClosedBallOf (G 0) P.basepoint (modelRadius δ + 1) ⊆ _
          rw [hG0]
          exact hKV.trans (hsrc i)
        base_map := F.basepoint_map (m i)
        comparison := by
          rw [hresc]
          change Geometry.Metric.Comparison.MetricComparisonOn G _ _
            (riemannianClosedBallOf (G 0) P.basepoint (modelRadius δ))
            (Icc (-modelDepth δ) 0) (modelOrder δ) δ
          rw [hG0]
          exact cmp
        source_capture := by
          rw [hresc, hbase0]
          intro y hy
          have hyT : y ∈ (F.partialDiffeomorph (m i)).target :=
            (hi₀ _ (hm i)).2.2.2 (le_trans (le_of_lt hy) (ENNReal.ofReal_le_ofReal (by linarith)))
          exact ⟨(F.partialDiffeomorph (m i)).toPartialEquiv.symm y,
            (F.partialDiffeomorph (m i)).toPartialEquiv.map_target hyT,
            (F.partialDiffeomorph (m i)).toPartialEquiv.right_inv hyT⟩ }
    exact htr κ (X.obj (f (m i))).M (D (f (m i))) (S (f (m i))) (hS _) δ
      (X.obj (f (m i))).basepoint (t (f (m i))) Wit le_rfl hreg' o
  obtain ⟨i₁, hi₁⟩ := eventually_atTop.1 (hcmp.mono fun i hi => hwit i hi)
  refine eventually_atTop.2 ⟨i₁ + i₀, fun i hi => ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l, i = l + i₀ := ⟨i - i₀, by omega⟩
  exact hi₁ l (by omega)

private noncomputable def opensInclusion {M : Type u} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] (U : Opens M) (x : U) :
    PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel U M ∞ := by
  classical
  let F : M → U := fun y => if h : y ∈ U then (⟨y, h⟩ : U) else x
  exact
    { toPartialEquiv :=
        { toFun := Subtype.val
          invFun := F
          source := univ
          target := (U : Set M)
          map_source' := fun y _ => y.2
          map_target' := fun _ _ => mem_univ _
          left_inv' := fun y _ => by
            simp only [F]
            split_ifs with h
            · rfl
            · exact absurd y.2 h
          right_inv' := fun y hy => by
            simp only [F]
            split_ifs with h
            · rfl
            · exact absurd hy h }
      open_source := isOpen_univ
      open_target := U.2
      contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
      contMDiffOn_invFun := by
        intro y hy
        rw [← ContMDiffWithinAt.subtypeVal_comp_iff (U := U) (f := F) (s := (U : Set M)) y]
        exact (contMDiffWithinAt_id (I := Topology.Manifold.ThreeSpaceModel) (s := (U : Set M)) (x := y)).congr
          (f₁ := fun z : M => (F z : M))
          (fun z hz => by
            simp only [F]
            split_ifs with h
            · rfl
            · exact absurd hz h)
          (by
            simp only [F]
            split_ifs with h
            · rfl
            · exact absurd hy h) }

private theorem opensInclusion_symm_apply {M : Type u} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] (U : Opens M) (x : U) {y : M}
    (hy : y ∈ U) : (opensInclusion U x).symm y = ⟨y, hy⟩ := by
  classical
  change (if h : y ∈ U then (⟨y, h⟩ : U) else x) = _
  rw [dite_eq_left hy]

private noncomputable def windowedModelWitnessOfLimitComparison {N : Type u}
    [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ N] {L : ℝ} (hL : -L ≤ 0)
    (h : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel N) (x : N)
    (hQ1 : ({ base.metric := h } : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := N)
      (RealTimeInterval.closed (-L) 0 hL)).scalar 0 x = 1)
    {δ κ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδL : δ⁻¹ ≤ L)
    (P : PointedRiemannianManifold.{u, 0, 0} Topology.Manifold.ThreeSpaceModel) (G : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P.M)
    (hG : IsSolutionOn ({ base.metric := G } :
      SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M) ancientTimeInterval)) (hG0 : G 0 = P.metric)
    (hanc : IsAncientKappaSolution κ (flowOfMetric ancientTimeInterval P G hG))
    (hbase : PointedFlowScalarAtBase (flowOfMetric ancientTimeInterval P G hG) 1)
    (E : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel P.M N ∞)
    (hsrc : riemannianClosedBallOf P.metric P.basepoint (modelRadius δ + 1) ⊆ E.source)
    (hmap : E P.basepoint = x)
    (cmp : Geometry.Metric.Comparison.MetricComparisonOn G h E (riemannianClosedBallOf P.metric P.basepoint (modelRadius δ))
      (Icc (-δ⁻¹) 0) (modelOrder δ) δ)
    (hcap : riemannianBallOf (h 0) x (modelRadius δ - 1) ⊆ E '' E.source) :
    WindowedModelWitness δ κ ({ base.metric := h } : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := N)
      (RealTimeInterval.closed (-L) 0 hL)) x 0 := by
  set Sh : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := N) (RealTimeInterval.closed (-L) 0 hL) :=
    { base.metric := h }
  have hQ : 0 < Sh.scalar 0 x := by
    rw [hQ1]
    exact one_pos
  have hresc : rescaledMetric Sh 0 (Sh.scalar 0 x) hQ = h := by
    rw [rescaledMetric_congr_scale Sh 0 hQ one_pos hQ1]
    funext s
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    simp only [rescaledMetric, parabolicTime, zero_add, div_one, scaleMetric_inner, one_mul]
    rfl
  exact
    { eps_pos := hδ
      eps_lt_one := hδ1
      time_mem := ⟨hL, le_rfl⟩
      scalar_pos := hQ
      window_mem := by
        rw [hQ1, mul_one]
        intro s hs
        exact ⟨by linarith [hs.1], hs.2⟩
      model := flowOfMetric ancientTimeInterval P G hG
      model_ancient := hanc
      model_scalar_base := hbase
      embedding := E
      buffered_ball := by
        change riemannianClosedBallOf (G 0) P.basepoint (modelRadius δ + 1) ⊆ _
        rw [hG0]
        exact hsrc
      base_map := hmap
      comparison := by
        rw [hresc]
        change Geometry.Metric.Comparison.MetricComparisonOn G _ _
          (riemannianClosedBallOf (G 0) P.basepoint (modelRadius δ))
          (Icc (-modelDepth δ) 0) (modelOrder δ) δ
        rw [hG0]
        exact cmp
      source_capture := by
        rw [hresc]
        exact hcap }

private theorem scalar_derivative_bounds_of_local_canonicalWitness {M : Type u}
    [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M]
    {D : RealTimeInterval} (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D)
    (hS : IsSolutionOn S) {t R η L ε C : ℝ} (hR : 0 < R) (hη : 0 < η) (hL0 : 0 < L)
    {y : M} (hRy : S.scalar t y = R) (hηs : Icc (t - η) t ⊆ D.carrier) (W : Opens M)
    (hyW : y ∈ W) [SigmaCompactSpace W] (h : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W)
    (hid : ∀ s ∈ Icc (-L) 0, t + s / R ∈ D.carrier →
      h s = scaleMetric R hR ((S.base.metric (t + s / R)).restrictOpen W)) (hL : -L ≤ 0)
    (K : CanonicalWitness ({ base.metric := h } : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := W)
      (RealTimeInterval.closed (-L) 0 hL)) ε C C ⟨y, hyW⟩ 0) :
    |derivWithin (fun v => S.scalar v y) (Iic t) t| ≤ C * S.scalar t y ^ 2 ∧
      ∀ v : TangentSpace Topology.Manifold.ThreeSpaceModel y, |scalarDifferential S t y v| ≤
        C * S.scalar t y * Real.sqrt (S.scalar t y) *
          Real.sqrt ((S.base.metric t).inner y v v) := by
  set Sh : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := W) (RealTimeInterval.closed (-L) 0 hL) :=
    { base.metric := h }
  set x : W := ⟨y, hyW⟩
  have hids : ∀ s ∈ Icc (-L) 0, t + s / R ∈ D.carrier →
      h s = localPullMetric (scaleMetric R hR (S.base.metric (t + s / R))) Subtype.val
        (isLocalDiffeomorph_subtype_val W) := by
    intro s hs hmem
    rw [hid s hs hmem,
      DifferentialGeometry.scaleMetric_restrictOpen (S.base.metric (t + s / R)) W hR,
      localPullMetric_subtype_val]
  have hscal : ∀ s ∈ Icc (-L) 0, t + s / R ∈ D.carrier →
      Sh.scalar s x = R⁻¹ * S.scalar (t + s / R) y := by
    intro s hs hmem
    change metricScalarAt (h s) x = _
    rw [hids s hs hmem, metricScalarAt_localPull, Geometry.Curvature.metricScalarAt_scaleMetric]
    rfl
  have ht0 : t + 0 / R ∈ D.carrier := by
    rw [zero_div, add_zero]
    exact hηs ⟨by linarith, le_rfl⟩
  have h0mem : (0 : ℝ) ∈ Icc (-L) 0 := ⟨hL, le_rfl⟩
  have hQ1 : Sh.scalar 0 x = 1 := by
    rw [hscal 0 h0mem ht0, zero_div, add_zero, hRy, inv_mul_cancel₀ hR.ne']
  have hdiff : DifferentiableWithinAt ℝ (fun v => S.scalar v y) (Iic t) t :=
    (hS.scalarTime (K := Icc (t - η) t) ⟨by linarith, le_rfl⟩ hηs y).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE (by linarith))
  have hev0 : (fun s => Sh.scalar s x) =ᶠ[𝓝[Iic 0] 0] fun s => R⁻¹ * S.scalar (t + s / R) y := by
    filter_upwards [Icc_mem_nhdsLE (show -min (η * R) L < 0 by
      linarith [lt_min (mul_pos hη hR) hL0])] with s hs
    have h1 : -(η * R) ≤ s := le_trans (neg_le_neg (min_le_left _ _)) hs.1
    have h2 : -L ≤ s := le_trans (neg_le_neg (min_le_right _ _)) hs.1
    have h3 : -η ≤ s / R := by
      rw [le_div_iff₀ hR]
      linarith
    have h4 : s / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs.2 hR.le
    exact hscal s ⟨h2, hs.2⟩ (hηs ⟨by linarith, by linarith⟩)
  have hderiv : derivWithin (fun s => Sh.scalar s x) (Iic 0) 0 =
      R⁻¹ ^ 2 * derivWithin (fun v => S.scalar v y) (Iic t) t := by
    rw [hev0.derivWithin_eq (hscal 0 h0mem ht0)]
    exact derivWithin_parabolic_scalar_Iic _ _ _ hR hdiff
  have hK := K.time_derivative
  rw [hderiv, hQ1, abs_mul, abs_of_pos (by positivity)] at hK
  refine ⟨?_, ?_⟩
  · rw [hRy]
    have hR2 : 0 < R ^ 2 := by positivity
    calc |derivWithin (fun v => S.scalar v y) (Iic t) t|
        = R ^ 2 * (R⁻¹ ^ 2 * |derivWithin (fun v => S.scalar v y) (Iic t) t|) := by
          field_simp
      _ ≤ R ^ 2 * (C * 1 ^ 2) := mul_le_mul_of_nonneg_left hK hR2.le
      _ = C * R ^ 2 := by ring
  · have hids0 : h 0 = localPullMetric (scaleMetric R hR (S.base.metric t)) Subtype.val
        (isLocalDiffeomorph_subtype_val W) := by
      have := hids 0 h0mem ht0
      simp only [zero_div, add_zero] at this
      exact this
    have hb : ∀ v : TangentSpace Topology.Manifold.ThreeSpaceModel x,
        |(show ℝ from mfderiv Topology.Manifold.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt (localPullMetric
          (scaleMetric R hR (S.base.metric t)) Subtype.val
          (isLocalDiffeomorph_subtype_val W))) x v)| ≤
          C * metricScalarAt (localPullMetric (scaleMetric R hR (S.base.metric t)) Subtype.val
            (isLocalDiffeomorph_subtype_val W)) x *
          Real.sqrt (metricScalarAt (localPullMetric (scaleMetric R hR (S.base.metric t))
            Subtype.val (isLocalDiffeomorph_subtype_val W)) x) *
          Real.sqrt ((localPullMetric (scaleMetric R hR (S.base.metric t)) Subtype.val
            (isLocalDiffeomorph_subtype_val W)).inner x v v) := by
      intro v
      have hg := K.gradient v
      change |(show ℝ from mfderiv Topology.Manifold.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt (h 0)) x v)| ≤
        C * metricScalarAt (h 0) x * Real.sqrt (metricScalarAt (h 0) x) *
          Real.sqrt ((h 0).inner x v v) at hg
      rw [hids0] at hg
      exact hg
    exact scalar_gradient_bound_of_localPull_scaleMetric _ Subtype.val
      (isLocalDiffeomorph_subtype_val W) hR x hb

theorem eventually_scalar_derivative_bounds_of_ancient_pointed_flow_limit
    {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 11) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X : PointedRiemannianSeq.{u, 0, 0} Topology.Manifold.ThreeSpaceModel) (D : ℕ → RealTimeInterval)
      (S : ∀ n, SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := (X.obj n).M) (D n)) (t R : ℕ → ℝ)
      (hR : ∀ n, 0 < R n), (∀ n, IsSolutionOn (S n)) →
      (∀ n, (S n).scalar (t n) (X.obj n).basepoint = R n) →
      (∀ n, (X.obj n).metric = scaleMetric (R n) (hR n) ((S n).base.metric (t n))) →
      (∀ n, ∃ η : ℝ, 0 < η ∧ Icc (t n - η) (t n) ⊆ (D n).carrier) →
    ∀ (W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M)
      (h : ∀ k n, ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (W k n)),
      (∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ base.metric := h k n } :
        SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := W k n)
          (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _))))) →
      (∀ k : ℕ, ∀ᶠ n in atTop,
        (W k n : Set (X.obj n).M) =
          riemannianBallOf (X.obj n).metric (X.obj n).basepoint ((k + 3 : ℕ) : ℝ) ∧
        ∀ s ∈ Icc (-((k + 2 : ℕ) : ℝ)) 0, t n + s / R n ∈ (D n).carrier →
          h k n s = scaleMetric (R n) (hR n) (((S n).base.metric (t n + s / R n)).restrictOpen
            (W k n))) →
    ∀ (f : ℕ → ℕ), StrictMono f → ∀ (P : PointedRiemannianManifold.{u, 0, 0} Topology.Manifold.ThreeSpaceModel)
      (F : PointedRiemannianConvergenceMaps X P f), MetricComplete P →
      (∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
        riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint r ⊆ F.target n) →
    ∀ (V : ℕ → Opens P.M) (N : ℕ → ℕ),
      (∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2)) →
      (∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j) →
    ∀ (φ : ∀ k j, N k ≤ j → V k → W k (f j))
      (hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ∞ (φ k j hj)),
      (∀ k j (hj : N k ≤ j) (z : V k),
        ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z) →
    ∀ (G : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P.M)
      (hG : IsSolutionOn ({ base.metric := G } :
        SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M) ancientTimeInterval)), G 0 = P.metric →
    ∀ ψ : ℕ → ℕ, StrictMono ψ →
      (∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
        ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
          metricDerivNormSupOn K p
            (localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi))
            ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η) →
    ∀ κ : ℝ, IsAncientKappaSolution κ (flowOfMetric ancientTimeInterval P G hG) →
      PointedFlowScalarAtBase (flowOfMetric ancientTimeInterval P G hG) 1 →
      TangentOrientationSection P.M →
      ∀ᶠ i in atTop,
        |derivWithin (fun v => (S (f (ψ i))).scalar v (X.obj (f (ψ i))).basepoint)
            (Iic (t (f (ψ i)))) (t (f (ψ i)))| ≤
          C * (S (f (ψ i))).scalar (t (f (ψ i))) (X.obj (f (ψ i))).basepoint ^ 2 ∧
        ∀ v : TangentSpace Topology.Manifold.ThreeSpaceModel (X.obj (f (ψ i))).basepoint,
          |scalarDifferential (S (f (ψ i))) (t (f (ψ i))) (X.obj (f (ψ i))).basepoint v| ≤
            C * (S (f (ψ i))).scalar (t (f (ψ i))) (X.obj (f (ψ i))).basepoint *
              Real.sqrt ((S (f (ψ i))).scalar (t (f (ψ i))) (X.obj (f (ψ i))).basepoint) *
              Real.sqrt (((S (f (ψ i))).base.metric (t (f (ψ i)))).inner _ v v) := by
  obtain ⟨C, δ, hC, hδ, hδ1, htr⟩ :=
    exists_uniform_canonicalWitness_with_cap_neck_charts_of_windowedModelWitness.{u} hε hsmall
  refine ⟨C, hC, ?_⟩
  intro X D S t R hR hS hRdef hX hleft W h hsolh hid f hf P F hPc hcap V N hV hVF φ hφ hφF G
    hG hG0 ψ hψ hconv κ hanc hbase o
  let _ : ∀ k n, SigmaCompactSpace (W k n) := fun k n =>
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen Topology.Manifold.ThreeSpaceModel (W k n).isOpen)
  set T : ℝ := δ⁻¹
  set rad : ℝ := modelRadius δ
  have hT : 0 < T := inv_pos.mpr hδ
  have hrad : 0 < rad := inv_pos.mpr (Real.sqrt_pos.mpr hδ)
  have hθ : (0 : ℝ) ≤ T + 1 := (add_pos hT zero_lt_one).le
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * (rad + 1) + T + 1)
  have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hk2 : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
  have hk3 : ((k + 3 : ℕ) : ℝ) = (k : ℝ) + 3 := by push_cast; ring
  have hTk : T + 1 < (k : ℝ) := by linarith only [hk, hrad]
  have hKV : riemannianClosedBallOf P.metric P.basepoint (rad + 1) ⊆ (V k : Set P.M) := by
    rw [hV k]
    intro y hy
    refine lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
    rw [hk1]
    linarith only [hk, hT]
  have hKsub : riemannianClosedBallOf P.metric P.basepoint rad ⊆
      riemannianClosedBallOf P.metric P.basepoint (rad + 1) :=
    riemannianClosedBallOf_mono _ _ (le_add_of_nonneg_right zero_le_one)
  have hcomplete : DifferentialGeometry.RiemannianMetricComplete (I := Topology.Manifold.ThreeSpaceModel) P.metric :=
    ⟨MetricComplete.complete P hPc⟩
  have hKc : IsCompact (riemannianClosedBallOf P.metric P.basepoint rad) :=
    hcomplete.closedEBall_isCompact _ _
  have hfψ : Tendsto (fun i => f (ψ i)) atTop atTop := (hf.comp hψ).tendsto_atTop
  have hev : ∀ᶠ i in atTop, N k ≤ ψ i ∧
      IsSolutionOn ({ base.metric := h k (f (ψ i)) } :
        SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := W k (f (ψ i)))
          (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _)))) ∧
      ((W k (f (ψ i)) : Set (X.obj (f (ψ i))).M) =
          riemannianBallOf (X.obj (f (ψ i))).metric (X.obj (f (ψ i))).basepoint
            ((k + 3 : ℕ) : ℝ) ∧
        ∀ s ∈ Icc (-((k + 2 : ℕ) : ℝ)) 0,
          t (f (ψ i)) + s / R (f (ψ i)) ∈ (D (f (ψ i))).carrier →
          h k (f (ψ i)) s = scaleMetric (R (f (ψ i))) (hR _)
            (((S (f (ψ i))).base.metric (t (f (ψ i)) + s / R (f (ψ i)))).restrictOpen
              (W k (f (ψ i))))) ∧
      riemannianClosedBallOf (X.obj (f (ψ i))).metric (X.obj (f (ψ i))).basepoint rad ⊆
        F.target (ψ i) :=
    (hψ.tendsto_atTop.eventually (eventually_ge_atTop (N k))).and
      ((hfψ.eventually (hsolh k)).and ((hfψ.eventually (hid k)).and
        (hψ.tendsto_atTop.eventually (hcap rad hrad))))
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hev
  set m : ℕ → ℕ := fun i => ψ (i + i₀)
  have hm : ∀ i, i₀ ≤ i + i₀ := fun i => Nat.le_add_left _ _
  have hNk : ∀ i, N k ≤ m i := fun i => (hi₀ _ (hm i)).1
  have hyW : ∀ i, (X.obj (f (m i))).basepoint ∈ W k (f (m i)) := by
    intro i
    change (X.obj (f (m i))).basepoint ∈ (W k (f (m i)) : Set (X.obj (f (m i))).M)
    rw [(hi₀ _ (hm i)).2.2.1.1]
    change riemannianEDistOf _ _ _ < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 (by rw [hk3]; positivity)
  let E : ∀ i, PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel P.M (W k (f (m i))) ∞ := fun i =>
    (F.partialDiffeomorph (m i)).trans (opensInclusion (W k (f (m i))) ⟨_, hyW i⟩).symm
  have hsrcE : ∀ i, (V k : Set P.M) ⊆ (E i).source := by
    intro i z hz
    refine ⟨hVF k (m i) (hNk i) hz, ?_⟩
    have h1 := (φ k (m i) (hNk i) ⟨z, hz⟩).2
    rw [hφF] at h1
    exact h1
  have hEφ : ∀ i (z : V k), (E i) z = φ k (m i) (hNk i) z := by
    intro i z
    have hmem : (F.partialDiffeomorph (m i)) z ∈ W k (f (m i)) := by
      have h1 := (φ k (m i) (hNk i) z).2
      rw [hφF] at h1
      exact h1
    change (opensInclusion (W k (f (m i))) ⟨_, hyW i⟩).symm ((F.partialDiffeomorph (m i)) z) = _
    rw [opensInclusion_symm_apply _ _ hmem]
    exact Subtype.ext (hφF k (m i) (hNk i) z).symm
  let Sw : ∀ i, SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := V k)
      (RealTimeInterval.closed (-(T + 1)) 0 (neg_nonpos.mpr hθ)) := fun i =>
    (({ base.metric := h k (f (m i)) } : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := W k (f (m i)))
      (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0
        (neg_nonpos.mpr (Nat.cast_nonneg _)))).timeRestrict
      (RealTimeInterval.closed (-(T + 1)) 0 (neg_nonpos.mpr hθ))).localPullback
      (φ k (m i) (hNk i)) (hφ k (m i) (hNk i))
  have hSw : ∀ i, IsSolutionOn (Sw i) := fun i =>
    (isSolutionOn_timeRestrict
      (D' := RealTimeInterval.closed (-(T + 1)) 0 (neg_nonpos.mpr hθ)) (hi₀ _ (hm i)).2.1
      (fun s (hs : s ∈ Icc (-(T + 1)) 0) => (⟨by rw [hk2]; linarith only [hTk, hs.1], hs.2⟩ :
        s ∈ Icc (-((k + 2 : ℕ) : ℝ)) 0))
      (fun s (hs : s ∈ Ioo (-(T + 1)) 0) => (⟨by rw [hk2]; linarith only [hTk, hs.1], hs.2⟩ :
        s ∈ Ioo (-((k + 2 : ℕ) : ℝ)) 0))).localPullback _ _
  let Glim : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M)
      (RealTimeInterval.closed (-(T + 1)) 0 (neg_nonpos.mpr hθ)) :=
    ({ base.metric := G } : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M) ancientTimeInterval).timeRestrict _
  have hGlim : IsSolutionOn Glim :=
    isSolutionOn_timeRestrict hG (fun s hs => (show s ≤ 0 from hs.2))
      (fun s hs => (show s < 0 from hs.2))
  have hpair : ∀ i s, ∀ x : V k, ∀ v w : TangentSpace Topology.Manifold.ThreeSpaceModel x,
      ((Sw i).base.metric s).inner x v w =
        (h k (f (m i)) s).inner (E i x) (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (E i) (x : P.M) v)
          (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (E i) (x : P.M) w) := by
    intro i s x v w
    have hfun : φ k (m i) (hNk i) = fun z : V k => E i z := funext fun z => (hEφ i z).symm
    change (localPullMetric (h k (f (m i)) s) (φ k (m i) (hNk i)) (hφ k (m i) (hNk i))).inner
      x v w = _
    rw [localPullMetric_inner, hfun,
      show mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (fun z : V k => E i z) x =
          mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (E i) (x : P.M) from
        DifferentialGeometry.mfderiv_restrict_open (E i) (V k) x]
    rfl
  have hconvW : ∀ K : Set (V k), IsCompact K → ∀ r : ℕ, ∀ e : ℝ, 0 < e →
      ∃ N' : ℕ, ∀ i ≥ N', ∀ s ∈ Icc (-T) 0,
        metricDerivNormSupOn K r ((Sw i).base.metric s)
          ((Glim.base.metric s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < e := by
    intro K hK r e he
    obtain ⟨j₀, hj⟩ := hconv k K hK r e he
    refine ⟨j₀, fun i hi s hs => ?_⟩
    obtain ⟨_, hb⟩ := hj (i + i₀) (hi.trans (Nat.le_add_right i i₀))
    exact hb s ⟨by rw [hk1]; linarith only [hTk, hs.1], hs.2⟩
  have hcmp := eventually_metricComparisonOn_of_local_flow_convergence (V k) Sw hSw Glim hGlim
    (a := -(T + 1)) (c := -T) (b := 0) (by linarith only) (neg_neg_of_pos hT) rfl
    (fun _ hx => hx)
    (P.metric.restrictOpen (V k)) hconvW (fun i => h k (f (m i)))
    (fun i => (E i : P.M → W k (f (m i)))) hpair
    (uniqueDiffOn_Icc (neg_neg_of_pos hT)) subset_rfl hKc (hKsub.trans hKV)
    (modelOrder δ) hδ
  have hwit : ∀ i, Nonempty (Geometry.Metric.Comparison.MetricComparisonOn Glim.base.metric (h k (f (m i)))
      (E i : P.M → W k (f (m i)))
      (riemannianClosedBallOf P.metric P.basepoint rad) (Icc (-T) 0) (modelOrder δ) δ) →
      |derivWithin (fun v => (S (f (m i))).scalar v (X.obj (f (m i))).basepoint)
          (Iic (t (f (m i)))) (t (f (m i)))| ≤
        C * (S (f (m i))).scalar (t (f (m i))) (X.obj (f (m i))).basepoint ^ 2 ∧
      ∀ v : TangentSpace Topology.Manifold.ThreeSpaceModel (X.obj (f (m i))).basepoint,
        |scalarDifferential (S (f (m i))) (t (f (m i))) (X.obj (f (m i))).basepoint v| ≤
          C * (S (f (m i))).scalar (t (f (m i))) (X.obj (f (m i))).basepoint *
            Real.sqrt ((S (f (m i))).scalar (t (f (m i))) (X.obj (f (m i))).basepoint) *
            Real.sqrt (((S (f (m i))).base.metric (t (f (m i)))).inner _ v v) := by
    rintro i ⟨cmp⟩
    have hRn := hR (f (m i))
    obtain ⟨η, hη, hηs⟩ := hleft (f (m i))
    have hid' := (hi₀ _ (hm i)).2.2.1.2
    have hL : -(((k + 2 : ℕ) : ℝ)) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg _)
    have ht0 : t (f (m i)) + 0 / R (f (m i)) ∈ (D (f (m i))).carrier := by
      rw [zero_div, add_zero]
      exact hηs ⟨sub_le_self _ hη.le, le_rfl⟩
    have h0mem : (0 : ℝ) ∈ Icc (-((k + 2 : ℕ) : ℝ)) 0 := ⟨hL, le_rfl⟩
    have hh0 : h k (f (m i)) 0 = (X.obj (f (m i))).metric.restrictOpen (W k (f (m i))) := by
      rw [hid' 0 h0mem ht0]
      simp only [zero_div, add_zero]
      rw [hX, DifferentialGeometry.scaleMetric_restrictOpen
        ((S (f (m i))).base.metric (t (f (m i)))) (W k (f (m i))) (hR (f (m i)))]
    have hQ1 : ({ base.metric := h k (f (m i)) } : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := W k (f (m i)))
        (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 hL)).scalar 0 ⟨_, hyW i⟩ = 1 := by
      change metricScalarAt (h k (f (m i)) 0) ⟨_, hyW i⟩ = 1
      rw [hh0, metricScalarAt_restrictOpen, hX, Geometry.Curvature.metricScalarAt_scaleMetric]
      change (R (f (m i)))⁻¹ * (S (f (m i))).scalar (t (f (m i))) _ = 1
      rw [hRdef, inv_mul_cancel₀ hRn.ne']
    have hbV : P.basepoint ∈ V k := hKV (by
      change riemannianEDistOf _ _ _ ≤ _
      rw [riemannianEDistOf_self]
      exact bot_le)
    have hcapW : riemannianBallOf (h k (f (m i)) 0) ⟨_, hyW i⟩ (modelRadius δ - 1) ⊆
        (E i) '' (E i).source := by
      rw [hh0]
      intro w hw
      have hamb := lt_of_le_of_lt (riemannianEDistOf_le_restrictOpen _ _ ⟨_, hyW i⟩ w) hw
      have hwT : (w : (X.obj (f (m i))).M) ∈ (F.partialDiffeomorph (m i)).target :=
        (hi₀ _ (hm i)).2.2.2 (le_trans hamb.le (ENNReal.ofReal_le_ofReal (sub_le_self _ zero_le_one)))
      have hzw := (F.partialDiffeomorph (m i)).toPartialEquiv.right_inv hwT
      have hmem : (F.partialDiffeomorph (m i))
          ((F.partialDiffeomorph (m i)).toPartialEquiv.symm w) ∈ W k (f (m i)) := by
        rw [hzw]
        exact w.2
      refine ⟨(F.partialDiffeomorph (m i)).toPartialEquiv.symm w,
        ⟨(F.partialDiffeomorph (m i)).toPartialEquiv.map_target hwT, hmem⟩, ?_⟩
      change (opensInclusion _ _).symm ((F.partialDiffeomorph (m i))
        ((F.partialDiffeomorph (m i)).toPartialEquiv.symm w)) = w
      rw [opensInclusion_symm_apply _ _ hmem]
      exact Subtype.ext hzw
    let Wit := windowedModelWitnessOfLimitComparison hL (h k (f (m i)))
      ⟨_, hyW i⟩ hQ1 (κ := κ) hδ hδ1
      (by change T ≤ _; rw [hk2]; linarith only [hTk]) P G hG hG0 hanc hbase (E i)
      (hKV.trans (hsrcE i))
      ((hEφ i ⟨_, hbV⟩).trans
        (Subtype.ext ((hφF k (m i) (hNk i) ⟨_, hbV⟩).trans (F.basepoint_map (m i))))) cmp hcapW
    have hregh : Ioo (0 - (δ * ({ base.metric := h k (f (m i)) } :
        SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := W k (f (m i)))
          (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 hL)).scalar 0 ⟨_, hyW i⟩)⁻¹) 0 ⊆
        (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 hL).regular := by
      rw [hQ1, mul_one]
      intro s hs
      have hsT : -T < s := by simpa only [zero_sub] using hs.1
      exact ⟨by rw [hk2]; linarith only [hTk, hsT], hs.2⟩
    obtain ⟨K, -⟩ := htr κ (W k (f (m i))) _ _ (hi₀ _ (hm i)).2.1 δ _ 0 Wit le_rfl hregh o
    exact scalar_derivative_bounds_of_local_canonicalWitness (S (f (m i))) (hS _) hRn hη
      (show (0 : ℝ) < ((k + 2 : ℕ) : ℝ) by positivity) (hRdef _) hηs (W k (f (m i))) (hyW i)
      (h k (f (m i))) hid' hL K
  obtain ⟨i₁, hi₁⟩ := eventually_atTop.1 (hcmp.mono fun i hi => hwit i hi)
  refine eventually_atTop.2 ⟨i₁ + i₀, fun i hi => ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l, i = l + i₀ :=
    ⟨i - i₀, (Nat.sub_add_cancel ((Nat.le_add_left i₀ i₁).trans hi)).symm⟩
  exact hi₁ l (Nat.le_of_add_le_add_right hi)

end Limit

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end AncientLimitCanonicalWitnessSource

section AncientPointedFlowLimitShiftedTransferSource

set_option autoImplicit false

noncomputable section
open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.RicciFlow.Surgery.Topology

section ShiftedConvergence

open TopologicalSpace DifferentialGeometry.CheegerGromovCompactness

universe w

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private local instance opensSigmaCompactShifted {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ThreeSpace Y] [SigmaCompactSpace Y] (U : Opens Y) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen Topology.Manifold.ThreeSpaceModel U.isOpen)

private theorem metricDerivNorm_localPullMetric_of_injective {M N : Type*} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ N] [T2Space N]
    (g g' g'' : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel N) {e : M → N} (he : IsLocalDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ∞ e)
    (hinj : Function.Injective e) (a : ℕ) (x : M) :
    metricDerivNorm a (localPullMetric g e he) (localPullMetric g' e he)
      (localPullMetric g'' e he) x = metricDerivNorm a g g' g'' (e x) := by
  have key : ∀ m : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel N, localPullMetric m e he =
      Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph m e he hinj := fun m =>
    SmoothRiemannianMetric.ext_inner fun y v w => by
      rw [localPullMetric_inner, Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph_inner]
  rw [key, key, key]
  exact Geometry.Metric.metricDerivNorm_pullbackMetricOfInjectiveLocalDiffeomorph g g' g'' e he
    hinj a x

theorem abs_derivWithin_scalar_le_of_local_flow_limit_of_shrinking_sliver
    {X : PointedRiemannianSeq.{w, 0, 0} Topology.Manifold.ThreeSpaceModel} {P : PointedRiemannianManifold.{w, 0, 0} Topology.Manifold.ThreeSpaceModel}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (W k n)} {f : ℕ → ℕ} (hf : StrictMono f)
    {V : ℕ → Opens P.M} (hVmono : Monotone V) (hVcover : ∀ x : P.M, ∃ k, x ∈ V k)
    {N : ℕ → ℕ} {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
    {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ∞ (φ k j hj)}
    {G : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P.M}
    (hG : IsSolutionOn ({ base.metric := G } : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M)
      ancientTimeInterval))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
        metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    (hsol : ∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ base.metric := h k n } :
      SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := W k n)
        (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg _)))))
    {E : ℕ → Set ℝ} {ζ : ℕ → ℝ} (hζ : Tendsto ζ atTop (𝓝 0))
    (hE : ∀ n, (E n \ Icc (-(ζ n)) 0).Finite) {q Ctime : ℝ}
    (hderiv : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Ioo (-((k + 2 : ℕ) : ℝ)) 0, s ∉ E n →
      ∀ z : W k n, q < metricScalarAt (h k n s) z →
        |derivWithin (fun v => metricScalarAt (h k n v) z) (Iic s) s| ≤
          Ctime * metricScalarAt (h k n s) z ^ 2) :
    ∀ t < 0, ∀ x : P.M, 4 * max q 1 < metricScalarAt (G t) x →
      |derivWithin (fun v => metricScalarAt (G v) x) (Iic t) t| ≤
        16 * max Ctime 0 * metricScalarAt (G t) x ^ 2 := by
  intro t ht x hxq
  set a := metricScalarAt (G t) x with ha_def
  set K := max Ctime 0 with hK_def
  have hK : 0 ≤ K := le_max_right _ _
  have hq1 : 1 ≤ max q 1 := le_max_right _ _
  have hqq : q ≤ max q 1 := le_max_left _ _
  have ha : 0 < a := by linarith
  obtain ⟨k₁, hk₁⟩ := hVcover x
  obtain ⟨l, hl⟩ := exists_nat_gt (-t)
  set k := max k₁ l with hk_def
  have hxk : x ∈ V k := hVmono (le_max_left _ _) hk₁
  have hlk : (l : ℝ) ≤ k := by exact_mod_cast le_max_right k₁ l
  have htk : -((k + 1 : ℕ) : ℝ) < t := by push_cast; linarith
  set δ := min (min (1 / (8 * (K + 1) * a)) ((t + ((k + 1 : ℕ) : ℝ)) / 2)) (-t / 2)
    with hδ_def
  have hδ1 : δ ≤ 1 / (8 * (K + 1) * a) := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ (t + ((k + 1 : ℕ) : ℝ)) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ -t / 2 := min_le_right _ _
  have hδ : 0 < δ := lt_min (lt_min (by positivity) (by linarith)) (by linarith)
  let J := Icc (t - δ) (t + δ)
  have hJwin : J ⊆ Icc (-((k + 1 : ℕ) : ℝ)) 0 :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hJreg : J ⊆ Ioo (-((k + 2 : ℕ) : ℝ)) 0 := fun s hs =>
    ⟨by push_cast at hδ2 ⊢; linarith [hs.1], by linarith [hs.2]⟩
  let _ : SigmaCompactSpace (V k) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen Topology.Manifold.ThreeSpaceModel (V k).isOpen)
  let xk : V k := ⟨x, hxk⟩
  let seq : ℕ → ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (V k) := fun i s =>
    if hi : N k ≤ ψ i then localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi)
    else (G s).restrictOpen (V k)
  let F : ℕ → ℝ → ℝ := fun i s => metricScalarAt (seq i s) xk
  have hlim : ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
      Tendsto (fun i => F i s) atTop (𝓝 (metricScalarAt (G s) x)) := by
    intro s hs
    have hcp : MetricCPConvergenceOn {xk} 2 (fun i => seq i s) ((G s).restrictOpen (V k))
        (P.metric.restrictOpen (V k)) := by
      intro η hη
      obtain ⟨j₀, hj₀⟩ := hconv k {xk} isCompact_singleton 2 η hη
      refine ⟨j₀, fun i hi => ?_⟩
      obtain ⟨hi', hb⟩ := hj₀ i hi
      change metricDerivNormSupOn {xk} 2 (if hi : N k ≤ ψ i then _ else _) _ _ < η
      rw [dite_eq_left hi']
      exact hb s hs
    have hu := (hcp.tendstoUniformlyOn_metricScalarAt isCompact_singleton).tendsto_at
      (mem_singleton xk)
    rwa [metricScalarAt_restrictOpen] at hu
  have hFeq : ∀ i (hi : N k ≤ ψ i) (s : ℝ),
      F i s = metricScalarAt (h k (f (ψ i)) s) (φ k (ψ i) hi xk) := by
    intro i hi s
    change metricScalarAt (if hi : N k ≤ ψ i then _ else _) xk = _
    rw [dite_eq_left hi, metricScalarAt_localPull]
  have hfψ : Tendsto (fun i => f (ψ i)) atTop atTop := (hf.comp hψ).tendsto_atTop
  have hta : Tendsto (fun i => F i t) atTop (𝓝 a) := hlim t ⟨htk.le, ht.le⟩
  have hev : ∀ᶠ i in atTop, ∃ hi : N k ≤ ψ i,
      IsSolutionOn ({ base.metric := h k (f (ψ i)) } : SolutionOn (I := Topology.Manifold.ThreeSpaceModel)
        (M := W k (f (ψ i))) (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0
          (neg_nonpos.mpr (Nat.cast_nonneg _)))) ∧
      (∀ s ∈ Ioo (-((k + 2 : ℕ) : ℝ)) 0, s ∉ E (f (ψ i)) → ∀ z : W k (f (ψ i)),
        q < metricScalarAt (h k (f (ψ i)) s) z →
          |derivWithin (fun v => metricScalarAt (h k (f (ψ i)) v) z) (Iic s) s| ≤
            Ctime * metricScalarAt (h k (f (ψ i)) s) z ^ 2) ∧
      a / 2 ≤ F i t ∧ F i t ≤ 2 * a ∧ ζ (f (ψ i)) < -(t + δ) := by
    filter_upwards [hψ.tendsto_atTop.eventually (eventually_ge_atTop (N k)),
      hfψ.eventually (hsol k), hfψ.eventually (hderiv k),
      hta.eventually (Icc_mem_nhds (by linarith : a / 2 < a) (by linarith : a < 2 * a)),
      hfψ.eventually (hζ.eventually (gt_mem_nhds (show (0 : ℝ) < -(t + δ) by linarith)))]
      with i hi hs hd hF hζi
    exact ⟨hi, hs, hd, hF.1, hF.2, hζi⟩
  have hlip_i : ∀ᶠ i in atTop, ∀ s ∈ J, ∀ s' ∈ J,
      |F i s - F i s'| ≤ K * (2 * (2 * a)) ^ 2 * |s - s'| := by
    filter_upwards [hev] with i ⟨hi, hs, hd, hlow, hup, hζi⟩
    have hFe := hFeq i hi
    set z := φ k (ψ i) hi xk
    have hfun : (fun v => F i v) = fun v => metricScalarAt (h k (f (ψ i)) v) z :=
      funext fun v => hFe v
    have hdiff : ∀ s ∈ J, DifferentiableAt ℝ (fun v => F i v) s := by
      intro s hsJ
      have h1 := hs.scalarTime (K := Ioo (-((k + 2 : ℕ) : ℝ)) 0) (t := s) (hJreg hsJ)
        Ioo_subset_Icc_self z
      rw [hfun]
      exact h1.differentiableAt (Ioo_mem_nhds (hJreg hsJ).1 (hJreg hsJ).2)
    have hder : ∀ s ∈ J, s ∉ E (f (ψ i)) \ Icc (-(ζ (f (ψ i)))) 0 → a / 2 / 2 < F i s →
        |deriv (fun v => F i v) s| ≤ K * F i s ^ 2 := by
      intro s hsJ hsE' hs2
      have hsE : s ∉ E (f (ψ i)) := fun hsE =>
        hsE' ⟨hsE, fun hsI => by linarith [hsI.1, (show s ∈ J from hsJ).2]⟩
      have hderiv' : deriv (fun v => F i v) s =
          derivWithin (fun v => metricScalarAt (h k (f (ψ i)) v) z) (Iic s) s := by
        have hd' := hdiff s hsJ
        rw [hfun] at hd' ⊢
        exact (hd'.derivWithin (uniqueDiffWithinAt_Iic s)).symm
      rw [hderiv', hFe s]
      rw [hFe s] at hs2
      exact (hd s (hJreg hsJ) hsE z (by linarith)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    have hlen : K * (t + δ - (t - δ)) ≤ 1 / (2 * (2 * a)) := by
      have h1 : K * (t + δ - (t - δ)) = 2 * K * δ := by ring
      rw [h1]
      have h2 : 2 * K * δ ≤ 2 * (K + 1) * (1 / (8 * (K + 1) * a)) :=
        mul_le_mul (by linarith) hδ1 hδ.le (by positivity)
      have h3 : 2 * (K + 1) * (1 / (8 * (K + 1) * a)) = 1 / (4 * a) := by
        field_simp
        ring
      have h4 : 1 / (2 * (2 * a)) = 1 / (4 * a) := by ring
      linarith
    exact Analysis.abs_sub_le_of_abs_deriv_le_mul_sq_of_finite (u := fun v => F i v) (A := a / 2)
      (B := 2 * a) (hE (f (ψ i))) (by positivity) (by linarith) hK hdiff hder
      ⟨by linarith, by linarith⟩ hlow hup hlen
  have hlip : ∀ s ∈ J, ∀ s' ∈ J, |metricScalarAt (G s) x - metricScalarAt (G s') x| ≤
      K * (2 * (2 * a)) ^ 2 * |s - s'| := by
    intro s hs s' hs'
    have ht1 := ((hlim s (hJwin hs)).sub (hlim s' (hJwin hs'))).abs
    exact le_of_tendsto ht1 (hlip_i.mono fun i hi => hi s hs s' hs')
  have hLip : LipschitzOnWith (Real.toNNReal (K * (2 * (2 * a)) ^ 2))
      (fun v => metricScalarAt (G v) x) J := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    exact hlip s hs s' hs'
  have hnorm := norm_deriv_le_of_lipschitzOn
    (Icc_mem_nhds (show t - δ < t by linarith) (show t < t + δ by linarith)) hLip
  have hdiffG : DifferentiableAt ℝ (fun v => metricScalarAt (G v) x) t := by
    have h := hG.scalarTime (K := Iio 0) (t := t) ht (fun s hs => by
      rw [ancientTimeInterval_carrier]
      exact mem_Iic.mpr hs.le) x
    exact h.differentiableAt (Iio_mem_nhds ht)
  rw [hdiffG.derivWithin (uniqueDiffWithinAt_Iic t)]
  rw [Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity)] at hnorm
  exact hnorm.trans (le_of_eq (by ring))

theorem _root_.DifferentialGeometry.CheegerGromovCompactness.tendsto_metricDerivNormSupOn_localPull_shifted_of_time_lipschitz
    {X : PointedRiemannianSeq.{w, 0, 0} Topology.Manifold.ThreeSpaceModel} {P : PointedRiemannianManifold.{w, 0, 0} Topology.Manifold.ThreeSpaceModel}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (W k n)} {f : ℕ → ℕ} (hf : StrictMono f)
    (F : PointedRiemannianConvergenceMaps X P f) (Cd : MetricConvergenceData F)
    (hcan : ∀ n, Cd.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (hPc : MetricComplete P) {V : ℕ → Opens P.M}
    (hV : ∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2))
    {N : ℕ → ℕ} {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
    {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ∞ (φ k j hj)}
    (hφF : ∀ k j (hj : N k ≤ j) (z : V k),
      ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z)
    {G : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P.M} (hG0 : G 0 = P.metric) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
        metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    (hLip : ∀ k p : ℕ, ∃ L : ℝ, ∀ᶠ n in atTop, ∀ σ ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
      ∀ σ' ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
        ∀ z : W k n, (z : (X.obj n).M) ∈
            riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 2 : ℕ) : ℝ) →
          ∀ a : ℕ, a ≤ p → metricDerivNorm a (h k n σ) (h k n σ') (h k n 0) z ≤ L * |σ - σ'|)
    {s : ℝ} (hs : s ≤ 0) {σ : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝 s)) (hσs : ∀ n, σ n ≤ s)
    (k : ℕ) (hk : -((k : ℕ) : ℝ) ≤ s) (K : Set (V k)) (hK : IsCompact K) (p : ℕ) {η : ℝ}
    (hη : 0 < η) :
    ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i,
      σ (f (ψ i)) ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0 ∧
      metricDerivNormSupOn K p
        (localPullMetric (h k (f (ψ i)) (σ (f (ψ i)))) (φ k (ψ i) hi) (hφ k (ψ i) hi))
        ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η := by
  obtain ⟨L, hL⟩ := hLip k p
  set L' := max L 0 with hL'_def
  have hL'0 : 0 ≤ L' := le_max_right _ _
  set D := metricCovariantDerivativeComparisonConstant (E := ThreeSpace) 2 p with hD_def
  have hD0 : 0 ≤ D := metric_covariant_derivative_comparison_constant_nonneg (E := ThreeSpace) 2 p
  set Λ := Real.sqrt ((1 + 1) ^ (2 + p)) * (1 + 1 * D * ((p : ℝ) + 1)) with hΛ_def
  have hΛ0 : 0 ≤ Λ := by positivity
  have hsk : s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0 := ⟨by push_cast at hk ⊢; linarith, hs⟩
  have h0k : (0 : ℝ) ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0 := ⟨neg_nonpos.mpr (Nat.cast_nonneg _), le_rfl⟩
  let _ : LocallyCompactSpace (V k) := ChartedSpace.locallyCompactSpace ThreeSpace (V k)
  obtain ⟨u, hu, hKu, hcl⟩ := exists_isOpen_superset_and_isCompact_closure hK
  have hconv0 := Geometry.Neck.metricCInfConvergenceOnCompacts_localPull_of_local_flow_limit hconv k h0k
  rw [hG0] at hconv0
  have hswap := Geometry.Neck.eventually_metricDerivNorm_swap_le hconv0 hcl p
    (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨j₁, hj₁⟩ := Geometry.Neck.metricCInfConvergenceOnCompacts_localPull_of_local_flow_limit hconv k hsk
    K hK p (η / 2) (by positivity)
  have href : ∀ i, (Cd.domain i).referenceMetric = (Cd.domain i).limitMetric := by
    intro i
    rw [hcan i]
    rfl
  have hkr : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / 2 := by positivity
  have himage := F.eventually_image_closed_ball_subset Cd href hPc P.basepoint hkr
    (show (1 : ℝ) < 3 / 2 by norm_num)
  have hfψ : Tendsto (fun i => f (ψ i)) atTop atTop := (hf.comp hψ).tendsto_atTop
  set δ' := min 1 (η / (2 * (Λ * L' + 1))) with hδ'_def
  have hδ' : 0 < δ' := lt_min one_pos (by positivity)
  have hσlim := Metric.tendsto_nhds.mp (hσ.comp hfψ) δ' hδ'
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp
    ((hψ.tendsto_atTop.eventually (eventually_ge_atTop (N k))).and
      ((hψ.tendsto_atTop.eventually himage).and ((hfψ.eventually hL).and
        (hswap.and ((eventually_ge_atTop j₁).and hσlim)))))
  refine ⟨j₀, fun i hij => ?_⟩
  obtain ⟨hi, ⟨hsrc, himg⟩, hLi, hsw, hij₁, hσi⟩ := hj₀ i hij
  have hσd : |σ (f (ψ i)) - s| < δ' := by
    have h1 := hσi
    rwa [Function.comp_apply, Real.dist_eq] at h1
  have hσI : σ (f (ψ i)) ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0 := by
    have h1 := (abs_lt.mp (hσd.trans_le (min_le_left _ _))).1
    exact ⟨by push_cast at hk ⊢; linarith, (hσs _).trans hs⟩
  refine ⟨hi, hσI, ?_⟩
  have hmemV : ∀ y : V k,
      (y : P.M) ∈ riemannianClosedBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2) := by
    intro y
    have hy : (y : P.M) ∈ (V k : Set P.M) := y.2
    rw [hV] at hy
    exact (show riemannianEDistOf P.metric P.basepoint y < _ from hy).le
  have hinj : Function.Injective (φ k (ψ i) hi) := by
    intro z z' hzz
    have h1 : F.map (ψ i) z = F.map (ψ i) z' := by
      rw [← hφF k (ψ i) hi z, ← hφF k (ψ i) hi z', hzz]
    exact Subtype.ext ((F.partialDiffeomorph (ψ i)).injOn (hsrc (hmemV z)) (hsrc (hmemV z')) h1)
  have hball : ∀ y : V k, ((φ k (ψ i) hi y : W k (f (ψ i))) : (X.obj (f (ψ i))).M) ∈
      riemannianClosedBallOf (X.obj (f (ψ i))).metric (X.obj (f (ψ i))).basepoint
        ((k + 2 : ℕ) : ℝ) := by
    intro y
    rw [hφF]
    have h1 := himg ⟨y, hmemV y, rfl⟩
    have hb : F.map (ψ i) P.basepoint = (X.obj (f (ψ i))).basepoint := F.basepoint_map (ψ i)
    rw [hb] at h1
    exact riemannianClosedBallOf_mono _ _ (by push_cast; linarith) h1
  have hZ : ∀ x ∈ u, ∀ q : ℕ, q ≤ p → metricDerivNorm q (P.metric.restrictOpen (V k))
      (localPullMetric (h k (f (ψ i)) 0) (φ k (ψ i) hi) (hφ k (ψ i) hi))
      (localPullMetric (h k (f (ψ i)) 0) (φ k (ψ i) hi) (hφ k (ψ i) hi)) x ≤ 1 / 2 := by
    intro x hx q hq
    have h1 := hsw x (subset_closure hx) q hq
    simpa only [dite_eq_left hi] using h1
  have hS2 : metricDerivNormSupOn K p
      (localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi))
      ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η / 2 := by
    have h1 := hj₁ i hij₁
    simpa only [dite_eq_left hi] using h1
  set σi := σ (f (ψ i)) with hσi_def
  set A := localPullMetric (h k (f (ψ i)) σi) (φ k (ψ i) hi) (hφ k (ψ i) hi) with hA_def
  set B := localPullMetric (h k (f (ψ i)) s) (φ k (ψ i) hi) (hφ k (ψ i) hi) with hB_def
  set Z := localPullMetric (h k (f (ψ i)) 0) (φ k (ψ i) hi) (hφ k (ψ i) hi) with hZ_def
  set g₁ := P.metric.restrictOpen (V k) with hg₁_def
  have hequiv : ∀ x ∈ u, ∀ v : TangentSpace Topology.Manifold.ThreeSpaceModel x,
      (1 + 1 : ℝ)⁻¹ * Z.inner x v v ≤ g₁.inner x v v ∧
        g₁.inner x v v ≤ (1 + 1) * Z.inner x v v := by
    intro x hx v
    have hb := Geometry.Metric.inner_bounds_of_metricDerivNorm_le Z g₁ x
      (hZ x hx 0 (Nat.zero_le _)) v
    have hnn : 0 ≤ Z.inner x v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (Z.pos x v hv).le
    norm_num
    constructor <;> linarith [hb.1, hb.2]
  have hcov : ∀ x ∈ u, ∀ q : ℕ, 1 ≤ q → q ≤ p → metricCovDerivNorm q g₁ Z x ≤ 1 := by
    intro x hx q hq1 hqp
    obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq1
    rw [← metricDerivNorm_succ_self_reference]
    linarith [hZ x hx _ hqp]
  have hlipK : ∀ r : ℕ, r ≤ p → metricDerivNormSupOn K r A B Z ≤ L' * |σi - s| := by
    intro r hr
    refine metricDerivNormSupOn_le_of_forall K r _ _ _ _ (by positivity) fun a ha x _ => ?_
    rw [metricDerivNorm_localPullMetric_of_injective _ _ _ _ hinj]
    exact (hLi σi hσI s hsk _ (hball x) a (ha.trans hr)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hswapK := metricDerivNormSupOn_le_of_reference_swap_of_covDerivNorm hK hu hKu A B g₁ Z p
    zero_le_one le_rfl (by positivity : 0 ≤ L' * |σi - s|) hequiv hcov hlipK
  have hS2nn : 0 ≤ metricDerivNormSupOn K p B ((G s).restrictOpen (V k)) g₁ :=
    Real.sSup_nonneg fun r ⟨a, _, x, _, hr⟩ => hr ▸ Real.sqrt_nonneg _
  have hsmall : Λ * (L' * |σi - s|) < η / 2 := by
    have hlt : |σi - s| < η / (2 * (Λ * L' + 1)) := hσd.trans_le (min_le_right _ _)
    have hpos : 0 < 2 * (Λ * L' + 1) := by positivity
    rw [lt_div_iff₀ hpos] at hlt
    have h1 := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one : Λ * L' ≤ Λ * L' + 1) (abs_nonneg (σi - s))
    nlinarith
  refine lt_of_le_of_lt (metricDerivNormSupOn_le_of_forall K p _ _ _
    (Λ * (L' * |σi - s|) + metricDerivNormSupOn K p B ((G s).restrictOpen (V k)) g₁)
    (by positivity) fun a ha x hx => ?_) (by linarith)
  exact (metricDerivNorm_triangle a A B _ g₁ x).trans (add_le_add
    ((derivNorm_le_sup hK ha A B g₁ hx).trans hswapK) (derivNorm_le_sup hK ha B _ g₁ hx))

theorem _root_.DifferentialGeometry.CheegerGromovCompactness.neck_alternatives_of_local_flow_limit_at_shifted_times {alpha : ℝ} (halpha : 0 < alpha)
    (hsmall : 2 * alpha < 1 / 11)
    {X : PointedRiemannianSeq.{w, 0, 0} Topology.Manifold.ThreeSpaceModel} {P : PointedRiemannianManifold.{w, 0, 0} Topology.Manifold.ThreeSpaceModel}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (W k n)} {f : ℕ → ℕ} (hf : StrictMono f)
    (F : PointedRiemannianConvergenceMaps X P f) (Cd : MetricConvergenceData F)
    (hcan : ∀ n, Cd.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (hPc : MetricComplete P) (hconn : ConnectedSpace P.M) {V : ℕ → Opens P.M}
    (hV : ∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2))
    {N : ℕ → ℕ} (hVF : ∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j)
    {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
    {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ∞ (φ k j hj)}
    (hφF : ∀ k j (hj : N k ≤ j) (z : V k),
      ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z)
    {G : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P.M} {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    {σ : ℝ → ℕ → ℝ}
    (hconvσ : ∀ s ≤ 0, ∀ k : ℕ, -((k : ℕ) : ℝ) ≤ s → ∀ (K : Set (V k)), IsCompact K →
      ∀ p : ℕ, ∀ η : ℝ, 0 < η → ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i,
        σ s (f (ψ i)) ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0 ∧
        metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) (σ s (f (ψ i)))) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    (hcomplete : ∀ t ≤ 0, RiemannianMetricComplete (G t)) {E : ℕ → Set ℝ}
    (hσE : ∀ s ≤ 0, ∀ᶠ n in atTop, σ s n ∉ E n) {q C2 : ℝ} (hC2 : 1 ≤ C2)
    (hW : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, s ∉ E n → ∀ z : W k n,
      (z : (X.obj n).M) ∈
        riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 1 : ℕ) : ℝ) →
      q < metricScalarAt (h k n s) z →
      Nonempty (Geometry.Neck.SpatialNeck (h k n s) (Geometry.Neck.neckModelTolerance alpha) z) ∨
        (∃ w : W k n, Nonempty (Geometry.Neck.SpatialNeck (h k n s) (Geometry.Neck.neckModelTolerance alpha) w) ∧
          metricScalarAt (h k n s) z ≤ C2 * metricScalarAt (h k n s) w ∧
          metricScalarAt (h k n s) w ≤ C2 * metricScalarAt (h k n s) z ∧
          riemannianEDistOf (h k n s) z w <
            ENNReal.ofReal (C2 / Real.sqrt (metricScalarAt (h k n s) z))) ∨
        ∀ y ∈ connectedComponent z, metricScalarAt (h k n s) y ≤ C2 * metricScalarAt (h k n s) z) :
    ∀ s ≤ 0, ∀ x : P.M, 4 * max q 1 < metricScalarAt (G s) x →
      Nonempty (Geometry.Neck.SpatialNeck (G s) (2 * alpha) x) ∨
      (∃ w : P.M, Nonempty (Geometry.Neck.SpatialNeck (G s) (2 * alpha) w) ∧
        metricScalarAt (G s) x ≤ 4 * max C2 1 * metricScalarAt (G s) w) ∨
      ∀ y : P.M, metricScalarAt (G s) y ≤ 4 * max C2 1 * metricScalarAt (G s) x := by
  intro s hs x hxq
  set a := metricScalarAt (G s) x with ha_def
  set C2' := max C2 1 with hC2'_def
  have hC2' : 1 ≤ C2' := le_max_right _ _
  have hC2le : C2 ≤ C2' := le_max_left _ _
  have ha : 0 < a := by linarith only [hxq, le_max_right q 1]
  have hqa : q < a / 4 := by linarith only [hxq, le_max_left q 1]
  obtain ⟨hVmono, hVcover⟩ := Geometry.Metric.monotone_and_cover_of_riemannianBallOf_eq hconn hV
  have hgs := hcomplete s hs
  obtain ⟨R, δ, ε, hR, hδ, hε, hεa, hcore⟩ :=
    Geometry.Neck.exists_neck_alternatives_transfer_constants.{w} halpha hsmall hC2 ha
  have hcpt2R : IsCompact (riemannianClosedBallOf (G s) x (2 * R)) :=
    RiemannianMetricComplete.closedEBall_isCompact hgs x (2 * R)
  obtain ⟨k₁, hk₁⟩ := hcpt2R.elim_directed_cover (fun k => (V k : Set P.M))
    (fun k => (V k).isOpen) (fun z _ => mem_iUnion.mpr (hVcover z)) hVmono.directed_le
  obtain ⟨k₂, hk₂⟩ := exists_nat_ge (-s)
  set k₀ := max k₁ k₂ with hk₀_def
  have hball_k : ∀ k, k₀ ≤ k → riemannianClosedBallOf (G s) x (2 * R) ⊆ V k :=
    fun k hk => hk₁.trans (hVmono ((le_max_left _ _).trans hk))
  have hxself : x ∈ riemannianClosedBallOf (G s) x (2 * R) := by
    change riemannianEDistOf (G s) x x ≤ _
    rw [riemannianEDistOf_self]
    exact zero_le
  have hxmem : ∀ k, k₀ ≤ k → x ∈ V k := fun k hk => hball_k k hk hxself
  have hs_k : ∀ k, k₀ ≤ k → -((k : ℕ) : ℝ) ≤ s := by
    intro k hk
    have : (k₂ : ℝ) ≤ k := by exact_mod_cast (le_max_right k₁ k₂).trans hk
    linarith only [hk₂, this]
  have hfψ : Tendsto (fun i => f (ψ i)) atTop atTop := (hf.comp hψ).tendsto_atTop
  let seq : ∀ k, ℕ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (V k) := fun k i =>
    if hi : N k ≤ ψ i then
      localPullMetric (h k (f (ψ i)) (σ s (f (ψ i)))) (φ k (ψ i) hi) (hφ k (ψ i) hi)
    else (G s).restrictOpen (V k)
  have hseq_eq : ∀ k i (hi : N k ≤ ψ i),
      seq k i = localPullMetric (h k (f (ψ i)) (σ s (f (ψ i)))) (φ k (ψ i) hi) (hφ k (ψ i) hi) :=
    fun k i hi => dite_eq_left hi
  have hconvk : ∀ k, k₀ ≤ k → MetricCInfConvergenceOnCompacts (seq k)
      ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) := by
    intro k hk K hK p η hη
    obtain ⟨j₀, hj₀⟩ := hconvσ s hs k (hs_k k hk) K hK p η hη
    refine ⟨j₀, fun i hi => ?_⟩
    obtain ⟨hi', -, hb⟩ := hj₀ i hi
    exact (hseq_eq k i hi').symm ▸ hb
  have hσI : ∀ k, k₀ ≤ k → ∀ᶠ i in atTop, σ s (f (ψ i)) ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0 := by
    intro k hk
    obtain ⟨j₀, hj₀⟩ := hconvσ s hs k (hs_k k hk) ∅ isCompact_empty 0 1 one_pos
    exact eventually_atTop.mpr ⟨j₀, fun i hi => (hj₀ i hi).choose_spec.1⟩
  have hlimpt : ∀ k (hk : k₀ ≤ k) (y : V k), Tendsto (fun i => metricScalarAt (seq k i) y)
      atTop (𝓝 (metricScalarAt (G s) y)) := by
    intro k hk y
    have hu := ((hconvk k hk {y} isCompact_singleton 2).tendstoUniformlyOn_metricScalarAt
      isCompact_singleton).tendsto_at (mem_singleton y)
    rwa [metricScalarAt_restrictOpen] at hu
  have hinj : ∀ k j (hj : N k ≤ j), Function.Injective (φ k j hj) := by
    intro k j hj z z' hzz
    have h1 : F.map j z = F.map j z' :=
      (hφF k j hj z).symm.trans ((congrArg Subtype.val hzz).trans (hφF k j hj z'))
    exact Subtype.ext ((F.partialDiffeomorph j).injOn (hVF k j hj z.2) (hVF k j hj z'.2) h1)
  have href : ∀ i, (Cd.domain i).referenceMetric = (Cd.domain i).limitMetric := by
    intro i
    rw [hcan i]
    rfl
  let WholeType : ∀ k, V k → ℕ → Prop := fun k xk i => ∃ hi : N k ≤ ψ i,
    ∀ y ∈ connectedComponent xk, metricScalarAt (h k (f (ψ i)) (σ s (f (ψ i)))) (φ k (ψ i) hi y) ≤
      C2' * metricScalarAt (h k (f (ψ i)) (σ s (f (ψ i)))) (φ k (ψ i) hi xk)
  by_cases hwhole : ∀ k (hk : k₀ ≤ k), ∀ᶠ i in atTop, WholeType k ⟨x, hxmem k hk⟩ i
  · refine Or.inr (Or.inr fun y => ?_)
    let _ : PathConnectedSpace P.M := by
      let _ : LocallyPathConnectedSpace P.M :=
        ChartedSpace.locallyPathConnectedSpace ThreeSpace P.M
      exact pathConnectedSpace_iff_connectedSpace.mpr hconn
    obtain ⟨k, hk, hxk, hyk, hcomp⟩ :=
      DifferentialGeometry.Topology.exists_mem_connectedComponent_of_monotone_cover hVmono hVcover x y k₀
    have hle : metricScalarAt (G s) y ≤ C2' * a := by
      refine le_of_tendsto_of_tendsto (hlimpt k hk ⟨y, hyk⟩)
        ((hlimpt k hk ⟨x, hxk⟩).const_mul C2') ?_
      filter_upwards [hwhole k hk] with i ⟨hi, hbound⟩
      rw [hseq_eq k i hi, metricScalarAt_localPull, metricScalarAt_localPull]
      exact hbound ⟨y, hyk⟩ hcomp
    have h4 : C2' * a ≤ 4 * C2' * a :=
      mul_le_mul_of_nonneg_right (by linarith only [hC2']) ha.le
    exact hle.trans h4
  push Not at hwhole
  obtain ⟨k, hk, hfreq⟩ := hwhole
  set xk : V k := ⟨x, hxmem k hk⟩ with hxk_def
  let Kbig : Set (V k) := Subtype.val ⁻¹' riemannianClosedBallOf (G s) x (2 * R)
  have hKbig : IsCompact Kbig := by
    rw [Subtype.isCompact_iff]
    have himg : Subtype.val '' Kbig = riemannianClosedBallOf (G s) x (2 * R) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hz
        exact ⟨⟨z, hball_k k hk hz⟩, hz, rfl⟩
    rw [himg]
    exact hcpt2R
  have hunif := (hconvk k hk Kbig hKbig 2).tendstoUniformlyOn_metricScalarAt hKbig
  have hquad := (hconvk k hk Kbig hKbig 0).eventually_quadratic_bounds hKbig
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hjet := Geometry.Neck.eventually_metricDerivNorm_swap_le (hconvk k hk) hKbig ⌈(2 * alpha)⁻¹⌉₊ hδ
  have hkr : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / 2 := by positivity
  have himage := F.eventually_image_closed_ball_subset Cd href hPc P.basepoint hkr
    (show (1 : ℝ) < 3 / 2 by norm_num)
  have hxball : x ∈ riemannianClosedBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2) := by
    have hx' : x ∈ (V k : Set P.M) := xk.2
    rw [hV] at hx'
    exact (show riemannianEDistOf P.metric P.basepoint x < _ from hx').le
  obtain ⟨i, hnot, hi, ⟨hWi, hsE⟩, hσIi, himg, hsc, hq2, hj⟩ := (hfreq.and_eventually
    ((hψ.tendsto_atTop.eventually (eventually_ge_atTop (N k))).and
      ((hfψ.eventually ((hW k).and (hσE s hs))).and ((hσI k hk).and
        ((hψ.tendsto_atTop.eventually himage).and
          ((Metric.tendstoUniformlyOn_iff.mp hunif ε hε).and (hquad.and hjet))))))).exists
  have hseq := hseq_eq k i hi
  have hzball : ((φ k (ψ i) hi xk : W k (f (ψ i))) : (X.obj (f (ψ i))).M) ∈
      riemannianClosedBallOf (X.obj (f (ψ i))).metric (X.obj (f (ψ i))).basepoint
        ((k + 1 : ℕ) : ℝ) := by
    have h1 := himg.2 ⟨x, hxball, rfl⟩
    have hb : F.map (ψ i) P.basepoint = (X.obj (f (ψ i))).basepoint := F.basepoint_map (ψ i)
    exact (hφF k (ψ i) hi xk).symm ▸
      riemannianClosedBallOf_mono _ _ (by linarith only [hkr]) (hb ▸ h1)
  have hzpos : a / 2 < metricScalarAt (h k (f (ψ i)) (σ s (f (ψ i)))) (φ k (ψ i) hi xk) := by
    have h1 := hsc xk hxself
    rw [Real.dist_eq, hseq, metricScalarAt_localPull, metricScalarAt_restrictOpen] at h1
    have h2 := (abs_lt.mp h1).2
    have h3 : metricScalarAt (G s) x = a := rfl
    linarith only [h2, h3, hεa, ha]
  have hzq : q < metricScalarAt (h k (f (ψ i)) (σ s (f (ψ i)))) (φ k (ψ i) hi xk) := by linarith only [hqa, hzpos, ha]
  have halt := hWi (σ s (f (ψ i))) hσIi hsE _ hzball hzq
  have hcases := hcore (G s) hgs (V k) (h k (f (ψ i)) (σ s (f (ψ i)))) (φ k (ψ i) hi)
    (hφ k (ψ i) hi)
    (hinj k (ψ i) hi) xk rfl (hball_k k hk)
    (fun y hy v => by
      have h1 := ((hq2 y hy v).1)
      rw [hseq] at h1
      linarith only [h1])
    (fun y hy r hr => hseq ▸ hj y hy r hr)
    (fun y hy => by
      have h1 := hsc y hy
      rw [Real.dist_eq, hseq] at h1
      exact h1)
    halt
  rcases hcases with h1 | h2 | hdomb
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · refine absurd ⟨hi, fun y hy => ?_⟩ hnot
    have hy' : φ k (ψ i) hi y ∈ connectedComponent (φ k (ψ i) hi xk) :=
      ((isPreconnected_connectedComponent.image _
        (hφ k (ψ i) hi).contMDiff.continuous.continuousOn).subset_connectedComponent
          ⟨xk, mem_connectedComponent, rfl⟩) ⟨y, hy, rfl⟩
    have hz0 : 0 ≤ metricScalarAt (h k (f (ψ i)) (σ s (f (ψ i)))) (φ k (ψ i) hi xk) :=
      ((half_pos ha).trans hzpos).le
    exact (hdomb _ hy').trans (mul_le_mul_of_nonneg_right hC2le hz0)

theorem exists_scalar_bound_of_ancient_pointed_flow_limit_of_approximants_of_time_lipschitz :
    ∃ epsW : ℝ, 0 < epsW ∧ ∀ {X : PointedRiemannianSeq.{w, 0, 0} Topology.Manifold.ThreeSpaceModel}
      {P : PointedRiemannianManifold.{w, 0, 0} Topology.Manifold.ThreeSpaceModel} {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
      {h : ∀ k n, ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (W k n)} {f : ℕ → ℕ}, StrictMono f →
      ∀ (F : PointedRiemannianConvergenceMaps X P f) (Cd : MetricConvergenceData F),
      (∀ n, Cd.domain n = CanonicalMetricCompactness.canonicalSourceData F n) →
      MetricComplete P → ConnectedSpace P.M → ∀ {V : ℕ → Opens P.M},
      (∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2)) →
      ∀ {N : ℕ → ℕ}, (∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j) →
      ∀ {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
        {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ∞ (φ k j hj)},
      (∀ k j (hj : N k ≤ j) (z : V k),
        ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z) →
      ∀ {G : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P.M}, G 0 = P.metric →
      IsSolutionOn ({ base.metric := G } : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M)
        (RealTimeInterval.infiniteClosed 0 0 le_rfl)) →
      ∀ {ψ : ℕ → ℕ}, StrictMono ψ →
      (∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
        ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
          metricDerivNormSupOn K p
            (localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi))
            ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η) →
      (∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ base.metric := h k n } :
        SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := W k n)
          (RealTimeInterval.closed (-((k + 2 : ℕ) : ℝ)) 0
            (neg_nonpos.mpr (Nat.cast_nonneg _))))) →
      ∀ {Q : ℕ → ℝ}, Tendsto Q atTop atTop → ∀ {Phi : ℝ → ℝ}, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
      (∀ k : ℕ, ∀ᶠ n in atTop, ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ x : W k n,
        curvatureOperatorLowerBoundAt (h k n t) x (metricAlgebraicCurvatureTensorAt (h k n t) x)
          (DifferentialGeometry.Analysis.rescalePinchingFunction (Q n) Phi (metricScalarAt (h k n t) x))) →
      (∀ k p : ℕ, ∃ L : ℝ, ∀ᶠ n in atTop, ∀ σ ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
        ∀ σ' ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
          ∀ z : W k n, (z : (X.obj n).M) ∈
              riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 2 : ℕ) : ℝ) →
            ∀ a : ℕ, a ≤ p → metricDerivNorm a (h k n σ) (h k n σ') (h k n 0) z ≤ L * |σ - σ'|) →
      ∀ {E : ℕ → Set ℝ} {ζ : ℕ → ℝ}, Tendsto ζ atTop (𝓝 0) →
      (∀ n, (E n \ Icc (-(ζ n)) 0).Finite) →
      ∀ {eps qW C2 qD Ctime : ℝ}, 0 < eps → eps ≤ epsW → 1 ≤ C2 →
      (∀ k : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, s ∉ E n → ∀ z : W k n,
        (z : (X.obj n).M) ∈
          riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 1 : ℕ) : ℝ) →
        qW < metricScalarAt (h k n s) z →
        Nonempty (Geometry.Neck.SpatialNeck (h k n s) eps z) ∨
          (∃ w : W k n, Nonempty (Geometry.Neck.SpatialNeck (h k n s) eps w) ∧
            metricScalarAt (h k n s) z ≤ C2 * metricScalarAt (h k n s) w ∧
            metricScalarAt (h k n s) w ≤ C2 * metricScalarAt (h k n s) z ∧
            riemannianEDistOf (h k n s) z w <
              ENNReal.ofReal (C2 / Real.sqrt (metricScalarAt (h k n s) z))) ∨
          ∀ y ∈ connectedComponent z,
            metricScalarAt (h k n s) y ≤ C2 * metricScalarAt (h k n s) z) →
      (∀ k : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Ioo (-((k + 2 : ℕ) : ℝ)) 0, s ∉ E n → ∀ z : W k n,
        qD < metricScalarAt (h k n s) z →
          |derivWithin (fun v => metricScalarAt (h k n v) z) (Iic s) s| ≤
            Ctime * metricScalarAt (h k n s) z ^ 2) →
      ∃ C : ℝ, ∀ t ≤ 0, ∀ x : P.M, metricScalarAt (G t) x ≤ C := by
  obtain ⟨η₀, hη₀, hslice⟩ :=
    Geometry.Neck.exists_scalar_bound_of_curvatureOperator_nonnegative_of_neck_alternatives.{w}
  set alpha := min (η₀ / 2) (1 / 44) with halpha_def
  have halpha : 0 < alpha := lt_min (by positivity) (by norm_num)
  have h2α : 2 * alpha ≤ η₀ := by
    have := min_le_left (η₀ / 2) (1 / 44 : ℝ)
    linarith
  have hsmall : 2 * alpha < 1 / 11 := by
    have := min_le_right (η₀ / 2) (1 / 44 : ℝ)
    linarith
  have hnmt : Geometry.Neck.neckModelTolerance alpha < 1 / 11 :=
    (Geometry.Neck.neckModelTolerance_le alpha).trans_lt (by linarith)
  refine ⟨Geometry.Neck.neckModelTolerance alpha, Geometry.Neck.neckModelTolerance_pos halpha, ?_⟩
  intro X P W h f hf F Cd hcan hPc hconn V hV N hVF φ hφ hφF G hG0 hGsol ψ hψ hconv hsol Q hQ
    Phi hPhi hpinch hLip E ζ hζ hE eps qW C2 qD Ctime heps hle hC2 hW hderiv
  obtain ⟨hcone, hcomplete⟩ :=
    ancient_pointed_flow_limit_curvatureOperator_nonnegative_and_complete hf hPc hconn hV hG0
      hGsol hψ hconv hQ hPhi hpinch
  obtain ⟨hVmono, hVcover⟩ := Geometry.Metric.monotone_and_cover_of_riemannianBallOf_eq hconn hV
  have hW' : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, s ∉ E n →
      ∀ z : W k n, (z : (X.obj n).M) ∈
        riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 1 : ℕ) : ℝ) →
      qW < metricScalarAt (h k n s) z →
      Nonempty (Geometry.Neck.SpatialNeck (h k n s) (Geometry.Neck.neckModelTolerance alpha) z) ∨
        (∃ w : W k n, Nonempty (Geometry.Neck.SpatialNeck (h k n s) (Geometry.Neck.neckModelTolerance alpha) w) ∧
          metricScalarAt (h k n s) z ≤ C2 * metricScalarAt (h k n s) w ∧
          metricScalarAt (h k n s) w ≤ C2 * metricScalarAt (h k n s) z ∧
          riemannianEDistOf (h k n s) z w <
            ENNReal.ofReal (C2 / Real.sqrt (metricScalarAt (h k n s) z))) ∨
        ∀ y ∈ connectedComponent z,
          metricScalarAt (h k n s) y ≤ C2 * metricScalarAt (h k n s) z := by
    intro k
    filter_upwards [hW k] with n hn s hs hsE z hz hq
    rcases hn s hs hsE z hz hq with hnk | ⟨w, hnk, h1⟩ | h3
    · obtain ⟨nk⟩ := hnk
      exact Or.inl ⟨nk.mono hle hnmt⟩
    · obtain ⟨nk⟩ := hnk
      exact Or.inr (Or.inl ⟨w, ⟨nk.mono hle hnmt⟩, h1⟩)
    · exact Or.inr (Or.inr h3)
  have hsel : ∀ s : ℝ, ∃ σ : ℕ → ℝ, s ≤ 0 →
      Tendsto σ atTop (𝓝 s) ∧ ∀ n, σ n ≤ s ∧ σ n ∉ E n := fun s =>
    if hs : s ≤ 0 then (exists_tendsto_forall_notMem_of_finite_diff_Icc hζ hE hs).imp
      fun _ hσ _ => hσ
    else ⟨0, fun h => absurd h hs⟩
  choose σ hσ using hsel
  have hσE : ∀ s ≤ 0, ∀ᶠ n in atTop, σ s n ∉ E n := fun s hs =>
    Eventually.of_forall fun n => ((hσ s hs).2 n).2
  have hconvσ : ∀ s ≤ 0, ∀ k : ℕ, -((k : ℕ) : ℝ) ≤ s → ∀ (K : Set (V k)), IsCompact K →
      ∀ p : ℕ, ∀ η : ℝ, 0 < η → ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i,
        σ s (f (ψ i)) ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0 ∧
        metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) (σ s (f (ψ i)))) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η :=
    fun s hs k hk K hK p η hη =>
      tendsto_metricDerivNormSupOn_localPull_shifted_of_time_lipschitz hf F Cd hcan hPc hV hφF
        hG0 hψ hconv hLip hs (hσ s hs).1 (fun n => ((hσ s hs).2 n).1) k hk K hK p hη
  have halt := neck_alternatives_of_local_flow_limit_at_shifted_times halpha hsmall hf F Cd hcan
    hPc hconn hV hVF hφF hψ hconvσ hcomplete hσE hC2 hW'
  let _ : ConnectedSpace P.M := hconn
  have hslices : ∀ t ≤ 0, ∃ C : ℝ, ∀ x : P.M, metricScalarAt (G t) x ≤ C := fun t ht =>
    hslice (G t) (hcomplete t ht) (hcone t ht) h2α (halt t ht)
  have hder := abs_derivWithin_scalar_le_of_local_flow_limit_of_shrinking_sliver hf hVmono hVcover
    hGsol hψ hconv hsol hζ hE hderiv
  exact exists_scalar_bound_of_ancient_curvatureOperator_nonnegative_of_slice_bounds hGsol
    hcomplete hcone hslices hder

end ShiftedConvergence

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end AncientPointedFlowLimitShiftedTransferSource

section TracedRegionAncientLimitNeckAlternativesSource

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace ObservedHistory

theorem exists_neckAlternatives_of_survivor_maps :
    ∃ D : ℝ, 0 < D ∧ ∀ (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon)
      {R θ t₀ qs qW L : ℝ} (hR : 0 < R) {eps C1 C2 : ℝ} (_ : qs ≤ R * qW) (_ : 0 < L)
      {W : TopologicalSpace.Opens (H.stageAt t).Carrier}
      {h : ℝ → SmoothRiemannianMetric ThreeModel W}
      (a : Icc (0 : ℝ) H.horizon) (_ : (a : ℝ) = t - θ / R)
      (f : (j : H.StageInterval (H.activeStage a) (H.activeStage t)) → W →
        (H.stage j.val).Carrier)
      (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j)),
      (∀ j, Injective (f j)) →
      (∀ s ∈ Icc (-θ) 0, ∀ j : H.StageInterval (H.activeStage a) (H.activeStage t),
        (t : ℝ) + s / R ∈ H.stageDomain j.val →
          h s = scaleMetric R hR
            (localPullMetric (H.stageMetric j.val ((t : ℝ) + s / R)) (f j) (hf j))) →
      (∀ v : Icc (0 : ℝ) H.horizon, (v : ℝ) < t₀ → H.time (H.activeStage v) < v →
        ∀ p : (H.stageAt v).Carrier, qs < metricScalarAt (H.stageMetric (H.activeStage v) v) p →
          ∃ Wt : Geometry.Neck.SpatialCanonicalWitness (H.stageMetric (H.activeStage v) v) eps C1 C2 p,
            Wt.capTubeHasNeckChart eps) →
      ∀ {s : ℝ}, s ∈ Icc (-θ) 0 → (t : ℝ) + s / R < t₀ →
      (∀ hv : (t : ℝ) + s / R ∈ Icc (0 : ℝ) H.horizon,
        H.time (H.activeStage ⟨_, hv⟩) < (t : ℝ) + s / R) →
      ∀ z : W, IsCompact (riemannianClosedBallOf (h 0) z 1) →
      (∀ y ∈ riemannianClosedBallOf (h 0) z 1, ∀ u : TangentSpace ThreeModel y,
        (h 0).inner y u u ≤ L ^ 2 * (h s).inner y u u) →
      qW < metricScalarAt (h s) z →
      L * (max (2 * |C1|) C2 + (D + 2 * eps⁻¹) * Real.sqrt (max (2 * |C1|) C2)) <
        Real.sqrt (metricScalarAt (h s) z) →
      Nonempty (Geometry.Neck.SpatialNeck (h s) eps z) ∨
        (∃ w : W, Nonempty (Geometry.Neck.SpatialNeck (h s) eps w) ∧
          metricScalarAt (h s) z ≤ max (2 * |C1|) C2 * metricScalarAt (h s) w ∧
          metricScalarAt (h s) w ≤ max (2 * |C1|) C2 * metricScalarAt (h s) z ∧
          riemannianEDistOf (h s) z w <
            ENNReal.ofReal (max (2 * |C1|) C2 / Real.sqrt (metricScalarAt (h s) z))) ∨
        ∀ y ∈ connectedComponent z,
          metricScalarAt (h s) y ≤ max (2 * |C1|) C2 * metricScalarAt (h s) z := by
  obtain ⟨D, hD, hcore⟩ := Geometry.Neck.exists_neckAlternatives_localPull_of_metric_lower.{u}
  refine ⟨D, hD, ?_⟩
  intro H t R θ t₀ qs qW L hR eps C1 C2 hqs hL W h a ha f hf hinj hp hwit s hs hst₀ hreg z
    hcpt hlower hz hsmall
  have hsR : s / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs.2 hR.le
  have hθR : -θ / R ≤ s / R := div_le_div_of_nonneg_right hs.1 hR.le
  have hlo : (a : ℝ) ≤ (t : ℝ) + s / R := by
    rw [ha, sub_eq_add_neg, ← neg_div]
    linarith
  let v : Icc (0 : ℝ) H.horizon :=
    ⟨(t : ℝ) + s / R, a.2.1.trans hlo, (by linarith : (t : ℝ) + s / R ≤ t).trans t.2.2⟩
  have hav : a ≤ v := hlo
  have hvt : v ≤ t := show (t : ℝ) + s / R ≤ t by linarith
  have hreg' := hreg v.2
  let j : H.StageInterval (H.activeStage a) (H.activeStage t) :=
    ⟨H.activeStage v, H.activeStage_mono hav, H.activeStage_mono hvt⟩
  have hs1 : h s = localPullMetric (scaleMetric R hR (H.stageMetric j.val v)) (f j) (hf j) := by
    rw [hp s hs j (H.activeStage_mem v), localPullMetric_scaleMetric]
  have hsc : metricScalarAt (h s) z =
      metricScalarAt (scaleMetric R hR (H.stageMetric j.val v)) (f j z) := by
    rw [hs1, metricScalarAt_localPull]
  have hqz : qs < metricScalarAt (H.stageMetric (H.activeStage v) v) (f j z) := by
    have h1 : R * qW < R * metricScalarAt (h s) z := mul_lt_mul_of_pos_left hz hR
    rw [hsc, metricScalarAt_scaleMetric, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at h1
    exact hqs.trans_lt h1
  obtain ⟨Wt, hWt⟩ := hwit v hst₀ hreg' (f j z) hqz
  have halt := Geometry.Neck.neckAlternatives_of_spatialCanonicalWitness (Wt.scaleMetric R hR)
    (hWt.scaleMetric (c := R) (hc := hR))
  have hC : 1 ≤ max (2 * |C1|) C2 := Wt.one_le_comparison_constant.trans (le_max_right _ _)
  have hQ : 0 < metricScalarAt (scaleMetric R hR (H.stageMetric j.val v)) (f j z) :=
    metricScalarAt_scaleMetric_pos R hR Wt.Q_pos
  have key := hcore (scaleMetric R hR (H.stageMetric j.val v)) (h 0) (hf j) (hinj j) z
    zero_lt_one hL hC hcpt (fun y hy u => by rw [← hs1]; exact hlower y hy u) hQ
    (by rw [one_mul, ← hsc]; exact hsmall) halt
  rw [← hs1] at key
  exact key

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

end TracedRegionAncientLimitNeckAlternativesSource
