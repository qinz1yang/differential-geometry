module

public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.InitialFlowComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.LocalWindowCurvatureHorizon
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.AmbientSpatialCap
public import DifferentialGeometry.Geometry.Neck.RicciRayleigh
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWindowRestriction
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all DifferentialGeometry.Geometry.Metric.Sphere.Isometry.KillingHopf

public section
section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology ENNReal BigOperators
namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap

theorem exists_uniform_initial_standard_cap_comparison_of_local_curvature
    (D r T K ε : ℝ) (hr : 0 < r) (hfit : 64 * r < D)
    (hT : 0 < T) (hε : 0 < ε) (N : ℕ) :
    ∃ η ε₀ : ℝ, 0 < η ∧ η ≤ T ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {m : ℕ} {ζ : ℝ}
        (w : CanonicalStaticInsertionWitness d A hA D m ζ),
      N+2 ≤ m → ζ ≤ ε₀ →
      ∀ (J : Analysis.TimeInterval.RealTimeInterval) (θ : ℝ), 0 < θ → θ ≤ T →
        Icc 0 θ ⊆ J.carrier → Ioo 0 θ ⊆ J.regular →
        ∀ L : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := StaticCap.standardCapWindow D),
        IsSolutionOn L J → L.metric 0 = w.windowMetric →
        (∀ (p : StaticCap.standardCapWindow D) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ, ℝ) ∞
            (fun q : ℝ × StaticCap.standardCapWindow D =>
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (L.metric q.1) p q.2 i j)
            (Icc 0 θ ×ˢ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).baseSet)) →
        (∀ t ∈ Icc 0 θ, ∀ x : StaticCap.standardCapWindow D, ‖x.val‖ ≤ 64*r →
          nablaKRm04NormSqIntrinsic L 0 t x ≤ K) →
        ∀ S : StandardSolution, ∀ t ∈ Icc 0 (min η θ),
          metricDerivNormSupOn {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ r} N
            (L.metric t) ((S.val.metric t).restrictOpen (StaticCap.standardCapWindow D))
            (DifferentialGeometry.Geometry.Neck.standardCapMetric.restrictOpen (StaticCap.standardCapWindow D)) < ε := by
  obtain ⟨B, hB, hcurv⟩ :=
    exists_uniform_window_flow_curvature_derivative_bound_of_local_curvature_bounded_horizon
      N (64 * r) T K (by positivity)
  obtain ⟨η,ε₀,hη,hηT,hε₀,hε₀half,hcompare⟩ :=
    exists_uniform_initial_standard_cap_comparison D r (2*r) T ε (by linarith)
      (by linarith) hT hε N (fun _ => Real.sqrt B)
  refine ⟨η,ε₀,hη,hηT,hε₀,hε₀half,?_⟩
  intro E H M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA m ζ w hm hζ
    J θ hθ hθT hcarrier hregular L hL hzero hgram hlocal
  have hjets := hcurv w (hζ.trans hε₀half) hm hfit J θ hθ hθT
    hcarrier hregular L hL hzero hgram hlocal
  apply hcompare w (by omega) hζ J θ hθ.le hθT hcarrier hregular L hL hzero hgram
  intro j hj t ht x hx
  unfold CurvatureOperator.Derivatives.curvDerivNorm
  rw [DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.curvNormSq_eq]
  apply Real.sqrt_le_sqrt
  apply hjets j hj t ht x
  have he : (64*r)/32 = 2*r := by ring
  rw [he]
  exact hx.le

end DifferentialGeometry.RicciFlow.Surgery.StandardCap
end
end

section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology ENNReal BigOperators
namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap

private theorem initial_reference_comparison_parameters
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (D r : ℝ), r < D →
      ∀ t ∈ Icc 0 τ, ∀ g : SmoothRiemannianMetric Background.ThreeModel (StaticCap.standardCapWindow D),
      (∀ S : StandardSolution,
        metricDerivNormSupOn {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ r} N
          g ((S.val.metric t).restrictOpen (StaticCap.standardCapWindow D))
          (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D)) < ε/2) →
        metricDerivENormSupOn {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ r} N
          g (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D))
          (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D)) < ENNReal.ofReal ε := by
  obtain ⟨α,hα,Λ,hΛ,C,L,hC,hL,hstd⟩ := standard_uniform_fixed_cap_metric_bounds
  obtain ⟨αlife,hαlife,_,_,hlife,_⟩ := standard_uniform_initial_window
  let Lsum := ∑ j ∈ Finset.range (N+1), L j
  have hLsum : 0 ≤ Lsum := Finset.sum_nonneg fun j _ => hL j
  let τ := min α (min αlife (ε/(4*(Lsum+1))))
  have hτ : 0 < τ := lt_min hα (lt_min hαlife (by positivity))
  have hτα : τ ≤ α := min_le_left _ _
  have hτlife : τ ≤ αlife := (min_le_right _ _).trans (min_le_left _ _)
  have hτrate : τ ≤ ε/(4*(Lsum+1)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨τ,hτ,?_⟩
  intro D r hrD t ht g hclose
  obtain ⟨S⟩ := standard_solution_nonempty
  have hl : ENNReal.ofReal τ < S.val.lifetime :=
    (ENNReal.ofReal_le_ofReal hτlife).trans_lt (hlife S)
  have hrate := (hstd S.val τ hτ.le hτα hl).2.2
  have hsmall : Lsum*t ≤ ε/4 := by
    have hp := (le_div_iff₀ (by positivity : 0 < 4*(Lsum+1))).mp (ht.2.trans hτrate)
    nlinarith
  let K : Set (StaticCap.standardCapWindow D) := {x | ‖x.val‖ ≤ r}
  have hK : IsCompact K := by
    have hb : IsCompact {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace | ‖x‖ ≤ r} := by
      simpa only [Metric.closedBall,dist_zero_right] using isCompact_closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) r
    exact _root_.Topology.IsInducing.subtypeVal.isCompact_preimage' hb (by
      intro x hx
      refine ⟨⟨x,?_⟩,rfl⟩
      change ‖x‖ < D+1
      change ‖x‖ ≤ r at hx
      linarith)
  have hbound : metricDerivNormSupOn K N g (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D)) ≤ 3*ε/4 := by
    apply Convergence.Time.metricDerivNormSupOn_le_of_forall K N _ _ _ _ (by positivity)
    intro j hj x hx
    have hg := (Convergence.CovariantDerivative.derivNorm_le_sup hK hj g ((S.val.metric t).restrictOpen (StaticCap.standardCapWindow D))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D)) hx).trans_lt (hclose S)
    have hm := hrate j t ht 0 ⟨le_rfl,hτ.le⟩ x.val
    rw [S.val.initial,sub_zero,abs_of_nonneg ht.1] at hm
    have hLj : L j ≤ Lsum := Finset.single_le_sum (fun k _ => hL k)
      (Finset.mem_range.mpr (by omega))
    have hstdj : metricDerivNorm j ((S.val.metric t).restrictOpen (StaticCap.standardCapWindow D))
        (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D))
        (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D)) x ≤ ε/4 := by
      rw [DerivativeNorm.Restriction.metricDerivNorm_restrictOpen]
      exact hm.trans ((mul_le_mul_of_nonneg_right hLj ht.1).trans hsmall)
    have htri := Convergence.CovariantDerivative.metricDerivNorm_triangle j g ((S.val.metric t).restrictOpen (StaticCap.standardCapWindow D))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D)) (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D)) x
    linarith
  rw [metricDerivENormSupOn_eq_ofReal_of_isCompact hK]
  exact (ENNReal.ofReal_le_ofReal hbound).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith))

theorem exists_uniform_initial_metric_closeness_of_local_curvature
    (D r T K ε : ℝ) (hr : 0 < r) (hfit : 64 * r < D)
    (hT : 0 < T) (hε : 0 < ε) (N : ℕ) :
    ∃ η ε₀ : ℝ, 0 < η ∧ η ≤ T ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {m : ℕ} {ζ : ℝ}
        (w : CanonicalStaticInsertionWitness d A hA D m ζ),
      N+2 ≤ m → ζ ≤ ε₀ →
      ∀ (J : Analysis.TimeInterval.RealTimeInterval) (θ : ℝ), 0 < θ → θ ≤ T →
        Icc 0 θ ⊆ J.carrier → Ioo 0 θ ⊆ J.regular →
        ∀ L : SolutionBasic.SolutionFamily (I := Background.ThreeModel) (M := StaticCap.standardCapWindow D),
        IsSolutionOn L J → L.metric 0 = w.windowMetric →
        (∀ (p : StaticCap.standardCapWindow D) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod Background.ThreeModel) 𝓘(ℝ, ℝ) ∞
            (fun q : ℝ × StaticCap.standardCapWindow D =>
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (L.metric q.1) p q.2 i j)
            (Icc 0 θ ×ˢ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace Background.ThreeModel) p).baseSet)) →
        (∀ t ∈ Icc 0 θ, ∀ x : StaticCap.standardCapWindow D, ‖x.val‖ ≤ 64*r →
          nablaKRm04NormSqIntrinsic L 0 t x ≤ K) →
        ∀ t ∈ Icc 0 (min η θ),
          metricDerivENormSupOn {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ r} N
            (L.metric t) (DifferentialGeometry.Geometry.Neck.standardCapMetric.restrictOpen (StaticCap.standardCapWindow D))
            (DifferentialGeometry.Geometry.Neck.standardCapMetric.restrictOpen (StaticCap.standardCapWindow D)) < ENNReal.ofReal ε := by
  obtain ⟨η₀,ε₀,hη₀,hη₀T,hε₀,hε₀half,hcompare⟩ :=
    exists_uniform_initial_standard_cap_comparison_of_local_curvature D r T K (ε/2)
      hr hfit hT (by positivity) N
  obtain ⟨τ,hτ,hreference⟩ := initial_reference_comparison_parameters N hε
  let η := min η₀ τ
  have hη : 0 < η := lt_min hη₀ hτ
  refine ⟨η,ε₀,hη,(min_le_left _ _).trans hη₀T,hε₀,hε₀half,?_⟩
  intro E H M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA m ζ w hm hζ
    J θ hθ hθT hcarrier hregular L hL hzero hgram hlocal t ht
  rw [standardCapMetric_eq_metric]
  apply hreference D r (by linarith) t
    ⟨ht.1, (ht.2.trans (min_le_left _ _)).trans (min_le_right _ _)⟩ (L.metric t)
  intro S
  simpa only [standardCapMetric_eq_metric] using
    hcompare w hm hζ J θ hθ hθT hcarrier hregular L hL hzero hgram hlocal S t
    ⟨ht.1, le_min ((ht.2.trans (min_le_left _ _)).trans (min_le_left _ _))
      (ht.2.trans (min_le_right _ _))⟩

private theorem spatial_cap_frontier_parameters
    (D r eps : ℝ) (heps : 0 < eps) (hsmall : eps < 1 / 11)
    (hr : transitionEnd + eps⁻¹ + 1 < r) (hfit : r + eps⁻¹ + 1 ≤ D) :
    ∃ η C : ℝ, 0 < η ∧ 1 ≤ C ∧
      ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M],
      ∀ (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (StaticCap.standardCapWindow D))
        (h : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (Φ : StaticCap.standardCapWindow D → M),
        IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Φ → Injective Φ →
        (∀ (x : StaticCap.standardCapWindow D) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
          g.inner x v w = h.inner (Φ x) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ x v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ x w)) →
        metricDerivENormSupOn {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ r+eps⁻¹}
          ⌈eps⁻¹⌉₊ g (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D))
          (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D)) < ENNReal.ofReal η →
            (∀ x : StaticCap.standardCapWindow D, ‖x.val‖ ≤ r+eps⁻¹ →
              1/2 < metricScalarAt h (Φ x) ∧
              metricScalarAt h (Φ x) < C) ∧
            ∀ s ∈ Ioo (-eps⁻¹) eps⁻¹,
              ∃ (p z : StaticCap.standardCapWindow D), p.val = r • (spherePoint : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∧ z.val = 0 ∧
                ∃ (nk : SpatialNeck h eps (Φ p))
                  (K : CompactDomain M),
                  K.carrier = Φ '' {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ r+s} ∧
                  Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧ Φ z ∈ interior K.carrier ∧
                  (∀ x : StaticCap.standardCapWindow D, ‖x.val‖ < r+s →
                    Φ x ∈ interior K.carrier) ∧
                  (∀ v : StaticCap.neckBuffer eps, ∃ x : StaticCap.standardCapWindow D,
                    x.val = (r+v.val.2) • (v.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∧
                    nk.map v.val = Φ x) ∧
                  frontier K.carrier = range (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q,s)) ∧
                  IsSmoothEmbedding SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q,s)) ∧
                  (∀ q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, ∀ a : ℝ, s+a ∈ Ioo (-eps⁻¹) eps⁻¹ →
                    (nk.map (q,s+a) ∈ K.carrier ↔ a ≤ 0)) ∧
                  |metricScalarAt h (Φ p) - 1| < 1/8 ∧
                  K.carrier ⊆ riemannianBallOf h
                    (Φ z) (2*(r+s)) := by
  obtain ⟨δ,C,hδ,hC,hsc⟩ :=
    DifferentialGeometry.Geometry.Neck.exists_uniform_window_scalar_bounds_of_metric_close D (r + eps⁻¹) (by linarith)
  let η := min (1/40000) (min (eps/20000) δ)
  have hη : 0 < η := lt_min (by norm_num) (lt_min (by positivity) hδ)
  have hηsmall : η ≤ 1/40000 := min_le_left _ _
  have hηeps : 20000*η ≤ eps := by
    have hb : η ≤ eps/20000 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hηδ : η ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have hk : 2 ≤ ⌈eps⁻¹⌉₊ := by
    have hb : (2:ℝ) ≤ eps⁻¹ := by
      rw [inv_eq_one_div]
      apply (le_div_iff₀ heps).mpr
      linarith
    exact_mod_cast hb.trans (Nat.le_ceil _)
  refine ⟨η,C,hη,hC,?_⟩
  intro M _ _ _ _ g h Φ hΦ hinj hmetric hclose
  constructor
  · intro x hx
    have hc := (metricDerivENormSupOn_mono (subset_refl _) hk g _ _).trans_lt hclose
    have hb := hsc g (hc.trans_le (ENNReal.ofReal_le_ofReal hηδ)) x hx
    have he := (curvature_of_injective_local_isometry g h Φ hΦ hinj hmetric x).1
    rwa [he] at hb
  · intro s hs
    obtain ⟨p,z,hp,hz,nk,K,hK,hcore,hzint,hint,hmap,hfront,hemb,hside,hscalar,hball⟩ :=
      exists_spatial_cap_frontier_of_window_metric_close D r eps heps hsmall hr
        hfit hs g h Φ hΦ hinj hmetric hη hηsmall hηeps hclose
    refine ⟨p,z,hp,hz,nk,K,hK,hcore,hzint,hint,hmap,hfront,hemb,hside,?_,hball⟩
    exact hscalar.trans_lt (by linarith)
theorem exists_uniform_spatial_cap_frontier_of_local_curvature
    (D r T K eps : ℝ) (heps : 0 < eps) (hsmall : eps < 1 / 11)
    (hr : transitionEnd + eps⁻¹ + 1 < r) (hfit : 64 * (r + eps⁻¹) < D) (hT : 0 < T) :
    ∃ η ε₀ C : ℝ, 0 < η ∧ η ≤ T ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 1 ≤ C ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {m : ℕ} {ζ : ℝ}
        (w : CanonicalStaticInsertionWitness d A hA D m ζ),
      ⌈eps⁻¹⌉₊+2 ≤ m → ζ ≤ ε₀ →
      ∀ (J : Analysis.TimeInterval.RealTimeInterval) (θ : ℝ), 0 < θ → θ ≤ T →
        Icc 0 θ ⊆ J.carrier → Ioo 0 θ ⊆ J.regular →
        ∀ L : SolutionBasic.SolutionFamily (I := Background.ThreeModel) (M := StaticCap.standardCapWindow D),
        IsSolutionOn L J → L.metric 0 = w.windowMetric →
        (∀ (p : StaticCap.standardCapWindow D) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod Background.ThreeModel) 𝓘(ℝ, ℝ) ∞
            (fun q : ℝ × StaticCap.standardCapWindow D =>
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (L.metric q.1) p q.2 i j)
            (Icc 0 θ ×ˢ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace Background.ThreeModel) p).baseSet)) →
        (∀ t ∈ Icc 0 θ, ∀ x : StaticCap.standardCapWindow D, ‖x.val‖ ≤ 64*(r + eps⁻¹) →
          nablaKRm04NormSqIntrinsic L 0 t x ≤ K) →
        ∀ t ∈ Icc 0 (min η θ),
          ∀ {M' : Type*} [TopologicalSpace M'] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M']
            [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M'] [T2Space M'] (h : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M')
            (Φ : StaticCap.standardCapWindow D → M'),
            IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Φ → Injective Φ →
            (∀ (x : StaticCap.standardCapWindow D) (v z : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
              (L.metric t).inner x v z =
                h.inner (Φ x) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ x v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ x z)) →
            (∀ x : StaticCap.standardCapWindow D, ‖x.val‖ ≤ r+eps⁻¹ →
              1/2 < metricScalarAt h (Φ x) ∧
              metricScalarAt h (Φ x) < C) ∧
            ∀ s ∈ Ioo (-eps⁻¹) eps⁻¹,
              ∃ (p z : StaticCap.standardCapWindow D), p.val = r • (spherePoint : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∧ z.val = 0 ∧
                ∃ (nk : SpatialNeck h eps (Φ p))
                  (K : CompactDomain M'),
                  K.carrier = Φ '' {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ r+s} ∧
                  Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧ Φ z ∈ interior K.carrier ∧
                  (∀ x : StaticCap.standardCapWindow D, ‖x.val‖ < r+s →
                    Φ x ∈ interior K.carrier) ∧
                  (∀ v : StaticCap.neckBuffer eps, ∃ x : StaticCap.standardCapWindow D,
                    x.val = (r+v.val.2) • (v.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∧
                    nk.map v.val = Φ x) ∧
                  frontier K.carrier = range (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q,s)) ∧
                  IsSmoothEmbedding SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q,s)) ∧
                  (∀ q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, ∀ a : ℝ, s+a ∈ Ioo (-eps⁻¹) eps⁻¹ →
                    (nk.map (q,s+a) ∈ K.carrier ↔ a ≤ 0)) ∧
                  |metricScalarAt h (Φ p) - 1| < 1/8 ∧
                  K.carrier ⊆ riemannianBallOf h
                    (Φ z) (2*(r+s)) := by
  have hi : 0 < eps⁻¹ := inv_pos.mpr heps
  have hr0 : 0 < r := (add_pos (add_pos transitionEnd_pos hi) zero_lt_one).trans hr
  have hfit' : r + eps⁻¹ + 1 ≤ D := by
    have h1r : 1 < r := (lt_add_of_pos_left 1 (add_pos transitionEnd_pos hi)).trans hr
    have hsum : 1 ≤ r + eps⁻¹ := (h1r.trans (lt_add_of_pos_right r hi)).le
    calc
      r + eps⁻¹ + 1 ≤ (r + eps⁻¹) + (r + eps⁻¹) := add_le_add_right hsum _
      _ = 2 * (r + eps⁻¹) := (two_mul _).symm
      _ ≤ 64 * (r + eps⁻¹) :=
        mul_le_mul_of_nonneg_right (by norm_num) (add_pos hr0 hi).le
      _ ≤ D := hfit.le
  obtain ⟨δ,C,hδ,hC,hrecognize⟩ :=
    spatial_cap_frontier_parameters D r eps heps hsmall hr hfit'
  obtain ⟨η,ε₀,hη,hηT,hε₀,hε₀half,hclose⟩ :=
    exists_uniform_initial_metric_closeness_of_local_curvature D (r + eps⁻¹) T K δ
      (add_pos hr0 hi) hfit hT hδ ⌈eps⁻¹⌉₊
  refine ⟨η,ε₀,C,hη,hηT,hε₀,hε₀half,hC,?_⟩
  intro E H M _ _ _ _ _ I _ _ _ _ _ g x₀ δ₀ k d A hA m ζ w hm hζ
    J θ hθ hθT hcarrier hregular L hL hzero hgram hlocal t ht M' _ _ _ _ h Φ hΦ hinj hmetric
  apply hrecognize (L.metric t) h Φ hΦ hinj hmetric
  rw [← standardCapMetric_eq_metric]
  exact hclose w hm hζ J θ hθ hθT hcarrier hregular L hL hzero hgram hlocal t ht

end DifferentialGeometry.RicciFlow.Surgery.StandardCap
end
end

set_option autoImplicit false
noncomputable section
open Set Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap

theorem exists_uniform_initial_tip_ricci_lower_bound_of_local_curvature
    (T K : ℝ) (hT : 0 < T) :
    ∃ η ε₀ : ℝ, 0 < η ∧ η ≤ T ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {D : ℝ} {m : ℕ} {ζ : ℝ}
        (w : CanonicalStaticInsertionWitness d A hA D m ζ),
      65 ≤ D → 4 ≤ m → ζ ≤ ε₀ →
      ∀ (J : Analysis.TimeInterval.RealTimeInterval) (θ : ℝ), 0 < θ → θ ≤ T →
        Icc 0 θ ⊆ J.carrier → Ioo 0 θ ⊆ J.regular →
        ∀ L : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := StaticCap.standardCapWindow D),
        IsSolutionOn L J → L.metric 0 = w.windowMetric →
        (∀ (p : StaticCap.standardCapWindow D) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ, ℝ) ∞
            (fun q : ℝ × StaticCap.standardCapWindow D =>
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (L.metric q.1) p q.2 i j)
            (Icc 0 θ ×ˢ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).baseSet)) →
        (∀ t ∈ Icc 0 θ, ∀ x : StaticCap.standardCapWindow D, ‖x.val‖ ≤ 64 →
          nablaKRm04NormSqIntrinsic L 0 t x ≤ K) →
        ∀ t ∈ Icc 0 (min η θ), ∀ (x : StaticCap.standardCapWindow D), x.val = 0 →
          ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
            (1 / 2 : ℝ) * (L.metric t).inner x v v ≤ ricciTensor (L.metric t) x v v := by
  obtain ⟨η, ε₀, hη, hηT, hε₀, hεhalf, hclose⟩ :=
    exists_uniform_initial_metric_closeness_of_local_curvature 65 1 T K (1 / 1444)
      (by norm_num) (by norm_num) hT (by norm_num) 2
  refine ⟨η, ε₀, hη, hηT, hε₀, hεhalf, ?_⟩
  intro E H M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA D m ζ w hD hm hζ
    J θ hθ hθT hcarrier hregular L hL hzero hgram hcurv t ht x hx v
  let hsub : StaticCap.standardCapWindow 65 ≤ StaticCap.standardCapWindow D :=
    fun y hy => hy.trans_le (add_le_add hD (le_refl 1))
  let inc : StaticCap.standardCapWindow 65 → StaticCap.standardCapWindow D := Opens.inclusion hsub
  have hi : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ inc :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv
      inc (contMDiff_inclusion hsub) (fun y => by
        change Function.Injective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Opens.inclusion hsub) y)
        rw [mfderiv_opens_incl]
        exact Function.injective_id) rfl
  let S := L.localPullback inc hi
  have heq (s : ℝ) : S.metric s = (L.metric s).restrictOpenOfSubset hsub := by
    apply SmoothRiemannianMetric.ext_inner
    intro y a b
    change (localPullMetric (L.metric s) inc hi).inner y a b = _
    rw [localPullMetric_inner]
    simp only [inc, mfderiv_opens_incl]
    rfl
  have hSzero : S.metric 0 = (w.restrictWindow (by norm_num : (0 : ℝ) < 65) hD).windowMetric := by
    rw [heq, hzero, CanonicalStaticInsertionWitness.restrictWindow_windowMetric]
  have hSgram := L.localPullback_chartGramMatrix_joint_contMDiffOn inc hi (Icc 0 θ) hgram
  have hScurv : ∀ s ∈ Icc 0 θ, ∀ y : StaticCap.standardCapWindow 65, ‖y.val‖ ≤ 64 * 1 →
      nablaKRm04NormSqIntrinsic S 0 s y ≤ K := by
    intro s hs y hy
    have he : nablaKRm04NormSqIntrinsic S 0 s y = nablaKRm04NormSqIntrinsic L 0 s (inc y) := by
      simp only [nablaKRm04NormSqIntrinsic, Family.nablaKRm04Field_zero, Nat.add_zero]
      exact normSq0S_metricRm04At_localPullMetric (L.metric s) inc hi y
    rw [he]
    exact hcurv s hs (inc y) (by simpa using hy)
  have hnear := hclose (w.restrictWindow (by norm_num : (0 : ℝ) < 65) hD)
    hm hζ J θ hθ hθT hcarrier hregular S (hL.localPullback inc hi) hSzero hSgram hScurv t ht
  let y : StaticCap.standardCapWindow 65 := ⟨0, by change ‖(0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ < 65 + 1; norm_num⟩
  have hyx : inc y = x := Subtype.ext hx.symm
  cases hyx
  have hjets (j : ℕ) (hj : j ≤ 2) :
      metricDerivNorm j (S.metric t) (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow 65))
        (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow 65)) y ≤ 1 / 1444 := by
    rw [standardCapMetric_eq_metric] at hnear
    exact (metricDerivNorm_lt_of_sup_lt _ _ _ _ _ hnear hj (by change ‖(0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ ≤ 1; norm_num)).le
  have hRic (a : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y) :
      1 * (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow 65)).inner y a a ≤
        ricciTensor (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow 65)) y a a := by
    rw [DifferentialGeometry.Geometry.Curvature.ricciTensor_restrictOpen, mfderiv_subtype_val_apply,
      SmoothRiemannianMetric.restrictOpen_inner, one_mul]
    exact (DifferentialGeometry.Geometry.Neck.ricciTensor_zero (show DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace from a) (show DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace from a)).symm.le
  let vy : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y := v
  have hlow := ricciTensor_lower_bound_of_small_metric_derivatives
    (S.metric t) (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow 65)) y
    (by norm_num : (1 / 1444 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hjets hRic (by norm_num [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]) vy
  erw [localPullMetric_inner (L.metric t) inc hi,
    ricciTensor_localPull (L.metric t) inc hi] at hlow
  have hd : mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel inc y vy = v := by
    change mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Opens.inclusion hsub) y vy = v
    rw [mfderiv_opens_incl]
    rfl
  rw [hd] at hlow
  exact hlow

end DifferentialGeometry.RicciFlow.Surgery.StandardCap
