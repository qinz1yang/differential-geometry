module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BackwardFiniteHorizon
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RecenteredScalarBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalSliceScalarTransfer
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Nonnegative
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.SectionalLowerBounds
public import DifferentialGeometry.Geometry.Curvature.ScalarControlsRm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FarSpatialNeck
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.BallComplement
public import DifferentialGeometry.Geometry.Comparison.Busemann.Ray.RemoteLevel
public import DifferentialGeometry.Geometry.Comparison.Soul.SoulRetraction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialNeckWitnessConversion
public import DifferentialGeometry.Geometry.Neck.UnboundedComponent
public import DifferentialGeometry.Geometry.Neck.SeparatingSphere
public import DifferentialGeometry.Geometry.Neck.SpatialDiameter

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

public section

set_option autoImplicit false

section BackwardScalarExterior

noncomputable section
open Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem TerminalLimit.exists_uniform_pathConnected_ball_complement
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} (L : TerminalLimit X) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : L.space.M,
      IsPathConnected (riemannianBallOf L.space.metric p r)ᶜ := by
  obtain ⟨Q₀, hQ₀⟩ := L.scalar_bound
  let Q := max Q₀ 0
  have hbound : ∀ x : L.space.M,
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S L.space.metric x 4 (metricRm04At L.space.metric x) ≤
        100 ^ 2 * Q ^ 2 := by
    intro x
    have hop : metricAlgebraicCurvatureTensorAt L.space.metric x ∈
        algebraicCurvatureOperatorNonnegativeCone := by
      apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff_sectional
        L.space.metric x (by simp [ThreeSpace])).mpr
      intro v w
      have hvec : (fun i => ![v, w, w, v] i) = vec4 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) v w w v := by
        funext i
        fin_cases i <;> simp [vec4]
      simpa only [zero_mul, metricRm04StandardAt_apply, hvec] using
        L.nonnegative x (mem_univ x) v w
    have hnorm := normSq_metricRm04_le_scalar_sq_of_curvatureOperator_nonnegative
      L.space.metric x (by simp [ThreeSpace]) hop
    have hR0 := metricScalarAt_nonnegative_of_curvatureOperator_nonnegative L.space.metric x hop
    have hRQ : metricScalarAt L.space.metric x ≤ Q := (hQ₀ x).trans (le_max_left _ _)
    exact hnorm.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hR0 hRQ 2) (by positivity))
  obtain ⟨kappa', hkappa', hnc⟩ := L.noncollapse
  exact exists_uniform_pathConnected_ball_complement_of_metricNoncollapsed hkappa' (by positivity)
    L.space L.complete L.connected hnc hbound

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

noncomputable section
open Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_uniform_scalar_bound_outside_terminal_ball (kappa : ℝ) :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ {eps sigma : ℝ} {Phi : ℝ → ℝ}, eps ≤ epsStar →
        ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X),
          ¬ CompactSpace L.space.M → ∀ (A : ℝ), 0 ≤ A → ∀ p : L.space.M,
          ∃ R C : ℝ, 0 < R ∧ 0 < C ∧
            ∀ (J : Analysis.TimeInterval.RealTimeInterval) (B : BackwardExtension L J) s, s ∈ J.carrier →
              (∀ x y : L.space.M,
                DifferentialGeometry.Geometry.Neck.metricDistance L.space.metric x y ≤ DifferentialGeometry.Geometry.Neck.metricDistance (B.solution.metric s) x y ∧
                DifferentialGeometry.Geometry.Neck.metricDistance (B.solution.metric s) x y ≤ DifferentialGeometry.Geometry.Neck.metricDistance L.space.metric x y + A) →
              ∀ y : L.space.M, R < DifferentialGeometry.Geometry.Neck.metricDistance L.space.metric p y →
                B.solution.scalar s y ≤ C := by
  obtain ⟨eta0, heta0, hsep⟩ := Geometry.Neck.exists_far_spatialNeck_unbounded_separated_component_of_nonnegative.{u}
  let alpha := min (eta0 / 4) (1 / 64)
  have halpha : 0 < alpha := lt_min (by positivity) (by norm_num)
  have hsmall : alpha < 1 / 32 := (min_le_right _ _).trans_lt (by norm_num)
  have htol : 2 * alpha ≤ eta0 := by
    have h := min_le_left (eta0 / 4) (1 / 64 : ℝ)
    change alpha ≤ eta0 / 4 at h
    linarith only [h, heta0]
  obtain ⟨epsStar, hepsStar, hneck⟩ := exists_far_spatialNeck_of_backwardExtension.{u}
    kappa halpha hsmall
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps sigma Phi heps X L hnoncompact A hA p
  let _ : ConnectedSpace L.space.M := L.connected
  let _ : NoncompactSpace L.space.M := ⟨fun h => hnoncompact (isCompact_univ_iff.mp h)⟩
  let _ : EMetricSpace L.space.M := L.space.emetricSpace
  have hfinite (x y : L.space.M) : edist x y ≠ ⊤ := riemannianEDistOf_ne_top L.space.metric x y
  let _ : MetricSpace L.space.M := EMetricSpace.toMetricSpace hfinite
  have hdist (x y : L.space.M) : dist x y = DifferentialGeometry.Geometry.Neck.metricDistance L.space.metric x y := rfl
  obtain ⟨r, hr, hball⟩ := L.exists_uniform_pathConnected_ball_complement
  have hcomplete0 : RiemannianMetricComplete L.space.metric := ⟨L.complete.complete⟩
  have hsec0 := DifferentialGeometry.Geometry.Curvature.DimensionThree.sectionalCurvature_nonneg_of_secLower_zero L.space.metric L.nonnegative
  obtain ⟨Rn, hRn, hcenter⟩ := hneck heps X L hnoncompact A hA p
  obtain ⟨Rs, Cs, hRs, hCs, hseparate⟩ := hsep L.space.M L.space.metric hcomplete0 hsec0 p A hA
  obtain ⟨Cd, hCd, hdiam⟩ := Geometry.Neck.exists_uniform_spatial_neck_core_diameter (M := L.space.M)
  let R := max Rn (max Rs r) + 1
  let C := max 4 (max Cs ((Cd / r) ^ 2)) + 1
  have hR : 0 < R := by
    dsimp [R]
    exact hRn.trans ((le_max_left Rn (max Rs r)).trans_lt (lt_add_one _))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨R, C, hR, hC, ?_⟩
  intro J B s hs herror y hy
  by_contra hnot
  have hqbig : max 4 (max Cs ((Cd / r) ^ 2)) < B.solution.scalar s y := by
    dsimp [C] at hnot
    linarith only [hnot]
  have hq4 : 4 < B.solution.scalar s y := (le_max_left _ _).trans_lt hqbig
  have hqCs : Cs < B.solution.scalar s y :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hqbig
  have hqscale : (Cd / r) ^ 2 < B.solution.scalar s y :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hqbig
  have hyrn : Rn < DifferentialGeometry.Geometry.Neck.metricDistance L.space.metric p y := by
    dsimp [R] at hy
    linarith only [hy, le_max_left Rn (max Rs r)]
  have hyrs : Rs < DifferentialGeometry.Geometry.Neck.metricDistance L.space.metric p y := by
    dsimp [R] at hy
    linarith only [hy, (le_max_left Rs r).trans (le_max_right Rn (max Rs r))]
  have hyr : r < DifferentialGeometry.Geometry.Neck.metricDistance L.space.metric p y := by
    dsimp [R] at hy
    linarith only [hy, (le_max_right Rs r).trans (le_max_right Rn (max Rs r))]
  have habs : ∀ x z : L.space.M,
      |DifferentialGeometry.Geometry.Neck.metricDistance (B.solution.metric s) x z - DifferentialGeometry.Geometry.Neck.metricDistance L.space.metric x z| ≤ A := by
    intro x z
    rw [abs_of_nonneg (sub_nonneg.mpr (herror x z).1)]
    linarith only [(herror x z).2]
  obtain ⟨nk⟩ := hcenter J B s hs habs y hyrn hq4
  have hdiamr : Cd / Real.sqrt (B.solution.scalar s y) < r := by
    have hq : 0 < B.solution.scalar s y := (by norm_num : (0 : ℝ) < 4).trans hq4
    have hroot := Real.sq_sqrt hq.le
    have hdiv : 0 ≤ Cd / r := div_nonneg hCd.le hr.le
    have hlt : Cd / r < Real.sqrt (B.solution.scalar s y) := by
      nlinarith only [hdiv, hqscale, hroot, Real.sqrt_nonneg (B.solution.scalar s y)]
    have hcross := (div_lt_iff₀ hr).mp hlt
    apply (div_lt_iff₀ (Real.sqrt_pos.mpr hq)).mpr
    simpa only [mul_comm] using hcross
  let S := nk.map '' (univ ×ˢ ({0} : Set ℝ))
  have hcentral : S ⊆ riemannianBallOf L.space.metric y r := by
    intro w hw
    have hycore : y ∈ nk.map '' (univ ×ˢ Icc (-10 : ℝ) 10) :=
      ⟨(nk.center, 0), ⟨mem_univ _, by norm_num⟩, nk.center_eq⟩
    have hwcore : w ∈ nk.map '' (univ ×ˢ Icc (-10 : ℝ) 10) := by
      obtain ⟨u, hu, rfl⟩ := hw
      exact ⟨u, ⟨hu.1, by rw [show u.2 = 0 from hu.2]; norm_num⟩, rfl⟩
    have hd := (herror y w).1.trans_lt
      ((hdiam (B.solution.metric s) (2 * alpha) y nk y hycore w hwcore).trans_lt hdiamr)
    change riemannianEDistOf L.space.metric y w < ENNReal.ofReal r
    rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top _ _ _)]
    exact ENNReal.ofReal_lt_ofReal_iff hr |>.mpr hd
  have hp : p ∈ (riemannianBallOf L.space.metric y r)ᶜ := by
    intro hmem
    have hsmall := ENNReal.toReal_lt_of_lt_ofReal hmem
    change DifferentialGeometry.Geometry.Neck.metricDistance L.space.metric y p < r at hsmall
    rw [show DifferentialGeometry.Geometry.Neck.metricDistance L.space.metric y p = DifferentialGeometry.Geometry.Neck.metricDistance L.space.metric p y from
      by simp only [DifferentialGeometry.Geometry.Neck.metricDistance, riemannianEDistOf_comm]] at hsmall
    exact lt_asymm hyr hsmall
  have hcomplete : RiemannianMetricComplete (B.solution.metric s) := ⟨(B.complete s hs).complete⟩
  have hsec := DifferentialGeometry.Geometry.Curvature.DimensionThree.sectionalCurvature_nonneg_of_secLower_zero (B.solution.metric s) (B.nonnegative s hs)
  obtain ⟨z, hzfar, hzcomp⟩ := hseparate (B.solution.metric s) hcomplete hsec
    (2 * alpha) y nk htol habs hyrs hqCs (DifferentialGeometry.Geometry.Neck.metricDistance L.space.metric p y + r)
  have hz : z ∈ (riemannianBallOf L.space.metric y r)ᶜ := by
    intro hmem
    have hsmall := ENNReal.toReal_lt_of_lt_ofReal hmem
    change DifferentialGeometry.Geometry.Neck.metricDistance L.space.metric y z < r at hsmall
    have htri := dist_triangle p y z
    rw [hdist, hdist, hdist] at htri
    linarith only [hsmall, htri, hzfar]
  have hcomponent : (riemannianBallOf L.space.metric y r)ᶜ ⊆ connectedComponentIn Sᶜ p :=
    (hball y).isConnected.isPreconnected.subset_connectedComponentIn hp
      (compl_subset_compl.mpr hcentral)
  exact hzcomp (hcomponent hz)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end BackwardScalarExterior

section BackwardScalarBound

open DifferentialGeometry.Topology.Homotopy.LoopModel

noncomputable section
open Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

universe u
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_uniform_backward_scalar_bound_on_finite_horizon
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hkappa : 0 < kappa) (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X) (T : ℝ),
        ∃ C : ℝ, ∀ (a : ℝ) (ha : a < 0), T ≤ a →
          ∀ B : BackwardExtension L (Analysis.TimeInterval.RealTimeInterval.closed a 0 ha.le),
            ∀ t ∈ Icc a 0, ∀ x : L.space.M, B.solution.scalar t x ≤ C := by
  obtain ⟨epsF, hepsF, hfar⟩ := exists_uniform_scalar_bound_outside_terminal_ball.{u} kappa
  obtain ⟨epsS, hepsS, hprop⟩ := uniform_moving_slice_propagation_of_recenteredSourceBound
    (recentered_source_bound hkappa hsigma hPhi)
  refine ⟨min epsF epsS, lt_min hepsF hepsS, ?_⟩
  intro eps heps hle X L T
  classical
  by_cases hcompact : CompactSpace L.space.M
  · let _ : CompactSpace L.space.M := hcompact
    obtain ⟨D, hD, hgeometry⟩ := exists_uniform_scalar_bounded_point_and_diameter_of_compact L T
    obtain ⟨C, hC⟩ := hprop eps heps (hle.trans (min_le_right _ _)) 1 D hD
    refine ⟨C, ?_⟩
    intro a ha hTa B t ht x
    obtain ⟨⟨z, hz⟩, hdiam⟩ := hgeometry a ha hTa B t ht
    exact hC X L _ B t ht z x hz (hdiam z x)
  · let _ : ConnectedSpace L.space.M := L.connected
    let _ : EMetricSpace L.space.M := L.space.emetricSpace
    have hfinite (x y : L.space.M) : edist x y ≠ ⊤ := riemannianEDistOf_ne_top L.space.metric x y
    let _ : MetricSpace L.space.M := EMetricSpace.toMetricSpace hfinite
    have hdist (x y : L.space.M) : dist x y = DifferentialGeometry.Geometry.Neck.metricDistance L.space.metric x y := rfl
    obtain ⟨Q₀, hQ₀⟩ := L.scalar_bound
    let Q := max Q₀ 0
    have hQ : 0 ≤ Q := le_max_right _ _
    have hterminal : ∀ x : L.space.M, metricScalarAt L.space.metric x ≤ Q :=
      fun x => (hQ₀ x).trans (le_max_left _ _)
    let A := (20 / 3 : ℝ) * Real.sqrt (2 * (-T) * Q) * Real.sqrt (-T)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    let p := L.space.basepoint
    obtain ⟨R, Cfar, hR, _hCfar, hCfar⟩ :=
      hfar (hle.trans (min_le_left _ _)) X L hcompact A hA p
    have hescape : ∃ z : L.space.M, R < DifferentialGeometry.Geometry.Neck.metricDistance L.space.metric p z := by
      by_contra! hbound
      have hball : (univ : Set L.space.M) ⊆ riemannianClosedBallOf L.space.metric p R := by
        intro z _
        exact (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top _ _ _) hR.le).mpr (hbound z)
      have hcomplete : RiemannianMetricComplete L.space.metric := ⟨L.complete.complete⟩
      have hcomp := (RiemannianMetricComplete.closedEBall_isCompact hcomplete p R).of_isClosed_subset isClosed_univ hball
      exact hcompact (isCompact_univ_iff.mp hcomp)
    obtain ⟨z, hz⟩ := hescape
    let D := DifferentialGeometry.Geometry.Neck.metricDistance L.space.metric z p + R + A
    have hD : 0 ≤ D := by dsimp [D, DifferentialGeometry.Geometry.Neck.metricDistance]; positivity
    obtain ⟨Ccore, hCcore⟩ := hprop eps heps (hle.trans (min_le_right _ _)) Cfar D hD
    refine ⟨max Cfar Ccore, ?_⟩
    intro a ha hTa B t ht x
    have herror : ∀ y w : L.space.M,
        DifferentialGeometry.Geometry.Neck.metricDistance L.space.metric y w ≤ DifferentialGeometry.Geometry.Neck.metricDistance (B.solution.metric t) y w ∧
        DifferentialGeometry.Geometry.Neck.metricDistance (B.solution.metric t) y w ≤ DifferentialGeometry.Geometry.Neck.metricDistance L.space.metric y w + A := by
      intro y w
      have h := B.metricDistance_sub_terminal_le_of_left_endpoint_ge ha hTa hQ hterminal ht y w
      dsimp [A]
      constructor <;> linarith
    by_cases hx : R < DifferentialGeometry.Geometry.Neck.metricDistance L.space.metric p x
    · exact (hCfar _ B t ht herror x hx).trans (le_max_left _ _)
    · have hRx : DifferentialGeometry.Geometry.Neck.metricDistance L.space.metric p x ≤ R := le_of_not_gt hx
      have hzx : DifferentialGeometry.Geometry.Neck.metricDistance (B.solution.metric t) z x ≤ D := by
        have htri := dist_triangle z p x
        rw [hdist, hdist, hdist] at htri
        have hd := (herror z x).2
        dsimp [D]
        linarith
      exact (hCcore X L _ B t ht z x (hCfar _ B t ht herror z hz) hzx).trans
        (le_max_right _ _)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end BackwardScalarBound
