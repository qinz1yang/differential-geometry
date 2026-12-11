module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.LocalDistance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.AnnularRepresentatives
public import DifferentialGeometry.Geometry.Metric.ConeChart.LocalDistanceCone
public import DifferentialGeometry.Geometry.Metric.ConeDistance.Compactness
public import DifferentialGeometry.Geometry.Metric.Convergence.DistanceContinuity
public import DifferentialGeometry.Geometry.Metric.Distance.ClosedBall
public import DifferentialGeometry.Topology.Compactness.MapLimits
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.OriginalSourceNormalizedLimit
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHornBarrier

public section

section

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {W : Type*} [MetricSpace W] [ChartedSpace ThreeSpace W] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]
  [SigmaCompactSpace W]
  {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} {H : FiniteHorn g} {angles : EndAngles H}
  {ray : EndRay H.endpoint} {d : ℕ → ℝ}

attribute [local instance] EndAngles.metric

end DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

end

end

section

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {W : Type*} [MetricSpace W] [ChartedSpace ThreeSpace W] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]
  [SigmaCompactSpace W]
  {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace ThreeSpace Q]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Q] [T2Space Q]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} {H : FiniteHorn g} {angles : EndAngles H}
  {ray : EndRay H.endpoint} {d : ℕ → ℝ}

attribute [local instance] EndAngles.metric

omit [SigmaCompactSpace W] in
theorem AnnularConvergence.exists_capture_radius_subset_range
    [CompactSpace (UniformSpace.Completion angles.quotient)]
    (C : AnnularConvergence H angles ray d) {a b lambda R : ℝ}
    (ha : 0 < a) (hlambda : 0 < lambda) (ha1 : a < 1) (h1b : 1 < b) (hR : 0 < R)
    (hd : ∀ i, d i ∈ Ioc 0 ray.length)
    (hQ : ∀ i, 0 < metricScalarAt g (ray.point (d i)))
    (hscale : Tendsto (fun i => Real.sqrt
      (metricScalarAt g (ray.point (d i)) * d i ^ 2)) atTop (𝓝 lambda))
    (target : ∀ i, SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (M i))
    (F : ∀ i, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W (M i) ∞)
    (hcompare : ∀ᶠ i in atTop,
      let scaled := scaleMetric (metricScalarAt g (ray.point (d i))) (hQ i) g
      let ball := riemannianClosedBallOf scaled (ray.point (d i)) R
      ball ⊆ (F i).source ∧
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => scaled) (fun _ => target i) (F i)
        ball {0} 0 (1 / ((i : ℝ) + 2))))
    (gQ : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Q) (V : TopologicalSpace.Opens Q) (q : Q) (rK : ℝ)
    (f : ∀ i, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Q (M i) ∞)
    (herror : ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ i in atTop,
      ∀ p ∈ riemannianClosedBallOf gQ q rK, ∀ z ∈ riemannianClosedBallOf gQ q rK,
        |(riemannianEDistOf (target i) (f i p) (f i z)).toReal -
          (riemannianEDistOf gQ p z).toReal| < epsilon)
    (D : Set (ℝ × UniformSpace.Completion angles.quotient)) (hD : IsOpen D)
    (hoD : (1, (angles.classOf ray : UniformSpace.Completion angles.quotient)) ∈ D)
    (Psi : D → V) (u : ℕ → D → V)
    (hcluster : MapClusterPt Psi atTop u)
    (huK : ∀ i (x : D), (u i x : Q) ∈ riemannianClosedBallOf gQ q rK)
    (y : D → ℕ → ℝ × UniformSpace.Completion angles.quotient) (w : D → ℕ → W)
    (hy : ∀ x : D, Tendsto (y x) atTop (𝓝 (x : ℝ × UniformSpace.Completion angles.quotient)))
    (hw : ∀ x : D, ∀ᶠ i in atTop,
      (y x i, w x i) ∈ C.relation a b i ∧
      Neck.metricDistance (scaleMetric (metricScalarAt g (ray.point (d i))) (hQ i) g)
        (ray.point (d i)) (w x i) ≤ R / 16 ∧ f i (u i x) = F i (w x i)) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ R / 16 ∧
      ∀ (p : V), (p : Q) ∈ riemannianClosedBallOf gQ q rK → ∀ v : ℕ → W,
        (∀ᶠ i in atTop,
          Neck.metricDistance (scaleMetric (metricScalarAt g (ray.point (d i))) (hQ i) g)
            (ray.point (d i)) (v i) ≤ delta ∧ F i (v i) = f i p) →
        p ∈ range Psi := by
  classical
  let B := Icc a b × UniformSpace.Completion angles.quotient
  let P : B → ℝ × UniformSpace.Completion angles.quotient := fun z => (z.1.1, z.2)
  let o : ℝ × UniformSpace.Completion angles.quotient :=
    (1, (angles.classOf ray : UniformSpace.Completion angles.quotient))
  let oB : B :=
    (⟨1, ha1.le, h1b.le⟩, (angles.classOf ray : UniformSpace.Completion angles.quotient))
  have hP : Continuous P := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  let rho : B → ℝ := fun z => lambda * Metric.coneDistance o (P z)
  have hrho : Continuous rho := continuous_const.mul
    (Metric.continuous_coneDistance.comp (continuous_const.prodMk hP))
  obtain ⟨eta, heta, hetaD⟩ := hrho.exists_pos_sublevel_subset_of_unique_zero
    (fun _ => mul_nonneg hlambda.le (Real.sqrt_nonneg _)) (o := oB) (by
      intro z hz
      have heq := (Metric.coneDistance_eq_zero_iff zero_lt_one (ha.trans_le z.1.2.1)).mp
        ((mul_eq_zero.mp hz).resolve_left hlambda.ne')
      exact Prod.ext (Subtype.ext (congrArg Prod.fst heq).symm) (congrArg Prod.snd heq).symm)
    ((hD.preimage hP).mem_nhds hoD)
  let delta := min (eta / 2) (min (R / 32)
    (min (lambda / 4 * (1 - a)) (lambda / 4 * (b - 1))))
  have hdelta : 0 < delta := lt_min (by positivity)
    (lt_min (by positivity) (lt_min (mul_pos (by positivity) (by linarith))
      (mul_pos (by positivity) (by linarith))))
  have hdeta : delta < eta := (min_le_left _ _).trans_lt (by linarith)
  have hdR : delta ≤ R / 16 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith)
  have hda : delta < lambda / 2 * (1 - a) :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (by nlinarith)
  have hdb : delta < lambda / 2 * (b - 1) :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (by nlinarith)
  refine ⟨delta, hdelta, hdR, ?_⟩
  intro p hpK v hv
  have hmem : ∀ᶠ i in atTop, ∀ _p : Unit,
      dist (v i : UniformSpace.Completion W) H.endpoint / d i ∈ Icc a b := by
    filter_upwards [eventually_radial_mem_of_rescaled_distance_le H ray ha1 h1b hlambda hda hdb
      hd hQ hscale, hv] with i hi hvi
    exact fun _ => ⟨(hi (v i) hvi.1).1.le, (hi (v i) hvi.1).2.le⟩
  obtain ⟨s, z, hsz⟩ := C.exists_annular_selection ha (ha1.trans h1b) (fun i (_ : Unit) => v i) hmem
  let c : ℕ → ℝ × UniformSpace.Completion angles.quotient := fun i => P (s i ())
  let zc : ℕ → W := fun i => z i ()
  have hrel : ∀ᶠ i in atTop, (c i, zc i) ∈ C.relation a b i :=
    hsz.mono fun _ hi => (hi ()).1
  have hnear : Tendsto (fun i => dist (v i) (zc i) / d i) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun i => div_nonneg dist_nonneg (hd i).1.le)
      (hsz.mono fun _ hi => (hi ()).2.le) (C.error_zero a b ha (ha1.trans h1b))
  let Kc : Set (ℝ × UniformSpace.Completion angles.quotient) := Icc a b ×ˢ univ
  have hKc : IsCompact Kc := isCompact_Icc.prod isCompact_univ
  refine hcluster.mem_range_of_compact hKc c
    (Eventually.of_forall fun i => ⟨(s i ()).1.2, mem_univ _⟩) ?_ p ?_
  · intro x hxK hxcluster
    let l : Filter ℕ := atTop ⊓ comap c (𝓝 x)
    have hl : l ≤ atTop := inf_le_left
    have hlne : l.NeBot := neBot_inf_comap_iff_map.mpr (by
      simpa only [inf_comm] using hxcluster.clusterPt.neBot)
    let : l.NeBot := hlne
    have hcx : Tendsto c l (𝓝 x) := tendsto_iff_comap.mpr inf_le_right
    have hbound := C.rescaled_cone_distance_le_of_captured_limit ha ha1 h1b hd hQ hscale hl
      c zc v hcx (hl hrel) (hnear.mono_left hl) (hl (hv.mono fun _ hi => hi.1))
    exact hetaD (⟨x.1, hxK.1⟩, x.2) (hbound.trans_lt hdeta)
  · intro l hl hlne x hx hcx
    let : l.NeBot := hlne
    let xD : D := ⟨x, hx⟩
    have hxpos : 0 < x.1 := by
      have hxK : x ∈ Kc := hKc.isClosed.mem_of_tendsto hcx
        (hl (Eventually.of_forall fun i => ⟨(s i ()).1.2, mem_univ _⟩))
      exact ha.trans_le hxK.1.1
    have hzero := C.tendsto_rescaled_distance_of_approximated_representatives ha (ha1.trans h1b)
      hd hQ hscale hl (y xD) c (w xD) zc v ((hy xD).mono_left hl) hcx
      (hl ((hw xD).mono fun _ hi => hi.1)) (hl hrel) (hnear.mono_left hl)
    rw [(Metric.coneDistance_eq_zero_iff hxpos hxpos).mpr rfl, mul_zero] at hzero
    have hsource := DifferentialGeometry.Geometry.Metric.Convergence.tendsto_source_distance_zero_of_rescaled_distance_zero H ray hR hQ target F
      hcompare hl (w xD) v (by
        filter_upwards [hl (hw xD), hl hv] with i hi hvi
        exact ⟨hi.2.1, hvi.1.trans hdR⟩) hzero
    have hlimit := Topology.tendsto_inverse_pair_distance_of_uniform_distance_error
      (fun p z : Q => (riemannianEDistOf gQ p z).toReal)
      (fun i p z => (riemannianEDistOf (target i) p z).toReal)
      (fun i => f i) (riemannianClosedBallOf gQ q rK)
      (fun epsilon hepsilon => hl (herror epsilon hepsilon))
      (fun i => F i (w xD i)) (fun i => F i (v i))
      (fun i => (u i xD : Q)) (fun _ => (p : Q))
      (hl ((hw xD).mono fun i hi => ⟨huK i xD, hi.2.2⟩))
      (hl (hv.mono fun _ hi => ⟨hpK, hi.2.symm⟩)) hsource
    obtain ⟨m, hm, hmdist⟩ := DifferentialGeometry.Geometry.Metric.Distance.exists_metricSpace_closedBall gQ q (r := rK)
    let : MetricSpace (riemannianClosedBallOf gQ q rK) := m.replaceTopology hm.symm
    let uk : ℕ → riemannianClosedBallOf gQ q rK := fun i => ⟨u i xD, huK i xD⟩
    let pk : riemannianClosedBallOf gQ q rK := ⟨p, hpK⟩
    have huk : Tendsto uk l (𝓝 pk) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      exact hlimit.congr' (Eventually.of_forall fun i => (hmdist (uk i) pk).symm)
    have hQlim := continuous_subtype_val.continuousAt.tendsto.comp huk
    exact tendsto_subtype_rng.mpr hQlim

end DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

end

end

section

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u v q

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]
  {M : ℕ → Type v} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)]
  {Q : Type q} [TopologicalSpace Q] [ChartedSpace ThreeSpace Q]

attribute [local instance] EndAngles.metric

omit [SigmaCompactSpace W] in
theorem AnnularConvergence.exists_marked_inverse_representatives_of_metric_comparison
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} {H : FiniteHorn g} {angles : EndAngles H}
    [CompactSpace (UniformSpace.Completion angles.quotient)]
    {ray : EndRay H.endpoint} {d : ℕ → ℝ} (C : AnnularConvergence H angles ray d)
    {a b lambda R s : ℝ} (ha : 0 < a) (ha1 : a < 1) (h1b : 1 < b)
    (hR : 0 < R) (hs : 0 < s)
    (hd : ∀ i, d i ∈ Ioc 0 ray.length)
    (hQ : ∀ i, 0 < metricScalarAt g (ray.point (d i)))
    (hscale : Tendsto (fun i => Real.sqrt
      (metricScalarAt g (ray.point (d i)) * d i ^ 2)) atTop (𝓝 lambda))
    (target : ∀ i, SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (M i))
    (F : ∀ i, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W (M i) ∞)
    (f : ∀ i, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Q (M i) ∞) (K : Set Q)
    (hcompare : ∀ᶠ i in atTop,
      let scaled := scaleMetric (metricScalarAt g (ray.point (d i))) (hQ i) g
      let ball := riemannianClosedBallOf scaled (ray.point (d i)) R
      ball ⊆ (F i).source ∧
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => scaled) (fun _ => target i) (F i)
        ball {0} 0 (1 / ((i : ℝ) + 2))))
    (hcapture : ∀ᶠ i in atTop, K ⊆ (f i).source ∧
      riemannianClosedBallOf (target i) (F i (ray.point (d i))) s ⊆ (f i) '' K) :
    ∃ A : ℝ, 0 < A ∧ A ≤ R / 16 ∧ 2 * A ≤ s ∧
      ∀ x : ℝ × UniformSpace.Completion angles.quotient, x.1 ∈ Icc a b →
        lambda * Metric.coneDistance
          (1, (angles.classOf ray : UniformSpace.Completion angles.quotient)) x < A →
        ∃ (y : ℕ → ℝ × UniformSpace.Completion angles.quotient) (w : ℕ → W),
          Tendsto y atTop (𝓝 x) ∧
          (∀ᶠ i in atTop, (y i, w i) ∈ C.relation a b i ∧
            Metric.coneDistance x (y i) < C.error a b i) ∧
          ∀ᶠ i in atTop,
            Neck.metricDistance (scaleMetric (metricScalarAt g (ray.point (d i))) (hQ i) g)
              (ray.point (d i)) (w i) < A ∧
            w i ∈ (F i).source ∧ F i (w i) ∈ (f i).target ∧
            (f i).symm (F i (w i)) ∈ K ∧
            f i ((f i).symm (F i (w i))) = F i (w i) := by
  let A := min (R / 16) (s / 2)
  have hA : 0 < A := lt_min (by positivity) (by positivity)
  have hAR : A ≤ R / 16 := min_le_left _ _
  have hAs : 2 * A ≤ s := by have := min_le_right (R / 16) (s / 2); dsimp only [A]; linarith
  refine ⟨A, hA, hAR, hAs, ?_⟩
  intro x hx hxA
  obtain ⟨y, w, hy, hrel, _hlim, hnear⟩ :=
    C.exists_curvature_rescaled_marked_representatives ha ha1 h1b hd hQ hscale x hx hxA
  refine ⟨y, w, hy, hrel, ?_⟩
  filter_upwards [hcompare, hcapture, hnear] with i hcmp hcap hwi
  let scaled := scaleMetric (metricScalarAt g (ray.point (d i))) (hQ i) g
  let ball := riemannianClosedBallOf scaled (ray.point (d i)) R
  have hfinite (z z' : W) : riemannianEDistOf scaled z z' ≠ ⊤ := by
    dsimp only [scaled]
    rw [edistOf_scale, H.edist_eq_ofReal_dist]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hwA : w i ∈ riemannianClosedBallOf scaled (ray.point (d i)) A := by
    change riemannianEDistOf scaled (ray.point (d i)) (w i) ≤ ENNReal.ofReal A
    apply (ENNReal.toReal_le_toReal (hfinite _ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hA.le]
    exact hwi.le
  have hwR : w i ∈ ball := riemannianClosedBallOf_mono scaled (ray.point (d i))
    (show A ≤ R by linarith) hwA
  obtain ⟨hsource, ⟨cmp⟩⟩ := hcmp
  have heps : 1 / ((i : ℝ) + 2) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hup : ∀ z ∈ ball, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      (target i).inner (F i z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F i) z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F i) z v) ≤
        (2 : ℝ) ^ 2 * scaled.inner z v v := by
    intro z hz v
    have hh := (cmp.equivalence 0 (by simp) z hz v).2
    rw [cmp.pullback_eq 0 z hz (fun _ => v)] at hh
    have hn := metric_inner_self_nonneg scaled z v
    change (target i).inner (F i z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F i) z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F i) z v) ≤
      (1 + 1 / ((i : ℝ) + 2)) * scaled.inner z v v at hh
    nlinarith
  have hcenter : ray.point (d i) ∈ riemannianClosedBallOf scaled (ray.point (d i)) A := by
    change riemannianEDistOf scaled _ _ ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le
  have hdist := Geometry.Comparison.crossModel_edist_le_of_metric_upper scaled (target i) (F i)
    (ray.point (d i)) (L := 2) (by norm_num) hA.le
    (show 3 * A < R by linarith) hsource hup hcenter hwA
  have htball : F i (w i) ∈ riemannianClosedBallOf (target i) (F i (ray.point (d i))) s := by
    refine hdist.trans ?_
    calc ENNReal.ofReal 2 * riemannianEDistOf scaled (ray.point (d i)) (w i)
        ≤ ENNReal.ofReal 2 * ENNReal.ofReal A := mul_le_mul' le_rfl hwA
      _ = ENNReal.ofReal (2 * A) := (ENNReal.ofReal_mul (by norm_num)).symm
      _ ≤ ENNReal.ofReal s := ENNReal.ofReal_le_ofReal hAs
  obtain ⟨p, hp, heq⟩ := hcap.2 htball
  have hptarget : F i (w i) ∈ (f i).target := heq ▸ (f i).map_source (hcap.1 hp)
  have hinverse : (f i).symm (F i (w i)) = p := by
    rw [← heq]
    exact (f i).left_inv (hcap.1 hp)
  exact ⟨hwi, hsource hwR, hptarget, hinverse.symm ▸ hp, (f i).right_inv hptarget⟩

end DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

end

end


section

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {W : Type*} [MetricSpace W] [ChartedSpace ThreeSpace W] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]
  [SigmaCompactSpace W]
  {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)] [∀ i, T2Space (M i)]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} {H : FiniteHorn g} {angles : EndAngles H}
  {ray : EndRay H.endpoint} {d : ℕ → ℝ}

attribute [local instance] EndAngles.metric

omit [SigmaCompactSpace W] in
theorem AnnularConvergence.tendsto_source_distance_of_marked_representatives
    (C : AnnularConvergence H angles ray d) {a b lambda R r : ℝ}
    (ha : 0 < a) (hab : a < b) (hR : 0 < R) (hr : 0 ≤ r) (hsmall : r ≤ R / 16)
    (hd : ∀ i, d i ∈ Ioc 0 ray.length)
    (hQ : ∀ i, 0 < metricScalarAt g (ray.point (d i)))
    (hscale : Tendsto (fun i => Real.sqrt
      (metricScalarAt g (ray.point (d i)) * d i ^ 2)) atTop (𝓝 lambda))
    (target : ∀ i, SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (M i))
    (F : ∀ i, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W (M i) ∞)
    (eps : ℕ → ℝ) (heps : Tendsto eps atTop (𝓝 0))
    (hnonneg : ∀ᶠ i in atTop, 0 ≤ eps i)
    (hcompare : ∀ᶠ i in atTop,
      let scaled := scaleMetric (metricScalarAt g (ray.point (d i))) (hQ i) g
      let ball := riemannianClosedBallOf scaled (ray.point (d i)) R
      IsCompact ball ∧ ball ⊆ (F i).source ∧
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => scaled) (fun _ => target i) (F i) ball {0} 0 (eps i)))
    (x y : ℕ → ℝ × UniformSpace.Completion angles.quotient) (w z : ℕ → W)
    {x₀ y₀ : ℝ × UniformSpace.Completion angles.quotient}
    (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (hw : ∀ᶠ i in atTop, (x i, w i) ∈ C.relation a b i)
    (hz : ∀ᶠ i in atTop, (y i, z i) ∈ C.relation a b i)
    (hnear : ∀ᶠ i in atTop,
      Neck.metricDistance (scaleMetric (metricScalarAt g (ray.point (d i))) (hQ i) g)
        (ray.point (d i)) (w i) ≤ r ∧
      Neck.metricDistance (scaleMetric (metricScalarAt g (ray.point (d i))) (hQ i) g)
        (ray.point (d i)) (z i) ≤ r) :
    Tendsto (fun i => Neck.metricDistance (target i) (F i (w i)) (F i (z i))) atTop
      (𝓝 (lambda * Metric.coneDistance x₀ y₀)) := by
  let scaled := fun i => scaleMetric (metricScalarAt g (ray.point (d i))) (hQ i) g
  apply DifferentialGeometry.tendsto_metricDistance_map_of_local_comparison scaled target F (fun i => ray.point (d i))
    hR hr hsmall eps heps hnonneg
  · filter_upwards [hcompare] with i hi
    obtain ⟨cmp⟩ := hi.2.2
    refine ⟨hi.1, hi.2.1, ?_⟩
    intro y hy v
    have h := cmp.equivalence 0 (by simp) y hy v
    rw [cmp.pullback_eq 0 y hy (fun _ => v)] at h
    exact h
  · filter_upwards [hnear] with i hi
    have hfinite (v : W) : riemannianEDistOf (scaled i) (ray.point (d i)) v ≠ ⊤ := by
      dsimp only [scaled]
      rw [edistOf_scale, H.edist_eq_ofReal_dist]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    constructor
    · apply (ENNReal.toReal_le_toReal (hfinite _) ENNReal.ofReal_ne_top).mp
      rw [ENNReal.toReal_ofReal hr]
      exact hi.1
    · apply (ENNReal.toReal_le_toReal (hfinite _) ENNReal.ofReal_ne_top).mp
      rw [ENNReal.toReal_ofReal hr]
      exact hi.2
  · exact C.tendsto_curvature_scaled_distance_of_representatives ha hab hd hQ hscale x y w z
      hx hy hw hz

end DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

end

end

section

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {W : Type*} [MetricSpace W] [ChartedSpace ThreeSpace W] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]
  [SigmaCompactSpace W]
  {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)] [∀ i, T2Space (M i)]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace ThreeSpace Q]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Q] [T2Space Q] [SigmaCompactSpace Q]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} {H : FiniteHorn g} {angles : EndAngles H}
  {ray : EndRay H.endpoint} {d : ℕ → ℝ}

attribute [local instance] EndAngles.metric

omit [SigmaCompactSpace W] in
theorem AnnularConvergence.exists_local_marked_inverse_distance_family_in_ball
    [CompactSpace (UniformSpace.Completion angles.quotient)]
    (C : AnnularConvergence H angles ray d) {a b lambda R : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (h1b : 1 < b) (hR : 0 < R)
    (hd : ∀ i, d i ∈ Ioc 0 ray.length)
    (hQ : ∀ i, 0 < metricScalarAt g (ray.point (d i)))
    (hscale : Tendsto (fun i => Real.sqrt
      (metricScalarAt g (ray.point (d i)) * d i ^ 2)) atTop (𝓝 lambda))
    (target : ∀ i, SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (M i))
    (F : ∀ i, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W (M i) ∞)
    (hcompare : ∀ᶠ i in atTop,
      let scaled := scaleMetric (metricScalarAt g (ray.point (d i))) (hQ i) g
      let ball := riemannianClosedBallOf scaled (ray.point (d i)) R
      IsCompact ball ∧ ball ⊆ (F i).source ∧
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => scaled) (fun _ => target i) (F i)
        ball {0} 0 (1 / ((i : ℝ) + 2))))
    (gQ : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Q) (V U : TopologicalSpace.Opens Q)
    (hVU : V ≤ U) (q : Q) (hq : q ∈ V)
    (f : ∀ i, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Q (M i) ∞)
    (G : ℕ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U)
    (hG : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts G (gQ.restrictOpen U) (gQ.restrictOpen U))
    (hfsource : ∀ᶠ i in atTop, (U : Set Q) ⊆ (f i).source)
    (hmetric : ∀ᶠ i in atTop, ∀ (x : U) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
      (G i).inner x v w = (target i).inner (f i x)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (f i) x v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (f i) x w))
    (hbase : ∀ i, f i q = F i (ray.point (d i))) :
    ∃ A : ℝ, 0 < A ∧ A ≤ R / 16 ∧
      ∃ K : Set Q, IsCompact K ∧ K ⊆ V ∧ q ∈ K ∧
      (∃ rK : ℝ, 0 < rK ∧ K = riemannianClosedBallOf gQ q rK) ∧
      (∀ x y : V, (x : Q) ∈ K → (y : Q) ∈ K →
        riemannianEDistOf (gQ.restrictOpen V) x y = riemannianEDistOf gQ x y) ∧
      (∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ i in atTop, ∀ p ∈ K, ∀ z ∈ K,
        |(riemannianEDistOf (target i) (f i p) (f i z)).toReal -
          (riemannianEDistOf gQ p z).toReal| < epsilon) ∧
      let D := {x : ℝ × UniformSpace.Completion angles.quotient |
        x.1 ∈ Icc a b ∧ lambda * Metric.coneDistance
          (1, (angles.classOf ray : UniformSpace.Completion angles.quotient)) x < A}
      ∃ (y : D → ℕ → ℝ × UniformSpace.Completion angles.quotient) (w : D → ℕ → W),
        (∀ x : D, Tendsto (y x) atTop (𝓝 (x : ℝ × UniformSpace.Completion angles.quotient))) ∧
        (∀ x : D, ∀ᶠ i in atTop, (y x i, w x i) ∈ C.relation a b i ∧
          Metric.coneDistance x (y x i) < C.error a b i) ∧
        (∀ x : D, ∀ᶠ i in atTop,
          Neck.metricDistance (scaleMetric (metricScalarAt g (ray.point (d i))) (hQ i) g)
            (ray.point (d i)) (w x i) < A ∧
          (f i).symm (F i (w x i)) ∈ K ∧
          f i ((f i).symm (F i (w x i))) = F i (w x i)) ∧
        (∀ x z : D, Tendsto (fun i =>
          (riemannianEDistOf gQ ((f i).symm (F i (w x i))) ((f i).symm (F i (w z i)))).toReal)
          atTop (𝓝 (lambda * Metric.coneDistance (x : ℝ × UniformSpace.Completion angles.quotient)
            (z : ℝ × UniformSpace.Completion angles.quotient)))) ∧
        ∀ x : D, (x : ℝ × UniformSpace.Completion angles.quotient) =
          (1, (angles.classOf ray : UniformSpace.Completion angles.quotient)) →
          Tendsto (fun i => (riemannianEDistOf gQ ((f i).symm (F i (w x i))) q).toReal)
            atTop (𝓝 0) := by
  classical
  obtain ⟨L, hL, _hLcompact, _hLV, hKcompact, hKV, hrestricted, herror, hcapture⟩ :=
    Compactness.CheegerGromov.Pointed.Convergence.exists_uniform_local_distance_convergence_and_inverse_capture gQ V U hVU q hq target f G hG
      hfsource hmetric
  let K := riemannianClosedBallOf gQ q (L / 16)
  have hcap : ∀ᶠ i in atTop, K ⊆ (f i).source ∧
      riemannianClosedBallOf (target i) (F i (ray.point (d i))) (L / 64) ⊆ (f i) '' K := by
    filter_upwards [hcapture] with i hi
    refine ⟨hi.1, ?_⟩
    intro z hz
    have hz' : z ∈ riemannianClosedBallOf (target i) (f i q) (L / 64) := by rwa [hbase i]
    obtain ⟨_, hmem, heq⟩ := hi.2 z hz'
    exact ⟨(f i).symm z, hmem, heq⟩
  obtain ⟨A, hA, hAR, _hAs, hselect⟩ :=
    C.exists_marked_inverse_representatives_of_metric_comparison ha ha1 h1b hR (by positivity : 0 < L / 64)
      hd hQ hscale target F f K (hcompare.mono fun i hi => hi.2) hcap
  have hqK : q ∈ K := by
    change riemannianEDistOf gQ q q ≤ ENNReal.ofReal (L / 16)
    rw [riemannianEDistOf_self]
    exact bot_le
  refine ⟨A, hA, hAR, K, hKcompact, hKV, hqK, ⟨L / 16, by positivity, rfl⟩,
    hrestricted, herror, ?_⟩
  let D := {x : ℝ × UniformSpace.Completion angles.quotient |
    x.1 ∈ Icc a b ∧ lambda * Metric.coneDistance
      (1, (angles.classOf ray : UniformSpace.Completion angles.quotient)) x < A}
  have hchoose := fun x : D => hselect x x.property.1 x.property.2
  choose y w hy hrel hinv using hchoose
  have heps : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 2)) atTop (𝓝 0) := by
    have hc : Tendsto (fun i : ℕ => (i : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
    have h : Tendsto (fun i : ℕ => ((i : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hc
    simpa only [one_div] using h
  refine ⟨y, w, hy, hrel, ?_, ?_, ?_⟩
  · intro x
    filter_upwards [hinv x] with i hi
    exact ⟨hi.1, hi.2.2.2.1, hi.2.2.2.2⟩
  · intro x z
    have hsourceDist := C.tendsto_source_distance_of_marked_representatives ha (ha1.trans h1b)
      hR hA.le hAR hd hQ hscale target F (fun i => 1 / ((i : ℝ) + 2)) heps
      (Eventually.of_forall fun _ => by positivity) hcompare (y x) (y z) (w x) (w z)
      (hy x) (hy z) ((hrel x).mono fun _ h => h.1) ((hrel z).mono fun _ h => h.1)
      (by filter_upwards [hinv x, hinv z] with i hx hz; exact ⟨hx.1.le, hz.1.le⟩)
    exact Topology.tendsto_inverse_pair_distance_of_uniform_distance_error
      (fun p q => (riemannianEDistOf gQ p q).toReal)
      (fun i p q => (riemannianEDistOf (target i) p q).toReal) (fun i => f i) K herror
      (fun i => F i (w x i)) (fun i => F i (w z i))
      (fun i => (f i).symm (F i (w x i))) (fun i => (f i).symm (F i (w z i)))
      ((hinv x).mono fun _ h => ⟨h.2.2.2.1, h.2.2.2.2⟩)
      ((hinv z).mono fun _ h => ⟨h.2.2.2.1, h.2.2.2.2⟩) hsourceDist
  · intro x hxbase
    let o : ℝ × UniformSpace.Completion angles.quotient :=
      (1, (angles.classOf ray : UniformSpace.Completion angles.quotient))
    have hbaseRel : ∀ᶠ i in atTop, (o, ray.point (d i)) ∈ C.relation a b i := by
      filter_upwards [C.annuli a b ha (ha1.trans h1b)] with i hi
      exact hi.2.2.2.2.2.2 ha1 h1b
    have hsourceDist := C.tendsto_source_distance_of_marked_representatives ha (ha1.trans h1b)
      hR hA.le hAR hd hQ hscale target F (fun i => 1 / ((i : ℝ) + 2)) heps
      (Eventually.of_forall fun _ => by positivity) hcompare (y x) (fun _ => o)
      (w x) (fun i => ray.point (d i)) (hy x) tendsto_const_nhds
      ((hrel x).mono fun _ h => h.1) hbaseRel
      (by
        filter_upwards [hinv x] with i hi
        refine ⟨hi.1.le, ?_⟩
        simpa only [Neck.metricDistance, riemannianEDistOf_self, ENNReal.toReal_zero] using hA.le)
    have hzero : Metric.coneDistance (x : ℝ × UniformSpace.Completion angles.quotient) o = 0 := by
      rw [hxbase]
      change Metric.coneDistance (1, _) (1, _) = 0
      norm_num [Metric.coneDistance, min_eq_right Real.pi_pos.le]
    rw [hzero, mul_zero] at hsourceDist
    exact Topology.tendsto_inverse_pair_distance_of_uniform_distance_error
      (fun p q => (riemannianEDistOf gQ p q).toReal)
      (fun i p q => (riemannianEDistOf (target i) p q).toReal) (fun i => f i) K herror
      (fun i => F i (w x i)) (fun i => F i (ray.point (d i)))
      (fun i => (f i).symm (F i (w x i))) (fun _ => q)
      ((hinv x).mono fun _ h => ⟨h.2.2.2.1, h.2.2.2.2⟩)
      (Eventually.of_forall fun i => ⟨hqK, hbase i⟩) hsourceDist

end DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

end

end

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {W : Type*} [MetricSpace W] [ChartedSpace ThreeSpace W] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]
  [SigmaCompactSpace W]
  {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)] [∀ i, T2Space (M i)]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace ThreeSpace Q]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Q] [T2Space Q] [SigmaCompactSpace Q]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} {H : FiniteHorn g} {angles : EndAngles H}
  {ray : EndRay H.endpoint} {d : ℕ → ℝ}

attribute [local instance] EndAngles.metric

omit [SigmaCompactSpace W] in
theorem AnnularConvergence.exists_marked_local_cone_embedding_of_local_metric_limit
    [CompactSpace (UniformSpace.Completion angles.quotient)]
    (C : AnnularConvergence H angles ray d) {a b lambda R : ℝ}
    (ha : 0 < a) (hlambda : 0 < lambda) (ha1 : a < 1) (h1b : 1 < b) (hR : 0 < R)
    (hd : ∀ i, d i ∈ Ioc 0 ray.length)
    (hQ : ∀ i, 0 < metricScalarAt g (ray.point (d i)))
    (hscale : Tendsto (fun i => Real.sqrt
      (metricScalarAt g (ray.point (d i)) * d i ^ 2)) atTop (𝓝 lambda))
    (target : ∀ i, SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (M i))
    (F : ∀ i, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W (M i) ∞)
    (hcompare : ∀ᶠ i in atTop,
      let scaled := scaleMetric (metricScalarAt g (ray.point (d i))) (hQ i) g
      let ball := riemannianClosedBallOf scaled (ray.point (d i)) R
      IsCompact ball ∧ ball ⊆ (F i).source ∧
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => scaled) (fun _ => target i) (F i)
        ball {0} 0 (1 / ((i : ℝ) + 2))))
    (gQ : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Q) (V U : TopologicalSpace.Opens Q)
    (hVU : V ≤ U) (q : Q) (hq : q ∈ V)
    (f : ∀ i, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Q (M i) ∞)
    (G : ℕ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U)
    (hG : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts G (gQ.restrictOpen U) (gQ.restrictOpen U))
    (hfsource : ∀ᶠ i in atTop, (U : Set Q) ⊆ (f i).source)
    (hmetric : ∀ᶠ i in atTop, ∀ (x : U) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
      (G i).inner x v w = (target i).inner (f i x)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (f i) x v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (f i) x w))
    (hbase : ∀ i, f i q = F i (ray.point (d i))) :
    ∃ A : ℝ, 0 < A ∧ A ≤ R / 16 ∧
      ∃ K : Set Q, IsCompact K ∧ K ⊆ V ∧
      (∃ rK : ℝ, 0 < rK ∧ K = riemannianClosedBallOf gQ q rK) ∧
      (∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ i in atTop, ∀ p ∈ K, ∀ z ∈ K,
        |(riemannianEDistOf (target i) (f i p) (f i z)).toReal -
          (riemannianEDistOf gQ p z).toReal| < epsilon) ∧
      ∃ D : Set (ℝ × UniformSpace.Completion angles.quotient), IsOpen D ∧
        (1, (angles.classOf ray : UniformSpace.Completion angles.quotient)) ∈ D ∧
        (∀ x ∈ D, x.1 ∈ Ioo a b) ∧
        ∃ (Psi : D → V) (u : ℕ → D → V)
          (y : D → ℕ → ℝ × UniformSpace.Completion angles.quotient) (w : D → ℕ → W),
          Topology.IsEmbedding Psi ∧ MapClusterPt Psi atTop u ∧
          (∀ x : D, (Psi x : Q) ∈ K) ∧
          (∀ i (x : D), (u i x : Q) ∈ K) ∧
          (∀ x : D, (x : ℝ × UniformSpace.Completion angles.quotient) =
            (1, (angles.classOf ray : UniformSpace.Completion angles.quotient)) → (Psi x : Q) = q) ∧
          (∀ x z : D, (riemannianEDistOf (gQ.restrictOpen V) (Psi x) (Psi z)).toReal =
            lambda * Metric.coneDistance (x : ℝ × UniformSpace.Completion angles.quotient)
              (z : ℝ × UniformSpace.Completion angles.quotient)) ∧
          (∀ x : D, Tendsto (y x) atTop (𝓝 (x : ℝ × UniformSpace.Completion angles.quotient))) ∧
          ∀ x : D, ∀ᶠ i in atTop,
            (y x i, w x i) ∈ C.relation a b i ∧
            Neck.metricDistance (scaleMetric (metricScalarAt g (ray.point (d i))) (hQ i) g)
              (ray.point (d i)) (w x i) < A ∧
            (u i x : Q) = (f i).symm (F i (w x i)) ∧
            f i (u i x) = F i (w x i) := by
  classical
  obtain ⟨A, hA, hAR, K, hK, hKV, hqK, ⟨rK, hrK, hKrK⟩,
      hrestrict, herror, y0, w0, hy0, hrel0, hinv0, hpair0, hbase0⟩ :=
    C.exists_local_marked_inverse_distance_family_in_ball ha ha1 h1b hR hd hQ hscale
      target F hcompare gQ V U hVU q hq f G hG hfsource hmetric hbase
  subst K
  let K := riemannianClosedBallOf gQ q rK
  let o : ℝ × UniformSpace.Completion angles.quotient :=
    (1, (angles.classOf ray : UniformSpace.Completion angles.quotient))
  let D0 := {x : ℝ × UniformSpace.Completion angles.quotient |
    x.1 ∈ Icc a b ∧ lambda * Metric.coneDistance o x < A}
  let D := {x : ℝ × UniformSpace.Completion angles.quotient |
    x.1 ∈ Ioo a b ∧ lambda * Metric.coneDistance o x < A}
  have hDopen : IsOpen D := (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_lt (continuous_const.mul (Metric.continuous_coneDistance.comp
      (continuous_const.prodMk continuous_id))) continuous_const)
  have hoD : o ∈ D := by
    refine ⟨⟨ha1, h1b⟩, ?_⟩
    have hozero : Metric.coneDistance o o = 0 :=
      (Metric.coneDistance_eq_zero_iff zero_lt_one zero_lt_one).mpr rfl
    simpa only [hozero, mul_zero] using hA
  let incD : D → D0 := fun x => ⟨x.1, ⟨⟨x.2.1.1.le, x.2.1.2.le⟩, x.2.2⟩⟩
  let y := fun x : D => y0 (incD x)
  let w := fun x : D => w0 (incD x)
  obtain ⟨m, hm, hmdist⟩ := DifferentialGeometry.Geometry.Metric.Distance.exists_metricSpace_closedBall gQ q (r := rK)
  let : MetricSpace K := m.replaceTopology hm.symm
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let qK : K := ⟨q, hqK⟩
  let uK : ℕ → D → K := fun i x =>
    if h : (f i).symm (F i (w x i)) ∈ K then ⟨(f i).symm (F i (w x i)), h⟩ else qK
  have huK (x : D) : ∀ᶠ i in atTop,
      (uK i x : Q) = (f i).symm (F i (w x i)) := by
    filter_upwards [hinv0 (incD x)] with i hi
    have hmem : (f i).symm (F i (w x i)) ∈ K := hi.2.1
    dsimp only [uK]
    rw [dite_eq_left hmem]
  have hdistK (x z : K) : dist x z = (riemannianEDistOf gQ x z).toReal := hmdist x z
  have hpair (x z : D) : Tendsto (fun i => dist (uK i x) (uK i z)) atTop
      (𝓝 (lambda * Metric.coneDistance (x : ℝ × UniformSpace.Completion angles.quotient)
        (z : ℝ × UniformSpace.Completion angles.quotient))) := by
    apply (hpair0 (incD x) (incD z)).congr'
    filter_upwards [huK x, huK z] with i hx hz
    rw [hdistK, hx, hz]
  let oD : D := ⟨o, hoD⟩
  have hbaseK : Tendsto (fun i => dist (uK i oD) qK) atTop (𝓝 0) := by
    apply (hbase0 (incD oD) rfl).congr'
    filter_upwards [huK oD] with i hi
    rw [hdistK, hi]
  obtain ⟨PK, hPKcluster, hPKemb, hPKbase, hPKmetric⟩ :=
    Metric.exists_marked_cone_embedding_of_compact_pair_limits ha hlambda D
      (fun x hx => ⟨hx.1.1.le, hx.1.2.le⟩) uK hpair oD qK hbaseK
  let inc : K → V := fun x => ⟨x.1, hKV x.2⟩
  have hincCont : Continuous inc := continuous_subtype_val.subtype_mk _
  have hincEmb : Topology.IsEmbedding inc :=
    Topology.IsEmbedding.of_comp hincCont continuous_subtype_val Topology.IsEmbedding.subtypeVal
  let Psi : D → V := inc ∘ PK
  let u : ℕ → D → V := fun i x => inc (uK i x)
  have hmap : Continuous (fun p : D → K => fun x => inc (p x)) :=
    continuous_pi fun x => hincCont.comp (continuous_apply x)
  refine ⟨A, hA, hAR, K, hK, hKV, ⟨rK, hrK, rfl⟩, herror, D, hDopen, hoD, fun _ hx => hx.1,
    Psi, u, y, w, hincEmb.comp hPKemb, hPKcluster.continuousAt_comp hmap.continuousAt,
    fun x => (PK x).2, fun i x => (uK i x).2, ?_, ?_, fun x => hy0 (incD x), ?_⟩
  · intro x hx
    have heq : x = oD := Subtype.ext hx
    subst x
    exact congrArg (fun z : K => (z : Q)) hPKbase
  · intro x z
    rw [hrestrict (Psi x) (Psi z) (PK x).2 (PK z).2]
    exact (hdistK (PK x) (PK z)).symm.trans (hPKmetric x z)
  · intro x
    filter_upwards [hrel0 (incD x), huK x, hinv0 (incD x)] with i hrel hu hinv
    refine ⟨hrel.1, hinv.1, hu, ?_⟩
    change f i ((uK i x : K) : Q) = F i (w x i)
    rw [hu]
    exact hinv.2.2

end DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn
end

section

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u v
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  RealizedFiniteHorn.metricSpace RealizedFiniteHorn.charted RealizedFiniteHorn.smooth
  RealizedFiniteHorn.sigmaCompact

theorem RealizedFiniteHorn.exists_original_source_forward_inverse_capture
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (H : RealizedFiniteHorn X.toFlowSequence)
    (ray : Geometry.EndRay H.horn.endpoint) (d : ℕ → ℝ) (N : ℕ)
    (j psi nseq : ℕ → ℕ) (hpsi : StrictMono psi)
    (hQ : ∀ n, 0 < metricScalarAt H.metric (ray.point (d (N + n))))
    {R : ℝ} (hR : 0 < R)
    (hcompact : ∀ n, IsCompact (riemannianClosedBallOf
      (scaleMetric (metricScalarAt H.metric (ray.point (d (N + n)))) (hQ n) H.metric)
      (ray.point (d (N + n))) R))
    (hdiagonal : ∀ i n : ℕ, n ≤ i →
      let scaled := scaleMetric (metricScalarAt H.metric (ray.point (d (N + n)))) (hQ n) H.metric
      let ball := riemannianClosedBallOf scaled (ray.point (d (N + n))) R
      ball ⊆ (H.maps (j i)).source ∧
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => scaled)
        (fun _ => scaleMetric (metricScalarAt H.metric (ray.point (d (N + n)))) (hQ n)
          ((X.term (H.subseq (j i))).S.metric 0)) (H.maps (j i)) ball {0} i
            (1 / ((i : ℝ) + 2))))
    {Q : Type v} [TopologicalSpace Q] [ChartedSpace ThreeSpace Q] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Q]
    [T2Space Q] [SigmaCompactSpace Q]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Q) (V U : TopologicalSpace.Opens Q)
    (hVU : V ≤ U) (q : Q) (hq : q ∈ V)
    (f : ∀ k, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Q (X.term (H.subseq (j (psi (nseq k))))).M ∞)
    (G : ℕ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U)
    (hG : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts G (g.restrictOpen U) (g.restrictOpen U))
    (hsource : ∀ᶠ k in atTop, (U : Set Q) ⊆ (f k).source)
    (hmetric : ∀ᶠ k in atTop, ∀ (x : U) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
      (G k).inner x v w =
        (scaleMetric (metricScalarAt H.metric (ray.point (d (N + nseq k)))) (hQ (nseq k))
          ((X.term (H.subseq (j (psi (nseq k))))).S.metric 0)).inner (f k x)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (f k) x v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (f k) x w))
    (hbase : ∀ k, f k q = H.maps (j (psi (nseq k))) (ray.point (d (N + nseq k)))) :
    ∃ r : ℝ, 0 < r ∧ IsCompact (riemannianClosedBallOf g q r) ∧
      riemannianClosedBallOf g q r ⊆ V ∧
      ∀ᶠ k in atTop, ∀ p ∈ riemannianClosedBallOf g q r,
        f k p ∈ (H.maps (j (psi (nseq k)))).target ∧
        (H.maps (j (psi (nseq k)))).symm (f k p) ∈
          riemannianClosedBallOf
            (scaleMetric (metricScalarAt H.metric (ray.point (d (N + nseq k)))) (hQ (nseq k))
              H.metric) (ray.point (d (N + nseq k))) (R / 32) ∧
        riemannianEDistOf
          (scaleMetric (metricScalarAt H.metric (ray.point (d (N + nseq k)))) (hQ (nseq k))
            H.metric) (ray.point (d (N + nseq k)))
            ((H.maps (j (psi (nseq k)))).symm (f k p)) < ENNReal.ofReal (R / 16) ∧
        H.maps (j (psi (nseq k))) ((H.maps (j (psi (nseq k)))).symm (f k p)) = f k p := by
  let target := fun k => scaleMetric
    (metricScalarAt H.metric (ray.point (d (N + nseq k)))) (hQ (nseq k))
      ((X.term (H.subseq (j (psi (nseq k))))).S.metric 0)
  obtain ⟨R0, hR0, hR0compact, hR0V, hKcompact, hKV, _, hdist, _⟩ :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.exists_uniform_local_distance_convergence_and_inverse_capture g V U hVU q hq
      target f G hG hsource hmetric
  let r : ℝ := min (R0 / 16) (R / 512)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrR0 : r ≤ R0 / 16 := min_le_left _ _
  have hrR : r ≤ R / 512 := min_le_right _ _
  have hsub : riemannianClosedBallOf g q r ⊆ riemannianClosedBallOf g q (R0 / 16) :=
    riemannianClosedBallOf_mono g q hrR0
  have hqc : q ∈ riemannianClosedBallOf g q (R0 / 16) := by
    change riemannianEDistOf g q q ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le
  refine ⟨r, hr, hKcompact.of_isClosed_subset
    (isClosed_le (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist g q) continuous_const) hsub,
    hsub.trans hKV, ?_⟩
  filter_upwards [hdist (R / 512) (by positivity)] with k hk
  intro p hp
  have hpair := hk q hqc p (hsub hp)
  have hdp : (riemannianEDistOf g q p).toReal ≤ r :=
    ENNReal.toReal_le_of_le_ofReal hr.le hp
  have hsourceDist : riemannianEDistOf (target k) (f k q) (f k p) ≤
      ENNReal.ofReal (R / 128) := by
    let _ : ConnectedSpace (X.term (H.subseq (j (psi (nseq k))))).M :=
      X.connected (H.subseq (j (psi (nseq k))))
    have hfinite := riemannianEDistOf_ne_top (target k) (f k q) (f k p)
    rw [← ENNReal.ofReal_toReal hfinite]
    apply ENNReal.ofReal_le_ofReal
    have hu := (abs_lt.mp hpair).2
    linarith
  let hornMetric := scaleMetric
    (metricScalarAt H.metric (ray.point (d (N + nseq k)))) (hQ (nseq k)) H.metric
  let center := ray.point (d (N + nseq k))
  let Hmap := H.maps (j (psi (nseq k)))
  have hsmallsub : riemannianClosedBallOf hornMetric center (R / 32) ⊆
      riemannianClosedBallOf hornMetric center R := riemannianClosedBallOf_mono _ _ (by linarith)
  have hcpt : IsCompact (riemannianClosedBallOf hornMetric center (R / 32)) :=
    (hcompact (nseq k)).of_isClosed_subset
      (isClosed_le (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist hornMetric center)
        continuous_const) hsmallsub
  obtain ⟨hHsource, ⟨cmp⟩⟩ := hdiagonal (psi (nseq k)) (nseq k) (hpsi.id_le _)
  have hHsource' : riemannianClosedBallOf hornMetric center (R / 32) ⊆ Hmap.source :=
    hsmallsub.trans hHsource
  have heps : 1 / ((psi (nseq k) : ℝ) + 2) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
    linarith [Nat.cast_nonneg (α := ℝ) (psi (nseq k))]
  have hlower : ∀ z ∈ riemannianClosedBallOf hornMetric center (R / 32),
      ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z, hornMetric.inner z v v ≤
        (2 : ℝ) ^ 2 * (target k).inner (Hmap z)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Hmap z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Hmap z v) := by
    intro z hz v
    have hzbig := hsmallsub hz
    have hcmp := (cmp.equivalence 0 (by simp) z hzbig v).1
    rw [cmp.pullback_eq 0 z hzbig (fun _ => v)] at hcmp
    have hv := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg hornMetric z v
    have htarget := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg (target k) (Hmap z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Hmap z v)
    change (1 - 1 / ((psi (nseq k) : ℝ) + 2)) * hornMetric.inner z v v ≤
      (target k).inner (Hmap z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Hmap z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Hmap z v) at hcmp
    nlinarith
  have hcapture := DifferentialGeometry.Geometry.Comparison.PartialDiffeomorph.closedBall_subset_image_closedBall_of_metric_lower hornMetric (target k)
    Hmap center (R := R / 32) (L := 2) (r := R / 128) (by positivity) (by norm_num)
      (by linarith) hcpt hHsource' hlower
  have hsourceDist' : f k p ∈ riemannianClosedBallOf (target k) (Hmap center) (R / 128) := by
    change riemannianEDistOf (target k) (Hmap center) (f k p) ≤ _
    simpa only [Hmap, center, hbase k] using hsourceDist
  obtain ⟨w, hw, hwp⟩ := hcapture hsourceDist'
  have hwsource := hHsource' hw
  have htarget : f k p ∈ Hmap.target := hwp ▸ Hmap.map_source hwsource
  have hinv : Hmap.symm (f k p) = w := by
    rw [← hwp]
    exact Hmap.left_inv hwsource
  refine ⟨htarget, hinv ▸ hw, ?_, Hmap.right_inv htarget⟩
  change riemannianEDistOf hornMetric center (Hmap.symm (f k p)) < _
  rw [hinv]
  exact hw.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

section

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u v
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  RealizedFiniteHorn.metricSpace RealizedFiniteHorn.charted RealizedFiniteHorn.smooth
  RealizedFiniteHorn.sigmaCompact DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndAngles.metric

theorem RealizedFiniteHorn.range_mem_nhds_of_marked_original_source_inverse_family
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (H : RealizedFiniteHorn X.toFlowSequence)
    (angles : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndAngles H.horn) [CompactSpace (UniformSpace.Completion angles.quotient)]
    (ray : Geometry.EndRay H.horn.endpoint) (d : ℕ → ℝ) (N : ℕ)
    (C : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.AnnularConvergence H.horn angles ray d)
    (hd : ∀ i, d i ∈ Ioc 0 ray.length)
    (j psi nseq : ℕ → ℕ) (hpsi : StrictMono psi) (hnseq : StrictMono nseq)
    (hQ : ∀ n, 0 < metricScalarAt H.metric (ray.point (d (N + n))))
    {a b lambda R : ℝ} (ha : 0 < a) (hlambda : 0 < lambda)
    (ha1 : a < 1) (h1b : 1 < b) (hR : 0 < R)
    (hscale : Tendsto (fun k => Real.sqrt
      (metricScalarAt H.metric (ray.point (d (N + nseq k))) * d (N + nseq k) ^ 2))
      atTop (𝓝 lambda))
    (hcompact : ∀ n, IsCompact (riemannianClosedBallOf
      (scaleMetric (metricScalarAt H.metric (ray.point (d (N + n)))) (hQ n) H.metric)
      (ray.point (d (N + n))) R))
    (hdiagonal : ∀ i n : ℕ, n ≤ i →
      let scaled := scaleMetric (metricScalarAt H.metric (ray.point (d (N + n)))) (hQ n) H.metric
      let ball := riemannianClosedBallOf scaled (ray.point (d (N + n))) R
      ball ⊆ (H.maps (j i)).source ∧
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => scaled)
        (fun _ => scaleMetric (metricScalarAt H.metric (ray.point (d (N + n)))) (hQ n)
          ((X.term (H.subseq (j i))).S.metric 0)) (H.maps (j i)) ball {0} i
            (1 / ((i : ℝ) + 2))))
    {Q : Type v} [TopologicalSpace Q] [ChartedSpace ThreeSpace Q] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Q]
    [T2Space Q] [SigmaCompactSpace Q]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Q) (V U : TopologicalSpace.Opens Q)
    (hVU : V ≤ U) (q : Q) (hq : q ∈ V)
    (f : ∀ k, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Q (X.term (H.subseq (j (psi (nseq k))))).M ∞)
    (G : ℕ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U)
    (hG : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts G (g.restrictOpen U) (g.restrictOpen U))
    (hsource : ∀ᶠ k in atTop, (U : Set Q) ⊆ (f k).source)
    (hmetric : ∀ᶠ k in atTop, ∀ (x : U) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
      (G k).inner x v w =
        (scaleMetric (metricScalarAt H.metric (ray.point (d (N + nseq k)))) (hQ (nseq k))
          ((X.term (H.subseq (j (psi (nseq k))))).S.metric 0)).inner (f k x)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (f k) x v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (f k) x w))
    (hbase : ∀ k, f k q = H.maps (j (psi (nseq k))) (ray.point (d (N + nseq k))))
    (rK : ℝ) (hrK : 0 < rK) (hKV : riemannianClosedBallOf g q rK ⊆ V)
    (herror : ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ k in atTop,
      ∀ p ∈ riemannianClosedBallOf g q rK, ∀ z ∈ riemannianClosedBallOf g q rK,
        |(riemannianEDistOf
          (scaleMetric (metricScalarAt H.metric (ray.point (d (N + nseq k)))) (hQ (nseq k))
            ((X.term (H.subseq (j (psi (nseq k))))).S.metric 0)) (f k p) (f k z)).toReal -
            (riemannianEDistOf g p z).toReal| < epsilon)
    (D : Set (ℝ × UniformSpace.Completion angles.quotient)) (hD : IsOpen D)
    (hoD : (1, (angles.classOf ray : UniformSpace.Completion angles.quotient)) ∈ D)
    (Psi : D → V) (u : ℕ → D → V) (hcluster : MapClusterPt Psi atTop u)
    (huK : ∀ k (x : D), (u k x : Q) ∈ riemannianClosedBallOf g q rK)
    (y : D → ℕ → ℝ × UniformSpace.Completion angles.quotient) (w : D → ℕ → H.space)
    (hy : ∀ x : D, Tendsto (y x) atTop (𝓝 (x : ℝ × UniformSpace.Completion angles.quotient)))
    (hw : ∀ x : D, ∀ᶠ k in atTop,
      (y x k, w x k) ∈ C.relation a b (N + nseq k) ∧
      DifferentialGeometry.Geometry.Neck.metricDistance (scaleMetric (metricScalarAt H.metric (ray.point (d (N + nseq k))))
        (hQ (nseq k)) H.metric) (ray.point (d (N + nseq k))) (w x k) ≤ R / 16 ∧
      f k (u k x) = H.maps (j (psi (nseq k))) (w x k)) :
    range (fun x => (Psi x : Q)) ∈ 𝓝 q := by
  let index : ℕ → ℕ := fun k => N + nseq k
  have hindex : StrictMono index := fun k l hkl => Nat.add_lt_add_left (hnseq hkl) N
  let Cs := C.compSubseq index hindex
  let target := fun k => scaleMetric
    (metricScalarAt H.metric (ray.point (d (N + nseq k)))) (hQ (nseq k))
      ((X.term (H.subseq (j (psi (nseq k))))).S.metric 0)
  let scaledHorn : ℕ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel H.space := fun n =>
    scaleMetric (metricScalarAt H.metric (ray.point (d (N + n)))) (hQ n) H.metric
  let center : ℕ → H.space := fun n => ray.point (d (N + n))
  have hcompare : ∀ᶠ k in atTop,
      let scaled := scaledHorn (nseq k)
      let ball := riemannianClosedBallOf scaled (center (nseq k)) R
      ball ⊆ (H.maps (j (psi (nseq k)))).source ∧
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => scaled) (fun _ => target k)
        (H.maps (j (psi (nseq k)))) ball {0} 0 (1 / ((k : ℝ) + 2))) := by
    apply Eventually.of_forall
    intro k
    have pair := hdiagonal (psi (nseq k)) (nseq k) (hpsi.id_le _)
    have heps : 1 / ((psi (nseq k) : ℝ) + 2) ≤ 1 / ((k : ℝ) + 2) := by
      apply one_div_le_one_div_of_le
        (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (by norm_num : (0 : ℝ) < 2))
      have hik : k ≤ psi (nseq k) := (hnseq.id_le k).trans (hpsi.id_le _)
      exact add_le_add (show (k : ℝ) ≤ (psi (nseq k) : ℝ) from Nat.cast_le.mpr hik)
        (le_rfl : (2 : ℝ) ≤ 2)
    exact ⟨pair.1, pair.2.map (fun cmp =>
      cmp.mono (subset_refl _) (Nat.zero_le _) heps)⟩
  obtain ⟨delta, hdelta, _, honto⟩ := Cs.exists_capture_radius_subset_range ha hlambda ha1 h1b hR
    (fun k => hd (N + nseq k)) (fun k => hQ (nseq k)) hscale target
    (fun k => H.maps (j (psi (nseq k)))) hcompare g V q rK f herror D hD hoD
    Psi u hcluster huK y w hy hw
  let R' := min R (16 * delta)
  have hR' : 0 < R' := lt_min hR (mul_pos (by norm_num) hdelta)
  have hsub (n : ℕ) : riemannianClosedBallOf (scaledHorn n) (center n) R' ⊆
      riemannianClosedBallOf (scaledHorn n) (center n) R :=
    riemannianClosedBallOf_mono _ _ (min_le_left _ _)
  have hcompact' (n : ℕ) : IsCompact (riemannianClosedBallOf (scaledHorn n) (center n) R') :=
    (hcompact n).of_isClosed_subset
      (isClosed_le (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist _ _) continuous_const) (hsub n)
  have hdiagonal' (i n : ℕ) (hni : n ≤ i) :=
    let pair := hdiagonal i n hni
    And.intro ((hsub n).trans pair.1)
      (pair.2.map (fun cmp => cmp.mono (hsub n) le_rfl le_rfl))
  obtain ⟨r0, hr0, _, _, hforward⟩ := H.exists_original_source_forward_inverse_capture X ray d N
    j psi nseq hpsi hQ hR' hcompact' hdiagonal' g V U hVU q hq f G hG hsource hmetric hbase
  let r := min r0 rK
  have hr : 0 < r := lt_min hr0 hrK
  have hballopen : IsOpen (riemannianBallOf g q r) :=
    isOpen_lt (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist g q) continuous_const
  have hqball : q ∈ riemannianBallOf g q r := by
    change riemannianEDistOf g q q < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  apply Filter.mem_of_superset (hballopen.mem_nhds hqball)
  intro p hp
  have hpr : p ∈ riemannianClosedBallOf g q r := by
    change riemannianEDistOf g q p ≤ ENNReal.ofReal r
    exact (show riemannianEDistOf g q p < ENNReal.ofReal r from hp).le
  have hp0 : p ∈ riemannianClosedBallOf g q r0 :=
    riemannianClosedBallOf_mono g q (min_le_left r0 rK) hpr
  have hpK : p ∈ riemannianClosedBallOf g q rK :=
    riemannianClosedBallOf_mono g q (min_le_right r0 rK) hpr
  let pV : V := ⟨p, hKV hpK⟩
  let v : ℕ → H.space := fun k => (H.maps (j (psi (nseq k)))).symm (f k p)
  have hv : ∀ᶠ k in atTop,
      DifferentialGeometry.Geometry.Neck.metricDistance (scaledHorn (nseq k)) (center (nseq k)) (v k) ≤ delta ∧
        H.maps (j (psi (nseq k))) (v k) = f k pV := by
    filter_upwards [hforward] with k hk
    have hkp := hk p hp0
    have hb : DifferentialGeometry.Geometry.Neck.metricDistance (scaledHorn (nseq k)) (center (nseq k)) (v k) ≤ R' / 32 :=
      ENNReal.toReal_le_of_le_ofReal (div_nonneg hR'.le (by norm_num)) hkp.2.1
    refine ⟨hb.trans ?_, hkp.2.2.2⟩
    have hh : R' ≤ 16 * delta := min_le_right _ _
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 32)).2
    exact hh.trans ((mul_le_mul_of_nonneg_right (by norm_num : (16 : ℝ) ≤ 32)
      hdelta.le).trans_eq (mul_comm 32 delta))
  obtain ⟨x, hx⟩ := honto pV hpK v hv
  exact ⟨x, congrArg (fun z : V => (z : Q)) hx⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

section

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u v
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  RealizedFiniteHorn.metricSpace RealizedFiniteHorn.charted RealizedFiniteHorn.smooth
  RealizedFiniteHorn.sigmaCompact DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndAngles.metric

theorem RealizedFiniteHorn.exists_marked_original_source_local_cone_embedding
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (H : RealizedFiniteHorn X.toFlowSequence)
    (angles : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndAngles H.horn) [CompactSpace (UniformSpace.Completion angles.quotient)]
    (ray : Geometry.EndRay H.horn.endpoint) (d : ℕ → ℝ) (N : ℕ)
    (C : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.AnnularConvergence H.horn angles ray d)
    (hd : ∀ i, d i ∈ Ioc 0 ray.length)
    (j psi nseq : ℕ → ℕ) (hpsi : StrictMono psi) (hnseq : StrictMono nseq)
    (hQ : ∀ n, 0 < metricScalarAt H.metric (ray.point (d (N + n))))
    {a b lambda R : ℝ} (ha : 0 < a) (hlambda : 0 < lambda)
    (ha1 : a < 1) (h1b : 1 < b) (hR : 0 < R)
    (hscale : Tendsto (fun k => Real.sqrt
      (metricScalarAt H.metric (ray.point (d (N + nseq k))) * d (N + nseq k) ^ 2))
      atTop (𝓝 lambda))
    (hcompact : ∀ n, IsCompact (riemannianClosedBallOf
      (scaleMetric (metricScalarAt H.metric (ray.point (d (N + n)))) (hQ n) H.metric)
      (ray.point (d (N + n))) R))
    (hdiagonal : ∀ i n : ℕ, n ≤ i →
      let scaled := scaleMetric (metricScalarAt H.metric (ray.point (d (N + n)))) (hQ n) H.metric
      let ball := riemannianClosedBallOf scaled (ray.point (d (N + n))) R
      ball ⊆ (H.maps (j i)).source ∧
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => scaled)
        (fun _ => scaleMetric (metricScalarAt H.metric (ray.point (d (N + n)))) (hQ n)
          ((X.term (H.subseq (j i))).S.metric 0)) (H.maps (j i)) ball {0} i
            (1 / ((i : ℝ) + 2))))
    {Q : Type v} [TopologicalSpace Q] [ChartedSpace ThreeSpace Q] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Q]
    [T2Space Q] [SigmaCompactSpace Q]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Q) (V U : TopologicalSpace.Opens Q)
    (hVU : V ≤ U) (q : Q) (hq : q ∈ V)
    (f : ∀ k, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Q (X.term (H.subseq (j (psi (nseq k))))).M ∞)
    (G : ℕ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U)
    (hG : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts G (g.restrictOpen U) (g.restrictOpen U))
    (hsource : ∀ᶠ k in atTop, (U : Set Q) ⊆ (f k).source)
    (hmetric : ∀ᶠ k in atTop, ∀ (x : U) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
      (G k).inner x v w =
        (scaleMetric (metricScalarAt H.metric (ray.point (d (N + nseq k)))) (hQ (nseq k))
          ((X.term (H.subseq (j (psi (nseq k))))).S.metric 0)).inner (f k x)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (f k) x v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (f k) x w))
    (hbase : ∀ k, f k q = H.maps (j (psi (nseq k))) (ray.point (d (N + nseq k))))
 :
    ∃ D : Set (ℝ × UniformSpace.Completion angles.quotient), IsOpen D ∧
      (1, (angles.classOf ray : UniformSpace.Completion angles.quotient)) ∈ D ∧
      (∀ x ∈ D, x.1 ∈ Ioo a b) ∧
      ∃ Psi : D → V, Topology.IsEmbedding Psi ∧
        range (fun x => (Psi x : Q)) ∈ 𝓝 q ∧
        (∀ x : D, (x : ℝ × UniformSpace.Completion angles.quotient) =
          (1, (angles.classOf ray : UniformSpace.Completion angles.quotient)) → (Psi x : Q) = q) ∧
        (∀ x z : D, (riemannianEDistOf (g.restrictOpen V) (Psi x) (Psi z)).toReal =
          lambda * Metric.coneDistance (x : ℝ × UniformSpace.Completion angles.quotient)
            (z : ℝ × UniformSpace.Completion angles.quotient)) ∧
        ∃ (u : ℕ → D → V)
          (y : D → ℕ → ℝ × UniformSpace.Completion angles.quotient) (w : D → ℕ → H.space),
          MapClusterPt Psi atTop u ∧
          (∀ x : D, Tendsto (y x) atTop (𝓝 (x : ℝ × UniformSpace.Completion angles.quotient))) ∧
          ∀ x : D, ∀ᶠ k in atTop,
            (y x k, w x k) ∈ C.relation a b (N + nseq k) ∧
            (u k x : Q) = (f k).symm (H.maps (j (psi (nseq k))) (w x k)) ∧
            f k (u k x) = H.maps (j (psi (nseq k))) (w x k) := by
  let index : ℕ → ℕ := fun k => N + nseq k
  have hindex : StrictMono index := fun k l hkl => Nat.add_lt_add_left (hnseq hkl) N
  let Cs := C.compSubseq index hindex
  let target := fun k => scaleMetric
    (metricScalarAt H.metric (ray.point (d (N + nseq k)))) (hQ (nseq k))
      ((X.term (H.subseq (j (psi (nseq k))))).S.metric 0)
  have hcompare : ∀ᶠ k in atTop,
      let scaled := scaleMetric (metricScalarAt H.metric (ray.point (d (N + nseq k))))
        (hQ (nseq k)) H.metric
      let ball := riemannianClosedBallOf scaled (ray.point (d (N + nseq k))) R
      IsCompact ball ∧ ball ⊆ (H.maps (j (psi (nseq k)))).source ∧
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => scaled) (fun _ => target k)
        (H.maps (j (psi (nseq k)))) ball {0} 0 (1 / ((k : ℝ) + 2))) := by
    apply Eventually.of_forall
    intro k
    obtain ⟨hsrc, ⟨cmp⟩⟩ := hdiagonal (psi (nseq k)) (nseq k) (hpsi.id_le _)
    refine ⟨hcompact (nseq k), hsrc,
      ⟨cmp.mono (subset_refl _) (Nat.zero_le _) ?_⟩⟩
    apply one_div_le_one_div_of_le (by positivity)
    have hik : k ≤ psi (nseq k) := (hnseq.id_le k).trans (hpsi.id_le _)
    exact_mod_cast Nat.add_le_add_right hik 2
  obtain ⟨A, _, hAR, K, _, hKV, ⟨rK, hrK, hKrK⟩, herror,
    D, hD, hoD, hradial, Psi, u, y, w, hemb, hcluster, _, huK, hbasepoint, hdist, hy, hw⟩ :=
    Cs.exists_marked_local_cone_embedding_of_local_metric_limit ha hlambda ha1 h1b hR
      (fun k => hd (N + nseq k)) (fun k => hQ (nseq k)) hscale target
      (fun k => H.maps (j (psi (nseq k)))) hcompare g V U hVU q hq f G hG hsource hmetric hbase
  subst K
  have hrange := H.range_mem_nhds_of_marked_original_source_inverse_family X angles ray d N C hd
    j psi nseq hpsi hnseq hQ ha hlambda ha1 h1b hR hscale hcompact hdiagonal
    g V U hVU q hq f G hG hsource hmetric hbase rK hrK hKV herror D hD hoD
    Psi u hcluster huK y w hy (fun x => (hw x).mono fun _ hi =>
      ⟨hi.1, hi.2.1.le.trans hAR, hi.2.2.2⟩)
  refine ⟨D, hD, hoD, hradial, Psi, hemb, hrange, hbasepoint, hdist, u, y, w,
    hcluster, hy, ?_⟩
  intro x
  filter_upwards [hw x] with k hk
  exact ⟨hk.1, hk.2.2.1, hk.2.2.2⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

section

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u v
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  RealizedFiniteHorn.metricSpace RealizedFiniteHorn.charted RealizedFiniteHorn.smooth
  RealizedFiniteHorn.sigmaCompact DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndAngles.metric

theorem RealizedFiniteHorn.exists_marked_original_source_local_distance_cone
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (H : RealizedFiniteHorn X.toFlowSequence)
    (angles : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndAngles H.horn) [CompactSpace (UniformSpace.Completion angles.quotient)]
    (ray : Geometry.EndRay H.horn.endpoint) (d : ℕ → ℝ) (N : ℕ)
    (C : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.AnnularConvergence H.horn angles ray d)
    (hd : ∀ i, d i ∈ Ioc 0 ray.length)
    (j psi nseq : ℕ → ℕ) (hpsi : StrictMono psi) (hnseq : StrictMono nseq)
    (hQ : ∀ n, 0 < metricScalarAt H.metric (ray.point (d (N + n))))
    {a b lambda R : ℝ} (ha : 0 < a) (hlambda : 0 < lambda)
    (ha1 : a < 1) (h1b : 1 < b) (hR : 0 < R)
    (hscale : Tendsto (fun k => Real.sqrt
      (metricScalarAt H.metric (ray.point (d (N + nseq k))) * d (N + nseq k) ^ 2))
      atTop (𝓝 lambda))
    (hcompact : ∀ n, IsCompact (riemannianClosedBallOf
      (scaleMetric (metricScalarAt H.metric (ray.point (d (N + n)))) (hQ n) H.metric)
      (ray.point (d (N + n))) R))
    (hdiagonal : ∀ i n : ℕ, n ≤ i →
      let scaled := scaleMetric (metricScalarAt H.metric (ray.point (d (N + n)))) (hQ n) H.metric
      let ball := riemannianClosedBallOf scaled (ray.point (d (N + n))) R
      ball ⊆ (H.maps (j i)).source ∧
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => scaled)
        (fun _ => scaleMetric (metricScalarAt H.metric (ray.point (d (N + n)))) (hQ n)
          ((X.term (H.subseq (j i))).S.metric 0)) (H.maps (j i)) ball {0} i
            (1 / ((i : ℝ) + 2))))
    {Q : Type v} [TopologicalSpace Q] [ChartedSpace ThreeSpace Q] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Q]
    [T2Space Q] [SigmaCompactSpace Q]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Q) (V U : TopologicalSpace.Opens Q)
    (hVU : V ≤ U) (q : Q) (hq : q ∈ V)
    (f : ∀ k, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Q (X.term (H.subseq (j (psi (nseq k))))).M ∞)
    (G : ℕ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U)
    (hG : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts G (g.restrictOpen U) (g.restrictOpen U))
    (hsource : ∀ᶠ k in atTop, (U : Set Q) ⊆ (f k).source)
    (hmetric : ∀ᶠ k in atTop, ∀ (x : U) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
      (G k).inner x v w =
        (scaleMetric (metricScalarAt H.metric (ray.point (d (N + nseq k)))) (hQ (nseq k))
          ((X.term (H.subseq (j (psi (nseq k))))).S.metric 0)).inner (f k x)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (f k) x v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (f k) x w))
    (hbase : ∀ k, f k q = H.maps (j (psi (nseq k))) (ray.point (d (N + nseq k))))
 :
    ∃ e : OpenPartialHomeomorph V (ℝ × UniformSpace.Completion angles.quotient),
      (⟨q, hq⟩ : V) ∈ e.source ∧
      e ⟨q, hq⟩ = (lambda, (angles.classOf ray : UniformSpace.Completion angles.quotient)) ∧
      (∀ x ∈ e.source, 0 < (e x).1) ∧
      ∀ x ∈ e.source, ∀ z ∈ e.source,
        (riemannianEDistOf (g.restrictOpen V) x z).toReal = Metric.coneDistance (e x) (e z) := by
  obtain ⟨D, hD, hoD, hradial, Psi, hemb, hrange, hmarked, hdist, _⟩ :=
    H.exists_marked_original_source_local_cone_embedding X angles ray d N C hd j psi nseq
      hpsi hnseq hQ ha hlambda ha1 h1b hR hscale hcompact hdiagonal
      g V U hVU q hq f G hG hsource hmetric hbase
  let o : D := ⟨(1, (angles.classOf ray : UniformSpace.Completion angles.quotient)), hoD⟩
  have hmark : Psi o = (⟨q, hq⟩ : V) := Subtype.ext (hmarked o rfl)
  have hrange' : range Psi ∈ 𝓝 (Psi o) := by
    have hh : (Subtype.val : V → Q) ⁻¹' range (fun x => (Psi x : Q)) ∈ 𝓝 (Psi o) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (by
        rw [hmarked o rfl]
        exact hrange)
    apply Filter.mem_of_superset hh
    rintro p ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  obtain ⟨e, he, heo, hpos, hmetric⟩ :=
    DifferentialGeometry.exists_openPartialHomeomorph_isometry_of_scaled_embedding
      (g.restrictOpen V) hD (fun x hx => ha.trans (hradial x hx).1) Psi hemb o hrange'
      hlambda hdist
  rw [hmark] at he heo
  refine ⟨e, he, ?_, hpos, hmetric⟩
  simpa only [o, mul_one] using heo

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

section

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u v
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  RealizedFiniteHorn.metricSpace RealizedFiniteHorn.charted RealizedFiniteHorn.smooth
  RealizedFiniteHorn.sigmaCompact DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndAngles.metric

theorem RealizedFiniteHorn.exists_original_source_local_coneChart
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (H : RealizedFiniteHorn X.toFlowSequence)
    (angles : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndAngles H.horn) [CompactSpace (UniformSpace.Completion angles.quotient)]
    (ray : Geometry.EndRay H.horn.endpoint) (d : ℕ → ℝ) (N : ℕ)
    (C : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.AnnularConvergence H.horn angles ray d)
    (hd : ∀ i, d i ∈ Ioc 0 ray.length)
    (j psi nseq : ℕ → ℕ) (hpsi : StrictMono psi) (hnseq : StrictMono nseq)
    (hQ : ∀ n, 0 < metricScalarAt H.metric (ray.point (d (N + n))))
    {a b lambda R : ℝ} (ha : 0 < a) (hlambda : 0 < lambda)
    (ha1 : a < 1) (h1b : 1 < b) (hR : 0 < R)
    (hscale : Tendsto (fun k => Real.sqrt
      (metricScalarAt H.metric (ray.point (d (N + nseq k))) * d (N + nseq k) ^ 2))
      atTop (𝓝 lambda))
    (hcompact : ∀ n, IsCompact (riemannianClosedBallOf
      (scaleMetric (metricScalarAt H.metric (ray.point (d (N + n)))) (hQ n) H.metric)
      (ray.point (d (N + n))) R))
    (hdiagonal : ∀ i n : ℕ, n ≤ i →
      let scaled := scaleMetric (metricScalarAt H.metric (ray.point (d (N + n)))) (hQ n) H.metric
      let ball := riemannianClosedBallOf scaled (ray.point (d (N + n))) R
      ball ⊆ (H.maps (j i)).source ∧
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => scaled)
        (fun _ => scaleMetric (metricScalarAt H.metric (ray.point (d (N + n)))) (hQ n)
          ((X.term (H.subseq (j i))).S.metric 0)) (H.maps (j i)) ball {0} i
            (1 / ((i : ℝ) + 2))))
    {Q : Type v} [TopologicalSpace Q] [ChartedSpace ThreeSpace Q] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Q]
    [T2Space Q] [SigmaCompactSpace Q]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Q) (V U : TopologicalSpace.Opens Q)
    (hVU : V ≤ U) (q : Q) (hq : q ∈ V)
    (f : ∀ k, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Q (X.term (H.subseq (j (psi (nseq k))))).M ∞)
    (G : ℕ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U)
    (hG : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts G (g.restrictOpen U) (g.restrictOpen U))
    (hsource : ∀ᶠ k in atTop, (U : Set Q) ⊆ (f k).source)
    (hmetric : ∀ᶠ k in atTop, ∀ (x : U) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
      (G k).inner x v w =
        (scaleMetric (metricScalarAt H.metric (ray.point (d (N + nseq k)))) (hQ (nseq k))
          ((X.term (H.subseq (j (psi (nseq k))))).S.metric 0)).inner (f k x)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (f k) x v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (f k) x w))
    (hbase : ∀ k, f k q = H.maps (j (psi (nseq k))) (ray.point (d (N + nseq k))))
 :
    ∃ W : Set V, IsOpen W ∧ (⟨q, hq⟩ : V) ∈ W ∧ Nonempty (DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.ConeChart (g.restrictOpen V) W) := by
  obtain ⟨e, he, _, hpos, hdist⟩ :=
    H.exists_marked_original_source_local_distance_cone X angles ray d N C hd j psi nseq
      hpsi hnseq hQ ha hlambda ha1 h1b hR hscale hcompact hdiagonal
      g V U hVU q hq f G hG hsource hmetric hbase
  let : SecondCountableTopology Q := ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace Q
  let : LocallyCompactSpace Q := Manifold.locallyCompact_of_finiteDimensional (M := Q) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
  let : LocallyCompactSpace V := V.isOpen.locallyCompactSpace
  let : SigmaCompactSpace V := inferInstance
  obtain ⟨W, hW, hqW, _, hcone⟩ :=
    DifferentialGeometry.Geometry.Metric.ConeChart.exists_cone_chart_of_riemannianEDistOf_cone
      (g.restrictOpen V) e hpos hdist (m := 2) (by simp [ThreeSpace]) he
  exact ⟨W, hW, hqW, hcone⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

section

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u v
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  RealizedFiniteHorn.metricSpace RealizedFiniteHorn.charted RealizedFiniteHorn.smooth
  RealizedFiniteHorn.sigmaCompact DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndAngles.metric

theorem RealizedFiniteHorn.false_of_original_source_nonnegative_local_flow_limit
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (H : RealizedFiniteHorn X.toFlowSequence)
    (angles : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndAngles H.horn) [CompactSpace (UniformSpace.Completion angles.quotient)]
    (ray : Geometry.EndRay H.horn.endpoint) (d : ℕ → ℝ) (N : ℕ)
    (C : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.AnnularConvergence H.horn angles ray d)
    (hd : ∀ i, d i ∈ Ioc 0 ray.length)
    (j psi nseq : ℕ → ℕ) (hpsi : StrictMono psi) (hnseq : StrictMono nseq)
    (hQ : ∀ n, 0 < metricScalarAt H.metric (ray.point (d (N + n))))
    {a b lambda R : ℝ} (ha : 0 < a) (hlambda : 0 < lambda)
    (ha1 : a < 1) (h1b : 1 < b) (hR : 0 < R)
    (hscale : Tendsto (fun k => Real.sqrt
      (metricScalarAt H.metric (ray.point (d (N + nseq k))) * d (N + nseq k) ^ 2))
      atTop (𝓝 lambda))
    (hcompact : ∀ n, IsCompact (riemannianClosedBallOf
      (scaleMetric (metricScalarAt H.metric (ray.point (d (N + n)))) (hQ n) H.metric)
      (ray.point (d (N + n))) R))
    (hdiagonal : ∀ i n : ℕ, n ≤ i →
      let scaled := scaleMetric (metricScalarAt H.metric (ray.point (d (N + n)))) (hQ n) H.metric
      let ball := riemannianClosedBallOf scaled (ray.point (d (N + n))) R
      ball ⊆ (H.maps (j i)).source ∧
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => scaled)
        (fun _ => scaleMetric (metricScalarAt H.metric (ray.point (d (N + n)))) (hQ n)
          ((X.term (H.subseq (j i))).S.metric 0)) (H.maps (j i)) ball {0} i
            (1 / ((i : ℝ) + 2))))
    {Q : Type v} [TopologicalSpace Q] [ChartedSpace ThreeSpace Q] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Q]
    [T2Space Q] [SigmaCompactSpace Q]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Q) (V U : TopologicalSpace.Opens Q)
    (hVU : V ≤ U) (q : Q) (hq : q ∈ V)
    (f : ∀ k, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Q (X.term (H.subseq (j (psi (nseq k))))).M ∞)
    (G : ℕ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U)
    (hG : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts G (g.restrictOpen U) (g.restrictOpen U))
    (hsource : ∀ᶠ k in atTop, (U : Set Q) ⊆ (f k).source)
    (hmetric : ∀ᶠ k in atTop, ∀ (x : U) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
      (G k).inner x v w =
        (scaleMetric (metricScalarAt H.metric (ray.point (d (N + nseq k)))) (hQ (nseq k))
          ((X.term (H.subseq (j (psi (nseq k))))).S.metric 0)).inner (f k x)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (f k) x v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (f k) x w))
    (hbase : ∀ k, f k q = H.maps (j (psi (nseq k))) (ray.point (d (N + nseq k))))
    {delta : ℝ} (hdelta : 0 < delta)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := V))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))) (hterminal : S.metric 0 = g.restrictOpen V)
    (hnonnegative : ∀ t ∈ Icc (-delta) 0, SecLower (S.metric t) 0 univ)
    (hnormalized : metricScalarAt (S.metric 0) (⟨q, hq⟩ : V) = 1) : False := by
  obtain ⟨W, _, hqW, ⟨cone⟩⟩ :=
    H.exists_original_source_local_coneChart X angles ray d N C hd j psi nseq hpsi hnseq
      hQ ha hlambda ha1 h1b hR hscale hcompact hdiagonal
      g V U hVU q hq f G hG hsource hmetric hbase
  let : SecondCountableTopology Q := ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace Q
  let : LocallyCompactSpace Q := Manifold.locallyCompact_of_finiteDimensional (M := Q) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
  let : LocallyCompactSpace V := V.isOpen.locallyCompactSpace
  let : SigmaCompactSpace V := inferInstance
  have cone' : DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.ConeChart (S.metric 0) W := hterminal.symm ▸ cone
  exact solution_cone_terminal_exclusion S hS (neg_lt_zero.mpr hdelta)
    (fun _ ht => ht) (fun _ ht => ht) W cone'
    (fun t ht x _ => hnonnegative t ht x (mem_univ x))
    ⟨⟨q, hq⟩, hqW, by rw [hnormalized]; norm_num⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

section

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle RealizedFiniteHorn.metricSpace
  RealizedFiniteHorn.charted RealizedFiniteHorn.smooth RealizedFiniteHorn.sigmaCompact
    DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndAngles.metric
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem exists_pos_not_nonempty_realizedFiniteHorn
    {kappa : ℝ} (hkappa : 0 < kappa) (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          ¬ Nonempty (RealizedFiniteHorn X.toFlowSequence) := by
  obtain ⟨epsStar, c, Cbound, hc, hepsStar, _, hlimits⟩ :=
    RealizedFiniteHorn.exists_original_source_normalized_nonnegative_local_ricci_flow_limit hkappa
      hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hepsStar' sigma hsigma Phi hPhi X hH
  obtain ⟨H⟩ := hH
  obtain ⟨B, eta, _, _, hlimits'⟩ := hlimits eps heps hepsStar' sigma hsigma Phi hPhi
  obtain ⟨angles⟩ := H.end_angle
  have : CompactSpace (UniformSpace.Completion angles.quotient) :=
    (H.direction_compactness angles).2.1
  let ray := H.horn.axial
  obtain ⟨upper, _, hupper⟩ := H.curvatureUpper.upper
  obtain ⟨tau, lambda, htau, hlambda, _, hscale0⟩ :=
    DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.exists_tendsto_curvature_radial_scale H.horn ray H.radii H.radii_mem H.radii_zero hupper
  have hd0 : ∀ i, H.radii (tau i) ∈ Ioc 0 ray.length := fun i => H.radii_mem _
  have hzero0 : Tendsto (fun i => H.radii (tau i)) atTop (𝓝 0) :=
    H.radii_zero.comp htau.tendsto_atTop
  have hscalar := ray.metricScalarAt_tendsto_atTop H.horn (Eventually.of_forall hd0) hzero0
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hscalar.eventually_ge_atTop 1)
  let d : ℕ → ℝ := fun i => H.radii (tau (N0 + i))
  have hshift : StrictMono (fun i => N0 + i) := fun _ _ h => Nat.add_lt_add_left h N0
  have hd : ∀ i, d i ∈ Ioc 0 ray.length := fun _ => H.radii_mem _
  have hzero : Tendsto d atTop (𝓝 0) := hzero0.comp hshift.tendsto_atTop
  have hscale : Tendsto (fun i => Real.sqrt
      (metricScalarAt H.metric (ray.point (d i)) * d i ^ 2)) atTop (𝓝 lambda) :=
    hscale0.comp hshift.tendsto_atTop
  have hQall : ∀ i, 1 ≤ metricScalarAt H.metric (ray.point (d i)) :=
    fun i => hN0 (N0 + i) (Nat.le_add_right N0 i)
  obtain ⟨annuli⟩ := H.cone_convergence angles ray d hd hzero
  obtain ⟨N, R, j, hR, hj, _, _, hq, hcompact, hdiagonal⟩ :=
    H.exists_original_source_rescaled_diagonal angles ray d hd hzero annuli (fun _ => 0)
  let hQ : ∀ n, 1 ≤ metricScalarAt H.metric (ray.point (d (N + n))) := fun _ => hQall _
  refine Exists.elim (hlimits' X H ray d N hQ j hj) ?_
  intro psi hpsiData
  have hpsi := hpsiData.1
  refine Exists.elim hpsiData.2.2 ?_
  intro S hSData
  refine Exists.elim hSData.2.2.2.2.2.2.2.2 ?_
  intro phi hphiData
  have hphi := hphiData.1
  refine Exists.elim hphiData.2.2 ?_
  intro Q hQData
  refine Exists.elim hQData ?_
  intro top htopData
  refine Exists.elim htopData ?_
  intro charts hchartsData
  refine Exists.elim hchartsData ?_
  intro hman hmanData
  refine Exists.elim hmanData ?_
  intro hT2 hT2Data
  refine Exists.elim hT2Data ?_
  intro hsecond hsecondData
  refine Exists.elim hsecondData ?_
  intro gQ hgQData
  refine Exists.elim hgQData ?_
  intro V hVData
  refine Exists.elim hVData ?_
  intro U hUData
  refine Exists.elim hUData ?_
  intro q hqData
  refine Exists.elim hqData ?_
  intro F hFData
  refine Exists.elim hFData ?_
  intro G hGData
  have hqV := hGData.2.2.1
  have hG := hGData.2.2.2.1
  have hGconv := hGData.2.2.2.2.1
  refine Exists.elim hGData.2.2.2.2.2 ?_
  intro offset hoffsetData
  refine Exists.elim hoffsetData ?_
  intro f hfData
  have hf := hfData.1
  refine Exists.elim hfData.2 ?_
  intro hVU hVUData
  refine Exists.elim hVUData ?_
  intro T hTData
  refine Exists.elim hTData.2.2.2 ?_
  intro rho hrhoData
  have hrho := hrhoData.1
  refine Exists.elim hrhoData.2.2 ?_
  intro g hgData
  have hg0 := hgData.1
  have hflow := hgData.2.1
  have hnormalized := hgData.2.2.1
  have hnonnegative := hgData.2.2.2.1
  let := top
  let := charts
  let := hman
  let := hT2
  let := hsecond
  let : LocallyCompactSpace Q := Manifold.locallyCompact_of_finiteDimensional (M := Q) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
  let : SigmaCompactSpace Q := inferInstance
  let nseq : ℕ → ℕ := fun k => phi (rho k + offset)
  have hindex : StrictMono (fun k => rho k + offset) :=
    fun _ _ h => Nat.add_lt_add_right (hrho h) offset
  have hnseq : StrictMono nseq := hphi.comp hindex
  have hfullindex : StrictMono (fun k => N + nseq k) :=
    fun _ _ h => Nat.add_lt_add_left (hnseq h) N
  have hscale' : Tendsto (fun k => Real.sqrt
      (metricScalarAt H.metric (ray.point (d (N + nseq k))) * d (N + nseq k) ^ 2))
      atTop (𝓝 lambda) := hscale.comp hfullindex.tendsto_atTop
  have hfsource : ∀ k, (U : Set Q) ⊆ (f (rho k)).source :=
    fun k _ hx => (hf (rho k)).1 (subset_closure hx)
  have hpull : ∀ᶠ k in atTop, ∀ (x : U) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
      (G (rho k + offset)).inner x v w =
        (scaleMetric (metricScalarAt H.metric (ray.point (d (N + nseq k))))
          (zero_lt_one.trans_le (hQ (nseq k)))
          ((X.term (H.subseq (j (psi (nseq k))))).S.metric 0)).inner (f (rho k) x)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (f (rho k)) x v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (f (rho k)) x w) := by
    filter_upwards [hindex.tendsto_atTop.eventually hG] with k hk
    intro x v w
    have hnear : (f (rho k) : Q → _) =ᶠ[𝓝 (x : Q)] F (rho k + offset) :=
      Filter.eventuallyEq_of_mem ((f (rho k)).open_source.mem_nhds (hfsource k x.property))
        (fun y hy => (hf (rho k)).2.1 hy)
    rw [hnear.eq_of_nhds, hnear.mfderiv_eq]
    exact hk x v w
  have hdelta : 0 < c / 24 := div_pos hc (by norm_num)
  exact H.false_of_original_source_nonnegative_local_flow_limit X angles ray d N annuli hd
    j psi nseq hpsi hnseq (fun n => zero_lt_one.trans_le (hQ n))
    (a := 1 / 2) (b := 3 / 2) (by norm_num) hlambda (by norm_num) (by norm_num)
    hR hscale' hcompact (fun i n hn => ⟨(hdiagonal i n hn).1, (hdiagonal i n hn).2.1⟩)
    gQ V U hVU q hqV (fun k => f (rho k)) (fun k => G (rho k + offset))
    (hGconv.comp_subseq hindex) (Eventually.of_forall hfsource) hpull
    (fun k => (hf (rho k)).2.2.1) (delta := c / 24) hdelta
    ({ metric := g } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := V))
    hflow hg0 hnonnegative (hnormalized hqV)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end
