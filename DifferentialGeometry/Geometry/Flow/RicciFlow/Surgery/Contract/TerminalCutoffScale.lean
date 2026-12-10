module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoffRemainingFields
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalSphericalBarrier
public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import DifferentialGeometry.Geometry.Neck.SpatialRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalSphericalRegion

@[expose] public section

section

noncomputable section

open Set Filter Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

theorem TerminalLimitMetric.eventually_spatial_neck_slab_subset_cap_core
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    {p x : G.terminalRegularOpen} {eps epsc : ℝ}
    (nk : Geometry.Neck.SpatialNeck L.metric eps p) (heps : eps ≤ 1 / 8646)
    (q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) {level : ℝ} (hlevel : |level| ≤ 4) (hx : nk.map (q, level) = x)
    {U : ℕ → Set P.Carrier}
    (cap : ∀ n, LocalCap G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) epsc x.val (τ n) (U n))
    (depth : ∀ n, ∀ y ∈ (cap n).tube,
      10000 / Real.sqrt (G.flow.scalar (τ n) x.val) ≤
        DifferentialGeometry.Geometry.Neck.metricDistance (G.flow.metric (τ n)) x.val y) :
    ∀ᶠ n in atTop, Subtype.val '' (nk.map '' (univ ×ˢ Icc (-4 : ℝ) 4)) ⊆
      interior (cap n).core.carrier := by
  let Q := metricScalarAt L.metric p
  have hQ : 0 < Q := nk.Q_pos
  have hroot := Real.sqrt_pos.mpr hQ
  have hlen : (100 : ℝ) < eps⁻¹ :=
    (lt_inv_comm₀ (by norm_num) nk.eps_pos).mpr (by linarith only [heps])
  let K := riemannianClosedBallOf L.metric p (30 / Real.sqrt Q)
  have hslab : (univ : Set (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)) ×ˢ Icc (-100 : ℝ) 100 ⊆
      univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ := by
    intro z hz
    exact ⟨hz.1, by constructor <;> linarith only [hlen, hz.2.1, hz.2.2]⟩
  have hcompactSlab : IsCompact (nk.map '' (univ ×ˢ Icc (-100 : ℝ) 100)) :=
    (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
      (nk.map.contMDiffOn_toFun.continuousOn.mono (hslab.trans nk.domain))
  have hminus : 1 / 2 < Real.sqrt (1 - eps) := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 - eps by linarith only [heps])
    nlinarith only [heps, hs, Real.sqrt_nonneg (1 - eps)]
  have hK : IsCompact K := by
    apply hcompactSlab.of_isClosed_subset
      (isClosed_le (continuous_riemannianEDist L.metric p) continuous_const)
    intro y hy
    apply nk.ball_subset_image_slab (by norm_num : (0 : ℝ) < 100) hlen
    exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity :
      0 < 100 * Real.sqrt (1 - eps) / Real.sqrt Q)).mpr
      (div_lt_div_of_pos_right (by linarith only [hminus]) hroot))
  obtain ⟨d, hd, hclose⟩ := L.converges K hK 0 1 zero_lt_one
  have htime := hτ.eventually (Ioo_mem_nhdsLT hd.2)
  have hxx : x ∈ nk.map '' (univ ×ˢ Icc (-4 : ℝ) 4) :=
    ⟨(q, level), ⟨mem_univ _, abs_le.mp hlevel⟩, hx⟩
  have hscalarx := nk.abs_scalar_ratio_sub_one_le
    (show (q, level) ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ from
      ⟨mem_univ _, by constructor <;>
        linarith only [hlen, (abs_le.mp hlevel).1, (abs_le.mp hlevel).2]⟩)
  rw [hx] at hscalarx
  have hQx : 0 < metricScalarAt L.metric x := by
    have hr : 0 < metricScalarAt L.metric x / Q := by
      change 0 < metricScalarAt L.metric x / metricScalarAt L.metric p
      linarith only [heps, (abs_le.mp hscalarx).1]
    exact (div_pos_iff.mp hr).elim (fun h => h.1) (fun h => (hQ.not_gt h.2).elim)
  have hQxle : metricScalarAt L.metric x ≤ 2 * Q := by
    apply (div_le_iff₀ hQ).mp
    change metricScalarAt L.metric x / metricScalarAt L.metric p ≤ 2
    linarith only [heps, (abs_le.mp hscalarx).2]
  have hscalar := hτ.eventually ((L.tendsto_metricScalarAt x).eventually_lt_const
    (show metricScalarAt L.metric x < 4 * Q by linarith only [hQxle, hQ]))
  have hpositive := hτ.eventually ((L.tendsto_metricScalarAt x).eventually
    (Ioi_mem_nhds hQx))
  filter_upwards [htime, hscalar, hpositive] with n hn hsn hRn
  change G.flow.scalar (τ n) x.val < 4 * Q at hsn
  change 0 < G.flow.scalar (τ n) x.val at hRn
  let gt := (G.flow.metric (τ n)).restrictOpen G.terminalRegularOpen
  have hupper : ∀ z ∈ K, ∀ v : TangentSpace ThreeManifold.CapCore.ThreeSpaceModel z,
      gt.inner z v v ≤ (2 : ℝ)^2 * L.metric.inner z v v := by
    intro z hz v
    have hb := (Geometry.Metric.inner_bounds_of_metricDerivNorm_le
      L.metric gt z (hclose (τ n) hn z hz).le v).2
    have hnn := metric_inner_self_nonneg L.metric z v
    nlinarith only [hb, hnn]
  have hsmall : (4 : ℝ) < eps⁻¹ := by linarith only [hlen]
  have hsqrt : Real.sqrt (1 + eps) ≤ 2 := by
    nlinarith only [heps,
      Real.sq_sqrt (show 0 ≤ 1 + eps by linarith only [nk.eps_pos]),
      Real.sqrt_nonneg (1 + eps)]
  have hb (y : G.terminalRegularOpen) (hy : y ∈ nk.map '' (univ ×ˢ Icc (-4 : ℝ) 4)) :
      riemannianEDistOf L.metric p y ≤ ENNReal.ofReal (20 / Real.sqrt Q) := by
    exact (nk.image_slab_subset_closedBall (by norm_num : (0 : ℝ) ≤ 4) hsmall hy).trans
      (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (by nlinarith only [hsqrt]) hroot.le))
  have hcap := Geometry.Metric.riemannianEDistOf_ball_subset_of_le_frontier_distance
    (G.flow.metric (τ n)) (cap n).center_inside
    (r := ENNReal.ofReal (10000 / Real.sqrt (G.flow.scalar (τ n) x.val))) (by
      intro z hz
      have hztube : z ∈ (cap n).tube := ((cap n).overlap_eq.symm ▸ hz).2
      exact (ENNReal.ofReal_le_ofReal (depth n z hztube)).trans ENNReal.ofReal_toReal_le)
  have hdist' (y : G.terminalRegularOpen)
      (hy : y ∈ nk.map '' (univ ×ˢ Icc (-4 : ℝ) 4)) :
      riemannianEDistOf (G.flow.metric (τ n)) p.val y.val ≤
        ENNReal.ofReal (40 / Real.sqrt Q) := by
    have hdy : riemannianEDistOf L.metric p y < ENNReal.ofReal (30 / Real.sqrt Q) :=
      (hb y hy).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (div_lt_div_of_pos_right (by norm_num) hroot))
    have hdist := Geometry.Metric.Comparison.edistOf_map_le_of_metric_upper_on_ball L.metric gt
      (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl G.terminalRegularOpen) p y
      (by positivity : 0 < 30 / Real.sqrt Q) (by norm_num : (0 : ℝ) < 2)
      (by intro z hz; trivial) (by
        intro z hz v
        change gt.inner z (mfderiv ThreeManifold.CapCore.ThreeSpaceModel ThreeManifold.CapCore.ThreeSpaceModel id z v) (mfderiv ThreeManifold.CapCore.ThreeSpaceModel ThreeManifold.CapCore.ThreeSpaceModel id z v) ≤ _
        simpa only [mfderiv_id, ContinuousLinearMap.id_apply] using hupper z hz v) hdy
    apply (riemannianEDistOf_le_restrictOpen (G.flow.metric (τ n))
      G.terminalRegularOpen p y).trans
    apply hdist.trans
    calc
      ENNReal.ofReal 2 * riemannianEDistOf L.metric p y ≤
          ENNReal.ofReal 2 * ENNReal.ofReal (20 / Real.sqrt Q) := mul_le_mul' le_rfl (hb y hy)
      _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  rintro _ ⟨y, hy, rfl⟩
  apply hcap
  have hxy : riemannianEDistOf (G.flow.metric (τ n)) x.val y.val ≤
      ENNReal.ofReal (80 / Real.sqrt Q) := by
    have hpx := hdist' x hxx
    rw [riemannianEDistOf_comm] at hpx
    apply ((riemannianEDistOf_triangle (G.flow.metric (τ n)) x.val p.val y.val).trans
      (add_le_add hpx (hdist' y hy))).trans_eq
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hrootn : Real.sqrt (G.flow.scalar (τ n) x.val) ≤ 2 * Real.sqrt Q := by
    nlinarith only [hsn, hroot, Real.sq_sqrt hRn.le, Real.sq_sqrt hQ.le,
      Real.sqrt_nonneg (G.flow.scalar (τ n) x.val)]
  apply hxy.trans_lt
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity :
    0 < 10000 / Real.sqrt (G.flow.scalar (τ n) x.val))).mpr
  apply (div_lt_div_iff₀ hroot (Real.sqrt_pos.mpr hRn)).mpr
  nlinarith only [hrootn, hroot]

theorem TerminalLimitMetric.eventually_canonical_cap_core
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    (x : G.terminalRegularOpen) (hx : 0 < metricScalarAt L.metric x)
    {epsCanonical eps C1 C2 : ℝ}
    (W : ∀ n, CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) epsCanonical C1 C2 x.val (τ n))
    (hW : ∀ n, (W n).capTubeHasNeckChart eps)
    (cap : ∀ n, LocalCap G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) epsCanonical x.val (τ n) (W n).domain.carrier)
    (depth : ∀ n, ∀ y ∈ (cap n).tube,
      10000 / Real.sqrt (G.flow.scalar (τ n) x.val) ≤
        DifferentialGeometry.Geometry.Neck.metricDistance (G.flow.metric (τ n)) x.val y)
    (hcap : ∀ n, (W n).alternative = CanonicalAlternative.cap (cap n) (depth n)) :
    ∀ᶠ n in atTop, ∃ K : Geometry.Neck.CompactDomain G.terminalRegularOpen,
      Subtype.val '' K.carrier = (cap n).core.carrier ∧
      Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧ x ∈ interior K.carrier ∧
      (∀ y ∈ K.carrier,
        3 * metricScalarAt L.metric x / (4 * C2) < metricScalarAt L.metric y ∧
        metricScalarAt L.metric y < 3 * C2 * metricScalarAt L.metric x / 2) := by
  obtain ⟨K₀, hK₀, v, neck, _, _, hcapture⟩ :=
    L.eventually_cap_neck_compact_capture hτ x W hW cap depth hcap
  have hbound := L.eventually_scalar_bounds_on_canonical_domains hτ x hx W hK₀
    (hcapture.mono fun n hn => subset_union_left.trans hn)
  filter_upwards [hcapture, hbound] with n hcn hbn
  have hcoreU : (cap n).core.carrier ⊆ (W n).domain.carrier :=
    (cap n).core_inside.trans interior_subset
  have hcore : (cap n).core.carrier ⊆ G.terminalRegularOpen := by
    intro y hy
    obtain ⟨z, _, hz⟩ := hcn (Or.inl (hcoreU hy))
    exact hz ▸ z.property
  let K := (cap n).core.restrictOpen G.terminalRegularOpen hcore
  refine ⟨K, (cap n).core.image_restrictOpen_carrier _ _,
    (cap n).coreModel.nonempty_preimage_open _ hcore, ?_, ?_⟩
  · rw [Geometry.Neck.CompactDomain.interior_restrictOpen_carrier]
    exact (cap n).center_inside
  · intro y hy
    exact hbn y (hcoreU hy)

private theorem spatial_neck_or_cap_core_of_canonical_sequence
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    (x : G.terminalRegularOpen) (hxpos : 0 < metricScalarAt L.metric x)
    {eps δ C1 C2 : ℝ} (hδsmall : δ ≤ 1 / 8646)
    (hepsδ : eps < δ) (hfit : δ⁻¹ + 1 ≤ eps⁻¹)
    (W : ∀ n, CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps C1 C2 x.val (τ n))
    (hW : ∀ n, (W n).capTubeHasNeckChart eps)
    (halternatives :
      (∃ neck : ∀ n, LocalNeck G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps x.val (τ n) (W n).domain.carrier,
        ∀ n, (W n).alternative = CanonicalAlternative.neck (neck n)) ∨
      ∃ cap : ∀ n, LocalCap G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps x.val (τ n) (W n).domain.carrier,
        ∃ depth : ∀ n, ∀ w ∈ (cap n).tube,
          10000 / Real.sqrt (G.flow.scalar (τ n) x.val) ≤
            DifferentialGeometry.Geometry.Neck.metricDistance (G.flow.metric (τ n)) x.val w,
          ∀ n, (W n).alternative = CanonicalAlternative.cap (cap n) (depth n))
    {p : G.terminalRegularOpen} (nk : Geometry.Neck.SpatialNeck L.metric δ p)
    (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) {level : ℝ} (hlevel : |level| ≤ 4) (hxmap : nk.map (z, level) = x) :
    Nonempty (Geometry.Neck.SpatialNeck L.metric δ x) ∨
      ∃ K : Geometry.Neck.CompactDomain G.terminalRegularOpen,
        Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧
        nk.map '' (univ ×ˢ Icc (-4 : ℝ) 4) ⊆ interior K.carrier ∧
        (∀ w ∈ K.carrier,
          metricScalarAt L.metric x / (2 * C2) < metricScalarAt L.metric w ∧
            metricScalarAt L.metric w < (2 * C2) * metricScalarAt L.metric x) := by
  have hC2pos : 0 < C2 := zero_lt_one.trans_le (W 0).one_le_comparison_constant
  have hδ11 : δ < 1 / 11 := hδsmall.trans_lt (by norm_num)
  rcases halternatives with hn | hc
  · obtain ⟨neck, _⟩ := hn
    obtain ⟨n, newNeck, _, _⟩ := (L.eventually_spatialNeck_of_incoming_strongNecks
      hτ x hxpos nk.eps_pos hδ11 hepsδ hfit (fun n => (neck n).strong)).exists
    exact Or.inl ⟨newNeck⟩
  · obtain ⟨cap, depth, hcap⟩ := hc
    have hcore := L.eventually_canonical_cap_core hτ x hxpos W hW cap depth hcap
    have hslab := L.eventually_spatial_neck_slab_subset_cap_core hτ nk hδsmall
      z hlevel hxmap cap depth
    obtain ⟨n, ⟨K, hK, hmodel, _, hscalar⟩, hinside⟩ := (hcore.and hslab).exists
    have hpre : K.carrier = (Subtype.val ⁻¹' (cap n).core.carrier : Set G.terminalRegularOpen) := by
      rw [← hK, preimage_image_eq _ Subtype.val_injective]
    have hlow : metricScalarAt L.metric x / (2 * C2) <
        3 * metricScalarAt L.metric x / (4 * C2) := by
      apply (div_lt_div_iff₀ (by positivity : 0 < 2 * C2) (by positivity : 0 < 4 * C2)).mpr
      nlinarith
    have hupp : 3 * C2 * metricScalarAt L.metric x / 2 <
        (2 * C2) * metricScalarAt L.metric x := by
      nlinarith [mul_pos hC2pos hxpos]
    have hband : ∀ w ∈ K.carrier,
        metricScalarAt L.metric x / (2 * C2) < metricScalarAt L.metric w ∧
          metricScalarAt L.metric w < (2 * C2) * metricScalarAt L.metric x :=
      fun w hw => ⟨hlow.trans (hscalar w hw).1, (hscalar w hw).2.trans hupp⟩
    refine Or.inr ⟨K, hmodel, ?_, hband⟩
    · rw [hpre, ← G.terminalRegularOpen.isOpenEmbedding'.isOpenMap.preimage_interior_eq_interior_preimage
        G.terminalRegularOpen.isOpenEmbedding'.continuous]
      intro w hw
      exact hinside ⟨w, hw, rfl⟩

theorem exists_uniform_spatial_neck_or_cap_core
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 8646) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P : OrientedThreeStage.{u}) (a s : ℝ)
      (G : P.IncomingSlab a s), ∃ q : ℝ, 0 < q ∧
      ∀ (L : G.TerminalLimitMetric) (p x y : G.terminalRegularOpen),
        q < metricScalarAt L.metric x → y.val ∈ connectedComponent x.val →
        C * metricScalarAt L.metric y < metricScalarAt L.metric x →
        ∀ (nk : Geometry.Neck.SpatialNeck L.metric δ p) (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (level : ℝ),
          |level| ≤ 4 → nk.map (z, level) = x →
          Nonempty (Geometry.Neck.SpatialNeck L.metric δ x) ∨
          ∃ K : Geometry.Neck.CompactDomain G.terminalRegularOpen,
            Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧
            nk.map '' (univ ×ˢ Icc (-4 : ℝ) 4) ⊆ interior K.carrier ∧
            (∀ w ∈ K.carrier,
              metricScalarAt L.metric x / C < metricScalarAt L.metric w ∧
                metricScalarAt L.metric w < C * metricScalarAt L.metric x) ∧
            y ∉ K.carrier := by
  let eps := δ / 4
  have heps : 0 < eps := by dsimp [eps]; positivity
  have hepsδ : eps < δ := by dsimp [eps]; linarith
  have hδ11 : δ < 1 / 11 := hδsmall.trans_lt (by norm_num)
  have hfit : δ⁻¹ + 1 ≤ eps⁻¹ := by
    change δ⁻¹ + 1 ≤ (δ / 4)⁻¹
    rw [inv_div]
    apply (le_div_iff₀ hδ).mpr
    field_simp
    linarith
  obtain ⟨C, hC, hsequence⟩ := exists_uniform_canonical_neck_or_cap_sequence.{u}
    heps (hepsδ.trans hδ11)
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  refine ⟨2 * C, by linarith, ?_⟩
  intro P a s G
  obtain ⟨q, hq, hseq⟩ := hsequence P a s G
  refine ⟨q, hq, ?_⟩
  intro L p x y hqx hy hgap nk z level hlevel hxmap
  have hxpos : 0 < metricScalarAt L.metric x := hq.trans hqx
  have hgap' : C * metricScalarAt L.metric y < metricScalarAt L.metric x := by
    by_cases hypos : 0 ≤ metricScalarAt L.metric y
    · nlinarith [mul_nonneg hCpos.le hypos]
    · exact (mul_nonpos_of_nonneg_of_nonpos hCpos.le (le_of_not_ge hypos)).trans_lt hxpos
  obtain ⟨τ, _, _, hτ, W, hW, halt⟩ := hseq L x y hqx hy hgap'
  rcases spatial_neck_or_cap_core_of_canonical_sequence L hτ x hxpos hδsmall
    hepsδ hfit W hW halt nk z hlevel hxmap with hn | hc
  · exact Or.inl hn
  · obtain ⟨K, hmodel, hinside, hband⟩ := hc
    refine Or.inr ⟨K, hmodel, hinside, hband, ?_⟩
    intro hyK
    have hlowy := (div_lt_iff₀ (by positivity : 0 < 2 * C)).mp (hband y hyK).1
    nlinarith

theorem TerminalLimitMetric.spatial_neck_or_cap_core_of_canonical_neighborhoods_of_not_isCompact
    (L : G.TerminalLimitMetric) {δ q C1 C2 : ℝ}
    (hδsmall : δ ≤ 1 / 8646) (hq : 0 < q)
    (p x : G.terminalRegularOpen)
    (hcanonical : ∀ t ∈ Ioo a s, q < G.flow.scalar t x.val →
      ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) (δ / 4) C1 C2 x.val t,
        W.capTubeHasNeckChart (δ / 4))
    (hqx : q < metricScalarAt L.metric x)
    (hnoncompact : ¬ IsCompact (connectedComponent x))
    (nk : Geometry.Neck.SpatialNeck L.metric δ p) (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (level : ℝ)
    (hlevel : |level| ≤ 4) (hxmap : nk.map (z, level) = x) :
    Nonempty (Geometry.Neck.SpatialNeck L.metric δ x) ∨
      ∃ K : Geometry.Neck.CompactDomain G.terminalRegularOpen,
        Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧
        nk.map '' (univ ×ˢ Icc (-4 : ℝ) 4) ⊆ interior K.carrier ∧
        (∀ w ∈ K.carrier,
          metricScalarAt L.metric x / (2 * C2) < metricScalarAt L.metric w ∧
            metricScalarAt L.metric w < (2 * C2) * metricScalarAt L.metric x) := by
  have hδ : 0 < δ := nk.eps_pos
  have hepsδ : δ / 4 < δ := by linarith
  have hfit : δ⁻¹ + 1 ≤ (δ / 4)⁻¹ := by
    rw [inv_div]
    apply (le_div_iff₀ hδ).mpr
    field_simp
    linarith
  have hhigh : ∀ᶠ t in 𝓝[<] s, q < G.flow.scalar t x.val :=
    (L.tendsto_metricScalarAt x).eventually (Ioi_mem_nhds hqx)
  have hbranch := L.eventually_canonical_neck_or_cap_of_not_isCompact
    x hnoncompact (δ / 4) C1 C2
  obtain ⟨τ, _, _, hτ, W, hW, halt⟩ :=
    exists_canonical_neck_or_cap_sequence_of_eventually hcanonical hhigh hbranch
  exact spatial_neck_or_cap_core_of_canonical_sequence L hτ x (hq.trans hqx)
    hδsmall hepsδ hfit W hW halt nk z hlevel hxmap

theorem exists_uniform_spatial_neck_or_cap_core_of_not_isCompact
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 8646) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P : OrientedThreeStage.{u}) (a s : ℝ)
      (G : P.IncomingSlab a s), ∃ q : ℝ, 0 < q ∧
      ∀ (L : G.TerminalLimitMetric) (p x : G.terminalRegularOpen),
        q < metricScalarAt L.metric x → ¬ IsCompact (connectedComponent x) →
        ∀ (nk : Geometry.Neck.SpatialNeck L.metric δ p) (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (level : ℝ),
          |level| ≤ 4 → nk.map (z, level) = x →
          Nonempty (Geometry.Neck.SpatialNeck L.metric δ x) ∨
          ∃ K : Geometry.Neck.CompactDomain G.terminalRegularOpen,
            Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧
            nk.map '' (univ ×ˢ Icc (-4 : ℝ) 4) ⊆ interior K.carrier ∧
            (∀ w ∈ K.carrier,
              metricScalarAt L.metric x / C < metricScalarAt L.metric w ∧
                metricScalarAt L.metric w < C * metricScalarAt L.metric x) := by
  obtain ⟨C, hC, hcanonical⟩ :=
    exists_uniform_canonical_constants_with_cap_neck_charts.{u}
      (show 0 < δ / 4 by positivity)
      (show δ / 4 < 1 / 11 by linarith)
  refine ⟨2 * C, by linarith, ?_⟩
  intro P a s G
  obtain ⟨q, hq, hqcanonical⟩ := hcanonical P a s G
  refine ⟨q, hq, ?_⟩
  intro L p x hqx hnoncompact nk z level hlevel hxmap
  exact L.spatial_neck_or_cap_core_of_canonical_neighborhoods_of_not_isCompact
    hδsmall hq p x
    (fun t ht hx => hqcanonical x.val t ⟨ht.1.le, ht.2⟩ hx.le)
    hqx hnoncompact nk z level hlevel hxmap

theorem exists_uniform_spatial_neck_or_cap_core_on_component
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 8646) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P : OrientedThreeStage.{u}) (a s : ℝ)
      (G : P.IncomingSlab a s), ∃ q : ℝ, 0 < q ∧
      ∀ (L : G.TerminalLimitMetric) (c : G.terminalRegularOpen),
        let U := connectedComponentOpen (I := ThreeManifold.CapCore.ThreeSpaceModel) c
        ∀ (p x y : U),
          q < metricScalarAt (L.metric.restrictOpen U) x →
          C * metricScalarAt (L.metric.restrictOpen U) y <
            metricScalarAt (L.metric.restrictOpen U) x →
          ∀ (nk : Geometry.Neck.SpatialNeck (L.metric.restrictOpen U) δ p) (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (level : ℝ),
            |level| ≤ 4 → nk.map (z, level) = x →
            Nonempty (Geometry.Neck.SpatialNeck (L.metric.restrictOpen U) δ x) ∨
            ∃ K : Geometry.Neck.CompactDomain U,
              Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧
              nk.map '' (univ ×ˢ Icc (-4 : ℝ) 4) ⊆ interior K.carrier ∧
              (∀ w ∈ K.carrier,
                metricScalarAt (L.metric.restrictOpen U) x / C <
                  metricScalarAt (L.metric.restrictOpen U) w ∧
                  metricScalarAt (L.metric.restrictOpen U) w <
                    C * metricScalarAt (L.metric.restrictOpen U) x) ∧
              y ∉ K.carrier := by
  obtain ⟨C, hC, hmain⟩ := exists_uniform_spatial_neck_or_cap_core.{u} hδ hδsmall
  refine ⟨C, hC, ?_⟩
  intro P a s G
  obtain ⟨q, hq, hqmain⟩ := hmain P a s G
  refine ⟨q, hq, ?_⟩
  intro L c U p x y hqx hgap nk z level hlevel hx
  have hcomp : connectedComponent x.val = connectedComponent c :=
    (connectedComponent_eq x.property).symm
  have hxy : y.val ∈ connectedComponent x.val := hcomp.symm ▸ y.property
  have hxyambient : y.val.val ∈ connectedComponent x.val.val :=
    (continuous_subtype_val.image_connectedComponent_subset x.val) ⟨y.val, hxy, rfl⟩
  obtain ⟨nk₀, _, hmap, _, _, _⟩ := nk.exists_of_restrictOpen
  have hx₀ : nk₀.map (z, level) = x.val := by
    rw [hmap, hx]
  have hq₀ : q < metricScalarAt L.metric x.val := by
    simpa only [DifferentialGeometry.Geometry.Curvature.RicciRestriction.metricScalarAt_restrictOpen] using hqx
  have hgap₀ : C * metricScalarAt L.metric y.val < metricScalarAt L.metric x.val := by
    simpa only [DifferentialGeometry.Geometry.Curvature.RicciRestriction.metricScalarAt_restrictOpen] using hgap
  rcases hqmain L p.val x.val y.val hq₀ hxyambient hgap₀ nk₀ z level hlevel hx₀ with
    hn | hc
  · obtain ⟨newNeck⟩ := hn
    have hcapture : newNeck.map '' (univ ×ˢ Ioo (-δ⁻¹) δ⁻¹) ⊆ (U : Set G.terminalRegularOpen) := by
      change _ ⊆ connectedComponent c
      rw [← hcomp]
      exact newNeck.controlled_range_subset_connectedComponent
    exact Or.inl ⟨newNeck.restrictOpen hcapture⟩
  · obtain ⟨K₀, ⟨model⟩, hinside, hscalar, hyK⟩ := hc
    have hxK : x.val ∈ K₀.carrier := interior_subset (hinside
        ⟨(z, level), ⟨mem_univ _, abs_le.mp hlevel⟩, hx₀⟩)
    have hKU : K₀.carrier ⊆ U := by
      change K₀.carrier ⊆ connectedComponent c
      rw [← hcomp]
      exact K₀.connected.subset_connectedComponent hxK
    let K := K₀.restrictOpen U hKU
    refine Or.inr ⟨K, model.nonempty_preimage_open U hKU, ?_, ?_, hyK⟩
    · rw [Geometry.Neck.CompactDomain.interior_restrictOpen_carrier]
      rintro w ⟨v, hv, rfl⟩
      exact hinside ⟨v, hv, hmap v⟩
    · intro w hw
      simpa only [DifferentialGeometry.Geometry.Curvature.RicciRestriction.metricScalarAt_restrictOpen] using hscalar w.val hw

theorem exists_uniform_spatial_neck_or_cap_core_on_noncompact_component
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 8646) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P : OrientedThreeStage.{u}) (a s : ℝ)
      (G : P.IncomingSlab a s), ∃ q : ℝ, 0 < q ∧
      ∀ (L : G.TerminalLimitMetric) (c : G.terminalRegularOpen),
        let U := connectedComponentOpen (I := ThreeManifold.CapCore.ThreeSpaceModel) c
        ¬ IsCompact (connectedComponent c) → ∀ (p x : U),
          q < metricScalarAt (L.metric.restrictOpen U) x →
          ∀ (nk : Geometry.Neck.SpatialNeck (L.metric.restrictOpen U) δ p) (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (level : ℝ),
            |level| ≤ 4 → nk.map (z, level) = x →
            Nonempty (Geometry.Neck.SpatialNeck (L.metric.restrictOpen U) δ x) ∨
            ∃ K : Geometry.Neck.CompactDomain U,
              Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧
              nk.map '' (univ ×ˢ Icc (-4 : ℝ) 4) ⊆ interior K.carrier ∧
              (∀ w ∈ K.carrier,
                metricScalarAt (L.metric.restrictOpen U) x / C <
                  metricScalarAt (L.metric.restrictOpen U) w ∧
                  metricScalarAt (L.metric.restrictOpen U) w <
                    C * metricScalarAt (L.metric.restrictOpen U) x) := by
  obtain ⟨C, hC, hmain⟩ := exists_uniform_spatial_neck_or_cap_core_of_not_isCompact.{u} hδ hδsmall
  refine ⟨C, hC, ?_⟩
  intro P a s G
  obtain ⟨q, hq, hqmain⟩ := hmain P a s G
  refine ⟨q, hq, ?_⟩
  intro L c U hnoncompact p x hqx nk z level hlevel hx
  have hcomp : connectedComponent x.val = connectedComponent c :=
    (connectedComponent_eq x.property).symm
  have hxnoncompact : ¬ IsCompact (connectedComponent x.val) := by
    rwa [hcomp]
  obtain ⟨nk₀, _, hmap, _, _, _⟩ := nk.exists_of_restrictOpen
  have hx₀ : nk₀.map (z, level) = x.val := by
    rw [hmap, hx]
  have hq₀ : q < metricScalarAt L.metric x.val := by
    simpa only [DifferentialGeometry.Geometry.Curvature.RicciRestriction.metricScalarAt_restrictOpen] using hqx
  rcases hqmain L p.val x.val hq₀ hxnoncompact nk₀ z level hlevel hx₀ with
    hn | hc
  · obtain ⟨newNeck⟩ := hn
    have hcapture : newNeck.map '' (univ ×ˢ Ioo (-δ⁻¹) δ⁻¹) ⊆ (U : Set G.terminalRegularOpen) := by
      change _ ⊆ connectedComponent c
      rw [← hcomp]
      exact newNeck.controlled_range_subset_connectedComponent
    exact Or.inl ⟨newNeck.restrictOpen hcapture⟩
  · obtain ⟨K₀, ⟨model⟩, hinside, hscalar⟩ := hc
    have hxK : x.val ∈ K₀.carrier := interior_subset (hinside
        ⟨(z, level), ⟨mem_univ _, abs_le.mp hlevel⟩, hx₀⟩)
    have hKU : K₀.carrier ⊆ U := by
      change K₀.carrier ⊆ connectedComponent c
      rw [← hcomp]
      exact K₀.connected.subset_connectedComponent hxK
    let K := K₀.restrictOpen U hKU
    refine Or.inr ⟨K, model.nonempty_preimage_open U hKU, ?_, ?_⟩
    · rw [Geometry.Neck.CompactDomain.interior_restrictOpen_carrier]
      rintro w ⟨v, hv, rfl⟩
      exact hinside ⟨v, hv, hmap v⟩
    · intro w hw
      simpa only [DifferentialGeometry.Geometry.Curvature.RicciRestriction.metricScalarAt_restrictOpen] using hscalar w.val hw

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
end
end

section

noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_uniform_disjoint_spherical_region_with_exterior_alternatives_of_canonical_neighborhoods :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, δ ≤ η →
      ∀ C1 C2 q : ℝ, 0 < q →
      ∀ (P : OrientedThreeStage.{u}) (a s : ℝ) (G : P.IncomingSlab a s)
        (L : G.TerminalLimitMetric),
        (∀ x t, t ∈ Ioo a s → q < G.flow.scalar t x →
          ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) (δ / 4) C1 C2 x t,
            W.capTubeHasNeckChart (δ / 4)) →
        ∀ (A B : ℝ) (y : G.terminalRegularOpen),
          q < B → (2 * C2) * A ≤ B → metricScalarAt L.metric y ≤ B →
          ¬ IsCompact (connectedComponent y) →
          ∃ (ι : Type u) (v : ι → G.terminalRegularOpen)
            (neck : ∀ i, Geometry.Neck.SpatialNeck L.metric δ (v i)) (level : ι → ℝ)
            (b : Finset ι) (W : Set G.terminalRegularOpen),
            b.Nonempty ∧ IsCompact W ∧ closure (interior W) = W ∧
            {x : G.terminalRegularOpen | x ∈ connectedComponent y ∧ metricScalarAt L.metric x ≤ B}
              ⊆ interior W ∧ W ⊆ connectedComponent y ∧
            (∀ x ∈ W, metricScalarAt L.metric x ≤ 8 * C2^2 * B) ∧
            (b : Set ι).PairwiseDisjoint
              (fun i => range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck i).map (z, level i))) ∧
            frontier W = ⋃ i ∈ b, range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck i).map (z, level i)) ∧
            (∀ x ∈ frontier W, 2 * B < metricScalarAt L.metric x) ∧
            (∀ i ∈ b, |level i| ≤ 3 ∧
              IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.SphereModel ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck i).map (z, level i)) ∧
              (∀ z ∈ (univ ×ˢ Icc (-101 : ℝ) 101 : Set Geometry.Neck.Cylinder),
                2 * B < metricScalarAt L.metric ((neck i).map z) ∧
                  metricScalarAt L.metric ((neck i).map z) ≤ 8 * C2^2 * B) ∧
              (neck i).cylindricalChart.metricCloseOn L.metric δ
                {z : (neck i).cylindricalChart.domain | z.val.2 ∈ Icc (-101 : ℝ) 101} ∧
              (∀ z t, t ∈ Icc (-101 : ℝ) 101 → (z, t) ∈ (neck i).cylindricalChart.domain) ∧
              ∃ r σ : ℝ, 0 < r ∧ r ≤ 1 ∧ (σ = 1 ∨ σ = -1) ∧
                (∀ z, ∀ t ∈ Ioo (-r) r, (z, level i + σ * t) ∈ (neck i).map.source) ∧
                (∀ z, ∀ t ∈ Ioo (-r) r,
                  (neck i).map (z, level i + σ * t) ∈ W ↔ t ≤ 0) ∧
                ∀ z, ∀ t ∈ Ioo (-r) r,
                  (neck i).map (z, level i + σ * t) ∈ interior W ↔ t < 0) ∧
            ∀ V : Set G.terminalRegularOpen, W ⊆ V →
              ∀ x ∈ connectedComponent y, x ∉ interior V →
                B < metricScalarAt L.metric x ∧
                ∀ (p : G.terminalRegularOpen) (nk : Geometry.Neck.SpatialNeck L.metric δ p)
                  (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (level : ℝ), |level| ≤ 4 → nk.map (z, level) = x →
                  Nonempty (Geometry.Neck.SpatialNeck L.metric δ x) ∨
                  ∃ K : Geometry.Neck.CompactDomain G.terminalRegularOpen,
                    Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧
                    nk.map '' (univ ×ˢ Icc (-4 : ℝ) 4) ⊆ interior K.carrier ∧
                    (∀ w ∈ K.carrier, A < metricScalarAt L.metric w ∧
                      metricScalarAt L.metric x / (2 * C2) < metricScalarAt L.metric w ∧
                        metricScalarAt L.metric w < (2 * C2) * metricScalarAt L.metric x) := by
  obtain ⟨η, hη, hregion⟩ := exists_uniform_disjoint_spherical_region_of_canonical_neighborhoods.{u}
  refine ⟨min η (1 / 8646), lt_min hη (by norm_num), ?_⟩
  intro δ hδη C1 C2 q hq P a s G L hcanonical A B y hqB hAB hyB hnoncompact
  obtain ⟨x, _, hx⟩ := L.exists_scalar_gt_on_connectedComponent_of_not_isCompact y hnoncompact q
  have hhigh := (L.tendsto_metricScalarAt x).eventually (Ioi_mem_nhds hx)
  have htime : ∀ᶠ t in nhdsWithin s (Iio s), t ∈ Ioo a s := Ioo_mem_nhdsLT G.lt
  obtain ⟨t, ht, hqt⟩ := (htime.and hhigh).exists
  obtain ⟨W, _⟩ := hcanonical x.val t ht hqt
  have hC2 : 1 ≤ C2 := W.one_le_comparison_constant
  have hδsmall : δ ≤ 1 / 8646 := hδη.trans (min_le_right _ _)
  let C := 2 * C2
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hB : 0 < B := hq.trans hqB
  have hqscale : q < 4 * C2 * B := by nlinarith
  obtain ⟨ι, v, neck, level, b, W, hb, hW, hreg, hlow, hcomponent,
    hscalar, hdisjoint, hfront, hfrontscalar, hnecks⟩ :=
    hregion δ (hδη.trans (min_le_left _ _)) C1 C2 q P a s G L hcanonical
      B y hB hqscale hyB hnoncompact
  refine ⟨ι, v, neck, level, b, W, hb, hW, hreg, hlow, hcomponent,
    hscalar, hdisjoint, hfront, hfrontscalar, hnecks, ?_⟩
  intro V hWV x hxcomp hxout
  have hxhigh : B < metricScalarAt L.metric x := by
    by_contra hn
    exact hxout (interior_mono hWV (hlow ⟨hxcomp, le_of_not_gt hn⟩))
  refine ⟨hxhigh, ?_⟩
  intro p nk z level hlevel hx
  have hxnoncompact : ¬ IsCompact (connectedComponent x) := by
    rw [← connectedComponent_eq hxcomp]
    exact hnoncompact
  rcases L.spatial_neck_or_cap_core_of_canonical_neighborhoods_of_not_isCompact
      hδsmall hq p x (fun t ht hx => hcanonical x.val t ht hx)
      (hqB.trans hxhigh) hxnoncompact nk z level hlevel hx with hn | hc
  · exact Or.inl hn
  · obtain ⟨K, hmodel, hinside, hband⟩ := hc
    refine Or.inr ⟨K, hmodel, hinside, ?_⟩
    intro w hw
    have hCpos : 0 < C := zero_lt_one.trans_le hC
    have hAx : A < metricScalarAt L.metric x / C :=
      (lt_div_iff₀ hCpos).mpr (by nlinarith)
    exact ⟨hAx.trans (hband w hw).1, hband w hw⟩

theorem exists_uniform_disjoint_spherical_region_with_exterior_alternatives :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ ≤ η →
      ∃ C C2 : ℝ, 1 ≤ C ∧ 1 ≤ C2 ∧ ∀ (P : OrientedThreeStage.{u}) (a s : ℝ)
        (G : P.IncomingSlab a s), ∃ q : ℝ, 0 < q ∧
        ∀ (L : G.TerminalLimitMetric) (A B : ℝ) (y : G.terminalRegularOpen),
          q < B → C * A ≤ B → metricScalarAt L.metric y ≤ B →
          ¬ IsCompact (connectedComponent y) →
          ∃ (ι : Type u) (v : ι → G.terminalRegularOpen)
            (neck : ∀ i, Geometry.Neck.SpatialNeck L.metric δ (v i)) (level : ι → ℝ)
            (b : Finset ι) (W : Set G.terminalRegularOpen),
            b.Nonempty ∧ IsCompact W ∧ closure (interior W) = W ∧
            {x : G.terminalRegularOpen | x ∈ connectedComponent y ∧ metricScalarAt L.metric x ≤ B}
              ⊆ interior W ∧ W ⊆ connectedComponent y ∧
            (∀ x ∈ W, metricScalarAt L.metric x ≤ 8 * C2^2 * B) ∧
            (b : Set ι).PairwiseDisjoint
              (fun i => range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck i).map (z, level i))) ∧
            frontier W = ⋃ i ∈ b, range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck i).map (z, level i)) ∧
            (∀ x ∈ frontier W, 2 * B < metricScalarAt L.metric x) ∧
            (∀ i ∈ b, |level i| ≤ 3 ∧
              IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.SphereModel ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck i).map (z, level i)) ∧
              (∀ z ∈ (univ ×ˢ Icc (-101 : ℝ) 101 : Set Geometry.Neck.Cylinder),
                2 * B < metricScalarAt L.metric ((neck i).map z) ∧
                  metricScalarAt L.metric ((neck i).map z) ≤ 8 * C2^2 * B) ∧
              (neck i).cylindricalChart.metricCloseOn L.metric δ
                {z : (neck i).cylindricalChart.domain | z.val.2 ∈ Icc (-101 : ℝ) 101} ∧
              (∀ z t, t ∈ Icc (-101 : ℝ) 101 → (z, t) ∈ (neck i).cylindricalChart.domain) ∧
              ∃ r σ : ℝ, 0 < r ∧ r ≤ 1 ∧ (σ = 1 ∨ σ = -1) ∧
                (∀ z, ∀ t ∈ Ioo (-r) r, (z, level i + σ * t) ∈ (neck i).map.source) ∧
                (∀ z, ∀ t ∈ Ioo (-r) r,
                  (neck i).map (z, level i + σ * t) ∈ W ↔ t ≤ 0) ∧
                ∀ z, ∀ t ∈ Ioo (-r) r,
                  (neck i).map (z, level i + σ * t) ∈ interior W ↔ t < 0) ∧
            ∀ V : Set G.terminalRegularOpen, W ⊆ V →
              ∀ x ∈ connectedComponent y, x ∉ interior V →
                B < metricScalarAt L.metric x ∧
                ∀ (p : G.terminalRegularOpen) (nk : Geometry.Neck.SpatialNeck L.metric δ p)
                  (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (level : ℝ), |level| ≤ 4 → nk.map (z, level) = x →
                  Nonempty (Geometry.Neck.SpatialNeck L.metric δ x) ∨
                  ∃ K : Geometry.Neck.CompactDomain G.terminalRegularOpen,
                    Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧
                    nk.map '' (univ ×ˢ Icc (-4 : ℝ) 4) ⊆ interior K.carrier ∧
                    (∀ w ∈ K.carrier, A < metricScalarAt L.metric w ∧
                      metricScalarAt L.metric x / C < metricScalarAt L.metric w ∧
                        metricScalarAt L.metric w < C * metricScalarAt L.metric x) := by
  obtain ⟨eta, heta, hmain⟩ :=
    exists_uniform_disjoint_spherical_region_with_exterior_alternatives_of_canonical_neighborhoods.{u}
  refine ⟨min eta (1 / 8646), lt_min heta (by norm_num), ?_⟩
  intro δ hδ hδη
  have heps : 0 < δ / 4 := by positivity
  have hsmall : δ / 4 < 1 / 11 := by linarith [hδη.trans (min_le_right _ _)]
  obtain ⟨C2, hC2, hcanonical⟩ := exists_uniform_canonical_constants_with_cap_neck_charts.{u} heps hsmall
  refine ⟨2 * C2, C2, by linarith, hC2, ?_⟩
  intro P a s G
  obtain ⟨q, hq, hcanonical⟩ := hcanonical P a s G
  refine ⟨q, hq, ?_⟩
  intro L
  exact hmain δ (hδη.trans (min_le_left _ _)) C2 C2 q hq P a s G L
    (fun x t ht hx => hcanonical x t ⟨ht.1.le, ht.2⟩ hx.le)

theorem exists_uniform_disjoint_spherical_region_on_component_with_exterior_alternatives_of_canonical_neighborhoods :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, δ ≤ η →
      ∀ C1 C2 q : ℝ, 0 < q →
      ∀ (P : OrientedThreeStage.{u}) (a s : ℝ) (G : P.IncomingSlab a s)
        (L : G.TerminalLimitMetric),
        (∀ x t, t ∈ Ioo a s → q < G.flow.scalar t x →
          ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) (δ / 4) C1 C2 x t,
            W.capTubeHasNeckChart (δ / 4)) →
        ∀ (A B : ℝ) (y : G.terminalRegularOpen),
          q < B → (2 * C2) * A ≤ B → metricScalarAt L.metric y ≤ B →
          ¬ IsCompact (connectedComponent y) →
          let U := connectedComponentOpen (I := ThreeManifold.CapCore.ThreeSpaceModel) y
          ∃ (ι : Type u) (_ : Finite ι) (_ : Nonempty ι)
            (v : ι → U) (neck : ∀ i, Geometry.Neck.SpatialNeck (L.metric.restrictOpen U) δ (v i))
            (level : ι → ℝ) (W : Set U),
            IsCompact W ∧ closure (interior W) = W ∧
            {x : U | metricScalarAt (L.metric.restrictOpen U) x ≤ B} ⊆ interior W ∧
            (∀ x ∈ W, metricScalarAt (L.metric.restrictOpen U) x ≤ 8 * C2^2 * B) ∧
            Pairwise (fun i j => Disjoint
              (range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck i).map (z, level i)))
              (range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck j).map (z, level j)))) ∧
            frontier W = ⋃ i, range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck i).map (z, level i)) ∧
            (∀ i, |level i| ≤ 3) ∧
            (∀ i, ∃ r σ : ℝ, 0 < r ∧ r ≤ 1 ∧ (σ = 1 ∨ σ = -1) ∧
              (∀ z, ∀ t ∈ Ioo (-r) r, (z, level i + σ * t) ∈ (neck i).map.source) ∧
              (∀ z, ∀ t ∈ Ioo (-r) r,
                (neck i).map (z, level i + σ * t) ∈ W ↔ t ≤ 0) ∧
              ∀ z, ∀ t ∈ Ioo (-r) r,
                (neck i).map (z, level i + σ * t) ∈ interior W ↔ t < 0) ∧
            (∀ x ∈ frontier W, 2 * B < metricScalarAt (L.metric.restrictOpen U) x) ∧
            ∀ V : Set U, W ⊆ V → ∀ x : U, x ∉ interior V →
              B < metricScalarAt (L.metric.restrictOpen U) x ∧
              ∀ (p : U) (nk : Geometry.Neck.SpatialNeck (L.metric.restrictOpen U) δ p)
                (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (level : ℝ), |level| ≤ 4 → nk.map (z, level) = x →
                Nonempty (Geometry.Neck.SpatialNeck (L.metric.restrictOpen U) δ x) ∨
                ∃ K : Geometry.Neck.CompactDomain U,
                  Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧
                  nk.map '' (univ ×ˢ Icc (-4 : ℝ) 4) ⊆ interior K.carrier ∧
                  (∀ w ∈ K.carrier, A < metricScalarAt (L.metric.restrictOpen U) w ∧
                    metricScalarAt (L.metric.restrictOpen U) x / (2 * C2) <
                      metricScalarAt (L.metric.restrictOpen U) w ∧
                    metricScalarAt (L.metric.restrictOpen U) w <
                      (2 * C2) * metricScalarAt (L.metric.restrictOpen U) x) := by
  obtain ⟨η, hη, hmain⟩ :=
    exists_uniform_disjoint_spherical_region_with_exterior_alternatives_of_canonical_neighborhoods.{u}
  refine ⟨η, hη, ?_⟩
  intro δ hδη C1 C2 q hq P a s G L hcanonical A B y hqB hAB hyB hnoncompact U
  obtain ⟨ι, v, neck, level, b, W₀, hb, hW₀, hreg₀, hlow₀, hcomponent,
    hscalar₀, hdisjoint₀, hfront₀, hfrontscalar₀, hgeometry, hmodels⟩ :=
    hmain δ hδη C1 C2 q hq P a s G L hcanonical A B y hqB hAB hyB hnoncompact
  have hlevel (i : ι) (hi : i ∈ b) : |level i| < δ⁻¹ := by
    have hlen : (3 : ℝ) < δ⁻¹ :=
      (lt_inv_comm₀ (by norm_num) (neck i).eps_pos).mpr
        (by linarith [(neck i).eps_small])
    exact ((hgeometry i hi).1).trans_lt hlen
  obtain ⟨v', neck', hpoint, hcenter, hmap, hcompact, hregular, hinterior,
    hfront, hdisjoint⟩ := Geometry.Neck.exists_spatial_neck_frontier_on_connectedComponent b v neck level
      hlevel y hW₀ hreg₀ hcomponent hfront₀ hdisjoint₀
  let W : Set U := Subtype.val ⁻¹' W₀
  let _ : Nonempty {i // i ∈ b} := by
    obtain ⟨i, hi⟩ := hb
    exact ⟨⟨i, hi⟩⟩
  refine ⟨{i // i ∈ b}, inferInstance, inferInstance, v', neck',
    (fun i => level i.val), W, hcompact, hregular, ?_, ?_, hdisjoint, hfront,
    (fun i => (hgeometry i.val i.property).1), ?_, ?_, ?_⟩
  · intro x hx
    rw [hinterior]
    apply hlow₀
    refine ⟨x.property, ?_⟩
    change metricScalarAt (L.metric.restrictOpen U) x ≤ B at hx
    simpa only [DifferentialGeometry.Geometry.Curvature.RicciRestriction.metricScalarAt_restrictOpen] using hx
  · intro x hx
    simpa only [DifferentialGeometry.Geometry.Curvature.RicciRestriction.metricScalarAt_restrictOpen] using
      hscalar₀ x.val hx
  · intro i
    obtain ⟨hlev, _, _, _, _, r, σ, hr, hr1, hσ, _, hside, hint⟩ :=
      hgeometry i.val i.property
    have hlen : (4 : ℝ) < δ⁻¹ :=
      (lt_inv_comm₀ (by norm_num) (neck i.val).eps_pos).mpr
        (by linarith [(neck i.val).eps_small])
    have hwindow (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (t : ℝ) (ht : t ∈ Ioo (-r) r) :
        (z, level i.val + σ * t) ∈ univ ×ˢ Ioo (-δ⁻¹) δ⁻¹ := by
      refine ⟨mem_univ _, ?_⟩
      rcases hσ with hσ | hσ
      · rw [hσ, one_mul]
        constructor <;> linarith [(abs_le.mp hlev).1, (abs_le.mp hlev).2, ht.1, ht.2]
      · rw [hσ, neg_one_mul]
        constructor <;> linarith [(abs_le.mp hlev).1, (abs_le.mp hlev).2, ht.1, ht.2]
    refine ⟨r, σ, hr, hr1, hσ, ?_, ?_, ?_⟩
    · intro z t ht
      exact (neck' i).domain (hwindow z t ht)
    · intro z t ht
      change ((neck' i).map (z, level i.val + σ * t) : G.terminalRegularOpen) ∈ W₀ ↔ t ≤ 0
      rw [hmap i _ (hwindow z t ht)]
      exact hside z t ht
    · intro z t ht
      rw [hinterior]
      change ((neck' i).map (z, level i.val + σ * t) : G.terminalRegularOpen) ∈ interior W₀ ↔ t < 0
      rw [hmap i _ (hwindow z t ht)]
      exact hint z t ht
  · intro x hx
    have hx₀ : x.val ∈ frontier W₀ := by
      have heq := U.isOpenEmbedding'.isOpenMap.preimage_frontier_eq_frontier_preimage
        continuous_subtype_val W₀
      exact heq.superset hx
    simpa only [DifferentialGeometry.Geometry.Curvature.RicciRestriction.metricScalarAt_restrictOpen] using
      hfrontscalar₀ x.val hx₀
  · intro V hWV x hxout
    let V₀ : Set G.terminalRegularOpen := Subtype.val '' V
    have hW₀V₀ : W₀ ⊆ V₀ := by
      intro w hw
      exact ⟨⟨w, hcomponent hw⟩, hWV hw, rfl⟩
    have hxout₀ : x.val ∉ interior V₀ := by
      intro hxint
      apply hxout
      have heq := U.isOpenEmbedding'.isOpenMap.preimage_interior_eq_interior_preimage
        continuous_subtype_val V₀
      have hxpre : x ∈ interior ((Subtype.val : U → G.terminalRegularOpen) ⁻¹' V₀) :=
        heq ▸ hxint
      simpa only [V₀, preimage_image_eq _ Subtype.val_injective] using hxpre
    obtain ⟨hxhigh, hmodel⟩ := hmodels V₀ hW₀V₀ x.val x.property hxout₀
    refine ⟨?_, ?_⟩
    · simpa only [DifferentialGeometry.Geometry.Curvature.RicciRestriction.metricScalarAt_restrictOpen] using hxhigh
    · intro p nk z height hheight hx
      obtain ⟨nk₀, _, hnkmap, _, _, _⟩ := nk.exists_of_restrictOpen
      have hx₀ : nk₀.map (z, height) = x.val := by rw [hnkmap, hx]
      rcases hmodel p.val nk₀ z height hheight hx₀ with hn | hc
      · obtain ⟨newNeck⟩ := hn
        have hcomp : connectedComponent x.val = connectedComponent y :=
          (connectedComponent_eq x.property).symm
        have hcapture : newNeck.map '' (univ ×ˢ Ioo (-δ⁻¹) δ⁻¹) ⊆ U := by
          change _ ⊆ connectedComponent y
          rw [← hcomp]
          exact newNeck.controlled_range_subset_connectedComponent
        exact Or.inl ⟨newNeck.restrictOpen hcapture⟩
      · obtain ⟨K₀, ⟨model⟩, hinside, hscalar⟩ := hc
        have hxK : x.val ∈ K₀.carrier := interior_subset (hinside
          ⟨(z, height), ⟨mem_univ _, abs_le.mp hheight⟩, hx₀⟩)
        have hKU : K₀.carrier ⊆ U := by
          change K₀.carrier ⊆ connectedComponent y
          rw [← (connectedComponent_eq x.property).symm]
          exact K₀.connected.subset_connectedComponent hxK
        let K := K₀.restrictOpen U hKU
        refine Or.inr ⟨K, model.nonempty_preimage_open U hKU, ?_, ?_⟩
        · rw [Geometry.Neck.CompactDomain.interior_restrictOpen_carrier]
          rintro w ⟨v, hv, rfl⟩
          exact hinside ⟨v, hv, hnkmap v⟩
        · intro w hw
          simpa only [DifferentialGeometry.Geometry.Curvature.RicciRestriction.metricScalarAt_restrictOpen] using
            hscalar w.val hw

theorem exists_uniform_disjoint_spherical_region_on_component_with_exterior_alternatives :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ ≤ η →
      ∃ C C2 : ℝ, 1 ≤ C ∧ 1 ≤ C2 ∧ ∀ (P : OrientedThreeStage.{u}) (a s : ℝ)
        (G : P.IncomingSlab a s), ∃ q : ℝ, 0 < q ∧
        ∀ (L : G.TerminalLimitMetric) (A B : ℝ) (y : G.terminalRegularOpen),
          q < B → C * A ≤ B → metricScalarAt L.metric y ≤ B →
          ¬ IsCompact (connectedComponent y) →
          let U := connectedComponentOpen (I := ThreeManifold.CapCore.ThreeSpaceModel) y
          ∃ (ι : Type u) (_ : Finite ι) (_ : Nonempty ι)
            (v : ι → U) (neck : ∀ i, Geometry.Neck.SpatialNeck (L.metric.restrictOpen U) δ (v i))
            (level : ι → ℝ) (W : Set U),
            IsCompact W ∧ closure (interior W) = W ∧
            {x : U | metricScalarAt (L.metric.restrictOpen U) x ≤ B} ⊆ interior W ∧
            (∀ x ∈ W, metricScalarAt (L.metric.restrictOpen U) x ≤ 8 * C2^2 * B) ∧
            Pairwise (fun i j => Disjoint
              (range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck i).map (z, level i)))
              (range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck j).map (z, level j)))) ∧
            frontier W = ⋃ i, range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck i).map (z, level i)) ∧
            (∀ i, |level i| ≤ 3) ∧
            (∀ i, ∃ r σ : ℝ, 0 < r ∧ r ≤ 1 ∧ (σ = 1 ∨ σ = -1) ∧
              (∀ z, ∀ t ∈ Ioo (-r) r, (z, level i + σ * t) ∈ (neck i).map.source) ∧
              (∀ z, ∀ t ∈ Ioo (-r) r,
                (neck i).map (z, level i + σ * t) ∈ W ↔ t ≤ 0) ∧
              ∀ z, ∀ t ∈ Ioo (-r) r,
                (neck i).map (z, level i + σ * t) ∈ interior W ↔ t < 0) ∧
            (∀ x ∈ frontier W, 2 * B < metricScalarAt (L.metric.restrictOpen U) x) ∧
            ∀ V : Set U, W ⊆ V → ∀ x : U, x ∉ interior V →
              B < metricScalarAt (L.metric.restrictOpen U) x ∧
              ∀ (p : U) (nk : Geometry.Neck.SpatialNeck (L.metric.restrictOpen U) δ p)
                (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (level : ℝ), |level| ≤ 4 → nk.map (z, level) = x →
                Nonempty (Geometry.Neck.SpatialNeck (L.metric.restrictOpen U) δ x) ∨
                ∃ K : Geometry.Neck.CompactDomain U,
                  Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧
                  nk.map '' (univ ×ˢ Icc (-4 : ℝ) 4) ⊆ interior K.carrier ∧
                  (∀ w ∈ K.carrier, A < metricScalarAt (L.metric.restrictOpen U) w ∧
                    metricScalarAt (L.metric.restrictOpen U) x / C <
                      metricScalarAt (L.metric.restrictOpen U) w ∧
                    metricScalarAt (L.metric.restrictOpen U) w <
                      C * metricScalarAt (L.metric.restrictOpen U) x) := by
  obtain ⟨eta, heta, hmain⟩ :=
    exists_uniform_disjoint_spherical_region_on_component_with_exterior_alternatives_of_canonical_neighborhoods.{u}
  refine ⟨min eta (1 / 8646), lt_min heta (by norm_num), ?_⟩
  intro δ hδ hδη
  have heps : 0 < δ / 4 := by positivity
  have hsmall : δ / 4 < 1 / 11 := by linarith [hδη.trans (min_le_right _ _)]
  obtain ⟨C2, hC2, hcanonical⟩ := exists_uniform_canonical_constants_with_cap_neck_charts.{u} heps hsmall
  refine ⟨2 * C2, C2, by linarith, hC2, ?_⟩
  intro P a s G
  obtain ⟨q, hq, hcanonical⟩ := hcanonical P a s G
  refine ⟨q, hq, ?_⟩
  intro L
  exact hmain δ (hδη.trans (min_le_left _ _)) C2 C2 q hq P a s G L
    (fun x t ht hx => hcanonical x t ⟨ht.1.le, ht.2⟩ hx.le)

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
end
end

noncomputable section
open Set Manifold
open DifferentialGeometry.Topology (SmoothTwoSidedCollar)
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

namespace RicciFlow.Surgery.Contract.OneStepIncoming
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

def withNeckRadius (D : OneStepIncoming.{u}) (ρ : ℝ → ℝ)
    (hρ : ∀ t, 0 ≤ t → 0 < ρ t) : OneStepIncoming.{u} :=
  { D with parameters := D.parameters.withNeckRadius ρ hρ }

@[simp] theorem withNeckRadius_slab (D : OneStepIncoming.{u}) (ρ : ℝ → ℝ)
    (hρ : ∀ t, 0 ≤ t → 0 < ρ t) : (D.withNeckRadius ρ hρ).slab = D.slab := rfl

@[simp] theorem withNeckRadius_terminal (D : OneStepIncoming.{u}) (ρ : ℝ → ℝ)
    (hρ : ∀ t, 0 ≤ t → 0 < ρ t) : (D.withNeckRadius ρ hρ).terminal = D.terminal := rfl

@[simp] theorem withNeckRadius_delta (D : OneStepIncoming.{u}) (ρ : ℝ → ℝ)
    (hρ : ∀ t, 0 ≤ t → 0 < ρ t) :
    (D.withNeckRadius ρ hρ).parameters.delta = D.parameters.delta := rfl

@[simp] theorem withNeckRadius_neckRadius (D : OneStepIncoming.{u}) (ρ : ℝ → ℝ)
    (hρ : ∀ t, 0 ≤ t → 0 < ρ t) :
    (D.withNeckRadius ρ hρ).parameters.neckRadius = ρ := rfl

theorem hasRecenterConstants_withNeckRadius (D : OneStepIncoming.{u}) (ρ : ℝ → ℝ)
    (hρ : ∀ t, 0 ≤ t → 0 < ρ t) (h : Surgery.Topology.HasRecenterConstants.{u} D.parameters) :
    Surgery.Topology.HasRecenterConstants.{u} (D.withNeckRadius ρ hρ).parameters :=
  h.withNeckRadius hρ

theorem exists_neckRadius_finite_spherical_barrier_cover
    {η : ℝ} (hη : 0 < η) (hηsmall : η < 1 / 20000) :
    ∃ C2 : ℝ, 1 ≤ C2 ∧ ∀ D : OneStepIncoming.{u},
      ∃ (ρ : ℝ → ℝ) (hρ : ∀ t, 0 ≤ t → 0 < ρ t),
        (∀ t, 0 ≤ t → ρ t ≤ D.parameters.neckRadius t) ∧
        (Antitone D.parameters.neckRadius → Antitone ρ) ∧
        (AntitoneOn D.parameters.neckRadius (Ici 0) → AntitoneOn ρ (Ici 0)) ∧
        let D' := D.withNeckRadius ρ hρ
        let A := ((D'.parameters.delta D'.endTime *
          D'.parameters.neckRadius D'.endTime) ^ 2)⁻¹
        ∀ y : D'.slab.terminalRegularOpen, metricScalarAt D'.terminal.metric y ≤ A →
          ¬ IsCompact (connectedComponent y) →
        ∃ (s : Finset {z : D'.slab.terminalRegularOpen //
            z ∈ connectedComponent y ∧ metricScalarAt D'.terminal.metric z = 4 * C2 * A})
          (K : {z : D'.slab.terminalRegularOpen //
            z ∈ connectedComponent y ∧ metricScalarAt D'.terminal.metric z = 4 * C2 * A} →
              Geometry.Neck.CompactDomain D'.slab.terminalRegularOpen),
          s.Nonempty ∧
          {z : D'.slab.terminalRegularOpen | z ∈ connectedComponent y ∧ metricScalarAt D'.terminal.metric z = 4 * C2 * A} ⊆
            ⋃ p ∈ s, interior (K p).carrier ∧
          (∀ p ∈ s, p.val ∈ interior (K p).carrier ∧ (K p).carrier ⊆ connectedComponent y ∧
            (∀ z ∈ (K p).carrier, 2 * A < metricScalarAt D'.terminal.metric z ∧
              metricScalarAt D'.terminal.metric z ≤ 8 * C2 ^ 2 * A) ∧
            ∃ (v : D'.slab.terminalRegularOpen) (nk : Geometry.Neck.SpatialNeck D'.terminal.metric η v),
          (∀ z ∈ (univ ×ˢ Icc (-101 : ℝ) 101 : Set Geometry.Neck.Cylinder),
            2 * A < metricScalarAt D'.terminal.metric (nk.map z) ∧ metricScalarAt D'.terminal.metric (nk.map z) ≤ 8 * C2 ^ 2 * A) ∧
          nk.cylindricalChart.metricCloseOn D'.terminal.metric η
            {z : nk.cylindricalChart.domain | z.val.2 ∈ Icc (-101 : ℝ) 101} ∧
          (∀ q z, z ∈ Icc (-101 : ℝ) 101 → (q, z) ∈ nk.cylindricalChart.domain) ∧
          (((K p).carrier = nk.map '' (univ ×ˢ Icc (-3 : ℝ) 3) ∧
            frontier (K p).carrier = range (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q, -3)) ∪
              range (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q, 3)) ∧
            Disjoint (range (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q, -3)))
              (range (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q, 3))) ∧
            (∀ b ∈ ({-3, 3} : Set ℝ), IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q, b))) ∧
            ∃ (cneg : SmoothTwoSidedCollar DifferentialGeometry.Geometry.Neck.SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q, -3)))
              (cpos : SmoothTwoSidedCollar DifferentialGeometry.Geometry.Neck.SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q, 3))),
              cneg.radius < 1 ∧ cpos.radius < 1 ∧
              (∀ q, cneg.toFun q = nk.map (q.1, -3 - (q.2 : ℝ)) ∧
                (cneg.toFun q ∈ (K p).carrier ↔ (q.2 : ℝ) ≤ 0)) ∧
              (∀ q, cpos.toFun q = nk.map (q.1, 3 + (q.2 : ℝ)) ∧
                (cpos.toFun q ∈ (K p).carrier ↔ (q.2 : ℝ) ≤ 0))) ∨
          (frontier (K p).carrier = range (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q, 1 / 2)) ∧
            IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q, 1 / 2)) ∧
            ∃ c : SmoothTwoSidedCollar DifferentialGeometry.Geometry.Neck.SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q, 1 / 2)),
              c.radius < 1 / 4 ∧ ∀ q,
                c.toFun q = nk.map (q.1, 1 / 2 + (q.2 : ℝ)) ∧
                  (c.toFun q ∈ (K p).carrier ↔ (q.2 : ℝ) ≤ 0)))) ∧
          IsCompact (⋃ p ∈ s, frontier (K p).carrier) ∧
          Disjoint {z : D'.slab.terminalRegularOpen | metricScalarAt D'.terminal.metric z ≤ A}
            (⋃ p ∈ s, frontier (K p).carrier) := by
  obtain ⟨C2, hC2, hbarrier⟩ :=
    DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.exists_uniform_finite_spherical_barrier_cover.{u} hη hηsmall
  refine ⟨C2, hC2, ?_⟩
  intro D
  obtain ⟨q, _, hcover⟩ := hbarrier D.stage D.startTime D.endTime D.slab
  have htime : 0 ≤ D.endTime := D.startTime_nonneg.trans D.startTime_lt_endTime.le
  have hC : 0 < 4 * C2 := by linarith
  obtain ⟨ρ, hρ, hρle, hmono, hmonoOn, hscale⟩ :=
    D.parameters.exists_neckRadius_le_cutoff_scale_gt htime hC q
  refine ⟨ρ, hρ, hρle, hmono, hmonoOn, ?_⟩
  let D' := D.withNeckRadius ρ hρ
  let A := ((D'.parameters.delta D'.endTime *
    D'.parameters.neckRadius D'.endTime) ^ 2)⁻¹
  have hA : 0 < A := inv_pos.mpr (sq_pos_of_pos
    (mul_pos (D.parameters.delta_pos D.endTime htime) (hρ D.endTime htime)))
  dsimp only
  intro y hy hnoncompact
  exact hcover D.terminal A y hA hscale hy hnoncompact

theorem exists_neckRadius_spherical_region_with_exterior_alternatives_of_canonical_neighborhoods :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ ≤ η →
      ∀ C1 C2 q : ℝ, 1 ≤ C2 → 0 < q →
      ∀ D : OneStepIncoming.{u},
        (∀ x t, t ∈ Ioo D.startTime D.endTime → q < D.slab.flow.scalar t x →
          ∃ W : CanonicalWitness D.slab.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ D.slab.lt) (δ / 4) C1 C2 x t,
            W.capTubeHasNeckChart (δ / 4)) →
        ∀ q' : ℝ, q ≤ q' →
        ∃ (ρ : ℝ → ℝ) (hρ : ∀ t, 0 ≤ t → 0 < ρ t),
          (∀ t, 0 ≤ t → ρ t ≤ D.parameters.neckRadius t) ∧
          (Antitone D.parameters.neckRadius → Antitone ρ) ∧
          (AntitoneOn D.parameters.neckRadius (Ici 0) → AntitoneOn ρ (Ici 0)) ∧
          (Surgery.Topology.HasRecenterConstants.{u} D.parameters →
            Surgery.Topology.HasRecenterConstants.{u} (D.withNeckRadius ρ hρ).parameters) ∧
          D.parameters.delta D.endTime * ρ D.endTime ≤ D.parameters.protectedRadius D.endTime ∧
          q' < (2 * C2) * ((D.parameters.delta D.endTime * ρ D.endTime)^2)⁻¹ ∧
          ((D.parameters.delta D.endTime * ρ D.endTime)^2)⁻¹ ≤
            max (max ((D.parameters.delta D.endTime * D.parameters.neckRadius D.endTime)^2)⁻¹
              ((D.parameters.protectedRadius D.endTime)^2)⁻¹) (4 * (max q' 0 + 1) / (2 * C2)) ∧
          let D' := D.withNeckRadius ρ hρ
          let A := ((D'.parameters.delta D'.endTime * D'.parameters.neckRadius D'.endTime) ^ 2)⁻¹
          ∀ y : D'.slab.terminalRegularOpen, metricScalarAt D'.terminal.metric y ≤ A →
            ¬ IsCompact (connectedComponent y) →
            let U := connectedComponentOpen (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) y
            ∃ (ι : Type u) (_ : Finite ι) (_ : Nonempty ι)
              (v : ι → U) (neck : ∀ i, Geometry.Neck.SpatialNeck (D'.terminal.metric.restrictOpen U) δ (v i))
              (level : ι → ℝ) (W : Set U),
              IsCompact W ∧ closure (interior W) = W ∧
              {x : U | metricScalarAt (D'.terminal.metric.restrictOpen U) x ≤ (2 * C2) * A} ⊆ interior W ∧
              {x : U | metricScalarAt (D'.terminal.metric.restrictOpen U) x ≤
                ((D.parameters.protectedRadius D.endTime) ^ 2)⁻¹} ⊆ interior W ∧
              (∀ x ∈ W, metricScalarAt (D'.terminal.metric.restrictOpen U) x ≤ (8 * C2 ^ 2 * (2 * C2)) * A) ∧
              Pairwise (fun i j => Disjoint
                (range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck i).map (z, level i)))
                (range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck j).map (z, level j)))) ∧
              frontier W = ⋃ i, range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck i).map (z, level i)) ∧
              (∀ i, |level i| ≤ 3) ∧
              (∀ i, ∃ r σ : ℝ, 0 < r ∧ r ≤ 1 ∧ (σ = 1 ∨ σ = -1) ∧
                (∀ z, ∀ t ∈ Ioo (-r) r, (z, level i + σ * t) ∈ (neck i).map.source) ∧
                (∀ z, ∀ t ∈ Ioo (-r) r,
                  (neck i).map (z, level i + σ * t) ∈ W ↔ t ≤ 0) ∧
                ∀ z, ∀ t ∈ Ioo (-r) r,
                  (neck i).map (z, level i + σ * t) ∈ interior W ↔ t < 0) ∧
              (∀ x ∈ frontier W, 2 * ((2 * C2) * A) < metricScalarAt (D'.terminal.metric.restrictOpen U) x) ∧
              ∀ V : Set U, W ⊆ V → ∀ x : U, x ∉ interior V →
                (2 * C2) * A < metricScalarAt (D'.terminal.metric.restrictOpen U) x ∧
                ∀ (p : U) (nk : Geometry.Neck.SpatialNeck (D'.terminal.metric.restrictOpen U) δ p)
                  (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (level : ℝ), |level| ≤ 4 → nk.map (z, level) = x →
                  Nonempty (Geometry.Neck.SpatialNeck (D'.terminal.metric.restrictOpen U) δ x) ∨
                  ∃ K : Geometry.Neck.CompactDomain U,
                    Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧
                    nk.map '' (univ ×ˢ Icc (-4 : ℝ) 4) ⊆ interior K.carrier ∧
                    (∀ w ∈ K.carrier, A < metricScalarAt (D'.terminal.metric.restrictOpen U) w ∧
                      metricScalarAt (D'.terminal.metric.restrictOpen U) x / (2 * C2) <
                        metricScalarAt (D'.terminal.metric.restrictOpen U) w ∧
                      metricScalarAt (D'.terminal.metric.restrictOpen U) w <
                        (2 * C2) * metricScalarAt (D'.terminal.metric.restrictOpen U) x) := by
  obtain ⟨η, hη, hmain⟩ :=
    DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.exists_uniform_disjoint_spherical_region_on_component_with_exterior_alternatives_of_canonical_neighborhoods.{u}
  refine ⟨η, hη, ?_⟩
  intro δ hδ hδη C1 C2 q hC2 hq D hcanonical q' hqq'
  let C := 2 * C2
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hs : 0 ≤ D.endTime := D.startTime_nonneg.trans D.startTime_lt_endTime.le
  have hd : 0 < D.parameters.delta D.endTime := D.parameters.delta_pos _ hs
  obtain ⟨ρ, hρ, hρle, hmono, hmonoOn, hprotect, hscale, hscaleBound⟩ :=
    D.parameters.exists_neckRadius_le_protected_cutoff_scale_gt_with_bound hs hCpos q'
  refine ⟨ρ, hρ, hρle, hmono, hmonoOn,
    (fun h => h.withNeckRadius hρ), hprotect, hscale, hscaleBound, ?_⟩
  let D' := D.withNeckRadius ρ hρ
  let A := ((D'.parameters.delta D'.endTime * D'.parameters.neckRadius D'.endTime) ^ 2)⁻¹
  have hprod : 0 < D.parameters.delta D.endTime * ρ D.endTime := mul_pos hd (hρ _ hs)
  have hA : 0 < A := inv_pos.mpr (sq_pos_of_pos hprod)
  have hAle : A ≤ C * A := by nlinarith
  have hprotected : ((D.parameters.protectedRadius D.endTime) ^ 2)⁻¹ ≤ A := by
    apply inv_anti₀ (sq_pos_of_pos hprod)
    nlinarith
  dsimp only
  intro y hy hnoncompact
  obtain ⟨ι, hi, hne, v, neck, level, W, hW, hreg, hlow, hupper,
    hdisjoint, hfront, hlevel, hcollar, hfrontscalar, hexterior⟩ :=
    hmain δ hδη C1 C2 q hq D.stage D.startTime D.endTime D.slab D.terminal
      hcanonical A (C * A) y (hqq'.trans_lt hscale) le_rfl (hy.trans hAle) hnoncompact
  refine ⟨ι, hi, hne, v, neck, level, W, hW, hreg, hlow,
    (fun x hx => hlow (hx.trans (hprotected.trans hAle))), ?_,
    hdisjoint, hfront, hlevel, hcollar, hfrontscalar, hexterior⟩
  intro x hx
  exact (hupper x hx).trans_eq (by change 8 * C2^2 * (C * A) = 8 * C2^2 * C * A; ring)

theorem exists_neckRadius_disjoint_spherical_region_with_exterior_alternatives_and_scale_bound :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ ≤ η →
      ∃ C Λ : ℝ, 1 ≤ C ∧ 1 ≤ Λ ∧ ∀ D : OneStepIncoming.{u},
        ∃ q : ℝ, 0 < q ∧ ∀ q' : ℝ, q ≤ q' →
        ∃ (ρ : ℝ → ℝ) (hρ : ∀ t, 0 ≤ t → 0 < ρ t),
          (∀ t, 0 ≤ t → ρ t ≤ D.parameters.neckRadius t) ∧
          (Antitone D.parameters.neckRadius → Antitone ρ) ∧
          (AntitoneOn D.parameters.neckRadius (Ici 0) → AntitoneOn ρ (Ici 0)) ∧
          (Surgery.Topology.HasRecenterConstants.{u} D.parameters →
            Surgery.Topology.HasRecenterConstants.{u} (D.withNeckRadius ρ hρ).parameters) ∧
          D.parameters.delta D.endTime * ρ D.endTime ≤ D.parameters.protectedRadius D.endTime ∧
          q' < C * ((D.parameters.delta D.endTime * ρ D.endTime)^2)⁻¹ ∧
          ((D.parameters.delta D.endTime * ρ D.endTime)^2)⁻¹ ≤
            max (max ((D.parameters.delta D.endTime * D.parameters.neckRadius D.endTime)^2)⁻¹
              ((D.parameters.protectedRadius D.endTime)^2)⁻¹) (4 * (max q' 0 + 1) / C) ∧
          let D' := D.withNeckRadius ρ hρ
          let A := ((D'.parameters.delta D'.endTime * D'.parameters.neckRadius D'.endTime) ^ 2)⁻¹
          ∀ y : D'.slab.terminalRegularOpen, metricScalarAt D'.terminal.metric y ≤ A →
            ¬ IsCompact (connectedComponent y) →
            let U := connectedComponentOpen (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) y
            ∃ (ι : Type u) (_ : Finite ι) (_ : Nonempty ι)
              (v : ι → U) (neck : ∀ i, Geometry.Neck.SpatialNeck (D'.terminal.metric.restrictOpen U) δ (v i))
              (level : ι → ℝ) (W : Set U),
              IsCompact W ∧ closure (interior W) = W ∧
              {x : U | metricScalarAt (D'.terminal.metric.restrictOpen U) x ≤ C * A} ⊆ interior W ∧
              {x : U | metricScalarAt (D'.terminal.metric.restrictOpen U) x ≤
                ((D.parameters.protectedRadius D.endTime) ^ 2)⁻¹} ⊆ interior W ∧
              (∀ x ∈ W, metricScalarAt (D'.terminal.metric.restrictOpen U) x ≤ Λ * A) ∧
              Pairwise (fun i j => Disjoint
                (range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck i).map (z, level i)))
                (range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck j).map (z, level j)))) ∧
              frontier W = ⋃ i, range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck i).map (z, level i)) ∧
              (∀ i, |level i| ≤ 3) ∧
              (∀ i, ∃ r σ : ℝ, 0 < r ∧ r ≤ 1 ∧ (σ = 1 ∨ σ = -1) ∧
                (∀ z, ∀ t ∈ Ioo (-r) r, (z, level i + σ * t) ∈ (neck i).map.source) ∧
                (∀ z, ∀ t ∈ Ioo (-r) r,
                  (neck i).map (z, level i + σ * t) ∈ W ↔ t ≤ 0) ∧
                ∀ z, ∀ t ∈ Ioo (-r) r,
                  (neck i).map (z, level i + σ * t) ∈ interior W ↔ t < 0) ∧
              (∀ x ∈ frontier W, 2 * (C * A) < metricScalarAt (D'.terminal.metric.restrictOpen U) x) ∧
              ∀ V : Set U, W ⊆ V → ∀ x : U, x ∉ interior V →
                C * A < metricScalarAt (D'.terminal.metric.restrictOpen U) x ∧
                ∀ (p : U) (nk : Geometry.Neck.SpatialNeck (D'.terminal.metric.restrictOpen U) δ p)
                  (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (level : ℝ), |level| ≤ 4 → nk.map (z, level) = x →
                  Nonempty (Geometry.Neck.SpatialNeck (D'.terminal.metric.restrictOpen U) δ x) ∨
                  ∃ K : Geometry.Neck.CompactDomain U,
                    Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧
                    nk.map '' (univ ×ˢ Icc (-4 : ℝ) 4) ⊆ interior K.carrier ∧
                    (∀ w ∈ K.carrier, A < metricScalarAt (D'.terminal.metric.restrictOpen U) w ∧
                      metricScalarAt (D'.terminal.metric.restrictOpen U) x / C <
                        metricScalarAt (D'.terminal.metric.restrictOpen U) w ∧
                      metricScalarAt (D'.terminal.metric.restrictOpen U) w <
                        C * metricScalarAt (D'.terminal.metric.restrictOpen U) x) := by
  obtain ⟨eta, heta, hmain⟩ :=
    exists_neckRadius_spherical_region_with_exterior_alternatives_of_canonical_neighborhoods.{u}
  refine ⟨min eta (1 / 8646), lt_min heta (by norm_num), ?_⟩
  intro δ hδ hδη
  have heps : 0 < δ / 4 := by positivity
  have hsmall : δ / 4 < 1 / 11 := by linarith [hδη.trans (min_le_right _ _)]
  obtain ⟨C2, hC2, hcanonical⟩ :=
    DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.exists_uniform_canonical_constants_with_cap_neck_charts.{u} heps hsmall
  have hΛ : 1 ≤ 8 * C2 ^ 2 * (2 * C2) := by
    have hsq : 1 ≤ C2 ^ 2 := by nlinarith
    nlinarith
  refine ⟨2 * C2, 8 * C2 ^ 2 * (2 * C2), by linarith, hΛ, ?_⟩
  intro D
  obtain ⟨q, hq, hcanonical⟩ := hcanonical D.stage D.startTime D.endTime D.slab
  refine ⟨q, hq, ?_⟩
  exact hmain δ hδ (hδη.trans (min_le_left _ _)) C2 C2 q hC2 hq D
    (fun x t ht hx => hcanonical x t ⟨ht.1.le, ht.2⟩ hx.le)

theorem exists_neckRadius_disjoint_spherical_region_with_exterior_alternatives :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ ≤ η →
      ∃ C Λ : ℝ, 1 ≤ C ∧ 1 ≤ Λ ∧ ∀ D : OneStepIncoming.{u},
        ∃ (ρ : ℝ → ℝ) (hρ : ∀ t, 0 ≤ t → 0 < ρ t),
          (∀ t, 0 ≤ t → ρ t ≤ D.parameters.neckRadius t) ∧
          (Antitone D.parameters.neckRadius → Antitone ρ) ∧
          (AntitoneOn D.parameters.neckRadius (Ici 0) → AntitoneOn ρ (Ici 0)) ∧
          (Surgery.Topology.HasRecenterConstants.{u} D.parameters →
            Surgery.Topology.HasRecenterConstants.{u} (D.withNeckRadius ρ hρ).parameters) ∧
          D.parameters.delta D.endTime * ρ D.endTime ≤ D.parameters.protectedRadius D.endTime ∧
          let D' := D.withNeckRadius ρ hρ
          let A := ((D'.parameters.delta D'.endTime * D'.parameters.neckRadius D'.endTime) ^ 2)⁻¹
          ∀ y : D'.slab.terminalRegularOpen, metricScalarAt D'.terminal.metric y ≤ A →
            ¬ IsCompact (connectedComponent y) →
            let U := connectedComponentOpen (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) y
            ∃ (ι : Type u) (_ : Finite ι) (_ : Nonempty ι)
              (v : ι → U) (neck : ∀ i, Geometry.Neck.SpatialNeck (D'.terminal.metric.restrictOpen U) δ (v i))
              (level : ι → ℝ) (W : Set U),
              IsCompact W ∧ closure (interior W) = W ∧
              {x : U | metricScalarAt (D'.terminal.metric.restrictOpen U) x ≤ C * A} ⊆ interior W ∧
              {x : U | metricScalarAt (D'.terminal.metric.restrictOpen U) x ≤
                ((D.parameters.protectedRadius D.endTime) ^ 2)⁻¹} ⊆ interior W ∧
              (∀ x ∈ W, metricScalarAt (D'.terminal.metric.restrictOpen U) x ≤ Λ * A) ∧
              Pairwise (fun i j => Disjoint
                (range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck i).map (z, level i)))
                (range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck j).map (z, level j)))) ∧
              frontier W = ⋃ i, range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck i).map (z, level i)) ∧
              (∀ i, |level i| ≤ 3) ∧
              (∀ i, ∃ r σ : ℝ, 0 < r ∧ r ≤ 1 ∧ (σ = 1 ∨ σ = -1) ∧
                (∀ z, ∀ t ∈ Ioo (-r) r, (z, level i + σ * t) ∈ (neck i).map.source) ∧
                (∀ z, ∀ t ∈ Ioo (-r) r,
                  (neck i).map (z, level i + σ * t) ∈ W ↔ t ≤ 0) ∧
                ∀ z, ∀ t ∈ Ioo (-r) r,
                  (neck i).map (z, level i + σ * t) ∈ interior W ↔ t < 0) ∧
              (∀ x ∈ frontier W, 2 * (C * A) < metricScalarAt (D'.terminal.metric.restrictOpen U) x) ∧
              ∀ V : Set U, W ⊆ V → ∀ x : U, x ∉ interior V →
                C * A < metricScalarAt (D'.terminal.metric.restrictOpen U) x ∧
                ∀ (p : U) (nk : Geometry.Neck.SpatialNeck (D'.terminal.metric.restrictOpen U) δ p)
                  (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (level : ℝ), |level| ≤ 4 → nk.map (z, level) = x →
                  Nonempty (Geometry.Neck.SpatialNeck (D'.terminal.metric.restrictOpen U) δ x) ∨
                  ∃ K : Geometry.Neck.CompactDomain U,
                    Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧
                    nk.map '' (univ ×ˢ Icc (-4 : ℝ) 4) ⊆ interior K.carrier ∧
                    (∀ w ∈ K.carrier, A < metricScalarAt (D'.terminal.metric.restrictOpen U) w ∧
                      metricScalarAt (D'.terminal.metric.restrictOpen U) x / C <
                        metricScalarAt (D'.terminal.metric.restrictOpen U) w ∧
                      metricScalarAt (D'.terminal.metric.restrictOpen U) w <
                        C * metricScalarAt (D'.terminal.metric.restrictOpen U) x) := by
  obtain ⟨η, hη, hproduce⟩ :=
    exists_neckRadius_disjoint_spherical_region_with_exterior_alternatives_and_scale_bound.{u}
  refine ⟨η, hη, ?_⟩
  intro δ hδ hδη
  obtain ⟨C, Λ, hC, hΛ, hproduce⟩ := hproduce δ hδ hδη
  refine ⟨C, Λ, hC, hΛ, ?_⟩
  intro D
  obtain ⟨q, _, hproduce⟩ := hproduce D
  obtain ⟨ρ, hρ, hle, hmono, hmonoOn, hrecenter, hprotect, _, _, hregion⟩ := hproduce q le_rfl
  exact ⟨ρ, hρ, hle, hmono, hmonoOn, hrecenter, hprotect, hregion⟩

end RicciFlow.Surgery.Contract.OneStepIncoming
end DifferentialGeometry
