module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.BallScalarBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.TerminalScalarRay
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceNecks

public section

section
set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Manifold ContDiff ENNReal Topology NNReal

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

variable {P : OrientedThreeStage.{u}} {a b : ℝ}

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem ClosedSlab.nonempty_scaled_spatialNeck_of_minimizing_segment_with_pointwise_witness (A : P.ClosedSlab a b)
    {eps C1 C2 alpha Q : ℝ} (hQ : 0 < Q) (halpha : alpha < 1 / 11)
    (heps : 13000 * (13000 * eps) ≤ alpha)
    {γ : ℝ → (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen} {l t r : ℝ}
    (hlt : l < t) (htr : t < r)
    (hmin : ∀ s ∈ Icc l r, ∀ v ∈ Icc l r, riemannianEDistOf
      (scaleMetric Q hQ (A.endpointTerminalLimitMetric P).metric) (γ s) (γ v) =
        ENNReal.ofReal |s - v|)
    (hWt : ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (A.flow.metric b) eps C1 C2 (γ t).val,
      W.capTubeHasNeckChart eps)
    (hleft : C2 * A.flow.scalar b (γ l).val < A.flow.scalar b (γ t).val)
    (hright : C2 * A.flow.scalar b (γ t).val < A.flow.scalar b (γ r).val) :
    Nonempty (Geometry.Neck.SpatialNeck (scaleMetric Q hQ (A.endpointTerminalLimitMetric P).metric)
      alpha (γ t)) := by
  have hs : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  let γc : ℝ → P.Carrier := fun v => (γ (Real.sqrt Q * v)).val
  have hmem (v : ℝ) (hv : v ∈ Icc (l / Real.sqrt Q) (r / Real.sqrt Q)) :
      Real.sqrt Q * v ∈ Icc l r := by
    constructor
    · have := (div_le_iff₀ hs).mp hv.1
      linarith
    · have := (le_div_iff₀ hs).mp hv.2
      linarith
  have hmin' : ∀ s ∈ Icc (l / Real.sqrt Q) (r / Real.sqrt Q),
      ∀ v ∈ Icc (l / Real.sqrt Q) (r / Real.sqrt Q),
        riemannianEDistOf (A.flow.metric b) (γc s) (γc v) = ENNReal.ofReal |s - v| := by
    intro s hsI v hvI
    have h := hmin _ (hmem s hsI) _ (hmem v hvI)
    rw [DifferentialGeometry.edistOf_scale, A.riemannianEDistOf_endpointTerminalLimitMetric,
      ← mul_sub, abs_mul, abs_of_pos hs, ENNReal.ofReal_mul hs.le] at h
    exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top).mp h
  have hts : Real.sqrt Q * (t / Real.sqrt Q) = t := mul_div_cancel₀ t hs.ne'
  have hls : Real.sqrt Q * (l / Real.sqrt Q) = l := mul_div_cancel₀ l hs.ne'
  have hrs : Real.sqrt Q * (r / Real.sqrt Q) = r := mul_div_cancel₀ r hs.ne'
  obtain ⟨W, hWn⟩ := hWt
  obtain ⟨nk⟩ := W.nonempty_spatialNeck_of_minimizing_segment hWn halpha heps
    (a := l / Real.sqrt Q) (t := t / Real.sqrt Q) (b := r / Real.sqrt Q) (γ := γc)
    (div_lt_div_of_pos_right hlt hs) (div_lt_div_of_pos_right htr hs) hmin'
    (by simp only [γc, hts]) (by simp only [γc, hls]; exact hleft)
    (by simp only [γc, hrs]; exact hright)
  have hU : (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularRegion = univ :=
    A.terminalRegularRegion_eq_univ P
  exact ⟨(nk.restrictOpen (U := (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen)
    (x := γ t) (fun y _ => by
      change y ∈ (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularRegion
      rw [hU]
      trivial)).scaleMetric Q hQ⟩

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage
end
end

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime.Local
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_isometric_ray_with_spatialNecks_of_bounded_threshold_on_region
    (P : ℕ → DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (a s : ℕ → ℝ) (A : ∀ i, (P i).ClosedSlab (a i) (s i))
    (Cgrad : ℝ≥0) (q : ℕ → ℝ) (U : ∀ i, Set (P i).Carrier)
    (hgradient : ∀ i, ∀ y ∈ U i, ∀ t ∈ Ioo (a i) (s i), q i < (A i).flow.scalar t y →
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        |Evolution.Curvature.scalarDifferential
            ((A i).restrictIncoming le_rfl (A i).lt le_rfl).flow t y v| ≤
          Cgrad * (A i).flow.scalar t y * Real.sqrt ((A i).flow.scalar t y) *
            Real.sqrt (((A i).flow.metric t).inner y v v))
    (x : ∀ i, ((A i).restrictIncoming le_rfl (A i).lt le_rfl).terminalRegularOpen)
    (hQ : ∀ i, 1 ≤ (A i).flow.scalar (s i) (x i).val)
    (hqQ : ∀ i, q i ≤ (A i).flow.scalar (s i) (x i).val)
    {eps C1 C2 alpha : ℝ} (halpha : 0 < alpha) (halpha1 : alpha < 1 / 11)
    (heps : 13000 * (13000 * eps) ≤
      min (Geometry.Neck.neckModelTolerance (alpha / 26000)) ((alpha / 26000) / 64))
    (hW : ∀ i, ∀ y ∈ U i, q i < (A i).flow.scalar (s i) y →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((A i).flow.metric (s i)) eps C1 C2 y,
        W.capTubeHasNeckChart eps)
    {rho : ℝ} (hrho : 0 < rho) (f : ℕ → ℕ) (hf : StrictMono f)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 rho))
    (Pl : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (F : Convergence.PointedRiemannianConvergenceMaps
      ({ obj := fun i =>
          { M := ((A i).restrictIncoming le_rfl (A i).lt le_rfl).terminalRegularOpen
            basepoint := x i
            metric := scaleMetric ((A i).flow.scalar (s i) (x i).val)
              (zero_lt_one.trans_le (hQ i)) ((A i).endpointTerminalLimitMetric (P i)).metric } } :
        PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Pl f)
    (M : Convergence.MetricConvergenceData F)
    (hcanonical : ∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (hradial : ∀ z : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint z < ENNReal.ofReal rho)
    (hcompact : ∀ R : ℝ, 0 ≤ R → R < rho →
      IsCompact (riemannianClosedBallOf Pl.metric Pl.basepoint R))
    (hcapture : ∀ n, riemannianClosedBallOf
      (scaleMetric ((A (f n)).flow.scalar (s (f n)) (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((A (f n)).endpointTerminalLimitMetric (P (f n))).metric)
      (x (f n)) (r n) ⊆ F.target n)
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y ∈ F.source n, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
      (1 - ε) * Pl.metric.inner y v v ≤
        (scaleMetric ((A (f n)).flow.scalar (s (f n)) (x (f n)).val)
          (zero_lt_one.trans_le (hQ (f n)))
          ((A (f n)).endpointTerminalLimitMetric (P (f n))).metric).inner (F.map n y)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.map n) y v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.map n) y v))
    (z : ∀ n, ((A (f n)).restrictIncoming le_rfl (A (f n)).lt le_rfl).terminalRegularOpen)
    (hfinite : ∀ n, riemannianEDistOf
      (scaleMetric ((A (f n)).flow.scalar (s (f n)) (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((A (f n)).endpointTerminalLimitMetric (P (f n))).metric)
      (x (f n)) (z n) ≠ ⊤)
    (hdist : Tendsto (fun n => (riemannianEDistOf
      (scaleMetric ((A (f n)).flow.scalar (s (f n)) (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((A (f n)).endpointTerminalLimitMetric (P (f n))).metric)
      (x (f n)) (z n)).toReal) atTop (𝓝 rho))
    (hhigh : Tendsto (fun n => metricScalarAt
      ((A (f n)).endpointTerminalLimitMetric (P (f n))).metric (z n) /
        (A (f n)).flow.scalar (s (f n)) (x (f n)).val) atTop atTop)
    {Rad : ℝ} (hRad : rho < Rad)
    (hU : ∀ i, ∀ y : ((A i).restrictIncoming le_rfl (A i).lt le_rfl).terminalRegularOpen,
      riemannianEDistOf (scaleMetric ((A i).flow.scalar (s i) (x i).val)
        (zero_lt_one.trans_le (hQ i)) ((A i).endpointTerminalLimitMetric (P i)).metric)
        (x i) y < ENNReal.ofReal Rad → ∀ᶠ τ in 𝓝[<] s i,
        riemannianBallOf ((A i).flow.metric τ) y.val
          (2 * (Perelman.CanonicalNeighborhood.localPropagationRadius Cgrad /
            Real.sqrt (2 * (A i).flow.scalar (s i) (x i).val))) ⊆ U i) :
    let _ : EMetricSpace Pl.M := Pl.emetricSpace
    ∃ g : C(Ico 0 rho, Pl.M), Isometry g ∧ g ⟨0, le_rfl, hrho⟩ = Pl.basepoint ∧
      Tendsto (fun t => metricScalarAt Pl.metric (g t))
        (comap (Subtype.val : Ico 0 rho → ℝ) (𝓝 rho)) atTop ∧
      ∀ᶠ t : Ico 0 rho in comap (Subtype.val : Ico 0 rho → ℝ) (𝓝 rho),
        Nonempty (Geometry.Neck.SpatialNeck Pl.metric alpha (g t)) := by
  intro _
  let G := fun i => (A i).restrictIncoming le_rfl (A i).lt le_rfl
  let L := fun i => (A i).endpointTerminalLimitMetric (P i)
  let Q := fun i => (A i).flow.scalar (s i) (x i).val
  have hQpos : ∀ i, 0 < Q i := fun i => zero_lt_one.trans_le (hQ i)
  have hLscalar (i : ℕ) (y : (G i).terminalRegularOpen) :
      metricScalarAt (L i).metric y = (A i).flow.scalar (s i) y.val :=
    RicciRestriction.metricScalarAt_restrictOpen _ _ _
  have hXscalar (i : ℕ) (y : (G i).terminalRegularOpen) :
      metricScalarAt (scaleMetric (Q i) (hQpos i) (L i).metric) y =
        metricScalarAt (L i).metric y / Q i := by
    rw [metricScalarAt_scaleMetric, inv_mul_eq_div]
  have hinner : ∀ R : ℝ, 0 < R → R < rho → ∃ B : ℝ,
      ∀ᶠ n in atTop, ∀ y : (G (f n)).terminalRegularOpen,
        riemannianEDistOf (scaleMetric (Q (f n)) (hQpos (f n)) (L (f n)).metric)
          (x (f n)) y < ENNReal.ofReal R →
            metricScalarAt (L (f n)).metric y / Q (f n) ≤ B := by
    intro R hR hRrho
    obtain ⟨B, hB⟩ :=
      Convergence.exists_eventually_scalar_bound_on_ball_of_pointed_convergence F M hcanonical hR hRrho
        hcompact
    refine ⟨B, hB.mono fun n hn y hy => ?_⟩
    rw [← hXscalar]
    exact hn y hy
  obtain ⟨κ₁, hκ₁, A', ell, y, γ, _, hAlim, helllim, _, hy, _, _, hends, _, _, _, hmin,
      φ, g, hφ, hg, hgbase, hconv, _, hscalar, _, _, hblowup⟩ :=
    exists_isometric_terminal_scalar_blowup_curve_of_scalar_escape_local P a s G L Q hQpos q 1
      (Eventually.of_forall fun i => by simpa only [one_mul] using hqQ i) Cgrad U hgradient x Pl
      f hf F M hcanonical hrho r hr hrlim
      (fun n y hy => hcapture n (show riemannianEDistOf _ _ y ≤ _ from le_of_lt hy)) hlower
      hcompact hradial
      (fun i => (hLscalar i (x i)).le) z hfinite hdist hhigh hinner hRad hU
  refine ⟨g, hg, hgbase, hblowup, ?_⟩
  have hsub : StrictMono (fun n => f (κ₁ (φ n))) := hf.comp (hκ₁.comp hφ)
  have hpos : ∀ᶠ t : Ico 0 rho in comap (Subtype.val : Ico 0 rho → ℝ) (𝓝 rho), 0 < (t : ℝ) :=
    (tendsto_comap : Tendsto (Subtype.val : Ico 0 rho → ℝ) _ (𝓝 rho)).eventually
      (eventually_gt_nhds hrho)
  filter_upwards [hblowup.eventually_gt_atTop (max 2 (C2 + 1)), hpos] with τ hτ hτpos
  let F2 := (F.compSubseq κ₁ hκ₁).compSubseq φ hφ
  let M2 := (M.compSubseq κ₁ hκ₁).compSubseq φ hφ
  have hcanonical2 (n : ℕ) :
      M2.domain n = CanonicalMetricCompactness.canonicalSourceData F2 n := by
    change ((M.domain (κ₁ (φ n))).compSubseq κ₁ hκ₁ (φ n)).compSubseq φ hφ n = _
    rw [hcanonical (κ₁ (φ n))]
    rfl
  have hRτ : Tendsto (fun n => metricScalarAt (L (f (κ₁ (φ n)))).metric (γ (φ n) τ) /
      Q (f (κ₁ (φ n)))) atTop (𝓝 (metricScalarAt Pl.metric (g τ))) := hscalar τ
  have hellτ : ∀ᶠ n in atTop, (τ : ℝ) < ell (φ n) :=
    (helllim.comp hφ.tendsto_atTop).eventually (eventually_gt_nhds τ.property.2)
  have hbig := hRτ.eventually (eventually_gt_nhds hτ)
  have hAbig := (hAlim.comp hφ.tendsto_atTop).eventually_gt_atTop
    (C2 * (metricScalarAt Pl.metric (g τ) + 1))
  have hRτup := hRτ.eventually (eventually_lt_nhds (lt_add_one (metricScalarAt Pl.metric (g τ))))
  apply Geometry.Neck.SpatialNeck.nonempty_of_pointed_limit_blowup M2 hcanonical2 halpha halpha1
    (fun n => γ (φ n) τ) (fun n => γ (φ n) (ell (φ n))) (g τ) τ.property.1 τ.property.2
    hcompact ((le_max_left _ _).trans_lt hτ)
    ((hconv {τ} isCompact_singleton).tendsto_at (mem_singleton τ)) ?_ (fun n => ell (φ n))
    (helllim.comp hφ.tendsto_atTop) ?_ ?_ ?_
  · refine (hAlim.comp hφ.tendsto_atTop).congr fun n => ?_
    change A' (φ n) = metricScalarAt (scaleMetric (Q (f (κ₁ (φ n)))) (hQpos _)
      (L (f (κ₁ (φ n)))).metric) (γ (φ n) (ell (φ n)))
    rw [hXscalar, (hends (φ n)).2, hy]
  · filter_upwards [hellτ] with n hn
    change riemannianEDistOf (scaleMetric (Q (f (κ₁ (φ n)))) (hQpos _)
      (L (f (κ₁ (φ n)))).metric) (γ (φ n) τ) (γ (φ n) (ell (φ n))) ≤ _
    rw [hmin (φ n) τ ⟨τ.property.1, hn.le⟩ (ell (φ n)) ⟨τ.property.1.trans hn.le, le_rfl⟩,
      abs_sub_comm, abs_of_pos (sub_pos.mpr hn)]
  · filter_upwards [hellτ] with n hn
    change riemannianEDistOf (scaleMetric (Q (f (κ₁ (φ n)))) (hQpos _)
      (L (f (κ₁ (φ n)))).metric) (x (f (κ₁ (φ n)))) _ ≤ _
    rw [← (hends (φ n)).1, hmin (φ n) 0 ⟨le_rfl, τ.property.1.trans hn.le⟩ τ
      ⟨τ.property.1, hn.le⟩, zero_sub, abs_neg, abs_of_nonneg τ.property.1]
  · filter_upwards [hellτ, hbig, hAbig, hRτup] with n hn hnbig hnA hnup
    have hQi : 0 < (A (f (κ₁ (φ n)))).flow.scalar (s (f (κ₁ (φ n)))) (x (f (κ₁ (φ n)))).val :=
      hQpos _
    have hRt : metricScalarAt (L (f (κ₁ (φ n)))).metric (γ (φ n) τ) =
        (A (f (κ₁ (φ n)))).flow.scalar (s (f (κ₁ (φ n)))) (γ (φ n) τ).val := hLscalar _ _
    have hRe : metricScalarAt (L (f (κ₁ (φ n)))).metric (y (φ n)) =
        (A (f (κ₁ (φ n)))).flow.scalar (s (f (κ₁ (φ n)))) (y (φ n)).val := hLscalar _ _
    have h1 : max 2 (C2 + 1) *
        (A (f (κ₁ (φ n)))).flow.scalar (s (f (κ₁ (φ n)))) (x (f (κ₁ (φ n)))).val <
        (A (f (κ₁ (φ n)))).flow.scalar (s (f (κ₁ (φ n)))) (γ (φ n) τ).val := by
      rw [← hRt]
      exact (lt_div_iff₀ hQi).mp hnbig
    have h2 : q (f (κ₁ (φ n))) ≤
        (A (f (κ₁ (φ n)))).flow.scalar (s (f (κ₁ (φ n)))) (x (f (κ₁ (φ n)))).val := hqQ _
    have h3 : (A (f (κ₁ (φ n)))).flow.scalar (s (f (κ₁ (φ n)))) (γ (φ n) τ).val <
        (metricScalarAt Pl.metric (g τ) + 1) *
          (A (f (κ₁ (φ n)))).flow.scalar (s (f (κ₁ (φ n)))) (x (f (κ₁ (φ n)))).val := by
      rw [← hRt]
      exact (div_lt_iff₀ hQi).mp hnup
    have h4 : C2 * (metricScalarAt Pl.metric (g τ) + 1) *
        (A (f (κ₁ (φ n)))).flow.scalar (s (f (κ₁ (φ n)))) (x (f (κ₁ (φ n)))).val <
        (A (f (κ₁ (φ n)))).flow.scalar (s (f (κ₁ (φ n)))) (y (φ n)).val := by
      rw [← hRe]
      have hh := hy (φ n)
      rw [div_eq_iff hQi.ne'] at hh
      rw [hh]
      exact mul_lt_mul_of_pos_right hnA hQi
    have hm2 := le_max_left (2 : ℝ) (C2 + 1)
    have hmC := le_max_right (2 : ℝ) (C2 + 1)
    have hq : q (f (κ₁ (φ n))) <
        (A (f (κ₁ (φ n)))).flow.scalar (s (f (κ₁ (φ n)))) (γ (φ n) τ).val := by
      have hbase : (1 : ℝ) < max 2 (C2 + 1) :=
        (by norm_num : (1 : ℝ) < 2).trans_le hm2
      have hbase' := mul_lt_mul_of_pos_right hbase hQi
      rw [one_mul] at hbase'
      exact h2.trans_lt (hbase'.trans h1)
    have hUmem : (γ (φ n) τ).val ∈ U (f (κ₁ (φ n))) := by
      have hd : riemannianEDistOf (scaleMetric (Q (f (κ₁ (φ n)))) (hQpos _)
          (L (f (κ₁ (φ n)))).metric) (x (f (κ₁ (φ n)))) (γ (φ n) τ) < ENNReal.ofReal Rad := by
        rw [← (hends (φ n)).1, hmin (φ n) 0 ⟨le_rfl, τ.property.1.trans hn.le⟩ τ
          ⟨τ.property.1, hn.le⟩, zero_sub, abs_neg, abs_of_nonneg τ.property.1]
        exact (ENNReal.ofReal_lt_ofReal_iff (hrho.trans hRad)).mpr (τ.property.2.trans hRad)
      obtain ⟨τ', hτ'⟩ := (hU (f (κ₁ (φ n))) (γ (φ n) τ) hd).exists
      apply hτ'
      change riemannianEDistOf _ (γ (φ n) τ).val (γ (φ n) τ).val < _
      rw [riemannianEDistOf_self]
      apply ENNReal.ofReal_pos.mpr
      have hlpr := Perelman.CanonicalNeighborhood.localPropagationRadius_pos Cgrad.coe_nonneg
      have hsq : 0 < Real.sqrt (2 * (A (f (κ₁ (φ n)))).flow.scalar (s (f (κ₁ (φ n))))
          (x (f (κ₁ (φ n)))).val) := Real.sqrt_pos.mpr (mul_pos (by norm_num) hQi)
      exact mul_pos (by norm_num) (div_pos hlpr hsq)
    obtain ⟨W0, _⟩ := hW _ _ hUmem hq
    have hC2pos : 0 ≤ C2 := zero_le_one.trans W0.one_le_comparison_constant
    have hleft : C2 * (A (f (κ₁ (φ n)))).flow.scalar (s (f (κ₁ (φ n)))) (γ (φ n) 0).val <
        (A (f (κ₁ (φ n)))).flow.scalar (s (f (κ₁ (φ n)))) (γ (φ n) τ).val := by
      rw [(hends (φ n)).1]
      exact (mul_lt_mul_of_pos_right ((lt_add_one C2).trans_le hmC) hQi).trans h1
    have hright : C2 * (A (f (κ₁ (φ n)))).flow.scalar (s (f (κ₁ (φ n)))) (γ (φ n) τ).val <
        (A (f (κ₁ (φ n)))).flow.scalar (s (f (κ₁ (φ n)))) (γ (φ n) (ell (φ n))).val := by
      rw [(hends (φ n)).2]
      exact (mul_le_mul_of_nonneg_left h3.le hC2pos).trans_lt
        (by simpa only [mul_assoc] using h4)
    have hmin' : ∀ a ∈ Icc 0 (ell (φ n)), ∀ b ∈ Icc 0 (ell (φ n)), riemannianEDistOf
        (scaleMetric ((A (f (κ₁ (φ n)))).flow.scalar (s (f (κ₁ (φ n)))) (x (f (κ₁ (φ n)))).val)
          hQi ((A (f (κ₁ (φ n)))).endpointTerminalLimitMetric (P (f (κ₁ (φ n))))).metric)
        (γ (φ n) a) (γ (φ n) b) = ENNReal.ofReal |a - b| := hmin (φ n)
    exact (A (f (κ₁ (φ n)))).nonempty_scaled_spatialNeck_of_minimizing_segment_with_pointwise_witness hQi
      (lt_of_le_of_lt (min_le_right _ _) (by linarith only [halpha, halpha1])) heps hτpos hn hmin'
      (hW _ _ hUmem hq) hleft hright

end DifferentialGeometry.RicciFlow.LongTime.Local
