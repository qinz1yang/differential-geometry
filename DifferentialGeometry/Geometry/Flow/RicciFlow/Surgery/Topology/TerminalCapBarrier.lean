module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapTruncation
public import DifferentialGeometry.Geometry.Neck.EndNeckCylindricalChart
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalCapCapture
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalNeckNormalization
public import DifferentialGeometry.Analysis.Calculus.UniformConvergenceRatio

public section

section

noncomputable section

open Set Filter Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

theorem TerminalLimitMetric.eventually_scalar_range_on_canonical_domains
    (L : G.TerminalLimitMetric) (x : G.terminalRegularOpen)
    (hx : 0 < metricScalarAt L.metric x) {C1 C2 eps : ℝ} :
    ∀ᶠ t in 𝓝[<] s, ∀ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps C1 C2 x.val t,
      ∀ v ∈ W.domain.carrier,
        metricScalarAt L.metric x / (2 * C2) ≤ G.flow.scalar t v ∧
          G.flow.scalar t v ≤ C2 * (metricScalarAt L.metric x + 1) := by
  by_cases hC2 : 1 ≤ C2
  · let F : P.Carrier → ℝ := fun _ => metricScalarAt L.metric x
    let D : ℝ → Set P.Carrier := fun t =>
      {v | ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps C1 C2 x.val t, v ∈ W.domain.carrier}
    have hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] s,
        |G.flow.scalar t x.val - F x.val| < ε := by
      intro ε hε
      have h := (Metric.tendsto_nhds.mp (L.tendsto_metricScalarAt x)) ε hε
      change ∀ᶠ t in 𝓝[<] s,
        |metricScalarAt (G.flow.metric t) x - metricScalarAt L.metric x| < ε
      simpa only [Real.dist_eq] using h
    have hratio : ∀ᶠ t in 𝓝[<] s, ∀ v ∈ D t,
        G.flow.scalar t x.val ≤ C2 * G.flow.scalar t v ∧
          G.flow.scalar t v ≤ C2 * G.flow.scalar t x.val := by
      filter_upwards with t v hv
      obtain ⟨W, hvW⟩ := hv
      have hs := W.scalar_bounds v hvW
      refine ⟨?_, hs.2⟩
      have hm := mul_le_mul_of_nonneg_left hs.1 (zero_le_one.trans hC2)
      simpa only [← mul_assoc, mul_inv_cancel₀ (zero_lt_one.trans_le hC2).ne',
        one_mul] using hm
    have hbounds := DifferentialGeometry.Analysis.eventually_bounds_of_ratio_and_tendsto_at_center
      (l := 𝓝[<] s) (F := F) (f := fun t v => G.flow.scalar t v)
      (x := x.val) (C := C2) (by dsimp only [F]; exact hx) hC2 hconv hratio
    filter_upwards [hbounds] with t ht W v hv
    exact ⟨le_of_lt (ht v ⟨W, hv⟩).1, le_of_lt (ht v ⟨W, hv⟩).2⟩
  · filter_upwards with t W
    exact absurd W.one_le_comparison_constant hC2


theorem TerminalLimitMetric.eventually_cap_neck_compact_capture
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    (x : G.terminalRegularOpen)
    {epsCanonical eps C1 C2 : ℝ}
    (W : ∀ n, CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) epsCanonical C1 C2 x.val (τ n))
    (hW : ∀ n, (W n).capTubeHasNeckChart eps)
    (cap : ∀ n, LocalCap G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) epsCanonical x.val (τ n) (W n).domain.carrier)
    (depth : ∀ n, ∀ y ∈ (cap n).tube,
      10000 / Real.sqrt (G.flow.scalar (τ n) x.val) ≤ DifferentialGeometry.Geometry.Neck.metricDistance (G.flow.metric (τ n)) x.val y)
    (hcap : ∀ n, (W n).alternative = CanonicalAlternative.cap (cap n) (depth n)) :
    ∃ K : Set G.terminalRegularOpen, IsCompact K ∧
      ∃ (v : ℕ → P.Carrier) (neck : ∀ n, StrongNeck G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps (v n) (τ n)),
        (∀ n z, (cap n).tubeMap z = (neck n).map z) ∧
        (∀ n, v n ∈ (cap n).tube) ∧
        ∀ᶠ n in atTop,
          (W n).domain.carrier ∪ (neck n).map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ⊆
            Subtype.val '' K := by
  classical
  choose v neck hmap using fun n => hW n (cap n) (depth n) (hcap n)
  have hv (n : ℕ) : v n ∈ (cap n).tube := by
    rw [← (cap n).tube_eq]
    exact ⟨((neck n).center, 0), ⟨mem_univ _, by norm_num⟩,
      (hmap n ((neck n).center, 0)).trans (neck n).center_eq⟩
  have hvW (n : ℕ) : v n ∈ (W n).domain.carrier := (cap n).union_eq.symm ▸ Or.inr (hv n)
  obtain ⟨epsCan, hepsCan, hm⟩ := G.exists_all_point_canonical_neighborhoods
  obtain ⟨D1, D2, q, hD1, hD2, hq, hc⟩ := hm epsCan hepsCan le_rfl
  let C : ℝ≥0 := ⟨D2, zero_le_one.trans hD2⟩
  have hbound : ∀ y : P.Carrier, ∀ t ∈ Ioo a s, q < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2 := by
    intro y t ht hy
    exact (hc y t ⟨ht.1.le, ht.2⟩ hy.le).some.time_derivative
  obtain ⟨Phi, hPhi, hpinch⟩ :=
    exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen
      G.lt G.flow G.equation (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])
  obtain ⟨K, hK, d, hd, hcapture⟩ :=
    L.exists_compact_containing_canonical_domains_and_neck_windows
      hq hbound hPhi hpinch x (epsCanonical := epsCanonical) (C1 := C1)
      (neck 0).eps_pos.le (zero_le_one.trans (W 0).one_le_comparison_constant)
  refine ⟨K, hK, v, neck, hmap, hv, ?_⟩
  filter_upwards [hτ.eventually (Ioo_mem_nhdsLT hd.2)] with n hn
  exact union_subset (hcapture (τ n) hn (W n)).1
    ((hcapture (τ n) hn (W n)).2 (v n) (hvW n) (neck n))

theorem TerminalLimitMetric.eventually_normalizedNeck_of_canonical_caps
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    (x : G.terminalRegularOpen) (hx : 0 < metricScalarAt L.metric x)
    {epsCanonical eps δ C1 C2 : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hepsδ : eps < δ)
    (hfit : δ⁻¹ + 1 ≤ eps⁻¹) (k : ℕ) (hk : k ≤ ⌈eps⁻¹⌉₊)
    (W : ∀ n, CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) epsCanonical C1 C2 x.val (τ n))
    (hW : ∀ n, (W n).capTubeHasNeckChart eps)
    (cap : ∀ n, LocalCap G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) epsCanonical x.val (τ n) (W n).domain.carrier)
    (depth : ∀ n, ∀ y ∈ (cap n).tube,
      10000 / Real.sqrt (G.flow.scalar (τ n) x.val) ≤ DifferentialGeometry.Geometry.Neck.metricDistance (G.flow.metric (τ n)) x.val y)
    (hcap : ∀ n, (W n).alternative = CanonicalAlternative.cap (cap n) (depth n)) :
    ∀ᶠ n in atTop, ∃ (v : G.terminalRegularOpen)
      (nk : StrongNeck G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps v.val (τ n)),
      (∀ z, (cap n).tubeMap z = nk.map z) ∧ v.val ∈ (cap n).tube ∧
      ∃ N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck L.metric δ k,
        N.center = v ∧ N.sphereMark = nk.center ∧
          ∀ z, (N.chart z).val = nk.map z.val := by
  classical
  obtain ⟨K, hK, v, neck, hmap, hv, hcapture⟩ :=
    L.eventually_cap_neck_compact_capture hτ x W hW cap depth hcap
  have hvW (n : ℕ) : v n ∈ (W n).domain.carrier := (cap n).union_eq.symm ▸ Or.inr (hv n)
  have hC2 : 0 < C2 := zero_lt_one.trans_le (W 0).one_le_comparison_constant
  let qmin := metricScalarAt L.metric x / (2 * C2)
  let qmax := C2 * (metricScalarAt L.metric x + 1)
  have hqmin : 0 < qmin := div_pos hx (mul_pos (by norm_num) hC2)
  have hrange : ∀ᶠ n in atTop, qmin ≤ G.flow.scalar (τ n) (v n) ∧
      G.flow.scalar (τ n) (v n) ≤ qmax := by
    filter_upwards [hτ.eventually (L.eventually_scalar_range_on_canonical_domains
      x hx (C1 := C1) (C2 := C2) (eps := epsCanonical))] with n hn
    exact hn (W n) (v n) (hvW n)
  have hclose := hτ.eventually (L.eventually_scalar_close_on_compact hK (half_pos hqmin))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hcapture.and (hrange.and hclose))
  have htail (n : ℕ) := hn₀ (n + n₀) (Nat.le_add_left n₀ n)
  have hsub (n : ℕ) := (htail n).1
  have hregv (n : ℕ) : v (n + n₀) ∈ G.terminalRegularRegion := by
    obtain ⟨y, hy, he⟩ := hsub n (Or.inl (hvW (n + n₀)))
    exact he ▸ y.property
  let v' : ℕ → G.terminalRegularOpen := fun n => ⟨v (n + n₀), hregv n⟩
  have hvK (n : ℕ) : v' n ∈ K := by
    obtain ⟨y, hy, he⟩ := hsub n (Or.inl (hvW (n + n₀)))
    have he' : y = v' n := Subtype.ext he
    exact he' ▸ hy
  have hpositive (n : ℕ) : 0 < metricScalarAt L.metric (v' n) := by
    have hr := (htail n).2.1.1
    have he := abs_lt.mp ((htail n).2.2 (v' n) (hvK n))
    change qmin ≤ metricScalarAt (G.flow.metric (τ (n + n₀))) (v' n).val at hr
    linarith only [hqmin, hr, he.2]
  have hwindow (n : ℕ) (z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) :
      (neck (n + n₀)).map z.val ∈ Subtype.val '' K := by
    apply hsub n
    right
    refine ⟨z.val, ⟨mem_univ _, ?_, ?_⟩, rfl⟩
    · have hz := z.property.1
      change -δ⁻¹ - 1 < z.val.2 at hz
      linarith only [hz, hfit]
    · have hz := z.property.2
      change z.val.2 < δ⁻¹ + 1 at hz
      linarith only [hz, hfit]
  have hregular (n : ℕ) (z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) :
      (neck (n + n₀)).map z.val ∈ G.terminalRegularRegion := by
    obtain ⟨y, hy, he⟩ := hwindow n z
    exact he ▸ y.property
  have hout := L.eventually_normalizedNeck_of_moving_strongNecks
    (hτ.comp (tendsto_add_atTop_nat n₀)) v' hpositive hδ hδ1 hepsδ hfit k hk
    (fun n => neck (n + n₀)) hregular hK
    (Eventually.of_forall fun n z _ => hwindow n z) hqmin
    (Eventually.of_forall fun n => (htail n).2.1)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp hout
  apply eventually_atTop.mpr
  refine ⟨n₀ + n₁, ?_⟩
  intro n hn
  have heq : n - n₀ + n₀ = n := Nat.sub_add_cancel (by omega)
  obtain ⟨N, hNv, hNmark, hNmap⟩ := hn₁ (n - n₀) (by omega)
  have hresult : ∃ (v : G.terminalRegularOpen)
      (nk : StrongNeck G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps v.val (τ (n - n₀ + n₀))),
      (∀ z, (cap (n - n₀ + n₀)).tubeMap z = nk.map z) ∧
      v.val ∈ (cap (n - n₀ + n₀)).tube ∧
      ∃ N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck L.metric δ k,
        N.center = v ∧ N.sphereMark = nk.center ∧
          ∀ z, (N.chart z).val = nk.map z.val := by
    exact ⟨v' (n - n₀), neck (n - n₀ + n₀), hmap (n - n₀ + n₀),
      hv (n - n₀ + n₀), N, hNv, hNmark, hNmap⟩
  exact heq ▸ hresult

theorem TerminalLimitMetric.eventually_normalizedNeck_of_moving_spatialNecks_of_scalar_comparison
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    {q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (hbound : ∀ y : P.Carrier, ∀ t ∈ Ioo a s, q < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2)
    (x : G.terminalRegularOpen) (hx : 0 < metricScalarAt L.metric x)
    {Cscalar : ℝ} (hCscalar : 0 < Cscalar)
    (U : ℕ → Set P.Carrier) (v : ℕ → P.Carrier) (hv : ∀ᶠ n in atTop, v n ∈ U n)
    (hU : ∀ᶠ n in atTop, ∀ y ∈ U n,
      Cscalar⁻¹ * G.flow.scalar (τ n) x.val ≤ G.flow.scalar (τ n) y ∧
        G.flow.scalar (τ n) y ≤ Cscalar * G.flow.scalar (τ n) x.val)
    {eps δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hepsδ : eps < δ)
    (hfit : δ⁻¹ + 1 ≤ eps⁻¹) (k : ℕ) (hk : k ≤ ⌈eps⁻¹⌉₊)
    (neck : ∀ n, Geometry.Neck.SpatialNeck (G.flow.metric (τ n)) eps (v n)) :
    ∀ᶠ n in atTop, ∃ N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck L.metric δ k,
      N.center.val = v n ∧ N.sphereMark = (neck n).center ∧
        ∀ z, (N.chart z).val = (neck n).map z.val := by
  let qmin := metricScalarAt L.metric x / (2 * Cscalar)
  let qmax := Cscalar * (metricScalarAt L.metric x + 1)
  have hqmin : 0 < qmin := by dsimp only [qmin]; positivity
  have hscale : Tendsto (fun n => G.flow.scalar (τ n) x.val) atTop
      (𝓝 (metricScalarAt L.metric x)) := (L.tendsto_metricScalarAt x).comp hτ
  have hlow := hscale.eventually (Ioi_mem_nhds (half_lt_self hx))
  have hhigh := hscale.eventually_lt_const (lt_add_one _)
  have hrange : ∀ᶠ n in atTop, qmin ≤ G.flow.scalar (τ n) (v n) ∧
      G.flow.scalar (τ n) (v n) ≤ qmax := by
    filter_upwards [hU,hv,hlow,hhigh] with n hn hvn hlo hhi
    have hcomp := hn (v n) hvn
    constructor
    · have hmul := mul_le_mul_of_nonneg_left hlo.le (inv_pos.mpr hCscalar).le
      have heq : Cscalar⁻¹ * (metricScalarAt L.metric x / 2) = qmin := by
        dsimp only [qmin]
        field_simp
      rw [heq] at hmul
      exact hmul.trans hcomp.1
    · exact hcomp.2.trans (mul_le_mul_of_nonneg_left hhi.le hCscalar.le)
  exact L.eventually_normalizedNeck_of_moving_spatialNecks_of_scalar_control
    hτ hq hbound v hδ hδ1 hepsδ hfit k hk neck hqmin hrange

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab

end
end

noncomputable section

open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

theorem TerminalLimitMetric.eventually_scalar_bounds_on_canonical_domains
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Filter.Tendsto τ Filter.atTop (𝓝[<] s))
    (x : G.terminalRegularOpen) (hx : 0 < metricScalarAt L.metric x)
    {eps C1 C2 : ℝ} (W : ∀ n, CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps C1 C2 x.val (τ n))
    {K : Set G.terminalRegularOpen} (hK : IsCompact K)
    (hcapture : ∀ᶠ n in Filter.atTop, (W n).domain.carrier ⊆ Subtype.val '' K) :
    ∀ᶠ n in Filter.atTop, ∀ y : G.terminalRegularOpen, y.val ∈ (W n).domain.carrier →
      3 * metricScalarAt L.metric x / (4 * C2) < metricScalarAt L.metric y ∧
        metricScalarAt L.metric y < 3 * C2 * metricScalarAt L.metric x / 2 := by
  have hC2 : 1 ≤ C2 := (W 0).one_le_comparison_constant
  have hC2pos : 0 < C2 := zero_lt_one.trans_le hC2
  let D : ℕ → Set G.terminalRegularOpen := fun n => {y | y.val ∈ (W n).domain.carrier}
  have hD : ∀ᶠ n in Filter.atTop, D n ⊆ insert x K := by
    filter_upwards [hcapture] with n hn y hy
    obtain ⟨z, hz, hzy⟩ := hn hy
    have hyz : y = z := Subtype.ext hzy.symm
    exact Or.inr (by simpa [hyz] using hz)
  have hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop,
      ∀ y ∈ (insert x K : Set G.terminalRegularOpen),
        |G.flow.scalar (τ n) y.val - metricScalarAt L.metric y| < ε := by
    intro ε hε
    change ∀ᶠ n in Filter.atTop, ∀ y ∈ (insert x K : Set G.terminalRegularOpen),
      |metricScalarAt (G.flow.metric (τ n)) y - metricScalarAt L.metric y| < ε
    have hKε := hτ.eventually (L.eventually_scalar_close_on_compact hK hε)
    have hxε : ∀ᶠ n in Filter.atTop,
        |metricScalarAt (G.flow.metric (τ n)) x - metricScalarAt L.metric x| < ε := by
      have hlim := (Metric.tendsto_nhds.mp ((L.tendsto_metricScalarAt x).comp hτ)) ε hε
      filter_upwards [hlim] with n hn
      simpa only [Function.comp_apply, Real.dist_eq, abs_sub_comm] using hn
    filter_upwards [hKε, hxε] with n hn hxn y hy
    rcases hy with rfl | hy
    · exact hxn
    · exact hn y hy
  have hratio : ∀ᶠ n in Filter.atTop, ∀ y ∈ D n,
      G.flow.scalar (τ n) x.val ≤ C2 * G.flow.scalar (τ n) y.val ∧
        G.flow.scalar (τ n) y.val ≤ C2 * G.flow.scalar (τ n) x.val := by
    filter_upwards with n y hy
    have hs := (W n).scalar_bounds y.val hy
    refine ⟨?_, hs.2⟩
    have hm := mul_le_mul_of_nonneg_left hs.1 hC2pos.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hC2pos.ne', one_mul] using hm
  have hmain := DifferentialGeometry.Analysis.eventually_ratio_bounds_of_tendstoUniformlyOn
    (K := insert x K) (F := metricScalarAt L.metric)
    (f := fun n y => G.flow.scalar (τ n) y.val) hconv (by simp) hx hC2 hD hratio
  filter_upwards [hmain] with n hn y hy
  exact hn y hy


set_option backward.isDefEq.respectTransparency false in
theorem TerminalLimitMetric.exists_cap_midpoint_region_of_normalizedNeck
    (L : G.TerminalLimitMetric) {eps t : ℝ} {x : G.terminalRegularOpen} {U : Set P.Carrier}
    (cap : LocalCap G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps x.val t U) (hU : U ⊆ G.terminalRegularRegion)
    {δ : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck L.metric δ k)
    (hδ : δ < 1 / 102) (hk : 2 ≤ k)
    (hmap : ∀ z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, (N.chart z).val = cap.tubeMap z.val) :
    ∃ (K : Geometry.Neck.CompactDomain G.terminalRegularOpen) (e : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 → G.terminalRegularOpen),
      Subtype.val '' K.carrier = cap.core.carrier ∪
        cap.tubeMap '' (univ ×ˢ Icc (0 : ℝ) (1 / 2)) ∧
      x ∈ interior K.carrier ∧ K.carrier ⊆ Subtype.val ⁻¹' U ∧
      frontier K.carrier = range e ∧ IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.SphereModel CapCore.ThreeSpaceModel ∞ e ∧
      (∀ q, (e q).val = cap.tubeMap (q, 1 / 2)) ∧
      (∀ q (hq : (q, (1 / 2 : ℝ)) ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ), e q = N.chart ⟨(q, 1 / 2), hq⟩) ∧
      (∀ z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, z.val.2 ∈ Icc (-101 : ℝ) 101 →
        |metricScalarAt L.metric (N.chart z) / N.scale - 1| ≤ 4323 * δ) ∧
      N.cylindricalChart.metricCloseOn L.metric δ
        {z : N.cylindricalChart.domain | z.val.2 ∈ Icc (-101 : ℝ) 101} ∧
      (∀ q z, z ∈ Icc (-101 : ℝ) 101 → (q, z) ∈ N.cylindricalChart.domain) ∧
      ∃ c : SmoothTwoSidedCollar DifferentialGeometry.Geometry.Neck.SphereModel CapCore.ThreeSpaceModel e,
        c.radius < 1 / 4 ∧
        ∀ q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × symmetricOpenInterval c.radius,
          (∃ hz : (q.1, 1 / 2 + (q.2 : ℝ)) ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ,
            c.toFun q = N.chart ⟨(q.1, 1 / 2 + (q.2 : ℝ)), hz⟩) ∧
          (c.toFun q).val = cap.tubeMap (q.1, 1 / 2 + (q.2 : ℝ)) ∧
            (c.toFun q ∈ K.carrier ↔ (q.2 : ℝ) ≤ 0) := by
  have hlen : (102 : ℝ) < δ⁻¹ :=
    (lt_inv_comm₀ (by norm_num) N.delta_pos).mpr (by simpa only [one_div] using hδ)
  have hmid (q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) : (q, (1 / 2 : ℝ)) ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ := by
    constructor <;> linarith only [hlen]
  let e : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 → G.terminalRegularOpen := fun q =>
    (N.cylindricalChart.chart ⟨(q, 1 / 2), hmid q⟩ : G.terminalRegularOpen)
  have he (q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) : (e q).val = cap.tubeMap (q, 1 / 2) :=
    (congrArg Subtype.val (N.cylindricalChart_chart_apply _)).trans (hmap _)
  obtain ⟨K₀, hK₀, hx₀, hK₀U, hfront₀⟩ :=
    cap.exists_truncated_compactDomain (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
  let K := K₀.restrictOpen G.terminalRegularOpen (hK₀U.trans hU)
  have hK : Subtype.val '' K.carrier = cap.core.carrier ∪
      cap.tubeMap '' (univ ×ˢ Icc (0 : ℝ) (1 / 2)) :=
    (K₀.image_restrictOpen_carrier _ _).trans hK₀
  have hxK : x ∈ interior K.carrier := by
    change x ∈ interior (K₀.restrictOpen G.terminalRegularOpen _).carrier
    rw [K₀.interior_restrictOpen_carrier]
    exact hx₀
  have hKU : K.carrier ⊆ Subtype.val ⁻¹' U := fun y hy => hK₀U hy
  have hfront : frontier K.carrier = range e := by
    change frontier (K₀.restrictOpen G.terminalRegularOpen _).carrier = range e
    rw [K₀.frontier_restrictOpen_carrier, hfront₀]
    ext y
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨q, Subtype.ext ((he q).trans hq)⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q, (he q).symm⟩
  have hgraph : ∀ q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, (q, (1 / 2 : ℝ)) ∈ N.cylindricalChart.domain := hmid
  obtain ⟨c, hc, _, hcoord⟩ := exists_smoothTwoSidedCollar_of_product_chart_graph
    N.cylindricalChart.domain N.cylindricalChart.target N.cylindricalChart.chart
    (fun _ => (1 / 2 : ℝ)) contMDiff_const hgraph (by norm_num : (0 : ℝ) < 1 / 4)
  let c' : SmoothTwoSidedCollar DifferentialGeometry.Geometry.Neck.SphereModel CapCore.ThreeSpaceModel e := c
  have hcoord' (q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × symmetricOpenInterval c'.radius) :
      ∃ hz : (q.1, 1 / 2 + (q.2 : ℝ)) ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ,
        c'.toFun q = N.chart ⟨(q.1, 1 / 2 + (q.2 : ℝ)), hz⟩ := by
    obtain ⟨hz, heq⟩ := hcoord q
    exact ⟨hz, heq.trans (N.cylindricalChart_chart_apply _)⟩
  have hEsmooth : IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.SphereModel CapCore.ThreeSpaceModel ∞ e := by
    let f : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 → DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ := fun q => ⟨(q, 1 / 2), hmid q⟩
    have hf : IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.SphereModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ f := by
      have hfcont : ContMDiff DifferentialGeometry.Geometry.Neck.SphereModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ f :=
        (ContMDiff.subtypeVal_comp_iff (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) _).mp
          (contMDiff_id.prodMk contMDiff_const)
      have hfst : ContMDiff DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.SphereModel ∞
          (fun z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ => z.val.1) := contMDiff_fst.comp contMDiff_subtype_val
      exact (IsSmoothEmbedding.id : IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.SphereModel DifferentialGeometry.Geometry.Neck.SphereModel ∞
        ((fun z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ => z.val.1) ∘ f)).of_comp
          (J := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (by simp) hfcont hfst
    have hE : e = N.chart ∘ f := funext fun q => N.cylindricalChart_chart_apply _
    rw [hE]
    exact N.chart_smooth.comp hf (by simp)
  refine ⟨K, e, hK, hxK, hKU, hfront, hEsmooth, he, ?_, ?_, ?_, ?_, c', hc, ?_⟩
  · intro q hq
    exact N.cylindricalChart_chart_apply _
  · intro z hz
    have hztest : z ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ := by
      change -δ⁻¹ ≤ z.val.2 ∧ z.val.2 ≤ δ⁻¹
      constructor <;> linarith only [hlen, hz.1, hz.2]
    have hy : N.chart z ∈ N.cylindricalChart.region (DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ) := by
      refine ⟨N.cylindricalChart.chart z, ⟨z, hztest, rfl⟩, ?_⟩
      exact N.cylindricalChart_chart_apply z
    exact N.cylindricalChart.scalar_comparison_of_metricCloseOn L.metric δ
      (by linarith only [hδ]) (N.cylindricalChart_metricCloseOn hk) (N.chart z) hy
  · intro z hz j hj
    apply N.cylindricalChart_metricCloseOn hk z ?_ j hj
    change -δ⁻¹ ≤ z.val.2 ∧ z.val.2 ≤ δ⁻¹
    constructor <;> linarith only [hlen, hz.1, hz.2]
  · intro q z hz
    change -δ⁻¹ - 1 < z ∧ z < δ⁻¹ + 1
    constructor <;> linarith only [hlen, hz.1, hz.2]
  · intro q
    obtain ⟨hz, hq⟩ := hcoord' q
    have hpoint : (c'.toFun q).val = cap.tubeMap (q.1, 1 / 2 + (q.2 : ℝ)) :=
      (congrArg Subtype.val hq).trans (hmap _)
    refine ⟨⟨hz, hq⟩, hpoint, ?_⟩
    change (c'.toFun q).val ∈ K₀.carrier ↔ _
    rw [hpoint, hK₀]
    have hs : 1 / 2 + (q.2 : ℝ) ∈ Icc (0 : ℝ) 1 := by
      have hc' : c'.radius < 1 / 4 := hc
      constructor <;> linarith only [hc', q.2.property.1, q.2.property.2]
    rw [cap.mem_truncated_core_on_tube (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1) q.1 hs]
    constructor <;> intro h <;> linarith only [h]

set_option backward.isDefEq.respectTransparency false in
theorem TerminalLimitMetric.eventually_cap_midpoint_region
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Filter.Tendsto τ Filter.atTop (𝓝[<] s))
    (x : G.terminalRegularOpen) (hx : 0 < metricScalarAt L.metric x)
    {epsCanonical eps δ C1 C2 : ℝ} (hδ : 0 < δ) (hδsmall : δ < 1 / 20000)
    (hepsδ : eps < δ) (hfit : δ⁻¹ + 1 ≤ eps⁻¹) (k : ℕ) (hk : k ≤ ⌈eps⁻¹⌉₊)
    (h2k : 2 ≤ k)
    (W : ∀ n, CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) epsCanonical C1 C2 x.val (τ n))
    (hW : ∀ n, (W n).capTubeHasNeckChart eps)
    (cap : ∀ n, LocalCap G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) epsCanonical x.val (τ n) (W n).domain.carrier)
    (depth : ∀ n, ∀ y ∈ (cap n).tube,
      10000 / Real.sqrt (G.flow.scalar (τ n) x.val) ≤ DifferentialGeometry.Geometry.Neck.metricDistance (G.flow.metric (τ n)) x.val y)
    (hcap : ∀ n, (W n).alternative = CanonicalAlternative.cap (cap n) (depth n)) :
    ∀ᶠ n in Filter.atTop, ∃ (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck L.metric δ k)
      (K : Geometry.Neck.CompactDomain G.terminalRegularOpen) (e : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 → G.terminalRegularOpen),
      Subtype.val '' K.carrier = (cap n).core.carrier ∪
        (cap n).tubeMap '' (univ ×ˢ Icc (0 : ℝ) (1 / 2)) ∧
      x ∈ interior K.carrier ∧ K.carrier ⊆ Subtype.val ⁻¹' (W n).domain.carrier ∧
      (∀ y ∈ K.carrier, metricScalarAt L.metric x / (2 * C2) < metricScalarAt L.metric y ∧
        metricScalarAt L.metric y < 2 * C2 * metricScalarAt L.metric x) ∧
      (∀ z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, z.val.2 ∈ Icc (-101 : ℝ) 101 →
        metricScalarAt L.metric x / (2 * C2) < metricScalarAt L.metric (N.chart z) ∧
          metricScalarAt L.metric (N.chart z) < 2 * C2 * metricScalarAt L.metric x) ∧
      frontier K.carrier = range e ∧ IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.SphereModel CapCore.ThreeSpaceModel ∞ e ∧
      (∀ q, (e q).val = (cap n).tubeMap (q, 1 / 2)) ∧
      (∀ q (hq : (q, (1 / 2 : ℝ)) ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ), e q = N.chart ⟨(q, 1 / 2), hq⟩) ∧
      (∀ z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, z.val.2 ∈ Icc (-101 : ℝ) 101 →
        |metricScalarAt L.metric (N.chart z) / N.scale - 1| ≤ 4323 * δ) ∧
      N.cylindricalChart.metricCloseOn L.metric δ
        {z : N.cylindricalChart.domain | z.val.2 ∈ Icc (-101 : ℝ) 101} ∧
      (∀ q z, z ∈ Icc (-101 : ℝ) 101 → (q, z) ∈ N.cylindricalChart.domain) ∧
      ∃ c : SmoothTwoSidedCollar DifferentialGeometry.Geometry.Neck.SphereModel CapCore.ThreeSpaceModel e,
        c.radius < 1 / 4 ∧
        ∀ q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × symmetricOpenInterval c.radius,
          (∃ hz : (q.1, 1 / 2 + (q.2 : ℝ)) ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ,
            c.toFun q = N.chart ⟨(q.1, 1 / 2 + (q.2 : ℝ)), hz⟩) ∧
          (c.toFun q).val = (cap n).tubeMap (q.1, 1 / 2 + (q.2 : ℝ)) ∧
            (c.toFun q ∈ K.carrier ↔ (q.2 : ℝ) ≤ 0) := by
  obtain ⟨K₀, hK₀, v, neck, _, _, hcapture⟩ :=
    L.eventually_cap_neck_compact_capture hτ x W hW cap depth hcap
  have hnorm := L.eventually_normalizedNeck_of_canonical_caps hτ x hx
    hδ (by linarith) hepsδ hfit k hk W hW cap depth hcap
  have hbound := L.eventually_scalar_bounds_on_canonical_domains hτ x hx W hK₀
    (hcapture.mono fun n hn => subset_union_left.trans hn)
  filter_upwards [hcapture, hnorm, hbound] with n hcn hnn hbn
  obtain ⟨vn, nk, hmap, hvn, N, hNv, _, hNmap⟩ := hnn
  have hU : (W n).domain.carrier ⊆ G.terminalRegularRegion := by
    intro y hy
    obtain ⟨z, _, he⟩ := hcn (Or.inl hy)
    exact he ▸ z.property
  have hNcap : ∀ z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, (N.chart z).val = (cap n).tubeMap z.val :=
    fun z => (hNmap z).trans (hmap z.val).symm
  obtain ⟨K, e, hK, hxK, hKU, hfront, hemb, heold, heN, hscalar, hmetric, hdomain, hc⟩ :=
    L.exists_cap_midpoint_region_of_normalizedNeck
      (cap n) hU N (by linarith) h2k hNcap
  have hC2 : 1 ≤ C2 := (W n).one_le_comparison_constant
  have hC2pos : 0 < C2 := zero_lt_one.trans_le hC2
  have hvU : vn.val ∈ (W n).domain.carrier := (cap n).union_eq.symm ▸ Or.inr hvn
  have hNscale : 3 * metricScalarAt L.metric x / (4 * C2) < N.scale ∧
      N.scale < 3 * C2 * metricScalarAt L.metric x / 2 := by
    rw [N.scale_scalar, hNv]
    exact hbn vn hvU
  have hlo : metricScalarAt L.metric x / (2 * C2) <
      3 * metricScalarAt L.metric x / (4 * C2) := by
    apply (div_lt_div_iff₀ (by positivity : 0 < 2 * C2) (by positivity : 0 < 4 * C2)).mpr
    nlinarith
  have hhi : 3 * C2 * metricScalarAt L.metric x / 2 <
      2 * C2 * metricScalarAt L.metric x := by nlinarith [mul_pos hC2pos hx]
  refine ⟨N, K, e, hK, hxK, hKU, ?_, ?_, hfront, hemb, heold, heN,
    hscalar, hmetric, hdomain, hc⟩
  · intro y hy
    exact ⟨hlo.trans (hbn y (hKU hy)).1, (hbn y (hKU hy)).2.trans hhi⟩
  · intro z hz
    have hs := abs_le.mp (hscalar z hz)
    have hQ := N.scale_pos
    have hsl : (1 - 4323 * δ) * N.scale ≤ metricScalarAt L.metric (N.chart z) := by
      apply (le_div_iff₀ hQ).mp
      linarith [hs.1]
    have hsu : metricScalarAt L.metric (N.chart z) ≤ (1 + 4323 * δ) * N.scale := by
      apply (div_le_iff₀ hQ).mp
      linarith [hs.2]
    have hthree : (3 / 4 : ℝ) * N.scale < metricScalarAt L.metric (N.chart z) := by
      nlinarith
    have hfive : metricScalarAt L.metric (N.chart z) < (5 / 4 : ℝ) * N.scale := by
      nlinarith
    constructor
    · have hlo' := (div_lt_iff₀ (by positivity : 0 < 4 * C2)).mp hNscale.1
      apply (div_lt_iff₀ (by positivity : 0 < 2 * C2)).mpr
      have hm := mul_lt_mul_of_pos_right hthree hC2pos
      nlinarith
    · nlinarith [hNscale.2]

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
