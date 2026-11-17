module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SectionalLowerComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WholeComponentSurvivor
public import DifferentialGeometry.Geometry.Metric.Distance.Component
public import DifferentialGeometry.Topology.OpenPartialHomeomorph.Images

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u

variable {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ P]
  [T2Space P] [SigmaCompactSpace P]
  {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ N]
  [T2Space N] [SigmaCompactSpace N]

omit [T2Space P] [SigmaCompactSpace P] in
theorem riemannianBallOf_subset_connectedComponent (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P)
    (x : P) (ρ : ℝ) : riemannianBallOf (I := Topology.Manifold.ThreeSpaceModel) g x ρ ⊆ connectedComponent x := by
  exact DifferentialGeometry.riemannianBallOf_subset_connectedComponent g x ρ

omit [T2Space P] [SigmaCompactSpace P] in
theorem riemannianClosedBallOf_subset_connectedComponent
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P) (x : P) (R : ℝ) :
    riemannianClosedBallOf (I := Topology.Manifold.ThreeSpaceModel) g x R ⊆ connectedComponent x := by
  intro y hy
  refine riemannianBallOf_subset_connectedComponent g x (max R 0 + 1) ?_
  change riemannianEDistOf (I := Topology.Manifold.ThreeSpaceModel) g x y < ENNReal.ofReal (max R 0 + 1)
  exact lt_of_le_of_lt (hy.trans (ENNReal.ofReal_le_ofReal (le_max_left R 0)))
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))

omit [IsManifold Topology.Manifold.ThreeSpaceModel ∞ P] [T2Space P] [SigmaCompactSpace P] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ N]
  [SigmaCompactSpace N] in
theorem image_connectedComponent (F : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel P N ∞) {x : P}
    (hK : IsCompact (connectedComponent x)) (hsrc : connectedComponent x ⊆ F.source) :
    (F : P → N) '' connectedComponent x = connectedComponent (F x) := by
  have : LocallyConnectedSpace P := ChartedSpace.locallyConnectedSpace ThreeSpace P
  exact OpenPartialHomeomorph.image_connectedComponent F.toOpenPartialHomeomorph hK hsrc

theorem scalar_bounds_real {a a' q q' θ C2 C2' : ℝ} (hq : 0 < q) (hC2 : 1 ≤ C2)
    (hC2' : 1000 * C2 ≤ C2') (hθ : θ ≤ 1 / (2 * C2)) (hlo : C2⁻¹ * q ≤ a)
    (hhi : a ≤ C2 * q) (hclose : |a' - a| ≤ θ * q) (hq'2 : q / 2 ≤ q') (hq'4 : q' ≤ 2 * q) :
    C2'⁻¹ * q' ≤ a' ∧ a' ≤ C2' * q' := by
  have hC2pos : 0 < C2 := by linarith
  have hk : 1 / (2 * C2) = C2⁻¹ / 2 := by field_simp
  rw [hk] at hθ
  have hinv : C2'⁻¹ ≤ C2⁻¹ / 1000 := by
    rw [div_eq_mul_inv, ← mul_inv]
    exact inv_anti₀ (by positivity) (by linarith)
  have hq'0 : 0 ≤ q' := by linarith
  have h1 : C2'⁻¹ * q' ≤ C2⁻¹ / 1000 * (2 * q) :=
    mul_le_mul hinv hq'4 hq'0 (by positivity)
  have h2 : θ * q ≤ C2⁻¹ / 2 * q := mul_le_mul_of_nonneg_right hθ hq.le
  have h3 := abs_le.mp hclose
  have hθ1 : θ ≤ C2 := by
    have : C2⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC2
    linarith
  have h4 : θ * q ≤ C2 * q := mul_le_mul_of_nonneg_right hθ1 hq.le
  have h5 : C2 * q ≤ 2 * (C2 * q') := by nlinarith
  have h6 : 4 * (C2 * q') ≤ C2' * q' := by nlinarith
  constructor <;> nlinarith

theorem volume_lower_real {δ q q' C2 C2' : ℝ} (hδ : δ ≤ 1 / 10) (hq : 0 < q)
    (hq' : q / 2 ≤ q') (hC2 : 1 ≤ C2) (hC2' : 1000 * C2 ≤ C2') :
    C2'⁻¹ / (q' * Real.sqrt q') ≤ Real.sqrt ((1 - δ) ^ 3) * (C2⁻¹ / (q * Real.sqrt q)) := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hq'0 : 0 < q' := by linarith
  have hsq' : Real.sqrt q / 2 ≤ Real.sqrt q' := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, Real.sq_sqrt hq.le]
    linarith
  have hZ' : q * Real.sqrt q / 4 ≤ q' * Real.sqrt q' := by
    have := mul_le_mul hq' hsq' (by positivity) hq'0.le
    linarith
  have hC2pos : 0 < C2 := by linarith
  have hinv : C2'⁻¹ ≤ (1000 * C2)⁻¹ := inv_anti₀ (by positivity) hC2'
  have hL : C2'⁻¹ / (q' * Real.sqrt q') ≤ (1000 * C2)⁻¹ / (q * Real.sqrt q / 4) :=
    div_le_div₀ (by positivity) hinv (by positivity) hZ'
  have he : (1000 * C2)⁻¹ / (q * Real.sqrt q / 4) = 1 / 250 * (C2⁻¹ / (q * Real.sqrt q)) := by
    field_simp
    ring
  have hs : 1 / 2 ≤ Real.sqrt ((1 - δ) ^ 3) := by
    apply Real.le_sqrt_of_sq_le
    have h1 : (9 / 10 : ℝ) ^ 3 ≤ (1 - δ) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    nlinarith
  have hX : 0 ≤ C2⁻¹ / (q * Real.sqrt q) := by positivity
  have h2 : 1 / 2 * (C2⁻¹ / (q * Real.sqrt q)) ≤
      Real.sqrt ((1 - δ) ^ 3) * (C2⁻¹ / (q * Real.sqrt q)) := mul_le_mul_of_nonneg_right hs hX
  rw [he] at hL
  nlinarith

theorem radius_upper_real {r δ q q' C1 C1' : ℝ} (hq : 0 < q) (hq' : 0 < q')
    (hq'2 : q' ≤ 2 * q) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 10) (hC1 : 1 ≤ C1) (hC1' : 2 * C1 ≤ C1')
    (hr : r ≤ C1 / Real.sqrt q) :
    max ((1 + δ) * r) (Real.sqrt q')⁻¹ ≤ C1' / Real.sqrt q' := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hsq' : 0 < Real.sqrt q' := Real.sqrt_pos.mpr hq'
  have hroot : (1 + δ) * Real.sqrt q' ≤ 2 * Real.sqrt q := by
    have h1 : (1 + δ) * Real.sqrt q' = Real.sqrt ((1 + δ) ^ 2 * q') := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    have h2 : 2 * Real.sqrt q = Real.sqrt (2 ^ 2 * q) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    rw [h1, h2]
    apply Real.sqrt_le_sqrt
    have h3 : (1 + δ) ^ 2 ≤ 2 := by nlinarith
    nlinarith
  apply max_le
  · have h4 : (1 + δ) * r ≤ (1 + δ) * (C1 / Real.sqrt q) :=
      mul_le_mul_of_nonneg_left hr (by linarith)
    refine h4.trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ hsq hsq']
    have h5 : (1 + δ) * C1 * Real.sqrt q' ≤ 2 * C1 * Real.sqrt q := by nlinarith
    have h6 : 2 * C1 * Real.sqrt q ≤ C1' * Real.sqrt q := mul_le_mul_of_nonneg_right hC1' hsq.le
    linarith
  · rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith) hsq'.le

theorem exists_positive_wholeComponent_transport {C1 C2 Rlow δ : ℝ} (hC1 : 1 ≤ C1)
    (hC2 : 1 ≤ C2) (hRlow : 0 < Rlow) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 10)
    (hδθ : δ * (243 * (Rlow⁻¹ + 3 * C2)) ≤ 1 / (2 * C2)) (hδK : 40 * δ ≤ C2 * Rlow)
    (hδsec : δ ≤ C2⁻¹ / (8 * (C2⁻¹ + 360 / Rlow + C2)))
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P) (x : P) {eps : ℝ}
    (W : SpatialCanonicalWitness g eps C1 C2 x)
    (hpos : ∃ wh d sc, W.alternative = SpatialCanonicalAlternative.positive wh d sc) (hRx : Rlow ≤ metricScalarAt g x)
    (g' : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel N) (F : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel P N ∞) {order : ℕ}
    (horder : 2 ≤ order) (hsrc : connectedComponent x ⊆ F.source)
    (C : Metric.Comparison.MetricComparisonOn (fun _ => g) (fun _ => g') F (connectedComponent x) {0} order δ)
    {eps' C1' C2' : ℝ} (heps0 : 0 < eps') (heps1 : eps' < 1) (hC1' : 2 * C1 ≤ C1')
    (hC2' : 1000 * C2 ≤ C2')
    (hgrad : ∀ v : TangentSpace Topology.Manifold.ThreeSpaceModel (F x),
      |(show ℝ from mfderiv Topology.Manifold.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt g') (F x) v)| ≤
        C2' * metricScalarAt g' (F x) * Real.sqrt (metricScalarAt g' (F x)) *
          Real.sqrt (g'.inner (F x) v v)) :
    ∃ W' : SpatialCanonicalWitness g' eps' C1' C2' (F x), W'.capTubeHasNeckChart eps' ∧
      W'.domain.carrier = connectedComponent (F x) ∧
      ∃ wh d sc, W'.alternative = SpatialCanonicalAlternative.positive wh d sc := by
  have : LocallyConnectedSpace P := ChartedSpace.locallyConnectedSpace ThreeSpace P
  obtain ⟨whole, data, sec, hA⟩ := hpos
  set Q := metricScalarAt g x with hQdef
  have hQ : 0 < Q := hRlow.trans_le hRx
  have hC2p : 0 < C2 := zero_lt_one.trans_le hC2
  have hδquarter : δ ≤ 1 / 4 := hδ1.trans (by norm_num)
  have hδhalf : δ ≤ 1 / 2 := hδ1.trans (by norm_num)
  have hδlt : δ < 1 := hδ1.trans_lt (by norm_num)
  have hcK : IsCompact (connectedComponent x) := whole ▸ W.domain.compact
  let U : Opens P := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have hdomF : W.domain.carrier ⊆ F.source := whole ▸ hsrc
  have hxc : x ∈ connectedComponent x := mem_connectedComponent
  have hrmW : ∀ y ∈ connectedComponent x,
      Real.sqrt (normSq0S (I := Topology.Manifold.ThreeSpaceModel) g y 4 (metricRm04At g y)) ≤ C2 * Q := by
    intro y hy
    have h := W.rm_bound y (whole ▸ hy)
    rwa [metricRm04_apply] at h
  have hrmW' : ∀ y ∈ (U : Set P),
      Real.sqrt (normSq0S (I := Topology.Manifold.ThreeSpaceModel) g y 4 (metricRm04 g y)) ≤ C2 * Q :=
    fun y hy => W.rm_bound y (whole ▸ hy)
  have hscal : ∀ y ∈ connectedComponent x,
      |metricScalarAt g' (F y) - metricScalarAt g y| ≤ 1 / (2 * C2) * Q := by
    intro y hy
    have h := C.abs_metricScalarAt_sub_le_of_rm_bound (U := U) hsrc hδ0 hδquarter horder hy
      (hrmW y hy)
    refine h.trans ?_
    have hQR : 1 ≤ Q * Rlow⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hRlow, one_mul]
      exact hRx
    have hb : 243 * (δ + δ * (3 * (C2 * Q))) ≤ Q * (δ * (243 * (Rlow⁻¹ + 3 * C2))) := by
      have hmul : δ ≤ δ * (Q * Rlow⁻¹) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hQR hδ0
      calc
        243 * (δ + δ * (3 * (C2 * Q))) ≤
            243 * (δ * (Q * Rlow⁻¹) + δ * (3 * (C2 * Q))) :=
          mul_le_mul_of_nonneg_left (add_le_add hmul le_rfl) (by norm_num)
        _ = Q * (δ * (243 * (Rlow⁻¹ + 3 * C2))) := by ring
    have hc : Q * (δ * (243 * (Rlow⁻¹ + 3 * C2))) ≤ Q * (1 / (2 * C2)) :=
      mul_le_mul_of_nonneg_left hδθ hQ.le
    linarith only [hb, hc]
  set Q' := metricScalarAt g' (F x) with hQ'def
  have hθ2 : 1 / (2 * C2) ≤ 1 / 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith only [hC2]
  have hqq := abs_le.mp (hscal x hxc)
  have hθQ : 1 / (2 * C2) * Q ≤ 1 / 2 * Q := mul_le_mul_of_nonneg_right hθ2 hQ.le
  have hQ'2 : Q / 2 ≤ Q' := by linarith only [hqq.1, hθQ]
  have hQ'4 : Q' ≤ 2 * Q := by linarith only [hqq.2, hθQ, hQ]
  have hQ' : 0 < Q' := (half_pos hQ).trans_le hQ'2
  have hr0 : 0 < W.radius :=
    (inv_pos.mpr (Real.sqrt_pos.mpr W.Q_pos)).trans_le W.radius_lower
  set r' := max ((1 + δ) * W.radius) (Real.sqrt Q')⁻¹ with hr'def
  have hr'1 : (1 + δ) * W.radius ≤ r' := le_max_left _ _
  have himg : (F : P → N) '' W.domain.carrier = connectedComponent (F x) := by
    rw [whole]
    exact image_connectedComponent F hcK hsrc
  have hin : riemannianBallOf (I := Topology.Manifold.ThreeSpaceModel) g' (F x) r' ⊆ (F : P → N) '' W.domain.carrier := by
    rw [himg]
    exact riemannianBallOf_subset_connectedComponent g' (F x) r'
  have hout : (F : P → N) '' W.domain.carrier ⊆ riemannianBallOf (I := Topology.Manifold.ThreeSpaceModel) g' (F x) (2 * r') := by
    have hRb : 0 < 8 * W.radius := by positivity
    have hball : riemannianClosedBallOf (I := Topology.Manifold.ThreeSpaceModel) g x (8 * W.radius) ⊆ connectedComponent x :=
      riemannianClosedBallOf_subset_connectedComponent g x _
    have hcpt : IsCompact (riemannianClosedBallOf (I := Topology.Manifold.ThreeSpaceModel) g x (8 * W.radius)) :=
      hcK.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf g x _) hball
    have hsp : Real.sqrt (1 + δ) ≤ 1 + δ := by
      rw [Real.sqrt_le_left (by linarith only [hδ0])]
      nlinarith only [hδ0]
    have hsm : 9 / 10 ≤ Real.sqrt (1 - δ) :=
      Real.le_sqrt_of_sq_le (by linarith only [hδ1])
    have hroom : Real.sqrt (1 + δ) * (3 * (2 * W.radius)) <
        Real.sqrt (1 - δ) * (8 * W.radius) := by
      calc
        Real.sqrt (1 + δ) * (3 * (2 * W.radius)) ≤
            (11 / 10) * (3 * (2 * W.radius)) :=
          mul_le_mul_of_nonneg_right (hsp.trans (by linarith only [hδ1])) (by positivity)
        _ < (9 / 10) * (8 * W.radius) := by linarith only [hr0]
        _ ≤ Real.sqrt (1 - δ) * (8 * W.radius) :=
          mul_le_mul_of_nonneg_right hsm hRb.le
    have htr := Metric.Comparison.crossModel_edist_transfer_of_comparison g g' F C x hRb hδ0 hδlt
      (by positivity : (0 : ℝ) ≤ 2 * W.radius) hcpt hball (hball.trans hsrc) hroom
    rintro _ ⟨y, hy, rfl⟩
    have hyb := W.inside_ball hy
    change riemannianEDistOf g x y < ENNReal.ofReal (2 * W.radius) at hyb
    have hy2 : y ∈ riemannianClosedBallOf (I := Topology.Manifold.ThreeSpaceModel) g x (2 * W.radius) := hyb.le
    have hx2 : x ∈ riemannianClosedBallOf (I := Topology.Manifold.ThreeSpaceModel) g x (2 * W.radius) := by
      change riemannianEDistOf (I := Topology.Manifold.ThreeSpaceModel) g x x ≤ _
      rw [riemannianEDistOf_self]
      exact zero_le
    have hfin : riemannianEDistOf g x y ≠ ⊤ := ne_top_of_lt hyb
    have hlt : (riemannianEDistOf g x y).toReal < 2 * W.radius :=
      (ENNReal.lt_ofReal_iff_toReal_lt hfin).mp hyb
    have h := (htr x hx2 y hy2).2
    change riemannianEDistOf g' (F x) (F y) < ENNReal.ofReal (2 * r')
    refine lt_of_le_of_lt h ?_
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have ht0 := ENNReal.toReal_nonneg (a := riemannianEDistOf g x y)
    calc
      Real.sqrt (1 + δ) * (riemannianEDistOf g x y).toReal ≤
          (1 + δ) * (riemannianEDistOf g x y).toReal :=
        mul_le_mul_of_nonneg_right hsp ht0
      _ < (1 + δ) * (2 * W.radius) :=
        mul_lt_mul_of_pos_left hlt (by linarith only [hδ0])
      _ = 2 * ((1 + δ) * W.radius) := by ring
      _ ≤ 2 * r' := mul_le_mul_of_nonneg_left hr'1 (by norm_num)
  have hsc : ∀ y ∈ (F : P → N) '' W.domain.carrier,
      C2'⁻¹ * Q' ≤ metricScalarAt g' y ∧ metricScalarAt g' y ≤ C2' * Q' := by
    rintro _ ⟨y, hy, rfl⟩
    exact scalar_bounds_real hQ hC2 hC2' le_rfl (W.scalar_bounds y hy).1
      (W.scalar_bounds y hy).2 (hscal y (whole ▸ hy)) hQ'2 hQ'4
  have hrm : ∀ y ∈ (F : P → N) '' W.domain.carrier,
      Real.sqrt (normSq0S (I := Topology.Manifold.ThreeSpaceModel) g' y 4 (metricRm04 g' y)) ≤ C2' * Q' := by
    rintro _ ⟨y, hy, rfl⟩
    have hyc : y ∈ connectedComponent x := whole ▸ hy
    have hK : 40 * δ ≤ C2 * Q := hδK.trans (mul_le_mul_of_nonneg_left hRx hC2p.le)
    have hB : normSq0S g y 4 (metricRm04At g y) ≤ (C2 * Q) ^ 2 := by
      calc
        normSq0S g y 4 (metricRm04At g y) =
            (Real.sqrt (normSq0S g y 4 (metricRm04At g y))) ^ 2 :=
          (Real.sq_sqrt (normSq0S_nonneg g y 4 (metricRm04At g y))).symm
        _ ≤ (C2 * Q) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hrmW y hyc) 2
    have h := C.rmNormSq_image_le_of_mem_opens (U := U) hsrc hδ0 hδ1 hK horder hyc hB
    rw [metricRm04_apply]
    have h18 : Real.sqrt (normSq0S g' (F y) 4 (metricRm04At g' (F y))) ≤ 18 * (C2 * Q) := by
      calc Real.sqrt (normSq0S g' (F y) 4 (metricRm04At g' (F y)))
          ≤ Real.sqrt ((18 * (C2 * Q)) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [h])
        _ = 18 * (C2 * Q) := Real.sqrt_sq (by positivity)
    calc
      Real.sqrt (normSq0S g' (F y) 4 (metricRm04At g' (F y))) ≤ 18 * (C2 * Q) := h18
      _ = (36 * C2) * (Q / 2) := by ring
      _ ≤ (36 * C2) * Q' := mul_le_mul_of_nonneg_left hQ'2 (by positivity)
      _ ≤ C2' * Q' := mul_le_mul_of_nonneg_right (by linarith only [hC2', hC2]) hQ'.le
  have hvol : ENNReal.ofReal (C2'⁻¹ / (Q' * Real.sqrt Q')) ≤
      riemannianVolumeMeasure Topology.Manifold.ThreeSpaceModel N g' ((F : P → N) '' W.domain.carrier) := by
    have hvolW : ENNReal.ofReal (C2⁻¹ / (Q * Real.sqrt Q)) ≤
        riemannianVolumeMeasure Topology.Manifold.ThreeSpaceModel P g W.domain.carrier :=
      W.volume (by rw [hA]; trivial)
    have hV := Metric.Comparison.MetricComparisonOn.volume_image_ge F C rfl hδ0 hδlt U.isOpen subset_rfl
      hsrc W.domain.compact (le_of_eq whole)
    have hdim : Module.finrank ℝ ThreeSpace = 3 := finrank_euclideanSpace_fin
    rw [hdim] at hV
    calc ENNReal.ofReal (C2'⁻¹ / (Q' * Real.sqrt Q'))
        ≤ ENNReal.ofReal (Real.sqrt ((1 - δ) ^ 3) * (C2⁻¹ / (Q * Real.sqrt Q))) :=
          ENNReal.ofReal_le_ofReal (volume_lower_real hδ1 hQ hQ'2 hC2 hC2')
      _ = ENNReal.ofReal (Real.sqrt ((1 - δ) ^ 3)) * ENNReal.ofReal (C2⁻¹ / (Q * Real.sqrt Q)) :=
          ENNReal.ofReal_mul (Real.sqrt_nonneg _)
      _ ≤ ENNReal.ofReal (Real.sqrt ((1 - δ) ^ 3)) * riemannianVolumeMeasure Topology.Manifold.ThreeSpaceModel P g
            W.domain.carrier := mul_le_mul' le_rfl hvolW
      _ ≤ _ := hV
  have hsec' : SecLower g' (C2'⁻¹ * Q') ((F : P → N) '' W.domain.carrier) := by
    rw [whole]
    exact Metric.Comparison.secLower_image_of_comparison C U hsrc subset_rfl horder hδ0 hδhalf hδsec
      hC2 hC2' hRlow hRx hQ'4
      (by change SecLower g (C2⁻¹ * Q) (connectedComponent x); rw [← whole]; exact sec) hrmW'
  have hxint : F x ∈ interior (W.domain.map F hdomF).carrier := by
    rw [CompactDomain.map_carrier, ← show F '' interior W.domain.carrier = interior (F '' W.domain.carrier) from
      F.toOpenPartialHomeomorph.image_interior_of_subset_source hdomF]
    exact ⟨x, W.center_inside, rfl⟩
  let A' : SpatialCanonicalAlternative g' eps' C2' (F x) (W.domain.map F hdomF).carrier :=
    SpatialCanonicalAlternative.positive himg (Classical.choice (positiveComponent_transport_of_partialDiffeomorph data F
      hdomF)) hsec'
  let W' : SpatialCanonicalWitness g' eps' C1' C2' (F x) :=
    { Q_pos := hQ'
      eps_pos := heps0
      eps_lt_one := heps1
      domain := W.domain.map F hdomF
      center_inside := hxint
      radius := r'
      radius_lower := le_max_right _ _
      radius_upper := radius_upper_real hQ hQ' hQ'4 hδ0 hδ1 hC1 hC1' W.radius_upper
      ball_inside := hin
      inside_ball := hout
      scalar_bounds := hsc
      rm_bound := hrm
      alternative := A'
      volume := fun _ => hvol
      gradient := hgrad }
  refine ⟨W', ?_, himg, _, _, _, rfl⟩
  intro cap depth heq
  cases heq

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature
open Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Neck

universe u

theorem exists_positiveDelta {C2 Rlow : ℝ} (hC2 : 1 ≤ C2) (hRlow : 0 < Rlow) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 10 ∧ δ * (243 * (Rlow⁻¹ + 3 * C2)) ≤ 1 / (2 * C2) ∧
      40 * δ ≤ C2 * Rlow ∧ δ ≤ C2⁻¹ / (8 * (C2⁻¹ + 360 / Rlow + C2)) := by
  have hC2p : 0 < C2 := by linarith
  have hA : 0 < 243 * (Rlow⁻¹ + 3 * C2) := by positivity
  have hsec := Geometry.Metric.Comparison.secDelta_pos hC2 hRlow
  refine ⟨min (1 / 10) (min (1 / (2 * C2) / (243 * (Rlow⁻¹ + 3 * C2)))
    (min (C2 * Rlow / 40) (C2⁻¹ / (8 * (C2⁻¹ + 360 / Rlow + C2))))),
    lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) hsec)),
    min_le_left _ _, ?_, ?_, ?_⟩
  · have h : min (1 / 10) (min (1 / (2 * C2) / (243 * (Rlow⁻¹ + 3 * C2)))
        (min (C2 * Rlow / 40) (C2⁻¹ / (8 * (C2⁻¹ + 360 / Rlow + C2))))) ≤
        1 / (2 * C2) / (243 * (Rlow⁻¹ + 3 * C2)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ hA] at h
  · have h : min (1 / 10) (min (1 / (2 * C2) / (243 * (Rlow⁻¹ + 3 * C2)))
        (min (C2 * Rlow / 40) (C2⁻¹ / (8 * (C2⁻¹ + 360 / Rlow + C2))))) ≤ C2 * Rlow / 40 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)

namespace MetricCutCapEvent

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ}

theorem wholeComponent_positive_transfer (E : MetricCutCapEvent P Q a s) {p : P.Carrier}
    {q : Q.Carrier} (hcross : E.RegularCrossing p q)
    (htube : ∀ i, Disjoint (connectedComponent p)
      (Set.range (E.transition.trace.tubes.tube i)))
    {v : ℕ → ℝ} (hv : ∀ n, v n ∈ Ioo a s) (hvt : Tendsto v atTop (𝓝 s))
    (hQ : 0 < metricScalarAt E.outputMetric q) {ηfine C1 C2 : ℝ} (hC1 : 1 ≤ C1) (hC2 : 1 ≤ C2)
    (hfine : ∀ᶠ n in atTop, ∃ W : SpatialCanonicalWitness (E.incoming.flow.base.metric (v n))
      ηfine C1 C2 p, ∃ wh d sc, W.alternative = SpatialCanonicalAlternative.positive wh d sc)
    {ηout C1out C2out : ℝ} (hη0 : 0 < ηout) (hη1 : ηout < 1) (h1 : 2 * C1 ≤ C1out)
    (h2 : 1000 * C2 ≤ C2out) :
    ∃ W : SpatialCanonicalWitness E.outputMetric ηout C1out C2out q,
      W.capTubeHasNeckChart ηout ∧ W.domain.carrier = connectedComponent q ∧
      ∃ wh d sc, W.alternative = SpatialCanonicalAlternative.positive wh d sc := by
  obtain ⟨J, hJ, hsub, -, -, hcmp⟩ := E.wholeComponent_survivor hcross
    (E.connectedComponent_subset_interior_old hcross htube)
  obtain ⟨δ, hδ, hδ1, hδθ, hδK, hδsec⟩ := exists_positiveDelta hC2 (half_pos hQ)
  have hsc := E.scalar_tendsto_of_regularCrossing hcross hv hvt
  have hC : C2 ≤ C2out := by linarith
  have hgrad : ∀ w : TangentSpace Topology.Manifold.ThreeSpaceModel q,
      |(show ℝ from mfderiv Topology.Manifold.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt E.outputMetric) q w)| ≤
        C2out * metricScalarAt E.outputMetric q * Real.sqrt (metricScalarAt E.outputMetric q) *
          Real.sqrt (E.outputMetric.inner q w w) := by
    intro w
    obtain ⟨u, hu1, hu2⟩ := E.gradient_tendsto_of_regularCrossing hcross hv hvt w
    have hev : ∀ᶠ n in atTop,
        |(show ℝ from mfderiv Topology.Manifold.ThreeSpaceModel 𝓘(ℝ, ℝ)
            (metricScalarAt (E.incoming.flow.base.metric (v n))) p u)| ≤
          C2 * metricScalarAt (E.incoming.flow.base.metric (v n)) p *
            Real.sqrt (metricScalarAt (E.incoming.flow.base.metric (v n)) p) *
            Real.sqrt ((E.incoming.flow.base.metric (v n)).inner p u u) := by
      filter_upwards [hfine] with n hn
      obtain ⟨W, -⟩ := hn
      exact W.gradient u
    have hR := ((tendsto_const_nhds (x := C2)).mul hsc).mul hsc.sqrt
    have hlim := le_of_tendsto_of_tendsto hu1.abs (hR.mul hu2.sqrt) hev
    exact hlim.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC hQ.le) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hcmpn := (tendsto_nhdsLT_of_slab hv hvt).eventually (hcmp 2 δ hδ)
  have hlow : ∀ᶠ n in atTop, metricScalarAt E.outputMetric q / 2 ≤
      metricScalarAt (E.incoming.flow.base.metric (v n)) p :=
    hsc.eventually (eventually_ge_nhds (half_lt_self hQ))
  obtain ⟨n, ⟨W, hpos⟩, ⟨C⟩, hlo⟩ := (hfine.and (hcmpn.and hlow)).exists
  subst hJ
  exact exists_positive_wholeComponent_transport hC1 hC2 (half_pos hQ) hδ.le hδ1 hδθ hδK
    hδsec _ p W hpos hlo E.outputMetric J le_rfl hsub C hη0 hη1 h1 h2 hgrad

end MetricCutCapEvent

end DifferentialGeometry.RicciFlow.Surgery.Topology
