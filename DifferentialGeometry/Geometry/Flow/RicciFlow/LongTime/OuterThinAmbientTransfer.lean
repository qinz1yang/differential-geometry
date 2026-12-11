module

public import DifferentialGeometry.Geometry.Curvature.Bounds.MetricPerturbation
public import DifferentialGeometry.Geometry.Curvature.Metric.ConstantSectionalNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OuterCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OuterThinAmbient
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OuterTransferVolume

public section

section OuterCurvatureLow

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Comparison DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.RicciFlow.Surgery.Topology Set Filter
open Manifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

theorem sectionalBoundedBelow_of_metricComparison {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} (B : BufferedPersistentCores F K)
    (hC0 : ∃ T₀ : ℝ, ∀ t (ht : B.start ≤ t), T₀ ≤ t → ∀ i : Fin B.count,
      ∀ y ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint (B.accuracy t)⁻¹,
      ∀ x ∈ riemannianClosedBallOf (B.model i).metric y 4, ∀ v : TangentSpace (𝓡 3) x,
        (B.model i).metric.inner x v v ≤
          (2 : ℝ) ^ 2 * (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
            (postMetric F.observation t)).inner (B.map i t ht x)
            (mfderiv (𝓡 3) (𝓡 3) (B.map i t ht) x v)
            (mfderiv (𝓡 3) (𝓡 3) (B.map i t ht) x v)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ T₁ : ℝ, ∀ t (ht : B.start ≤ t), T₁ ≤ t → ∀ i : Fin B.count,
      ∀ y ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint (B.accuracy t)⁻¹,
      ∀ q ∈ riemannianBallOf (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
          (postMetric F.observation t)) (B.map i t ht y) c₀,
        SectionalBoundedBelowAt (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
          (postMetric F.observation t)) q (-(c₀ ^ 2)⁻¹) := by
  obtain ⟨T₀, hT₀C⟩ := hC0
  have hCex := fun i : Fin B.count =>
    DifferentialGeometry.Geometry.Curvature.exists_pos_bound_intrinsic_curvature_derivative_of_metric_error
      (I := 𝓡 3) (M := (B.model i).Carrier) 0 (1 / 2) 1 (by norm_num)
  choose C hCpos hC using hCex
  set Cs : ℝ := 1 + ∑ i, C i with hCs
  have hCs1 : 1 ≤ Cs := by
    have : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => (hCpos i).le
    linarith
  have hCle : ∀ i, C i ≤ Cs := fun i => by
    have := Finset.single_le_sum (f := C) (fun j _ => (hCpos j).le) (Finset.mem_univ i)
    linarith
  obtain ⟨T₁, -, hT₁⟩ := eventually_accuracy_inv_large B 10000
  refine ⟨min 1 (1 / Cs), lt_min one_pos (by positivity), max T₀ T₁, fun t ht hT i y hy q hq => ?_⟩
  have hn : (10000 : ℝ) ≤ (B.accuracy t)⁻¹ := hT₁ t ((le_max_right _ _).trans hT)
  have hpos : 0 < B.accuracy t := B.accuracy_pos t ht
  have hacc : B.accuracy t ≤ 1 / 2 := by
    rw [le_inv_comm₀ (by norm_num) hpos] at hn
    have : B.accuracy t ≤ (10000 : ℝ)⁻¹ := by simpa using hn
    linarith
  have hceil : 2 ≤ ⌈(B.accuracy t)⁻¹⌉₊ := by
    have h2 : (2 : ℝ) ≤ ⌈(B.accuracy t)⁻¹⌉₊ := (by linarith : (2 : ℝ) ≤ (B.accuracy t)⁻¹).trans
      (Nat.le_ceil _)
    exact_mod_cast h2
  have hk : 2 ≤ max K ⌈(B.accuracy t)⁻¹⌉₊ := hceil.trans (le_max_right _ _)
  have hyd : y ∈ B.domain i t := B.buffer_domain i t ht
    (riemannianBallOf_mono _ _ (by linarith) hy)
  have hsource : riemannianClosedBallOf (B.model i).metric y 4 ⊆ (B.domain i t : Set _) := by
    intro z hz
    apply B.buffer_domain i t ht
    have hy' : riemannianEDistOf (B.model i).metric (B.model i).basepoint y <
        ENNReal.ofReal (B.accuracy t)⁻¹ := hy
    have hz' : riemannianEDistOf (B.model i).metric y z ≤ ENNReal.ofReal 4 := hz
    change riemannianEDistOf (B.model i).metric (B.model i).basepoint z <
      ENNReal.ofReal (2 * (B.accuracy t)⁻¹)
    calc riemannianEDistOf (B.model i).metric (B.model i).basepoint z
        ≤ riemannianEDistOf (B.model i).metric (B.model i).basepoint y +
          riemannianEDistOf (B.model i).metric y z := riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (B.accuracy t)⁻¹ + ENNReal.ofReal 4 :=
          ENNReal.add_lt_add_of_lt_of_le (ne_of_lt (lt_of_le_of_lt hz' (by simp))) hy' hz'
      _ = ENNReal.ofReal ((B.accuracy t)⁻¹ + 4) :=
          (ENNReal.ofReal_add (by positivity) (by norm_num)).symm
      _ ≤ ENNReal.ofReal (2 * (B.accuracy t)⁻¹) :=
          ENNReal.ofReal_le_ofReal (by linarith)
  have hcap := riemannianBallOf_subset_image_closedBall_of_inner_le B i t ht
    (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht)) (postMetric F.observation t))
    y hyd (R := 4) (L := 2) (by norm_num) (by norm_num) hsource
    (hT₀C t ht ((le_max_left _ _).trans hT) i y hy)
  have hc1 : min 1 (1 / Cs) ≤ 4 / 2 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨z, hz4, rfl⟩ := hcap (riemannianBallOf_mono _ _ hc1 hq)
  have hz2 : z ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint
      (2 * (B.accuracy t)⁻¹) := by
    have hy' : riemannianEDistOf (B.model i).metric (B.model i).basepoint y <
        ENNReal.ofReal (B.accuracy t)⁻¹ := hy
    have hz' : riemannianEDistOf (B.model i).metric y z ≤ ENNReal.ofReal 4 := hz4
    change riemannianEDistOf (B.model i).metric (B.model i).basepoint z <
      ENNReal.ofReal (2 * (B.accuracy t)⁻¹)
    calc riemannianEDistOf (B.model i).metric (B.model i).basepoint z
        ≤ riemannianEDistOf (B.model i).metric (B.model i).basepoint y +
          riemannianEDistOf (B.model i).metric y z := riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (B.accuracy t)⁻¹ + ENNReal.ofReal 4 :=
          ENNReal.add_lt_add_of_lt_of_le (ne_of_lt (lt_of_le_of_lt hz' (by simp))) hy' hz'
      _ = ENNReal.ofReal ((B.accuracy t)⁻¹ + 4) :=
          (ENNReal.ofReal_add (by positivity) (by norm_num)).symm
      _ ≤ ENNReal.ofReal (2 * (B.accuracy t)⁻¹) :=
          ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨q', hq', hiff⟩ := exists_metric_pullbackGerm_and_derivNorm_lt B i t ht
    (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht)) (postMetric F.observation t))
    (fun w => by
      ext a b
      simp only [localPullInner_apply, scaleMetric_inner, smul_apply, smul_eq_mul])
    z hz2 hk
  have hsec : ∀ a b : TangentSpace (𝓡 3) z,
      metricRm04StandardAt (B.model i).metric z a b b a =
        -(1 / 4 : ℝ) * ((B.model i).metric.inner z a a * (B.model i).metric.inner z b b -
          (B.model i).metric.inner z a b ^ 2) := fun a b => by
    rw [metricRm_eq_neg_quarter (B.model i) z a b]; ring
  have hnorm := normSq0S_metricRm04At_eq_of_constant_sectional_numerator
    (B.model i).metric z (-(1 / 4 : ℝ)) hsec
  have hrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 3 := by simp
  rw [hrank] at hnorm
  have hRef : ∀ s ≤ 0, Real.sqrt (normSq0S (B.model i).metric z (4 + s)
      (iterCov (B.model i).metric 4 (metricRm04 (B.model i).metric) s z)) ≤ 1 := by
    intro s hs
    obtain rfl : s = 0 := Nat.le_zero.mp hs
    refine Real.sqrt_le_one.mpr ?_
    have h0 : normSq0S (B.model i).metric z (4 + 0)
        (iterCov (B.model i).metric 4 (metricRm04 (B.model i).metric) 0 z) =
        normSq0S (B.model i).metric z 4 (metricRm04At (B.model i).metric z) := rfl
    rw [h0, hnorm]; norm_num
  have hbd := hC i (B.model i).metric q' z
    (fun s hs => (hq' s (by omega)).le.trans hacc) hRef
  have hbd' : normSq0S q' z 4 (metricRm04At q' z) ≤ (C i) ^ 2 := by
    have h0 : normSq0S q' z (4 + 0) (iterCov q' 4 (metricRm04 q') 0 z) =
        normSq0S q' z 4 (metricRm04At q' z) := rfl
    rw [h0] at hbd
    have := Real.sqrt_le_left (hCpos i).le |>.mp hbd
    exact this
  have hsecq := DifferentialGeometry.Geometry.Metric.sectionalBoundedBelowAt_neg_sqrt_of_normSq0S_le
    (I := 𝓡 3) q' z hbd'
  rw [Real.sqrt_sq (hCpos i).le] at hsecq
  refine ((hiff _).mp hsecq).mono ?_
  have hc0 : 0 < min 1 (1 / Cs) := lt_min one_pos (by positivity)
  have hc1' : min 1 (1 / Cs) ≤ 1 := min_le_left _ _
  have hc2 : min 1 (1 / Cs) ≤ 1 / Cs := min_le_right _ _
  have hsq : (min 1 (1 / Cs)) ^ 2 ≤ 1 / Cs := by nlinarith
  have hinv : Cs ≤ ((min 1 (1 / Cs)) ^ 2)⁻¹ := by
    rw [le_inv_comm₀ (by linarith) (by positivity)]
    simpa [one_div] using hsq
  linarith [hCle i]

end DifferentialGeometry.RicciFlow.LongTime
end
end OuterCurvatureLow

section OuterTransfer

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

theorem eventually_accuracy_lt_quarter {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} (B : BufferedPersistentCores F K) :
    ∃ T : ℝ, ∀ t (_ : B.start ≤ t), T ≤ t → B.accuracy t < 1 / 4 := by
  obtain ⟨T, hT⟩ := B.accuracy_decay (1 / 4) (by norm_num)
  exact ⟨T, fun t _ ht => hT t ht⟩

theorem exists_metricComparison_on_closedBall {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} (B : BufferedPersistentCores F K) :
    ∃ T₀ : ℝ, ∀ t (ht : B.start ≤ t), T₀ ≤ t → ∀ i : Fin B.count,
      ∀ y ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint (B.accuracy t)⁻¹,
      ∀ x ∈ riemannianClosedBallOf (B.model i).metric y 4, ∀ v : TangentSpace (𝓡 3) x,
        (B.model i).metric.inner x v v ≤
          (2 : ℝ) ^ 2 *
            (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
              (postMetric F.observation t)).inner (B.map i t ht x)
              (mfderiv (𝓡 3) (𝓡 3) (B.map i t ht) x v)
              (mfderiv (𝓡 3) (𝓡 3) (B.map i t ht) x v) := by
  obtain ⟨T, hT⟩ := eventually_accuracy_lt_quarter B
  refine ⟨T, fun t ht hTt i y hy x hx v => ?_⟩
  have hδ := hT t ht hTt
  have hn4 : 4 ≤ (B.accuracy t)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (B.accuracy_pos t ht)]
    norm_num
    exact hδ.le
  have hlow := inner_le_pullback_inner B i t ht x
    (closedBall_subset_riemannianBallOf_of_le B i t ht y hy hn4 hx) v
  have hnn := metric_inner_self_nonneg (B.model i).metric x v
  nlinarith

theorem exists_transfer_of_curvatureBounds {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} (B : BufferedPersistentCores F K)
    (hUp : ∃ T₁ : ℝ, ∀ t (ht : B.start ≤ t), T₁ ≤ t → ∀ i : Fin B.count,
      ∀ y ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint (B.accuracy t)⁻¹,
        ¬ SectionalBoundedBelowAt (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
          (postMetric F.observation t)) (B.map i t ht y) (-(1 / 8 : ℝ)))
    (hLow : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ T₁ : ℝ, ∀ t (ht : B.start ≤ t), T₁ ≤ t → ∀ i : Fin B.count,
      ∀ y ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint (B.accuracy t)⁻¹,
      ∀ q ∈ riemannianBallOf (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
          (postMetric F.observation t)) (B.map i t ht y) c₀,
        SectionalBoundedBelowAt (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
          (postMetric F.observation t)) q (-(c₀ ^ 2)⁻¹)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ T₁ : ℝ, ∀ t (ht : B.start ≤ t), T₁ ≤ t →
      ∀ i : Fin B.count,
      ∀ y ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint (B.accuracy t)⁻¹,
        (∀ q ∈ riemannianBallOf (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
            (postMetric F.observation t)) (B.map i t ht y) c₀,
          SectionalBoundedBelowAt (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
            (postMetric F.observation t)) q (-(c₀ ^ 2)⁻¹)) ∧
        ¬ SectionalBoundedBelowAt (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
            (postMetric F.observation t)) (B.map i t ht y) (-(1 / 8 : ℝ)) ∧
        ∀ r : ℝ, 0 < r → r ^ 2 ≤ 8 →
          DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
            (postMetric F.observation t)) (B.map i t ht y) r ≤
          ENNReal.ofReal 2 * DifferentialGeometry.Geometry.Measure.ballVolume (B.model i).metric y 4 := by
  obtain ⟨Tu, hTu⟩ := hUp
  obtain ⟨c₀, hc₀, Tl, hTl⟩ := hLow
  obtain ⟨Tv, hTv⟩ := eventually_accuracy_lt_quarter B
  refine ⟨c₀, hc₀, max (max Tl Tu) Tv, fun t ht hT i y hy => ⟨?_, ?_, ?_⟩⟩
  · exact hTl t ht ((le_max_left _ _).trans ((le_max_left _ _).trans hT)) i y hy
  · exact hTu t ht ((le_max_right _ _).trans ((le_max_left _ _).trans hT)) i y hy
  · intro r hr hr8
    exact ballVolume_le_of_ball_subset_image B i t ht y hy (hTv t ht ((le_max_right _ _).trans hT)).le
      hr hr8

theorem outerThin_ambient_of_curv {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} (B : BufferedPersistentCores F K)
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i))
    (hUp : ∃ T₁ : ℝ, ∀ t (ht : B.start ≤ t), T₁ ≤ t → ∀ i : Fin B.count,
      ∀ y ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint (B.accuracy t)⁻¹,
        ¬ SectionalBoundedBelowAt (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
          (postMetric F.observation t)) (B.map i t ht y) (-(1 / 8 : ℝ)))
    (hLow : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ T₁ : ℝ, ∀ t (ht : B.start ≤ t), T₁ ≤ t → ∀ i : Fin B.count,
      ∀ y ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint (B.accuracy t)⁻¹,
      ∀ q ∈ riemannianBallOf (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
          (postMetric F.observation t)) (B.map i t ht y) c₀,
        SectionalBoundedBelowAt (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
          (postMetric F.observation t)) q (-(c₀ ^ 2)⁻¹)) :
    ∀ w : ℝ, 0 < w → ∃ T : ℝ, ∀ t (ht : B.start ≤ t), T ≤ t →
      ∀ trunc : (i : Fin B.count) → HyperbolicTruncation (B.model i),
        (∀ i, riemannianClosedBallOf (B.model i).metric (B.model i).basepoint
            ((B.accuracy t)⁻¹ / 2) ⊆ Set.range (trunc i).inclusion) →
        ∀ x : (postStage F.observation t).Carrier,
          x ∉ ⋃ i : Fin B.count, B.map i t ht '' Set.range (trunc i).inclusion →
          CurvatureRadius.VolumeScale.volumeCollapsedAtCurvatureScale
            (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
              (postMetric F.observation t)) w x :=
  volumeCollapsedAtCurvatureScale_of_not_mem_truncationImages B base (exists_transfer_of_curvatureBounds B hUp hLow)

end DifferentialGeometry.RicciFlow.LongTime
end
end OuterTransfer

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

theorem hTrans {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} (B : BufferedPersistentCores F K) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ T₁ : ℝ, ∀ t (ht : B.start ≤ t), T₁ ≤ t →
      ∀ i : Fin B.count,
      ∀ y ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint (B.accuracy t)⁻¹,
        (∀ q ∈ riemannianBallOf (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
            (postMetric F.observation t)) (B.map i t ht y) c₀,
          SectionalBoundedBelowAt (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
            (postMetric F.observation t)) q (-(c₀ ^ 2)⁻¹)) ∧
        ¬ SectionalBoundedBelowAt (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
            (postMetric F.observation t)) (B.map i t ht y) (-(1 / 8 : ℝ)) ∧
        ∀ r : ℝ, 0 < r → r ^ 2 ≤ 8 →
          DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
            (postMetric F.observation t)) (B.map i t ht y) r ≤
          ENNReal.ofReal 2 * DifferentialGeometry.Geometry.Measure.ballVolume (B.model i).metric y 4 :=
  exists_transfer_of_curvatureBounds B (not_sectionalBoundedBelow_neg_one_eighth B) (sectionalBoundedBelow_of_metricComparison B (exists_metricComparison_on_closedBall B))

theorem volumeCollapsedAtCurvatureScale_of_curvatureBounds {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} (B : BufferedPersistentCores F K)
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i)) :
    ∀ w : ℝ, 0 < w → ∃ T : ℝ, ∀ t (ht : B.start ≤ t), T ≤ t →
      ∀ trunc : (i : Fin B.count) → HyperbolicTruncation (B.model i),
        (∀ i, riemannianClosedBallOf (B.model i).metric (B.model i).basepoint
            ((B.accuracy t)⁻¹ / 2) ⊆ Set.range (trunc i).inclusion) →
        ∀ x : (postStage F.observation t).Carrier,
          x ∉ ⋃ i : Fin B.count, B.map i t ht '' Set.range (trunc i).inclusion →
          CurvatureRadius.VolumeScale.volumeCollapsedAtCurvatureScale
            (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
              (postMetric F.observation t)) w x :=
  volumeCollapsedAtCurvatureScale_of_not_mem_truncationImages B base (hTrans B)

end DifferentialGeometry.RicciFlow.LongTime
