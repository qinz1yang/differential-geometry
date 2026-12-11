module

public import DifferentialGeometry.Analysis.Calculus.MapConvergence.WeightedCompactTime
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Metric.TimeDifference
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.NormalizedKLimMetricControl

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section KLimMetricTimeControl

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff

universe u uE uH

section Metric

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D : Analysis.TimeInterval.RealTimeInterval}

end Metric

section Pointed

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {D : Analysis.TimeInterval.RealTimeInterval}

local instance timeControlTopology (F : PointedFlowData.{u, uE, uH} (I := I) D) :
    TopologicalSpace F.M := F.topology
local instance timeControlCharted (F : PointedFlowData.{u, uE, uH} (I := I) D) :
    ChartedSpace H F.M := F.charted
local instance timeControlSmooth (F : PointedFlowData.{u, uE, uH} (I := I) D) :
    IsManifold I ∞ F.M := F.smooth
private local instance timeControlT2 (F : PointedFlowData.{u, uE, uH} (I := I) D) :
    T2Space F.M := F.t2

private theorem KLim.metric_inner_time_difference_le
    {F : PointedFlowData.{u, uE, uH} (I := I) D} {kappa C a s t : ℝ}
    (hK : KLim kappa F) (hs : s ∈ Icc a 0) (ht : t ∈ Icc a 0)
    (x : F.M) (hC : F.S.scalar 0 x ≤ C) (v : TangentSpace I x) :
    |(F.S.metric t).inner x v v - (F.S.metric s).inner x v v| ≤
      ((C * Real.exp (C * (-a))) * (F.S.metric 0).inner x v v) * |t - s| := by
  have hslab : Icc a 0 ⊆ D.carrier := by
    intro q hq
    simpa only [hK.carrier_eq, mem_Iic] using hq.2
  have hreg : Ioo a 0 ⊆ D.regular := by
    intro q hq
    simpa only [hK.regular_eq, mem_Iio] using hq.2
  have hRic (q : ℝ) (hq : q ∈ Ioo a 0) :
      ‖F.S.ricciAt q x (vec2 v v)‖ ≤
        ((C / 2) * Real.exp (C * (-a))) * (F.S.metric 0).inner x v v :=
    hK.ricci_energy_bound_on_backward_slab ⟨hq.1.le, hq.2.le⟩ x hC v le_rfl
  have h := DifferentialGeometry.RicciFlow.Estimates.abs_metric_inner_time_sub_le_of_ricci_bound
    F.S F.isSolution hslab hreg x v hRic hs ht
  convert h using 1
  ring

end Pointed

end KLimMetricTimeControl

section PointedMetricTimeControl

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

local instance pointedTimeTopology {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : TopologicalSpace F.M := F.topology
local instance pointedTimeCharted {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : ChartedSpace H F.M := F.charted
local instance pointedTimeSmooth {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I ∞ F.M := F.smooth
private local instance pointedTimeC1 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance pointedTimeT2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space F.M := F.t2

local instance pointedTimeMetricTopology
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : TopologicalSpace F.M := F.topology
local instance pointedTimeMetricCharted
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : ChartedSpace H F.M := F.charted
private local instance pointedTimeMetricSmooth
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : IsManifold I ∞ F.M := F.smooth
private local instance pointedTimeMetricC1
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance pointedTimeMetricT2
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : T2Space F.M := F.t2

private theorem exists_pointed_metric_time_modulus_on_compact
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi)
    {kappa : ℝ} (hsource : ∀ i, KLim (I := I) kappa (X.term i))
    (C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) 0))
    (hcanonical : ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
      (I := I) (Phi.atTime (L := L) 0) k)
    (K : Set L.M) (hK : IsCompact K) (a : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop, K ⊆ Phi.source i ∧
      ∀ s ∈ Icc a 0, ∀ t ∈ Icc a 0, ∀ x ∈ K, ∀ v : TangentSpace I x,
        |((X.term (phi i)).S.metric t).inner (Phi.map i x)
            (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x v) -
          ((X.term (phi i)).S.metric s).inner (Phi.map i x)
            (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x v)| ≤
          B * (L.S.metric 0).inner x v v * |t - s| := by
  classical
  let _ : NeZero (Module.finrank ℝ E) := ⟨by
    have hdim := (hsource 0).dimension_ge_two
    omega⟩
  obtain ⟨C0, hC0, hscalar⟩ := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.exists_pointed_scalar_bound_on_compact C hcanonical K hK
  have href : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric := by
    intro k
    rw [hcanonical k]
    rfl
  obtain ⟨k0, hk0⟩ := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.exists_pointed_full_ambient_quadratic_control
    C href K hK 1 zero_lt_one
  refine ⟨2 * C0 * Real.exp (C0 * (-a)), by positivity, ?_⟩
  filter_upwards [hscalar, Filter.eventually_ge_atTop k0] with i hi hik
  refine ⟨hi.1, fun s hs t ht x hx v => ?_⟩
  have hquad := (hk0 i hik).2 x hx v
  have hterminal : ((X.term (phi i)).S.metric 0).inner (Phi.map i x)
      (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x v) ≤
        2 * (L.S.metric 0).inner x v v := by
    have hupper := (abs_le.mp hquad).2
    change ((X.term (phi i)).S.metric 0).inner (Phi.map i x)
        (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x v) -
      (L.S.metric 0).inner x v v ≤ (1 : ℝ) * (L.S.metric 0).inner x v v at hupper
    linarith
  have hscalarSource : (X.term (phi i)).S.scalar 0 (Phi.map i x) ≤ C0 :=
    (le_abs_self _).trans (hi.2 x hx)
  have htime := (hsource (phi i)).metric_inner_time_difference_le
    hs ht (Phi.map i x) hscalarSource (mfderiv I I (Phi.map i) x v)
  apply htime.trans
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hterminal
      (by positivity : 0 ≤ C0 * Real.exp (C0 * (-a)))) (abs_nonneg (t - s))
  convert hmul using 1
  ring

end PointedMetricTimeControl

section PointedUniformMetricTime

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

local instance uniformTimeTopology {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : TopologicalSpace F.M := F.topology
local instance uniformTimeCharted {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : ChartedSpace H F.M := F.charted
local instance uniformTimeSmooth {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I ∞ F.M := F.smooth
private local instance uniformTimeC1 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance uniformTimeT2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space F.M := F.t2

local instance uniformTimeMetricTopology
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : TopologicalSpace F.M := F.topology
local instance uniformTimeMetricCharted
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : ChartedSpace H F.M := F.charted
private local instance uniformTimeMetricSmooth
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : IsManifold I ∞ F.M := F.smooth
private local instance uniformTimeMetricC1
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance uniformTimeMetricT2
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : T2Space F.M := F.t2

theorem pointed_metric_quadratic_uniform_on_closed_time
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi)
    {kappa : ℝ} (hsource : ∀ i, KLim (I := I) kappa (X.term i))
    {a : ℝ} (ha : a ≤ 0) (K : Set L.M) (hK : IsCompact K)
    (hconv : ∀ t ∈ Icc a 0,
      ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) t),
        ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
          (I := I) (Phi.atTime (L := L) t) k) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, K ⊆ Phi.source i ∧
      ∀ t ∈ Icc a 0, ∀ x ∈ K, ∀ v : TangentSpace I x,
        |((X.term (phi i)).S.metric t).inner (Phi.map i x)
            (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x v) -
          (L.S.metric t).inner x v v| ≤ ε * (L.S.metric 0).inner x v v := by
  classical
  let _ : NeZero (Module.finrank ℝ E) := ⟨by
    have hn := (hsource 0).dimension_ge_two
    omega⟩
  have hzero : (0 : ℝ) ∈ Icc a 0 := ⟨ha, le_rfl⟩
  obtain ⟨C0, hC0⟩ := hconv 0 hzero
  obtain ⟨B, hB, hmod⟩ :=
    exists_pointed_metric_time_modulus_on_compact Phi hsource C0 hC0 K hK a
  let Z := Σ x : K, TangentSpace I (x : L.M)
  let w : Z → ℝ := fun z => (L.S.metric 0).inner (z.1 : L.M) z.2 z.2
  let Q : ℕ → ℝ → Z → ℝ := fun i t z =>
    ((X.term (phi i)).S.metric t).inner (Phi.map i (z.1 : L.M))
      (mfderiv I I (Phi.map i) (z.1 : L.M) z.2) (mfderiv I I (Phi.map i) (z.1 : L.M) z.2)
  let Q0 : ℝ → Z → ℝ := fun t z => (L.S.metric t).inner (z.1 : L.M) z.2 z.2
  have hw (z : Z) : 0 ≤ w z := by
    by_cases hz : z.2 = 0
    · simp [w, hz]
    · exact ((L.S.metric 0).pos (z.1 : L.M) z.2 hz).le
  have hLip : ∀ᶠ i in atTop, ∀ s ∈ Icc a 0, ∀ t ∈ Icc a 0, ∀ z : Z,
      |Q i t z - Q i s z| ≤ B * w z * |t - s| :=
    hmod.mono fun i hi s hs t ht z => hi.2 s hs t ht (z.1 : L.M) z.1.property z.2
  have hrelative (t : ℝ) (ht : t ∈ Icc a 0) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ i ≥ N, ∀ z : Z, |Q i t z - Q0 t z| ≤ ε * Q0 t z := by
    obtain ⟨Ct, hCt⟩ := hconv t ht
    have href (k : ℕ) : (Ct.domain k).referenceMetric = (Ct.domain k).limitMetric := by
      rw [hCt k]
      rfl
    obtain ⟨N, hN⟩ := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.exists_pointed_full_ambient_quadratic_control Ct href K hK ε hε
    exact ⟨N, fun i hi z => (hN i hi).2 (z.1 : L.M) z.1.property z.2⟩
  obtain ⟨N0, hN0⟩ := hrelative 0 hzero 1 zero_lt_one
  have hbase : ∀ᶠ i in atTop, ∀ z : Z, |Q i 0 z - w z| ≤ w z := by
    filter_upwards [Filter.eventually_ge_atTop N0] with i hi
    intro z
    simpa only [one_mul] using hN0 i hi z
  let H0 : ℝ := 2 * (2 + B * (-a))
  have hamin : 0 ≤ -a := neg_nonneg.mpr ha
  have hH0 : 0 < H0 := by dsimp only [H0]; positivity
  have hlimit (t : ℝ) (ht : t ∈ Icc a 0) (z : Z) : Q0 t z ≤ H0 * w z := by
    obtain ⟨Nt, hNt⟩ := hrelative t ht (1 / 2) (by norm_num)
    obtain ⟨i, hi, hi0, hit⟩ :=
      (hLip.and (hbase.and (Filter.eventually_ge_atTop Nt))).exists
    have hterminal := (abs_le.mp (hi0 z)).2
    have htime := (abs_le.mp (hi 0 hzero t ht z)).2
    have htlength : |t - 0| ≤ -a := by
      rw [sub_zero, abs_of_nonpos ht.2]
      linarith [ht.1]
    have htime' := htime.trans
      (mul_le_mul_of_nonneg_left htlength (mul_nonneg hB.le (hw z)))
    have hlower := (abs_le.mp (hNt i hit z)).1
    dsimp only [H0]
    nlinarith
  have hslice (t : ℝ) (ht : t ∈ Icc a 0) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in atTop, ∀ z : Z, |Q i t z - Q0 t z| ≤ ε * w z := by
    obtain ⟨N, hN⟩ := hrelative t ht (ε / H0) (div_pos hε hH0)
    filter_upwards [Filter.eventually_ge_atTop N] with i hi
    intro z
    calc
      |Q i t z - Q0 t z| ≤ (ε / H0) * Q0 t z := hN i hi z
      _ ≤ (ε / H0) * (H0 * w z) :=
        mul_le_mul_of_nonneg_left (hlimit t ht z) (div_pos hε hH0).le
      _ = ε * w z := by field_simp
  intro ε hε
  have huniform := IsCompact.eventually_uniform_of_weighted_lipschitz
    Q Q0 w hw isCompact_Icc hB.le hLip hslice ε hε
  filter_upwards [huniform, hmod] with i hi hmi
  exact ⟨hmi.1, fun t ht x hx v => hi t ht ⟨⟨x, hx⟩, v⟩⟩

end PointedUniformMetricTime

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
