module

public import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromov
public import DifferentialGeometry.Geometry.Comparison.Volume.LocalDoubling
public import DifferentialGeometry.Geometry.Metric.LipschitzScaleMultiplicity
public import DifferentialGeometry.Geometry.Metric.LipschitzScaleSelectionFinite
public import DifferentialGeometry.Geometry.Metric.SupportComparisonLists
public import DifferentialGeometry.Geometry.Metric.LipschitzScaleFiniteFamily

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [ConnectedSpace M] [CompleteSpace M]

theorem ballVolume_mul_scale_le_model_ratio
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    (p : M) {q r s R : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hs : 0 < s) (hsR : s ≤ R)
    (hRic : BonnetMyers.ricciBoundedBelowOn (I := I) g
      {y : M | riemannianEDist I p y < ENNReal.ofReal (R * r)}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((q / r) ^ 2)))) :
    AsymptoticVolumeRatio.ballVolume g p (R * r) ≤
      ENNReal.ofReal (Volume.Model.modelVolume (-(q ^ 2)) (Module.finrank ℝ E) R /
        Volume.Model.modelVolume (-(q ^ 2)) (Module.finrank ℝ E) s) * AsymptoticVolumeRatio.ballVolume g p (s * r) := by
  let n := Module.finrank ℝ E
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hR : 0 < R := hs.trans_le hsR
  let R₀ : Set.Ioi (0 : ℝ≥0∞) := ⟨ENNReal.ofReal (R * r), ENNReal.ofReal_pos.mpr (mul_pos hR hr)⟩
  have hc := localBishopGromov_cross g hEnorm p (-((q / r) ^ 2)) R₀ hRic
    (mul_pos hs hr) (mul_le_mul_of_nonneg_right hsR hr.le)
    (by rw [bishopGromovRadius_of_nonpos (neg_nonpos.mpr (sq_nonneg _))])
  have hpos : 0 < Volume.Model.modelVolume (-((q / r) ^ 2)) n (s * r) :=
    Volume.Model.modelVolume_pos hn (mul_pos hs hr)
      ⟨(mul_pos hs hr).le, fun h => (not_lt_of_ge (neg_nonpos.mpr (sq_nonneg _)) h).elim⟩
  have hd := (ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr hpos).ne') (Or.inl ENNReal.ofReal_ne_top)).mpr hc
  rw [ENNReal.mul_div_right_comm, ← ENNReal.ofReal_div_of_pos hpos] at hd
  have heq : Volume.Model.modelVolume (-((q / r) ^ 2)) n (R * r) /
      Volume.Model.modelVolume (-((q / r) ^ 2)) n (s * r) =
      Volume.Model.modelVolume (-(q ^ 2)) n R / Volume.Model.modelVolume (-(q ^ 2)) n s := by
    rw [modelVolume_doubling_scale q r R n hq hr hn,
      modelVolume_doubling_scale q r s n hq hr hn]
    exact mul_div_mul_left _ _ (pow_ne_zero n hr.ne')
  rw [heq] at hd
  exact hd

end DifferentialGeometry.Geometry.Comparison.Volume
section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space (TangentBundle I M)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [ConnectedSpace M] [CompactSpace M]

open _root_.Metric DifferentialGeometry.Analysis.Integration.Measure.Riemannian

theorem exists_finite_scale_cover_of_ricci_bound
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    (S : Set M) {ρ : M → ℝ} {Λ : NNReal} {Δ C q : ℝ}
    (hρ : LipschitzWith Λ ρ) (hρpos : ∀ p, 0 < ρ p)
    (hΔ : 0 < Δ) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hselection : (Λ : ℝ) * Δ ≤ 1 / 100) (hoverlap : (Λ : ℝ) * C ≤ 1 / 4)
    (hRic : ∀ p ∈ S, BonnetMyers.ricciBoundedBelowOn (I := I) g
      (ball p ((3 * C + 2 * (Δ / 3)) * ρ p))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((q / ρ p) ^ 2)))) :
    ∃ J : Set M, J ⊆ S ∧ J.Finite ∧ J.PairwiseDisjoint (fun p => ball p (Δ * ρ p / 3)) ∧
      (∀ p ∈ S, ∃ i ∈ J, ball p (Δ * ρ p) ⊆ ball i (2 * Δ * ρ i)) ∧
      ∀ x : M, ((J ∩ {i | x ∈ ball i (C * ρ i)}).ncard : ℝ) ≤
        Volume.Model.modelVolume (-(q ^ 2)) (Module.finrank ℝ E) (3 * C + 2 * (Δ / 3)) /
          Volume.Model.modelVolume (-(q ^ 2)) (Module.finrank ℝ E) (Δ / 3) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let D := 3 * C + 2 * (Δ / 3)
  have hs : 0 < Δ / 3 := by positivity
  have hsD : Δ / 3 ≤ D := by dsimp only [D]; linarith
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hm (t : ℝ) (ht : 0 < t) : 0 < Volume.Model.modelVolume (-(q ^ 2)) (Module.finrank ℝ E) t :=
    Volume.Model.modelVolume_pos hn ht ⟨ht.le, fun h => (not_lt_of_ge (neg_nonpos.mpr (sq_nonneg _)) h).elim⟩
  have hball (p : M) (r : ℝ) :
      {y : M | riemannianEDist I p y < ENNReal.ofReal r} = ball p r := by
    ext y
    rw [mem_ofPred_eq, ← IsRiemannianManifold.out (I := I), edist_lt_ofReal]
    exact dist_comm p y ▸ Iff.rfl
  apply DifferentialGeometry.Geometry.Metric.exists_finite_scale_cover_with_multiplicity μ S hρ hρpos hΔ hC
    (div_nonneg (hm D (hs.trans_le hsD)).le (hm _ hs).le) hselection hoverlap
  · intro p _
    exact ENNReal.toReal_pos (measure_ball_pos μ p (div_pos (mul_pos hΔ (hρpos p)) (by norm_num))).ne' (measure_ne_top μ _)
  · intro p _
    exact measure_ne_top μ _
  · intro p hp
    have hric := hRic p hp
    rw [← hball p (D * ρ p)] at hric
    have hc := ballVolume_mul_scale_le_model_ratio g hEnorm p hq (hρpos p) hs hsD hric
    have hv (r : ℝ) : AsymptoticVolumeRatio.ballVolume g p r = μ (ball p r) := by
      simp only [AsymptoticVolumeRatio.ballVolume, μ, hball]
    rw [hv, hv] at hc
    have hc' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)) hc
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (div_nonneg (hm D (hs.trans_le hsD)).le (hm _ hs).le)] at hc'
    have hid : (Δ / 3) * ρ p = Δ * ρ p / 3 := by ring
    simpa only [hid, D, Measure.real] using hc'

end DifferentialGeometry.Geometry.Comparison.Volume
end
end
section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space (TangentBundle I M)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [ConnectedSpace M] [CompactSpace M]

open _root_.Metric DifferentialGeometry.Analysis.Integration.Measure.Riemannian

theorem card_le_of_ricci_bound_of_disjoint_finset
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    (J : Finset M) {ρ : M → ℝ} {Λ : NNReal} {a C q : ℝ}
    (hρ : LipschitzWith Λ ρ) (hρpos : ∀ i ∈ J, 0 < ρ i)
    (ha : 0 < a) (hC : 0 ≤ C) (hq : 0 ≤ q) (hoverlap : (Λ : ℝ) * C ≤ 1 / 4)
    (hdisj : (J : Set M).PairwiseDisjoint (fun i => ball i (a * ρ i)))
    (hRic : ∀ i ∈ J, BonnetMyers.ricciBoundedBelowOn (I := I) g
      (ball i ((3 * C + 2 * a) * ρ i))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((q / ρ i) ^ 2))))
    (x : M) (hx : ∀ i ∈ J, x ∈ ball i (C * ρ i)) :
    (J.card : ℝ) ≤ Volume.Model.modelVolume (-(q ^ 2)) (Module.finrank ℝ E) (3 * C + 2 * a) /
      Volume.Model.modelVolume (-(q ^ 2)) (Module.finrank ℝ E) a := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let D := 3 * C + 2 * a
  have haD : a ≤ D := by dsimp only [D]; linarith
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hm (t : ℝ) (ht : 0 < t) : 0 < Volume.Model.modelVolume (-(q ^ 2)) (Module.finrank ℝ E) t :=
    Volume.Model.modelVolume_pos hn ht ⟨ht.le, fun h => (not_lt_of_ge (neg_nonpos.mpr (sq_nonneg _)) h).elim⟩
  have hball (p : M) (r : ℝ) :
      {y : M | riemannianEDist I p y < ENNReal.ofReal r} = ball p r := by
    ext y
    rw [mem_ofPred_eq, ← IsRiemannianManifold.out (I := I), edist_lt_ofReal]
    exact dist_comm p y ▸ Iff.rfl
  apply DifferentialGeometry.Geometry.Metric.card_le_of_lipschitz_scale_ball_overlap μ J hρ hρpos ha.le hC
    (div_nonneg (hm D (ha.trans_le haD)).le (hm _ ha).le) hoverlap hdisj
  · intro i hi
    exact ENNReal.toReal_pos (measure_ball_pos μ i (mul_pos ha (hρpos i hi))).ne'
      (measure_ne_top μ _)
  · intro i _
    exact measure_ne_top μ _
  · intro i hi
    have hric := hRic i hi
    rw [← hball i (D * ρ i)] at hric
    have hc := ballVolume_mul_scale_le_model_ratio g hEnorm i hq (hρpos i hi) ha haD hric
    have hv (r : ℝ) : AsymptoticVolumeRatio.ballVolume g i r = μ (ball i r) := by
      simp only [AsymptoticVolumeRatio.ballVolume, μ, hball]
    rw [hv, hv] at hc
    have hc' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)) hc
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (div_nonneg (hm D (ha.trans_le haD)).le (hm _ ha).le)] at hc'
    simpa only [D, Measure.real] using hc'
  · exact hx

theorem ncard_le_of_ricci_bound_of_pairwiseDisjoint
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    (J : Set M) {ρ : M → ℝ} {Λ : NNReal} {a C q : ℝ}
    (hρ : LipschitzWith Λ ρ) (hρpos : ∀ p, 0 < ρ p)
    (ha : 0 < a) (hC : 0 ≤ C) (hq : 0 ≤ q) (hoverlap : (Λ : ℝ) * C ≤ 1 / 4)
    (hdisj : J.PairwiseDisjoint (fun i => ball i (a * ρ i)))
    (hRic : ∀ i ∈ J, BonnetMyers.ricciBoundedBelowOn (I := I) g
      (ball i ((3 * C + 2 * a) * ρ i))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((q / ρ i) ^ 2))))
    (x : M) :
    ((J ∩ {i | x ∈ ball i (C * ρ i)}).ncard : ℝ) ≤
      Volume.Model.modelVolume (-(q ^ 2)) (Module.finrank ℝ E) (3 * C + 2 * a) /
        Volume.Model.modelVolume (-(q ^ 2)) (Module.finrank ℝ E) a := by
  classical
  obtain ⟨N, hN⟩ := DifferentialGeometry.Geometry.Metric.exists_ncard_bound_of_pairwiseDisjoint_scale_balls
    hρ.continuous hρpos ha
  have hJ : J.Finite := (hN J hdisj).1
  let T := J ∩ {i | x ∈ ball i (C * ρ i)}
  have hT : T.Finite := hJ.subset inter_subset_left
  have ht (i : M) : i ∈ hT.toFinset ↔ i ∈ J ∧ x ∈ ball i (C * ρ i) := by
    simp only [Set.Finite.mem_toFinset, T, mem_inter_iff, mem_ofPred_eq]
  have hh := card_le_of_ricci_bound_of_disjoint_finset g hEnorm hT.toFinset hρ
    (fun i _ => hρpos i) ha hC hq hoverlap
    (fun i hi j hj hij => hdisj (ht i |>.mp hi).1 (ht j |>.mp hj).1 hij)
    (fun i hi => hRic i (ht i |>.mp hi).1) x (fun i hi => (ht i |>.mp hi).2)
  change (T.ncard : ℝ) ≤ _
  rw [Set.ncard_eq_toFinset_card T hT]
  exact hh

theorem maximal_scale_selection_of_ricci_bound
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    (S : Set M) {ρ : M → ℝ} {Λ : NNReal} {a C q : ℝ}
    (hρ : LipschitzWith Λ ρ) (hρpos : ∀ p, 0 < ρ p)
    (ha : 0 < a) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hsmall : (Λ : ℝ) * a ≤ 1 / 2) (hoverlap : (Λ : ℝ) * C ≤ 1 / 4)
    (hRic : ∀ p ∈ S, BonnetMyers.ricciBoundedBelowOn (I := I) g
      (ball p ((3 * C + 2 * a) * ρ p))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((q / ρ p) ^ 2)))) :
    (∃ J : Set M, Maximal (fun K : Set M => K ⊆ S ∧
      K.PairwiseDisjoint (fun i => ball i (a * ρ i))) J) ∧
    ∀ J : Set M, Maximal (fun K : Set M => K ⊆ S ∧
      K.PairwiseDisjoint (fun i => ball i (a * ρ i))) J →
      J.Finite ∧ S ⊆ ⋃ i ∈ J, ball i (4 * a * ρ i) ∧
      ∀ x : M, ((J ∩ {i | x ∈ ball i (C * ρ i)}).ncard : ℝ) ≤
        Volume.Model.modelVolume (-(q ^ 2)) (Module.finrank ℝ E) (3 * C + 2 * a) /
          Volume.Model.modelVolume (-(q ^ 2)) (Module.finrank ℝ E) a := by
  obtain ⟨_, hex, hall⟩ := DifferentialGeometry.Geometry.Metric.lipschitz_scale_maximal_selection S hρ hρpos ha hsmall
  refine ⟨hex, fun J hJ => ⟨(hall J hJ).1, (hall J hJ).2, fun x => ?_⟩⟩
  exact ncard_le_of_ricci_bound_of_pairwiseDisjoint g hEnorm J hρ hρpos ha hC hq hoverlap hJ.1.2
    (fun i hi => hRic i (hJ.1.1 hi)) x

end DifferentialGeometry.Geometry.Comparison.Volume
end
end
section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space (TangentBundle I M)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [ConnectedSpace M] [CompactSpace M]

open _root_.Metric DifferentialGeometry.Analysis.Integration.Measure.Riemannian

theorem ncard_supports_meeting_ball_le_of_ricci_bound
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    {ι : Type*} (J : Finset ι) (c : ι → M) (S : ι → Set M) {ρ : M → ℝ} {Λ : NNReal}
    (hρ : LipschitzWith Λ ρ) (hρpos : ∀ x, 0 < ρ x) {R C a q : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (ha : 0 < a) (hq : 0 ≤ q) (hbudget : Λ * max R C ≤ 1 / 4)
    (hS : ∀ j ∈ J, S j ⊆ closedBall (c j) (C * ρ (c j)))
    (hdisj : (J : Set ι).PairwiseDisjoint fun j => ball (c j) (a * ρ (c j))) (p : M)
    (hRic : ∀ j ∈ J, (S j ∩ ball p (R * ρ p)).Nonempty → BonnetMyers.ricciBoundedBelowOn (I := I) g
      (ball (c j) (4 * (R + 2 * C + a) * ρ (c j)))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((q / ρ (c j)) ^ 2)))) :
    ({j | j ∈ J ∧ (S j ∩ ball p (R * ρ p)).Nonempty}.ncard : ℝ) ≤
      Volume.Model.modelVolume (-(q ^ 2)) (Module.finrank ℝ E) (4 * (R + 2 * C + a)) /
        Volume.Model.modelVolume (-(q ^ 2)) (Module.finrank ℝ E) a := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let D := 4 * (R + 2 * C + a)
  have haD : a ≤ D := by dsimp only [D]; linarith
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hm (t : ℝ) (ht : 0 < t) : 0 < Volume.Model.modelVolume (-(q ^ 2)) (Module.finrank ℝ E) t :=
    Volume.Model.modelVolume_pos hn ht ⟨ht.le, fun h => (not_lt_of_ge (neg_nonpos.mpr (sq_nonneg _)) h).elim⟩
  have hball (x : M) (r : ℝ) :
      {y : M | riemannianEDist I x y < ENNReal.ofReal r} = ball x r := by
    ext y
    rw [mem_ofPred_eq, ← IsRiemannianManifold.out (I := I), edist_lt_ofReal]
    exact dist_comm x y ▸ Iff.rfl
  apply DifferentialGeometry.Geometry.Metric.card_supports_meeting_ball_le μ J c S hρ hρpos hR hC ha.le
    (div_nonneg (hm D (ha.trans_le haD)).le (hm a ha).le) hbudget hS hdisj p
  · intro j _ _
    exact ENNReal.toReal_pos (measure_ball_pos μ (c j) (mul_pos ha (hρpos (c j)))).ne'
      (measure_ne_top μ _)
  · intro j _ _
    exact measure_ne_top μ _
  · intro j hj hmeet
    have hric := hRic j hj hmeet
    rw [← hball (c j) (D * ρ (c j))] at hric
    have hcmp := ballVolume_mul_scale_le_model_ratio g hEnorm (c j) hq (hρpos (c j)) ha haD hric
    have hv (r : ℝ) : AsymptoticVolumeRatio.ballVolume g (c j) r = μ (ball (c j) r) := by
      simp only [AsymptoticVolumeRatio.ballVolume, μ, hball]
    rw [hv, hv] at hcmp
    have hcmp' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)) hcmp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (div_nonneg (hm D (ha.trans_le haD)).le (hm a ha).le)] at hcmp'
    simpa only [D, Measure.real] using hcmp'

theorem ncard_supports_meeting_ball_le_of_scaled_ricci_bound
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    {ι : Type*} (J : Finset ι) (c : ι → M) (S : ι → Set M) {ρ : M → ℝ} {Λ : NNReal}
    (hρ : LipschitzWith Λ ρ) (hρpos : ∀ x, 0 < ρ x) {Δ R C a q : ℝ} (hΔ : 0 < Δ)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (ha : 0 < a) (hq : 0 ≤ q)
    (hbudget : Λ * max (R * Δ) (C * Δ) ≤ 1 / 4)
    (hS : ∀ j ∈ J, S j ⊆ closedBall (c j) (C * Δ * ρ (c j)))
    (hdisj : (J : Set ι).PairwiseDisjoint fun j => ball (c j) (a * Δ * ρ (c j))) (p : M)
    (hRic : ∀ j ∈ J, (S j ∩ ball p (R * Δ * ρ p)).Nonempty → BonnetMyers.ricciBoundedBelowOn (I := I) g
      (ball (c j) (4 * (R + 2 * C + a) * Δ * ρ (c j)))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((q / (Δ * ρ (c j))) ^ 2)))) :
    ({j | j ∈ J ∧ (S j ∩ ball p (R * Δ * ρ p)).Nonempty}.ncard : ℝ) ≤
      Volume.Model.modelVolume (-(q ^ 2)) (Module.finrank ℝ E) (4 * (R + 2 * C + a)) /
        Volume.Model.modelVolume (-(q ^ 2)) (Module.finrank ℝ E) a := by
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have h := ncard_supports_meeting_ball_le_of_ricci_bound g hEnorm J c S hρ hρpos
    (R := R * Δ) (C := C * Δ) (a := a * Δ) (q := q / Δ) (by positivity) (by positivity)
    (by positivity) (div_nonneg hq hΔ.le) hbudget hS hdisj p (by
      intro j hj hmeet
      have hr := hRic j hj hmeet
      have h1 : 4 * (R * Δ + 2 * (C * Δ) + a * Δ) * ρ (c j) =
          4 * (R + 2 * C + a) * Δ * ρ (c j) := by ring
      have h2 : q / Δ / ρ (c j) = q / (Δ * ρ (c j)) := by rw [div_div]
      rw [h1, h2]
      exact hr)
  have h1 : 4 * (R * Δ + 2 * (C * Δ) + a * Δ) = Δ * (4 * (R + 2 * C + a)) := by ring
  rw [h1, mul_comm a Δ, Volume.Model.modelVolume_neg_sq_scale q Δ _ _ hq hΔ hn,
    Volume.Model.modelVolume_neg_sq_scale q Δ _ _ hq hΔ hn,
    mul_div_mul_left _ _ (pow_ne_zero _ hΔ.ne')] at h
  exact h

theorem edge_comparison_list_card_le
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    {ιe ιs : Type*} (Je : Finset ιe) (Js : Finset ιs) (ce : ιe → M) (cs : ιs → M)
    (Se : ιe → Set M) (Ss : ιs → Set M) {ρ : M → ℝ} {Λ : NNReal}
    (hρ : LipschitzWith Λ ρ) (hρpos : ∀ x, 0 < ρ x) {Δ : ℝ} (hΔ : 1 ≤ Δ)
    (hΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hSe : ∀ j ∈ Je, Se j ⊆ closedBall (ce j) (15 * Δ * ρ (ce j)))
    (hSs : ∀ j ∈ Js, Ss j ⊆ closedBall (cs j) (901002 * Δ * ρ (cs j)))
    (hdisje : (Je : Set ιe).PairwiseDisjoint fun j => ball (ce j) (Δ * ρ (ce j) / 3))
    (hdisjs : (Js : Set ιs).PairwiseDisjoint fun j => ball (cs j) (Δ * ρ (cs j) / 3)) (p : M)
    (hRice : ∀ j ∈ Je, (Se j ∩ ball p (20 * Δ * ρ p)).Nonempty → BonnetMyers.ricciBoundedBelowOn (I := I) g
      (ball (ce j) (4 * (20 + 2 * 15 + 1 / 3) * Δ * ρ (ce j)))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 / (Δ * ρ (ce j))) ^ 2))))
    (hRics : ∀ j ∈ Js, (Ss j ∩ ball p (20 * Δ * ρ p)).Nonempty → BonnetMyers.ricciBoundedBelowOn (I := I) g
      (ball (cs j) (4 * (20 + 2 * 901002 + 1 / 3) * Δ * ρ (cs j)))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 / (Δ * ρ (cs j))) ^ 2)))) :
    ({j | j ∈ Je ∧ (Se j ∩ ball p (20 * Δ * ρ p)).Nonempty}.ncard : ℝ) +
        {j | j ∈ Js ∧ (Ss j ∩ ball p (20 * Δ * ρ p)).Nonempty}.ncard ≤
      Volume.Model.modelVolume (-(1 ^ 2)) (Module.finrank ℝ E) (4 * (20 + 2 * 15 + 1 / 3)) /
          Volume.Model.modelVolume (-(1 ^ 2)) (Module.finrank ℝ E) (1 / 3) +
        Volume.Model.modelVolume (-(1 ^ 2)) (Module.finrank ℝ E) (4 * (20 + 2 * 901002 + 1 / 3)) /
          Volume.Model.modelVolume (-(1 ^ 2)) (Module.finrank ℝ E) (1 / 3) := by
  have hΛ0 := NNReal.coe_nonneg Λ
  have hcore (x : M) : 1 / 3 * Δ * ρ x = Δ * ρ x / 3 := by ring
  have hbudget (C : ℝ) (hC0 : 0 ≤ C) (hC : C ≤ 901002) : (Λ : ℝ) * max (20 * Δ) (C * Δ) ≤ 1 / 4 := by
    apply (mul_le_mul_of_nonneg_left (max_le (show 20 * Δ ≤ 1000000 * Δ by nlinarith)
      (show C * Δ ≤ 1000000 * Δ by nlinarith)) hΛ0).trans
    nlinarith
  have he := ncard_supports_meeting_ball_le_of_scaled_ricci_bound g hEnorm Je ce Se hρ hρpos
    (R := 20) (C := 15) (a := 1 / 3) (q := 1) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (hbudget 15 (by norm_num) (by norm_num)) hSe
    (by simpa only [hcore] using hdisje) p hRice
  have hs := ncard_supports_meeting_ball_le_of_scaled_ricci_bound g hEnorm Js cs Ss hρ hρpos
    (R := 20) (C := 901002) (a := 1 / 3) (q := 1) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (hbudget 901002 (by norm_num) (by norm_num)) hSs
    (by simpa only [hcore] using hdisjs) p hRics
  exact add_le_add he hs

omit [MetricSpace M] [ConnectedSpace M] [CompactSpace M] in
theorem ncard_meeting_le_of_ball_subset {κ : Type*} (J : Finset κ) (S : κ → Set M) {D D' : Set M}
    (hD : D ⊆ D') :
    ({j | j ∈ J ∧ (S j ∩ D).Nonempty}.ncard : ℝ) ≤ {j | j ∈ J ∧ (S j ∩ D').Nonempty}.ncard := by
  have hsub : {j | j ∈ J ∧ (S j ∩ D).Nonempty} ⊆ {j | j ∈ J ∧ (S j ∩ D').Nonempty} := by
    intro j hj
    exact ⟨hj.1, hj.2.mono (inter_subset_inter_right _ hD)⟩
  have hfin : {j | j ∈ J ∧ (S j ∩ D').Nonempty}.Finite :=
    J.finite_toSet.subset (fun j hj => hj.1)
  exact_mod_cast Set.ncard_le_ncard hsub hfin

theorem two_stratum_list_card_le
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    {ι₂ ιe ιs : Type*} (J₂ : Finset ι₂) (Je : Finset ιe) (Js : Finset ιs)
    (c₂ : ι₂ → M) (ce : ιe → M) (cs : ιs → M)
    (S₂ : ι₂ → Set M) (Se : ιe → Set M) (Ss : ιs → Set M) {ρ : M → ℝ} {Λ : NNReal}
    (hρ : LipschitzWith Λ ρ) (hρpos : ∀ x, 0 < ρ x) {Δ : ℝ} (hΔ : 1 ≤ Δ)
    (hΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hS₂ : ∀ j ∈ J₂, S₂ j ⊆ closedBall (c₂ j) (10 * ρ (c₂ j)))
    (hSe : ∀ j ∈ Je, Se j ⊆ closedBall (ce j) (15 * Δ * ρ (ce j)))
    (hSs : ∀ j ∈ Js, Ss j ⊆ closedBall (cs j) (901002 * Δ * ρ (cs j)))
    (hdisj₂ : (J₂ : Set ι₂).PairwiseDisjoint fun j => ball (c₂ j) (ρ (c₂ j) / 3))
    (hdisje : (Je : Set ιe).PairwiseDisjoint fun j => ball (ce j) (Δ * ρ (ce j) / 3))
    (hdisjs : (Js : Set ιs).PairwiseDisjoint fun j => ball (cs j) (Δ * ρ (cs j) / 3)) (p : M)
    (hRic₂ : ∀ j ∈ J₂, (S₂ j ∩ ball p (10 * ρ p)).Nonempty → BonnetMyers.ricciBoundedBelowOn (I := I) g
      (ball (c₂ j) (4 * (10 + 2 * 10 + 1 / 3) * ρ (c₂ j)))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 / ρ (c₂ j)) ^ 2))))
    (hRice : ∀ j ∈ Je, (Se j ∩ ball p (10 * Δ * ρ p)).Nonempty → BonnetMyers.ricciBoundedBelowOn (I := I) g
      (ball (ce j) (4 * (10 + 2 * 15 + 1 / 3) * Δ * ρ (ce j)))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 / (Δ * ρ (ce j))) ^ 2))))
    (hRics : ∀ j ∈ Js, (Ss j ∩ ball p (10 * Δ * ρ p)).Nonempty → BonnetMyers.ricciBoundedBelowOn (I := I) g
      (ball (cs j) (4 * (10 + 2 * 901002 + 1 / 3) * Δ * ρ (cs j)))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 / (Δ * ρ (cs j))) ^ 2)))) :
    ({j | j ∈ J₂ ∧ (S₂ j ∩ ball p (10 * ρ p)).Nonempty}.ncard : ℝ) +
        {j | j ∈ Je ∧ (Se j ∩ ball p (10 * ρ p)).Nonempty}.ncard +
        {j | j ∈ Js ∧ (Ss j ∩ ball p (10 * ρ p)).Nonempty}.ncard ≤
      Volume.Model.modelVolume (-(1 ^ 2)) (Module.finrank ℝ E) (4 * (10 + 2 * 10 + 1 / 3)) /
          Volume.Model.modelVolume (-(1 ^ 2)) (Module.finrank ℝ E) (1 / 3) +
        Volume.Model.modelVolume (-(1 ^ 2)) (Module.finrank ℝ E) (4 * (10 + 2 * 15 + 1 / 3)) /
          Volume.Model.modelVolume (-(1 ^ 2)) (Module.finrank ℝ E) (1 / 3) +
        Volume.Model.modelVolume (-(1 ^ 2)) (Module.finrank ℝ E) (4 * (10 + 2 * 901002 + 1 / 3)) /
          Volume.Model.modelVolume (-(1 ^ 2)) (Module.finrank ℝ E) (1 / 3) := by
  have hΛ0 := NNReal.coe_nonneg Λ
  have hcore (x : M) : 1 / 3 * Δ * ρ x = Δ * ρ x / 3 := by ring
  have hbudget (C : ℝ) (hC0 : 0 ≤ C) (hC : C ≤ 901002) :
      (Λ : ℝ) * max (10 * Δ) (C * Δ) ≤ 1 / 4 := by
    apply (mul_le_mul_of_nonneg_left (max_le (show 10 * Δ ≤ 1000000 * Δ by nlinarith)
      (show C * Δ ≤ 1000000 * Δ by nlinarith)) hΛ0).trans
    nlinarith
  have hball : ball p (10 * ρ p) ⊆ ball p (10 * Δ * ρ p) :=
    _root_.Metric.ball_subset_ball (by nlinarith [hρpos p])
  have h₂ := ncard_supports_meeting_ball_le_of_ricci_bound g hEnorm J₂ c₂ S₂ hρ hρpos
    (R := 10) (C := 10) (a := 1 / 3) (q := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by simpa only [max_self] using (by nlinarith : (Λ : ℝ) * 10 ≤ 1 / 4))
    hS₂ (by simpa only [one_div_mul_eq_div] using hdisj₂) p hRic₂
  have he := ncard_supports_meeting_ball_le_of_scaled_ricci_bound g hEnorm Je ce Se hρ hρpos
    (R := 10) (C := 15) (a := 1 / 3) (q := 1) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (hbudget 15 (by norm_num) (by norm_num)) hSe
    (by simpa only [hcore] using hdisje) p hRice
  have hs := ncard_supports_meeting_ball_le_of_scaled_ricci_bound g hEnorm Js cs Ss hρ hρpos
    (R := 10) (C := 901002) (a := 1 / 3) (q := 1) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (hbudget 901002 (by norm_num) (by norm_num)) hSs
    (by simpa only [hcore] using hdisjs) p hRics
  linarith [ncard_meeting_le_of_ball_subset Je Se hball, ncard_meeting_le_of_ball_subset Js Ss hball]

end DifferentialGeometry.Geometry.Comparison.Volume
end
end
section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space (TangentBundle I M)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [ConnectedSpace M] [CompactSpace M]

open _root_.Metric DifferentialGeometry.Analysis.Integration.Measure.Riemannian

theorem exists_fin_bounded_multiplicity_cover_of_ricci_bound
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    (S : Set M) {ρ : M → ℝ} {Λ : NNReal} {a C q : ℝ}
    (hρ : LipschitzWith Λ ρ) (hρpos : ∀ p, 0 < ρ p)
    (ha : 0 < a) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hsmall : (Λ : ℝ) * a ≤ 1 / 2) (hoverlap : (Λ : ℝ) * C ≤ 1 / 4)
    (hRic : ∀ p ∈ S, BonnetMyers.ricciBoundedBelowOn (I := I) g
      (ball p ((3 * C + 2 * a) * ρ p))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((q / ρ p) ^ 2))))
    {Pk : Type*} (center : Pk → M) (plateau domain : Pk → Set M)
    (hpacket : ∀ p ∈ S, ∃ P : Pk, center P = p ∧ ball p (4 * a * ρ p) ⊆ plateau P ∧
      domain P ⊆ ball p (C * ρ p)) :
    ∃ (n : ℕ) (F : Fin n → Pk), (∀ k, center (F k) ∈ S) ∧
      Function.Injective (fun k => center (F k)) ∧
      Pairwise (fun k l => Disjoint (ball (center (F k)) (a * ρ (center (F k))))
        (ball (center (F l)) (a * ρ (center (F l))))) ∧
      S ⊆ ⋃ k, plateau (F k) ∧
      ∀ x : M, (({k | x ∈ domain (F k)} : Set (Fin n)).ncard : ℝ) ≤
        Volume.Model.modelVolume (-(q ^ 2)) (Module.finrank ℝ E) (3 * C + 2 * a) /
          Volume.Model.modelVolume (-(q ^ 2)) (Module.finrank ℝ E) a := by
  classical
  rcases S.eq_empty_or_nonempty with hS | ⟨p₀, hp₀⟩
  · subst hS
    refine ⟨0, Fin.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0,
      empty_subset _, fun x => ?_⟩
    rw [show ({k | x ∈ domain (Fin.elim0 k)} : Set (Fin 0)) = ∅ from
      eq_empty_of_forall_notMem fun k => k.elim0, ncard_empty, Nat.cast_zero]
    have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    have hm (t : ℝ) (ht : 0 < t) : 0 < Volume.Model.modelVolume (-(q ^ 2)) (Module.finrank ℝ E) t :=
      Volume.Model.modelVolume_pos hn ht ⟨ht.le, fun h => (not_lt_of_ge (neg_nonpos.mpr (sq_nonneg _)) h).elim⟩
    exact div_nonneg (hm _ (by linarith)).le (hm a ha).le
  have : Nonempty Pk := ⟨(hpacket p₀ hp₀).choose⟩
  choose! pk hpk using hpacket
  obtain ⟨⟨J, hJ⟩, hall⟩ :=
    maximal_scale_selection_of_ricci_bound g hEnorm S hρ hρpos ha hC hq hsmall hoverlap hRic
  obtain ⟨hJfin, hcover, hmult⟩ := hall J hJ
  have hJS : J ⊆ S := hJ.1.1
  obtain ⟨n, F, hFJ, hinj, hdisj, hcov, hm⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_fin_disjoint_plateau_cover center plateau domain pk hJfin
      (fun i hi => (hpk i (hJS hi)).1) hJ.1.2 hcover
      (fun i hi => (hpk i (hJS hi)).2.1) (fun i hi => (hpk i (hJS hi)).2.2) hmult
  exact ⟨n, F, fun k => hJS (hFJ k), hinj, hdisj, hcov, hm⟩

end DifferentialGeometry.Geometry.Comparison.Volume
end
end
