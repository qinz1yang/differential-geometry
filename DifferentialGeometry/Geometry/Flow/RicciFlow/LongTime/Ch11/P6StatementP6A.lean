import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.SurgerySuppliesC11S

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Collapse Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def LargerBallCanonicalAt_P6A {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (ε C1 C2 A : ℝ) : Prop :=
  ∃ K₁ : ℝ, 0 < K₁ ∧
    ∀ n, let H := (F.tower.history n).toHistory;
    ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
      2 * r ^ 2 < (t : ℝ) →
      (∀ s ∈ Icc ((t : ℝ) / 2) t, δ s < α A s) →
      hasSmallParabolicCurvature H t p r →
      ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) p r →
      ∀ y ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
        K₁ * (r ^ 2)⁻¹ ≤ metricScalarAt (H.stageMetric (H.activeStage t) t) y →
        ∃ W : SpatialCanonicalWitness (H.stageMetric (H.activeStage t) t) ε C1 C2 y,
          W.capTubeHasNeckChart ε

def LargerBallCanonicalSupply_P6A {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (ε C1 C2 : ℝ) : Prop :=
  ∀ A, 0 < A → LargerBallCanonicalAt_P6A F δ α ε C1 C2 A

def LargerBallCanonicalLargeSupply_P6A {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (ε C1 C2 : ℝ) : Prop :=
  ∀ A, 1 < A → LargerBallCanonicalAt_P6A F δ α ε C1 C2 A

def LargerBallCanonicalLateAt_P6A {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (ε C1 C2 A : ℝ) : Prop :=
  ∃ K₁ T : ℝ, 0 < K₁ ∧ 0 < T ∧
    ∀ n, let H := (F.tower.history n).toHistory;
    ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
      T ≤ (t : ℝ) →
      2 * r ^ 2 < (t : ℝ) →
      hasSmallParabolicCurvature H t p r →
      ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) p r →
      ∀ y ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
        K₁ * (r ^ 2)⁻¹ ≤ metricScalarAt (H.stageMetric (H.activeStage t) t) y →
        ∃ W : SpatialCanonicalWitness (H.stageMetric (H.activeStage t) t) ε C1 C2 y,
          W.capTubeHasNeckChart ε

def LargerBallCanonicalLateSupply_P6A {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (ε C1 C2 : ℝ) : Prop :=
  ∀ A, 0 < A → LargerBallCanonicalLateAt_P6A F ε C1 C2 A

def LargerBallCanonicalLateLargeSupply_P6A {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (ε C1 C2 : ℝ) : Prop :=
  ∀ A, 1 < A → LargerBallCanonicalLateAt_P6A F ε C1 C2 A

def P6LateSupply_P6A {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (ε C1 C2 : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ K₁ T : ℝ, 0 < K₁ ∧ 0 < T ∧
    ∀ s : DifferentialGeometry.RicciFlow.LongTime.RegularSlice F.observation, T ≤ s.time →
    ∀ (p : (s.history.stageAt ⟨s.time, s.positive.le, le_rfl⟩).Carrier) (r : ℝ),
      2 * r ^ 2 < s.time →
      DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature s.history ⟨s.time, s.positive.le, le_rfl⟩ p r →
      ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (s.history.stageMetric
        (s.history.activeStage ⟨s.time, s.positive.le, le_rfl⟩) s.time) p r →
      ∀ y ∈ riemannianBallOf (s.history.stageMetric
        (s.history.activeStage ⟨s.time, s.positive.le, le_rfl⟩) s.time) p (A * r),
        K₁ * (r ^ 2)⁻¹ ≤ metricScalarAt (s.history.stageMetric
          (s.history.activeStage ⟨s.time, s.positive.le, le_rfl⟩) s.time) y →
        ∃ W : SpatialCanonicalWitness (s.history.stageMetric
          (s.history.activeStage ⟨s.time, s.positive.le, le_rfl⟩) s.time)
          ε C1 C2 y, W.capTubeHasNeckChart ε

def P6Supply_P6A {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (ε C1 C2 : ℝ) : Prop :=
  LargerBallCanonicalLateSupply_P6A F ε C1 C2 ∧ LargerBallScalarLargeSupply_C11S F δ α

theorem largerBallCanonicalAt_of_le_one_P6A {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (ε C1 C2 : ℝ) {A : ℝ}
    (hA1 : A ≤ 1) : LargerBallCanonicalAt_P6A F δ α ε C1 C2 A := by
  refine ⟨4, by norm_num, ?_⟩
  intro n H t p r _ _ hsmall _ y hy hK
  exfalso
  have hr : 0 < r := hsmall.1
  have hAr : A * r ≤ r := by nlinarith
  have hy' := riemannianBallOf_mono _ p hAr hy
  have habs := hasSmallParabolicCurvature_scalar_abs_le_C11S hsmall hy'
  have hinv : 0 < (r ^ 2)⁻¹ := inv_pos.mpr (pow_pos hr 2)
  have hle := (le_abs_self _).trans habs
  linarith

theorem largerBallCanonical_of_large_P6A {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {ε C1 C2 : ℝ}
    (hb : LargerBallCanonicalLargeSupply_P6A F δ α ε C1 C2) :
    LargerBallCanonicalSupply_P6A F δ α ε C1 C2 := by
  intro A _
  rcases le_or_gt A 1 with hA1 | hA1
  · exact largerBallCanonicalAt_of_le_one_P6A F δ α ε C1 C2 hA1
  · exact hb A hA1

theorem largerBallCanonicalLateAt_of_le_one_P6A {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (ε C1 C2 : ℝ) {A : ℝ}
    (hA1 : A ≤ 1) : LargerBallCanonicalLateAt_P6A F ε C1 C2 A := by
  refine ⟨4, 1, by norm_num, one_pos, ?_⟩
  intro n H t p r _ _ hsmall _ y hy hK
  exfalso
  have hr : 0 < r := hsmall.1
  have hAr : A * r ≤ r := by nlinarith
  have hy' := riemannianBallOf_mono _ p hAr hy
  have habs := hasSmallParabolicCurvature_scalar_abs_le_C11S hsmall hy'
  have hinv : 0 < (r ^ 2)⁻¹ := inv_pos.mpr (pow_pos hr 2)
  have hle := (le_abs_self _).trans habs
  linarith

theorem largerBallCanonicalLate_of_large_P6A {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ε C1 C2 : ℝ}
    (hb : LargerBallCanonicalLateLargeSupply_P6A F ε C1 C2) :
    LargerBallCanonicalLateSupply_P6A F ε C1 C2 := by
  intro A _
  rcases le_or_gt A 1 with hA1 | hA1
  · exact largerBallCanonicalLateAt_of_le_one_P6A F ε C1 C2 hA1
  · exact hb A hA1

theorem p6Supply_of_large_P6A {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {ε C1 C2 : ℝ}
    (hb : LargerBallCanonicalLateLargeSupply_P6A F ε C1 C2)
    (hc : LargerBallScalarLargeSupply_C11S F δ α) : P6Supply_P6A F δ α ε C1 C2 :=
  ⟨largerBallCanonicalLate_of_large_P6A hb, hc⟩

theorem accuracy_on_late_half_P6A {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ}
    (hacc : LargerBallAccuracySupply_C11S δ α) {A t : ℝ} (hA : 0 < A) (ht : A ≤ t) :
    ∀ s ∈ Icc (t / 2) t, δ s < α A s := by
  obtain ⟨_, hanti_time, hanti_radius, hdiag⟩ := hacc
  intro s hs
  have htpos : 0 < t := hA.trans_le ht
  have hspos : 0 < s := lt_of_lt_of_le (by linarith : 0 < t / 2) hs.1
  have hAs : A ≤ 2 * s := by linarith [hs.1]
  have h2s : 0 < 2 * s := by linarith
  have hrad := hanti_radius (2 * s) h2s.le
    (show A ∈ Ioi 0 from hA) (show 2 * s ∈ Ioi 0 from h2s) hAs
  have htime := hanti_time A hA
    (show s ∈ Ici 0 from hspos.le) (show 2 * s ∈ Ici 0 from h2s.le)
    (by linarith : s ≤ 2 * s)
  exact (hdiag s hspos).trans_le (hrad.trans htime)

theorem largerBallAccuracySupply_of_profile_P6A {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) :
    LargerBallAccuracySupply_C11S δ Hp.largerBallAccuracy :=
  ⟨Hp.largerBallAccuracy_pos, Hp.largerBallAccuracy_antitone_time,
    Hp.largerBallAccuracy_antitone_radius, Hp.diagonal_smallness⟩

theorem largerBallCanonicalLateAt_of_envelope_P6A {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {ε C1 C2 A : ℝ}
    (hacc : LargerBallAccuracySupply_C11S δ α) (hA : 0 < A)
    (hb : LargerBallCanonicalAt_P6A F δ α ε C1 C2 A) :
    LargerBallCanonicalLateAt_P6A F ε C1 C2 A := by
  obtain ⟨K₁, hK₁, hK⟩ := hb
  refine ⟨K₁, A, hK₁, hA, ?_⟩
  intro n H t p r hT hr hsmall hvol y hy hR
  exact hK n t p r hr (accuracy_on_late_half_P6A hacc hA hT) hsmall hvol y hy hR

theorem largerBallScalarControl_of_P6_P6A {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {ε C1 C2 : ℝ}
    (h : P6Supply_P6A F δ α ε C1 C2) : ∀ A, 0 < A → LargerBallScalarAt_C11S F δ α A :=
  largerBallScalar_of_large_C11S h.2

theorem largerBallScalarLarge_of_profile_P6A {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) :
    LargerBallScalarLargeSupply_C11S F δ Hp.largerBallAccuracy :=
  fun A hA => Hp.larger_ball_scalar_control A (zero_lt_one.trans hA)

end DifferentialGeometry.RicciFlow.LongTime
