module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionShiWholeBall
public import DifferentialGeometry.Geometry.Comparison.SectionalLowerBoundScaling
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormScaling
public import DifferentialGeometry.Geometry.Measure.BallComparison
public import DifferentialGeometry.Geometry.Measure.RiemannianBallVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularSlice.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Derivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileCapJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileScalar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.InteriorScaleMain

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime.RegularSlice

universe u

theorem curvatureDerivativeNorm_normalizedMetric_le_of_physical_whole_ball
    {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {O : ObservationTower P g}
    (s : RegularSlice O) (K : ℕ) (w b : ℝ) (A : ℕ → ℝ)
    (hphysical : ∀ (p : s.stage.Carrier) (ρ : ℝ), 0 < ρ →
      ρ ≤ b * Real.sqrt s.time →
      (∃ z ∈ connectedComponent p, ¬ SectionalBoundedBelowAt s.metric z 0) →
      (∀ q ∈ riemannianBallOf s.metric p ρ,
        SectionalBoundedBelowAt s.metric q (-(ρ ^ 2)⁻¹)) →
      ENNReal.ofReal (w * ρ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.metric p ρ →
      ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf s.metric p ρ,
        curvatureDerivativeNorm s.metric k q ≤ A k * (ρ ^ (k + 2))⁻¹) :
    ∀ (p : s.stage.Carrier) (r : ℝ), 0 < r → r ≤ b →
      (∃ z ∈ connectedComponent p,
        ¬ SectionalBoundedBelowAt s.normalizedMetric z 0) →
      (∀ q ∈ riemannianBallOf s.normalizedMetric p r,
        SectionalBoundedBelowAt s.normalizedMetric q (-(r ^ 2)⁻¹)) →
      ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.normalizedMetric p r →
      ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf s.normalizedMetric p r,
        curvatureDerivativeNorm s.normalizedMetric k q ≤ A k * (r ^ (k + 2))⁻¹ := by
  intro p r hr hrb hnegative hsectional hvolume
  let ρ := Real.sqrt s.time * r
  have ht : 0 < Real.sqrt s.time := Real.sqrt_pos.mpr s.positive
  have hρ : 0 < ρ := mul_pos ht hr
  have hρb : ρ ≤ b * Real.sqrt s.time := by
    simpa only [ρ, mul_comm b] using mul_le_mul_of_nonneg_left hrb ht.le
  have hundo : scaleMetric s.time s.positive s.normalizedMetric = s.metric := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v z
    simp only [normalizedMetric, scaleMetric_inner, ← mul_assoc,
      mul_inv_cancel₀ s.positive.ne', one_mul]
  have hball : riemannianBallOf s.normalizedMetric p r =
      riemannianBallOf s.metric p ρ := by
    simpa only [hundo] using
      (riemannianBallOf_scaleMetric s.time s.positive s.normalizedMetric p r).symm
  have hnegativePhysical : ∃ z ∈ connectedComponent p,
      ¬ SectionalBoundedBelowAt s.metric z 0 := by
    obtain ⟨z, hzp, hz⟩ := hnegative
    refine ⟨z, hzp, ?_⟩
    intro hnonnegative
    apply hz
    simpa only [normalizedMetric, zero_div] using hnonnegative.scaleMetric
      s.time⁻¹ (inv_pos.mpr s.positive)
  have hsectionalPhysical : ∀ q ∈ riemannianBallOf s.metric p ρ,
      SectionalBoundedBelowAt s.metric q (-(ρ ^ 2)⁻¹) := by
    intro q hq
    have hqnormalized : q ∈ riemannianBallOf s.normalizedMetric p r := by
      rwa [hball]
    have hscaled := (hsectional q hqnormalized).scaleMetric
      s.time s.positive
    have hcoefficient : -(r ^ 2)⁻¹ / s.time = -(ρ ^ 2)⁻¹ := by
      dsimp [ρ]
      rw [mul_pow, Real.sq_sqrt s.positive.le]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    simpa only [hundo, hcoefficient] using hscaled
  have hweight (a : ℝ) (ha : 0 ≤ a) :
      ENNReal.ofReal (w * a ^ 3) = ENNReal.ofReal w * ENNReal.ofReal a ^ 3 := by
    rw [mul_comm w, ENNReal.ofReal_mul (pow_nonneg ha 3),
      ENNReal.ofReal_pow ha, mul_comm]
  have hvolumeScaling :
      ENNReal.ofReal w * ENNReal.ofReal ρ ^ 3 ≤
        DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric s.time s.positive s.normalizedMetric) p ρ ↔
      ENNReal.ofReal w * ENNReal.ofReal r ^ 3 ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.normalizedMetric p r := by
    simpa [ρ, DifferentialGeometry.Geometry.Measure.ballVolume, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace] using
      Geometry.Measure.riemannianVolumeMeasure_ball_ge_scaleMetric_iff
        s.normalizedMetric s.time s.positive p r (ENNReal.ofReal w)
  have hvolumePhysical : ENNReal.ofReal (w * ρ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.metric p ρ := by
    rw [hweight ρ hρ.le]
    have hscaled := hvolumeScaling.mpr (by rwa [← hweight r hr.le])
    rwa [hundo] at hscaled
  have hbound := hphysical p ρ hρ hρb hnegativePhysical hsectionalPhysical hvolumePhysical
  intro k hk q hq
  have hqphysical : q ∈ riemannianBallOf s.metric p ρ := by
    rwa [← hball]
  have hnorm : curvatureDerivativeNorm s.normalizedMetric k q =
      (Real.sqrt s.time) ^ (k + 2) * curvatureDerivativeNorm s.metric k q :=
    curvatureDerivativeNorm_scaleMetric_inv s.metric s.time s.positive k q
  rw [hnorm]
  calc
    (Real.sqrt s.time) ^ (k + 2) * curvatureDerivativeNorm s.metric k q ≤
        (Real.sqrt s.time) ^ (k + 2) * (A k * (ρ ^ (k + 2))⁻¹) :=
      mul_le_mul_of_nonneg_left (hbound k hk q hqphysical) (pow_nonneg ht.le _)
    _ = A k * (r ^ (k + 2))⁻¹ := by
      dsimp [ρ]
      rw [mul_pow, mul_inv_rev]
      calc
        (Real.sqrt s.time) ^ (k + 2) *
            (A k * ((r ^ (k + 2))⁻¹ * ((Real.sqrt s.time) ^ (k + 2))⁻¹)) =
            (A k * (r ^ (k + 2))⁻¹) *
              ((Real.sqrt s.time) ^ (k + 2) * ((Real.sqrt s.time) ^ (k + 2))⁻¹) := by ring
        _ = A k * (r ^ (k + 2))⁻¹ := by
          rw [mul_inv_cancel₀ (pow_ne_zero _ ht.ne'), mul_one]

end DifferentialGeometry.RicciFlow.LongTime.RegularSlice

end
end

section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_uniform_normalized_derivative_bound_of_physical {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ)
    (b T : ℝ → ℝ) (A : ℝ → ℕ → ℝ)
    (hphysical : ∀ w : ℝ, 0 < w → ∀ s : RegularSlice F.observation,
      T w ≤ s.time → ∀ (p : s.stage.Carrier) (ρ : ℝ), 0 < ρ →
      ρ ≤ b w * Real.sqrt s.time →
      (∃ z ∈ connectedComponent p, ¬ SectionalBoundedBelowAt s.metric z 0) →
      (∀ q ∈ riemannianBallOf s.metric p ρ,
        SectionalBoundedBelowAt s.metric q (-(ρ ^ 2)⁻¹)) →
      ENNReal.ofReal (w * ρ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.metric p ρ →
      ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf s.metric p ρ,
        curvatureDerivativeNorm s.metric k q ≤ A w k * (ρ ^ (k + 2))⁻¹) :
    ∃ C : ℝ → ℝ, (∀ w, 0 < C w) ∧
      ∀ w : ℝ, 0 < w → ∀ s : RegularSlice F.observation, T w ≤ s.time →
      ∀ (p : s.stage.Carrier) (r : ℝ), 0 < r → r ≤ b w →
        (∃ z ∈ connectedComponent p,
          ¬ SectionalBoundedBelowAt s.normalizedMetric z 0) →
        (∀ q ∈ riemannianBallOf s.normalizedMetric p r,
          SectionalBoundedBelowAt s.normalizedMetric q (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.normalizedMetric p r →
        ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf s.normalizedMetric p r,
          curvatureDerivativeNorm s.normalizedMetric k q ≤ C w * (r ^ (k + 2))⁻¹ := by
  classical
  let C : ℝ → ℝ := fun w => max 1 ((Finset.range (K + 1)).sup' (by simp) (A w))
  have hC : ∀ w, 0 < C w :=
    fun w => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro w hw s hs p r hr hrb hnegative hsectional hvolume k hk q hq
  have hbound := s.curvatureDerivativeNorm_normalizedMetric_le_of_physical_whole_ball
    K w (b w) (A w) (hphysical w hw s hs) p r hr hrb hnegative hsectional hvolume
    k hk q hq
  have hAC : A w k ≤ C w :=
    (Finset.le_sup' (A w) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
      (le_max_right _ _)
  exact hbound.trans (mul_le_mul_of_nonneg_right hAC (inv_nonneg.mpr (pow_nonneg hr.le _)))

end DifferentialGeometry.RicciFlow.LongTime

end
end

section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_normalized_bound_of_physical {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ)
    (b T : ℝ → ℝ) (A : ℝ → ℕ → ℝ)
    (hb : ∀ w : ℝ, 0 < w → 0 < b w)
    (hphysical : ∀ w : ℝ, 0 < w → ∀ s : RegularSlice F.observation,
      T w ≤ s.time → ∀ (p : s.stage.Carrier) (ρ : ℝ), 0 < ρ →
      ρ ≤ b w * Real.sqrt s.time →
      (∃ z ∈ connectedComponent p, ¬ SectionalBoundedBelowAt s.metric z 0) →
      (∀ q ∈ riemannianBallOf s.metric p ρ,
        SectionalBoundedBelowAt s.metric q (-(ρ ^ 2)⁻¹)) →
      ENNReal.ofReal (w * ρ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.metric p ρ →
      ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf s.metric p ρ,
        curvatureDerivativeNorm s.metric k q ≤ A w k * (ρ ^ (k + 2))⁻¹) :
    ∃ (b' T' C : ℝ → ℝ), (∀ w : ℝ, 0 < w → 0 < b' w) ∧ (∀ w, 0 < C w) ∧
      ∀ w : ℝ, 0 < w → ∀ s : RegularSlice F.observation, T' w ≤ s.time →
      ∀ (p : s.stage.Carrier) (r : ℝ), 0 < r → r ≤ b' w →
        (∃ z ∈ connectedComponent p,
          ¬ SectionalBoundedBelowAt s.normalizedMetric z 0) →
        (∀ q ∈ riemannianBallOf s.normalizedMetric p r,
          SectionalBoundedBelowAt s.normalizedMetric q (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.normalizedMetric p r →
        ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf s.normalizedMetric p r,
          curvatureDerivativeNorm s.normalizedMetric k q ≤ C w * (r ^ (k + 2))⁻¹ := by
  obtain ⟨C, hC, h⟩ := exists_uniform_normalized_derivative_bound_of_physical F K b T A hphysical
  exact ⟨b, T, C, hb, hC, h⟩

end DifferentialGeometry.RicciFlow.LongTime

end
end

section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison Set
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

def MacroWholeBall (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) : Prop :=
  ∀ w : ℝ, 0 < w → ∃ (Λ b T : ℝ) (A : ℕ → ℝ), 1 ≤ Λ ∧ 0 < b ∧
    ∀ s : RegularSlice F.observation, T ≤ s.time →
    ∀ (p : s.stage.Carrier) (ρ : ℝ), 0 < ρ → ρ ≤ b * Real.sqrt s.time →
      (∀ n (i : Fin (F.tower.history n).eventCount),
        (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
        ∀ h, Λ * (Hp.records n i).nominalRadius h ≤ ρ) →
      (∃ z ∈ connectedComponent p, ¬ SectionalBoundedBelowAt s.metric z 0) →
      (∀ q ∈ riemannianBallOf s.metric p ρ,
        SectionalBoundedBelowAt s.metric q (-(ρ ^ 2)⁻¹)) →
      ENNReal.ofReal (w * ρ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.metric p ρ →
      ∀ k : ℕ, ∀ q ∈ riemannianBallOf s.metric p ρ,
        curvatureDerivativeNorm s.metric k q ≤ A k * (ρ ^ (k + 2))⁻¹

def MicroWholeBall (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) : Prop :=
  ∀ w : ℝ, 0 < w → ∀ Λ : ℝ, 1 ≤ Λ → ∃ (b T : ℝ) (A : ℕ → ℝ), 0 < b ∧
    ∀ s : RegularSlice F.observation, T ≤ s.time →
    ∀ (p : s.stage.Carrier) (ρ : ℝ), 0 < ρ → ρ ≤ b * Real.sqrt s.time →
      (∃ n, ∃ i : Fin (F.tower.history n).eventCount, ∃ h,
        (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time ∧
        ρ < Λ * (Hp.records n i).nominalRadius h) →
      (∃ z ∈ connectedComponent p, ¬ SectionalBoundedBelowAt s.metric z 0) →
      (∀ q ∈ riemannianBallOf s.metric p ρ,
        SectionalBoundedBelowAt s.metric q (-(ρ ^ 2)⁻¹)) →
      ENNReal.ofReal (w * ρ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.metric p ρ →
      ∀ k : ℕ, ∀ q ∈ riemannianBallOf s.metric p ρ,
        curvatureDerivativeNorm s.metric k q ≤ A k * (ρ ^ (k + 2))⁻¹

theorem hW1_of_enhanced (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ) (δ : ℝ → ℝ)
    (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hP1 : hasLinkedCanonicalWindows Hp) (Ctime : ℝ≥0) (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime) (hP3 : hasAllOrderCanonicalCollarWitnesses Hp) (hP4 : hasExplicitConeToleranceBound Hp)
    (hW3 : MacroWholeBall Hp)
    (hMicro : hasUniformScalarTimeDerivativeBound Hp Ctime → (∀ κ : ℝ, 0 < κ → ∀ (Cgrad : ℝ≥0) (phi : ℝ → ℝ),
        DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi → scalarBoundAtDistance Hp κ Ctime Cgrad phi) →
      (∀ N : ℕ, capWindowJets Hp N) → MicroWholeBall Hp) :
    ∃ (b T : ℝ → ℝ) (A : ℝ → ℕ → ℝ), (∀ w : ℝ, 0 < w → 0 < b w) ∧
      ∀ w : ℝ, 0 < w → ∀ s : RegularSlice F.observation,
        T w ≤ s.time → ∀ (p : s.stage.Carrier) (ρ : ℝ), 0 < ρ →
        ρ ≤ b w * Real.sqrt s.time →
        (∃ z ∈ connectedComponent p, ¬ SectionalBoundedBelowAt s.metric z 0) →
        (∀ q ∈ riemannianBallOf s.metric p ρ,
          SectionalBoundedBelowAt s.metric q (-(ρ ^ 2)⁻¹)) →
        ENNReal.ofReal (w * ρ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.metric p ρ →
        ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf s.metric p ρ,
          curvatureDerivativeNorm s.metric k q ≤ A w k * (ρ ^ (k + 2))⁻¹ := by
  classical
  have hW4 : ∀ κ : ℝ, 0 < κ → ∀ (Cgrad : ℝ≥0) (phi : ℝ → ℝ),
      DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi → scalarBoundAtDistance Hp κ Ctime Cgrad phi :=
    fun κ hκ Cgrad _ hphi => scalar_bound_at_distance_of_explicit_cone_tolerance Hp hP4 κ hκ Ctime Cgrad hphi
  have hW5 : ∀ N : ℕ, capWindowJets Hp N := fun N => late_cap_window_jets Hp hdec hP1 hP3 N
  have hmicro := hMicro hP2 hW4 hW5
  have key : ∀ w : ℝ, 0 < w → ∃ (b T : ℝ) (A : ℕ → ℝ), 0 < b ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (p : s.stage.Carrier) (ρ : ℝ), 0 < ρ → ρ ≤ b * Real.sqrt s.time →
        (∃ z ∈ connectedComponent p, ¬ SectionalBoundedBelowAt s.metric z 0) →
        (∀ q ∈ riemannianBallOf s.metric p ρ,
          SectionalBoundedBelowAt s.metric q (-(ρ ^ 2)⁻¹)) →
        ENNReal.ofReal (w * ρ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.metric p ρ →
        ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf s.metric p ρ,
          curvatureDerivativeNorm s.metric k q ≤ A k * (ρ ^ (k + 2))⁻¹ := by
    intro w hw
    obtain ⟨Λ, b₁, T₁, A₁, hΛ, hb₁, h₁⟩ := hW3 w hw
    obtain ⟨b₂, T₂, A₂, hb₂, h₂⟩ := hmicro w hw Λ hΛ
    refine ⟨min b₁ b₂, max T₁ T₂, fun k => max (A₁ k) (A₂ k), lt_min hb₁ hb₂, ?_⟩
    intro s hs p ρ hρ hρb hneg hsec hvol k _ q hq
    have hpos : (0 : ℝ) ≤ (ρ ^ (k + 2))⁻¹ := inv_nonneg.mpr (pow_nonneg hρ.le _)
    have hsq := Real.sqrt_nonneg s.time
    by_cases hmac : ∀ n (i : Fin (F.tower.history n).eventCount),
        (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
        ∀ h, Λ * (Hp.records n i).nominalRadius h ≤ ρ
    · exact (h₁ s ((le_max_left _ _).trans hs) p ρ hρ
        (hρb.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hsq)) hmac hneg hsec hvol
        k q hq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos)
    · push Not at hmac
      obtain ⟨n, i, hi, h, hlt⟩ := hmac
      exact (h₂ s ((le_max_right _ _).trans hs) p ρ hρ
        (hρb.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hsq)) ⟨n, i, h, hi, hlt⟩
        hneg hsec hvol k q hq).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos)
  choose! b T A hb hbound using key
  exact ⟨b, T, A, hb, hbound⟩

theorem hasEventualDerivativeBounds_of_enhancedProfile (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ)
    (δ : ℝ → ℝ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (L : LateCutFamily F K slices)
    (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hP1 : hasLinkedCanonicalWindows Hp) (Ctime : ℝ≥0) (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime) (hP3 : hasAllOrderCanonicalCollarWitnesses Hp) (hP4 : hasExplicitConeToleranceBound Hp)
    (hW3 : MacroWholeBall Hp)
    (hMicro : hasUniformScalarTimeDerivativeBound Hp Ctime → (∀ κ : ℝ, 0 < κ → ∀ (Cgrad : ℝ≥0) (phi : ℝ → ℝ),
        DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi → scalarBoundAtDistance Hp κ Ctime Cgrad phi) →
      (∀ N : ℕ, capWindowJets Hp N) → MicroWholeBall Hp)
    (hT1 : ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, ∀ j, N ≤ j → ∀ C i, L.thin j C i →
      ∀ p : ((L.decomposition j C).component i).Carrier,
        distanceToBoundary ((L.decomposition j C).component i) (L.metric j C i) p ≤
          ENNReal.ofReal 10 →
      ∀ r : ℝ, 0 < r → ENNReal.ofReal r < CurvatureRadius.curvatureRadius (L.metric j C i) p →
      ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf (L.metric j C i) p r,
        curvatureDerivativeNorm (L.metric j C i) k q ≤ A * (r ^ (k + 2))⁻¹)
    (hT3 : ∀ w : ℝ, 0 < w → w < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume → ∀ b : ℝ, 0 < b →
      ∃ N : ℕ, ∀ j, N ≤ j → ∀ c i, L.thin j c i →
        ∀ p : ((L.decomposition j c).component i).Carrier,
          ENNReal.ofReal 10 <
            distanceToBoundary ((L.decomposition j c).component i) (L.metric j c i) p →
          ∀ r : ℝ, 0 < r → ENNReal.ofReal r < CurvatureRadius.curvatureRadius (L.metric j c i) p →
            ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (L.metric j c i) p r → r < b)
    (hG2 : CollarNegativePlane.{u} K) :
    L.hasEventualDerivativeBounds := by
  obtain ⟨b, T, A, hb, hphys⟩ :=
    hW1_of_enhanced F K δ Hp hdec hP1 Ctime hP2 hP3 hP4 hW3 hMicro
  exact hasEventualDerivativeBounds_of_thinEstimates F K slices htimes L
    hT1 (LateCutFamily.normalized_interior_scale L hG2) hT3
    (exists_normalized_bound_of_physical F K b T A hb hphys)

end DifferentialGeometry.RicciFlow.LongTime

end
end

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison Set
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

def sliceTop (s : DifferentialGeometry.RicciFlow.LongTime.RegularSlice F.observation) : Icc (0 : ℝ) s.history.horizon :=
  ⟨s.time, s.positive.le, le_rfl⟩

theorem wholeBall_of_traced (s : DifferentialGeometry.RicciFlow.LongTime.RegularSlice F.observation)
    (j : Fin (s.history.eventCount + 1)) (hj : s.history.activeStage (sliceTop s) = j)
    (p : (s.history.stage j).Carrier) {τ r C : ℝ} (hτ : 0 < τ) (hr : 0 < r) (hC : 0 < C)
    (htr : ∀ p' : (s.history.stageAt (sliceTop s)).Carrier, HEq p' p →
      s.history.isTracedRegion (sliceTop s) p' (2 * r) (τ * r ^ 2) (C / r ^ 2)) (m : ℕ) :
    ∀ q ∈ riemannianBallOf (s.history.stageMetric j s.time) p r,
      curvatureDerivativeNorm (s.history.stageMetric j s.time) m q ≤
        (shiLocalUniformBound 3 m (C * τ / 2)
            (Real.sqrt C / (8 * Real.exp ((3 : ℝ) ^ 2 * (C * τ / 2)))) *
          C / Real.sqrt (τ / 2) ^ m) * (r ^ (m + 2))⁻¹ := by
  subst hj
  have h := EventData.ObservedHistory.curvatureDerivativeNorm_le_whole_ball_of_isTracedRegion s.history
    (sliceTop s) p hτ hr hC (htr p HEq.rfl) m
  intro q hq
  have := h q hq
  rw [div_eq_mul_inv] at this
  exact this

theorem macroWholeBall_of_bufferedTrace (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hW2 : ∀ w : ℝ, 0 < w → ∃ T Λ b τ C : ℝ, 0 < T ∧ 1 ≤ Λ ∧ 0 < b ∧ 0 < τ ∧ 0 < C ∧
      τ * b ^ 2 < 1 / 2 ∧
      ∀ s : DifferentialGeometry.RicciFlow.LongTime.RegularSlice F.observation, T ≤ s.time →
      ∀ (p : (s.history.stageAt (sliceTop s)).Carrier) (r : ℝ), 0 < r →
        r ≤ b * Real.sqrt s.time →
        (∀ q ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage (sliceTop s))
            s.time) p r,
          SectionalBoundedBelowAt (s.history.stageMetric (s.history.activeStage (sliceTop s))
            s.time) q (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (s.history.stageMetric
          (s.history.activeStage (sliceTop s)) s.time) p r →
        (∀ n (i : Fin (F.tower.history n).eventCount),
          (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
          ∀ h, Λ * (Hp.records n i).nominalRadius h ≤ r) →
        s.history.isTracedRegion (sliceTop s) p (2 * r) (τ * r ^ 2) (C / r ^ 2)) :
    MacroWholeBall Hp := by
  intro w hw
  obtain ⟨T, Λ, b, τ, C, hT, hΛ, hb, hτ, hC, -, hW⟩ := hW2 w hw
  refine ⟨Λ, b, T, fun k => shiLocalUniformBound 3 k (C * τ / 2)
    (Real.sqrt C / (8 * Real.exp ((3 : ℝ) ^ 2 * (C * τ / 2)))) * C / Real.sqrt (τ / 2) ^ k,
    hΛ, hb, ?_⟩
  intro s hs p ρ hρ hρb hrec _ hsec hvol k
  have hgen : ∀ (j : Fin (s.history.eventCount + 1))
      (hj : s.history.activeStage (sliceTop s) = j) (p : (s.history.stage j).Carrier),
      (∀ q ∈ riemannianBallOf (s.history.stageMetric j s.time) p ρ,
        SectionalBoundedBelowAt (s.history.stageMetric j s.time) q (-(ρ ^ 2)⁻¹)) →
      ENNReal.ofReal (w * ρ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (s.history.stageMetric j s.time) p ρ →
      ∀ q ∈ riemannianBallOf (s.history.stageMetric j s.time) p ρ,
        curvatureDerivativeNorm (s.history.stageMetric j s.time) k q ≤
          (shiLocalUniformBound 3 k (C * τ / 2)
            (Real.sqrt C / (8 * Real.exp ((3 : ℝ) ^ 2 * (C * τ / 2)))) * C /
              Real.sqrt (τ / 2) ^ k) * (ρ ^ (k + 2))⁻¹ := by
    intro j hj
    subst hj
    intro p hsec hvol
    have htr := hW s hs p ρ hρ hρb hsec hvol
      hrec
    exact wholeBall_of_traced s _ rfl p hτ hρ hC (fun p' hp' => by cases hp'; exact htr) k
  exact hgen (Fin.last _) s.history.activeStage_at_horizon p hsec hvol

end DifferentialGeometry.RicciFlow.LongTime
