import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Derivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DerivativeW1
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileCapJets
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileScalar
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.InteriorScaleMain
import DifferentialGeometry.Geometry.Neck.PinchingDatum
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian Set
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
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
      ENNReal.ofReal (w * ρ ^ 3) ≤ ballVolume s.metric p ρ →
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
      ENNReal.ofReal (w * ρ ^ 3) ≤ ballVolume s.metric p ρ →
      ∀ k : ℕ, ∀ q ∈ riemannianBallOf s.metric p ρ,
        curvatureDerivativeNorm s.metric k q ≤ A k * (ρ ^ (k + 2))⁻¹

theorem hW1_of_enhanced (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ) (δ : ℝ → ℝ)
    (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hP1 : hasLinkedCanonicalWindows Hp) (Ctime : ℝ≥0) (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime) (hP3 : hasAllOrderCanonicalCollarWitnesses Hp) (hP4 : hasExplicitConeToleranceBound Hp)
    (hW3 : MacroWholeBall Hp)
    (hMicro : hasUniformScalarTimeDerivativeBound Hp Ctime → (∀ κ : ℝ, 0 < κ → ∀ (Cgrad : ℝ≥0) (phi : ℝ → ℝ),
        Perelman.AdmissiblePinchingFunction phi → scalarBoundAtDistance Hp κ Ctime Cgrad phi) →
      (∀ N : ℕ, capWindowJets Hp N) → MicroWholeBall Hp) :
    ∃ (b T : ℝ → ℝ) (A : ℝ → ℕ → ℝ), (∀ w : ℝ, 0 < w → 0 < b w) ∧
      ∀ w : ℝ, 0 < w → ∀ s : RegularSlice F.observation,
        T w ≤ s.time → ∀ (p : s.stage.Carrier) (ρ : ℝ), 0 < ρ →
        ρ ≤ b w * Real.sqrt s.time →
        (∃ z ∈ connectedComponent p, ¬ SectionalBoundedBelowAt s.metric z 0) →
        (∀ q ∈ riemannianBallOf s.metric p ρ,
          SectionalBoundedBelowAt s.metric q (-(ρ ^ 2)⁻¹)) →
        ENNReal.ofReal (w * ρ ^ 3) ≤ ballVolume s.metric p ρ →
        ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf s.metric p ρ,
          curvatureDerivativeNorm s.metric k q ≤ A w k * (ρ ^ (k + 2))⁻¹ := by
  classical
  have hW4 : ∀ κ : ℝ, 0 < κ → ∀ (Cgrad : ℝ≥0) (phi : ℝ → ℝ),
      Perelman.AdmissiblePinchingFunction phi → scalarBoundAtDistance Hp κ Ctime Cgrad phi :=
    fun κ hκ Cgrad _ hphi => scalar_bound_at_distance_of_explicit_cone_tolerance Hp hP4 κ hκ Ctime Cgrad hphi
  have hW5 : ∀ N : ℕ, capWindowJets Hp N := fun N => late_cap_window_jets Hp hdec hP1 hP3 N
  have hmicro := hMicro hP2 hW4 hW5
  have key : ∀ w : ℝ, 0 < w → ∃ (b T : ℝ) (A : ℕ → ℝ), 0 < b ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (p : s.stage.Carrier) (ρ : ℝ), 0 < ρ → ρ ≤ b * Real.sqrt s.time →
        (∃ z ∈ connectedComponent p, ¬ SectionalBoundedBelowAt s.metric z 0) →
        (∀ q ∈ riemannianBallOf s.metric p ρ,
          SectionalBoundedBelowAt s.metric q (-(ρ ^ 2)⁻¹)) →
        ENNReal.ofReal (w * ρ ^ 3) ≤ ballVolume s.metric p ρ →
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
    (hK : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ)
    (hadm : hasAnalyticAdmissibility F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (hnonempty : ∀ j : ℕ, Nonempty (slices j).stage.Carrier)
    (L : LateCutFamily F K slices)
    (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hP1 : hasLinkedCanonicalWindows Hp) (Ctime : ℝ≥0) (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime) (hP3 : hasAllOrderCanonicalCollarWitnesses Hp) (hP4 : hasExplicitConeToleranceBound Hp)
    (hW3 : MacroWholeBall Hp)
    (hMicro : hasUniformScalarTimeDerivativeBound Hp Ctime → (∀ κ : ℝ, 0 < κ → ∀ (Cgrad : ℝ≥0) (phi : ℝ → ℝ),
        Perelman.AdmissiblePinchingFunction phi → scalarBoundAtDistance Hp κ Ctime Cgrad phi) →
      (∀ N : ℕ, capWindowJets Hp N) → MicroWholeBall Hp)
    (hT1 : ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, ∀ j, N ≤ j → ∀ C i, L.thin j C i →
      ∀ p : ((L.decomposition j C).component i).Carrier,
        distanceToBoundary ((L.decomposition j C).component i) (L.metric j C i) p ≤
          ENNReal.ofReal 10 →
      ∀ r : ℝ, 0 < r → ENNReal.ofReal r < curvatureRadius (L.metric j C i) p →
      ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf (L.metric j C i) p r,
        curvatureDerivativeNorm (L.metric j C i) k q ≤ A * (r ^ (k + 2))⁻¹)
    (hT3 : ∀ w : ℝ, 0 < w → w < euclideanThreeUnitBallVolume → ∀ b : ℝ, 0 < b →
      ∃ N : ℕ, ∀ j, N ≤ j → ∀ c i, L.thin j c i →
        ∀ p : ((L.decomposition j c).component i).Carrier,
          ENNReal.ofReal 10 <
            distanceToBoundary ((L.decomposition j c).component i) (L.metric j c i) p →
          ∀ r : ℝ, 0 < r → ENNReal.ofReal r < curvatureRadius (L.metric j c i) p →
            ENNReal.ofReal (w * r ^ 3) ≤ ballVolume (L.metric j c i) p r → r < b)
    (hG2 : CollarNegativePlane.{u} K) :
    L.hasEventualDerivativeBounds := by
  obtain ⟨b, T, A, hb, hphys⟩ :=
    hW1_of_enhanced F K δ Hp hdec hP1 Ctime hP2 hP3 hP4 hW3 hMicro
  exact hasEventualDerivativeBounds_of_thinEstimates F K hK δ hadm hdec slices htimes hnonempty L
    hT1 (LateCutFamily.normalized_interior_scale L hG2) hT3
    (exists_normalized_bound_of_physical F K b T A hb hphys)

end DifferentialGeometry.RicciFlow.LongTime
