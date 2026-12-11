module

public import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromov
public import DifferentialGeometry.Analysis.Integration.Measure.PolarComparison

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovBoundary

open DifferentialGeometry.Geometry.Curvature

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [ConnectedSpace M] [CompleteSpace M]

theorem localBishopGromov_cross_of_distanceToBoundary
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    (p : M) {K s R : ℝ} (hK : K ≤ 0) (hs : 0 < s) (hsR : s ≤ R)
    (hRic : ∀ q ∈ riemannianBallOf g p R, ∀ v : TangentSpace I q,
      ((((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K) * g.inner q v v) ≤
        ricciTensor g q v v) :
    AsymptoticVolumeRatio.ballVolume g p R * ENNReal.ofReal (Volume.Model.modelVolume K (Module.finrank ℝ E) s) ≤
      ENNReal.ofReal (Volume.Model.modelVolume K (Module.finrank ℝ E) R) * AsymptoticVolumeRatio.ballVolume g p s := by
  have hRic' : BonnetMyers.ricciBoundedBelowOn g
      {q : M | riemannianEDist I p q < ENNReal.ofReal R}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K) := by
    intro q hq v
    exact hRic q (by
      simpa only [riemannianBallOf, mem_ofPred_eq,
        riemannianEDistOf_eq_riemannianEDist g hEnorm] using hq) v
  have hcross := localBishopGromov_cross (I := I) g hEnorm p K
    ⟨ENNReal.ofReal R, ENNReal.ofReal_pos.mpr (hs.trans_le hsR)⟩ hRic' hs hsR
    (by
      rw [bishopGromovRadius_of_nonpos hK])
  simpa only [AsymptoticVolumeRatio.ballVolume] using hcross

end DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovBoundary

section ConvexBoundaryPolarComparisonMerge

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovBoundary

theorem volume_ratio {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ) (J : Θ → ℝ → ℝ)
    (A : Θ → Set ℝ) (m : ℝ → ℝ) {L : ℝ} (vol : ℝ → ℝ≥0∞) (hJ : ∀ θ t, 0 ≤ J θ t)
    (hm : ∀ t ∈ Ioo 0 L, 0 < m t) (hdown : ∀ θ a b, 0 < a → a ≤ b → b ∈ A θ → a ∈ A θ)
    (hratio : ∀ θ, AntitoneOn (fun t => J θ t / m t) (A θ ∩ Ioo 0 L))
    (hmeas : ∀ θ, Measurable ((A θ).indicator (J θ))) (hmmeas : Measurable m)
    (hmint : ∀ t ∈ Ioo 0 L, IntegrableOn m (Ioc 0 t))
    (hpolar : ∀ t ∈ Ioo 0 L,
      vol t = ∫⁻ θ, (∫⁻ s in Ioc 0 t, ENNReal.ofReal ((A θ).indicator (J θ) s)) ∂ν)
    (hvolfin : ∀ t ∈ Ioo 0 L, vol t ≠ ⊤) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < L) :
    (vol b).toReal / ∫ s in (0 : ℝ)..b, m s ≤ (vol a).toReal / ∫ s in (0 : ℝ)..a, m s := by
  have haL : a ∈ Ioo 0 L := ⟨ha, hab.trans_lt hb⟩
  have hbL : b ∈ Ioo 0 L := ⟨ha.trans_le hab, hb⟩
  have hV : ∀ t ∈ Ioo 0 L, ∫⁻ s in Ioc 0 t, ENNReal.ofReal (m s) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..t, m s) := by
    intro t ht
    rw [intervalIntegral.integral_of_le ht.1.le, ofReal_integral_eq_lintegral_ofReal (hmint t ht)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (hm s ⟨hs.1, hs.2.trans_lt ht.2⟩).le
  have hVpos : ∀ t ∈ Ioo 0 L, 0 < ∫ s in (0 : ℝ)..t, m s := fun t ht =>
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr (hmint t ht))
      (fun s hs => hm s ⟨hs.1, hs.2.trans ht.2⟩) ht.1
  have h := Analysis.volume_cross_le_of_antitoneOn_density_ratio ν J A m vol hJ hm hdown hratio hmeas hmmeas hmint hpolar ha hab hb
  rw [hV a haL, hV b hbL] at h
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top (hvolfin a haL) ENNReal.ofReal_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hVpos a haL).le,
    ENNReal.toReal_ofReal (hVpos b hbL).le] at h'
  rw [div_le_div_iff₀ (hVpos b hbL) (hVpos a haL)]
  exact h'

theorem modelArea_neg_sq_three_pos (κ : ℝ) {t : ℝ} (ht : 0 < t) : 0 < Volume.Model.modelArea (-(κ ^ 2)) 3 t :=
  Volume.Model.modelArea_pos (by decide) ⟨ht, fun h => absurd h (not_lt.mpr (neg_nonpos.mpr (sq_nonneg κ)))⟩

theorem lintegral_modelArea (κ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ s in Ioc 0 t, ENNReal.ofReal (Volume.Model.modelArea (-(κ ^ 2)) 3 s) =
      ENNReal.ofReal (Volume.Model.modelVolume (-(κ ^ 2)) 3 t) := by
  have hdef : Volume.Model.modelVolume (-(κ ^ 2)) 3 t = ∫ s in (0 : ℝ)..t, Volume.Model.modelArea (-(κ ^ 2)) 3 s := rfl
  rw [hdef, intervalIntegral.integral_of_le ht,
    ofReal_integral_eq_lintegral_ofReal (Volume.Model.modelArea_continuous _ _).integrableOn_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact (modelArea_neg_sq_three_pos κ hs.1).le

theorem antitoneOn_div_modelArea {J : ℝ → ℝ} {S : Set ℝ} (κ : ℝ)
    (hratio : AntitoneOn (fun t => J t / Volume.Model.modelRadius (-(κ ^ 2)) t ^ 2) S) :
    AntitoneOn (fun t => J t / Volume.Model.modelArea (-(κ ^ 2)) 3 t) S := by
  have hc : 0 < (3 : ℝ) * Volume.Model.euclideanUnitBallVolume 3 := by
    have := Volume.Model.euclideanUnitBallVolume_pos 3
    positivity
  have key : ∀ t, J t / Volume.Model.modelArea (-(κ ^ 2)) 3 t =
      J t / Volume.Model.modelRadius (-(κ ^ 2)) t ^ 2 / (3 * Volume.Model.euclideanUnitBallVolume 3) := by
    intro t
    have hA : Volume.Model.modelArea (-(κ ^ 2)) 3 t =
        (3 : ℝ) * Volume.Model.euclideanUnitBallVolume 3 * Volume.Model.modelRadius (-(κ ^ 2)) t ^ 2 := by
      simp [Volume.Model.modelArea]
    rw [hA, div_div, mul_comm (Volume.Model.modelRadius (-(κ ^ 2)) t ^ 2)]
  intro x hx y hy hxy
  simp only [key]
  exact div_le_div_of_nonneg_right (hratio hx hy hxy) hc.le

theorem modelVolume_cross {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    (J : Θ → ℝ → ℝ) (A : Θ → Set ℝ) (κ : ℝ) {L : ℝ} (vol : ℝ → ℝ≥0∞)
    (hJ : ∀ θ t, 0 ≤ J θ t) (hdown : ∀ θ a b, 0 < a → a ≤ b → b ∈ A θ → a ∈ A θ)
    (hratio : ∀ θ, AntitoneOn (fun t => J θ t / Volume.Model.modelRadius (-(κ ^ 2)) t ^ 2) (A θ ∩ Ioo 0 L))
    (hmeas : ∀ θ, Measurable ((A θ).indicator (J θ)))
    (hpolar : ∀ t ∈ Ioo 0 L,
      vol t = ∫⁻ θ, (∫⁻ s in Ioc 0 t, ENNReal.ofReal ((A θ).indicator (J θ) s)) ∂ν)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < L) :
    vol b * ENNReal.ofReal (Volume.Model.modelVolume (-(κ ^ 2)) 3 a) ≤
      vol a * ENNReal.ofReal (Volume.Model.modelVolume (-(κ ^ 2)) 3 b) := by
  have h := Analysis.volume_cross_le_of_antitoneOn_density_ratio ν J A (Volume.Model.modelArea (-(κ ^ 2)) 3) vol hJ
    (fun t ht => modelArea_neg_sq_three_pos κ ht.1) hdown
    (fun θ => antitoneOn_div_modelArea κ (hratio θ)) hmeas
    (Volume.Model.modelArea_continuous _ _).measurable
    (fun _ _ => (Volume.Model.modelArea_continuous _ _).integrableOn_Ioc) hpolar ha hab hb
  rwa [lintegral_modelArea κ ha.le, lintegral_modelArea κ (ha.le.trans hab)] at h

theorem modelVolume_cross_at_right_limit {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    (J : Θ → ℝ → ℝ) (A : Θ → Set ℝ) (κ : ℝ) {L : ℝ} (vol : ℝ → ℝ≥0∞)
    (hJ : ∀ θ t, 0 ≤ J θ t) (hdown : ∀ θ a b, 0 < a → a ≤ b → b ∈ A θ → a ∈ A θ)
    (hratio : ∀ θ, AntitoneOn (fun t => J θ t / Volume.Model.modelRadius (-(κ ^ 2)) t ^ 2) (A θ ∩ Ioo 0 L))
    (hmeas : ∀ θ, Measurable ((A θ).indicator (J θ)))
    (hpolar : ∀ t ∈ Ioo 0 L,
      vol t = ∫⁻ θ, (∫⁻ s in Ioc 0 t, ENNReal.ofReal ((A θ).indicator (J θ) s)) ∂ν)
    (hcont : vol L = ⨆ b ∈ Ioo 0 L, vol b) {a : ℝ} (ha : 0 < a) (haL : a < L) :
    vol L * ENNReal.ofReal (Volume.Model.modelVolume (-(κ ^ 2)) 3 a) ≤
      vol a * ENNReal.ofReal (Volume.Model.modelVolume (-(κ ^ 2)) 3 L) := by
  have h := Analysis.volume_cross_endpoint_le_of_antitoneOn_density_ratio ν J A (Volume.Model.modelArea (-(κ ^ 2)) 3) vol hJ
    (fun t ht => modelArea_neg_sq_three_pos κ ht.1) hdown
    (fun θ => antitoneOn_div_modelArea κ (hratio θ)) hmeas
    (Volume.Model.modelArea_continuous _ _).measurable
    (fun _ _ => (Volume.Model.modelArea_continuous _ _).integrableOn_Ioc) hpolar hcont ha haL
  rwa [lintegral_modelArea κ ha.le, lintegral_modelArea κ (ha.trans haL).le] at h

theorem stopped_model_cross (κ c : ℝ) {L a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < L) :
    (∫⁻ s in Ioc 0 b, ENNReal.ofReal
        ((Ioo 0 c).indicator (fun t => Volume.Model.modelRadius (-(κ ^ 2)) t ^ 2) s)) *
        ENNReal.ofReal (Volume.Model.modelVolume (-(κ ^ 2)) 3 a) ≤
      (∫⁻ s in Ioc 0 a, ENNReal.ofReal
        ((Ioo 0 c).indicator (fun t => Volume.Model.modelRadius (-(κ ^ 2)) t ^ 2) s)) *
        ENNReal.ofReal (Volume.Model.modelVolume (-(κ ^ 2)) 3 b) := by
  have hs : ∀ t, 0 < t → Volume.Model.modelRadius (-(κ ^ 2)) t ≠ 0 := fun t ht =>
    (Volume.Model.modelRadius_pos ⟨ht, fun h => absurd h (not_lt.mpr (neg_nonpos.mpr (sq_nonneg κ)))⟩).ne'
  have hratio : AntitoneOn
      (fun t => (fun t => Volume.Model.modelRadius (-(κ ^ 2)) t ^ 2) t / Volume.Model.modelRadius (-(κ ^ 2)) t ^ 2)
      (Ioo 0 c ∩ Ioo 0 L) := by
    intro x hx y hy _
    simp only
    rw [div_self (pow_ne_zero 2 (hs x hx.2.1)), div_self (pow_ne_zero 2 (hs y hy.2.1))]
  have hmeas : Measurable ((Ioo 0 c).indicator (fun t => Volume.Model.modelRadius (-(κ ^ 2)) t ^ 2)) :=
    ((Volume.Model.modelRadius_continuous _).pow 2).measurable.indicator measurableSet_Ioo
  exact modelVolume_cross (Measure.dirac ()) (fun _ t => Volume.Model.modelRadius (-(κ ^ 2)) t ^ 2)
    (fun _ => Ioo 0 c) κ
    (fun t => ∫⁻ s in Ioc 0 t, ENNReal.ofReal
      ((Ioo 0 c).indicator (fun t => Volume.Model.modelRadius (-(κ ^ 2)) t ^ 2) s))
    (fun _ t => sq_nonneg _) (fun _ a' b' ha' hab' hb' => ⟨ha', hab'.trans_lt hb'.2⟩)
    (fun _ => hratio) (fun _ => hmeas) (fun t _ => by rw [lintegral_dirac]) ha hab hb

end DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovBoundary

end

end ConvexBoundaryPolarComparisonMerge
