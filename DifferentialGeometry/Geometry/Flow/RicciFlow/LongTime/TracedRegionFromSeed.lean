module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegionalTracedRegions
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CurvatureOperatorSectionalBounds
public import DifferentialGeometry.Geometry.Comparison.SectionalLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BackwardDepthAdvance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.QuarterBallScalarVolumeBound
public import DifferentialGeometry.Analysis.Order.Archimedean
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnlargedRmOfBackwardTrace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedRegionCurvatureBound

public section
section TracedRegionDepthReachSource

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric DifferentialGeometry.Geometry.Comparison
  DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.RicciFlow
open scoped NNReal Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem family_restrict {H : EventData.ObservedHistory.{u}} {a b t : Icc (0 : ℝ) H.horizon}
    (hab : a ≤ b) (hbt : b ≤ t) {hat : a ≤ t} {x : (H.stageAt t).Carrier}
    (X : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) x)
    {r : ℝ}
    (hfam : ∃ K' : ℝ, ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvu : v ≤ t),
      ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
          (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvu)) r,
        ∃ A' : BackwardPointTrace H (H.activeStage a) (H.activeStage v)
            (H.activeStage_mono hav) q, A'.isRmBoundedBy (hat := hav) K')
    (hsec : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvu : v ≤ t),
      ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
          (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvu)) r,
        SectionalBoundedBelowAt (H.stageMetric (H.activeStage v) v) q (-(r ^ 2)⁻¹)) :
    (∃ K' : ℝ, ∀ (v : Icc (0 : ℝ) H.horizon) (hbv : b ≤ v) (hvu : v ≤ t),
      ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
          ((X.restrictFirst (H.activeStage_mono hab) (H.activeStage_mono hbt)).point
            (H.activeStage v) (H.activeStage_mono hbv) (H.activeStage_mono hvu)) r,
        ∃ A' : BackwardPointTrace H (H.activeStage b) (H.activeStage v)
            (H.activeStage_mono hbv) q, A'.isRmBoundedBy (hat := hbv) K') ∧
    (∀ (v : Icc (0 : ℝ) H.horizon) (hbv : b ≤ v) (hvu : v ≤ t),
      ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
          ((X.restrictFirst (H.activeStage_mono hab) (H.activeStage_mono hbt)).point
            (H.activeStage v) (H.activeStage_mono hbv) (H.activeStage_mono hvu)) r,
        SectionalBoundedBelowAt (H.stageMetric (H.activeStage v) v) q (-(r ^ 2)⁻¹)) := by
  obtain ⟨K', hK'⟩ := hfam
  refine ⟨⟨K', fun v hbv hvu q hq => ?_⟩, fun v hbv hvu q hq => hsec v (hab.trans hbv) hvu q hq⟩
  obtain ⟨A', hA'⟩ := hK' v (hab.trans hbv) hvu q hq
  exact ⟨traceRestrict A' (H.activeStage_mono hab) (H.activeStage_mono hbv),
    isRmBoundedBy_restrict hab hbv A' hA'⟩

theorem family_top (H : EventData.ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) :
    ∃ K' : ℝ, ∀ (v : Icc (0 : ℝ) H.horizon) (htv : t ≤ v) (_hvt : v ≤ t),
      ∀ q : (H.stageAt v).Carrier,
        ∃ A' : BackwardPointTrace H (H.activeStage t) (H.activeStage v)
            (H.activeStage_mono htv) q, A'.isRmBoundedBy (hat := htv) K' := by
  obtain ⟨B0, hB0, hB⟩ := exists_bound_curvatureDerivativeNorm_of_compactSpace
    (H.stageMetric (H.activeStage t) t) 0
  refine ⟨B0, fun v htv hvt q => ?_⟩
  obtain rfl : v = t := le_antisymm hvt htv
  refine ⟨BackwardPointTrace.singleton H (H.activeStage v) q, ?_, ?_⟩
  · intro s' hs1 hs2
    obtain rfl : s' = v := le_antisymm hs2 hs1
    have h' : Real.sqrt (normSq0S (H.stageMetric (H.activeStage s') s') q 4
        (metricRm04At (H.stageMetric (H.activeStage s') s') q)) ≤ B0 := hB 0 le_rfl q
    exact (Real.sqrt_le_left hB0).mp h'
  · intro i hf hl
    exact absurd (hl.trans hf) (not_le_of_gt (Fin.castSucc_lt_succ (i := i)))

theorem depth_reach {w : ℝ} (hw : 0 < w) :
    ∃ τ' : ℝ, 0 < τ' ∧ τ' ≤ 1 ∧
    ∀ (H : EventData.ObservedHistory.{u}) (E : Set ℝ) (Phi : ℝ → ℝ) (u : Icc (0 : ℝ) H.horizon),
      DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
      (∀ v : Icc (0 : ℝ) H.horizon, v ≤ u → ∀ x,
        curvatureOperatorLowerBoundAt (H.stageMetric (H.activeStage v) v) x
          (metricAlgebraicCurvatureTensorAt (H.stageMetric (H.activeStage v) v) x)
          (Phi (metricScalarAt (H.stageMetric (H.activeStage v) v) x))) →
      (E ∩ Ioc 0 (u : ℝ)).Finite → (u : ℝ) ∉ E →
    ∀ (x : (H.stageAt u).Carrier) (r c : ℝ), 0 < r → 0 < c → r ^ 2 < u →
      (∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage u) u) x r,
        SectionalBoundedBelowAt (H.stageMetric (H.activeStage u) u) q (-(r ^ 2)⁻¹)) →
      ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage u) u) x r →
      ENNReal.ofReal (w * (r / 4) ^ 3 / 10) ≤
        DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage u) u) x (r / 4) →
      (∀ (a : Icc (0 : ℝ) H.horizon) (hau : a ≤ u)
          (X : BackwardPointTrace H (H.activeStage a) (H.activeStage u) (H.activeStage_mono hau) x),
          (0 < (a : ℝ) ∧ (a : ℝ) ∉ E) → (u : ℝ) - r ^ 2 ≤ a →
          (∃ K' : ℝ, ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvu : v ≤ u),
            ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
                (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvu)) r,
              ∃ A' : BackwardPointTrace H (H.activeStage a) (H.activeStage v)
                  (H.activeStage_mono hav) q, A'.isRmBoundedBy (hat := hav) K') →
          (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvu : v ≤ u),
            ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
                (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvu)) r,
              SectionalBoundedBelowAt (H.stageMetric (H.activeStage v) v) q (-(r ^ 2)⁻¹)) →
          ENNReal.ofReal (w * (r / 4) ^ 3 / 10) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage a) a)
              (X.point (H.activeStage a) le_rfl (H.activeStage_mono hau)) (r / 4) →
          ∃ (ae : Icc (0 : ℝ) H.horizon) (haa : ae ≤ a)
            (Z : BackwardPointTrace H (H.activeStage ae) (H.activeStage a) (H.activeStage_mono haa)
              (X.point (H.activeStage a) le_rfl (H.activeStage_mono hau))),
            (ae : ℝ) = a - c * r ^ 2 ∧
            (∃ K'' : ℝ, ∀ (v : Icc (0 : ℝ) H.horizon) (hav : ae ≤ v) (hvu : v ≤ u),
              ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
                  ((X.concat Z).point (H.activeStage v) (H.activeStage_mono hav)
                    (H.activeStage_mono hvu)) r,
                ∃ A' : BackwardPointTrace H (H.activeStage ae) (H.activeStage v)
                    (H.activeStage_mono hav) q, A'.isRmBoundedBy (hat := hav) K'') ∧
            (∀ (v : Icc (0 : ℝ) H.horizon) (hav : ae ≤ v) (hvu : v ≤ u),
              ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
                  ((X.concat Z).point (H.activeStage v) (H.activeStage_mono hav)
                    (H.activeStage_mono hvu)) r,
                SectionalBoundedBelowAt (H.stageMetric (H.activeStage v) v) q (-(r ^ 2)⁻¹))) →
      ∀ d : ℝ, 0 ≤ d → d < τ' →
        ∃ (a : Icc (0 : ℝ) H.horizon) (hau : a ≤ u)
          (X : BackwardPointTrace H (H.activeStage a) (H.activeStage u) (H.activeStage_mono hau) x),
          (a : ℝ) = u - d * r ^ 2 ∧
          (∃ K' : ℝ, ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvu : v ≤ u),
            ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
                (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvu)) r,
              ∃ A' : BackwardPointTrace H (H.activeStage a) (H.activeStage v)
                  (H.activeStage_mono hav) q, A'.isRmBoundedBy (hat := hav) K') ∧
          (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvu : v ≤ u),
            ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
                (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvu)) r,
              SectionalBoundedBelowAt (H.stageMetric (H.activeStage v) v) q (-(r ^ 2)⁻¹)) := by
  obtain ⟨τ', K₀, hτ', hτ'1, _hK₀, hkl⟩ := quarter_ball_scalar_and_volume_bound.{u} w hw
  refine ⟨τ', hτ', hτ'1, ?_⟩
  intro H E Phi u hPhi hpinch hfin hu x r c hr hc hru hsec0 hvol hvol4 hExt
  have hr2 : 0 < r ^ 2 := by positivity
  let 𝒟 : Set ℝ := {d | 0 ≤ d ∧ ∃ (a : Icc (0 : ℝ) H.horizon) (hau : a ≤ u)
    (X : BackwardPointTrace H (H.activeStage a) (H.activeStage u) (H.activeStage_mono hau) x),
    (a : ℝ) = u - d * r ^ 2 ∧
    (∃ K' : ℝ, ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvu : v ≤ u),
      ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
          (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvu)) r,
        ∃ A' : BackwardPointTrace H (H.activeStage a) (H.activeStage v)
            (H.activeStage_mono hav) q, A'.isRmBoundedBy (hat := hav) K') ∧
    (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvu : v ≤ u),
      ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
          (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvu)) r,
        SectionalBoundedBelowAt (H.stageMetric (H.activeStage v) v) q (-(r ^ 2)⁻¹))}
  have h0 : (0 : ℝ) ∈ 𝒟 := by
    refine ⟨le_rfl, u, le_rfl, BackwardPointTrace.singleton H (H.activeStage u) x, by ring,
      ?_, ?_⟩
    · obtain ⟨K', hK'⟩ := family_top H u
      exact ⟨K', fun v hav hvu q _ => hK' v hav hvu q⟩
    · intro v hav hvu q hq
      obtain rfl : v = u := le_antisymm hvu hav
      exact hsec0 q hq
  have hdown : ∀ d ∈ 𝒟, ∀ d' : ℝ, 0 ≤ d' → d' ≤ d → d' ∈ 𝒟 := by
    rintro d ⟨-, a, hau, X, ha, hfam, hsec⟩ d' hd' hdd
    have hdr : d' * r ^ 2 ≤ d * r ^ 2 := mul_le_mul_of_nonneg_right hdd hr2.le
    have hab' : (a : ℝ) ≤ u - d' * r ^ 2 := by rw [ha]; linarith
    have hd'r : 0 ≤ d' * r ^ 2 := mul_nonneg hd' hr2.le
    let b : Icc (0 : ℝ) H.horizon :=
      ⟨u - d' * r ^ 2, a.2.1.trans hab', (sub_le_self _ hd'r).trans u.2.2⟩
    have hab : a ≤ b := hab'
    have hbu : b ≤ u := show (u : ℝ) - d' * r ^ 2 ≤ u from sub_le_self _ hd'r
    obtain ⟨hf, hs⟩ := family_restrict (hat := hau) hab hbu X hfam hsec
    exact ⟨hd', b, hbu, X.restrictFirst (H.activeStage_mono hab) (H.activeStage_mono hbu),
      rfl, hf, hs⟩
  have hstep : ∀ d ∈ 𝒟, d < τ' → ∃ e ∈ 𝒟, d + c / 2 ≤ e := by
    rintro d ⟨hd0, a, hau, X, ha, hfam, hsec⟩ hdτ
    have hd1 : d ≤ 1 := hdτ.le.trans hτ'1
    have hdr1 : d * r ^ 2 ≤ r ^ 2 := by nlinarith
    have hpick : ∃ (as : Icc (0 : ℝ) H.horizon) (has : a ≤ as) (hasu : as ≤ u),
        (0 < (as : ℝ) ∧ (as : ℝ) ∉ E) ∧ (u : ℝ) - r ^ 2 ≤ as ∧
        (as : ℝ) ≤ u - (d - c / 2) * r ^ 2 ∧
        ENNReal.ofReal (w * (r / 4) ^ 3 / 10) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage as) as)
            ((X.restrictFirst (H.activeStage_mono has) (H.activeStage_mono hasu)).point
              (H.activeStage as) le_rfl (H.activeStage_mono hasu)) (r / 4) := by
      rcases hd0.eq_or_lt with hd | hd
      · subst hd
        have hau' : a = u := Subtype.ext (by rw [ha]; ring)
        subst hau'
        have hx : X.point (H.activeStage a) (H.activeStage_mono hau) le_rfl = x := X.endpoint_eq
        refine ⟨a, le_rfl, hau, ⟨by linarith [hru], hu⟩, by linarith, by nlinarith, ?_⟩
        change ENNReal.ofReal (w * (r / 4) ^ 3 / 10) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage a) a)
            (X.point (H.activeStage a) (H.activeStage_mono hau) le_rfl) (r / 4)
        rw [hx]
        exact hvol4
      · set m := min d (c / 2) with hm
        have hm0 : 0 < m := lt_min hd (half_pos hc)
        have hmd : m ≤ d := min_le_left _ _
        have hmc : m ≤ c / 2 := min_le_right _ _
        have hlohi : (a : ℝ) < a + m * r ^ 2 := by
          have : 0 < m * r ^ 2 := mul_pos hm0 hr2
          linarith
        obtain ⟨t, ⟨htlo, hthi⟩, htE⟩ :=
          ((Set.Ioo_infinite hlohi).sdiff hfin).nonempty
        have hmr : m * r ^ 2 ≤ d * r ^ 2 := mul_le_mul_of_nonneg_right hmd hr2.le
        have hmr' : m * r ^ 2 ≤ c / 2 * r ^ 2 := mul_le_mul_of_nonneg_right hmc hr2.le
        have ht0 : 0 < t := by linarith
        have htu : t ≤ u := by linarith
        let as : Icc (0 : ℝ) H.horizon := ⟨t, ht0.le, htu.trans u.2.2⟩
        have has : a ≤ as := show (a : ℝ) ≤ t from htlo.le
        have hasu : as ≤ u := show t ≤ (u : ℝ) from htu
        have htE' : t ∉ E := fun h => htE ⟨h, ht0, htu⟩
        obtain ⟨⟨K', hf⟩, hs⟩ := family_restrict (hat := hau) has hasu X hfam hsec
        have hd' : 0 < (u - t) / r ^ 2 := div_pos (by linarith) hr2
        have hd'τ : (u - t) / r ^ 2 ≤ τ' := by
          rw [div_le_iff₀ hr2]; nlinarith
        have hast : (as : ℝ) = u - (u - t) / r ^ 2 * r ^ 2 := by
          change t = u - (u - t) / r ^ 2 * r ^ 2
          rw [div_mul_cancel₀ _ hr2.ne']; ring
        refine ⟨as, has, hasu, ⟨ht0, htE'⟩, by linarith, by nlinarith, ?_⟩
        exact (hkl H u x r ((u - t) / r ^ 2) K' as hasu
          (X.restrictFirst (H.activeStage_mono has) (H.activeStage_mono hasu)) hPhi hpinch hr hd'
          hd'τ hast hf hs hvol).2
    obtain ⟨as, has, hasu, hreg, hlow, hprog, hvolb⟩ := hpick
    obtain ⟨hf, hs⟩ := family_restrict (hat := hau) has hasu X hfam hsec
    obtain ⟨ae, haa, Z, hae, hfam', hsec'⟩ :=
      hExt as hasu (X.restrictFirst (H.activeStage_mono has) (H.activeStage_mono hasu)) hreg hlow
        hf hs hvolb
    have hcr : 0 < c * r ^ 2 := mul_pos hc hr2
    have hae_u : (ae : ℝ) ≤ u := haa.trans hasu
    refine ⟨((u : ℝ) - ae) / r ^ 2, ⟨div_nonneg (by linarith) hr2.le, ae, haa.trans hasu,
      (X.restrictFirst (H.activeStage_mono has) (H.activeStage_mono hasu)).concat Z,
      by rw [div_mul_cancel₀ _ hr2.ne']; ring, hfam', hsec'⟩, ?_⟩
    rw [le_div_iff₀ hr2]
    nlinarith
  intro d hd hdτ
  obtain ⟨-, a, hau, X, ha, hf, hs⟩ := DifferentialGeometry.Analysis.Order.depth_advance 𝒟 (half_pos hc) h0 hdown hstep d hd hdτ
  exact ⟨a, hau, X, ha, hf, hs⟩

end DifferentialGeometry.RicciFlow.LongTime
end
end TracedRegionDepthReachSource

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric DifferentialGeometry.Geometry.Comparison
  DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.RicciFlow
open scoped NNReal Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u


theorem exists_traced_regions_of_seed_and_uniform_contracts {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hSeed : ∀ ε K κ τ₁ τ₂ : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < K → 0 < κ → 0 < τ₁ → 0 < τ₂ →
      ∃ σ ℓ wst : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < ℓ ∧ ℓ ≤ τ₁ ∧ 0 < wst ∧
      ∀ s : RegularSlice F.observation, let N := sliceTowerHistory s;
      ∀ (v : Icc (0 : ℝ) N.horizon) (y : (N.stageAt v).Carrier) (r' : ℝ), 0 < r' →
        (∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v) y r',
          SectionalBoundedBelowAt (N.stageMetric (N.activeStage v) v) q (-(r' ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v) y r',
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r' →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (N.stageMetric (N.activeStage v) v) z ρ) →
        (∃ (a : Icc (0 : ℝ) N.horizon) (hav : a ≤ v)
          (X : BackwardPointTrace N (N.activeStage a) (N.activeStage v) (N.activeStage_mono hav) y),
          (a : ℝ) = v - τ₁ * r' ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) N.horizon) (haw : a ≤ w) (hwv : w ≤ v),
            N.isTracedRegion w
              (X.point (N.activeStage w) (N.activeStage_mono haw) (N.activeStage_mono hwv))
              (κ * r') (τ₂ * r' ^ 2) (K * (r' ^ 2)⁻¹)) →
        ∃ (a' : Icc (0 : ℝ) N.horizon) (ha' : a' ≤ v)
          (Y : BackwardPointTrace N (N.activeStage a') (N.activeStage v) (N.activeStage_mono ha') y),
          (a' : ℝ) = v - ℓ * r' ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) N.horizon) (haw : a' ≤ w) (hwv : w ≤ v),
            hasSmallParabolicCurvature N w
              (Y.point (N.activeStage w) (N.activeStage_mono haw) (N.activeStage_mono hwv))
              (σ * r') ∧
            ENNReal.ofReal (wst * (σ * r') ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (N.stageMetric (N.activeStage w) w)
                (Y.point (N.activeStage w) (N.activeStage_mono haw) (N.activeStage_mono hwv))
                (σ * r'))
    (hU : ∀ σ ℓ wst : ℝ, 0 < σ → σ ≤ 1 → 0 < ℓ → 0 < wst →
      ∃ B c C₀ b₀ T₀ : ℝ, 0 < B ∧ 0 < c ∧ c ≤ ℓ ∧ 1 ≤ C₀ ∧ 0 < b₀ ∧ 0 < T₀ ∧
      ∀ s : RegularSlice F.observation, let N := sliceTowerHistory s;
      ∀ (u : Icc (0 : ℝ) N.horizon), T₀ ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
      ∀ (x : (N.stageAt u).Carrier) (r : ℝ), 0 < r → r ≤ b₀ * Real.sqrt u →
      ∀ (a : Icc (0 : ℝ) N.horizon) (hau : a ≤ u)
        (X : BackwardPointTrace N (N.activeStage a) (N.activeStage u) (N.activeStage_mono hau) x),
        (u : ℝ) - r ^ 2 ≤ a →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc ((a : ℝ) - c * r ^ 2) a →
          ∀ h, C₀ * (Hp.records m i).nominalRadius h ≤ r) →
        (∃ K' : ℝ, ∀ (v : Icc (0 : ℝ) N.horizon) (hav : a ≤ v) (hvu : v ≤ u),
          ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
              (X.point (N.activeStage v) (N.activeStage_mono hav) (N.activeStage_mono hvu)) r,
            ∃ A' : BackwardPointTrace N (N.activeStage a) (N.activeStage v)
                (N.activeStage_mono hav) q, A'.isRmBoundedBy (hat := hav) K') →
        (∀ (v : Icc (0 : ℝ) N.horizon) (hav : a ≤ v) (hvu : v ≤ u),
          ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
              (X.point (N.activeStage v) (N.activeStage_mono hav) (N.activeStage_mono hvu)) r,
            SectionalBoundedBelowAt (N.stageMetric (N.activeStage v) v) q (-(r ^ 2)⁻¹)) →
        ∀ y : (N.stageAt a).Carrier,
        y ∈ riemannianBallOf (N.stageMetric (N.activeStage a) a)
            (X.point (N.activeStage a) le_rfl (N.activeStage_mono hau)) (r / 2) →
        (∃ (a' : Icc (0 : ℝ) N.horizon) (ha' : a' ≤ a)
          (Y : BackwardPointTrace N (N.activeStage a') (N.activeStage a) (N.activeStage_mono ha') y),
          (a' : ℝ) = a - ℓ * r ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) N.horizon) (haw : a' ≤ w) (hwa : w ≤ a),
            hasSmallParabolicCurvature N w
              (Y.point (N.activeStage w) (N.activeStage_mono haw) (N.activeStage_mono hwa))
              (σ * r) ∧
            ENNReal.ofReal (wst * (σ * r) ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (N.stageMetric (N.activeStage w) w)
                (Y.point (N.activeStage w) (N.activeStage_mono haw) (N.activeStage_mono hwa))
                (σ * r)) →
        ∃ (ae : Icc (0 : ℝ) N.horizon) (haa : ae ≤ a)
          (Z : BackwardPointTrace N (N.activeStage ae) (N.activeStage a) (N.activeStage_mono haa)
            (X.point (N.activeStage a) le_rfl (N.activeStage_mono hau))),
          (ae : ℝ) = a - c * r ^ 2 ∧
          (∃ K'' : ℝ, ∀ (v : Icc (0 : ℝ) N.horizon) (hav : ae ≤ v) (hvu : v ≤ u),
            ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
                ((X.concat Z).point (N.activeStage v) (N.activeStage_mono hav)
                  (N.activeStage_mono hvu)) r,
              ∃ A' : BackwardPointTrace N (N.activeStage ae) (N.activeStage v)
                  (N.activeStage_mono hav) q, A'.isRmBoundedBy (hat := hav) K'') ∧
          (∀ (v : Icc (0 : ℝ) N.horizon) (hav : ae ≤ v) (hvu : v ≤ u),
            ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
                ((X.concat Z).point (N.activeStage v) (N.activeStage_mono hav)
                  (N.activeStage_mono hvu)) r,
              SectionalBoundedBelowAt (N.stageMetric (N.activeStage v) v) q (-(r ^ 2)⁻¹)) ∧
          (∀ (v : Icc (0 : ℝ) N.horizon) (hav : ae ≤ v) (hva : v ≤ a),
            ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
                (Z.point (N.activeStage v) (N.activeStage_mono hav) (N.activeStage_mono hva)) r,
              metricScalarAt (N.stageMetric (N.activeStage v) v) q ≤ B / r ^ 2)) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ θ τ₆ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ 0 < τ₆ ∧
      ∀ τ₁ τ₂ : ℝ, 0 < τ₁ → τ₁ ≤ τ₆ → 0 < τ₂ → τ₂ ≤ τ₆ →
      ∃ K₆ : ℝ, 0 < K₆ ∧ ∀ K : ℝ, K₆ ≤ K →
      ∃ κ₆ : ℝ, 0 < κ₆ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₆ →
      ∃ C₆ Λ₆ : ℝ, 1 ≤ C₆ ∧ τ₁ + τ₂ ≤ Λ₆ ∧ ∀ C : ℝ, C₆ ≤ C → ∀ Λ : ℝ, Λ₆ ≤ Λ →
      ∃ b₆ : ℝ, 0 < b₆ ∧ ∀ b : ℝ, 0 < b → b ≤ b₆ →
      ∃ T₆ : ℝ, ∀ T : ℝ, T₆ ≤ T →
     (∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon), T ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
        (0 < (u : ℝ) ∧ (u : ℝ) ∉ F.observation.eventTimes) →
      ∀ (x : ((sliceTowerHistory s).stageAt u).Carrier) (r : ℝ), 0 < r → Hp.parameters.neckRadius (u : ℝ) < r →
        r ≤ b * Real.sqrt u →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - Λ * r ^ 2) u →
          ∀ h, C * (Hp.records m i).nominalRadius h ≤ r) →
        (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) q (-(r ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) x r,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage u) u) z ρ) →
        (∀ (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon)
          (y : ((sliceTowerHistory s).stageAt v).Carrier) (r' : ℝ), v ≤ u →
          (u : ℝ) - Λ * r ^ 2 ≤ v - Λ * r' ^ 2 → θ * Hp.parameters.neckRadius (u : ℝ) ≤ r' →
          r' ≤ θ * r → (0 < (v : ℝ) ∧ (v : ℝ) ∉ F.observation.eventTimes) → r' ≤ b * Real.sqrt v →
          (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) y r',
            SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) q (-(r' ^ 2)⁻¹)) →
          (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) y r',
            ∀ ρ : ℝ, 0 < ρ → ρ ≤ r' →
              ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
                DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
            ((sliceTowerHistory s).activeStage v) v) z ρ) →
          (∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ v)
            (X : BackwardPointTrace (sliceTowerHistory s)
              ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage v)
              ((sliceTowerHistory s).activeStage_mono hau) y),
            (a : ℝ) = v - τ₁ * r' ^ 2 ∧
            ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ v),
              (sliceTowerHistory s).isTracedRegion w
                (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
                  ((sliceTowerHistory s).activeStage_mono hwu))
                (κ * r') (τ₂ * r' ^ 2) (K * (r' ^ 2)⁻¹))) →
        (∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hau : a ≤ u)
          (X : BackwardPointTrace (sliceTowerHistory s)
            ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage u)
            ((sliceTowerHistory s).activeStage_mono hau) x),
          (a : ℝ) = u - τ₁ * r ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ u),
            (sliceTowerHistory s).isTracedRegion w
              (X.point ((sliceTowerHistory s).activeStage w) ((sliceTowerHistory s).activeStage_mono haw)
                ((sliceTowerHistory s).activeStage_mono hwu))
              (κ * r) (τ₂ * r ^ 2) (K * (r ^ 2)⁻¹))) := by
  intro ε hε hε2
  have hω : 0 < euclideanUnitBallVolume 3 := euclideanUnitBallVolume_pos 3
  have hw : 0 < (1 - ε) * euclideanUnitBallVolume 3 := mul_pos (by linarith only [hε2]) hω
  obtain ⟨τ', hτ', hτ'1, hreach⟩ := depth_reach.{u} hw
  obtain ⟨θ, hθ, hθ4, hsel⟩ := child_select.{u} hw hε
  obtain ⟨τ₀, c₀, T₁, ρ, B₀, hτ₀, hτ₀1, hc₀, hcτ, hT₁, hρ, hB₀, henl⟩ :=
    enlarged_rm_bound_of_analytic_surgery_profile.{u} Hp 1 one_pos hw
  obtain ⟨Phi, hPhi, hpinch⟩ := pinching_prefix Hp
  have hσ : 0 < τ' / 2 := half_pos hτ'
  have hσ1 : τ' / 2 ≤ 1 := by linarith only [hτ'1]
  have hBp : 0 < B₀ + 16 := by linarith only [hB₀]
  have hθ2 : θ ^ 2 ≤ 1 / 16 := by
    have := pow_le_pow_left₀ hθ.le hθ4 2
    norm_num at this ⊢
    linarith only [this]
  refine ⟨θ, min (c₀ * (τ' / 2) ^ 2 / 4) ((τ' / 2) ^ 2 / (64 * (B₀ + 16))), hθ, by linarith only [hθ4],
    lt_min (by positivity) (by positivity), ?_⟩
  intro τ₁ τ₂ hτ₁ hτ₁6 hτ₂ hτ₂6
  obtain ⟨hτ₁b, -⟩ := le_min_iff.mp hτ₁6
  obtain ⟨hτ₂b, hτ₂c⟩ := le_min_iff.mp hτ₂6
  refine ⟨B₀ / (τ' / 2) ^ 2, by positivity, fun K hKB => ?_⟩
  have hK : 0 < K := lt_of_lt_of_le (by positivity) hKB
  refine ⟨τ' / 2 / 4, by positivity, fun κ hκ hκb => ?_⟩
  obtain ⟨σc, ℓc, wst, hσc, hσc1, hℓc, hℓcτ, hwst, hSeed1⟩ :=
    hSeed ε K κ τ₁ τ₂ hε hε2 hK hκ hτ₁ hτ₂
  have hθ1 : θ ≤ 1 := by linarith only [hθ4]
  obtain ⟨Bu, c, C₀, b₀, T₀, -, hc, hcℓ, hC₀, hb₀, -, hU1⟩ :=
    hU (σc * θ) (ℓc * θ ^ 2) wst (mul_pos hσc hθ) ((mul_le_of_le_one_right hσc.le hθ1).trans hσc1)
      (by positivity) hwst
  have hcτ₁ : c ≤ τ₁ := hcℓ.trans
    ((mul_le_of_le_one_right hℓc.le (by linarith only [hθ2])).trans hℓcτ)
  refine ⟨C₀, τ₁ + τ₂ + 2, hC₀, by linarith only [], fun C hC Λ hΛ => ?_⟩
  refine ⟨min b₀ (min (1 / 2) (ρ / 2)), lt_min hb₀ (lt_min (by norm_num) (by positivity)),
    fun b hb hb6 => ?_⟩
  obtain ⟨hba, hbb, hbc⟩ : b ≤ b₀ ∧ b ≤ 1 / 2 ∧ b ≤ ρ / 2 := by
    simp only [le_min_iff] at hb6
    exact ⟨hb6.1, hb6.2.1, hb6.2.2⟩
  refine ⟨max T₀ (2 * T₁), fun T hT => ?_⟩
  obtain ⟨hT0, hT1⟩ := max_le_iff.mp hT
  intro s hTs u hTu hus hreg x r hr hneck hrb hguard hsec hvol hIH
  have hu0 : 0 ≤ (u : ℝ) := u.2.1
  have hr2 : 0 < r ^ 2 := by positivity
  have hr2u : r ^ 2 ≤ (u : ℝ) / 4 := by
    have h1 : r ^ 2 ≤ (b * Real.sqrt u) ^ 2 := pow_le_pow_left₀ hr.le hrb 2
    rw [mul_pow, Real.sq_sqrt hu0] at h1
    have hb2 : b ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ hb.le hbb 2
      norm_num at this ⊢
      linarith only [this]
    have hb2u : b ^ 2 * u ≤ 1 / 4 * u := mul_le_mul_of_nonneg_right hb2 hu0
    linarith only [h1, hb2u]
  have hru : r ^ 2 < u := by linarith only [hr2u, hreg.1]
  have hΛ2 : 2 ≤ Λ := by linarith only [hΛ, hτ₁, hτ₂]
  have hΛr : 2 * r ^ 2 ≤ Λ * r ^ 2 := mul_le_mul_of_nonneg_right hΛ2 hr2.le
  have hΛr0 : 0 ≤ Λ * r ^ 2 := by linarith only [hΛr, hr2]
  have hfin : (F.observation.eventTimes ∩ Ioc 0 (u : ℝ)).Finite := by
    rw [F.observation.eventTimes_inter u hu0]
    exact EventData.ObservedHistory.eventTimes_finite _
  have hvolr := hvol x (DifferentialGeometry.RicciFlow.LongTime.mem_riemannianBallOf_self _ x hr) r hr le_rfl
  have hvol4 : ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * (r / 4) ^ 3 / 10) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric
        ((sliceTowerHistory s).activeStage u) u) x (r / 4) :=
    (ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ (1 - ε) * euclideanUnitBallVolume 3 * (r / 4) ^ 3 := by positivity
      linarith only [this])).trans
      (hvol x (DifferentialGeometry.RicciFlow.LongTime.mem_riemannianBallOf_self _ x hr) (r / 4) (by positivity) (by linarith only [hr]))
  have hdf : τ₀ * (τ' / 2) ^ 2 < τ' := by
    have h1 : τ₀ * (τ' / 2) ^ 2 ≤ (τ' / 2) ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hτ₀1
    have h2 : (τ' / 2) ^ 2 ≤ τ' / 4 :=
      calc (τ' / 2) ^ 2 = τ' * τ' / 4 := by ring
        _ ≤ τ' * 1 / 4 := by gcongr
        _ = τ' / 4 := by ring
    linarith only [h1, h2, hτ']
  obtain ⟨a, hau, X, ha, ⟨K', hfam⟩, hsecF⟩ :=
    hreach (sliceTowerHistory s) F.observation.eventTimes Phi u hPhi
      (fun v hv => hpinch s v ((Subtype.coe_le_coe.mpr hv).trans hus)) hfin hreg.2 x r c hr hc hru
      hsec hvolr hvol4 (fun a hau X hrega hlow hfamA hsecA hvolb => by
        obtain ⟨y, hy, hchild⟩ := hsel (sliceTowerHistory s) a
          (X.point ((sliceTowerHistory s).activeStage a) le_rfl
            ((sliceTowerHistory s).activeStage_mono hau)) r hr (hsecA a le_rfl hau) hvolb
        have hθr : 0 < θ * r := mul_pos hθ hr
        obtain ⟨hcs, hce⟩ := hchild (θ * r) hθr le_rfl
        have hwin : (u : ℝ) - Λ * r ^ 2 ≤ a - Λ * (θ * r) ^ 2 := by
          have h1 : Λ * r ^ 2 * θ ^ 2 ≤ Λ * r ^ 2 * (1 / 16) :=
            mul_le_mul_of_nonneg_left hθ2 hΛr0
          have e : Λ * (θ * r) ^ 2 = Λ * r ^ 2 * θ ^ 2 := by ring
          rw [e]
          linarith only [h1, hlow, hΛr, hr2]
        have hθu : θ * Real.sqrt u ≤ Real.sqrt a := by
          have e : Real.sqrt (θ ^ 2 * u) = θ * Real.sqrt u := by
            rw [Real.sqrt_mul (sq_nonneg θ), Real.sqrt_sq hθ.le]
          rw [← e]
          apply Real.sqrt_le_sqrt
          linarith only [hlow, hr2u, hu0, mul_le_mul_of_nonneg_right hθ2 hu0]
        have hbs : θ * r ≤ b * Real.sqrt a :=
          calc θ * r ≤ θ * (b * Real.sqrt u) := mul_le_mul_of_nonneg_left hrb hθ.le
            _ = b * (θ * Real.sqrt u) := by ring
            _ ≤ b * Real.sqrt a := mul_le_mul_of_nonneg_left hθu hb.le
        have hgood := hIH a y (θ * r) hau hwin (mul_le_mul_of_nonneg_left hneck.le hθ.le) le_rfl
          hrega hbs hcs hce
        obtain ⟨a', ha', Y, ha'eq, hY⟩ := hSeed1 s a y (θ * r) hθr hcs hce hgood
        have hcut : ∀ m (i : Fin (F.tower.history m).eventCount),
            (F.tower.history m).time i.succ ∈ Icc ((a : ℝ) - c * r ^ 2) a →
            ∀ h, C₀ * (Hp.records m i).nominalRadius h ≤ r := by
          intro m i hi h
          have hcr : c * r ^ 2 ≤ τ₁ * r ^ 2 := mul_le_mul_of_nonneg_right hcτ₁ hr2.le
          have hau' : (a : ℝ) ≤ u := hau
          have hΛτ : (τ₁ + 1) * r ^ 2 ≤ Λ * r ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith only [hΛ, hτ₂]) hr2.le
          have hi1 := hi.1
          have hi' : (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - Λ * r ^ 2) u :=
            ⟨by linarith only [hi1, hcr, hlow, hΛτ], hi.2.trans hau'⟩
          have hn := (Hp.records m i).nominal_pos h
          have hg := hguard m i hi' h
          have hCn := mul_le_mul_of_nonneg_right hC hn.le
          linarith only [hg, hCn]
        obtain ⟨ae, haa, Z, hae, hfam', hsec', -⟩ :=
          hU1 s u (hT0.trans hTu) hus x r hr
            (hrb.trans (mul_le_mul_of_nonneg_right hba (Real.sqrt_nonneg _))) a hau X hlow hcut
            hfamA hsecA y (riemannianBallOf_mono _ _ (by linarith only [hr]) hy)
            ⟨a', ha', Y, by rw [ha'eq]; ring, fun w haw hwa => by
              rw [mul_assoc σc θ r]; exact hY w haw hwa⟩
        exact ⟨ae, haa, Z, hae, hfam', hsec'⟩) (τ₀ * (τ' / 2) ^ 2) (by positivity) hdf
  have hσr : τ' / 2 * r ≤ r := mul_le_of_le_one_left hr.le hσ1
  have hr0 : 0 < τ' / 2 * r := mul_pos hσ hr
  have ha0 : (a : ℝ) = u - τ₀ * (τ' / 2 * r) ^ 2 := by rw [ha]; ring
  have hinv : -((τ' / 2 * r) ^ 2)⁻¹ ≤ -(r ^ 2)⁻¹ := by
    have h1 : (τ' / 2 * r) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr0.le hσr 2
    have h2 := inv_anti₀ (by positivity) h1
    linarith only [h2]
  have hSF : ∀ (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hav : a ≤ v) (hvt : v ≤ u),
      ∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage v) v)
          (X.point ((sliceTowerHistory s).activeStage v) ((sliceTowerHistory s).activeStage_mono hav)
            ((sliceTowerHistory s).activeStage_mono hvt)) (τ' / 2 * r),
        ∃ A' : BackwardPointTrace (sliceTowerHistory s) ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage v)
            ((sliceTowerHistory s).activeStage_mono hav) q, A'.isRmBoundedBy (hat := hav) K' :=
    fun v hav hvt q hq => hfam v hav hvt q (riemannianBallOf_mono _ _ hσr hq)
  have hsecU : ∀ (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hav : a ≤ v) (hvt : v ≤ u),
      ∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage v) v)
          (X.point ((sliceTowerHistory s).activeStage v) ((sliceTowerHistory s).activeStage_mono hav)
            ((sliceTowerHistory s).activeStage_mono hvt)) (τ' / 2 * r),
        SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage v) v) q
          (-((τ' / 2 * r) ^ 2)⁻¹) :=
    fun v hav hvt q hq => SectionalBoundedBelowAt.mono
      (hsecF v hav hvt q (riemannianBallOf_mono _ _ hσr hq)) hinv
  have hvol0 : ENNReal.ofReal (((1 - ε) * euclideanUnitBallVolume 3) * (τ' / 2 * r) ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage u) u) x (τ' / 2 * r) :=
    hvol x (DifferentialGeometry.RicciFlow.LongTime.mem_riemannianBallOf_self _ x hr) (τ' / 2 * r) hr0 hσr
  have hrm : ∀ (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hav : a ≤ v) (hvt : v ≤ u),
      (u : ℝ) - c₀ * (τ' / 2 * r) ^ 2 ≤ v →
      ∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage v) v)
          (X.point ((sliceTowerHistory s).activeStage v) ((sliceTowerHistory s).activeStage_mono hav) ((sliceTowerHistory s).activeStage_mono hvt))
          (20 * (1 * (τ' / 2 * r))),
        Real.sqrt (normSq0S ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage v) v) q 4
          (metricRm04At ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage v) v) q)) ≤
            B₀ / (τ' / 2 * r) ^ 2 := by
    intro v hav hvt hv q hq
    obtain ⟨hTv, hrv⟩ := window hu0 hr hσ hσ1 hcτ hτ₀1 hb hbb hbc hρ hrb hT₁ hT1 hTu
      v.2.1 hv
    exact henl s u hus a hau x X (τ' / 2 * r) K' hr0 ha0 hSF hsecU hvol0 v hav hvt hv hTv hrv q hq
  have h1 : τ₁ * r ^ 2 ≤ c₀ * (τ' / 2 * r) ^ 2 / 4 :=
    calc τ₁ * r ^ 2 ≤ c₀ * (τ' / 2) ^ 2 / 4 * r ^ 2 :=
          mul_le_mul_of_nonneg_right hτ₁b (sq_nonneg r)
      _ = c₀ * (τ' / 2 * r) ^ 2 / 4 := by ring
  have h2 : τ₂ * r ^ 2 ≤ c₀ * (τ' / 2 * r) ^ 2 / 4 :=
    calc τ₂ * r ^ 2 ≤ c₀ * (τ' / 2) ^ 2 / 4 * r ^ 2 :=
          mul_le_mul_of_nonneg_right hτ₂b (sq_nonneg r)
      _ = c₀ * (τ' / 2 * r) ^ 2 / 4 := by ring
  have hcX : c₀ * (τ' / 2 * r) ^ 2 ≤ τ₀ * (τ' / 2 * r) ^ 2 :=
    mul_le_mul_of_nonneg_right hcτ (sq_nonneg _)
  have hcX0 : 0 ≤ c₀ * (τ' / 2 * r) ^ 2 := by positivity
  have ha'ge : (a : ℝ) ≤ (u : ℝ) - τ₁ * r ^ 2 := by rw [ha0]; linarith only [h1, hcX, hcX0]
  let a' : Icc (0 : ℝ) (sliceTowerHistory s).horizon :=
    ⟨(u : ℝ) - τ₁ * r ^ 2, a.2.1.trans ha'ge, (sub_le_self _ (by positivity)).trans u.2.2⟩
  have haa' : a ≤ a' := ha'ge
  have ha'u : a' ≤ u := show (u : ℝ) - τ₁ * r ^ 2 ≤ u from sub_le_self _ (by positivity)
  refine ⟨a', ha'u, X.restrictFirst ((sliceTowerHistory s).activeStage_mono haa') ((sliceTowerHistory s).activeStage_mono ha'u),
    rfl, ?_⟩
  intro w haw hwu
  have hKb : B₀ / (τ' / 2 * r) ^ 2 ≤ K * (r ^ 2)⁻¹ := by
    have e : B₀ / (τ' / 2 * r) ^ 2 = B₀ / (τ' / 2) ^ 2 * (r ^ 2)⁻¹ := by
      rw [mul_pow]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hKB (by positivity)
  have hδs : τ₂ * r ^ 2 ≤ (τ' / 2 * r) ^ 2 / (64 * (B₀ + 16)) :=
    calc τ₂ * r ^ 2 ≤ (τ' / 2) ^ 2 / (64 * (B₀ + 16)) * r ^ 2 :=
          mul_le_mul_of_nonneg_right hτ₂c (sq_nonneg r)
      _ = (τ' / 2 * r) ^ 2 / (64 * (B₀ + 16)) := by rw [mul_pow]; ring
  have hac : (a : ℝ) ≤ (u : ℝ) - c₀ * (τ' / 2 * r) ^ 2 := by rw [ha0]; linarith only [hcX]
  have hwcond : (u : ℝ) - c₀ * (τ' / 2 * r) ^ 2 + τ₂ * r ^ 2 ≤ w := by
    have hw' : (a' : ℝ) ≤ w := haw
    have h3 : (a' : ℝ) = (u : ℝ) - τ₁ * r ^ 2 := rfl
    linarith only [h1, h2, hcX0, hw', h3]
  have hκr4 : κ * r ≤ τ' / 2 * r / 4 :=
    calc κ * r ≤ τ' / 2 / 4 * r := mul_le_mul_of_nonneg_right hκb hr.le
      _ = τ' / 2 * r / 4 := by ring
  exact traced_region (sliceTowerHistory s) hau X hr0 hB₀ (by positivity)
    (mul_pos hκ hr) hκr4 hδs hKb hac hSF hrm w (haa'.trans haw) hwu hwcond

theorem exists_traced_regions_of_seed_and_surgery_scale {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    {Ctime : ℝ≥0} (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime)
    (hscale : ∀ n (i : Fin (F.tower.history n).eventCount)
      (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex) (z : Manifold.ThreeBall),
      ((Hp.records n i).static b).neck.scale / 2 ≤
        metricScalarAt ((Hp.records n i).static b).witness.metric
          (((Hp.records n i).static b).witness.cap z))
    (hSeed : ∀ ε K κ τ₁ τ₂ : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < K → 0 < κ → 0 < τ₁ → 0 < τ₂ →
      ∃ σ ℓ wst : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < ℓ ∧ ℓ ≤ τ₁ ∧ 0 < wst ∧
      ∀ s : RegularSlice F.observation, let N := sliceTowerHistory s;
      ∀ (v : Icc (0 : ℝ) N.horizon) (y : (N.stageAt v).Carrier) (r' : ℝ), 0 < r' →
        (∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v) y r',
          SectionalBoundedBelowAt (N.stageMetric (N.activeStage v) v) q (-(r' ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v) y r',
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r' →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (N.stageMetric (N.activeStage v) v) z ρ) →
        (∃ (a : Icc (0 : ℝ) N.horizon) (hav : a ≤ v)
          (X : BackwardPointTrace N (N.activeStage a) (N.activeStage v) (N.activeStage_mono hav) y),
          (a : ℝ) = v - τ₁ * r' ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) N.horizon) (haw : a ≤ w) (hwv : w ≤ v),
            N.isTracedRegion w
              (X.point (N.activeStage w) (N.activeStage_mono haw) (N.activeStage_mono hwv))
              (κ * r') (τ₂ * r' ^ 2) (K * (r' ^ 2)⁻¹)) →
        ∃ (a' : Icc (0 : ℝ) N.horizon) (ha' : a' ≤ v)
          (Y : BackwardPointTrace N (N.activeStage a') (N.activeStage v) (N.activeStage_mono ha') y),
          (a' : ℝ) = v - ℓ * r' ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) N.horizon) (haw : a' ≤ w) (hwv : w ≤ v),
            hasSmallParabolicCurvature N w
              (Y.point (N.activeStage w) (N.activeStage_mono haw) (N.activeStage_mono hwv))
              (σ * r') ∧
            ENNReal.ofReal (wst * (σ * r') ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (N.stageMetric (N.activeStage w) w)
                (Y.point (N.activeStage w) (N.activeStage_mono haw) (N.activeStage_mono hwv))
                (σ * r'))
    (hU : ∀ σ ℓ wst : ℝ, 0 < σ → σ ≤ 1 → 0 < ℓ → 0 < wst →
      ∃ B c C₀ b₀ T₀ : ℝ, 0 < B ∧ 0 < c ∧ c ≤ ℓ ∧ 1 ≤ C₀ ∧ 0 < b₀ ∧ 0 < T₀ ∧
      ∀ s : RegularSlice F.observation, let N := sliceTowerHistory s;
      ∀ (u : Icc (0 : ℝ) N.horizon), T₀ ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
      ∀ (x : (N.stageAt u).Carrier) (r : ℝ), 0 < r → r ≤ b₀ * Real.sqrt u →
      ∀ (a : Icc (0 : ℝ) N.horizon) (hau : a ≤ u)
        (X : BackwardPointTrace N (N.activeStage a) (N.activeStage u) (N.activeStage_mono hau) x),
        (u : ℝ) - r ^ 2 ≤ a →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc ((a : ℝ) - c * r ^ 2) a →
          ∀ h, C₀ * (Hp.records m i).nominalRadius h ≤ r) →
        (∃ K' : ℝ, ∀ (v : Icc (0 : ℝ) N.horizon) (hav : a ≤ v) (hvu : v ≤ u),
          ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
              (X.point (N.activeStage v) (N.activeStage_mono hav) (N.activeStage_mono hvu)) r,
            ∃ A' : BackwardPointTrace N (N.activeStage a) (N.activeStage v)
                (N.activeStage_mono hav) q, A'.isRmBoundedBy (hat := hav) K') →
        (∀ (v : Icc (0 : ℝ) N.horizon) (hav : a ≤ v) (hvu : v ≤ u),
          ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
              (X.point (N.activeStage v) (N.activeStage_mono hav) (N.activeStage_mono hvu)) r,
            SectionalBoundedBelowAt (N.stageMetric (N.activeStage v) v) q (-(r ^ 2)⁻¹)) →
        ∀ y : (N.stageAt a).Carrier,
        y ∈ riemannianBallOf (N.stageMetric (N.activeStage a) a)
            (X.point (N.activeStage a) le_rfl (N.activeStage_mono hau)) (r / 2) →
        (∃ (a' : Icc (0 : ℝ) N.horizon) (ha' : a' ≤ a)
          (Y : BackwardPointTrace N (N.activeStage a') (N.activeStage a) (N.activeStage_mono ha') y),
          (a' : ℝ) = a - ℓ * r ^ 2 ∧
          ∀ (w : Icc (0 : ℝ) N.horizon) (haw : a' ≤ w) (hwa : w ≤ a),
            hasSmallParabolicCurvature N w
              (Y.point (N.activeStage w) (N.activeStage_mono haw) (N.activeStage_mono hwa))
              (σ * r) ∧
            ENNReal.ofReal (wst * (σ * r) ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (N.stageMetric (N.activeStage w) w)
                (Y.point (N.activeStage w) (N.activeStage_mono haw) (N.activeStage_mono hwa))
                (σ * r)) →
        ∃ (ae : Icc (0 : ℝ) N.horizon) (haa : ae ≤ a)
          (Z : BackwardPointTrace N (N.activeStage ae) (N.activeStage a) (N.activeStage_mono haa)
            (X.point (N.activeStage a) le_rfl (N.activeStage_mono hau))),
          (ae : ℝ) = a - c * r ^ 2 ∧
          (∃ K'' : ℝ, ∀ (v : Icc (0 : ℝ) N.horizon) (hav : ae ≤ v) (hvu : v ≤ u),
            ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
                ((X.concat Z).point (N.activeStage v) (N.activeStage_mono hav)
                  (N.activeStage_mono hvu)) r,
              ∃ A' : BackwardPointTrace N (N.activeStage ae) (N.activeStage v)
                  (N.activeStage_mono hav) q, A'.isRmBoundedBy (hat := hav) K'') ∧
          (∀ (v : Icc (0 : ℝ) N.horizon) (hav : ae ≤ v) (hvu : v ≤ u),
            ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
                ((X.concat Z).point (N.activeStage v) (N.activeStage_mono hav)
                  (N.activeStage_mono hvu)) r,
              SectionalBoundedBelowAt (N.stageMetric (N.activeStage v) v) q (-(r ^ 2)⁻¹)) ∧
          (∀ (v : Icc (0 : ℝ) N.horizon) (hav : ae ≤ v) (hva : v ≤ a),
            ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
                (Z.point (N.activeStage v) (N.activeStage_mono hav) (N.activeStage_mono hva)) r,
              metricScalarAt (N.stageMetric (N.activeStage v) v) q ≤ B / r ^ 2)) :
    ∃ ε C₁ K τ₁ τ₂ κ₀ b T : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 1 ≤ C₁ ∧ 0 < K ∧ 0 < τ₁ ∧ 0 < τ₂ ∧
      0 < κ₀ ∧ 0 < b ∧ (τ₁ + τ₂) * b ^ 2 ≤ 1 / 2 ∧ 0 < T ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (x0 : (s.history.stageAt (sliceTop s)).Carrier) (r0 : ℝ), 0 < r0 →
        r0 ≤ b * Real.sqrt s.time →
        (∀ n (i : Fin (F.tower.history n).eventCount),
          (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
          ∀ h, C₁ * (Hp.records n i).nominalRadius h ≤ r0) →
        (∀ q ∈ riemannianBallOf
            (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time) x0 r0,
          SectionalBoundedBelowAt
            (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time)
            q (-(r0 ^ 2)⁻¹)) →
        (∀ z ∈ riemannianBallOf
            (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time) x0 r0,
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ r0 →
            ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time)
                z ρ) →
        ∃ (a : Icc (0 : ℝ) s.history.horizon) (hat : a ≤ sliceTop s)
          (X : BackwardPointTrace s.history (s.history.activeStage a)
            (s.history.activeStage (sliceTop s)) (s.history.activeStage_mono hat) x0),
          (a : ℝ) = s.time - τ₁ * r0 ^ 2 ∧
          ∀ (u : Icc (0 : ℝ) s.history.horizon) (hau : a ≤ u) (hut : u ≤ sliceTop s),
            s.history.isTracedRegion u
              (X.point (s.history.activeStage u) (s.history.activeStage_mono hau)
                (s.history.activeStage_mono hut))
              (κ₀ * r0) (τ₂ * r0 ^ 2) (K * (r0 ^ 2)⁻¹) :=
  exists_traced_regions_of_uniform_step Hp hdec hP2 hscale (exists_traced_regions_of_seed_and_uniform_contracts Hp hSeed hU)

end DifferentialGeometry.RicciFlow.LongTime
