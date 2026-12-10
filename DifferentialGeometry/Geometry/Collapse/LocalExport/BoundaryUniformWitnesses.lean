module

public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.BufferedRadialFunctionAtScale
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.RadialAnnularBand
public import DifferentialGeometry.Geometry.Collapse.DistanceSmoothing.BufferedRadialFunctionAtScale
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.FiniteJointZeroCompactness
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPairData
public import DifferentialGeometry.Geometry.Collapse.SublevelCore.UniformJointScaleConeRadial
public import DifferentialGeometry.Analysis.Calculus.UniformParameter
public import DifferentialGeometry.Geometry.Comparison.SectionalLowerBoundScaling

public section


set_option autoImplicit false

noncomputable section

open Set Filter Bundle Metric Function Manifold
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

theorem completion_original_buffer :
    ∃ δStar > 0, ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
      (g : SmoothRiemannianMetric W.model W.Carrier) (K : ℕ) (δ : ℝ),
      2 ≤ K → 0 ≤ δ → δ ≤ δStar → NearlyCuspidalBoundary W g K δ →
      boundaryVolumeCollapsed W g δ → ∀ {A : ℝ → ℝ}, curvatureDerivativesControlled g K A δ →
      (∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) →
      ∀ (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤)),
        (∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
          ĝ.inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x) →
      ∀ {n w' : ℝ}, 3 ≤ n → δ * (16 * n ^ 4) ≤ 1 → n⁻¹ ≤ w' →
        w' < euclideanThreeUnitBallVolume →
      ∀ (p : W.pieceInterior ⊤), ENNReal.ofReal 5 < distanceToBoundary W g p →
      ∀ {r : ℝ}, 0 < r → r ≤ 2 * Comparison.Volume.firstVolumeScale g p w' →
      ∀ {s : ℝ}, 0 < s → 3200 * s < n →
        ∀ y ∈ @Metric.ball _ (inducedMetricSpace ĝ).toPseudoMetricSpace p (400 * (s * r)),
          Comparison.SectionalBoundedBelowAt ĝ y (-((1 / 60) ^ 2 * (s * r)⁻¹ ^ 2)) := by
  obtain ⟨δS, hδS, hpair⟩ := volume_and_curvature_data_at_scale.{0}
  refine ⟨δS, hδS, ?_⟩
  intro W _ g K δ hK hδ0 hδ B hcoll A hder hA ĝ heq n w' hn hδn hwn hwc p hp r hr hrp s hs hsn
    y hy
  have hnpos : 0 < n := by linarith
  have hdat := hpair W g K δ hK hδ0 hδ B hcoll hder hA hn hδn hwn hwc p.val hr hrp
  have hpd := completion_pair_data W g ĝ heq p hp hr
    (hdat.2.2.2 (lt_of_le_of_lt zero_le hp)) (R := n / 8) (by positivity) (by linarith)
  have hsec := hpd.2.1 (-((n / 4) ^ 2)⁻¹) (fun y' hy' => hdat.2.1 y'
    (DifferentialGeometry.riemannianBallOf_mono _ _ (by linarith) hy'))
  let := inducedMetricSpace ĝ
  have hy' : y ∈ riemannianBallOf (normalizedCenterMetric ĝ r hr) p (n / 8) := by
    change riemannianEDistOf (normalizedCenterMetric ĝ r hr) p y < ENNReal.ofReal (n / 8)
    rw [riemannianEDistOf_normalizedCenterMetric ĝ (inducedMetricSpace_hmetric ĝ) hr,
      MetricSpace.rescale_dist]
    have hd : dist p y < 400 * (s * r) := by rw [dist_comm]; exact Metric.mem_ball.mp hy
    have hlt : r⁻¹ * dist p y < n / 8 := by
      rw [inv_mul_lt_iff₀ hr]
      nlinarith
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt
  have h := hsec y hy'
  rw [normalizedCenterMetric_eq_scaleMetric, Comparison.SectionalBoundedBelowAt.scaleMetric_iff] at h
  refine h.mono ?_
  have h60 : 60 * s ≤ n / 4 := by linarith
  have hsq : ((n / 4) ^ 2)⁻¹ ≤ ((60 * s) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h60 2)
  have hid : (1 / 60) ^ 2 * (s * r)⁻¹ ^ 2 = ((60 * s) ^ 2)⁻¹ * r⁻¹ ^ 2 := by
    ring
  rw [hid, neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

theorem uniform_joint_zero_witnesses_boundary :
    ∃ δStar > 0, ∀ (K : ℕ), 10 ≤ K → ∀ (A : ℝ → ℝ),
      (∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) →
      ∀ {Λ w : ℝ}, 0 < Λ → 0 < w → w < 4 * Real.pi / 3 →
      ∀ {ε δ' e T : ℝ}, 0 < ε → ε < 1 → 0 < δ' → 0 < e → e < 1 / 40 →
      ∀ {δ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ δStar →
      ∀ (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier),
        (∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ n)) →
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ n)) →
        (∀ n, curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀ n)) →
      ∀ (ĝ : ∀ n, SmoothRiemannianMetric (𝓡 3) ((W n).pieceInterior ⊤)),
        (∀ n, DifferentialGeometry.RiemannianMetricComplete (I := 𝓡 3) (ĝ n)) →
        (∀ n (x : (W n).pieceInterior ⊤), ENNReal.ofReal 4 ≤ distanceToBoundary (W n) (g n) x →
          (ĝ n).inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric (W n) (g n) ⊤).inner x) →
      ∃ V : ℝ, T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < δ' ∧ ∀ᶠ n in atTop,
        letI := inducedMetricSpace (ĝ n)
        ∀ (p : (W n).pieceInterior ⊤), ENNReal.ofReal 5 < distanceToBoundary (W n) (g n) p →
        ∀ (r : ℝ) (hr : 0 < r),
        r ≤ 2 * Comparison.Volume.firstVolumeScale (g n) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3)) →
        ∃ s ∈ Icc T V, ∃ hs : 0 < s,
        ∃ (N : Type) (mN : MetricSpace N) (cN : ChartedSpace E3 N),
          letI := mN
          letI := cN
          ∃ (_ : IsManifold I3 ∞ N)
            (G : ContMDiffRiemannianMetric I3 ((K - 1 : ℕ) : ℕ∞ω) E3
              (TangentSpace I3 : N → Type _))
            (q : N),
            ProperSpace N ∧ ConnectedSpace N ∧
            (letI : RiemannianBundle (fun x : N => TangentSpace I3 x) := ⟨G.toRiemannianMetric⟩
             IsRiemannianManifold I3 N) ∧
            (∀ (x : N) (u₁ u₂ : TangentSpace I3 x), 0 ≤ G.sectionalCurvature x u₁ u₂) ∧
            Comparison.fourPointComparison 0 (univ : Set N) ∧
            (∀ x y : N, ∃ f : Icc (0 : ℝ) 1 → N, Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧
              f ⟨1, by norm_num⟩ = y ∧ ∀ t₁ t₂, dist (f t₁) (f t₂) = dist x y * dist t₁ t₂) ∧
            ∃ (C : Type) (mC : MetricSpace C) (o : C), Nonempty (DifferentialGeometry.Geometry.Metric.RadialConeData o) ∧
              ProperSpace C ∧
              (∀ τ : ℝ, 0 < τ → τ < 1 → ∃ R₀ : ℝ, ∀ R' : ℝ, ∀ hR' : 0 < R', R₀ ≤ R' →
                Nonempty (@KleinerLottApprox N C (mN.rescale R'⁻¹ (inv_pos.mpr hR')) mC q o τ)) ∧
            ∃ (Ns : Type) (_ : TopologicalSpace Ns) (_ : ChartedSpace E3 Ns)
              (_ : IsManifold I3 ∞ Ns) (_ : Ns ≃ₜ N),
              (∀ y ∈ Metric.ball p (400 * (s * r)),
                Comparison.SectionalBoundedBelowAt (ĝ n) y (-((1 / 60) ^ 2 * (s * r)⁻¹ ^ 2))) ∧
              Nonempty (@KleinerLottApprox ((W n).pieceInterior ⊤) C
                ((inducedMetricSpace (ĝ n)).rescale (s * r)⁻¹ (inv_pos.mpr (mul_pos hs hr))) mC
                p o δ) ∧
              (letI := (inducedMetricSpace (ĝ n)).rescale (s * r)⁻¹
                (inv_pos.mpr (mul_pos hs hr))
              let gR := scaleMetric ((s * r)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (mul_pos hs hr)) 2)
                (ĝ n)
              ∃ F : (W n).pieceInterior ⊤ → ℝ, LipschitzWith (Real.toNNReal (1 + ε)) F ∧
                (∃ O : Set ((W n).pieceInterior ⊤), IsOpen O ∧
                  {x : (W n).pieceInterior ⊤ | 3 / 40 ≤ dist x p ∧ dist x p ≤ 11} ⊆ O ∧
                  ContMDiffOn I3 𝓘(ℝ, ℝ) ∞ F O) ∧
                (∀ x, |F x - Metric.infDist x {p}| < e) ∧
                (∀ x, x ∉ {x : (W n).pieceInterior ⊤ | 1 / 20 < dist x p ∧ dist x p < 20} →
                  F x = Metric.infDist x {p}) ∧
                (∀ x y, |(F x - Metric.infDist x {p}) - (F y - Metric.infDist y {p})| ≤
                  ε * dist x y) ∧
                (∀ x, 0 ≤ F x) ∧ F p = 0 ∧
                (∀ q' ∈ {x : (W n).pieceInterior ⊤ | 1 / 10 ≤ dist x p ∧ dist x p ≤ 10},
                  1 - ε ≤ Real.sqrt (gR.inner q' (gradFun gR F q') (gradFun gR F q')) ∧
                    Real.sqrt (gR.inner q' (gradFun gR F q') (gradFun gR F q')) ≤ 1 + ε) ∧
                (∀ x, F x ∈ Icc (1 / 5 : ℝ) 2 → 1 / 5 - e < dist x p ∧ dist x p < 2 + e) ∧
                F ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆
                  {x : (W n).pieceInterior ⊤ | 1 / 10 ≤ dist x p ∧ dist x p ≤ 10} ∧
                (∃ O' : Set ((W n).pieceInterior ⊤), IsOpen O' ∧ F ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ O' ∧
                  ContMDiffOn I3 𝓘(ℝ, ℝ) ∞ F O' ∧ ∀ q' ∈ O', gradFun gR F q' ≠ 0) ∧
                ∃ L : ℝ, 0 ≤ L ∧ (∀ t, |deriv (annularCutoff cutoffProfile) t| ≤ L) ∧
                  ContMDiff I3 𝓘(ℝ, ℝ) ∞ (fun x => annularCutoff cutoffProfile (F x)) ∧
                  (∀ x, annularCutoff cutoffProfile (F x) ∈ Icc (0 : ℝ) 1) ∧
                  (∀ x, F x ∈ Icc (3 / 10 : ℝ) (4 / 5) → annularCutoff cutoffProfile (F x) = 1) ∧
                  tsupport (fun x => annularCutoff cutoffProfile (F x)) ⊆
                    {x : (W n).pieceInterior ⊤ | 1 / 5 - e < dist x p ∧ dist x p < 9 / 10 + e} ∧
                  ∀ q', Real.sqrt (gR.inner q'
                    (gradFun gR (fun x => annularCutoff cutoffProfile (F x)) q')
                    (gradFun gR (fun x => annularCutoff cutoffProfile (F x)) q')) ≤
                      L * (1 + ε)) ∧
              ∀ ρ' ∈ Icc (1 / 5 : ℝ) 2,
                ∃ Ψ : PartialDiffeomorph I3 I3 ((W n).pieceInterior ⊤) Ns ∞,
                  Ψ.source = Metric.ball p (ρ' * (s * r)) ∧ Ψ.target = univ := by
  obtain ⟨δ1, hδ1, hseqH⟩ := normalized_sequence_hypotheses_boundary.{0}
  obtain ⟨δ2, hδ2, hbuf⟩ := completion_original_buffer
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, ?_⟩
  intro K hK A hA Λ w hΛ hw hwc ε δ' e T hε hε1 hδ' he he1 δ₀ hδ₀ hδ₀S W _ g B hcoll hder ĝ
    hcomp heq
  have instNZ_BDRY3 : NeZero (Module.finrank ℝ E3) :=
    ⟨by rw [finrank_euclideanSpace_fin]; norm_num⟩
  let instM_BDRY3 : ∀ n, MetricSpace ((W n).pieceInterior ⊤) := fun n => inducedMetricSpace (ĝ n)
  have instC_BDRY3 : ∀ n, CompleteSpace ((W n).pieceInterior ⊤) := fun n =>
    completeSpace_completion (W n) (ĝ n) (hcomp n)
  have hw'0 : 0 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) := by positivity
  have hw'c : w / (2 * (1 + 2 * Λ⁻¹) ^ 3) < euclideanThreeUnitBallVolume := by
    have h1 : 1 ≤ 1 + 2 * Λ⁻¹ :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) (inv_nonneg.mpr hΛ.le))
    have h2 : 1 ≤ 2 * (1 + 2 * Λ⁻¹) ^ 3 :=
      (by norm_num : (1 : ℝ) ≤ 2).trans
        (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (n := 3) h1))
    calc w / (2 * (1 + 2 * Λ⁻¹) ^ 3) ≤ w := div_le_self hw.le h2
      _ < euclideanThreeUnitBallVolume := hwc
  obtain ⟨δ, hδ0, hδδ', hδr⟩ :=
    DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.exists_pos_lt_radialSmoothingConeError
      (θ := ε / 4) (by positivity) hδ'
  have hδ1' : δ < 1 := by
    have hle : DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.radialSmoothingConeError
        (ε / 4) ≤ 1 / 600 := min_le_left _ _
    linarith
  obtain ⟨V, hTV, α₀, hGC⟩ := Analysis.exists_uniform_parameter_interval_of_eventual_witnesses
    (X := fun n => {pr : (W n).pieceInterior ⊤ × ℝ //
      ENNReal.ofReal 5 < distanceToBoundary (W n) (g n) pr.1 ∧ 0 < pr.2 ∧
        pr.2 ≤ 2 * Comparison.Volume.firstVolumeScale (g n) pr.1 (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))})
    (fun n y s => ∃ hs : 0 < s,
      ∃ (N : Type) (mN : MetricSpace N) (cN : ChartedSpace E3 N),
        letI := mN
        letI := cN
        ∃ (_ : IsManifold I3 ∞ N)
          (G : ContMDiffRiemannianMetric I3 ((K - 1 : ℕ) : ℕ∞ω) E3
            (TangentSpace I3 : N → Type _))
          (q : N),
          ProperSpace N ∧ ConnectedSpace N ∧
          (letI : RiemannianBundle (fun x : N => TangentSpace I3 x) := ⟨G.toRiemannianMetric⟩
           IsRiemannianManifold I3 N) ∧
          (∀ (x : N) (u₁ u₂ : TangentSpace I3 x), 0 ≤ G.sectionalCurvature x u₁ u₂) ∧
          Comparison.fourPointComparison 0 (univ : Set N) ∧
          (∀ x y : N, ∃ f : Icc (0 : ℝ) 1 → N, Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧
            f ⟨1, by norm_num⟩ = y ∧ ∀ t₁ t₂, dist (f t₁) (f t₂) = dist x y * dist t₁ t₂) ∧
          ∃ (C : Type) (mC : MetricSpace C) (o : C), Nonempty (DifferentialGeometry.Geometry.Metric.RadialConeData o) ∧
            ProperSpace C ∧
            (∀ τ : ℝ, 0 < τ → τ < 1 → ∃ R₀ : ℝ, ∀ R' : ℝ, ∀ hR' : 0 < R', R₀ ≤ R' →
              Nonempty (@KleinerLottApprox N C (mN.rescale R'⁻¹ (inv_pos.mpr hR')) mC q o τ)) ∧
          ∃ (Ns : Type) (_ : TopologicalSpace Ns) (_ : ChartedSpace E3 Ns)
            (_ : IsManifold I3 ∞ Ns) (_ : Ns ≃ₜ N),
            Nonempty (@KleinerLottApprox ((W n).pieceInterior ⊤) C
              ((instM_BDRY3 n).rescale (s * y.1.2)⁻¹ (inv_pos.mpr (mul_pos hs y.2.2.1))) mC
              y.1.1 o δ) ∧
            ∀ ρ' ∈ Icc (1 / 5 : ℝ) 2,
              ∃ Ψ : PartialDiffeomorph I3 I3 ((W n).pieceInterior ⊤) Ns ∞,
                Ψ.source = Metric.ball y.1.1 (ρ' * (s * y.1.2)) ∧ Ψ.target = univ) T
    (by
      intro a ha z
      obtain ⟨hmetric', hv0, hvol', hcurv', hη, hL, hsec'⟩ :=
        hseqH K (by omega) A hA hw'0 hw'c hδ₀ (hδ₀S.trans (min_le_left _ _)) W g B hcoll hder ĝ
          heq a ha (fun j => (z j).1.1) (fun j => (z j).2.1) (fun j => (z j).1.2)
          (fun j => (z j).2.2.1) (fun j => (z j).2.2.2)
      obtain ⟨k, hk, N, mN, cN, hMN, G, q, hprop, hconn, hRiem, hsecG, hGH, _, _, _, -, -, Ns,
          tNs, cNs, hNs, hhom, R₃, h3⟩ :=
        @finite_model_ball_type_all_scales K hK 1 _ one_pos hv0
          (fun R => (2 : ℝ) ^ (K + 2) *
            boundaryDerivativeConstant A K (2 * R + 2) (w / (2 * (1 + 2 * Λ⁻¹) ^ 3)))
          (fun j => (W (a j)).pieceInterior ⊤)
          (fun j => (instM_BDRY3 (a j)).rescale ((z j).1.2)⁻¹ (inv_pos.mpr (z j).2.2.1))
          (fun j => inferInstance) (fun j => inferInstance) (fun j => inferInstance)
          (fun j => ((instM_BDRY3 (a j)).rescale_completeSpace_iff _ _).mpr (instC_BDRY3 (a j)))
          (fun j => GraphManifold.Seifert.connectedSpace_pieceInterior_top (W (a j)))
          (fun j => normalizedCenterMetric (ĝ (a j)) ((z j).1.2) (z j).2.2.1) hmetric'
          (fun j => (z j).1.1) hvol' hcurv' _ _ hη hL hsec'
      obtain ⟨C, mC, o, ⟨Hc⟩, hCp, -, -, hcone⟩ :=
        DifferentialGeometry.Geometry.Metric.Approximation.exists_finite_cone_package_of_limit (by omega : 3 ≤ K) G hRiem hsecG q
      let instRB_BDRY3 : RiemannianBundle (fun x : N => TangentSpace I3 x) :=
        ⟨G.toRiemannianMetric⟩
      have instRM_BDRY3 : IsRiemannianManifold I3 N := hRiem
      have hGnorm : ∀ (x : N) (u : TangentSpace I3 x),
          ‖u‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x u u)) := by
        intro x u
        rw [← ofReal_norm, norm_eq_sqrt_real_inner]
        rfl
      have hn : (2 : ℕ∞ω) ≤ ((K - 1 : ℕ) : ℕ∞ω) := by exact_mod_cast (show 2 ≤ K - 1 by omega)
      have hfour : Comparison.fourPointComparison 0 (univ : Set N) :=
        DifferentialGeometry.Geometry.Comparison.FiniteMetric.fourPointComparison_zero_univ_finite G hn
          hGnorm hsecG
      have hseg : ∀ x y : N, ∃ f : Icc (0 : ℝ) 1 → N, Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧
          f ⟨1, by norm_num⟩ = y ∧ ∀ t₁ t₂, dist (f t₁) (f t₂) = dist x y * dist t₁ t₂ :=
        fun x y => Metric.exists_metric_segment_of_approximate_midpoints
          (DifferentialGeometry.Geometry.Comparison.FiniteMetric.approximate_midpoints_finite G hn
            hGnorm) x y
      obtain ⟨Hb, hHb, hsecM⟩ := @DifferentialGeometry.Geometry.Comparison.exists_curvature_scale_along_of_eventual
        (fun j => (W (a j)).pieceInterior ⊤)
        (fun j => (instM_BDRY3 (a j)).rescale ((z j).1.2)⁻¹ (inv_pos.mpr (z j).2.2.1))
        (fun j => inferInstance) (fun j => inferInstance)
        (fun j => normalizedCenterMetric (ĝ (a j)) ((z j).1.2) (z j).2.2.1) hmetric'
        (fun j => (z j).1.1) _ _ hη hL hsec' k hk
      have hsecS : ∀ j, ∀ y ∈ @Metric.ball ((W (a (k j))).pieceInterior ⊤)
          ((instM_BDRY3 (a (k j))).rescale ((z (k j)).1.2)⁻¹
            (inv_pos.mpr (z (k j)).2.2.1)).toPseudoMetricSpace ((z (k j)).1.1) (Hb j),
          Comparison.SectionalBoundedBelowAt (scaleMetric (((z (k j)).1.2)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (z (k j)).2.2.1) 2) (ĝ (a (k j)))) y (-((Hb j)⁻¹ ^ 2)) := by
        intro j y hy
        rw [← normalizedCenterMetric_eq_scaleMetric]
        exact hsecM j y hy
      obtain ⟨R₀, hR₀, hall⟩ := exists_scale_eventually_normalized_cone_radial_witnesses
        (M := fun j => (W (a (k j))).pieceInterior ⊤) (fun j => ĝ (a (k j)))
        (fun j => inducedMetricSpace_hmetric (ĝ (a (k j))))
        (fun j => (z (k j)).1.2) (fun j => (z (k j)).2.2.1) hGH Hc hcone Hb hHb hsecS
        hδ0 hδ1' hε hε1 he he1
      have hR0 : R₀ ≤ max (max R₀ R₃) T := (le_max_left _ _).trans (le_max_left _ _)
      have hR3 : R₃ ≤ max (max R₀ R₃) T := (le_max_right _ _).trans (le_max_left _ _)
      have hR : 0 < max (max R₀ R₃) T := hR₀.trans_le hR0
      refine ⟨k, hk, max (max R₀ R₃) T, le_max_right _ _, ?_⟩
      filter_upwards [hall _ hR hR0, h3 _ hR3] with j hj1 hj3
      refine ⟨hR, N, mN, cN, hMN, G, q, hprop, hconn, hRiem, hsecG, hfour, hseg, C, mC, o, ⟨Hc⟩,
        hCp, hcone, Ns, tNs, cNs, hNs, hhom, hj1.1, fun ρ' hρ' => ?_⟩
      obtain ⟨Ψ, hΨs, hΨt⟩ := hj3 ρ' hρ'
      refine ⟨Ψ, ?_, hΨt⟩
      rw [hΨs]
      ext x
      change ((z (k j)).1.2)⁻¹ * dist x (z (k j)).1.1 < ρ' * max (max R₀ R₃) T ↔
        dist x (z (k j)).1.1 < ρ' * (max (max R₀ R₃) T * (z (k j)).1.2)
      rw [inv_mul_lt_iff₀ (z (k j)).2.2.1]
      have hcomm : (z (k j)).1.2 * (ρ' * max (max R₀ R₃) T) =
          ρ' * (max (max R₀ R₃) T * (z (k j)).1.2) := by
        rw [mul_left_comm, mul_comm ((z (k j)).1.2)]
      rw [hcomm])
  refine ⟨V, hTV, δ, hδ0, hδδ', ?_⟩
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop α₀, hnR.eventually_ge_atTop 3,
    hnR.eventually_ge_atTop (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))⁻¹,
    hnR.eventually_gt_atTop (3200 * V)] with n hnα hn3 hnw hnV
  intro p hp r hr hrv
  obtain ⟨s, hsI, hs, N, mN, cN, hMN, G, q, hprop, hconn, hRiem, hsecG, hfour, hseg, C, mC, o,
      ⟨Hc⟩, hCp, hcone, Ns, tNs, cNs, hNs, hhom, ⟨φ⟩, h3⟩ := hGC n hnα ⟨(p, r), hp, hr, hrv⟩
  have h1 : 1 ≤ n := by exact_mod_cast ((by norm_num : (1 : ℝ) ≤ 3).trans hn3)
  have hn0 : (0 : ℝ) < n := (by norm_num : (0 : ℝ) < 3).trans_le hn3
  have hbuf' := hbuf (W n) (g n) K _ (by omega) (boundaryCounterexampleRatio_pos hδ₀ h1).le
    ((boundaryCounterexampleRatio_le δ₀ n).trans (hδ₀S.trans (min_le_right _ _))) (B n)
    (hcoll n) (hder n) hA (ĝ n) (heq n) hn3 (boundaryCounterexampleRatio_mul_le δ₀ h1)
    ((inv_le_comm₀ hn0 hw'0).mpr hnw) hw'c p hp hr hrv hs
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsI.2 (by norm_num)) hnV)
  exact ⟨s, hsI, hs, N, mN, cN, hMN, G, q, hprop, hconn, hRiem, hsecG, hfour, hseg, C, mC, o,
    ⟨Hc⟩, hCp, hcone, Ns, tNs, cNs, hNs, hhom, hbuf', ⟨φ⟩,
    DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.exists_buffered_radial_cutoff_of_kleinerLottApprox_at_scale (ĝ n) (inducedMetricSpace_hmetric (ĝ n))
      (mul_pos hs hr) φ Hc hbuf' hε hε1 hδr he he1, h3⟩

theorem witnesses_at_scale_boundary :
    ∃ δStar > 0, ∀ (K : ℕ), 10 ≤ K → ∀ (A : ℝ → ℝ),
      (∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) →
      ∀ {Λ w : ℝ}, 0 < Λ → 0 < w → w < 4 * Real.pi / 3 →
      ∀ {δ' T : ℝ}, 0 < δ' →
      ∀ {δ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ δStar →
      ∀ (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier),
        (∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ n)) →
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ n)) →
        (∀ n, curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀ n)) →
      ∀ (ĝ : ∀ n, SmoothRiemannianMetric (𝓡 3) ((W n).pieceInterior ⊤)),
        (∀ n, DifferentialGeometry.RiemannianMetricComplete (I := 𝓡 3) (ĝ n)) →
        (∀ n (x : (W n).pieceInterior ⊤), ENNReal.ofReal 4 ≤ distanceToBoundary (W n) (g n) x →
          (ĝ n).inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric (W n) (g n) ⊤).inner x) →
      ∃ V : ℝ, T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < δ' ∧ ∀ᶠ n in atTop,
        letI := inducedMetricSpace (ĝ n)
        ∀ (ρ : (W n).Carrier → ℝ) (hρ : ∀ p, 0 < ρ p),
        (∀ p, ρ p < 2 * Comparison.Volume.firstVolumeScale (g n) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) →
        ∀ (p : (W n).pieceInterior ⊤), ENNReal.ofReal 5 < distanceToBoundary (W n) (g n) p →
        ∃ s ∈ Icc T V, ∃ hs : 0 < s,
          (∀ y ∈ Metric.ball p (400 * (s * ρ p)),
            Comparison.SectionalBoundedBelowAt (ĝ n) y (-((1 / 60) ^ 2 * (s * ρ p)⁻¹ ^ 2))) ∧
          ∃ (C : Type) (mC : MetricSpace C) (o : C), Nonempty (DifferentialGeometry.Geometry.Metric.RadialConeData o) ∧
            Nonempty (@KleinerLottApprox ((W n).pieceInterior ⊤) C
              ((inducedMetricSpace (ĝ n)).rescale (s * ρ p)⁻¹ (inv_pos.mpr (mul_pos hs (hρ p))))
              mC p o δ) := by
  obtain ⟨δS, hδS, hmain⟩ := uniform_joint_zero_witnesses_boundary
  refine ⟨δS, hδS, ?_⟩
  intro K hK A hA Λ w hΛ hw hwc δ' T hδ' δ₀ hδ₀ hδ₀S W _ g B hcoll hder ĝ hcomp heq
  obtain ⟨V, hTV, δ, hδ0, hδδ', hev⟩ := hmain K hK A hA hΛ hw hwc (ε := 1 / 2) (e := 1 / 80)
    (T := T) (by norm_num) (by norm_num) hδ' (by norm_num) (by norm_num) hδ₀ hδ₀S W g B hcoll
    hder ĝ hcomp heq
  refine ⟨V, hTV, δ, hδ0, hδδ', ?_⟩
  filter_upwards [hev] with n hn ρ hρ hρw p hp
  obtain ⟨s, hsI, hs, N, mN, cN, hMN, G, q, -, -, -, -, -, -, C, mC, o, hC, -, -, Ns, tNs, cNs,
    hNs, hhom, hbuf, hφ, -⟩ := hn p hp (ρ p) (hρ p) (hρw p).le
  exact ⟨s, hsI, hs, hbuf, C, mC, o, hC, hφ⟩

end DifferentialGeometry.Geometry.Collapse
