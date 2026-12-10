module

public import DifferentialGeometry.Geometry.Comparison.CurvatureRescaling
public import DifferentialGeometry.Analysis.Calculus.Cutoff.AnnularCutoffComp
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.RadialFunction
public import DifferentialGeometry.Geometry.Collapse.GoodAnnulusConeScaleFull
public import DifferentialGeometry.Geometry.Collapse.GoodAnnulusConeScaleRiemannian
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace

public section

set_option autoImplicit false

noncomputable section
open Set Filter
open scoped Manifold ContDiff ENNReal Topology
open Bundle
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Comparison.DistanceSmoothing

universe u w z

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type u} [mM : ∀ α, MetricSpace (M α)] [∀ α, ChartedSpace H (M α)]
  [∀ α, IsManifold I ∞ (M α)] [∀ α, T2Space (TangentBundle I (M α))]
  [∀ α, SigmaCompactSpace (M α)] [∀ α, CompleteSpace (M α)]

theorem exists_eventual_annularCutoff (g : ∀ α, SmoothRiemannianMetric I (M α))
    (hmetric : ∀ α a b, riemannianEDistOf (g α) a b = ENNReal.ofReal (dist a b))
    (ρ : ∀ α, M α → ℝ) (hρ : ∀ α x, 0 < ρ α x) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hsec : ∀ α (p : M α), ∀ y ∈ riemannianBallOf (g α) p (L α * ρ α p),
      SectionalBoundedBelowAt (g α) y (-((L α * ρ α p) ^ 2)⁻¹))
    {ε e T : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (he : 0 < e) (he1 : e < 1 / 40) (hT : 0 < T) :
    ∃ V : ℝ, T ≤ V ∧ ∃ α₀ : ℕ, ∀ α : ℕ, α₀ < α → ∀ p : M α,
      ∃ s : ℝ, ∃ hs : 0 < s, T ≤ s ∧ s ≤ V ∧
      letI : MetricSpace (M α) :=
        (mM α).rescale (s * ρ α p)⁻¹ (inv_pos.mpr (mul_pos hs (hρ α p)))
      let ĝ : SmoothRiemannianMetric I (M α) := scaleMetric ((s * ρ α p)⁻¹ ^ 2)
        (pow_pos (inv_pos.mpr (mul_pos hs (hρ α p))) 2) (g α)
      (∀ x y, riemannianEDistOf ĝ x y = ENNReal.ofReal (dist x y)) ∧
      (∃ (C : Type) (mC : MetricSpace C) (o : C), Nonempty (@DifferentialGeometry.Geometry.Metric.RadialConeData C mC o) ∧
        Nonempty (@KleinerLottApprox (M α) C _ mC p o (radialSmoothingConeError (ε / 4) / 2))) ∧
      ∃ F : M α → ℝ, LipschitzWith (Real.toNNReal (1 + ε)) F ∧
        (∃ O : Set (M α), IsOpen O ∧ {x : M α | 1 / 10 ≤ dist x p ∧ dist x p ≤ 10} ⊆ O ∧
          ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O) ∧
        (∀ x, |F x - Metric.infDist x {p}| < e) ∧
        (∀ x, x ∉ {x : M α | 1 / 20 < dist x p ∧ dist x p < 20} → F x = Metric.infDist x {p}) ∧
        (∀ x y, |(F x - Metric.infDist x {p}) - (F y - Metric.infDist y {p})| ≤ ε * dist x y) ∧
        (∀ x, 0 ≤ F x) ∧ F p = 0 ∧
        (∀ q ∈ {x : M α | 1 / 10 ≤ dist x p ∧ dist x p ≤ 10},
          1 - ε ≤ Real.sqrt (ĝ.inner q (gradFun ĝ F q) (gradFun ĝ F q)) ∧
            Real.sqrt (ĝ.inner q (gradFun ĝ F q) (gradFun ĝ F q)) ≤ 1 + ε) ∧
        F ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ {x : M α | 1 / 10 ≤ dist x p ∧ dist x p ≤ 10} ∧
        ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => annularCutoff cutoffProfile (F x)) ∧
        HasCompactSupport (fun x => annularCutoff cutoffProfile (F x)) ∧
        (∀ x, annularCutoff cutoffProfile (F x) ∈ Icc (0 : ℝ) 1) ∧
        (∀ x, F x ∈ Icc (3 / 10 : ℝ) (4 / 5) → annularCutoff cutoffProfile (F x) = 1) ∧
        tsupport (fun x => annularCutoff cutoffProfile (F x)) ⊆
          {x : M α | 1 / 5 - e < dist x p ∧ dist x p < 9 / 10 + e} ∧
        ∀ q, Real.sqrt (ĝ.inner q (gradFun ĝ (fun x => annularCutoff cutoffProfile (F x)) q)
          (gradFun ĝ (fun x => annularCutoff cutoffProfile (F x)) q)) ≤
            (⨆ t, |deriv (annularCutoff cutoffProfile) t|) * (1 + ε) := by
  have hrsce := radialSmoothingConeError_pos (θ := ε / 4) (by positivity)
  have hrsce1 : radialSmoothingConeError (ε / 4) ≤ 1 / 600 := min_le_left _ _
  have hδ0 : 0 < radialSmoothingConeError (ε / 4) / 2 := by positivity
  have hδ1 : radialSmoothingConeError (ε / 4) / 2 < 1 := by linarith only [hrsce1]
  have hδr : radialSmoothingConeError (ε / 4) / 2 < radialSmoothingConeError (ε / 4) := by
    linarith only [hrsce]
  obtain ⟨V, hTV, α₁, h24⟩ := exists_good_annulus_cone_scale g hmetric ρ hρ hL hsec hδ0 hδ1 hT
  obtain ⟨α₂, hα₂⟩ := eventually_atTop.mp (hL.eventually (eventually_ge_atTop (400 * V)))
  refine ⟨V, hTV, max α₁ α₂, fun α hα p => ?_⟩
  obtain ⟨s, hs, hTs, hsV, C, mC, o, ⟨Hc⟩, hid, ⟨φ⟩⟩ :=
    h24 α ((le_max_left _ _).trans_lt hα) p
  have hLα : 400 * V ≤ L α := hα₂ α ((le_max_right _ _).trans hα.le)
  have hcpos : 0 < s * ρ α p := mul_pos hs (hρ α p)
  have hρpos := hρ α p
  have hsec' : ∀ y ∈ @Metric.ball (M α) ((mM α).rescale (s * ρ α p)⁻¹
      (inv_pos.mpr hcpos)).toPseudoMetricSpace p 400,
      SectionalBoundedBelowAt (scaleMetric ((s * ρ α p)⁻¹ ^ 2)
        (pow_pos (inv_pos.mpr hcpos) 2) (g α)) y (-(1 / 60) ^ 2) := by
    intro y hy
    change (s * ρ α p)⁻¹ * dist y p < 400 at hy
    rw [inv_mul_lt_iff₀ hcpos] at hy
    rw [mul_comm (s * ρ α p) 400] at hy
    have h400 : 400 * (s * ρ α p) ≤ L α * ρ α p := by
      calc
        400 * (s * ρ α p) = (400 * s) * ρ α p := (mul_assoc _ _ _).symm
        _ ≤ (400 * V) * ρ α p :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsV (by norm_num)) hρpos.le
        _ ≤ L α * ρ α p := mul_le_mul_of_nonneg_right hLα hρpos.le
    have hyL : dist p y < L α * ρ α p := by
      rw [dist_comm]
      exact hy.trans_le h400
    have hmem : y ∈ riemannianBallOf (g α) p (L α * ρ α p) := by
      change riemannianEDistOf (g α) p y < ENNReal.ofReal (L α * ρ α p)
      rw [hmetric]
      have hV : 0 < V := hT.trans_le hTV
      have hLpos : 0 < L α * ρ α p :=
        (mul_pos (by norm_num : (0 : ℝ) < 400) hcpos).trans_le h400
      exact (ENNReal.ofReal_lt_ofReal_iff hLpos).mpr hyL
    rw [SectionalBoundedBelowAt.scaleMetric_iff]
    refine (hsec α p y hmem).mono ?_
    have h60 : 60 * (s * ρ α p) ≤ L α * ρ α p :=
      (mul_le_mul_of_nonneg_right (by norm_num : (60 : ℝ) ≤ 400) hcpos.le).trans h400
    have hsq : (60 * (s * ρ α p)) ^ 2 ≤ (L α * ρ α p) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h60 2
    have hinv : ((L α * ρ α p) ^ 2)⁻¹ ≤ ((60 * (s * ρ α p)) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hsq
    have heq : -(1 / 60 : ℝ) ^ 2 * (s * ρ α p)⁻¹ ^ 2 = -((60 * (s * ρ α p)) ^ 2)⁻¹ := by
      field_simp
    rw [heq]
    exact neg_le_neg hinv
  refine ⟨s, hs, hTs, hsV, ?_⟩
  let mR : MetricSpace (M α) := (mM α).rescale (s * ρ α p)⁻¹ (inv_pos.mpr hcpos)
  let ĝ : SmoothRiemannianMetric I (M α) := scaleMetric ((s * ρ α p)⁻¹ ^ 2)
    (pow_pos (inv_pos.mpr hcpos) 2) (g α)
  let : RiemannianBundle (fun x : M α => TangentSpace I x) := ⟨ĝ.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : M α => TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle (ĝ.toContinuousRiemannianMetric)
  have hEnorm : IsMetricNorm (I := I) ĝ := isMetricNorm_of_smoothRiemannianMetric ĝ
  have : IsRiemannianManifold I (M α) := ⟨fun x y => by
    rw [← riemannianEDistOf_eq_riemannianEDist ĝ hEnorm, hid x y, edist_dist]⟩
  have : CompleteSpace (M α) :=
    (MetricSpace.rescale_completeSpace_iff (mM α) _ (inv_pos.mpr hcpos)).mpr inferInstance
  have : ProperSpace (M α) :=
    ⟨DifferentialGeometry.Geometry.Exponential.soul_isCompact_closedBall (I := I) ĝ hEnorm⟩
  obtain ⟨F, hLip, ⟨O, hO, hCO, hFO⟩, hclose, hout, hlip, hnn, hp0, hgrad, -, hsub, -⟩ :=
    exists_radialFunction_of_kleinerLottApprox ĝ hEnorm φ Hc hsec' hε hε1 hδr he he1
  obtain ⟨L, -, hL⟩ := exists_abs_deriv_annularCutoff_le cutoffProfile_contDiff
    fun _ ht => cutoffProfile_eq_zero ht
  have hbdd : BddAbove (range fun t => |deriv (annularCutoff cutoffProfile) t|) :=
    ⟨L, by rintro _ ⟨t, rfl⟩; exact hL t⟩
  have hLΦ : ∀ t, |deriv (annularCutoff cutoffProfile) t| ≤
      ⨆ t, |deriv (annularCutoff cutoffProfile) t| := fun t => le_ciSup hbdd t
  have hclose' : ∀ x, |F x - dist x p| < e := by
    intro x
    have := hclose x
    rwa [Metric.infDist_singleton] at this
  have hband : F ⁻¹' Icc (1 / 5 : ℝ) (9 / 10) ⊆ F ⁻¹' Icc (1 / 5 : ℝ) 2 :=
    fun x hx => ⟨hx.1, hx.2.trans (by norm_num)⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    DifferentialGeometry.Analysis.annularCutoff_comp_radial cutoffProfile_contDiff
      cutoffProfile_mem_Icc (fun _ ht => cutoffProfile_eq_one ht)
      (fun _ ht => cutoffProfile_eq_zero ht) ĝ p hε.le hLip.continuous hO hFO
      (fun x hx => hCO (hsub (hband hx))) hclose'
      (fun q hq => (hgrad q (hsub (hband hq))).2) hLΦ
  exact ⟨hid, ⟨C, mC, o, ⟨Hc⟩, ⟨φ⟩⟩, F, hLip, ⟨O, hO, hCO, hFO⟩, hclose, hout, hlip, hnn, hp0,
    hgrad, hsub, h1,
    DifferentialGeometry.Topology.MetricSpace.hasCompactSupport_annularCutoff_comp_radial
      (fun _ ht => cutoffProfile_eq_zero ht) p hclose',
    h2, h3, h4, h5⟩

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type u} [mM : ∀ α, MetricSpace (M α)] [∀ α, ChartedSpace H (M α)]
  [∀ α, IsManifold I ∞ (M α)]
  [∀ α, SigmaCompactSpace (M α)] [∀ α, CompleteSpace (M α)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NeZero (Module.finrank ℝ E')]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]

theorem exists_eventual_annularCutoff_of_pointedGHConverges
    (g : ∀ α, SmoothRiemannianMetric I (M α))
    (hmetric : ∀ α a b, riemannianEDistOf (g α) a b = ENNReal.ofReal (dist a b))
    (ρ : ∀ α, M α → ℝ) (hρ : ∀ α x, 0 < ρ α x) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hsec : ∀ α (p : M α), ∀ y ∈ riemannianBallOf (g α) p (L α * ρ α p),
      SectionalBoundedBelowAt (g α) y (-((L α * ρ α p) ^ 2)⁻¹))
    {ι : Type w} {N : ι → Type z} [mN : ∀ b, MetricSpace (N b)] [∀ b, ChartedSpace H' (N b)]
    [∀ b, IsManifold I' ∞ (N b)] [∀ b, SigmaCompactSpace (N b)] [∀ b, CompleteSpace (N b)]
    (gN : ∀ b, SmoothRiemannianMetric I' (N b))
    (hmetricN : ∀ b x y, riemannianEDistOf (gN b) x y = ENNReal.ofReal (dist x y))
    (hsecN : ∀ b y, SectionalBoundedBelowAt (gN b) y 0) (n : ∀ b, N b)
    (hmodel : ∀ a : ℕ → ℕ, Tendsto a atTop atTop → ∀ z : ∀ j, M (a j),
      ∃ b : ι, ∃ k : ℕ → ℕ, StrictMono k ∧
        @DifferentialGeometry.Geometry.Metric.Approximation.PointedGHConverges (fun j => M (a (k j)))
          (fun j => (mM (a (k j))).rescale (ρ (a (k j)) (z (k j)))⁻¹ (inv_pos.mpr (hρ _ _)))
          (N b) (mN b) (fun j => z (k j)) (n b))
    {ε e T : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (he : 0 < e) (he1 : e < 1 / 40) (hT : 0 < T) :
    ∃ V : ℝ, T ≤ V ∧ ∃ α₀ : ℕ, ∀ α : ℕ, α₀ < α → ∀ p : M α,
      ∃ r : ℝ, ∃ hr : 0 < r, T * ρ α p ≤ r ∧ r ≤ V * ρ α p ∧
      letI : MetricSpace (M α) := (mM α).rescale r⁻¹ (inv_pos.mpr hr)
      let ĝ : SmoothRiemannianMetric I (M α) := scaleMetric (r⁻¹ ^ 2)
        (pow_pos (inv_pos.mpr hr) 2) (g α)
      (∀ x y, riemannianEDistOf ĝ x y = ENNReal.ofReal (dist x y)) ∧
      (∃ b : ι, ∃ (C : Type z) (mC : MetricSpace C) (o : C), Nonempty (@DifferentialGeometry.Geometry.Metric.RadialConeData C mC o) ∧
        (∀ τ : ℝ, 0 < τ → τ < 1 → ∃ R₀ : ℝ, ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
          Nonempty (@KleinerLottApprox (N b) C ((mN b).rescale R⁻¹ (inv_pos.mpr hR)) mC
            (n b) o τ)) ∧
        Nonempty (@KleinerLottApprox (M α) C _ mC p o (radialSmoothingConeError (ε / 4) / 2))) ∧
      ∃ F : M α → ℝ, LipschitzWith (Real.toNNReal (1 + ε)) F ∧
        (∃ O : Set (M α), IsOpen O ∧ {x : M α | 1 / 10 ≤ dist x p ∧ dist x p ≤ 10} ⊆ O ∧
          ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O) ∧
        (∀ x, |F x - Metric.infDist x {p}| < e) ∧
        (∀ x, x ∉ {x : M α | 1 / 20 < dist x p ∧ dist x p < 20} → F x = Metric.infDist x {p}) ∧
        (∀ x y, |(F x - Metric.infDist x {p}) - (F y - Metric.infDist y {p})| ≤ ε * dist x y) ∧
        (∀ x, 0 ≤ F x) ∧ F p = 0 ∧
        (∀ q ∈ {x : M α | 1 / 10 ≤ dist x p ∧ dist x p ≤ 10},
          1 - ε ≤ Real.sqrt (ĝ.inner q (gradFun ĝ F q) (gradFun ĝ F q)) ∧
            Real.sqrt (ĝ.inner q (gradFun ĝ F q) (gradFun ĝ F q)) ≤ 1 + ε) ∧
        F ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ {x : M α | 1 / 10 ≤ dist x p ∧ dist x p ≤ 10} ∧
        ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => annularCutoff cutoffProfile (F x)) ∧
        HasCompactSupport (fun x => annularCutoff cutoffProfile (F x)) ∧
        (∀ x, annularCutoff cutoffProfile (F x) ∈ Icc (0 : ℝ) 1) ∧
        (∀ x, F x ∈ Icc (3 / 10 : ℝ) (4 / 5) → annularCutoff cutoffProfile (F x) = 1) ∧
        tsupport (fun x => annularCutoff cutoffProfile (F x)) ⊆
          {x : M α | 1 / 5 - e < dist x p ∧ dist x p < 9 / 10 + e} ∧
        ∀ q, Real.sqrt (ĝ.inner q (gradFun ĝ (fun x => annularCutoff cutoffProfile (F x)) q)
          (gradFun ĝ (fun x => annularCutoff cutoffProfile (F x)) q)) ≤
            (⨆ t, |deriv (annularCutoff cutoffProfile) t|) * (1 + ε) := by
  have hrsce := radialSmoothingConeError_pos (θ := ε / 4) (div_pos hε (by norm_num))
  have hrsce1 : radialSmoothingConeError (ε / 4) ≤ 1 / 600 := min_le_left _ _
  have hδ0 : 0 < radialSmoothingConeError (ε / 4) / 2 := div_pos hrsce (by norm_num)
  have hδ1 : radialSmoothingConeError (ε / 4) / 2 < 1 :=
    (div_lt_one (by norm_num : (0 : ℝ) < 2)).mpr (hrsce1.trans_lt (by norm_num))
  have hδr : radialSmoothingConeError (ε / 4) / 2 < radialSmoothingConeError (ε / 4) :=
    div_lt_self hrsce (by norm_num : (1 : ℝ) < 2)
  obtain ⟨V, hTV, α₁, h24⟩ := exists_good_annulus_riemannian_cone_scale g hmetric ρ hρ gN
    hmetricN hsecN n hmodel hδ0 hδ1 hT
  obtain ⟨α₂, hα₂⟩ := eventually_atTop.mp (hL.eventually (eventually_ge_atTop (400 * V)))
  refine ⟨V, hTV, max α₁ α₂, fun α hα p => ?_⟩
  obtain ⟨r, hr, hTr, hrV, b, C, mC, o, ⟨Hc⟩, -, -, -, -, -, hK, hid, ⟨φ⟩⟩ :=
    h24 α ((le_max_left _ _).trans_lt hα) p
  have hLα : 400 * V ≤ L α := hα₂ α ((le_max_right _ _).trans hα.le)
  have hρpos := hρ α p
  have h400 : 400 * r ≤ L α * ρ α p := by
    calc
      400 * r ≤ 400 * (V * ρ α p) :=
        mul_le_mul_of_nonneg_left hrV (by norm_num)
      _ = 400 * V * ρ α p := (mul_assoc _ _ _).symm
      _ ≤ L α * ρ α p := mul_le_mul_of_nonneg_right hLα hρpos.le
  have hsec' : ∀ y ∈ @Metric.ball (M α) ((mM α).rescale r⁻¹
      (inv_pos.mpr hr)).toPseudoMetricSpace p 400,
      SectionalBoundedBelowAt (scaleMetric (r⁻¹ ^ 2)
        (pow_pos (inv_pos.mpr hr) 2) (g α)) y (-(1 / 60) ^ 2) := by
    intro y hy
    change r⁻¹ * dist y p < 400 at hy
    rw [inv_mul_lt_iff₀ hr] at hy
    have hyL : dist p y < L α * ρ α p := by
      rw [dist_comm]
      exact hy.trans_le (by simpa only [mul_comm] using h400)
    have hmem : y ∈ riemannianBallOf (g α) p (L α * ρ α p) := by
      change riemannianEDistOf (g α) p y < ENNReal.ofReal (L α * ρ α p)
      rw [hmetric]
      have hLpos : 0 < L α * ρ α p :=
        (mul_pos (by norm_num : (0 : ℝ) < 400) hr).trans_le h400
      exact (ENNReal.ofReal_lt_ofReal_iff hLpos).mpr hyL
    rw [SectionalBoundedBelowAt.scaleMetric_iff]
    refine (hsec α p y hmem).mono ?_
    have h60 : 60 * r ≤ L α * ρ α p :=
      (mul_le_mul_of_nonneg_right (by norm_num : (60 : ℝ) ≤ 400) hr.le).trans h400
    have hsq : (60 * r) ^ 2 ≤ (L α * ρ α p) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 60) hr.le) h60 2
    have hinv : ((L α * ρ α p) ^ 2)⁻¹ ≤ ((60 * r) ^ 2)⁻¹ :=
      inv_anti₀ (pow_pos (mul_pos (by norm_num : (0 : ℝ) < 60) hr) 2) hsq
    have heq : -(1 / 60 : ℝ) ^ 2 * r⁻¹ ^ 2 = -((60 * r) ^ 2)⁻¹ := by
      field_simp
    rw [heq]
    exact neg_le_neg hinv
  refine ⟨r, hr, hTr, hrV, ?_⟩
  let mR : MetricSpace (M α) := (mM α).rescale r⁻¹ (inv_pos.mpr hr)
  let ĝ : SmoothRiemannianMetric I (M α) := scaleMetric (r⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2) (g α)
  let : RiemannianBundle (fun x : M α => TangentSpace I x) := ⟨ĝ.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : M α => TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle (ĝ.toContinuousRiemannianMetric)
  have hEnorm : IsMetricNorm (I := I) ĝ := isMetricNorm_of_smoothRiemannianMetric ĝ
  have : IsRiemannianManifold I (M α) := ⟨fun x y => by
    rw [← riemannianEDistOf_eq_riemannianEDist ĝ hEnorm, hid x y, edist_dist]⟩
  have : CompleteSpace (M α) :=
    (MetricSpace.rescale_completeSpace_iff (mM α) _ (inv_pos.mpr hr)).mpr inferInstance
  obtain ⟨F, hF⟩ := exists_annularCutoff_of_kleinerLottApprox ĝ hEnorm φ Hc hsec' hε hε1 hδr
    he he1
  exact ⟨hid, ⟨b, C, mC, o, ⟨Hc⟩, hK, ⟨φ⟩⟩, F, hF⟩

end

end DifferentialGeometry.Geometry.Comparison.DistanceSmoothing
