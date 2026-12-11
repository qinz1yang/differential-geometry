module

public import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
public import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.LocalBallRatio
public import DifferentialGeometry.Geometry.Geodesic.Ray
public import DifferentialGeometry.Geometry.Metric.CurveSpeed

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry.Geometry.Comparison.Volume

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem riemannianBallOf_volume_lower_of_nearby_center
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (p q : M) {s r w : ℝ} (hs : 0 < s) (hr : 0 < r) (hrs : r ≤ s / 2)
    (hq : q ∈ riemannianBallOf g p (s / 4))
    (hsec : ∀ x ∈ riemannianBallOf g p s,
      SectionalBoundedBelowAt g x (-(s ^ 2)⁻¹))
    (hvolume : ENNReal.ofReal (w * s ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g p s)) :
    ENNReal.ofReal (w * Real.exp (-3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2) /
        8 ^ Module.finrank ℝ E * r ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g q r) := by
  let _ : T2Space (TangentBundle I M) :=
    DifferentialGeometry.Topology.FiberBundle.t2Space_totalSpace (F := E) (E := TangentSpace I)
  let n : ℕ := Module.finrank ℝ E
  let d : ℝ := ((n - 1 : ℕ) : ℝ)
  let c₀ : ℝ := Real.exp (-d) / 8 ^ n
  let c₁ : ℝ := Real.exp (-d / 2) * (r / s) ^ n
  have hc₀ : 0 ≤ c₀ := by dsimp [c₀]; positivity
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hRic : ∀ x ∈ riemannianBallOf g p s, ∀ v : TangentSpace I x,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (s⁻¹) ^ 2) * g.inner x v v ≤
        ricciTensor g x v v := by
    intro x hx v
    simpa only [inv_pow, mul_neg] using
      ricci_lower_of_sectionalBoundedBelowAt g x (hsec x hx) v
  have hfirst := Bishop.riemannianBallOf_volume_ratio_ge_of_ricci_lower g hcomplete p
    (q := s⁻¹) (inv_nonneg.mpr hs.le) (by positivity : 0 < s / 4)
    (by linarith : s / 4 ≤ s) hRic
  have he₀ : s⁻¹ * d * s = d := by field_simp [hs.ne']
  have hr₀ : (s / 4) / (2 * s) = (1 / 8 : ℝ) := by field_simp [hs.ne']; ring
  have hcoef₀ : Real.exp (-(s⁻¹ * d * s)) * ((s / 4) / (2 * s)) ^ n = c₀ := by
    rw [he₀, hr₀]
    dsimp only [c₀]
    rw [div_pow, one_pow]
    ring
  change ENNReal.ofReal (Real.exp (-(s⁻¹ * d * s)) * ((s / 4) / (2 * s)) ^ n) *
      riemannianVolumeMeasure I M g (riemannianBallOf g p s) ≤
    riemannianVolumeMeasure I M g (riemannianBallOf g p (s / 4)) at hfirst
  rw [hcoef₀] at hfirst
  have hinner : riemannianBallOf g p (s / 4) ⊆ riemannianBallOf g q (s / 2) := by
    intro x hx
    have hqp : riemannianEDistOf g q p < ENNReal.ofReal (s / 4) := by
      rw [riemannianEDistOf_comm g q p]
      exact hq
    have hdist := (riemannianEDistOf_triangle g q p x).trans_lt (ENNReal.add_lt_add hqp hx)
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ s / 4) (by positivity)] at hdist
    change riemannianEDistOf g q x < ENNReal.ofReal (s / 2)
    simpa only [show s / 4 + s / 4 = s / 2 by ring] using hdist
  have houter : riemannianBallOf g q (s / 2) ⊆ riemannianBallOf g p s := by
    intro x hx
    have hdist := (riemannianEDistOf_triangle g p q x).trans_lt (ENNReal.add_lt_add hq hx)
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ s / 4) (by positivity)] at hdist
    exact hdist.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have hsecond := Bishop.riemannianBallOf_volume_ratio_ge_of_ricci_lower g hcomplete q
    (q := s⁻¹) (inv_nonneg.mpr hs.le) hr hrs
    (fun x hx v => hRic x (houter hx) v)
  have he₁ : s⁻¹ * d * (s / 2) = d / 2 := by field_simp [hs.ne']
  have hr₁ : r / (2 * (s / 2)) = r / s := by congr 1; ring
  have hcoef₁ : Real.exp (-(s⁻¹ * d * (s / 2))) * (r / (2 * (s / 2))) ^ n = c₁ := by
    rw [he₁, hr₁]
    dsimp only [c₁]
    congr 2
    ring
  change ENNReal.ofReal (Real.exp (-(s⁻¹ * d * (s / 2))) *
      (r / (2 * (s / 2))) ^ n) *
      riemannianVolumeMeasure I M g (riemannianBallOf g q (s / 2)) ≤
    riemannianVolumeMeasure I M g (riemannianBallOf g q r) at hsecond
  rw [hcoef₁] at hsecond
  have hquarter : ENNReal.ofReal c₀ * ENNReal.ofReal (w * s ^ n) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g p (s / 4)) :=
    (mul_le_mul' le_rfl hvolume).trans hfirst
  have hnear := hquarter.trans (MeasureTheory.measure_mono hinner)
  have hresult := (mul_le_mul' (le_refl (ENNReal.ofReal c₁)) hnear).trans hsecond
  rw [← ENNReal.ofReal_mul hc₀, ← ENNReal.ofReal_mul hc₁] at hresult
  have hcoef : c₁ * (c₀ * (w * s ^ n)) =
      w * Real.exp (-3 * d / 2) / 8 ^ n * r ^ n := by
    have hexp : Real.exp (-d / 2) * Real.exp (-d) = Real.exp (-3 * d / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp only [c₀, c₁]
    rw [div_pow]
    calc
      _ = (Real.exp (-d / 2) * Real.exp (-d)) * w * r ^ n / 8 ^ n := by
        field_simp [hs.ne']
      _ = _ := by rw [hexp]; ring
  rw [hcoef] at hresult
  exact hresult

end DifferentialGeometry.Geometry.Comparison.Volume

section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Comparison.Distance
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

variable {E E' H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_inward_point_with_ball_buffer
    (h : SmoothRiemannianMetric I M) (hh : RiemannianMetricComplete h)
    (g : SmoothRiemannianMetric J N) (F : M → N) (o x : M)
    {A η L : ℝ} (hη : 0 < η) (hL : 0 ≤ L)
    (hx : x ∈ riemannianBallOf h o A)
    (hηd : η ≤ (riemannianEDistOf h o x).toReal)
    (hF : ContMDiffOn I J 1 F (riemannianBallOf h o A))
    (hupper : ∀ z ∈ riemannianBallOf h o A, ∀ v : TangentSpace I z,
      g.inner (F z) (mfderiv I J F z v) (mfderiv I J F z v) ≤
        L ^ 2 * h.inner z v v) :
    ∃ y : M,
      (riemannianEDistOf h o y).toReal = (riemannianEDistOf h o x).toReal - η ∧
      riemannianEDistOf h y x = ENNReal.ofReal η ∧
      riemannianClosedBallOf h y η ⊆ riemannianBallOf h o A ∧
      riemannianEDistOf g (F y) (F x) ≤ ENNReal.ofReal (L * η) := by
  let d := (riemannianEDistOf h o x).toReal
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hdE (a b : M) : riemannianEDistOf h a b =
      ENNReal.ofReal (riemannianEDistOf h a b).toReal :=
    (ENNReal.ofReal_toReal (riemannianEDistOf_ne_top h a b)).symm
  have hox : o ≠ x := by
    intro heq
    have hd : d = 0 := by simp only [d, ← heq, riemannianEDistOf_self, ENNReal.toReal_zero]
    change η ≤ d at hηd
    linarith
  obtain ⟨γ, hγ0, hγd, hγ, _hgeodesic, hunit, hdist⟩ :=
    DifferentialGeometry.Geometry.exists_unitSpeed_minimizing_geodesic_of_complete
      h hh o x hox
  change γ d = x at hγd
  change ∀ s ∈ Icc 0 d, ∀ t ∈ Icc 0 d,
    (riemannianEDistOf h (γ s) (γ t)).toReal = |s - t| at hdist
  have ha : d - η ∈ Icc 0 d := ⟨sub_nonneg.mpr hηd, by linarith⟩
  have hradial (s : ℝ) (hs : s ∈ Icc 0 d) :
      (riemannianEDistOf h o (γ s)).toReal = s := by
    simpa only [hγ0, zero_sub, abs_neg, abs_of_nonneg hs.1] using
      hdist 0 ⟨le_rfl, hd0⟩ s hs
  have henddist : riemannianEDistOf h (γ (d - η)) x = ENNReal.ofReal η := by
    rw [hdE]
    congr 1
    have hd := hdist (d - η) ha d ⟨hd0, le_rfl⟩
    simpa only [hγd, show d - η - d = -η by ring, abs_neg, abs_of_pos hη] using hd
  have hx' : ENNReal.ofReal d < ENNReal.ofReal A := by
    change riemannianEDistOf h o x < ENNReal.ofReal A at hx
    exact (hdE o x).symm.trans_lt hx
  have hbuffer : riemannianClosedBallOf h (γ (d - η)) η ⊆
      riemannianBallOf h o A := by
    intro z hz
    calc
      riemannianEDistOf h o z ≤
          riemannianEDistOf h o (γ (d - η)) + riemannianEDistOf h (γ (d - η)) z :=
        riemannianEDistOf_triangle h o (γ (d - η)) z
      _ ≤ ENNReal.ofReal (d - η) + ENNReal.ofReal η := by
        rw [hdE o (γ (d - η)), hradial (d - η) ha]
        exact add_le_add le_rfl hz
      _ = ENNReal.ofReal d := by
        rw [← ENNReal.ofReal_add ha.1 hη.le, sub_add_cancel]
      _ < ENNReal.ofReal A := hx'
  have hstay : MapsTo γ (Icc (d - η) d) (riemannianBallOf h o A) := by
    intro s hs
    have hs' : s ∈ Icc 0 d := ⟨ha.1.trans hs.1, hs.2⟩
    change riemannianEDistOf h o (γ s) < ENNReal.ofReal A
    rw [hdE, hradial s hs']
    exact (ENNReal.ofReal_le_ofReal hs.2).trans_lt hx'
  have hopen : IsOpen (riemannianBallOf h o A) :=
    isOpen_lt (continuous_riemannianEDist h o) continuous_const
  have hγone : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc (d - η) d) :=
    (hγ.of_le (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contMDiffOn
  have hcomp := hF.comp hγone hstay
  have hspeed : ∀ s ∈ Ioo (d - η) d, Real.sqrt
      (g.inner ((F ∘ γ) s) (mfderiv 𝓘(ℝ, ℝ) J (F ∘ γ) s 1)
        (mfderiv 𝓘(ℝ, ℝ) J (F ∘ γ) s 1)) ≤ L := by
    intro s hs
    have hγs := hstay ⟨hs.1.le, hs.2.le⟩
    have hFd := (hF.contMDiffAt (hopen.mem_nhds hγs)).mdifferentiableAt (by norm_num)
    have hγd' := hγ.mdifferentiable (by simp) s
    rw [mfderiv_comp_apply s hFd hγd']
    calc
      _ ≤ Real.sqrt (L ^ 2 * h.inner (γ s)
          (mfderiv 𝓘(ℝ, ℝ) I γ s 1) (mfderiv 𝓘(ℝ, ℝ) I γ s 1)) :=
        Real.sqrt_le_sqrt (hupper (γ s) hγs _)
      _ = L := by rw [hunit, mul_one, Real.sqrt_sq hL]
  have hlength := DifferentialGeometry.Geometry.riemannianEDistOf_le_of_curve_speed_bound
    g ha.2 hcomp hspeed
  have himage : riemannianEDistOf g (F (γ (d - η))) (F x) ≤
      ENNReal.ofReal (L * η) := by
    simpa only [Function.comp_apply, hγd, show d - (d - η) = η by ring,
      ← ENNReal.ofReal_mul hL] using hlength
  exact ⟨γ (d - η), hradial (d - η) ha, henddist, hbuffer, himage⟩

end DifferentialGeometry.Geometry.Comparison.Volume

end

end
