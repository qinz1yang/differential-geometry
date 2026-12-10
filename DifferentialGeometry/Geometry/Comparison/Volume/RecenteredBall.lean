module

public import DifferentialGeometry.Geometry.Comparison.Volume.ModelVolumeBounds
public import DifferentialGeometry.Geometry.Comparison.Volume.InducedVolumeComparison
public import DifferentialGeometry.Topology.Manifold.Background

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

open DifferentialGeometry
open DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] in
private theorem isOpen_riemannianBallOf
    (g : SmoothRiemannianMetric I M) (p : M) (r : ℝ) :
    IsOpen (riemannianBallOf (I := I) g p r) := by
  have : T3Space M := by
    let := Manifold.metrizableSpace I M
    infer_instance
  let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have : RegularSpace M := inferInstance
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  have hcont : Continuous (fun y : M => riemannianEDistOf (I := I) g p y) :=
    continuous_const.edist continuous_id
  exact isOpen_lt hcont continuous_const

private theorem ballVolume_cross_endpoint_connected
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hdim : Module.finrank ℝ E = 3) (p : M) [ConnectedSpace M]
    {κ s R : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hsR : s ≤ R)
    (hsec : ∀ z ∈ riemannianBallOf g p R, SectionalBoundedBelowAt g z (-κ)) :
    ballVolume g p R * ENNReal.ofReal (modelVolume (-κ) 3 s) ≤
      ENNReal.ofReal (modelVolume (-κ) 3 R) * ballVolume g p s := by
  have : T3Space M := by
    let := Manifold.metrizableSpace I M
    infer_instance
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  let hEm : EMetricSpace M := inducedEMetricSpace g
  let hRb : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let hRiem : IsRiemannianManifold I M := inferInstance
  let hCont : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle (g.toContinuousRiemannianMetric)
  have : T2Space (TangentBundle I M) := inferInstance
  have : CompleteSpace M := hg.complete
  have hEnorm : IsMetricNorm (I := I) (M := M) g :=
    isMetricNorm_of_smoothRiemannianMetric g
  rw [collapseBallVolume_eq_comparison g hEnorm,
    collapseBallVolume_eq_comparison g hEnorm]
  exact localBishopGromov_cross_endpoint_sectional_three g hEnorm hdim p hκ hs hsR hsec

private theorem ballVolume_small_of_sectionalBoundedBelow
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hdim : Module.finrank ℝ E = 3) (p : M) {q w s R : ℝ} (hq : 0 ≤ q)
    (hs : 0 < s) (hsR : s ≤ R)
    (hsec : ∀ z ∈ riemannianBallOf g p R, SectionalBoundedBelowAt g z (-(q ^ 2)))
    (hvol : ENNReal.ofReal (w * R ^ 3) ≤ ballVolume g p R) :
    ENNReal.ofReal (w * s ^ 3 / Real.exp (2 * q * R)) ≤ ballVolume g p s := by
  let C := connectedComponentOpen (I := I) p
  let : ConnectedSpace C := connectedComponentOpen_connectedSpace (I := I) p
  let : SigmaCompactSpace C :=
    (show IsClosed (C : Set M) from isClosed_connectedComponent).sigmaCompactSpace
  let pC : C := ⟨p, mem_connectedComponent⟩
  have hgC := riemannianMetricComplete_restrictOpen_connCompOpen g p hg
  have hball (r : ℝ) : (Subtype.val : C → M) ⁻¹' riemannianBallOf g p r =
      riemannianBallOf (g.restrictOpen C) pC r := by
    ext z
    change riemannianEDistOf g p z < _ ↔
      riemannianEDistOf (g.restrictOpen C) pC z < _
    rw [edistOf_restrictOpen_connCompOpen]
  have hvolume (r : ℝ) :
      DifferentialGeometry.Geometry.Measure.ballVolume (g.restrictOpen C) pC r = DifferentialGeometry.Geometry.Measure.ballVolume g p r := by
    let : MeasurableSpace M := borel M
    let : BorelSpace M := ⟨rfl⟩
    have hm := riemannianVolumeMeasure_restrictOpen_preimage_of_subset g C
      (isOpen_riemannianBallOf g p r).measurableSet
      (edistOf_ball_subset_connCompOpen g p r)
    simpa only [DifferentialGeometry.Geometry.Measure.ballVolume, hball] using hm
  have hsecC : ∀ z ∈ riemannianBallOf (g.restrictOpen C) pC R,
      SectionalBoundedBelowAt (g.restrictOpen C) z (-(q ^ 2)) := by
    intro z hz
    have hz' : z ∈ Subtype.val ⁻¹' riemannianBallOf g p R := by
      rw [hball]
      exact hz
    exact (sectionalBoundedBelowAt_restrictOpen_iff (I := I) (M := M) g C z _).mpr
      (hsec z hz')
  rw [← hvolume R] at hvol
  rw [← hvolume s]
  have hconn := ballVolume_cross_endpoint_connected (I := I) (M := C) (g.restrictOpen C) hgC
    (by simp only [hdim]) pC (κ := q ^ 2) (s := s) (R := R)
    (sq_nonneg q) hs hsR hsecC
  rcases le_or_gt w 0 with hw | hw
  · have hle : w * s ^ 3 / Real.exp (2 * q * R) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hw (by positivity))
        (Real.exp_pos _).le
    rw [ENNReal.ofReal_of_nonpos hle]
    exact bot_le
  have hR : 0 < R := hs.trans_le hsR
  have heu := sectionalThree_euclidean_le_model (κ := q ^ 2) (sq_nonneg q) hs.le
  have hup := DifferentialGeometry.Geometry.Comparison.modelVolume_neg_sq_le_euclidean_mul_exp
    (n := 3) (by norm_num) hq hR.le
  have hω := euclideanUnitBallVolume_pos 3
  set A : ℝ := euclideanUnitBallVolume 3 * R ^ 3 * Real.exp (2 * q * R) with hA
  have hApos : 0 < A := by positivity
  have heq : ENNReal.ofReal (w * s ^ 3 / Real.exp (2 * q * R)) * ENNReal.ofReal A =
      ENNReal.ofReal (w * R ^ 3) * ENNReal.ofReal (euclideanUnitBallVolume 3 * s ^ 3) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hA]
    field_simp
  have hchain : ENNReal.ofReal A * ENNReal.ofReal (w * s ^ 3 / Real.exp (2 * q * R)) ≤
      ENNReal.ofReal A * ballVolume (g.restrictOpen C) pC s := by
    rw [mul_comm, heq]
    calc ENNReal.ofReal (w * R ^ 3) * ENNReal.ofReal (euclideanUnitBallVolume 3 * s ^ 3)
        ≤ ballVolume (g.restrictOpen C) pC R *
            ENNReal.ofReal (modelVolume (-(q ^ 2)) 3 s) :=
          mul_le_mul' hvol (ENNReal.ofReal_le_ofReal heu)
      _ ≤ ENNReal.ofReal (modelVolume (-(q ^ 2)) 3 R) * ballVolume (g.restrictOpen C) pC s :=
          hconn
      _ ≤ ENNReal.ofReal A * ballVolume (g.restrictOpen C) pC s :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hup) le_rfl
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hApos).ne' ENNReal.ofReal_ne_top).mp
    hchain

theorem ballVolume_recenter_of_sectionalBoundedBelow
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hdim : Module.finrank ℝ E = 3) (p x : M) {r w s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hsr : s ≤ 17 * r / 32) (hx : x ∈ riemannianBallOf g p (15 * r / 32))
    (hsec : ∀ z ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g z (-(r ^ 2)⁻¹))
    (hvol : ENNReal.ofReal (w * (r / 4) ^ 3 / 10) ≤ ballVolume g p (r / 4)) :
    ENNReal.ofReal (w / 10 * (2 / 17) ^ 3 * s ^ 3 / Real.exp (25 / 16)) ≤
      ballVolume g x s := by
  have hsecq : ∀ z ∈ riemannianBallOf g p r,
      SectionalBoundedBelowAt g z (-(r⁻¹ ^ 2)) := by
    intro z hz
    simpa only [inv_pow] using hsec z hz
  have hquarter : riemannianBallOf g p (r / 4) ⊆ riemannianBallOf g p r :=
    DifferentialGeometry.riemannianBallOf_mono g p (by linarith)
  have hv1 : ENNReal.ofReal ((w / 10) * (r / 4) ^ 3) ≤ ballVolume g p (r / 4) := by
    have he : (w / 10) * (r / 4) ^ 3 = w * (r / 4) ^ 3 / 10 := by ring
    rw [he]
    exact hvol
  have h1 := ballVolume_small_of_sectionalBoundedBelow g hg hdim p (q := r⁻¹) (s := r / 16)
    (R := r / 4) (inv_nonneg.mpr hr.le) (by positivity) (by linarith)
    (fun z hz => hsecq z (hquarter hz)) hv1
  have he1 : 2 * r⁻¹ * (r / 4) = (1 / 2 : ℝ) := by field_simp; norm_num
  rw [he1] at h1
  have hsub : riemannianBallOf g p (r / 16) ⊆ riemannianBallOf g x (17 * r / 32) := by
    intro z hz
    have hxp : riemannianEDistOf g x p < ENNReal.ofReal (15 * r / 32) := by
      rw [riemannianEDistOf_comm]
      exact hx
    have hh := (riemannianEDistOf_triangle g x p z).trans_lt (ENNReal.add_lt_add hxp hz)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hh
    change riemannianEDistOf g x z < ENNReal.ofReal (17 * r / 32)
    convert hh using 2
    ring
  have hbig : riemannianBallOf g x (17 * r / 32) ⊆ riemannianBallOf g p r := by
    intro z hz
    have hh := (riemannianEDistOf_triangle g p x z).trans_lt (ENNReal.add_lt_add hx hz)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hh
    change riemannianEDistOf g p z < ENNReal.ofReal r
    convert hh using 2
    ring
  have hv2 : ENNReal.ofReal ((w / 10 * (2 / 17) ^ 3 / Real.exp (1 / 2)) * (17 * r / 32) ^ 3) ≤
      ballVolume g x (17 * r / 32) := by
    have he : (w / 10 * (2 / 17) ^ 3 / Real.exp (1 / 2)) * (17 * r / 32) ^ 3 =
        w / 10 * (r / 16) ^ 3 / Real.exp (1 / 2) := by ring
    rw [he]
    exact h1.trans (measure_mono hsub)
  have h3 := ballVolume_small_of_sectionalBoundedBelow g hg hdim x (q := r⁻¹) (s := s)
    (R := 17 * r / 32) (inv_nonneg.mpr hr.le) hs hsr (fun z hz => hsecq z (hbig hz)) hv2
  have he3 : 2 * r⁻¹ * (17 * r / 32) = (17 / 16 : ℝ) := by field_simp; norm_num
  rw [he3] at h3
  have hfin : w / 10 * (2 / 17) ^ 3 / Real.exp (1 / 2) * s ^ 3 / Real.exp (17 / 16) =
      w / 10 * (2 / 17) ^ 3 * s ^ 3 / Real.exp (25 / 16) := by
    have hexp : Real.exp (25 / 16) = Real.exp (1 / 2) * Real.exp (17 / 16) := by
      rw [← Real.exp_add]
      norm_num
    rw [hexp]
    field_simp
  rw [hfin] at h3
  exact h3

theorem ballVolume_recenter_near_of_sectionalBoundedBelow
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hdim : Module.finrank ℝ E = 3) (p x : M) {r w s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hsr : s ≤ 5 * r / 8) (hx : x ∈ riemannianBallOf g p (3 * r / 8))
    (hsec : ∀ z ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g z (-(r ^ 2)⁻¹))
    (hvol : ENNReal.ofReal (w * (r / 4) ^ 3 / 10) ≤ ballVolume g p (r / 4)) :
    ENNReal.ofReal ((4 * w / 625) * s ^ 3 / Real.exp (5 / 4)) ≤ ballVolume g x s := by
  have hsub : riemannianBallOf g p (r / 4) ⊆ riemannianBallOf g x (5 * r / 8) := by
    intro z hz
    have hxp : riemannianEDistOf g x p < ENNReal.ofReal (3 * r / 8) := by
      rw [riemannianEDistOf_comm]
      exact hx
    have hh := (riemannianEDistOf_triangle g x p z).trans_lt (ENNReal.add_lt_add hxp hz)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hh
    change riemannianEDistOf g x z < ENNReal.ofReal (5 * r / 8)
    convert hh using 2
    ring
  have hbig : riemannianBallOf g x (5 * r / 8) ⊆ riemannianBallOf g p r := by
    intro z hz
    have hh := (riemannianEDistOf_triangle g p x z).trans_lt (ENNReal.add_lt_add hx hz)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hh
    change riemannianEDistOf g p z < ENNReal.ofReal r
    convert hh using 2
    ring
  have hv : ENNReal.ofReal ((4 * w / 625) * (5 * r / 8) ^ 3) ≤
      ballVolume g x (5 * r / 8) := by
    have he : (4 * w / 625) * (5 * r / 8) ^ 3 = w * (r / 4) ^ 3 / 10 := by ring
    rw [he]
    exact hvol.trans (measure_mono hsub)
  have hh := ballVolume_small_of_sectionalBoundedBelow g hg hdim x (q := r⁻¹)
    (inv_nonneg.mpr hr.le) hs hsr (fun z hz => by
      simpa only [inv_pow] using hsec z (hbig hz)) hv
  have he : 2 * r⁻¹ * (5 * r / 8) = (5 / 4 : ℝ) := by field_simp; norm_num
  rwa [he] at hh

end DifferentialGeometry.Geometry.Comparison.Volume

namespace DifferentialGeometry.Geometry.Comparison.Volume

open DifferentialGeometry
open DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

universe u

theorem ballVolume_recenter_three_of_sectionalBoundedBelow
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric (𝓡 3) M) (hg : RiemannianMetricComplete g) (p x : M)
    {r w s : ℝ} (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ 17 * r / 32)
    (hx : x ∈ riemannianBallOf g p (15 * r / 32))
    (hsec : ∀ z ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g z (-(r ^ 2)⁻¹))
    (hvol : ENNReal.ofReal (w * (r / 4) ^ 3 / 10) ≤ ballVolume g p (r / 4)) :
    ENNReal.ofReal (w / 10 * (2 / 17) ^ 3 * s ^ 3 / Real.exp (25 / 16)) ≤
      ballVolume g x s :=
  ballVolume_recenter_of_sectionalBoundedBelow
    g hg (by simp) p x hr hs hsr hx hsec hvol

end DifferentialGeometry.Geometry.Comparison.Volume

section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison

universe u

open DifferentialGeometry.Geometry.Comparison.Volume (ballVolume_small_of_sectionalBoundedBelow)

theorem volume_lower_of_canonicalWitness_seed
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric ThreeModel M) (hg : RiemannianMetricComplete g)
    {w y : M} {σ C κw ρ : ℝ} (hσ : 0 < σ)
    (hyw : riemannianEDistOf g y w ≤ ENNReal.ofReal (σ / 100))
    (hseed : ENNReal.ofReal (κw * (σ / 100) ^ 3) ≤
      riemannianVolumeMeasure ThreeModel M g (riemannianBallOf g w (σ / 100)))
    (hRm : ∀ u ∈ riemannianBallOf g y (σ / 50),
      Real.sqrt (normSq0S g u 4 (metricRm04At g u)) ≤ 9 * max C 1 / σ ^ 2)
    (hρ : 0 < ρ) (hρD : ρ ≤ σ / 50) :
    ENNReal.ofReal (κw / 64 * Real.exp (-(7 * Real.sqrt (max C 1) / 25)) * ρ ^ 3) ≤
      riemannianVolumeMeasure ThreeModel M g (riemannianBallOf g y ρ) := by
  have hs : 0 < σ / 100 := by positivity
  have hwy : riemannianEDistOf g w y ≤ ENNReal.ofReal (σ / 100) := by
    rw [riemannianEDistOf_comm]
    exact hyw
  have hsub : riemannianBallOf g w (σ / 100) ⊆ riemannianBallOf g y (σ / 50) := by
    intro u hu
    change riemannianEDistOf g y u < ENNReal.ofReal (σ / 50)
    calc riemannianEDistOf g y u ≤ riemannianEDistOf g y w + riemannianEDistOf g w u :=
          riemannianEDistOf_triangle g y w u
      _ ≤ ENNReal.ofReal (σ / 100) + riemannianEDistOf g w u := add_le_add hyw le_rfl
      _ < ENNReal.ofReal (σ / 100) + ENNReal.ofReal (σ / 100) :=
          ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hu
      _ = ENNReal.ofReal (σ / 50) := by
          rw [← ENNReal.ofReal_add hs.le hs.le]
          congr 1
          ring
  have hvolD : ENNReal.ofReal ((κw / 8) * (σ / 50) ^ 3) ≤
      riemannianVolumeMeasure ThreeModel M g (riemannianBallOf g y (σ / 50)) := by
    have he : (κw / 8) * (σ / 50) ^ 3 = κw * (σ / 100) ^ 3 := by ring
    rw [he]
    exact hseed.trans (MeasureTheory.measure_mono hsub)
  let q : ℝ := 3 * Real.sqrt (max C 1) / σ
  have hq0 : 0 ≤ q := by dsimp only [q]; positivity
  have hq2 : q ^ 2 = 9 * max C 1 / σ ^ 2 := by
    dsimp only [q]
    rw [div_pow, mul_pow, Real.sq_sqrt (zero_le_one.trans (le_max_right C 1))]
    ring
  have hsec : ∀ z ∈ riemannianBallOf g y (σ / 50),
      SectionalBoundedBelowAt g z (-(q ^ 2)) := by
    intro z hz
    have h := DifferentialGeometry.Geometry.Curvature.sectionalBoundedBelowAt_neg_of_sqrt_normSq0S_le
      g z (hRm z hz)
    simpa only [← hq2] using h
  rcases le_or_gt κw 0 with hk | hk
  · have hle : κw / 64 * Real.exp (-(7 * Real.sqrt (max C 1) / 25)) * ρ ^ 3 ≤ 0 := by
      have h1 : κw / 64 ≤ 0 := by linarith
      have h2 : 0 < Real.exp (-(7 * Real.sqrt (max C 1) / 25)) := Real.exp_pos _
      have h3 : 0 < ρ ^ 3 := pow_pos hρ 3
      nlinarith [mul_pos h2 h3]
    rw [ENNReal.ofReal_of_nonpos hle]
    exact bot_le
  · have hb := ballVolume_small_of_sectionalBoundedBelow (I := ThreeModel) (M := M) g hg
      (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]) y (q := q) (w := κw / 8) (s := ρ) (R := σ / 50)
      hq0 hρ hρD hsec hvolD
    have hqD : 2 * q * (σ / 50) = 3 * Real.sqrt (max C 1) / 25 := by
      dsimp only [q]
      field_simp
      ring
    rw [hqD] at hb
    refine (ENNReal.ofReal_le_ofReal ?_).trans hb
    have hB : 1 ≤ max C 1 := le_max_right C 1
    have hsB : 1 ≤ Real.sqrt (max C 1) := by
      have h := Real.sqrt_le_sqrt hB
      rwa [Real.sqrt_one] at h
    have hexp : Real.exp (-(7 * Real.sqrt (max C 1) / 25)) ≤
        Real.exp (-(3 * Real.sqrt (max C 1) / 25)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hcoef : κw / 64 * Real.exp (-(7 * Real.sqrt (max C 1) / 25)) ≤
        κw / 8 * Real.exp (-(3 * Real.sqrt (max C 1) / 25)) :=
      mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by positivity)
    have harg : κw / 64 * Real.exp (-(7 * Real.sqrt (max C 1) / 25)) * ρ ^ 3 ≤
        (κw / 8) * ρ ^ 3 / Real.exp (3 * Real.sqrt (max C 1) / 25) := by
      calc κw / 64 * Real.exp (-(7 * Real.sqrt (max C 1) / 25)) * ρ ^ 3
          = (κw / 64 * Real.exp (-(7 * Real.sqrt (max C 1) / 25))) * ρ ^ 3 := by ring
        _ ≤ (κw / 8 * Real.exp (-(3 * Real.sqrt (max C 1) / 25))) * ρ ^ 3 :=
            mul_le_mul_of_nonneg_right hcoef (pow_pos hρ 3).le
        _ = (κw / 8) * ρ ^ 3 / Real.exp (3 * Real.sqrt (max C 1) / 25) := by
            rw [Real.exp_neg]
            ring
    exact harg

end DifferentialGeometry.Geometry.Comparison
end
end
