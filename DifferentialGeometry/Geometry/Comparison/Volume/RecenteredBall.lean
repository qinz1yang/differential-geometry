import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovSectionalThree
import DifferentialGeometry.Geometry.Comparison.Volume.ModelVolumeBounds
import DifferentialGeometry.Geometry.Measure.OpenSubtypeVolume
import DifferentialGeometry.Geometry.Metric.ConnectedComponentDistance
import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
import DifferentialGeometry.Topology.Manifold.ConnectedComponent

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

open DifferentialGeometry
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Measure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem sectionalBoundedBelowAt_restrictOpen_iff
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (p : U) (K : ℝ) :
    SectionalBoundedBelowAt (g.restrictOpen U) p K ↔
      SectionalBoundedBelowAt g p.val K := by
  have hRm (v w : TangentSpace I p) :
      metricRm04StandardAt (g.restrictOpen U) p v w w v =
        metricRm04StandardAt g p.val v w w v := by
    simpa only [mfderiv_subtype_val_apply] using
      metricRm04StandardAt_restrictOpen g U p v w w v
  have hGram (v w : TangentSpace I p) :
      K * ((g.restrictOpen U).inner p v v * (g.restrictOpen U).inner p w w -
        (g.restrictOpen U).inner p v w ^ 2) =
      K * (g.inner p.val v v * g.inner p.val w w - g.inner p.val v w ^ 2) := by
    simp only [SmoothRiemannianMetric.restrictOpen_inner]
  constructor
  · intro h v w
    exact (hGram v w).symm.trans_le ((h v w).trans_eq (hRm v w))
  · intro h v w
    exact (hGram v w).trans_le ((h v w).trans_eq (hRm v w).symm)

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
  let hRiem : IsRiemannianManifold I M := inducedEMetricSpace_isRiemannianManifold g
  let hCont : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    isContinuousRiemannianBundle_of_smoothRiemannianMetric g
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
      Collapse.ballVolume (g.restrictOpen C) pC r = Collapse.ballVolume g p r := by
    let : MeasurableSpace M := borel M
    let : BorelSpace M := ⟨rfl⟩
    have hm := riemannianVolumeMeasure_restrictOpen_preimage_of_subset g C
      (isOpen_riemannianBallOf g p r).measurableSet
      (edistOf_ball_subset_connCompOpen g p r)
    simpa only [Collapse.ballVolume, hball] using hm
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
    riemannianBallOf_mono g p (by linarith)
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
