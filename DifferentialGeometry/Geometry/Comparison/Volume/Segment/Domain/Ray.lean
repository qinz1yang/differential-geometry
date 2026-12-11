module

public import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.Interior
public import DifferentialGeometry.Analysis.Calculus.RadialProjection

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Bundle Manifold Filter
open scoped Topology Manifold ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain

open DifferentialGeometry.Geometry.Exponential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M]
  [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
def segmentInteriorRay
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) (u : TangentSpace I x) : Set ℝ :=
  {t : ℝ | 0 < t ∧ t • u ∈ SegmentInt (I := I) g
    (show ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)) from hEnorm) x}

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem segmentInteriorRay_eq_Ioo_or_Ioi
    [ConnectedSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M]
    [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) (u : TangentSpace I x) :
    (∃ b : ℝ, 0 < b ∧ segmentInteriorRay (I := I) g hEnorm x u = Ioo 0 b) ∨
      segmentInteriorRay (I := I) g hEnorm x u = Ioi 0 := by
  classical
  let A : Set (TangentSpace I x) := SegmentInt (I := I) g
    (show ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)) from hEnorm) x
  have hzeroA : (0 : TangentSpace I x) ∈ A := by
    rw [show A = SegmentInt (I := I) g
      (show ∀ (y : M) (w : TangentSpace I y),
        ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)) from hEnorm) x from rfl,
      mem_segmentInt]
    exact ⟨2, by norm_num, by simpa only [smul_zero] using segmentDom_zero g hEnorm x⟩
  obtain ⟨ρ, hρpos, hsmall⟩ :=
    radial_riemannianEDist_eq_of_small (I := I) g hEnorm x
  have hball_sub : gBall (I := I) g x (ρ / 2) ⊆ A := by
    intro v hv
    by_cases hv0 : v = 0
    · subst v
      exact hzeroA
    let L : ℝ := Real.sqrt (g.inner x v v)
    have hLpos : 0 < L := Real.sqrt_pos.mpr (g.pos x v hv0)
    have hvlt : L < ρ / 2 := by simpa [gBall, L] using hv
    let u : TangentSpace I x := L⁻¹ • v
    have hu : g.inner x u u = 1 := by
      simp only [u, map_smul, smul_apply, smul_eq_mul]
      have hLsq : L ^ 2 = g.inner x v v := by
        dsimp only [L]
        exact Real.sq_sqrt (metric_inner_self_nonneg (I := I) g x v)
      field_simp [hLpos.ne']
      exact hLsq.symm
    have hδpos : 0 < 2 * L := mul_pos two_pos hLpos
    have hδlt : 2 * L < ρ := by linarith
    have hδD : (2 * L) • u ∈ SegmentDom (I := I) g hEnorm x := by
      rw [mem_segmentDom]
      rw [hsmall hu hδpos.le hδlt]
      rw [sqrt_gInner_smul_self (I := I) g x hδpos.le u, hu, Real.sqrt_one, mul_one,
        ENNReal.toReal_ofReal hδpos.le]
    have hLsmul : L • u = v := by
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ hLpos.ne', one_smul]
    rw [show A = SegmentInt (I := I) g
      (show ∀ (y : M) (w : TangentSpace I y),
        ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)) from hEnorm) x from rfl,
      mem_segmentInt]
    refine ⟨2, by norm_num, ?_⟩
    have h2v : (2 : ℝ) • v = (2 * L) • u := by
      rw [← hLsmul, smul_smul]
    rw [h2v]
    exact hδD
  have hAnhds : A ∈ 𝓝 0 := by
    apply mem_of_superset ((isOpen_gBall (I := I) g x (ρ / 2)).mem_nhds ?_) hball_sub
    simp [gBall, hρpos]
  have hdown : ∀ a ∈ A, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → s • a ∈ A := by
    intro a ha s hs0 hs1
    exact segmentInt_smul (I := I) g
      (show ∀ (y : M) (w : TangentSpace I y),
        ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)) from hEnorm)
      ha hs0 hs1
  have hext : ∀ a ∈ A, ∃ s : ℝ, 1 < s ∧ s • a ∈ A := by
    intro a ha
    rw [show A = SegmentInt (I := I) g
      (show ∀ (y : M) (w : TangentSpace I y),
        ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)) from hEnorm) x from rfl,
      mem_segmentInt] at ha
    obtain ⟨c, hc, hcD⟩ := ha
    let q : ℝ := (1 + c) / 2
    have hq1 : 1 < q := by dsimp only [q]; linarith
    have hqc : q < c := by dsimp only [q]; linarith
    have hqpos : 0 < q := one_pos.trans hq1
    have hfactor : 1 < c / q := (one_lt_div hqpos).mpr hqc
    refine ⟨q, hq1, ?_⟩
    rw [show A = SegmentInt (I := I) g
      (show ∀ (y : M) (w : TangentSpace I y),
        ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)) from hEnorm) x from rfl,
      mem_segmentInt]
    refine ⟨c / q, hfactor, ?_⟩
    have hscalar : (c / q) * q = c := by field_simp [hqpos.ne']
    simpa only [smul_smul, hscalar] using hcD
  simpa only [segmentInteriorRay, A] using
    starShaped_ray_eq_Ioo_or_Ioi (A := A) hAnhds hdown hext u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem segmentInteriorRay_inter_gBall_eq_Ioo
    [ConnectedSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M]
    [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) (u : TangentSpace I x) (hu : 0 < g.inner x u u)
    {R : ℝ} (hR : 0 < R) :
    ∃ b : ℝ, 0 < b ∧
      b ≤ R / Real.sqrt (g.inner x u u) ∧
      {t : ℝ | 0 < t ∧
        t • u ∈ SegmentInt (I := I) g
          (show ∀ (y : M) (w : TangentSpace I y),
            ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)) from hEnorm) x ∩
              gBall (I := I) g x R} =
          Ioo 0 b := by
  let L : ℝ := Real.sqrt (g.inner x u u)
  have hLpos : 0 < L := Real.sqrt_pos.mpr hu
  have hcut : 0 < R / L := div_pos hR hLpos
  have hball {t : ℝ} (ht : 0 < t) :
      t • u ∈ gBall (I := I) g x R ↔ t < R / L := by
    change Real.sqrt (g.inner x (t • u) (t • u)) < R ↔ t < R / L
    rw [sqrt_gInner_smul_self (I := I) g x ht.le u,
      show Real.sqrt (g.inner x u u) = L from rfl, lt_div_iff₀ hLpos]
  rcases segmentInteriorRay_eq_Ioo_or_Ioi (I := I) g hEnorm x u with
    ⟨b, hb, hseg⟩ | hseg
  · refine ⟨min b (R / L), lt_min hb hcut,
      min_le_right b (R / L), ?_⟩
    ext t
    simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_Ioo]
    constructor
    · intro ht
      have htRay : t ∈ segmentInteriorRay (I := I) g hEnorm x u := ⟨ht.1, ht.2.1⟩
      rw [hseg] at htRay
      exact ⟨ht.1, lt_min htRay.2 ((hball ht.1).mp ht.2.2)⟩
    · intro ht
      have htb : t < b := ht.2.trans_le (min_le_left b (R / L))
      have htR : t < R / L := ht.2.trans_le (min_le_right b (R / L))
      have htRay : t ∈ segmentInteriorRay (I := I) g hEnorm x u := by
        rw [hseg]
        exact ⟨ht.1, htb⟩
      exact ⟨ht.1, htRay.2, (hball ht.1).mpr htR⟩
  · refine ⟨R / L, hcut, le_rfl, ?_⟩
    ext t
    simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_Ioo]
    constructor
    · intro ht
      exact ⟨ht.1, (hball ht.1).mp ht.2.2⟩
    · intro ht
      have htRay : t ∈ segmentInteriorRay (I := I) g hEnorm x u := by
        rw [hseg]
        exact ht.1
      exact ⟨ht.1, htRay.2, (hball ht.1).mpr ht.2⟩

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem segmentInteriorRay_inter_gBall_eq_Ioo_of_unit
    [ConnectedSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M]
    [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) (u : TangentSpace I x) (hu : g.inner x u u = 1)
    {R : ℝ} (hR : 0 < R) :
    ∃ b : ℝ, 0 < b ∧ b ≤ R ∧
      {t : ℝ | 0 < t ∧
        t • u ∈ SegmentInt (I := I) g
          (show ∀ (y : M) (w : TangentSpace I y),
            ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)) from hEnorm) x ∩
              gBall (I := I) g x R} =
          Ioo 0 b := by
  obtain ⟨b, hb, hbR, hset⟩ :=
    segmentInteriorRay_inter_gBall_eq_Ioo (I := I) g hEnorm x u
      (by simpa only [hu] using one_pos) hR
  refine ⟨b, hb, ?_, hset⟩
  simpa only [hu, Real.sqrt_one, div_one] using hbR
end DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain

end
