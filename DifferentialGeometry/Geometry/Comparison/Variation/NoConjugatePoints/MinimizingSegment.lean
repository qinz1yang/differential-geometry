import DifferentialGeometry.Geometry.Comparison.HalfSquaredDistance.Basic
import DifferentialGeometry.Geometry.Comparison.Variation.NoConjugatePoints.MinimalGeodesic
import DifferentialGeometry.Geometry.Metric.MinimizingSegment

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

open Set Function Manifold Bundle
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Variation

open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

omit [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [I.Boundaryless]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)] in
private theorem curveVelocity_affine
    (γ : ℝ → M) (c d t : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (c * t + d)) :
    curveVelocity (I := I) (fun s => γ (c * s + d)) t =
      c • curveVelocity (I := I) γ (c * t + d) := by
  let a : ℝ → ℝ := fun s => c * s + d
  have ha : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) a t := by
    have ha_inf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ a := by
      exact contMDiff_const.mul contMDiff_id |>.add contMDiff_const
    exact ha_inf.contMDiffAt.mdifferentiableAt (by simp)
  have hcomp :=
    mfderiv_comp_apply (f := a) (g := γ) (x := t) hγ ha (1 : ℝ)
  have ha_one : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) a t (1 : ℝ) = c := by
    rw [mfderiv_eq_fderiv]
    have hfd : HasFDerivAt a (c • (1 : ℝ →L[ℝ] ℝ)) t := by
      let : NormedAddCommGroup ℝ := Real.normedAddCommGroup
      let : NormedSpace ℝ ℝ := NormedAlgebra.toNormedSpace ℝ
      change HasFDerivAt (fun s : ℝ => c * s + d) (c • (1 : ℝ →L[ℝ] ℝ)) t
      exact ((hasFDerivAt_id t).const_mul c).add_const d
    rw [hfd.fderiv]
    change c • ((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) = c
    rw [one_apply_eq_self, smul_eq_mul, mul_one]
  change mfderiv 𝓘(ℝ, ℝ) I (γ ∘ a) t (1 : ℝ) =
    c • mfderiv 𝓘(ℝ, ℝ) I γ (a t) (1 : ℝ)
  rw [hcomp, ha_one]
  change mfderiv 𝓘(ℝ, ℝ) I γ (a t) c =
    c • mfderiv 𝓘(ℝ, ℝ) I γ (a t) (1 : ℝ)
  calc
    mfderiv 𝓘(ℝ, ℝ) I γ (a t) c =
        mfderiv 𝓘(ℝ, ℝ) I γ (a t) (c • (1 : ℝ)) := by
      rw [smul_eq_mul, mul_one]
    _ = c • mfderiv 𝓘(ℝ, ℝ) I γ (a t) (1 : ℝ) :=
      map_smul (mfderiv 𝓘(ℝ, ℝ) I γ (a t)) c (1 : ℝ)

omit [CompleteSpace E] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem tailCurve_eq
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (O : M) (v : TangentSpace I O) (s₀ : ℝ) :
    let γ := intrinsicGeodesic (I := I) g hEnorm O v
    let z := intrinsicVelocityLift (I := I) g hEnorm O v s₀
    intrinsicGeodesic (I := I) g hEnorm z.proj
        ((1 - s₀) • z.snd) =
      fun t => γ ((1 - s₀) * t + s₀) := by
  dsimp only
  let γ : ℝ → M := intrinsicGeodesic (I := I) g hEnorm O v
  have hcontinue :=
    intrinsicGeodesic_continuation (I := I) g hEnorm O v s₀
  funext t
  calc
    intrinsicGeodesic (I := I) g hEnorm
          (intrinsicVelocityLift (I := I) g hEnorm O v s₀).proj
          ((1 - s₀) •
            (intrinsicVelocityLift (I := I) g hEnorm O v s₀).snd) t =
        intrinsicGeodesic (I := I) g hEnorm
          (intrinsicVelocityLift (I := I) g hEnorm O v s₀).proj
          (t • ((1 - s₀) •
            (intrinsicVelocityLift (I := I) g hEnorm O v s₀).snd)) 1 := by
      exact
        (intrinsicGeodesic_smul (I := I) g hEnorm
          (intrinsicVelocityLift (I := I) g hEnorm O v s₀).proj
          ((1 - s₀) •
            (intrinsicVelocityLift (I := I) g hEnorm O v s₀).snd)
          t).symm
    _ = intrinsicGeodesic (I := I) g hEnorm
          (intrinsicVelocityLift (I := I) g hEnorm O v s₀).proj
          (((1 - s₀) * t) •
            (intrinsicVelocityLift (I := I) g hEnorm O v s₀).snd) 1 := by
      rw [smul_smul, mul_comm]
    _ = intrinsicGeodesic (I := I) g hEnorm
          (intrinsicVelocityLift (I := I) g hEnorm O v s₀).proj
          (intrinsicVelocityLift (I := I) g hEnorm O v s₀).snd
          ((1 - s₀) * t) := by
      exact intrinsicGeodesic_smul (I := I) g hEnorm
        (intrinsicVelocityLift (I := I) g hEnorm O v s₀).proj
        (intrinsicVelocityLift (I := I) g hEnorm O v s₀).snd
        ((1 - s₀) * t)
    _ = γ ((1 - s₀) * t + s₀) := by
      have h := congrFun hcontinue ((1 - s₀) * t)
      unfold γ
      convert h.symm using 1
      rfl

omit [CompleteSpace E] [T2Space (TangentBundle I M)] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem tailVelocity_one
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (O : M) (v : TangentSpace I O) (s₀ : ℝ) :
    let z := intrinsicVelocityLift (I := I) g hEnorm O v s₀
    let uTail : TangentSpace I z.proj := (1 - s₀) • z.snd
    ((intrinsicVelocityLift (I := I) g hEnorm z.proj uTail 1).snd : E) =
      (1 - s₀) •
        ((intrinsicVelocityLift (I := I) g hEnorm O v 1).snd : E) := by
  dsimp only
  let γ : ℝ → M := intrinsicGeodesic (I := I) g hEnorm O v
  let δ : ℝ → M :=
    intrinsicGeodesic (I := I) g hEnorm
      (intrinsicVelocityLift (I := I) g hEnorm O v s₀).proj
      ((1 - s₀) •
        (intrinsicVelocityLift (I := I) g hEnorm O v s₀).snd)
  have hδ :
      δ = fun t => γ ((1 - s₀) * t + s₀) := by
    simpa only [δ, γ] using tailCurve_eq (I := I) g hEnorm O v s₀
  have hγdiff :
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ ((1 - s₀) * 1 + s₀) :=
    ((intrinsicGeodesic_contMDiffOn (I := I) g hEnorm O v).contMDiffAt
      Filter.univ_mem).mdifferentiableAt (by norm_num)
  have hvel := curveVelocity_affine (I := I) γ (1 - s₀) s₀ 1 hγdiff
  have htime : (1 - s₀) * 1 + s₀ = 1 := by ring
  rw [htime] at hvel
  change (curveVelocity (I := I) δ 1 : E) =
    (1 - s₀) • (curveVelocity (I := I) γ 1 : E)
  rw [hδ]
  exact hvel

omit [CompleteSpace E] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
private theorem intrinsicGeodesic_edist_eq_mul
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {O x : M} {r : ℝ} (v : TangentSpace I O)
    (hexp : expMapIntrinsic (I := I) g hEnorm O v = x)
    (hlen : Real.sqrt (g.inner O v v) = r)
    (hr_def : r = (riemannianEDist I O x).toReal)
    (hfin : riemannianEDist I O x ≠ (⊤ : ENNReal)) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      edist (intrinsicGeodesic (I := I) g hEnorm O v s)
          (intrinsicGeodesic (I := I) g hEnorm O v t) =
        ENNReal.ofReal (|s - t| * r) := by
  intro s hs t ht
  rw [IsRiemannianManifold.out (I := I)
    (x := intrinsicGeodesic (I := I) g hEnorm O v s)
    (y := intrinsicGeodesic (I := I) g hEnorm O v t)]
  let γ : ℝ → M := intrinsicGeodesic (I := I) g hEnorm O v
  have hr_nonneg : 0 ≤ r := by
    rw [hr_def]
    exact ENNReal.toReal_nonneg
  have hγ_one : γ 1 = x := by
    simpa only [γ, expMapIntrinsic_def] using hexp
  have hfull : riemannianEDist I O x = ENNReal.ofReal r := by
    rw [hr_def, ENNReal.ofReal_toReal hfin]
  wlog hst : s ≤ t generalizing s t with H
  · have hts : t ≤ s := le_of_not_ge hst
    rw [abs_sub_comm, riemannianEDist_comm]
    exact H t ht s hs hts
  have hleft : riemannianEDist I O (γ s) ≤ ENNReal.ofReal (s * r) := by
    have h :=
      intrinsicGeodesic_riemannianEDist_le
        (I := I) g hEnorm O v (s := 0) (t := s) hs.1
    rw [intrinsicGeodesic_zero (I := I) g hEnorm O v, hlen] at h
    simpa only [γ, sub_zero, mul_comm r s] using h
  have hright : riemannianEDist I (γ t) x ≤ ENNReal.ofReal ((1 - t) * r) := by
    have h :=
      intrinsicGeodesic_riemannianEDist_le
        (I := I) g hEnorm O v (s := t) (t := 1) ht.2
    change riemannianEDist I (γ t) (γ 1) ≤ _ at h
    rw [hγ_one, hlen] at h
    simpa only [mul_comm r (1 - t)] using h
  have htri :
      ENNReal.ofReal r ≤
        ENNReal.ofReal (s * r) + riemannianEDist I (γ s) (γ t) +
          ENNReal.ofReal ((1 - t) * r) := by
    calc ENNReal.ofReal r = riemannianEDist I O x := hfull.symm
      _ ≤ riemannianEDist I O (γ s) + riemannianEDist I (γ s) x :=
          riemannianEDist_triangle
      _ ≤ ENNReal.ofReal (s * r) +
            (riemannianEDist I (γ s) (γ t) + ENNReal.ofReal ((1 - t) * r)) := by
          exact add_le_add hleft
            (calc riemannianEDist I (γ s) x
                  ≤ riemannianEDist I (γ s) (γ t) + riemannianEDist I (γ t) x :=
                    riemannianEDist_triangle
              _ ≤ riemannianEDist I (γ s) (γ t) + ENNReal.ofReal ((1 - t) * r) :=
                    add_le_add (le_refl _) hright)
      _ = ENNReal.ofReal (s * r) + riemannianEDist I (γ s) (γ t) +
            ENNReal.ofReal ((1 - t) * r) := by abel
  have hXAB :
      ENNReal.ofReal ((t - s) * r) +
          (ENNReal.ofReal (s * r) + ENNReal.ofReal ((1 - t) * r)) =
        ENNReal.ofReal r := by
    rw [← add_assoc, ← ENNReal.ofReal_add
      (mul_nonneg (sub_nonneg.mpr hst) hr_nonneg)
      (mul_nonneg hs.1 hr_nonneg)]
    rw [← ENNReal.ofReal_add
      (by
        have : (t - s) * r + s * r = t * r := by ring
        rw [this]
        exact mul_nonneg ht.1 hr_nonneg)
      (mul_nonneg (sub_nonneg.mpr ht.2) hr_nonneg)]
    congr 1
    ring
  have hlow :
      ENNReal.ofReal ((t - s) * r) ≤ riemannianEDist I (γ s) (γ t) := by
    have hsum :
        ENNReal.ofReal ((t - s) * r) +
            (ENNReal.ofReal (s * r) + ENNReal.ofReal ((1 - t) * r)) ≤
          riemannianEDist I (γ s) (γ t) +
            (ENNReal.ofReal (s * r) + ENNReal.ofReal ((1 - t) * r)) := by
      calc ENNReal.ofReal ((t - s) * r) +
              (ENNReal.ofReal (s * r) + ENNReal.ofReal ((1 - t) * r))
            = ENNReal.ofReal r := hXAB
        _ ≤ ENNReal.ofReal (s * r) + riemannianEDist I (γ s) (γ t) +
              ENNReal.ofReal ((1 - t) * r) := htri
        _ = riemannianEDist I (γ s) (γ t) +
              (ENNReal.ofReal (s * r) + ENNReal.ofReal ((1 - t) * r)) := by abel
    exact (ENNReal.add_le_add_iff_right
      (ENNReal.add_ne_top.mpr
        ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)).mp hsum
  have hupper :
      riemannianEDist I (γ s) (γ t) ≤ ENNReal.ofReal ((t - s) * r) := by
    have h :=
      intrinsicGeodesic_riemannianEDist_le
        (I := I) g hEnorm O v (s := s) (t := t) hst
    rw [hlen] at h
    simpa only [γ, mul_comm] using h
  have hvalue : riemannianEDist I (γ s) (γ t) = ENNReal.ofReal ((t - s) * r) :=
    le_antisymm hupper hlow
  rw [hvalue, abs_of_nonpos (by linarith : s - t ≤ 0), neg_sub]

omit [CompleteSpace E] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem minSegment_edist
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {O x : M} {r : ℝ} (v : TangentSpace I O)
    (hexp : expMapIntrinsic (I := I) g hEnorm O v = x)
    (hlen : Real.sqrt (g.inner O v v) = r)
    (hr_def : r = (riemannianEDist I O x).toReal)
    (hfin : riemannianEDist I O x ≠ (⊤ : ENNReal))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    riemannianEDist I O
        (intrinsicGeodesic (I := I) g hEnorm O v s) =
      ENNReal.ofReal (s * r) := by
  have h := (DifferentialGeometry.Geometry.Metric.edist_eq_mul_of_minimizing_geodesic
    (γ := intrinsicGeodesic (I := I) g hEnorm O v)
    (x := O) (y := x) (L := r)
    (intrinsicGeodesic_zero (I := I) g hEnorm O v)
    (by simpa only [expMapIntrinsic_def] using hexp)
    (intrinsicGeodesic_edist_eq_mul (I := I) g hEnorm v hexp hlen hr_def hfin) hs).1
  rw [IsRiemannianManifold.out (I := I)
    (x := O) (y := intrinsicGeodesic (I := I) g hEnorm O v s)] at h
  exact h
omit [CompleteSpace E] [T2Space (TangentBundle I M)] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem minSegment_tail_edist
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {O x : M} {r : ℝ} (v : TangentSpace I O)
    (hexp : expMapIntrinsic (I := I) g hEnorm O v = x)
    (hlen : Real.sqrt (g.inner O v v) = r)
    (hr_def : r = (riemannianEDist I O x).toReal)
    (hfin : riemannianEDist I O x ≠ (⊤ : ENNReal))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    riemannianEDist I
        (intrinsicGeodesic (I := I) g hEnorm O v s) x =
      ENNReal.ofReal ((1 - s) * r) := by
  have h := (DifferentialGeometry.Geometry.Metric.edist_eq_mul_of_minimizing_geodesic
    (γ := intrinsicGeodesic (I := I) g hEnorm O v)
    (x := O) (y := x) (L := r)
    (intrinsicGeodesic_zero (I := I) g hEnorm O v)
    (by simpa only [expMapIntrinsic_def] using hexp)
    (intrinsicGeodesic_edist_eq_mul (I := I) g hEnorm v hexp hlen hr_def hfin) hs).2
  rw [IsRiemannianManifold.out (I := I)
    (x := intrinsicGeodesic (I := I) g hEnorm O v s) (y := x)] at h
  exact h
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] [CompleteSpace E] in
theorem tail_not_conj_of_min
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {O x : M} (v : TangentSpace I O)
    (hexp : expMapIntrinsic (I := I) g hEnorm O v = x)
    (hlen :
      Real.sqrt (g.inner O v v) =
        (riemannianEDist I O x).toReal)
    (hr : 0 < (riemannianEDist I O x).toReal)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    let z := intrinsicVelocityLift (I := I) g hEnorm O v s₀
    let uTail : TangentSpace I z.proj := (1 - s₀) • z.snd
    ¬ IsConjVec (I := I) g hEnorm z.proj (uTail : E) := by
  dsimp only
  classical
  let r : ℝ := (riemannianEDist I O x).toReal
  let γ : ℝ → M := intrinsicGeodesic (I := I) g hEnorm O v
  let z₁ := intrinsicVelocityLift (I := I) g hEnorm O v 1
  let eRev : TangentSpace I z₁.proj := (-r⁻¹) • z₁.snd
  let z := intrinsicVelocityLift (I := I) g hEnorm O v s₀
  let uTail : TangentSpace I z.proj := (1 - s₀) • z.snd
  let ell : ℝ := (1 - s₀) * r
  have hr_pos : 0 < r := by simpa only [r] using hr
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hz₁x : z₁.proj = x := by
    simpa only [z₁, intrinsicVelocityLift, expMapIntrinsic_def] using hexp
  have hspeed₁ :
      g.inner z₁.proj z₁.snd z₁.snd = g.inner O v v := by
    unfold z₁
    convert intrinsicGeodesic_speedSq_eq (I := I) g hEnorm O v 1 using 1
    rfl
  have hinner : g.inner O v v = r ^ 2 := by
    have hsqrt_sq :=
      Real.sq_sqrt (gInner_self_nonneg (I := I) g O v)
    rw [hlen] at hsqrt_sq
    simpa only [r] using hsqrt_sq.symm
  have heRev_unit : g.inner z₁.proj eRev eRev = 1 := by
    dsimp only [eRev]
    rw [gInner_smul_self (I := I) g z₁.proj, hspeed₁, hinner]
    field_simp [hr_ne]
  have hback :
      intrinsicGeodesic (I := I) g hEnorm z₁.proj z₁.snd (-1) = O := by
    have hcontinue :=
      intrinsicGeodesic_continuation (I := I) g hEnorm O v 1
    have h := congrFun hcontinue (-1)
    unfold z₁
    convert h.symm using 1
    · rfl
    · rw [neg_add_cancel, intrinsicGeodesic_zero]
  have hscale : r • eRev = (-1 : ℝ) • z₁.snd := by
    dsimp only [eRev]
    rw [smul_smul]
    congr 1
    field_simp [hr_ne]
  have hrev_end :
      intrinsicGeodesic (I := I) g hEnorm z₁.proj eRev r = O := by
    calc
      intrinsicGeodesic (I := I) g hEnorm z₁.proj eRev r =
          intrinsicGeodesic (I := I) g hEnorm z₁.proj (r • eRev) 1 :=
        (intrinsicGeodesic_smul (I := I) g hEnorm z₁.proj eRev r).symm
      _ = intrinsicGeodesic (I := I) g hEnorm z₁.proj
          ((-1 : ℝ) • z₁.snd) 1 := by rw [hscale]
      _ = intrinsicGeodesic (I := I) g hEnorm z₁.proj z₁.snd (-1) :=
        intrinsicGeodesic_smul (I := I) g hEnorm z₁.proj z₁.snd (-1)
      _ = O := hback
  let γrev : ℝ → M := intrinsicGeodesic (I := I) g hEnorm z₁.proj eRev
  have hrev_min :
      ∀ η : ℝ → M,
        ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 r) →
        η 0 = z₁.proj →
        η r = γrev r →
        arcLength (I := I) g γrev 0 r ≤
          arcLength (I := I) g η 0 r := by
    intro η hη hη0 hηr
    have hη_end : η r = O := by
      rw [hηr]
      simpa only [γrev] using hrev_end
    have hη_nonneg : 0 ≤ arcLength (I := I) g η 0 r := by
      unfold arcLength
      exact intervalIntegral.integral_nonneg hr_pos.le
        (fun _ _ => Real.sqrt_nonneg _)
    have hed :
        riemannianEDist I (η 0) (η r) ≤
          ENNReal.ofReal (arcLength (I := I) g η 0 r) :=
      riemannianEDist_le_arcLength (I := I) g hr_pos.le hη
        (fun t ht => hEnorm (η t) _)
    have hreal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
    have hr_le : r ≤ arcLength (I := I) g η 0 r := by
      rw [hη0, hη_end, hz₁x, riemannianEDist_comm,
        ENNReal.toReal_ofReal hη_nonneg] at hreal
      simpa only [r] using hreal
    dsimp only [γrev]
    rw [arcLength_radial (I := I) g hEnorm z₁.proj eRev,
      heRev_unit, Real.sqrt_one, sub_zero, mul_one]
    exact hr_le
  have hell_pos : 0 < ell := by
    dsimp only [ell]
    exact mul_pos (sub_pos.mpr hs₀.2) hr_pos
  have hell_lt : ell < r := by
    dsimp only [ell]
    nlinarith [hs₀.1]
  have hrev_no :
      ¬ IsConjVec (I := I) g hEnorm z₁.proj (ell • eRev : E) :=
    not_conj_of_min_len (I := I) g hEnorm z₁.proj (eRev : E)
      heRev_unit r hrev_min ⟨hell_pos, hell_lt⟩
  intro htail
  have htail_rev :=
    (conjVec_reverse (I := I) g hEnorm z.proj uTail).mp htail
  have htail_curve :
      intrinsicGeodesic (I := I) g hEnorm z.proj uTail =
        fun t => γ ((1 - s₀) * t + s₀) := by
    simpa only [z, uTail, γ] using
      tailCurve_eq (I := I) g hEnorm O v s₀
  have htail_end :
      (intrinsicVelocityLift (I := I) g hEnorm z.proj uTail 1).proj =
        z₁.proj := by
    change intrinsicGeodesic (I := I) g hEnorm z.proj uTail 1 =
      intrinsicGeodesic (I := I) g hEnorm O v 1
    rw [htail_curve]
    change γ ((1 - s₀) * 1 + s₀) = γ 1
    congr 1
    ring
  have htail_velocity :
      ((intrinsicVelocityLift (I := I) g hEnorm z.proj uTail 1).snd : E) =
        (1 - s₀) • (z₁.snd : E) := by
    simpa only [z, uTail, z₁] using
      tailVelocity_one (I := I) g hEnorm O v s₀
  have hvec :
      -((intrinsicVelocityLift (I := I) g hEnorm z.proj uTail 1).snd : E) =
        ell • (eRev : E) := by
    have hcoeff : -(1 - s₀) = (1 - s₀) * r * -r⁻¹ := by
      field_simp [hr_ne]
    have hneg :
        -((intrinsicVelocityLift (I := I) g hEnorm z.proj uTail 1).snd : E) =
          -((1 - s₀) • (z₁.snd : E)) :=
      congrArg (fun y : E => -y) htail_velocity
    have hscalar :
        -((1 - s₀) • (z₁.snd : E)) =
          ((1 - s₀) * r * -r⁻¹) • (z₁.snd : E) := by
      rw [← neg_smul]
      exact congrArg (fun a : ℝ => a • (z₁.snd : E)) hcoeff
    dsimp only [ell, eRev]
    rw [smul_smul]
    exact hneg.trans hscalar
  apply hrev_no
  simpa only [htail_end, hvec] using htail_rev

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] [CompleteSpace E] in
theorem tail_no_conj
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {O x : M} (v : TangentSpace I O)
    (hexp : expMapIntrinsic (I := I) g hEnorm O v = x)
    (hlen :
      Real.sqrt (g.inner O v v) =
        (riemannianEDist I O x).toReal)
    (hr : 0 < (riemannianEDist I O x).toReal)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    let z := intrinsicVelocityLift (I := I) g hEnorm O v s₀
    let uTail : TangentSpace I z.proj := (1 - s₀) • z.snd
    ∀ t ∈ Ioc (0 : ℝ) 1,
      ¬ IsConjVec (I := I) g hEnorm z.proj
        ((t • uTail : TangentSpace I z.proj) : E) := by
  dsimp only
  classical
  let r : ℝ := (riemannianEDist I O x).toReal
  let γ : ℝ → M := intrinsicGeodesic (I := I) g hEnorm O v
  let z := intrinsicVelocityLift (I := I) g hEnorm O v s₀
  let uTail : TangentSpace I z.proj := (1 - s₀) • z.snd
  let ell : ℝ := (1 - s₀) * r
  let eTail : TangentSpace I z.proj := r⁻¹ • z.snd
  have hr_pos : 0 < r := by simpa only [r] using hr
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hfin : riemannianEDist I O x ≠ (⊤ : ENNReal) := by
    intro htop
    simp [htop] at hr
  have hell_pos : 0 < ell := by
    dsimp only [ell]
    exact mul_pos (sub_pos.mpr hs₀.2) hr_pos
  have hspeed :
      g.inner z.proj z.snd z.snd = g.inner O v v := by
    unfold z
    convert intrinsicGeodesic_speedSq_eq (I := I) g hEnorm O v s₀ using 1
    rfl
  have hinner : g.inner O v v = r ^ 2 := by
    have hsqrt_sq :=
      Real.sq_sqrt (gInner_self_nonneg (I := I) g O v)
    rw [hlen] at hsqrt_sq
    simpa only [r] using hsqrt_sq.symm
  have heTail_unit : g.inner z.proj eTail eTail = 1 := by
    dsimp only [eTail]
    rw [gInner_smul_self (I := I) g z.proj, hspeed, hinner]
    field_simp [hr_ne]
  have hscale : ell • eTail = uTail := by
    dsimp only [ell, eTail, uTail]
    rw [smul_smul]
    congr 1
    field_simp [hr_ne]
  have hscaleE : ell • (eTail : E) = (uTail : E) :=
    congrArg (fun w : TangentSpace I z.proj => (w : E)) hscale
  have hs₀_closed : s₀ ∈ Icc (0 : ℝ) 1 := ⟨hs₀.1.le, hs₀.2.le⟩
  have htail_dist :
      riemannianEDist I z.proj x = ENNReal.ofReal ell := by
    simpa only [z, DifferentialGeometry.Geometry.Riemannian.Exponential.velocityLift_proj, ell, r] using
      minSegment_tail_edist (I := I) g hEnorm v hexp hlen rfl hfin hs₀_closed
  have htail_curve :
      intrinsicGeodesic (I := I) g hEnorm z.proj uTail =
        fun t => γ ((1 - s₀) * t + s₀) := by
    simpa only [z, uTail, γ] using
      tailCurve_eq (I := I) g hEnorm O v s₀
  have htail_one :
      intrinsicGeodesic (I := I) g hEnorm z.proj uTail 1 = x := by
    rw [htail_curve]
    have hγ_one : γ 1 = x := by
      simpa only [γ, expMapIntrinsic_def] using hexp
    change γ ((1 - s₀) * 1 + s₀) = x
    rw [show (1 - s₀) * 1 + s₀ = 1 by ring]
    exact hγ_one
  have heTail_end :
      intrinsicGeodesic (I := I) g hEnorm z.proj eTail ell = x := by
    calc
      intrinsicGeodesic (I := I) g hEnorm z.proj eTail ell =
          intrinsicGeodesic (I := I) g hEnorm z.proj
            (ell • eTail) 1 :=
        (intrinsicGeodesic_smul (I := I) g hEnorm z.proj eTail ell).symm
      _ = intrinsicGeodesic (I := I) g hEnorm z.proj uTail 1 := by
        rw [hscale]
      _ = x := htail_one
  let γtail : ℝ → M := intrinsicGeodesic (I := I) g hEnorm z.proj eTail
  have htail_min :
      ∀ η : ℝ → M,
        ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 ell) →
        η 0 = z.proj →
        η ell = γtail ell →
        arcLength (I := I) g γtail 0 ell ≤
          arcLength (I := I) g η 0 ell := by
    intro η hη hη0 hηell
    have hη_end : η ell = x := by
      rw [hηell]
      simpa only [γtail] using heTail_end
    have hη_nonneg : 0 ≤ arcLength (I := I) g η 0 ell := by
      unfold arcLength
      exact intervalIntegral.integral_nonneg hell_pos.le
        (fun _ _ => Real.sqrt_nonneg _)
    have hed :
        riemannianEDist I (η 0) (η ell) ≤
          ENNReal.ofReal (arcLength (I := I) g η 0 ell) :=
      riemannianEDist_le_arcLength (I := I) g hell_pos.le hη
        (fun t ht => hEnorm (η t) _)
    have hreal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
    have hell_le : ell ≤ arcLength (I := I) g η 0 ell := by
      rw [hη0, hη_end, htail_dist,
        ENNReal.toReal_ofReal hell_pos.le,
        ENNReal.toReal_ofReal hη_nonneg] at hreal
      exact hreal
    dsimp only [γtail]
    rw [arcLength_radial (I := I) g hEnorm z.proj eTail,
      heTail_unit, Real.sqrt_one, sub_zero, mul_one]
    exact hell_le
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · simpa only [one_smul, z, uTail] using
      tail_not_conj_of_min (I := I) g hEnorm v hexp hlen hr hs₀
  · have hcell : t * ell ∈ Ioo (0 : ℝ) ell := by
      exact ⟨mul_pos ht.1 hell_pos, (mul_lt_iff_lt_one_left hell_pos).mpr ht_lt⟩
    have hno :=
      not_conj_of_min_len (I := I) g hEnorm z.proj (eTail : E)
        heTail_unit ell htail_min hcell
    have hvec :
        (t * ell) • (eTail : E) = t • (uTail : E) := by
      calc
        (t * ell) • (eTail : E) =
            t • (ell • (eTail : E)) := by module
        _ = t • (uTail : E) := congrArg (fun w : E => t • w) hscaleE
    intro hconj
    apply hno
    exact hvec.symm ▸ hconj

end Variation
end Riemannian
end Geometry
end DifferentialGeometry
