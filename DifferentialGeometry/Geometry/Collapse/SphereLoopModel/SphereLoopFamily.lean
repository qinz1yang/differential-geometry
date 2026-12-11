module

public import DifferentialGeometry.Analysis.Asymptotics.ExponentialBounds
public import DifferentialGeometry.Analysis.Calculus.SqrtLipschitz
public import DifferentialGeometry.Geometry.Collapse.MetricRank.ThinOnlyRank
public import DifferentialGeometry.Geometry.Collapse.SphereLoopModel.SphereLoopKleinerLott
public import DifferentialGeometry.Geometry.Collapse.SphereLoopModel.SphereLoopSlimCentre
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusCircleConstants
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusEmptyFamilies
public import DifferentialGeometry.Geometry.Comparison.Volume.Model
public import DifferentialGeometry.Geometry.Comparison.Volume.ModelVolumeBounds
public import DifferentialGeometry.Geometry.Metric.Approximation.Cylinder
public import DifferentialGeometry.Geometry.Metric.Approximation.EdgePoint
public import DifferentialGeometry.Geometry.Metric.Approximation.HalfPlaneExclusion
public import DifferentialGeometry.Geometry.Metric.Approximation.HalfPlaneObstruction
public import DifferentialGeometry.Geometry.Metric.Approximation.SmallFactorExclusion
public import Mathlib.Algebra.Order.Star.Int

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Metric Bundle DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Comparison.Volume.Model
open scoped Manifold ContDiff Topology ENNReal
open scoped EuclideanSpace

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
attribute [local instance] sphereCompact
  intrinsicMetric intrinsicUniform intrinsicEMetric intrinsicPseudoMetric intrinsicBundle
  cylinderRiemannian cylinderContinuous cylinderComplete
attribute [local instance] loop

namespace DifferentialGeometry.Geometry.Collapse

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem slim_multiplicity_const_ge :
    (4000000 : ℝ) ≤ modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (3 * 2000000 + 2 / 3) /
      modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3) := by
  have hq : (0 : ℝ) ≤ 1 / 2000000 := by norm_num
  have hω := euclideanUnitBallVolume_pos 3
  have hlow :=
    DifferentialGeometry.Geometry.Comparison.Volume.Model.euclideanUnitBallVolume_mul_pow_le_modelVolume_neg_sq
      (n := 3) (by norm_num) (q := 1 / 2000000) (R := 3 * 2000000 + 2 / 3) (by norm_num)
  have hup :=
    DifferentialGeometry.Geometry.Comparison.modelVolume_neg_sq_le_euclidean_mul_exp
      (n := 3) (by norm_num) hq (R := 1 / 3) (by norm_num)
  have hexp : Real.exp (2 * (1 / 2000000) * (1 / 3)) < 2 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by norm_num)) DifferentialGeometry.Analysis.exp_half_lt_two
  have hpos : 0 < modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3) :=
    lt_of_lt_of_le (by positivity)
      (DifferentialGeometry.Geometry.Comparison.Volume.Model.euclideanUnitBallVolume_mul_pow_le_modelVolume_neg_sq
        (n := 3) (by norm_num) (q := 1 / 2000000) (R := 1 / 3) (by norm_num))
  rw [le_div_iff₀ hpos]
  have h1 : modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3) ≤
      euclideanUnitBallVolume 3 * (1 / 3) ^ 3 * 2 :=
    hup.trans (mul_le_mul_of_nonneg_left hexp.le (by positivity))
  calc (4000000 : ℝ) * modelVolume (-((1 / 2000000 : ℝ) ^ 2)) 3 (1 / 3)
      ≤ 4000000 * (euclideanUnitBallVolume 3 * (1 / 3) ^ 3 * 2) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ ≤ euclideanUnitBallVolume 3 * (3 * 2000000 + 2 / 3) ^ 3 := by
        have : (4000000 : ℝ) * ((1 / 3) ^ 3 * 2) ≤ (3 * 2000000 + 2 / 3) ^ 3 := by norm_num
        nlinarith
    _ ≤ _ := hlow

def loopPt (ℓ : ℝ) (z : S2) (t : ℝ) : SphereLoop := loopCoverS ℓ 0 (z, t)

theorem loopCoverS_base (ℓ a : ℝ) (z : S2) :
    loopCoverS ℓ a (z, 0) = loopPt ℓ z a := by
  refine Prod.ext rfl ?_
  change (((0 + a) / ℓ : ℝ) : AddCircle (1 : ℝ)) = (((a + 0) / ℓ : ℝ) : AddCircle (1 : ℝ))
  rw [zero_add, add_zero]

def loopCentre (ℓ : LoopLen) (z₀ : S2) (sp : ℝ) (k : ℕ) : LoopC ℓ :=
  loopDiffeo ℓ (loopPt ℓ.1 z₀ (k * sp))

def loopCentres (ℓ : LoopLen) (z₀ : S2) (sp : ℝ) (N : ℕ) : Set (LoopC ℓ) :=
  range fun k : Fin N => loopCentre ℓ z₀ sp k

theorem loopCentres_finite (ℓ : LoopLen) (z₀ : S2) (sp : ℝ) (N : ℕ) :
    (loopCentres ℓ z₀ sp N).Finite :=
  finite_range _

theorem dist3_loopDist (ℓ : LoopLen) (a b : LoopC ℓ) :
    dist a b = loopDist ℓ.1 ℓ.2 ((loopDiffeo ℓ).symm a) ((loopDiffeo ℓ).symm b) := by
  change (riemannianEDistOf (loopMetric3 ℓ) a b).toReal = _
  rw [loopMetric3_edist]
  rfl

theorem dist3_pt_pt (ℓ : LoopLen) (p q : SphereLoop) :
    dist (loopDiffeo ℓ p) (loopDiffeo ℓ q) = loopDist ℓ.1 ℓ.2 p q := by
  rw [dist3_loopDist, Diffeomorph.symm_apply_apply, Diffeomorph.symm_apply_apply]

theorem loopDist_pt_pt {ℓ : ℝ} (hℓ : 0 < ℓ) (z z' : S2) (t s : ℝ) :
    |t - s - round ((t - s) / ℓ) * ℓ| ≤ ℓ / 2 ∧
      loopDist ℓ hℓ (loopPt ℓ z t) (loopPt ℓ z' s) =
        dist ((z, t) : sphereCylinder) (z', s + round ((t - s) / ℓ) * ℓ) := by
  constructor
  · have h1 : t - s - round ((t - s) / ℓ) * ℓ =
        ((t - s) / ℓ - round ((t - s) / ℓ)) * ℓ := by
      field_simp
    rw [h1, abs_mul, abs_of_pos hℓ]
    nlinarith [abs_sub_round ((t - s) / ℓ)]
  · simpa only [loopPt] using
      loopDist_eq_cylS_of_round ℓ 0 hℓ ((z, t) : sphereCylinder) (z', s)

section Net

variable (ℓ : LoopLen) (z₀ : S2) {sp : ℝ} (hsp : 0 < sp) {N : ℕ} (hN : ℓ.1 = N * sp)

include hsp hN in
theorem loopCentres_far (k k' : Fin N) (hkk : k ≠ k') :
    sp ≤ dist (loopCentre ℓ z₀ sp k) (loopCentre ℓ z₀ sp k') := by
  have hN0 : 0 < N := by
    have := ℓ.2
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at hN
      simp at hN
      linarith
    · exact h
  unfold loopCentre
  rw [dist3_pt_pt]
  obtain ⟨-, hd⟩ := loopDist_pt_pt ℓ.2 z₀ z₀ ((k : ℕ) * sp) ((k' : ℕ) * sp)
  rw [hd, cyl_dist_line]
  set n : ℤ := round ((((k : ℕ) : ℝ) * sp - ((k' : ℕ) : ℝ) * sp) / ℓ.1) with hn
  have hm : ((k : ℕ) : ℤ) - ((k' : ℕ) : ℤ) - n * N ≠ 0 := by
    intro h
    have h1 : (N : ℤ) ∣ ((k : ℕ) : ℤ) - ((k' : ℕ) : ℤ) :=
      ⟨n, by linarith⟩
    have h2 : |((k : ℕ) : ℤ) - ((k' : ℕ) : ℤ)| < N := by
      rw [abs_lt]
      have := k.2
      have := k'.2
      constructor <;> omega
    have h3 := Int.eq_zero_of_abs_lt_dvd h1 h2
    exact hkk (Fin.ext (by omega))
  have hm1 : (1 : ℝ) ≤ |((((k : ℕ) : ℤ) - ((k' : ℕ) : ℤ) - n * N : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm
  have heq : ((k : ℕ) : ℝ) * sp - (((k' : ℕ) : ℝ) * sp + n * ℓ.1) =
      ((((k : ℕ) : ℤ) - ((k' : ℕ) : ℤ) - n * N : ℤ) : ℝ) * sp := by
    rw [hN]
    push_cast
    ring
  rw [heq, abs_mul, abs_of_pos hsp]
  nlinarith

include hN in
theorem loopNet_N_pos : 0 < N := by
  have := ℓ.2
  rcases Nat.eq_zero_or_pos N with h | h
  · rw [h] at hN
    simp at hN
    linarith
  · exact h

include hsp hN in
theorem loopCentres_cover {D0 : ℝ} (hD00 : 0 ≤ D0)
    (hD0 : ∀ s s' : S2, sphereDist s s' ≤ D0) (p : LoopC ℓ) :
    ∃ k : Fin N, dist p (loopCentre ℓ z₀ sp k) ≤ sp / 2 + D0 := by
  have hN0 : 0 < N := loopNet_N_pos ℓ hN
  obtain ⟨p0, rfl⟩ : ∃ p0, p = loopDiffeo ℓ p0 :=
    ⟨(loopDiffeo ℓ).symm p, by simp⟩
  obtain ⟨a, hbase⟩ := exists_shift_base ℓ.2 p0
  have hp0 : loopPt ℓ.1 p0.1 a = p0 := by
    rw [← loopCoverS_base]
    exact hbase
  set k₀ : ℤ := round (a / sp) with hk₀
  have hk₀r : |a - k₀ * sp| ≤ sp / 2 := by
    have hr := abs_sub_round (a / sp)
    have h1 : a - k₀ * sp = (a / sp - round (a / sp)) * sp := by
      rw [hk₀]
      field_simp
    rw [h1, abs_mul, abs_of_pos hsp]
    nlinarith
  have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN0.ne'
  have hmod0 : 0 ≤ k₀ % N := Int.emod_nonneg k₀ hNz
  have hmodN : k₀ % N < N := Int.emod_lt_of_pos k₀ (by exact_mod_cast hN0)
  have hkk : (k₀ % N).toNat < N := by omega
  refine ⟨⟨(k₀ % N).toNat, hkk⟩, ?_⟩
  unfold loopCentre
  rw [dist3_pt_pt]
  have hcast : (((k₀ % N).toNat : ℕ) : ℤ) = k₀ % N := Int.toNat_of_nonneg hmod0
  have hfib : loopPt ℓ.1 z₀ (((k₀ % N).toNat : ℕ) * sp) = loopPt ℓ.1 z₀ (k₀ * sp) := by
    have h := (loopCoverS_eq_iff (ℓ := ℓ.1) 0 ℓ.2 (x := (z₀, (((k₀ % N).toNat : ℕ) : ℝ) * sp))
      (y := (z₀, (k₀ : ℝ) * sp))).mpr ⟨rfl, k₀ / N, ?_⟩
    · exact h
    · have h1 : ((k₀ : ℤ) : ℝ) = (((k₀ % N : ℤ)) : ℝ) + N * ((k₀ / N : ℤ) : ℝ) := by
        have h0 : k₀ = k₀ % N + N * (k₀ / N) := by rw [Int.emod_def]; ring
        exact_mod_cast h0
      have h2 : ((((k₀ % N).toNat : ℕ) : ℤ) : ℝ) = ((k₀ % N : ℤ) : ℝ) := by rw [hcast]
      have h3 : ((((k₀ % N).toNat : ℕ)) : ℝ) = ((k₀ % N : ℤ) : ℝ) := by exact_mod_cast h2
      change (k₀ : ℝ) * sp = (((k₀ % N).toNat : ℕ) : ℝ) * sp + ((k₀ / N : ℤ) : ℝ) * ℓ.1
      rw [hN, h3, h1]
      ring
  rw [hfib, ← hp0]
  refine le_trans (loopDist_le_cylS ℓ.1 0 ℓ.2 (p0.1, a) (z₀, k₀ * sp)) ?_
  have hsq := cyl_sq_dist ((p0.1, a) : sphereCylinder) (z₀, (k₀ : ℝ) * sp)
  have hsd := hD0 p0.1 z₀
  have hsd0 := sphereDist_nonneg p0.1 z₀
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [hsq]
  have h4 : (a - k₀ * sp) ^ 2 ≤ (sp / 2) ^ 2 := by
    have := sq_abs (a - k₀ * sp)
    nlinarith [abs_nonneg (a - k₀ * sp)]
  change (a - k₀ * sp) ^ 2 + sphereDist p0.1 z₀ ^ 2 ≤ (sp / 2 + D0) ^ 2
  nlinarith [mul_nonneg hsp.le hD00]

include hsp hN in
theorem loopCentres_ncard_le (x : LoopC ℓ) :
    ((loopCentres ℓ z₀ sp N ∩ {j | x ∈ ball j (2000000 * sp)}).ncard : ℝ) ≤ 4000000 := by
  have hN0 : 0 < N := loopNet_N_pos ℓ hN
  obtain ⟨x0, rfl⟩ : ∃ x0, x = loopDiffeo ℓ x0 :=
    ⟨(loopDiffeo ℓ).symm x, by simp⟩
  obtain ⟨a, hbase⟩ := exists_shift_base ℓ.2 x0
  have hx0 : loopPt ℓ.1 x0.1 a = x0 := by
    rw [← loopCoverS_base]
    exact hbase
  let F : Fin N → ℤ := fun k => ((k : ℕ) : ℤ) + round ((a - ((k : ℕ) : ℝ) * sp) / ℓ.1) * N
  have hFinj : Function.Injective F := by
    intro k k' h
    have h1 : (N : ℤ) ∣ ((k : ℕ) : ℤ) - ((k' : ℕ) : ℤ) := by
      refine ⟨round ((a - ((k' : ℕ) : ℝ) * sp) / ℓ.1) - round ((a - ((k : ℕ) : ℝ) * sp) / ℓ.1),
        ?_⟩
      have : ((k : ℕ) : ℤ) + round ((a - ((k : ℕ) : ℝ) * sp) / ℓ.1) * N =
          ((k' : ℕ) : ℤ) + round ((a - ((k' : ℕ) : ℝ) * sp) / ℓ.1) * N := h
      linarith
    have h2 : |((k : ℕ) : ℤ) - ((k' : ℕ) : ℤ)| < N := by
      rw [abs_lt]
      have := k.2
      have := k'.2
      constructor <;> omega
    have h3 := Int.eq_zero_of_abs_lt_dvd h1 h2
    exact Fin.ext (by omega)
  let T : Finset ℤ := Finset.Icc (⌊a / sp⌋ - 1999999) (⌊a / sp⌋ + 2000000)
  let S' : Set (Fin N) :=
    {k | dist (loopDiffeo ℓ x0) (loopCentre ℓ z₀ sp k) < 2000000 * sp}
  have hsub : loopCentres ℓ z₀ sp N ∩ {j | loopDiffeo ℓ x0 ∈ ball j (2000000 * sp)} ⊆
      (fun k : Fin N => loopCentre ℓ z₀ sp k) '' S' := by
    rintro j ⟨⟨k, rfl⟩, hj⟩
    refine ⟨k, ?_, rfl⟩
    rw [mem_ofPred_eq, mem_ball] at hj
    change dist (loopDiffeo ℓ x0) (loopCentre ℓ z₀ sp k) < 2000000 * sp
    exact hj
  have h1 := Set.ncard_le_ncard hsub ((Set.toFinite S').image _)
  have h2 := Set.ncard_image_le (f := fun k : Fin N => loopCentre ℓ z₀ sp k)
    (Set.toFinite S')
  have hmaps : ∀ k ∈ S', F k ∈ (T : Set ℤ) := by
    intro k hk
    have hk' : dist (loopDiffeo ℓ x0) (loopCentre ℓ z₀ sp k) < 2000000 * sp := hk
    unfold loopCentre at hk'
    rw [dist3_pt_pt, ← hx0] at hk'
    obtain ⟨-, hd⟩ := loopDist_pt_pt ℓ.2 x0.1 z₀ a (((k : ℕ) : ℝ) * sp)
    rw [hd] at hk'
    have hl := cyl_snd_le_dist ((x0.1, a) : sphereCylinder)
      (z₀, ((k : ℕ) : ℝ) * sp + round ((a - ((k : ℕ) : ℝ) * sp) / ℓ.1) * ℓ.1)
    have hl' : |a - (((k : ℕ) : ℝ) * sp + round ((a - ((k : ℕ) : ℝ) * sp) / ℓ.1) * ℓ.1)| <
        2000000 * sp := lt_of_le_of_lt hl hk'
    have hF : ((F k : ℤ) : ℝ) * sp =
        ((k : ℕ) : ℝ) * sp + round ((a - ((k : ℕ) : ℝ) * sp) / ℓ.1) * ℓ.1 := by
      change ((((k : ℕ) : ℤ) + round ((a - ((k : ℕ) : ℝ) * sp) / ℓ.1) * N : ℤ) : ℝ) * sp = _
      rw [hN]
      push_cast
      ring
    rw [← hF, abs_lt] at hl'
    have hlo : (a / sp - 2000000 : ℝ) < (F k : ℝ) := by
      have h : a / sp < (F k : ℝ) + 2000000 := by
        rw [div_lt_iff₀ hsp]
        linarith [hl'.2]
      linarith
    have hhi : (F k : ℝ) < a / sp + 2000000 := by
      have h : (F k : ℝ) * sp < (a / sp + 2000000) * sp := by
        rw [add_mul, div_mul_cancel₀ _ hsp.ne']
        linarith [hl'.1]
      exact lt_of_mul_lt_mul_right h hsp.le
    have hfl := Int.floor_le (a / sp)
    have hfl' := Int.lt_floor_add_one (a / sp)
    simp only [T, Finset.coe_Icc, Set.mem_Icc]
    have hz1 : (⌊a / sp⌋ - 2000000 : ℤ) < F k := by
      have : ((⌊a / sp⌋ - 2000000 : ℤ) : ℝ) < (F k : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    have hz2 : (F k : ℤ) < ⌊a / sp⌋ + 2000001 := by
      have : (F k : ℝ) < ((⌊a / sp⌋ + 2000001 : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    constructor <;> omega
  have h3 := Set.ncard_le_ncard_of_injOn F hmaps (hFinj.injOn) T.finite_toSet
  have h4 : (T : Set ℤ).ncard = 4000000 := by
    rw [Set.ncard_coe_finset, Int.card_Icc]
    omega
  have h5 : (loopCentres ℓ z₀ sp N ∩
      {j | loopDiffeo ℓ x0 ∈ ball j (2000000 * sp)}).ncard ≤ 4000000 := by omega
  exact_mod_cast h5

end Net

section
open DifferentialGeometry.Geometry.Metric

section

attribute [local instance] sphereMetricSpace

private abbrev cylinderMetric (ℓ : LoopLen) : MetricSpace (DifferentialGeometry.Geometry.Metric.Approximation.Cylinder S2 ℓ.1) := by
  letI : MetricSpace S2 := sphereMetricSpace
  exact inferInstance

private def loopCylinderEquiv (ℓ : LoopLen) :
    DifferentialGeometry.Geometry.Metric.Approximation.Cylinder S2 ℓ.1 ≃ LoopC ℓ where
  toFun y := ⟨(y.fst, AddCircle.equivAddCircle ℓ.1 1 ℓ.2.ne' one_ne_zero y.snd)⟩
  invFun x := WithLp.toLp 2 (x.point.1,
    (AddCircle.equivAddCircle ℓ.1 1 ℓ.2.ne' one_ne_zero).symm x.point.2)
  left_inv x := by
    change WithLp.toLp 2 (x.fst,
      (AddCircle.equivAddCircle ℓ.1 1 ℓ.2.ne' one_ne_zero).symm
        ((AddCircle.equivAddCircle ℓ.1 1 ℓ.2.ne' one_ne_zero) x.snd)) = x
    rw [AddEquiv.symm_apply_apply]
    exact WithLp.toLp_ofLp (p := 2) x
  right_inv x := by
    cases x with
    | mk point =>
      change (⟨(point.1,
        (AddCircle.equivAddCircle ℓ.1 1 ℓ.2.ne' one_ne_zero)
          ((AddCircle.equivAddCircle ℓ.1 1 ℓ.2.ne' one_ne_zero).symm point.2))⟩ : LoopC ℓ) = ⟨point⟩
      rw [AddEquiv.apply_symm_apply]

private theorem loopCylinderEquiv_fst (ℓ : LoopLen) (x : DifferentialGeometry.Geometry.Metric.Approximation.Cylinder S2 ℓ.1) :
    (loopCylinderEquiv ℓ x).point.1 = x.fst := rfl

private theorem loopCylinderEquiv_snd (ℓ : LoopLen) (x : DifferentialGeometry.Geometry.Metric.Approximation.Cylinder S2 ℓ.1) :
    (loopCylinderEquiv ℓ x).point.2 =
      AddCircle.equivAddCircle ℓ.1 1 ℓ.2.ne' one_ne_zero x.snd := rfl

private theorem loopDiffeo_symm_loopCylinderEquiv_snd (ℓ : LoopLen)
    (x : DifferentialGeometry.Geometry.Metric.Approximation.Cylinder S2 ℓ.1) (t : ℝ) (ht : ((t : ℝ) : AddCircle ℓ.1) = x.snd) :
    (((loopDiffeo ℓ).symm (loopCylinderEquiv ℓ x)).2 : AddCircle (1 : ℝ)) =
      ((t - ℓ.1 ^ 2 : ℝ) / ℓ.1 : ℝ) := by
  change ((AddCircle.equivAddCircle ℓ.1 1 ℓ.2.ne' one_ne_zero x.snd -
    ((ℓ.1 : ℝ) : AddCircle (1 : ℝ))) : AddCircle (1 : ℝ)) =
    ((t - ℓ.1 ^ 2 : ℝ) / ℓ.1 : ℝ)
  rw [← ht]
  rw [AddCircle.equivAddCircle_apply_mk]
  rw [show (t - ℓ.1 ^ 2) / ℓ.1 = t * (ℓ.1⁻¹ * 1) - ℓ.1 by field_simp]
  rw [← AddCircle.coe_sub]

private theorem loopDiffeo_symm_loopCylinderEquiv_eq (ℓ : LoopLen)
    (x : DifferentialGeometry.Geometry.Metric.Approximation.Cylinder S2 ℓ.1) (t : ℝ)
    (ht : ((t : ℝ) : AddCircle ℓ.1) = x.snd) :
    (loopDiffeo ℓ).symm (loopCylinderEquiv ℓ x) =
      loopCoverS ℓ.1 0 (x.fst, t - ℓ.1 ^ 2) := by
  apply Prod.ext
  · rfl
  · simpa only [loopCoverS, circleCoverS, Prod.map, id, add_zero] using
      loopDiffeo_symm_loopCylinderEquiv_snd ℓ x t ht

private theorem loopCylinder_dist (ℓ : LoopLen)
    (x y : DifferentialGeometry.Geometry.Metric.Approximation.Cylinder S2 ℓ.1) :
    @dist (LoopC ℓ) (loop ℓ).toDist (loopCylinderEquiv ℓ x) (loopCylinderEquiv ℓ y) =
      @dist (DifferentialGeometry.Geometry.Metric.Approximation.Cylinder S2 ℓ.1) (cylinderMetric ℓ).toDist x y := by
  let t : ℝ := (AddCircle.equivIoc (p := ℓ.1) (hp := ⟨ℓ.2⟩) (a := 0) x.snd).val
  let s : ℝ := (AddCircle.equivIoc (p := ℓ.1) (hp := ⟨ℓ.2⟩) (a := 0) y.snd).val
  have htx : ((t : ℝ) : AddCircle ℓ.1) = x.snd := by
    simpa only [t] using AddCircle.coe_equivIoc (p := ℓ.1) (hp := ⟨ℓ.2⟩) (a := 0) (y := x.snd)
  have hty : ((s : ℝ) : AddCircle ℓ.1) = y.snd := by
    simpa only [s] using AddCircle.coe_equivIoc (p := ℓ.1) (hp := ⟨ℓ.2⟩) (a := 0) (y := y.snd)
  have hx : x = WithLp.toLp 2 (x.fst, (t : AddCircle ℓ.1)) := by
    apply (WithLp.equiv 2 _).injective
    simp only [WithLp.equiv_apply]
    exact Prod.ext rfl htx.symm
  have hy : y = WithLp.toLp 2 (y.fst, (s : AddCircle ℓ.1)) := by
    apply (WithLp.equiv 2 _).injective
    simp only [WithLp.equiv_apply]
    exact Prod.ext rfl hty.symm
  have hL : @dist (LoopC ℓ) (loop ℓ).toDist (loopCylinderEquiv ℓ x) (loopCylinderEquiv ℓ y) =
      ⨅ n : ℤ, Real.sqrt (sphereDist x.fst y.fst ^ 2 +
        ((t - ℓ.1 ^ 2) - (s - ℓ.1 ^ 2) - n * ℓ.1) ^ 2) := by
    rw [dist3_loopDist, loopDiffeo_symm_loopCylinderEquiv_eq ℓ x t htx,
      loopDiffeo_symm_loopCylinderEquiv_eq ℓ y s hty, loopDist_eq_iInf_round ℓ.1 0 ℓ.2]
  have hR : @dist (DifferentialGeometry.Geometry.Metric.Approximation.Cylinder S2 ℓ.1) (cylinderMetric ℓ).toDist x y =
      ⨅ n : ℤ, Real.sqrt (sphereDist x.fst y.fst ^ 2 +
        (t - s - n * ℓ.1) ^ 2) := by
    rw [hx, hy]
    simpa only [sphereMetricSpace_dist_eq_sphereDist, WithLp.toLp_fst] using
      (dist_prod_circle_eq_iInf (Z := S2) ℓ.2 x.fst y.fst t s)
  rw [hL, hR]
  congr 1
  funext n
  congr 2
  ring

private theorem loopCylinder_dist_rescaled (ℓ : LoopLen) (R : ℝ) (hR : 0 < R)
    (x y : LoopC ℓ) :
    @dist (LoopC ℓ) ((loop ℓ).rescale R⁻¹ (inv_pos.mpr hR)).toDist x y =
      @dist (DifferentialGeometry.Geometry.Metric.Approximation.Cylinder S2 ℓ.1)
        ((cylinderMetric ℓ).rescale R⁻¹ (inv_pos.mpr hR)).toDist
        ((loopCylinderEquiv ℓ).symm x) ((loopCylinderEquiv ℓ).symm y) := by
  rw [MetricSpace.rescale_dist, MetricSpace.rescale_dist]
  have h := loopCylinder_dist ℓ ((loopCylinderEquiv ℓ).symm x) ((loopCylinderEquiv ℓ).symm y)
  simpa only [Equiv.apply_symm_apply] using congrArg (fun z => R⁻¹ * z) h

private def loopKLAOfCylinder {Y : Type*} [MetricSpace Y]
    (ℓ : LoopLen) (R : ℝ) (hR : 0 < R)
    {pCyl : DifferentialGeometry.Geometry.Metric.Approximation.Cylinder S2 ℓ.1} {q : Y} {δ : ℝ}
    (f : @KleinerLottApprox (DifferentialGeometry.Geometry.Metric.Approximation.Cylinder S2 ℓ.1) Y
      ((cylinderMetric ℓ).rescale R⁻¹ (inv_pos.mpr hR)) _ pCyl q δ) :
    @KleinerLottApprox (LoopC ℓ) Y
      ((loop ℓ).rescale R⁻¹ (inv_pos.mpr hR)) _
      (loopCylinderEquiv ℓ pCyl) q δ := by
  let e := loopCylinderEquiv ℓ
  letI : MetricSpace (LoopC ℓ) := (loop ℓ).rescale R⁻¹ (inv_pos.mpr hR)
  letI : MetricSpace (DifferentialGeometry.Geometry.Metric.Approximation.Cylinder S2 ℓ.1) :=
    (cylinderMetric ℓ).rescale R⁻¹ (inv_pos.mpr hR)
  letI : PseudoMetricSpace (LoopC ℓ) := ((loop ℓ).rescale R⁻¹ (inv_pos.mpr hR)).toPseudoMetricSpace
  letI : PseudoMetricSpace (DifferentialGeometry.Geometry.Metric.Approximation.Cylinder S2 ℓ.1) :=
    ((cylinderMetric ℓ).rescale R⁻¹ (inv_pos.mpr hR)).toPseudoMetricSpace
  have hball (x : LoopC ℓ) :
      e.symm x ∈ Metric.ball pCyl δ⁻¹ ↔ x ∈ Metric.ball (e pCyl) δ⁻¹ := by
    rw [Metric.mem_ball, Metric.mem_ball]
    have hd := loopCylinder_dist_rescaled ℓ R hR x (e pCyl)
    rw [e.symm_apply_apply] at hd
    rw [← hd]
  refine {
    error_pos := f.error_pos
    error_lt_one := f.error_lt_one
    toFun := fun x => f.toFun (e.symm x)
    basepoint := ?_
    distortion := ?_
    coverage := ?_ }
  · change f.toFun (e.symm (e pCyl)) = q
    rw [e.symm_apply_apply, f.basepoint]
  · intro x hx x' hx'
    have hx1 : e.symm x ∈ Metric.ball pCyl δ⁻¹ := (hball x).mpr hx
    have hx2 : e.symm x' ∈ Metric.ball pCyl δ⁻¹ := (hball x').mpr hx'
    have hd := loopCylinder_dist_rescaled ℓ R hR x x'
    have hf := f.distortion (e.symm x) hx1 (e.symm x') hx2
    rwa [← hd] at hf
  · intro y hy
    have himg : (fun x => f.toFun (e.symm x)) '' Metric.ball (e pCyl) δ⁻¹ =
        f.toFun '' Metric.ball pCyl δ⁻¹ := by
      rw [← Set.image_image]
      apply congrArg (fun s => f.toFun '' s)
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hball x).mpr hx
      · intro hz
        have hz' : e z ∈ Metric.ball (e pCyl) δ⁻¹ := by
          rw [Metric.mem_ball] at hz ⊢
          have hd := loopCylinder_dist_rescaled ℓ R hR (e z) (e pCyl)
          rw [e.symm_apply_apply, e.symm_apply_apply] at hd
          exact hd.trans_lt hz
        exact ⟨e z, hz', by simp only [e, Equiv.symm_apply_apply]⟩
    rw [himg]
    exact f.coverage y hy

private theorem loopKLA_of_cylinder {Y : Type*} [MetricSpace Y]
    (ℓ : LoopLen) (R : ℝ) (hR : 0 < R)
    {pCyl : DifferentialGeometry.Geometry.Metric.Approximation.Cylinder S2 ℓ.1} {q : Y} {δ : ℝ}
    (f : @KleinerLottApprox (DifferentialGeometry.Geometry.Metric.Approximation.Cylinder S2 ℓ.1) Y
      ((cylinderMetric ℓ).rescale R⁻¹ (inv_pos.mpr hR)) _ pCyl q δ) :
    Nonempty (@KleinerLottApprox (LoopC ℓ) Y
      ((loop ℓ).rescale R⁻¹ (inv_pos.mpr hR)) _
      (loopCylinderEquiv ℓ pCyl) q δ) :=
  ⟨loopKLAOfCylinder (ℓ := ℓ) (R := R) (hR := hR) (pCyl := pCyl) (q := q) (δ := δ) f⟩

end

section Rank

variable (ℓ : LoopLen) {R : ℝ} (hR : 0 < R) {β : ℕ → ℝ} {D0 : ℝ}

theorem loopRank_eq_one (hD0 : ∀ s s' : S2, sphereDist s s' ≤ D0) (hβ1 : 0 < β 1)
    (hβ1' : β 1 < 1) (hβ2 : β 2 ≤ 3 / 20) (hβ3 : β 3 ≤ 3 / 20)
    (hthin : β 1 / 2 + D0 / R ≤ 1 / 100) (hℓ : 8 * R / β 1 ≤ ℓ.1) (p : LoopC ℓ) :
    Approximation.SplittingRankStrata.scaledSplittingRank.{0, 0} (fun _ : LoopC ℓ => R) (fun _ => hR) β p = 1 := by
  have hδ : 0 < β 1 / 2 := half_pos hβ1
  have hδ1 : β 1 / 2 < 1 := by linarith
  have hℓ' : 4 * R / (β 1 / 2) ≤ ℓ.1 := by
    have : 4 * R / (β 1 / 2) = 8 * R / β 1 := by field_simp; ring
    linarith
  obtain ⟨Z, mZ, z, hZ, ⟨f⟩⟩ := exists_kleinerLottApprox_loop_with_bounded_fibre ℓ hR hδ hδ1 hℓ' hD0 p
  exact MetricRank.scaledSplittingRank_eq_one_of_thin_line_only (hρ := fun _ => hR) (m := loop ℓ)
    f hZ hthin (by linarith) hβ1' hβ2 hβ3

theorem loopStratum_one_eq_univ (hD0 : ∀ s s' : S2, sphereDist s s' ≤ D0)
    (hβ1 : 0 < β 1) (hβ1' : β 1 < 1) (hβ2 : β 2 ≤ 3 / 20) (hβ3 : β 3 ≤ 3 / 20)
    (hthin : β 1 / 2 + D0 / R ≤ 1 / 100) (hℓ : 8 * R / β 1 ≤ ℓ.1) :
    Approximation.SplittingRankStrata.scaledSplittingStratum.{0, 0} (fun _ : LoopC ℓ => R) (fun _ => hR) β 1 = univ :=
  eq_univ_of_forall fun p => loopRank_eq_one ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ p

theorem loopStratum_ne_one_empty (hD0 : ∀ s s' : S2, sphereDist s s' ≤ D0)
    (hβ1 : 0 < β 1) (hβ1' : β 1 < 1) (hβ2 : β 2 ≤ 3 / 20) (hβ3 : β 3 ≤ 3 / 20)
    (hthin : β 1 / 2 + D0 / R ≤ 1 / 100) (hℓ : 8 * R / β 1 ≤ ℓ.1) {k : Fin 4} (hk : k ≠ 1) :
    Approximation.SplittingRankStrata.scaledSplittingStratum.{0, 0} (fun _ : LoopC ℓ => R) (fun _ => hR) β k = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => hk (Fin.ext ?_)
  change Approximation.SplittingRankStrata.scaledSplittingRank.{0, 0} (fun _ : LoopC ℓ => R) (fun _ => hR) β p = k.val at hp
  rw [loopRank_eq_one ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ p] at hp
  exact hp.symm

theorem loopNotEdge (hD0 : ∀ s s' : S2, sphereDist s s' ≤ D0) (hβ1 : 0 < β 1)
    (hβ1' : β 1 < 1) (hthin : β 1 / 2 + D0 / R ≤ 1 / 100) (hℓ : 8 * R / β 1 ≤ ℓ.1)
    {Δ b s : ℝ} (hΔ : 1 ≤ Δ) (hbs : b + s ≤ 1 / 100) (p : LoopC ℓ) :
    ¬ @Approximation.isEdgePoint.{0, 0} (LoopC ℓ) ((loop ℓ).rescale R⁻¹ (inv_pos.mpr hR)) p Δ b
      s := by
  have hδ : 0 < β 1 / 2 := half_pos hβ1
  have hδ1 : β 1 / 2 < 1 := by linarith
  have hℓ' : 4 * R / (β 1 / 2) ≤ ℓ.1 := by
    have : 4 * R / (β 1 / 2) = 8 * R / β 1 := by field_simp; ring
    linarith
  exact @Approximation.not_isEdgePoint_of_thin_line.{0, 0, 0} (LoopC ℓ)
    ((loop ℓ).rescale R⁻¹ (inv_pos.mpr hR)) p Δ b s (β 1 / 2) (D0 / R) hΔ hbs hthin
    (exists_kleinerLottApprox_loop_with_bounded_fibre ℓ hR hδ hδ1 hℓ' hD0 p)

theorem loopSlimFactor (hD0 : ∀ s s' : S2, sphereDist s s' ≤ D0) (hβ1 : 0 < β 1)
    (hβ1' : β 1 < 1) (hthin : β 1 / 2 + D0 / R ≤ 1 / 100) (hℓ : 8 * R / β 1 ≤ ℓ.1) {Δ : ℝ}
    (hΔ : 1 ≤ Δ) (p : LoopC ℓ) :
    ∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
      Bornology.IsBounded (univ : Set Z) ∧ Metric.diam (univ : Set Z) < 1000 * Δ ∧
      Nonempty (@KleinerLottApprox (LoopC ℓ) (WithLp 2 (ℝ × Z))
        ((loop ℓ).rescale R⁻¹ (inv_pos.mpr hR)) _ p (WithLp.toLp 2 ((0 : ℝ), z))
        (β 1)) := by
  have hℓ' : 4 * R / β 1 ≤ ℓ.1 := by
    have : 4 * R / β 1 ≤ 8 * R / β 1 := by
      apply div_le_div_of_nonneg_right _ hβ1.le
      linarith
    linarith
  let mS : MetricSpace S2 := sphereMetricSpace
  let mCyl : MetricSpace (DifferentialGeometry.Geometry.Metric.Approximation.Cylinder S2 ℓ.1) := by
    letI := mS
    exact inferInstance
  let mCylR : MetricSpace (DifferentialGeometry.Geometry.Metric.Approximation.Cylinder S2 ℓ.1) :=
    mCyl.rescale R⁻¹ (inv_pos.mpr hR)
  let mLoopR : MetricSpace (LoopC ℓ) := (loop ℓ).rescale R⁻¹ (inv_pos.mpr hR)
  let mZ : MetricSpace S2 := mS.rescale R⁻¹ (inv_pos.mpr hR)
  let mTarget : MetricSpace (WithLp 2 (ℝ × S2)) := by
    letI := mZ
    exact inferInstance
  let pCyl : DifferentialGeometry.Geometry.Metric.Approximation.Cylinder S2 ℓ.1 :=
    (loopCylinderEquiv ℓ).symm p
  have hpCyl : loopCylinderEquiv ℓ pCyl = p := by
    simp only [pCyl, Equiv.apply_symm_apply]
  have hfst : pCyl.fst = p.point.1 := rfl
  obtain ⟨f⟩ := Approximation.cylinder_kleinerLottApprox (Z := S2) (mZ := mS) (l := ℓ.1)
    (R := R) (δ := β 1) hR hβ1 hβ1' hℓ' pCyl
  have hf' : Nonempty (@KleinerLottApprox (LoopC ℓ) (WithLp 2 (ℝ × S2)) mLoopR mTarget
      p (WithLp.toLp 2 ((0 : ℝ), pCyl.fst)) (β 1)) := by
    obtain ⟨f'⟩ := loopKLA_of_cylinder (ℓ := ℓ) (R := R) (hR := hR)
      (pCyl := pCyl) (q := WithLp.toLp 2 ((0 : ℝ), pCyl.fst)) (δ := β 1) f
    exact ⟨by simpa only [hpCyl] using f'⟩
  have hZ : ∀ a b : S2, @dist S2 mZ.toDist a b ≤ D0 / R := by
    intro a b
    rw [MetricSpace.rescale_dist, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hD0 a b) (inv_nonneg.mpr hR.le)
  refine ⟨S2, mZ, p.point.1, ?_, ?_, ?_⟩
  · exact @Metric.isBounded_iff S2 mZ.toPseudoMetricSpace |>.mpr
      ⟨D0 / R, fun a _ b _ => hZ a b⟩
  · have hD00 : 0 ≤ D0 / R :=
      le_trans (@dist_nonneg S2 mZ.toPseudoMetricSpace p.point.1 p.point.1)
        (hZ p.point.1 p.point.1)
    have hdiam : @Metric.diam S2 mZ.toPseudoMetricSpace (univ : Set S2) ≤ D0 / R :=
      @Metric.diam_le_of_forall_dist_le S2 (univ : Set S2) mZ.toPseudoMetricSpace (D0 / R)
        hD00 (fun a _ b _ => hZ a b)
    have hβhalf : 0 < β 1 / 2 := half_pos hβ1
    linarith
  · simpa only [hfst] using hf'

end Rank

end

section Families

variable (ℓ : LoopLen) {R : ℝ} (hR : 0 < R) {β : ℕ → ℝ} {D0 : ℝ}
  (hD0 : ∀ s s' : S2, sphereDist s s' ≤ D0) (hβ1 : 0 < β 1) (hβ1' : β 1 < 1)
  (hβ2 : β 2 ≤ 3 / 20) (hβ3 : β 3 ≤ 3 / 20) (hthin : β 1 / 2 + D0 / R ≤ 1 / 100)
  (hℓ : 8 * R / β 1 ≤ ℓ.1)

include hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ in
theorem loopNotMemStratum {k : Fin 4} (hk : k ≠ 1) (p : LoopC ℓ) :
    p ∉ DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata.scaledSplittingStratum.{0, 0} (fun _ : LoopC ℓ => R) (fun _ => hR) β k := by
  rw [loopStratum_ne_one_empty ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ hk]
  exact notMem_empty p

include hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ in
def loopCircle :
    CircleFamily 𝓘(ℝ, E3) (LoopC ℓ) (fun _ => R) (fun _ => hR) β where
  centres := ∅
  finite_centres := finite_empty
  centres_subset := empty_subset _
  disjoint_centres := pairwiseDisjoint_empty
  covers := fun p hp => absurd hp
    (loopNotMemStratum ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ (by decide) p)
  chart := fun j hj => absurd hj (notMem_empty j)
  chart_center := fun j hj => absurd hj (notMem_empty j)
  cutoff := fun _ _ => 0
  contMDiff_cutoff := fun j hj => absurd hj (notMem_empty j)
  cutoff_mem_Icc := fun j hj => absurd hj (notMem_empty j)
  cutoff_eq_one := fun j hj => absurd hj (notMem_empty j)
  coord_lt_of_cutoff_ne_zero := fun j hj => absurd hj (notMem_empty j)
  tsupport_subset_domain := fun j hj => absurd hj (notMem_empty j)
  plateau := fun j hj => absurd hj (notMem_empty j)
  tsupport_subset_ball := fun j hj => absurd hj (notMem_empty j)
  multiplicity := fun x => by
    rw [empty_inter, ncard_empty, Nat.cast_zero]
    exact multiplicity_ratio_nonneg _ _ _ (by norm_num) (by norm_num) (by norm_num)

variable {Δ σc μ b s b' s' ε γc βc : ℝ}

include hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ in
def loopEdge (hΔ : 1 ≤ Δ) (hbs : b + s ≤ 1 / 100) :
    EdgeFamily (LoopC ℓ) (loopMetric3 ℓ) (loopMetric3_riemannianEDist_eq_dist ℓ) (fun _ => R)
      (fun _ => hR) β Δ σc μ b s b' s' ε γc βc where
  centres := ∅
  finite_centres := finite_empty
  strong := fun j hj => absurd hj (notMem_empty j)
  disjoint_centres := pairwiseDisjoint_empty
  covers_strong := fun a ha => absurd ha
    (loopNotEdge ℓ hR hD0 hβ1 hβ1' hthin hℓ hΔ hbs a)
  covers_nonslim := fun p _ hns => absurd (loopSlimFactor ℓ hR hD0 hβ1 hβ1' hthin hℓ hΔ p) hns
  multiplicity := fun x => by
    rw [empty_inter, ncard_empty, Nat.cast_zero]
    exact multiplicity_ratio_nonneg _ _ _ (by norm_num) (by norm_num) (by norm_num)
  smoothing := fun _ => 0
  smoothing_nonneg := fun _ => le_rfl
  lipschitz_smoothing := (LipschitzWith.const (0 : ℝ)).weaken zero_le
  smoothing_value := fun p hp => absurd hp (notMem_empty p)
  chart := fun j hj => absurd hj (notMem_empty j)
  chart_center := fun j hj => absurd hj (notMem_empty j)

variable {δ εr e T V : ℝ}

include hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ in
def loopZero :
    ZeroModelFamily 𝓘(ℝ, E3) (LoopC ℓ) (loopMetric3 ℓ) (fun _ => R) (fun _ => hR) β
      (fun _ : LoopC ℓ => LoopC ℓ) (fun _ : LoopC ℓ => PUnit.{1})
      (fun _ => PUnit.unit) δ εr e T V where
  centres := ∅
  finite_centres := finite_empty
  zero := fun i hi => absurd hi (notMem_empty i)
  zero_center := fun i hi => absurd hi (notMem_empty i)
  radius_mem := fun i hi => absurd hi (notMem_empty i)
  disjoint := fun i hi => absurd hi (notMem_empty i)
  meets_stratum := fun i hi => absurd hi (notMem_empty i)
  covers_stratum := fun p hp => absurd hp
    (loopNotMemStratum ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ (by decide) p)
  one_end := fun i hi => absurd hi (notMem_empty i)

section SlimFam

variable {Δ σs vs : ℝ} {K : ℕ} (hΔ : 1 ≤ Δ) (hσs : 0 < σs) (hσs1 : σs ≤ 1 / 100) (hvs : 0 < vs)
  (hK : 5 ≤ K) (hR1 : 1 ≤ R) (hD00 : 0 ≤ D0) (z₀ : S2) {N : ℕ} (hN : ℓ.1 = N * (Δ * R))
  (hΔR : 2 * D0 ≤ Δ * R)

include hβ1 hβ1' hℓ hR in
theorem loop_two_R_le : 2 * R ≤ ℓ.1 := by
  have h1 : 8 * R ≤ 8 * R / β 1 := by
    rw [le_div_iff₀ hβ1]
    nlinarith
  linarith

include hΔ hR in
theorem loop_sp_pos : 0 < Δ * R := mul_pos (by linarith) hR

def loopSlimA (j : LoopC ℓ) (hj : j ∈ loopCentres ℓ z₀ (Δ * R) N) : ℝ :=
  ((Classical.choose (Set.mem_range.mp hj) : Fin N) : ℕ) * (Δ * R)

theorem loopSlimHja (j : LoopC ℓ) (hj : j ∈ loopCentres ℓ z₀ (Δ * R) N) :
    j = loopDiffeo ℓ (loopCoverS ℓ.1 (loopSlimA ℓ z₀ j hj) (z₀, 0)) := by
  refine (Classical.choose_spec (Set.mem_range.mp hj)).symm.trans ?_
  unfold loopCentre loopSlimA
  rw [loopCoverS_base]
  rfl

end SlimFam

end Families

end DifferentialGeometry.Geometry.Collapse
