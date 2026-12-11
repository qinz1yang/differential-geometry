module

public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.Collar
public import DifferentialGeometry.Geometry.Metric.Sphere.RadialReflection

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology InnerProductSpace
open Topology Function Set
open DifferentialGeometry.Geometry

namespace DifferentialGeometry.Topology
open ConnectedSumQuotient

variable {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N]

namespace ThreeManifold.ConnectedSum.SeamCollar

abbrev SeamShell (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 3 / 2}

abbrev Seam (n : ℕ) : Type := {x : EuclideanSpace ℝ (Fin n) // x ∈ SeamShell n}

theorem seamShell_subset_shell_two {n : ℕ} : SeamShell n ⊆ shell (E := EuclideanSpace ℝ (Fin n)) 2 := by
  intro x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

abbrev unitVec (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  unitVector x hx

@[simp]
theorem unitVec_val (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) :
    ((unitVec x hx : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n)) = ‖x‖⁻¹ • x := rfl

theorem norm_unitVec (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) :
    ‖((unitVec x hx : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n))‖ = 1 :=
  norm_unitVector x hx

theorem smul_unitVec (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) :
    ‖x‖ • ((unitVec x hx : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n)) = x :=
  smul_unitVector x hx

theorem norm_smul_unitVec (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) (r : ℝ) (hr : 0 ≤ r) :
    ‖r • ((unitVec x hx : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n))‖ = r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, norm_unitVec, mul_one]

theorem unitVec_eq_of_smul_eq {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : r • ((unitVec x hx : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n)) =
      s • ((unitVec y hy : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n))) :
    (unitVec x hx : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) =
      unitVec y hy :=
  unitVector_eq_of_smul_eq hx hy hr hs h

theorem mem_chart_source_of_norm_le_two (c : BallChart n I M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 2) : x ∈ c.chart.source :=
  c.closedBall_subset_source (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)

theorem continuous_radialFamily' {α : Type*} [TopologicalSpace α]
    (c : BallChart n I M)
    (z : α → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (r : α → ℝ)
    (hz : Continuous z) (hr : Continuous r) (h1 : ∀ p, 1 ≤ r p) (h2 : ∀ p, r p ≤ 2) :
    Continuous fun p => c.radialMap (z p) (r p) ⟨h1 p, h2 p⟩ := by
  have hsmul : Continuous fun p : α =>
      r p • ((z p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n)) :=
    hr.smul (continuous_subtype_val.comp hz)
  have hsrc : ∀ p : α,
      r p • ((z p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n)) ∈ c.chart.source := by
    intro p
    refine mem_chart_source_of_norm_le_two c ?_
    have hz1 : ‖((z p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n))‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using (z p).2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_trans zero_le_one (h1 p)), hz1, mul_one]
    exact h2 p
  have hchart : Continuous fun p : α =>
      (⟨c.chart (r p • ((z p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
          EuclideanSpace ℝ (Fin n))),
        (c.radialMap (z p) (r p) ⟨h1 p, h2 p⟩).2⟩ : c.Punctured) :=
    ((c.chart.contMDiffOn_toFun.continuousOn.comp_continuous hsmul hsrc)).subtype_mk _
  convert hchart using 1
  funext p
  exact Subtype.ext rfl

theorem seam_ne_zero (x : Seam n) : (x : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
  intro h
  have h1 := x.2.1
  rw [h, norm_zero] at h1
  norm_num at h1

def seamDir (x : Seam n) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  unitVec (x : EuclideanSpace ℝ (Fin n)) (seam_ne_zero x)

theorem coe_seamDir_eq (x : Seam n) :
    ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n)) = ‖(x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
        (x : EuclideanSpace ℝ (Fin n)) := rfl

theorem smul_seamDir (x : Seam n) :
    ‖(x : EuclideanSpace ℝ (Fin n))‖ •
      ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n)) = (x : EuclideanSpace ℝ (Fin n)) :=
  smul_unitVec _ (seam_ne_zero x)

theorem seamDir_eq_unitVector (x : Seam n) :
    seamDir x = Geometry.unitVector (x : EuclideanSpace ℝ (Fin n)) (seam_ne_zero x) := rfl

theorem continuous_seamDir : Continuous (seamDir : Seam n → _) := by
  have hnorm : Continuous fun x : Seam n => ‖(x : EuclideanSpace ℝ (Fin n))‖ :=
    continuous_norm.comp continuous_subtype_val
  have hinv : Continuous fun x : Seam n => (‖(x : EuclideanSpace ℝ (Fin n))‖)⁻¹ :=
    hnorm.inv₀ fun x => norm_ne_zero_iff.mpr (seam_ne_zero x)
  have hval : Continuous fun x : Seam n =>
      ((‖(x : EuclideanSpace ℝ (Fin n))‖)⁻¹ • (x : EuclideanSpace ℝ (Fin n))) :=
    hinv.smul continuous_subtype_val
  have hmem : ∀ x : Seam n, ((‖(x : EuclideanSpace ℝ (Fin n))‖)⁻¹ •
      (x : EuclideanSpace ℝ (Fin n))) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    intro x
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (seam_ne_zero x))]
  have := hval.subtype_mk hmem
  convert this using 1
  funext x
  exact Subtype.ext rfl

theorem continuous_seamDir_comp
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Continuous fun x : Seam n => a (seamDir x) :=
  a.continuous.comp continuous_seamDir

variable (c : BallChart n I M) (d : BallChart n J N)
  (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)

def seamLeft : Seam n → ConnectedSumQuotient c d a := fun x =>
  inl c d a (c.radialMap (seamDir x) (max 1 ‖(x : EuclideanSpace ℝ (Fin n))‖) (by
    refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
    linarith [x.2.2]))

def seamRight : Seam n → ConnectedSumQuotient c d a := fun x =>
  inr c d a (d.radialMap (a (seamDir x)) (max 1 (2 - ‖(x : EuclideanSpace ℝ (Fin n))‖)) (by
    refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
    linarith [x.2.1]))

theorem continuous_seamLeft : Continuous (seamLeft c d a) :=
  (ConnectedSumQuotient.continuous_inl c d a).comp
    (continuous_radialFamily' c (fun x : Seam n => seamDir x)
      (fun x : Seam n => max 1 ‖(x : EuclideanSpace ℝ (Fin n))‖)
      continuous_seamDir (continuous_const.max (continuous_norm.comp continuous_subtype_val))
      (fun x => le_max_left _ _) (fun x => by
        refine max_le (by norm_num) ?_
        linarith [x.2.2]))

theorem continuous_seamRight : Continuous (seamRight c d a) :=
  (ConnectedSumQuotient.continuous_inr c d a).comp
    (continuous_radialFamily' d (fun x : Seam n => a (seamDir x))
      (fun x : Seam n => max 1 (2 - ‖(x : EuclideanSpace ℝ (Fin n))‖))
      (continuous_seamDir_comp a)
      (continuous_const.max (continuous_const.sub (continuous_norm.comp continuous_subtype_val)))
      (fun x => le_max_left _ _) (fun x => by
        refine max_le (by norm_num) ?_
        linarith [x.2.1]))

def seamMap : Seam n → ConnectedSumQuotient c d a := fun x =>
  if 1 ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖ then seamLeft c d a x else seamRight c d a x

theorem frontier_seam_cut :
    frontier {x : Seam n | (1 : ℝ) ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖} ⊆
      {x : Seam n | ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1} := by
  have h := frontier_half_le_subset_eq_zero
    (fun x : Seam n => ‖(x : EuclideanSpace ℝ (Fin n))‖ - 1)
    (continuous_norm.comp continuous_subtype_val |>.sub continuous_const)
  simpa [sub_nonneg, sub_eq_zero] using h

theorem seamLeft_eq_of_one_le (x : Seam n) (h : 1 ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖) :
    seamLeft c d a x = inl c d a (c.radialMap (seamDir x) ‖(x : EuclideanSpace ℝ (Fin n))‖
      ⟨h, by linarith [x.2.2]⟩) := by
  unfold seamLeft
  congr 1
  apply Subtype.ext
  change c.chart ((max 1 ‖(x : EuclideanSpace ℝ (Fin n))‖) •
      ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n))) =
    c.chart (‖(x : EuclideanSpace ℝ (Fin n))‖ •
      ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n)))
  rw [max_eq_right h]

theorem seamRight_eq_of_lt_one (x : Seam n) (h : ‖(x : EuclideanSpace ℝ (Fin n))‖ < 1) :
    seamRight c d a x = inr c d a (d.radialMap (a (seamDir x))
      (2 - ‖(x : EuclideanSpace ℝ (Fin n))‖) ⟨by linarith, by linarith [x.2.1]⟩) := by
  unfold seamRight
  congr 1
  apply Subtype.ext
  change d.chart ((max 1 (2 - ‖(x : EuclideanSpace ℝ (Fin n))‖)) •
      ((a (seamDir x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n))) =
    d.chart ((2 - ‖(x : EuclideanSpace ℝ (Fin n))‖) •
      ((a (seamDir x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n)))
  rw [max_eq_right (by linarith : (1 : ℝ) ≤ 2 - ‖(x : EuclideanSpace ℝ (Fin n))‖)]

theorem seamLeft_eq_boundary (x : Seam n) (hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1) :
    seamLeft c d a x = inl c d a (c.boundaryMap (seamDir x)) := by
  rw [seamLeft_eq_of_one_le c d a x (le_of_eq hx.symm)]
  congr 1
  apply Subtype.ext
  change c.chart (‖(x : EuclideanSpace ℝ (Fin n))‖ •
      ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n))) =
    c.chart (((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n)))
  rw [hx]
  simp

theorem seamRight_eq_boundary (x : Seam n) (hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1) :
    seamRight c d a x = inr c d a (d.boundaryMap (a (seamDir x))) := by
  unfold seamRight
  congr 1
  apply Subtype.ext
  change d.chart ((max 1 (2 - ‖(x : EuclideanSpace ℝ (Fin n))‖)) •
      ((a (seamDir x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n))) =
    d.chart (((a (seamDir x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n)))
  rw [hx]
  norm_num

theorem seamLeft_eq_seamRight_of_norm_eq_one (x : Seam n)
    (hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1) :
    seamLeft c d a x = seamRight c d a x := by
  rw [seamLeft_eq_boundary c d a x hx, seamRight_eq_boundary c d a x hx]
  exact boundary_eq c d a (seamDir x)

theorem seamMap_of_one_le (x : Seam n) (h : 1 ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖) :
    seamMap c d a x = seamLeft c d a x := by
  unfold seamMap
  rw [ite_eq_left h]

theorem seamMap_of_lt_one (x : Seam n) (h : ¬ 1 ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖) :
    seamMap c d a x = seamRight c d a x := by
  unfold seamMap
  rw [ite_eq_right h]

theorem continuous_seamMap : Continuous (seamMap c d a) := by
  have h : seamMap c d a = fun x : Seam n =>
      if 1 ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖ then seamLeft c d a x else seamRight c d a x := rfl
  rw [h]
  refine continuous_if ?_ ((continuous_seamLeft c d a).continuousOn.mono (Set.subset_univ _))
    ((continuous_seamRight c d a).continuousOn.mono (Set.subset_univ _))
  intro x hx
  exact seamLeft_eq_seamRight_of_norm_eq_one c d a x (frontier_seam_cut hx)

theorem norm_smul_seamDir (x : Seam n) {r : ℝ} (hr : 0 ≤ r) :
    ‖r • ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n))‖ = r :=
  norm_smul_unitVec _ (seam_ne_zero x) r hr

theorem norm_coe_sphere (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖((z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n))‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using z.2

theorem coe_sphere_mem_source (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ((z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n)) ∈ c.chart.source :=
  mem_chart_source_of_norm_le_two c (by rw [norm_coe_sphere]; norm_num)

theorem smul_coe_sphere_mem_source (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {r : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ 2) :
    r • ((z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n)) ∈ c.chart.source :=
  mem_chart_source_of_norm_le_two c (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_trans zero_le_one h1), norm_coe_sphere,
      mul_one]
    exact h2)

theorem seamDir_eq_of_smul_eq {r s : ℝ} {x y : Seam n} (hr : 0 < r) (hs : 0 < s)
    (h : r • ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n)) =
      s • ((seamDir y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n))) :
    r = s ∧ ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n)) =
      ((seamDir y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n)) := by
  have hrs : r = s := by
    have h1 : ‖r • ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n))‖ =
        ‖s • ((seamDir y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
          EuclideanSpace ℝ (Fin n))‖ := by rw [h]
    rwa [norm_smul_seamDir x hr.le, norm_smul_seamDir y hs.le] at h1
  refine ⟨hrs, ?_⟩
  have h2 := h
  rw [hrs] at h2
  have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin n) => s⁻¹ • w) h2
  simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt hs), one_smul] using h3

theorem eq_of_norm_eq_of_seamDir_eq {x y : Seam n}
    (hn : ‖(x : EuclideanSpace ℝ (Fin n))‖ = ‖(y : EuclideanSpace ℝ (Fin n))‖)
    (h : ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n)) =
      ((seamDir y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n))) :
    x = y := by
  refine Subtype.ext ?_
  calc (x : EuclideanSpace ℝ (Fin n))
      = ‖(x : EuclideanSpace ℝ (Fin n))‖ •
        ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
          EuclideanSpace ℝ (Fin n)) := (smul_unitVec _ (seam_ne_zero x)).symm
    _ = ‖(y : EuclideanSpace ℝ (Fin n))‖ •
        ((seamDir y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
          EuclideanSpace ℝ (Fin n)) := by rw [hn, h]
    _ = (y : EuclideanSpace ℝ (Fin n)) := smul_unitVec _ (seam_ne_zero y)

theorem eq_of_smul_sphereMap_eq {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    {u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (h : t • ((a u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n)) =
      s • ((a v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n))) :
    t = s ∧ u = v := by
  have hts : t = s := by
    have h1 : ‖t • ((a u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n))‖ =
        ‖s • ((a v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
          EuclideanSpace ℝ (Fin n))‖ := by rw [h]
    rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.le, norm_coe_sphere, mul_one,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.le, norm_coe_sphere, mul_one] at h1
  refine ⟨hts, ?_⟩
  have h2 := h
  rw [← hts] at h2
  have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin n) => t⁻¹ • w) h2
  have h4 : ((a u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n)) =
      ((a v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n)) := by
    simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul] using h3
  exact a.injective (Subtype.ext h4)

theorem seamDir_eq_of_radialMap_eq (x y : Seam n) (hx : 1 ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖)
    (hy : 1 ≤ ‖(y : EuclideanSpace ℝ (Fin n))‖)
    (h : c.radialMap (seamDir x) ‖(x : EuclideanSpace ℝ (Fin n))‖
        ⟨hx, by linarith [x.2.2]⟩ =
      c.radialMap (seamDir y) ‖(y : EuclideanSpace ℝ (Fin n))‖
        ⟨hy, by linarith [y.2.2]⟩) :
    x = y := by
  have hchart : c.chart (‖(x : EuclideanSpace ℝ (Fin n))‖ •
      ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n))) =
      c.chart (‖(y : EuclideanSpace ℝ (Fin n))‖ •
        ((seamDir y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n))) := by
    exact congrArg Subtype.val h
  have hv : ‖(x : EuclideanSpace ℝ (Fin n))‖ •
      ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n)) =
      ‖(y : EuclideanSpace ℝ (Fin n))‖ •
        ((seamDir y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n)) :=
    c.chart.toPartialEquiv.injOn
      (smul_coe_sphere_mem_source c (seamDir x) hx (by linarith [x.2.2]))
      (smul_coe_sphere_mem_source c (seamDir y) hy (by linarith [y.2.2]))
      hchart
  obtain ⟨hrs, hd⟩ := seamDir_eq_of_smul_eq (by linarith) (by linarith) hv
  exact eq_of_norm_eq_of_seamDir_eq hrs hd

theorem eq_of_radialMap_eq_of_lt_one (x y : Seam n) (hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ < 1)
    (hy : ‖(y : EuclideanSpace ℝ (Fin n))‖ < 1)
    (h : d.radialMap (a (seamDir x)) (2 - ‖(x : EuclideanSpace ℝ (Fin n))‖)
        ⟨by linarith, by have h := norm_nonneg (x : EuclideanSpace ℝ (Fin n)); linarith⟩ =
      d.radialMap (a (seamDir y)) (2 - ‖(y : EuclideanSpace ℝ (Fin n))‖)
        ⟨by linarith, by have h := norm_nonneg (y : EuclideanSpace ℝ (Fin n)); linarith⟩) :
    x = y := by
  have hchart : d.chart ((2 - ‖(x : EuclideanSpace ℝ (Fin n))‖) •
      ((a (seamDir x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n))) =
      d.chart ((2 - ‖(y : EuclideanSpace ℝ (Fin n))‖) •
        ((a (seamDir y) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
          EuclideanSpace ℝ (Fin n))) := by
    exact congrArg Subtype.val h
  have hv : (2 - ‖(x : EuclideanSpace ℝ (Fin n))‖) •
      ((a (seamDir x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n)) =
      (2 - ‖(y : EuclideanSpace ℝ (Fin n))‖) •
        ((a (seamDir y) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
          EuclideanSpace ℝ (Fin n)) :=
    d.chart.toPartialEquiv.injOn
      (smul_coe_sphere_mem_source d (a (seamDir x)) (by linarith)
        (by have h := norm_nonneg (x : EuclideanSpace ℝ (Fin n)); linarith))
      (smul_coe_sphere_mem_source d (a (seamDir y)) (by linarith)
        (by have h := norm_nonneg (y : EuclideanSpace ℝ (Fin n)); linarith))
      hchart
  obtain ⟨hrs, huv⟩ := eq_of_smul_sphereMap_eq a (t := 2 - ‖(x : EuclideanSpace ℝ (Fin n))‖)
    (s := 2 - ‖(y : EuclideanSpace ℝ (Fin n))‖) (by linarith [x.2.2]) (by linarith [y.2.2]) hv
  exact eq_of_norm_eq_of_seamDir_eq (by linarith) (congrArg Subtype.val huv)

theorem seamMap_injective : Function.Injective (seamMap c d a) := by
  intro x y hxy
  by_cases hx : 1 ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖
  · by_cases hy : 1 ≤ ‖(y : EuclideanSpace ℝ (Fin n))‖
    · rw [seamMap_of_one_le c d a x hx, seamMap_of_one_le c d a y hy,
        seamLeft_eq_of_one_le c d a x hx, seamLeft_eq_of_one_le c d a y hy] at hxy
      exact seamDir_eq_of_radialMap_eq c x y hx hy (inl_injective c d a hxy)
    · have hy' : ‖(y : EuclideanSpace ℝ (Fin n))‖ < 1 := not_le.mp hy
      rw [seamMap_of_one_le c d a x hx, seamMap_of_lt_one c d a y hy,
        seamLeft_eq_of_one_le c d a x hx, seamRight_eq_of_lt_one c d a y hy'] at hxy
      obtain ⟨z, hz, hz'⟩ := (inl_eq_inr_iff c d a _ _).mp hxy
      have hzx : ((z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
          EuclideanSpace ℝ (Fin n)) =
          ‖(x : EuclideanSpace ℝ (Fin n))‖ •
            ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
              EuclideanSpace ℝ (Fin n)) :=
        c.chart.toPartialEquiv.injOn (coe_sphere_mem_source c z)
          (smul_coe_sphere_mem_source c (seamDir x) hx (by linarith [x.2.2]))
          (congrArg Subtype.val hz)
      have hzy : ((a z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
          EuclideanSpace ℝ (Fin n)) =
          (2 - ‖(y : EuclideanSpace ℝ (Fin n))‖) •
            ((a (seamDir y) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
              EuclideanSpace ℝ (Fin n)) :=
        d.chart.toPartialEquiv.injOn (coe_sphere_mem_source d (a z))
          (smul_coe_sphere_mem_source d (a (seamDir y)) (by linarith [hy'])
            (by have h := norm_nonneg (y : EuclideanSpace ℝ (Fin n)); linarith))
          (congrArg Subtype.val hz')
      have h1 : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 := by
        have hnorm := congrArg (fun w : EuclideanSpace ℝ (Fin n) => ‖w‖) hzx
        rw [norm_coe_sphere] at hnorm
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_coe_sphere,
          mul_one] at hnorm
        exact hnorm.symm
      have h2 : ‖(y : EuclideanSpace ℝ (Fin n))‖ = 1 := by
        have hnorm := congrArg (fun w : EuclideanSpace ℝ (Fin n) => ‖w‖) hzy
        rw [norm_coe_sphere, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith),
          norm_coe_sphere, mul_one] at hnorm
        linarith
      linarith
  · have hx' : ‖(x : EuclideanSpace ℝ (Fin n))‖ < 1 := not_le.mp hx
    by_cases hy : 1 ≤ ‖(y : EuclideanSpace ℝ (Fin n))‖
    · rw [seamMap_of_lt_one c d a x hx, seamMap_of_one_le c d a y hy,
        seamRight_eq_of_lt_one c d a x hx', seamLeft_eq_of_one_le c d a y hy] at hxy
      obtain ⟨z, hz, hz'⟩ := (inl_eq_inr_iff c d a _ _).mp hxy.symm
      have hzy : ((z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
          EuclideanSpace ℝ (Fin n)) =
          ‖(y : EuclideanSpace ℝ (Fin n))‖ •
            ((seamDir y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
              EuclideanSpace ℝ (Fin n)) :=
        c.chart.toPartialEquiv.injOn (coe_sphere_mem_source c z)
          (smul_coe_sphere_mem_source c (seamDir y) hy (by linarith [y.2.2]))
          (congrArg Subtype.val hz)
      have hzx : ((a z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
          EuclideanSpace ℝ (Fin n)) =
          (2 - ‖(x : EuclideanSpace ℝ (Fin n))‖) •
            ((a (seamDir x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
              EuclideanSpace ℝ (Fin n)) :=
        d.chart.toPartialEquiv.injOn (coe_sphere_mem_source d (a z))
          (smul_coe_sphere_mem_source d (a (seamDir x)) (by linarith [hx'])
            (by have h := norm_nonneg (x : EuclideanSpace ℝ (Fin n)); linarith))
          (congrArg Subtype.val hz')
      have h1 : ‖(y : EuclideanSpace ℝ (Fin n))‖ = 1 := by
        have hnorm := congrArg (fun w : EuclideanSpace ℝ (Fin n) => ‖w‖) hzy
        rw [norm_coe_sphere] at hnorm
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_coe_sphere,
          mul_one] at hnorm
        exact hnorm.symm
      have h2 : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 := by
        have hnorm := congrArg (fun w : EuclideanSpace ℝ (Fin n) => ‖w‖) hzx
        rw [norm_coe_sphere, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith),
          norm_coe_sphere, mul_one] at hnorm
        linarith
      linarith
    · have hy' : ‖(y : EuclideanSpace ℝ (Fin n))‖ < 1 := not_le.mp hy
      rw [seamMap_of_lt_one c d a x hx, seamMap_of_lt_one c d a y hy,
        seamRight_eq_of_lt_one c d a x hx', seamRight_eq_of_lt_one c d a y hy'] at hxy
      exact eq_of_radialMap_eq_of_lt_one d a x y hx' hy' (inr_injective c d a hxy)


def outerSeamImage (c : BallChart n I M) (W : Set (Seam n)) : Set c.Punctured :=
  {p | (p : M) ∈ c.chart.toOpenPartialHomeomorph '' (Subtype.val '' W)}

def innerSeamImage (d : BallChart n J N)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (W : Set (Seam n)) :
    Set d.Punctured :=
  {q | (q : N) ∈ d.chart.toOpenPartialHomeomorph ''
    (shellReflect a 2 '' (Subtype.val '' W))}

theorem one_le_norm_of_chart_eq (c : BallChart n I M)
    {x : EuclideanSpace ℝ (Fin n)} {p : c.Punctured}
    (hp : c.chart x = (p : M)) : 1 ≤ ‖x‖ := by
  by_contra h
  exact p.2 ⟨x, by rw [Metric.mem_ball, dist_zero_right]; exact lt_of_not_ge h, hp⟩

theorem isOpen_outerSeamImage (c : BallChart n I M) (W : Set (Seam n)) (hW : IsOpen W) :
    IsOpen (outerSeamImage c W) := by
  have hWz : IsOpen (Subtype.val '' W) := ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).isOpenMap_subtype_val W hW
  have hsub : Subtype.val '' W ⊆ c.chart.toOpenPartialHomeomorph.source := by
    rintro y ⟨x, -, rfl⟩
    exact mem_chart_source_of_norm_le_two c (by linarith [x.2.2])
  have himg : IsOpen (c.chart.toOpenPartialHomeomorph '' (Subtype.val '' W)) :=
    c.chart.toOpenPartialHomeomorph.isOpen_image_of_subset_source hWz hsub
  exact himg.preimage continuous_subtype_val

theorem isOpen_shellReflect_image_seam
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {W : Set (Seam n)} (hW : IsOpen W) :
    IsOpen (shellReflect a 2 '' (Subtype.val '' W)) := by
  have hWz : IsOpen (Subtype.val '' W) := ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).isOpenMap_subtype_val W hW
  have hshell : Subtype.val '' W ⊆ SeamShell n := by
    rintro y ⟨x, -, rfl⟩
    exact x.2
  have hcont : ContinuousOn (shellReflect a.symm 2) (SeamShell n) :=
    (continuousOn_shellReflect a.symm 2).mono (fun x hx => seamShell_subset_shell_two hx)
  have hpre : IsOpen (SeamShell n ∩ (shellReflect a.symm 2) ⁻¹' (Subtype.val '' W)) :=
    hcont.isOpen_inter_preimage ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)) hWz
  have hset : shellReflect a 2 '' (Subtype.val '' W) =
      SeamShell n ∩ (shellReflect a.symm 2) ⁻¹' (Subtype.val '' W) := by
    ext y
    constructor
    · rintro ⟨x, hxW, rfl⟩
      obtain ⟨x', hxW', rfl⟩ := hxW
      have hx : (x' : EuclideanSpace ℝ (Fin n)) ∈ shell (E := EuclideanSpace ℝ (Fin n)) 2 :=
        seamShell_subset_shell_two x'.2
      refine ⟨?_, ?_⟩
      · have hnorm := norm_shellReflect_of_mem a hx
        constructor <;> linarith [x'.2.1, x'.2.2]
      · exact ⟨x', hxW', (shellReflect_symm_shellReflect a hx).symm⟩
    · rintro ⟨hy, ⟨x, hxW, hxy⟩⟩
      refine ⟨(x : EuclideanSpace ℝ (Fin n)), ⟨x, hxW, rfl⟩, ?_⟩
      rw [hxy]
      exact shellReflect_shellReflect_symm a (seamShell_subset_shell_two hy)
  rw [hset]
  exact hpre

theorem isOpen_innerSeamImage (d : BallChart n J N)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (W : Set (Seam n))
    (hW : IsOpen W) : IsOpen (innerSeamImage d a W) := by
  have himg : IsOpen (shellReflect a 2 '' (Subtype.val '' W)) :=
    isOpen_shellReflect_image_seam a hW
  have hsub : shellReflect a 2 '' (Subtype.val '' W) ⊆
      d.chart.toOpenPartialHomeomorph.source := by
    rintro y ⟨z, ⟨x, hxW, rfl⟩, rfl⟩
    have hx : (x : EuclideanSpace ℝ (Fin n)) ∈ shell (E := EuclideanSpace ℝ (Fin n)) 2 :=
      seamShell_subset_shell_two x.2
    refine mem_chart_source_of_norm_le_two d ?_
    rw [norm_shellReflect_of_mem a hx]
    linarith [x.2.1, x.2.2]
  have hchart : IsOpen (d.chart.toOpenPartialHomeomorph ''
      (shellReflect a 2 '' (Subtype.val '' W))) :=
    d.chart.toOpenPartialHomeomorph.isOpen_image_of_subset_source himg hsub
  exact hchart.preimage continuous_subtype_val

theorem radialMap_seamDir_coe (c : BallChart n I M) (x : Seam n)
    (h : 1 ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖) :
    (c.radialMap (seamDir x) ‖(x : EuclideanSpace ℝ (Fin n))‖
      ⟨h, by linarith [x.2.2]⟩ : M) = c.chart (x : EuclideanSpace ℝ (Fin n)) := by
  change c.chart (‖(x : EuclideanSpace ℝ (Fin n))‖ •
    ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n))) = c.chart (x : EuclideanSpace ℝ (Fin n))
  rw [smul_seamDir]

theorem radialMap_a_seamDir_coe (d : BallChart n J N)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (x : Seam n)
    (h : ‖(x : EuclideanSpace ℝ (Fin n))‖ < 1) :
    (d.radialMap (a (seamDir x)) (2 - ‖(x : EuclideanSpace ℝ (Fin n))‖)
      ⟨by linarith, by linarith [x.2.1]⟩ : N) =
      d.chart (shellReflect a 2 (x : EuclideanSpace ℝ (Fin n))) := by
  change d.chart ((2 - ‖(x : EuclideanSpace ℝ (Fin n))‖) •
    ((a (seamDir x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n))) = d.chart (shellReflect a 2 (x : EuclideanSpace ℝ (Fin n)))
  rw [shellReflect_of_ne a 2 (seam_ne_zero x), seamDir_eq_unitVector]

theorem shellReflect_coe_sphere
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    shellReflect a 2 ((z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n)) =
      ((a z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n)) := by
  have hz : ((z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    intro h
    have h1 : ‖((z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n))‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using z.2
    rw [h, norm_zero] at h1
    norm_num at h1
  rw [shellReflect_of_ne a 2 hz]
  rw [show ‖((z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n))‖ = 1 by
    simpa only [Metric.mem_sphere, dist_zero_right] using z.2]
  rw [show unitVector ((z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n)) hz = z from by
    apply Subtype.ext
    rw [unitVector_val]
    rw [show ‖((z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n))‖ = 1 by
      simpa only [Metric.mem_sphere, dist_zero_right] using z.2]
    simp]
  norm_num

theorem seamMap_image_eq (W : Set (Seam n)) :
    seamMap c d a '' W =
      inl c d a '' (outerSeamImage c W) ∪ inr c d a '' (innerSeamImage d a W) := by
  ext y
  constructor
  · rintro ⟨x, hxW, rfl⟩
    by_cases h : 1 ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖
    · refine Or.inl ⟨c.radialMap (seamDir x) ‖(x : EuclideanSpace ℝ (Fin n))‖
        ⟨h, by linarith [x.2.2]⟩, ?_, ?_⟩
      · refine ⟨(x : EuclideanSpace ℝ (Fin n)), ⟨x, hxW, rfl⟩, ?_⟩
        exact (radialMap_seamDir_coe c x h).symm
      · rw [seamMap_of_one_le c d a x h, seamLeft_eq_of_one_le c d a x h]
    · have hlt : ‖(x : EuclideanSpace ℝ (Fin n))‖ < 1 := not_le.mp h
      refine Or.inr ⟨d.radialMap (a (seamDir x)) (2 - ‖(x : EuclideanSpace ℝ (Fin n))‖)
        ⟨by linarith, by linarith [x.2.1]⟩, ?_, ?_⟩
      · refine ⟨shellReflect a 2 (x : EuclideanSpace ℝ (Fin n)),
          ⟨(x : EuclideanSpace ℝ (Fin n)), ⟨x, hxW, rfl⟩, rfl⟩, ?_⟩
        exact (radialMap_a_seamDir_coe d a x hlt).symm
      · rw [seamMap_of_lt_one c d a x h, seamRight_eq_of_lt_one c d a x hlt]
  · rintro (⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩)
    · obtain ⟨z, ⟨x, hxW, hxz⟩, hpz⟩ := hp
      subst hxz
      have h1 : 1 ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖ := one_le_norm_of_chart_eq c hpz
      refine ⟨x, hxW, ?_⟩
      rw [seamMap_of_one_le c d a x h1, seamLeft_eq_of_one_le c d a x h1]
      congr 1
      apply Subtype.ext
      change c.chart (‖(x : EuclideanSpace ℝ (Fin n))‖ •
        ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
          EuclideanSpace ℝ (Fin n))) = (p : M)
      rw [smul_seamDir x]
      exact hpz
    · obtain ⟨z, hzmem, hqz⟩ := hq
      obtain ⟨u, humem, hzu⟩ := hzmem
      obtain ⟨x, hxW, hxu⟩ := humem
      subst hxu
      subst hzu
      have h1 : 1 ≤ ‖shellReflect a 2 (x : EuclideanSpace ℝ (Fin n))‖ :=
        one_le_norm_of_chart_eq d hqz
      have hx : (x : EuclideanSpace ℝ (Fin n)) ∈ shell (E := EuclideanSpace ℝ (Fin n)) 2 := seamShell_subset_shell_two x.2
      have hnorm : ‖shellReflect a 2 (x : EuclideanSpace ℝ (Fin n))‖ =
          2 - ‖(x : EuclideanSpace ℝ (Fin n))‖ := norm_shellReflect_of_mem a hx
      have hxle : ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := by linarith
      have hchart : d.chart (shellReflect a 2 (x : EuclideanSpace ℝ (Fin n))) = (q : N) := hqz
      rcases lt_or_eq_of_le hxle with hlt | heq
      · refine ⟨x, hxW, ?_⟩
        rw [seamMap_of_lt_one c d a x (not_le.mpr hlt),
          seamRight_eq_of_lt_one c d a x hlt]
        congr 1
        apply Subtype.ext
        change d.chart ((2 - ‖(x : EuclideanSpace ℝ (Fin n))‖) •
          ((a (seamDir x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
            EuclideanSpace ℝ (Fin n))) = (q : N)
        rw [seamDir_eq_unitVector, ← shellReflect_of_ne a 2 (seam_ne_zero x)]
        exact hchart
      · refine ⟨x, hxW, ?_⟩
        rw [seamMap_of_one_le c d a x (le_of_eq heq.symm),
          seamLeft_eq_of_one_le c d a x (le_of_eq heq.symm)]
        have hbound : c.radialMap (seamDir x) ‖(x : EuclideanSpace ℝ (Fin n))‖
            ⟨le_of_eq heq.symm, by linarith [x.2.2]⟩ = c.boundaryMap (seamDir x) := by
          apply Subtype.ext
          change c.chart (‖(x : EuclideanSpace ℝ (Fin n))‖ •
            ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
              EuclideanSpace ℝ (Fin n))) = c.chart
            (((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
              EuclideanSpace ℝ (Fin n)))
          rw [heq, one_smul]
        rw [hbound, boundary_eq c d a (seamDir x)]
        congr 1
        apply Subtype.ext
        change d.chart (((a (seamDir x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
          EuclideanSpace ℝ (Fin n))) = (q : N)
        simpa [shellReflect_of_ne a 2 (seam_ne_zero x), heq,
          seamDir_eq_unitVector, show (2 : ℝ) - 1 = 1 by norm_num] using hchart

theorem shellReflect_mem_source (d : BallChart n J N)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (x : Seam n) :
    shellReflect a 2 (x : EuclideanSpace ℝ (Fin n)) ∈ d.chart.source := by
  refine mem_chart_source_of_norm_le_two d ?_
  have hx : (x : EuclideanSpace ℝ (Fin n)) ∈ shell (E := EuclideanSpace ℝ (Fin n)) 2 := seamShell_subset_shell_two x.2
  rw [norm_shellReflect_of_mem a hx]
  linarith [x.2.1, x.2.2]

theorem boundary_compat (W : Set (Seam n))
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    c.boundaryMap z ∈ outerSeamImage c W ↔
      d.boundaryMap (a z) ∈ innerSeamImage d a W := by
  constructor
  · intro hz
    obtain ⟨y, hymem, hzy⟩ := hz
    obtain ⟨x, hxW, hxu⟩ := hymem
    subst hxu
    have hchart : c.chart.toPartialEquiv (x : EuclideanSpace ℝ (Fin n)) =
        c.chart.toPartialEquiv (z : EuclideanSpace ℝ (Fin n)) := hzy
    have hx : (x : EuclideanSpace ℝ (Fin n)) = (z : EuclideanSpace ℝ (Fin n)) :=
      c.chart.toPartialEquiv.injOn
        (mem_chart_source_of_norm_le_two c (by linarith [x.2.2]))
        (coe_sphere_mem_source c z) hchart
    refine ⟨shellReflect a 2 (z : EuclideanSpace ℝ (Fin n)),
      ⟨(z : EuclideanSpace ℝ (Fin n)), ⟨x, hxW, hx⟩, rfl⟩, ?_⟩
    rw [shellReflect_coe_sphere a z]
    simp only [BallChart.boundaryMap_val]
    rfl
  · intro hz
    obtain ⟨z', hz'mem, hqz'⟩ := hz
    obtain ⟨u, humem, hzu⟩ := hz'mem
    obtain ⟨x, hxW, hxu⟩ := humem
    subst hxu
    subst hzu
    have hchart : d.chart.toPartialEquiv (shellReflect a 2 (x : EuclideanSpace ℝ (Fin n))) =
        d.chart.toPartialEquiv ((a z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
          EuclideanSpace ℝ (Fin n)) := hqz'
    have hux : shellReflect a 2 (x : EuclideanSpace ℝ (Fin n)) =
        ((a z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
          EuclideanSpace ℝ (Fin n)) :=
      d.chart.toPartialEquiv.injOn (shellReflect_mem_source d a x)
        (coe_sphere_mem_source d (a z)) hchart
    have heq : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 := by
      have hnorm := congrArg (fun w : EuclideanSpace ℝ (Fin n) => ‖w‖) hux
      have hx : (x : EuclideanSpace ℝ (Fin n)) ∈ shell (E := EuclideanSpace ℝ (Fin n)) 2 := seamShell_subset_shell_two x.2
      rw [norm_shellReflect_of_mem a hx, norm_coe_sphere] at hnorm
      linarith
    have hdir : ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n)) = (z : EuclideanSpace ℝ (Fin n)) := by
      have h1 : ((a (seamDir x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
          EuclideanSpace ℝ (Fin n)) =
          ((a z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
            EuclideanSpace ℝ (Fin n)) := by
        simpa [shellReflect_of_ne a 2 (seam_ne_zero x), heq,
          seamDir_eq_unitVector, show (2 : ℝ) - 1 = 1 by norm_num] using hux
      rw [a.injective (Subtype.ext h1)]
    refine ⟨(x : EuclideanSpace ℝ (Fin n)), ⟨x, hxW, rfl⟩, ?_⟩
    simp only [BallChart.boundaryMap_val]
    rw [← hdir, coe_seamDir_eq x, heq, inv_one, one_smul]
    rfl

theorem seamMap_isOpenMap : IsOpenMap (seamMap c d a) := by
  intro W hW
  rw [seamMap_image_eq c d a W]
  have h := isOpen_adjunction_image_union c.boundaryMap (fun z => d.boundaryMap (a z))
    (isOpen_outerSeamImage c W hW) (isOpen_innerSeamImage d a W hW) (boundary_compat c d a W)
  change IsOpen (adjunctionCell c.boundaryMap (fun z => d.boundaryMap (a z)) ''
      outerSeamImage c W ∪
    adjunctionLower (fun z => d.boundaryMap (a z)) '' innerSeamImage d a W)
  exact h

theorem seamMap_isOpenEmbedding : IsOpenEmbedding (seamMap c d a) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_seamMap c d a)
    (seamMap_injective c d a) (seamMap_isOpenMap c d a)

end ThreeManifold.ConnectedSum.SeamCollar

theorem seamMap_isOpenEmbedding {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
    (c : BallChart n I M) (d : BallChart n J N)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    IsOpenEmbedding (ThreeManifold.ConnectedSum.SeamCollar.seamMap c d a) :=
  ThreeManifold.ConnectedSum.SeamCollar.seamMap_isOpenEmbedding c d a

end DifferentialGeometry.Topology
