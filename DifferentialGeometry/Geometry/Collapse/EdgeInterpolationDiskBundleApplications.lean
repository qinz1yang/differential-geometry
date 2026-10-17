import DifferentialGeometry.Geometry.Collapse.EdgeInterpolationDiskBundle
import DifferentialGeometry.Geometry.Collapse.EdgeInterpolationTransversalityApplications

/-!
# Consumer: the shifted parabola strip is a trivial bundle over `(-1/2, 1/2)`

Model `u₀(p) = (p.1, p.2²)` and source `u(p) = (p.1 + a, p.2² + b)` on the plane, `j = id`,
`|a|, |b| ≤ 1/10`, sublevel value `e = 1`, level range `(-1, 1)`. `edgeInterp_disk_bundle` gives:
the source fibre `{p.1 + a = 0, p.2² + b ≤ 1}` is (smoothly, hence topologically) the model segment
`{p.1 = 0, p.2² ≤ 1}`, and the source strip over `(-1/2, 1/2)` is the product of that fibre with the
interval (`shiftedParabola_disk_bundle`).
-/

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

/-- The differential of the parabola model `(p.1, p.2²)`. -/
theorem hasMFDerivAt_parabolaModel (p : ℝ × ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => (q.1, q.2 * q.2)) p
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
  (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.mul hasFDerivAt_snd)).hasMFDerivAt

theorem mfderiv_parabolaModel_apply (p X : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => (q.1, q.2 * q.2)) p X =
      (X.1, p.2 * X.2 + p.2 * X.2) := by
  rw [(hasMFDerivAt_parabolaModel p).mfderiv]
  rfl

private theorem plane_finrank : Module.finrank ℝ (ℝ × ℝ) = 0 + 1 + Module.finrank ℝ ℝ := by
  simp

/-- **Concrete consumer.** For `|a|, |b| ≤ 1/10` the source segment `{p.1 + a = 0, p.2² + b ≤ 1}` is
homeomorphic to the model segment `{p.1 = 0, p.2² ≤ 1}`, and the source strip
`{-1/2 < p.1 + a < 1/2, p.2² + b ≤ 1}` is the continuous injective image of (fibre) × (interval) over
the identity of the interval. -/
theorem shiftedParabola_disk_bundle {a b : ℝ} (ha : |a| ≤ 1 / 10) (hb : |b| ≤ 1 / 10) :
    Nonempty ({x : ℝ × ℝ // x.1 = 0 ∧ 0 ≤ 1 - x.2 * x.2} ≃ₜ
      {y : ℝ × ℝ // y.1 + a = 0 ∧ 0 ≤ 1 - (y.2 * y.2 + b)}) ∧
    ∃ Θ : {y : ℝ × ℝ // y.1 + a = 0 ∧ 0 ≤ 1 - (y.2 * y.2 + b)} × Ioo (-(1 / 2) : ℝ) (1 / 2) →
        ℝ × ℝ,
      Continuous Θ ∧ Injective Θ ∧ (∀ p, (Θ p).1 + a = p.2) ∧
      ∀ y : ℝ × ℝ, y.1 + a ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) → 0 ≤ 1 - (y.2 * y.2 + b) →
        ∃ p, Θ p = y := by
  have hb2 : b ≤ 1 / 10 := (abs_le.mp hb).2
  have ha2 : a ≤ 1 / 10 := (abs_le.mp ha).2
  have h1b : 0 < 1 - b := by linarith
  have hs : 0 < Real.sqrt (1 - b) := Real.sqrt_pos.2 h1b
  have hsne : Real.sqrt (1 - b) ≠ 0 := ne_of_gt hs
  have hss : Real.sqrt (1 - b) * Real.sqrt (1 - b) = 1 - b :=
    Real.mul_self_sqrt (le_of_lt h1b)
  have hmem1 : ∀ x : {p : ℝ × ℝ // p.1 = 0 ∧ 0 ≤ 1 - p.2 * p.2},
      (-a) + a = 0 ∧
        0 ≤ 1 - (Real.sqrt (1 - b) * (x : ℝ × ℝ).2 *
          (Real.sqrt (1 - b) * (x : ℝ × ℝ).2) + b) := by
    intro x
    constructor
    · ring
    · nlinarith [x.2.2, hss, h1b]
  have hmem2 : ∀ y : {q : ℝ × ℝ // q.1 + a = 0 ∧ 0 ≤ 1 - (q.2 * q.2 + b)},
      (0 : ℝ) = 0 ∧ 0 ≤ 1 - ((y : ℝ × ℝ).2 / Real.sqrt (1 - b) *
        ((y : ℝ × ℝ).2 / Real.sqrt (1 - b))) := by
    intro y
    constructor
    · rfl
    · have hy : (y : ℝ × ℝ).2 * (y : ℝ × ℝ).2 ≤ Real.sqrt (1 - b) * Real.sqrt (1 - b) := by
        nlinarith [y.2.2, hss]
      field_simp
      linarith
  have hcont1 : Continuous fun x : {p : ℝ × ℝ // p.1 = 0 ∧ 0 ≤ 1 - p.2 * p.2} =>
      (-a, Real.sqrt (1 - b) * (x : ℝ × ℝ).2) :=
    continuous_const.prodMk (continuous_const.mul (continuous_snd.comp continuous_subtype_val))
  have hcont2 : Continuous fun y : {q : ℝ × ℝ // q.1 + a = 0 ∧ 0 ≤ 1 - (q.2 * q.2 + b)} =>
      ((0 : ℝ), (y : ℝ × ℝ).2 / Real.sqrt (1 - b)) :=
    continuous_const.prodMk
      ((continuous_snd.comp continuous_subtype_val).div_const (Real.sqrt (1 - b)))
  have hhomeo : {p : ℝ × ℝ // p.1 = 0 ∧ 0 ≤ 1 - p.2 * p.2} ≃ₜ
      {q : ℝ × ℝ // q.1 + a = 0 ∧ 0 ≤ 1 - (q.2 * q.2 + b)} :=
    { toFun := fun x => ⟨(-a, Real.sqrt (1 - b) * (x : ℝ × ℝ).2), hmem1 x⟩
      invFun := fun y => ⟨(0, (y : ℝ × ℝ).2 / Real.sqrt (1 - b)), hmem2 y⟩
      left_inv := by
        intro x
        apply Subtype.ext
        apply Prod.ext
        · exact x.2.1.symm
        · field_simp
      right_inv := by
        intro y
        apply Subtype.ext
        apply Prod.ext
        · linarith [y.2.1]
        · field_simp
      continuous_toFun := hcont1.subtype_mk hmem1
      continuous_invFun := hcont2.subtype_mk hmem2 }
  refine ⟨⟨hhomeo⟩, fun p => ((p.1 : ℝ × ℝ).1 + (p.2 : ℝ), (p.1 : ℝ × ℝ).2), ?_, ?_, ?_, ?_⟩
  · exact ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).add
      (continuous_subtype_val.comp continuous_snd)).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
  · rintro ⟨⟨f, hf⟩, t⟩ ⟨⟨g, hg⟩, u⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have h1' : (f : ℝ × ℝ).1 + (t : ℝ) = (g : ℝ × ℝ).1 + (u : ℝ) := by simpa using h1
    have h2' : (f : ℝ × ℝ).2 = (g : ℝ × ℝ).2 := by simpa using h2
    have hfg : (f : ℝ × ℝ).1 = (g : ℝ × ℝ).1 := by linarith [hf.1, hg.1]
    have htu : (t : ℝ) = (u : ℝ) := by linarith [h1', hfg]
    exact Prod.ext (Subtype.ext (Prod.ext hfg h2')) (Subtype.ext htu)
  · intro p
    linarith [p.1.2.1]
  · rintro y hy hB
    refine ⟨(⟨(-a, (y : ℝ × ℝ).2), ⟨?_, hB⟩⟩, ⟨(y : ℝ × ℝ).1 + a, hy⟩), ?_⟩
    · change (-a) + a = 0
      ring
    · apply Prod.ext
      · ring
      · rfl

end DifferentialGeometry.Geometry.Collapse
