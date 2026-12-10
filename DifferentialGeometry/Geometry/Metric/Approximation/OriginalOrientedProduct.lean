module

public import DifferentialGeometry.Geometry.Comparison.OppositeAngleExcess
public import DifferentialGeometry.Geometry.Metric.Approximation.CalibratedOrthogonalCoordinates
public import DifferentialGeometry.Geometry.Metric.Approximation.ComparisonLimit
public import DifferentialGeometry.Geometry.Metric.Approximation.GrowingRegionGeometry
public import DifferentialGeometry.Geometry.Metric.Approximation.PointedConvergence
public import DifferentialGeometry.Geometry.Metric.Approximation.PrefixLineLimit
public import DifferentialGeometry.Geometry.Metric.Approximation.RadialPrefixOrthogonality
public import DifferentialGeometry.Topology.MetricSpace.BoundaryRadialSegment
public import DifferentialGeometry.Topology.MetricSpace.OppositePrefixes
public import DifferentialGeometry.Topology.MetricSpace.SignedPrefix

public section

open Set Filter Metric
open scoped Topology

namespace DifferentialGeometry.Geometry.Metric.Approximation

section
variable {A : ℕ → Type*} [∀ i, MetricSpace (A i)]
variable {Y ι : Type*} [MetricSpace Y] [ProperSpace Y] [Finite ι]
variable {o : ∀ i, A i} {p : Y} {L : ℕ → ι → ℝ} {R ε : ℕ → ℝ}

theorem exists_calibrated_lines_of_opposite_radial_isometries
    (f : ∀ i, PointedBallApprox (o i) p (R i) (ε i))
    (hR : Tendsto R atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (aPlus aMinus : ∀ i, ι → A i)
    (hLpos : ∀ i j, 0 < L i j) (hL : ∀ j, Tendsto (fun i => L i j) atTop atTop)
    (qPlus qMinus : ∀ i j, Icc (0 : ℝ) (L i j) → A i)
    (hpIso : ∀ i j, Isometry (qPlus i j)) (hmIso : ∀ i j, Isometry (qMinus i j))
    (hp0 : ∀ i j, qPlus i j ⟨0, ⟨le_rfl, (hLpos i j).le⟩⟩ = o i)
    (hm0 : ∀ i j, qMinus i j ⟨0, ⟨le_rfl, (hLpos i j).le⟩⟩ = o i)
    (hpEnd : ∀ i j, qPlus i j ⟨L i j, ⟨(hLpos i j).le, le_rfl⟩⟩ = aPlus i j)
    (hmEnd : ∀ i j, qMinus i j ⟨L i j, ⟨(hLpos i j).le, le_rfl⟩⟩ = aMinus i j)
    (hE : ∀ j, Tendsto (fun i => 2 * L i j - dist (aPlus i j) (aMinus i j)) atTop (𝓝 0)) :
    ∃ Q : ∀ i j, Icc (-(L i j)) (L i j) → A i,
      (∀ i j, LipschitzWith 1 (Q i j)) ∧
      (∀ i j, Q i j ⟨0, ⟨by linarith [hLpos i j], (hLpos i j).le⟩⟩ = o i) ∧
      (∀ i j, ∀ t : Icc (0 : ℝ) (L i j),
        Q i j ⟨t.val, ⟨by linarith [t.property.1, hLpos i j], t.property.2⟩⟩ = qPlus i j t ∧
        Q i j ⟨-t.val, ⟨by linarith [t.property.2], by linarith [t.property.1, hLpos i j]⟩⟩ = qMinus i j t) ∧
      (∀ i j, ∀ t : Icc (0 : ℝ) (L i j),
        t.val ≤ L i j - dist (Q i j ⟨t.val, ⟨by linarith [t.property.1, hLpos i j], t.property.2⟩⟩) (aPlus i j) ∧
        L i j - dist (Q i j ⟨t.val, ⟨by linarith [t.property.1, hLpos i j], t.property.2⟩⟩) (aPlus i j) ≤ t.val ∧
        -t.val ≤ L i j - dist (Q i j ⟨-t.val, ⟨by linarith [t.property.2], by linarith [t.property.1, hLpos i j]⟩⟩) (aPlus i j) ∧
        L i j - dist (Q i j ⟨-t.val, ⟨by linarith [t.property.2], by linarith [t.property.1, hLpos i j]⟩⟩) (aPlus i j) ≤
          -t.val + (2 * L i j - dist (aPlus i j) (aMinus i j))) ∧
      ∃ (γ : ι → ℝ → Y) (φ : ℕ → ℕ),
        (∀ j, Isometry (γ j)) ∧ (∀ j, γ j 0 = p) ∧ StrictMono φ ∧
        ∀ S ζ : ℝ, 0 < ζ → ∀ᶠ i in atTop,
          S ≤ R (φ i) ∧ ∀ j, S ≤ L (φ i) j ∧
          ∀ t : Icc (-(L (φ i) j)) (L (φ i) j), |t.val| ≤ S →
            ∀ ht : dist (Q (φ i) j t) (o (φ i)) ≤ R (φ i),
              dist ((f (φ i)).toFun ⟨Q (φ i) j t, ht⟩) (γ j t.val) < ζ := by
  classical
  have hpRad (i : ℕ) (j : ι) (t : Icc (0 : ℝ) (L i j)) :
      dist (o i) (qPlus i j t) = t.val := by
    rw [← hp0 i j, (hpIso i j).dist_eq, Subtype.dist_eq, Real.dist_eq,
      zero_sub, abs_neg, abs_of_nonneg t.property.1]
  have hmRad (i : ℕ) (j : ι) (t : Icc (0 : ℝ) (L i j)) :
      dist (o i) (qMinus i j t) = t.val := by
    rw [← hm0 i j, (hmIso i j).dist_eq, Subtype.dist_eq, Real.dist_eq,
      zero_sub, abs_neg, abs_of_nonneg t.property.1]
  have hpTail (i : ℕ) (j : ι) (t : Icc (0 : ℝ) (L i j)) :
      dist (qPlus i j t) (aPlus i j) = L i j - t.val := by
    rw [← hpEnd i j, (hpIso i j).dist_eq, Subtype.dist_eq, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr t.property.2)]
    ring
  have hmTail (i : ℕ) (j : ι) (t : Icc (0 : ℝ) (L i j)) :
      dist (qMinus i j t) (aMinus i j) = L i j - t.val := by
    rw [← hmEnd i j, (hmIso i j).dist_eq, Subtype.dist_eq, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr t.property.2)]
    ring
  have hp (i : ℕ) (j : ι) : dist (o i) (aPlus i j) = L i j := by
    rw [← hpEnd i j]
    exact hpRad i j _
  have hm (i : ℕ) (j : ι) : dist (o i) (aMinus i j) = L i j := by
    rw [← hmEnd i j]
    exact hmRad i j _
  have hEnonneg (i : ℕ) (j : ι) : 0 ≤ 2 * L i j - dist (aPlus i j) (aMinus i j) := by
    have hh := dist_triangle (aPlus i j) (o i) (aMinus i j)
    rw [dist_comm (aPlus i j) (o i), hp i j, hm i j] at hh
    linarith
  have hcal (i : ℕ) (j : ι) := opposite_prefix_distance_calibration (η := 0)
    (hp i j) (qPlus i j) (qMinus i j)
    (fun t => (hpRad i j t).le) (fun t => (hmRad i j t).le)
    (fun t => by rw [hpTail i j t]; simp only [add_zero, le_refl])
    (fun t => by rw [hmTail i j t]; simp only [add_zero, le_refl])
  have hpDist (i : ℕ) (j : ι) (s t : Icc (0 : ℝ) (L i j)) (hst : s ≤ t) :
      t.val - s.val - 0 ≤ dist (qPlus i j s) (qPlus i j t) := by
    rw [(hpIso i j).dist_eq, Subtype.dist_eq, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr (show s.val ≤ t.val from hst))]
    linarith
  have hmDist (i : ℕ) (j : ι) (s t : Icc (0 : ℝ) (L i j)) (hst : s ≤ t) :
      t.val - s.val - 0 ≤ dist (qMinus i j s) (qMinus i j t) := by
    rw [(hmIso i j).dist_eq, Subtype.dist_eq, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr (show s.val ≤ t.val from hst))]
    linarith
  choose Q hQLip hQbase hAlign hLower _ using fun i j =>
    exists_signed_prefix_of_opposite_prefixes (hLpos i j).le (hEnonneg i j) (le_refl (0 : ℝ))
      (qPlus i j) (qMinus i j) (hpIso i j).lipschitzWith (hmIso i j).lipschitzWith
      (hp0 i j) (hm0 i j) (hpDist i j) (hmDist i j) (fun t u => ((hcal i j).1 t u).1)
  have hLower' (i : ℕ) (j : ι) (s t : Icc (-(L i j)) (L i j)) :
      |s.val - t.val| - (2 * L i j - dist (aPlus i j) (aMinus i j)) ≤ dist (Q i j s) (Q i j t) := by
    simpa only [mul_zero, sub_zero] using hLower i j s t
  obtain ⟨γ, φ, hγ, hγ0, hφ, hconv⟩ := exists_isometric_lines_of_signed_prefixes
    f hR hε (fun i j => (hLpos i j).le) hL hE Q hQLip hQbase hLower'
  refine ⟨Q, hQLip, hQbase, hAlign, ?_, γ, φ, hγ, hγ0, hφ, hconv⟩
  intro i j t
  rw [(hAlign i j t).1, (hAlign i j t).2]
  simpa only [sub_zero, add_zero] using (hcal i j).2 t
end

section
variable {A : ℕ → Type*} [∀ i, MetricSpace (A i)]
variable {Y ι : Type*} [MetricSpace Y] [ProperSpace Y] [Finite ι]
variable {o : ∀ i, A i} {p : Y} {L : ℕ → ι → ℝ}

theorem PointedGHConverges.exists_calibrated_lines_of_opposite_radial_isometries
    (h : PointedGHConverges o p)
    (aPlus aMinus : ∀ i, ι → A i)
    (hLpos : ∀ i j, 0 < L i j) (hL : ∀ j, Tendsto (fun i => L i j) atTop atTop)
    (qPlus qMinus : ∀ i j, Icc (0 : ℝ) (L i j) → A i)
    (hpIso : ∀ i j, Isometry (qPlus i j)) (hmIso : ∀ i j, Isometry (qMinus i j))
    (hp0 : ∀ i j, qPlus i j ⟨0, ⟨le_rfl, (hLpos i j).le⟩⟩ = o i)
    (hm0 : ∀ i j, qMinus i j ⟨0, ⟨le_rfl, (hLpos i j).le⟩⟩ = o i)
    (hpEnd : ∀ i j, qPlus i j ⟨L i j, ⟨(hLpos i j).le, le_rfl⟩⟩ = aPlus i j)
    (hmEnd : ∀ i j, qMinus i j ⟨L i j, ⟨(hLpos i j).le, le_rfl⟩⟩ = aMinus i j)
    (hE : ∀ j, Tendsto (fun i => 2 * L i j - dist (aPlus i j) (aMinus i j)) atTop (𝓝 0)) :
    ∃ (ψ : ℕ → ℕ) (R ε : ℕ → ℝ), StrictMono ψ ∧
      PointedGHConverges (fun i => o (ψ i)) p ∧ Tendsto R atTop atTop ∧ Tendsto ε atTop (𝓝 0) ∧
      ∃ f : ∀ i, PointedBallApprox (o (ψ i)) p (R i) (ε i),
      ∃ Q : ∀ i j, Icc (-(L (ψ i) j)) (L (ψ i) j) → A (ψ i),
      (∀ i j, LipschitzWith 1 (Q i j)) ∧
      (∀ i j, Q i j ⟨0, ⟨by linarith [hLpos (ψ i) j], (hLpos (ψ i) j).le⟩⟩ = o (ψ i)) ∧
      (∀ i j, ∀ t : Icc (0 : ℝ) (L (ψ i) j),
        Q i j ⟨t.val, ⟨by linarith [t.property.1, hLpos (ψ i) j], t.property.2⟩⟩ = qPlus (ψ i) j t ∧
        Q i j ⟨-t.val, ⟨by linarith [t.property.2], by linarith [t.property.1, hLpos (ψ i) j]⟩⟩ = qMinus (ψ i) j t) ∧
      (∀ i j, ∀ t : Icc (0 : ℝ) (L (ψ i) j),
        t.val ≤ L (ψ i) j - dist (Q i j ⟨t.val, ⟨by linarith [t.property.1, hLpos (ψ i) j], t.property.2⟩⟩) (aPlus (ψ i) j) ∧
        L (ψ i) j - dist (Q i j ⟨t.val, ⟨by linarith [t.property.1, hLpos (ψ i) j], t.property.2⟩⟩) (aPlus (ψ i) j) ≤ t.val ∧
        -t.val ≤ L (ψ i) j - dist (Q i j ⟨-t.val, ⟨by linarith [t.property.2], by linarith [t.property.1, hLpos (ψ i) j]⟩⟩) (aPlus (ψ i) j) ∧
        L (ψ i) j - dist (Q i j ⟨-t.val, ⟨by linarith [t.property.2], by linarith [t.property.1, hLpos (ψ i) j]⟩⟩) (aPlus (ψ i) j) ≤
          -t.val + (2 * L (ψ i) j - dist (aPlus (ψ i) j) (aMinus (ψ i) j))) ∧
      ∃ γ : ι → ℝ → Y,
        (∀ j, Isometry (γ j)) ∧ (∀ j, γ j 0 = p) ∧
        ∀ S ζ : ℝ, 0 < ζ → ∀ᶠ i in atTop,
          S ≤ R i ∧ ∀ j, S ≤ L (ψ i) j ∧
          ∀ t : Icc (-(L (ψ i) j)) (L (ψ i) j), |t.val| ≤ S →
            ∀ ht : dist (Q i j t) (o (ψ i)) ≤ R i,
              dist ((f i).toFun ⟨Q i j t, ht⟩) (γ j t.val) < ζ := by
  classical
  let r : ℕ → ℝ := fun i => (i : ℝ) + 1
  let e : ℕ → ℝ := fun i => (1 / ((i : ℝ) + 1)) / 100
  have hr : Tendsto r atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hepos (i : ℕ) : 0 < e i := by dsimp [e]; positivity
  have her (i : ℕ) : e i < r i := by
    have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    have hh : 1 / ((i : ℝ) + 1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    dsimp [e, r]
    linarith
  have hezero : Tendsto e atTop (𝓝 0) := by
    simpa only [zero_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 100
  obtain ⟨β, hβ, hf⟩ := extraction_forall_of_eventually
    (fun i => h.eventually_approx (hepos i) (her i))
  let f (i : ℕ) : PointedBallApprox (o (β i)) p (r i) (e i) := Classical.choice (hf i)
  obtain ⟨Q, hQLip, hQbase, hQalign, hQcal, γ, φ, hγ, hγ0, hφ, hcontrol⟩ :=
    DifferentialGeometry.Geometry.Metric.Approximation.exists_calibrated_lines_of_opposite_radial_isometries f hr hezero
      (fun i => aPlus (β i)) (fun i => aMinus (β i)) (fun i j => hLpos (β i) j)
      (fun j => (hL j).comp hβ.tendsto_atTop)
      (fun i j => qPlus (β i) j) (fun i j => qMinus (β i) j)
      (fun i j => hpIso (β i) j) (fun i j => hmIso (β i) j)
      (fun i j => hp0 (β i) j) (fun i j => hm0 (β i) j)
      (fun i j => hpEnd (β i) j) (fun i j => hmEnd (β i) j)
      (fun j => (hE j).comp hβ.tendsto_atTop)
  let ψ : ℕ → ℕ := fun i => β (φ i)
  have hψ : StrictMono ψ := hβ.comp hφ
  refine ⟨ψ, (fun i => r (φ i)), (fun i => e (φ i)), hψ, h.subsequence hψ,
    hr.comp hφ.tendsto_atTop, hezero.comp hφ.tendsto_atTop, (fun i => f (φ i)),
    (fun i => Q (φ i)), (fun i j => hQLip (φ i) j), (fun i j => hQbase (φ i) j),
    (fun i j => hQalign (φ i) j), (fun i j => hQcal (φ i) j), γ, hγ, hγ0, ?_⟩
  exact hcontrol
end

section

variable {A : ℕ → Type*} [∀ i, MetricSpace (A i)] [∀ i, CompleteSpace (A i)]
variable {Y ι : Type*} [MetricSpace Y] [ProperSpace Y] [Finite ι]
variable {o : ∀ i, A i} {p : Y} {σ : ℕ → ℝ}

theorem PointedGHConverges.exists_orthogonal_calibrated_lines_of_reciprocal_local_geometry
    (h : PointedGHConverges o p) {n : ℕ}
    (hcurves : ∀ i, ∀ a b : A i, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → A i, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + η))
    (hdim : ∀ i, dimH (ball (o i) ((σ i)⁻¹)) ≤ n)
    (hlocal : ∀ i, ∀ z ∈ ball (o i) ((σ i)⁻¹),
      ∃ Ω : Set (A i), IsOpen Ω ∧ Comparison.fourPointComparison (σ i) Ω ∧ z ∈ Ω)
    (aPlus aMinus : ∀ i, ι → A i)
    (hσpos : ∀ i, 0 < σ i) (hσ : Tendsto σ atTop (𝓝 0))
    (hp : ∀ i j, dist (o i) (aPlus i j) = (σ i)⁻¹)
    (hm : ∀ i j, dist (o i) (aMinus i j) = (σ i)⁻¹)
    (hopposite : ∀ j, ∀ᶠ i in atTop, Real.pi - σ i ≤ Comparison.comparisonAngleNegCurvature (σ i)
      (dist (o i) (aPlus i j)) (dist (o i) (aMinus i j)) (dist (aPlus i j) (aMinus i j)))
    (hcrossPlus : ∀ j k, j ≠ k → ∀ᶠ i in atTop,
      Real.pi / 2 - σ i ≤ Comparison.comparisonAngleNegCurvature (σ i) ((σ i)⁻¹) ((σ i)⁻¹)
        (dist (aPlus i j) (aPlus i k)))
    (hcrossMinus : ∀ j k, j ≠ k → ∀ᶠ i in atTop,
      Real.pi / 2 - σ i ≤ Comparison.comparisonAngleNegCurvature (σ i) ((σ i)⁻¹) ((σ i)⁻¹)
        (dist (aPlus i j) (aMinus i k))) :
    Comparison.fourPointComparison 0 (univ : Set Y) ∧
    (∀ a b : Y, ∃ c : Icc (0 : ℝ) 1 → Y,
      Continuous c ∧ c ⟨0, by norm_num⟩ = a ∧ c ⟨1, by norm_num⟩ = b ∧
        ∀ s t, dist (c s) (c t) = dist a b * dist s t) ∧
    (∀ j, Tendsto (fun i => 2 * (σ i)⁻¹ - dist (aPlus i j) (aMinus i j)) atTop (𝓝 0)) ∧
    ∃ qPlus qMinus : ∀ i, ι → Icc (0 : ℝ) ((σ i)⁻¹) → A i,
      (∀ i j, Isometry (qPlus i j)) ∧ (∀ i j, Isometry (qMinus i j)) ∧
      (∀ i j, qPlus i j ⟨0, ⟨le_rfl, (inv_pos.mpr (hσpos i)).le⟩⟩ = o i) ∧
      (∀ i j, qMinus i j ⟨0, ⟨le_rfl, (inv_pos.mpr (hσpos i)).le⟩⟩ = o i) ∧
      (∀ i j, qPlus i j ⟨(σ i)⁻¹, ⟨(inv_pos.mpr (hσpos i)).le, le_rfl⟩⟩ = aPlus i j) ∧
      (∀ i j, qMinus i j ⟨(σ i)⁻¹, ⟨(inv_pos.mpr (hσpos i)).le, le_rfl⟩⟩ = aMinus i j) ∧
    ∃ (ψ : ℕ → ℕ) (R ε : ℕ → ℝ), StrictMono ψ ∧
      PointedGHConverges (fun i => o (ψ i)) p ∧ Tendsto R atTop atTop ∧ Tendsto ε atTop (𝓝 0) ∧
      ∃ f : ∀ i, PointedBallApprox (o (ψ i)) p (R i) (ε i),
      ∃ Q : ∀ i, ι → Icc (-((σ (ψ i))⁻¹)) ((σ (ψ i))⁻¹) → A (ψ i),
      (∀ i j, LipschitzWith 1 (Q i j)) ∧
      (∀ i j, Q i j ⟨0, ⟨by linarith [inv_pos.mpr (hσpos (ψ i))],
        (inv_pos.mpr (hσpos (ψ i))).le⟩⟩ = o (ψ i)) ∧
      (∀ i j, ∀ t : Icc (0 : ℝ) ((σ (ψ i))⁻¹),
        Q i j ⟨t.val, ⟨by linarith [t.property.1, inv_pos.mpr (hσpos (ψ i))], t.property.2⟩⟩ = qPlus (ψ i) j t ∧
        Q i j ⟨-t.val, ⟨by linarith [t.property.2],
          by linarith [t.property.1, inv_pos.mpr (hσpos (ψ i))]⟩⟩ = qMinus (ψ i) j t) ∧
      (∀ i j, ∀ t : Icc (0 : ℝ) ((σ (ψ i))⁻¹),
        t.val ≤ (σ (ψ i))⁻¹ - dist
          (Q i j ⟨t.val, ⟨by linarith [t.property.1, inv_pos.mpr (hσpos (ψ i))], t.property.2⟩⟩) (aPlus (ψ i) j) ∧
        (σ (ψ i))⁻¹ - dist
          (Q i j ⟨t.val, ⟨by linarith [t.property.1, inv_pos.mpr (hσpos (ψ i))], t.property.2⟩⟩) (aPlus (ψ i) j) ≤ t.val ∧
        -t.val ≤ (σ (ψ i))⁻¹ - dist
          (Q i j ⟨-t.val, ⟨by linarith [t.property.2],
            by linarith [t.property.1, inv_pos.mpr (hσpos (ψ i))]⟩⟩) (aPlus (ψ i) j) ∧
        (σ (ψ i))⁻¹ - dist
          (Q i j ⟨-t.val, ⟨by linarith [t.property.2],
            by linarith [t.property.1, inv_pos.mpr (hσpos (ψ i))]⟩⟩) (aPlus (ψ i) j) ≤
          -t.val + (2 * (σ (ψ i))⁻¹ - dist (aPlus (ψ i) j) (aMinus (ψ i) j))) ∧
      ∃ γ : ι → ℝ → Y,
        (∀ j, Isometry (γ j)) ∧ (∀ j, γ j 0 = p) ∧
        (∀ S ζ : ℝ, 0 < ζ → ∀ᶠ i in atTop,
          S ≤ R i ∧ ∀ j, S ≤ (σ (ψ i))⁻¹ ∧
          ∀ t : Icc (-((σ (ψ i))⁻¹)) ((σ (ψ i))⁻¹), |t.val| ≤ S →
            ∀ ht : dist (Q i j t) (o (ψ i)) ≤ R i,
              dist ((f i).toFun ⟨Q i j t, ht⟩) (γ j t.val) < ζ) ∧
        ∀ j k, j ≠ k → Comparison.germComparisonAngle 0 (γ j) (γ k) = Real.pi / 2 := by
  classical
  have hwithin : Tendsto σ atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hσ, Eventually.of_forall hσpos⟩
  have hL : Tendsto (fun i => (σ i)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp hwithin
  have hs : Comparison.fourPointComparison 0 (univ : Set Y) :=
    h.fourPointComparison_zero_of_eventual_comparison (fun i => (hσpos i).le) hσ
      (fun S hS => eventual_fourPointComparison_of_growing_local_geometry o hcurves
        (fun i => (hσpos i).le) hL hdim hlocal hS)
  have hE (j : ι) : Tendsto
      (fun i => 2 * (σ i)⁻¹ - dist (aPlus i j) (aMinus i j)) atTop (𝓝 0) :=
    Comparison.tendsto_opposite_endpoint_excess_zero hσpos hσ (fun i => inv_pos.mpr (hσpos i))
      (fun i => hp i j) (fun i => hm i j) (hopposite j)
  have hsegment (i : ℕ) (a : A i) (ha : dist (o i) a = (σ i)⁻¹) :
      ∃ q : Icc (0 : ℝ) ((σ i)⁻¹) → A i, Isometry q ∧
        q ⟨0, ⟨le_rfl, (inv_pos.mpr (hσpos i)).le⟩⟩ = o i ∧
        q ⟨(σ i)⁻¹, ⟨(inv_pos.mpr (hσpos i)).le, le_rfl⟩⟩ = a := by
    let : LocallyCompactSpace (ball (o i) ((σ i)⁻¹)) :=
      Comparison.locallyCompactSpace_of_nonnegative_parameter_local_comparison_and_dimH
        (hcurves i) (hσpos i).le isOpen_ball (hdim i) (hlocal i)
    exact exists_isometric_segment_to_boundary_of_locallyCompact_ball
      (hcurves i) (o i) (inv_pos.mpr (hσpos i)) ha
  choose qPlus hqPlus hqPlus0 hqPlusEnd using fun i j => hsegment i (aPlus i j) (hp i j)
  choose qMinus hqMinus hqMinus0 hqMinusEnd using fun i j => hsegment i (aMinus i j) (hm i j)
  obtain ⟨ψ, R, ε, hψ, hsub, hR, hε, f, Q, hLip, hbase, halign, hcal, γ, hγ, hγ0, hconv⟩ :=
    h.exists_calibrated_lines_of_opposite_radial_isometries aPlus aMinus
      (L := fun i (_ : ι) => (σ i)⁻¹) (fun i _ => inv_pos.mpr (hσpos i)) (fun _ => hL)
      qPlus qMinus hqPlus hqMinus hqPlus0 hqMinus0 hqPlusEnd hqMinusEnd hE
  refine ⟨hs, h.exists_metric_segment_of_source_curves hcurves, hE,
    qPlus, qMinus, hqPlus, hqMinus, hqPlus0, hqMinus0, hqPlusEnd, hqMinusEnd,
    ψ, R, ε, hψ, hsub, hR, hε, f, Q, hLip, hbase, halign, hcal,
    γ, hγ, hγ0, hconv, ?_⟩
  exact germComparisonAngle_eq_pi_div_two_of_converging_radial_prefixes hs
    (fun i => hcurves (ψ i)) (fun i => hdim (ψ i)) (fun i => hlocal (ψ i))
    (fun i => hσpos (ψ i)) (hσ.comp hψ.tendsto_atTop)
    (fun i => aPlus (ψ i)) (fun i => aMinus (ψ i))
    (fun i => qPlus (ψ i)) (fun i => qMinus (ψ i))
    (fun i => hqPlus (ψ i)) (fun i => hqMinus (ψ i))
    (fun i => hqPlus0 (ψ i)) (fun i => hqMinus0 (ψ i))
    (fun i => hqPlusEnd (ψ i)) (fun i => hqMinusEnd (ψ i))
    (fun j k hjk => hψ.tendsto_atTop.eventually (hcrossPlus j k hjk))
    (fun j k hjk => hψ.tendsto_atTop.eventually (hcrossMinus j k hjk))
    Q hLip hbase (fun i j t => (halign i j t).1) (fun i j t => (halign i j t).2)
    f hε γ hγ hγ0 hconv
end

universe u v

section

variable {A : ℕ → Type v} [∀ i, MetricSpace (A i)] [∀ i, CompleteSpace (A i)]
variable {Y : Type u} [MetricSpace Y] [ProperSpace Y] {k : ℕ}
variable {o : ∀ i, A i} {p : Y} {σ : ℕ → ℝ}

theorem PointedGHConverges.exists_oriented_product_of_reciprocal_local_geometry
    (h : PointedGHConverges o p) {n : ℕ}
    (hcurves : ∀ i, ∀ a b : A i, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → A i, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + η))
    (hdim : ∀ i, dimH (ball (o i) ((σ i)⁻¹)) ≤ n)
    (hlocal : ∀ i, ∀ z ∈ ball (o i) ((σ i)⁻¹),
      ∃ Ω : Set (A i), IsOpen Ω ∧ Comparison.fourPointComparison (σ i) Ω ∧ z ∈ Ω)
    (aPlus aMinus : ∀ i, Fin k → A i)
    (hσpos : ∀ i, 0 < σ i) (hσ : Tendsto σ atTop (𝓝 0))
    (hp : ∀ i j, dist (o i) (aPlus i j) = (σ i)⁻¹)
    (hm : ∀ i j, dist (o i) (aMinus i j) = (σ i)⁻¹)
    (hopposite : ∀ j, ∀ᶠ i in atTop, Real.pi - σ i ≤ Comparison.comparisonAngleNegCurvature (σ i)
      (dist (o i) (aPlus i j)) (dist (o i) (aMinus i j)) (dist (aPlus i j) (aMinus i j)))
    (hcrossPlus : ∀ j k, j ≠ k → ∀ᶠ i in atTop,
      Real.pi / 2 - σ i ≤ Comparison.comparisonAngleNegCurvature (σ i) ((σ i)⁻¹) ((σ i)⁻¹)
        (dist (aPlus i j) (aPlus i k)))
    (hcrossMinus : ∀ j k, j ≠ k → ∀ᶠ i in atTop,
      Real.pi / 2 - σ i ≤ Comparison.comparisonAngleNegCurvature (σ i) ((σ i)⁻¹) ((σ i)⁻¹)
        (dist (aPlus i j) (aMinus i k))) :
    Comparison.fourPointComparison 0 (univ : Set Y) ∧
    (∀ a b : Y, ∃ c : Icc (0 : ℝ) 1 → Y,
      Continuous c ∧ c ⟨0, by norm_num⟩ = a ∧ c ⟨1, by norm_num⟩ = b ∧
        ∀ s t, dist (c s) (c t) = dist a b * dist s t) ∧
    (∀ j, Tendsto (fun i => 2 * (σ i)⁻¹ - dist (aPlus i j) (aMinus i j)) atTop (𝓝 0)) ∧
    ∃ qPlus qMinus : ∀ i, Fin k → Icc (0 : ℝ) ((σ i)⁻¹) → A i,
      (∀ i j, Isometry (qPlus i j)) ∧ (∀ i j, Isometry (qMinus i j)) ∧
      (∀ i j, qPlus i j ⟨0, ⟨le_rfl, (inv_pos.mpr (hσpos i)).le⟩⟩ = o i) ∧
      (∀ i j, qMinus i j ⟨0, ⟨le_rfl, (inv_pos.mpr (hσpos i)).le⟩⟩ = o i) ∧
      (∀ i j, qPlus i j ⟨(σ i)⁻¹, ⟨(inv_pos.mpr (hσpos i)).le, le_rfl⟩⟩ = aPlus i j) ∧
      (∀ i j, qMinus i j ⟨(σ i)⁻¹, ⟨(inv_pos.mpr (hσpos i)).le, le_rfl⟩⟩ = aMinus i j) ∧
    ∃ (ψ : ℕ → ℕ) (R ε : ℕ → ℝ), StrictMono ψ ∧
      PointedGHConverges (fun i => o (ψ i)) p ∧ Tendsto R atTop atTop ∧ Tendsto ε atTop (𝓝 0) ∧
      ∃ f : ∀ i, PointedBallApprox (o (ψ i)) p (R i) (ε i),
      ∃ Q : ∀ i, Fin k → Icc (-((σ (ψ i))⁻¹)) ((σ (ψ i))⁻¹) → A (ψ i),
      (∀ i j, LipschitzWith 1 (Q i j)) ∧
      (∀ i j, Q i j ⟨0, ⟨by linarith [inv_pos.mpr (hσpos (ψ i))],
        (inv_pos.mpr (hσpos (ψ i))).le⟩⟩ = o (ψ i)) ∧
      (∀ i j, ∀ t : Icc (0 : ℝ) ((σ (ψ i))⁻¹),
        Q i j ⟨t.val, ⟨by linarith [t.property.1, inv_pos.mpr (hσpos (ψ i))], t.property.2⟩⟩ = qPlus (ψ i) j t ∧
        Q i j ⟨-t.val, ⟨by linarith [t.property.2],
          by linarith [t.property.1, inv_pos.mpr (hσpos (ψ i))]⟩⟩ = qMinus (ψ i) j t) ∧
      (∀ i j, ∀ t : Icc (0 : ℝ) ((σ (ψ i))⁻¹),
        t.val ≤ (σ (ψ i))⁻¹ - dist
          (Q i j ⟨t.val, ⟨by linarith [t.property.1, inv_pos.mpr (hσpos (ψ i))], t.property.2⟩⟩) (aPlus (ψ i) j) ∧
        (σ (ψ i))⁻¹ - dist
          (Q i j ⟨t.val, ⟨by linarith [t.property.1, inv_pos.mpr (hσpos (ψ i))], t.property.2⟩⟩) (aPlus (ψ i) j) ≤ t.val ∧
        -t.val ≤ (σ (ψ i))⁻¹ - dist
          (Q i j ⟨-t.val, ⟨by linarith [t.property.2],
            by linarith [t.property.1, inv_pos.mpr (hσpos (ψ i))]⟩⟩) (aPlus (ψ i) j) ∧
        (σ (ψ i))⁻¹ - dist
          (Q i j ⟨-t.val, ⟨by linarith [t.property.2],
            by linarith [t.property.1, inv_pos.mpr (hσpos (ψ i))]⟩⟩) (aPlus (ψ i) j) ≤
          -t.val + (2 * (σ (ψ i))⁻¹ - dist (aPlus (ψ i) j) (aMinus (ψ i) j))) ∧
      ∃ γ : Fin k → ℝ → Y,
        (∀ j, Isometry (γ j)) ∧ (∀ j, γ j 0 = p) ∧
        (∀ S ζ : ℝ, 0 < ζ → ∀ᶠ i in atTop,
          S ≤ R i ∧ ∀ j, S ≤ (σ (ψ i))⁻¹ ∧
          ∀ t : Icc (-((σ (ψ i))⁻¹)) ((σ (ψ i))⁻¹), |t.val| ≤ S →
            ∀ ht : dist (Q i j t) (o (ψ i)) ≤ R i,
              dist ((f i).toFun ⟨Q i j t, ht⟩) (γ j t.val) < ζ) ∧
        (∀ j l, j ≠ l → Comparison.germComparisonAngle 0 (γ j) (γ l) = Real.pi / 2) ∧
        ∃ (Z : Type u) (m : MetricSpace Z), letI := m
          ∃ (z : Z) (e : Y ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin k) × Z)),
            e p = WithLp.toLp 2 (0, z) ∧
            (∀ j t, e (γ j t) = WithLp.toLp 2 (PiLp.single 2 j t, z)) ∧
            (∀ j x, Comparison.lineCoordinate (γ j) x = (e x).fst j) ∧
            (∀ j x, Tendsto (fun T : ℝ => dist x (γ j T) - T) atTop (𝓝 (-(e x).fst j))) ∧
            (∀ S : ℝ, 0 < S → ∀ ζ : ℝ, 0 < ζ → ∀ᶠ i in atTop,
              S ≤ R i ∧ ∀ j, ∀ x : BallCarrier (o (ψ i)) (R i), dist x.val (o (ψ i)) ≤ S →
                |dist (o (ψ i)) (aPlus (ψ i) j) - dist x.val (aPlus (ψ i) j) -
                  (e ((f i).toFun x)).fst j| < ζ) ∧
            ProperSpace Z ∧ CompleteSpace Z ∧ Comparison.fourPointComparison 0 (univ : Set Z) ∧
            (∀ a b : Z, ∃ g : Icc (0 : ℝ) 1 → Z,
              Continuous g ∧ g ⟨0, by norm_num⟩ = a ∧ g ⟨1, by norm_num⟩ = b ∧
              ∀ s t, dist (g s) (g t) = dist a b * dist s t) := by
  obtain ⟨hs, hsegments, hE, qPlus, qMinus, hqPlus, hqMinus, hqPlus0, hqMinus0,
    hqPlusEnd, hqMinusEnd, ψ, R, ε, hψ, hsub, hR, hε, f, Q, hLip, hbase,
    halign, hcal, γ, hγ, hγ0, hconv, hangle⟩ :=
    h.exists_orthogonal_calibrated_lines_of_reciprocal_local_geometry
      hcurves hdim hlocal aPlus aMinus hσpos hσ hp hm hopposite hcrossPlus hcrossMinus
  have hEnonneg (i : ℕ) (j : Fin k) :
      0 ≤ 2 * (σ (ψ i))⁻¹ - dist (aPlus (ψ i) j) (aMinus (ψ i) j) := by
    have hh := dist_triangle (aPlus (ψ i) j) (o (ψ i)) (aMinus (ψ i) j)
    rw [dist_comm (aPlus (ψ i) j) (o (ψ i)), hp, hm] at hh
    linarith
  refine ⟨hs, hsegments, hE, qPlus, qMinus, hqPlus, hqMinus, hqPlus0, hqMinus0,
    hqPlusEnd, hqMinusEnd, ψ, R, ε, hψ, hsub, hR, hε, f, Q, hLip, hbase,
    halign, hcal, γ, hγ, hγ0, hconv, hangle, ?_⟩
  exact exists_oriented_product_with_converging_distance_coordinates
    (L := fun i (_ : Fin k) => (σ (ψ i))⁻¹)
    (E := fun i j => 2 * (σ (ψ i))⁻¹ - dist (aPlus (ψ i) j) (aMinus (ψ i) j))
    (η := fun _ => 0) hs hsegments γ hγ hγ0 hangle f hR hε
    (fun i => aPlus (ψ i)) (fun i => hp (ψ i))
    (fun i _ => (inv_pos.mpr (hσpos (ψ i))).le) hEnonneg
    (fun j => (hE j).comp hψ.tendsto_atTop) tendsto_const_nhds
    Q hLip hbase
    (fun i j t => by
      simpa only [sub_zero, add_zero] using And.intro (hcal i j t).1 (hcal i j t).2.2.2)
    hconv
end

end DifferentialGeometry.Geometry.Metric.Approximation
