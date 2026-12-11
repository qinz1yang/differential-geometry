module

public import Mathlib.Data.Fintype.Pigeonhole
public import DifferentialGeometry.Geometry.Metric.Approximation.GrowingRegionExtraction
public import DifferentialGeometry.Geometry.Metric.Approximation.OriginalOrientedProduct
public import DifferentialGeometry.Geometry.Metric.Approximation.ScalarPrescribedCoordinates

public section

set_option autoImplicit false

open Set Filter Metric
open scoped Topology


namespace DifferentialGeometry.Geometry.Metric.Approximation

universe v
variable {A : ℕ → Type v} [∀ i, MetricSpace (A i)] [∀ i, CompleteSpace (A i)]

theorem exists_subsequence_prescribed_kleinerLott_approximations_of_reciprocal_local_geometry
    (o : ∀ i, A i) {σ : ℕ → ℝ} {n k : ℕ} (hn : 1 ≤ n)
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
    (hcrossPlus : ∀ j l, j ≠ l → ∀ᶠ i in atTop,
      Real.pi / 2 - σ i ≤ Comparison.comparisonAngleNegCurvature (σ i) ((σ i)⁻¹) ((σ i)⁻¹)
        (dist (aPlus i j) (aPlus i l)))
    (hcrossMinus : ∀ j l, j ≠ l → ∀ᶠ i in atTop,
      Real.pi / 2 - σ i ≤ Comparison.comparisonAngleNegCurvature (σ i) ((σ i)⁻¹) ((σ i)⁻¹)
        (dist (aPlus i j) (aMinus i l))) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧
      ∃ (Z : Type) (m : MetricSpace Z), letI := m
        ∃ z : Z, ProperSpace Z ∧ CompleteSpace Z ∧ Comparison.fourPointComparison 0 (univ : Set Z) ∧
          (∀ a b : Z, ∃ c : Icc (0 : ℝ) 1 → Z,
            Continuous c ∧ c ⟨0, by norm_num⟩ = a ∧ c ⟨1, by norm_num⟩ = b ∧
              ∀ s t, dist (c s) (c t) = dist a b * dist s t) ∧
          ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᶠ i in atTop,
            ∃ F : KleinerLottApproximation.KleinerLottApprox (o (χ i))
              (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), z)) δ,
              ∀ x : A (χ i), (F.toFun x).fst =
                WithLp.toLp 2 (fun j => dist (o (χ i)) (aPlus (χ i) j) - dist x (aPlus (χ i) j)) := by
  have hwithin : Tendsto σ atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hσ, Eventually.of_forall hσpos⟩
  have hL : Tendsto (fun i => (σ i)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp hwithin
  obtain ⟨Y, mY, p, φ, hφ, hYcomplete, hYproper, hpointed, _⟩ :=
    exists_pointed_limit_of_growing_local_geometry o hn hcurves
      (fun i => (hσpos i).le) hσ hL hdim hlocal
  let := mY
  let := hYcomplete
  let := hYproper
  obtain ⟨_, _, _, _qPlus, _qMinus, _hqPlus, _hqMinus, _hqPlus0, _hqMinus0,
      _hqPlusEnd, _hqMinusEnd, ψ, R, ε, hψ, _hsub, hR, hε, f, _Q, _hLip, _hbase,
      _halign, _hcal, _γ, _hγ, _hγ0, _hconv, _hangle,
      Z, mZ, z, e, he0, _haxes, _hcoord, _hbus, hclose, hZproper, hZcomplete, hZcomp, hZsegments⟩ :=
    hpointed.exists_oriented_product_of_reciprocal_local_geometry
      (fun i => hcurves (φ i)) (fun i => hdim (φ i)) (fun i => hlocal (φ i))
      (fun i => aPlus (φ i)) (fun i => aMinus (φ i))
      (fun i => hσpos (φ i)) (hσ.comp hφ.tendsto_atTop)
      (fun i => hp (φ i)) (fun i => hm (φ i))
      (fun j => hφ.tendsto_atTop.eventually (hopposite j))
      (fun j l hjl => hφ.tendsto_atTop.eventually (hcrossPlus j l hjl))
      (fun j l hjl => hφ.tendsto_atTop.eventually (hcrossMinus j l hjl))
  let := mZ
  refine ⟨φ ∘ ψ, hφ.comp hψ, Z, mZ, z, hZproper, hZcomplete, hZcomp, hZsegments, ?_⟩
  intro δ hδ hδone
  exact eventually_distance_coordinates_kleinerLott_approximation e z he0 f hR hε
    (fun i => aPlus (φ (ψ i)))
    (fun S hS η hη => (hclose S hS η hη).mono fun _ hi => hi.2) hδ hδone

universe u

theorem exists_prescribed_splitting_parameter {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) (hδone : δ < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∀ (X : Type u) [MetricSpace X] [CompleteSpace X] (o : X)
        (aPlus aMinus : Fin k → X),
      (∀ a b : X, ∀ η : ℝ, 0 < η →
        ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
          eVariationOn c univ < ENNReal.ofReal (dist a b + η)) →
      dimH (ball o σ⁻¹) ≤ n →
      (∀ z ∈ ball o σ⁻¹, ∃ Ω : Set X,
        IsOpen Ω ∧ Comparison.fourPointComparison σ Ω ∧ z ∈ Ω) →
      (∀ j, dist o (aPlus j) = σ⁻¹) → (∀ j, dist o (aMinus j) = σ⁻¹) →
      (∀ j, Real.pi - σ ≤ Comparison.comparisonAngleNegCurvature σ
        (dist o (aPlus j)) (dist o (aMinus j)) (dist (aPlus j) (aMinus j))) →
      (∀ j l, j ≠ l → Real.pi / 2 - σ ≤
        Comparison.comparisonAngleNegCurvature σ σ⁻¹ σ⁻¹ (dist (aPlus j) (aPlus l))) →
      (∀ j l, j ≠ l → Real.pi / 2 - σ ≤
        Comparison.comparisonAngleNegCurvature σ σ⁻¹ σ⁻¹ (dist (aPlus j) (aMinus l))) →
      ∃ (Z : Type) (m : MetricSpace Z), letI := m
        ∃ (z : Z) (F : KleinerLottApproximation.KleinerLottApprox o
          (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), z)) δ),
          ∀ x : X, (F.toFun x).fst =
            WithLp.toLp 2 (fun j => dist o (aPlus j) - dist x (aPlus j)) := by
  classical
  let Bad (σ : ℝ) (k : ℕ) : Prop :=
    ∃ (X : Type u) (m : MetricSpace X), letI := m
      ∃ (_ : CompleteSpace X) (o : X) (aPlus aMinus : Fin k → X),
      (∀ a b : X, ∀ η : ℝ, 0 < η →
        ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
          eVariationOn c univ < ENNReal.ofReal (dist a b + η)) ∧
      dimH (ball o σ⁻¹) ≤ n ∧
      (∀ z ∈ ball o σ⁻¹, ∃ Ω : Set X,
        IsOpen Ω ∧ Comparison.fourPointComparison σ Ω ∧ z ∈ Ω) ∧
      (∀ j, dist o (aPlus j) = σ⁻¹) ∧ (∀ j, dist o (aMinus j) = σ⁻¹) ∧
      (∀ j, Real.pi - σ ≤ Comparison.comparisonAngleNegCurvature σ
        (dist o (aPlus j)) (dist o (aMinus j)) (dist (aPlus j) (aMinus j))) ∧
      (∀ j l, j ≠ l → Real.pi / 2 - σ ≤
        Comparison.comparisonAngleNegCurvature σ σ⁻¹ σ⁻¹ (dist (aPlus j) (aPlus l))) ∧
      (∀ j l, j ≠ l → Real.pi / 2 - σ ≤
        Comparison.comparisonAngleNegCurvature σ σ⁻¹ σ⁻¹ (dist (aPlus j) (aMinus l))) ∧
      ¬ ∃ (Z : Type) (mZ : MetricSpace Z), letI := mZ
        ∃ (z : Z) (F : KleinerLottApproximation.KleinerLottApprox o
          (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), z)) δ),
          ∀ x : X, (F.toFun x).fst =
            WithLp.toLp 2 (fun j => dist o (aPlus j) - dist x (aPlus j))
  by_contra hnone
  have hbad (σ : ℝ) (hσ : 0 < σ) (hσone : σ < 1) :
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Bad σ k := by
    by_contra hb
    apply hnone
    refine ⟨σ, hσ, hσone, ?_⟩
    intro k hk hkn X m hcomplete o aPlus aMinus hcurves hdim hlocal hp hm hopp hcp hcm
    by_contra hfail
    apply hb
    exact ⟨k, hk, hkn, X, m, hcomplete, o, aPlus, aMinus,
      hcurves, hdim, hlocal, hp, hm, hopp, hcp, hcm, hfail⟩
  let σ : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 2)
  have hσpos (i : ℕ) : 0 < σ i := by dsimp [σ]; positivity
  have hσone (i : ℕ) : σ i < 1 := by
    dsimp [σ]
    exact (div_lt_one₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hσzero : Tendsto σ atTop (𝓝 0) := by
    have hh : Tendsto (fun i : ℕ => (i : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
    simpa only [σ, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hh
  choose k _hk hkn hb using fun i => hbad (σ i) (hσpos i) (hσone i)
  let rank (i : ℕ) : Fin (n + 1) := ⟨k i, Nat.lt_succ_iff.mpr (hkn i)⟩
  obtain ⟨r, hr⟩ := Finite.exists_infinite_fiber rank
  have hinfinite : (rank ⁻¹' {r}).Infinite := Set.infinite_coe_iff.mp hr
  obtain ⟨φ, hφ, hφrank⟩ := Nat.exists_strictMono_subsequence (P := fun i => rank i = r) (by
    intro N
    obtain ⟨i, hi, hNi⟩ := hinfinite.exists_gt N
    exact ⟨i, hNi, hi⟩)
  have hkr (i : ℕ) : k (φ i) = r.val := congrArg Fin.val (hφrank i)
  have hb' (i : ℕ) : Bad (σ (φ i)) r.val := by
    simpa only [hkr i] using hb (φ i)
  choose X m hcomplete o aPlus aMinus hcurves hdim hlocal hp hm hopp hcp hcm hfail using hb'
  let : ∀ i, MetricSpace (X i) := m
  let : ∀ i, CompleteSpace (X i) := hcomplete
  obtain ⟨χ, _hχ, Z, mZ, z, _hproper, _hZcomplete, _hcomp, _hsegments, happrox⟩ :=
    exists_subsequence_prescribed_kleinerLott_approximations_of_reciprocal_local_geometry
      o hn hcurves hdim hlocal aPlus aMinus
      (fun i => hσpos (φ i)) (hσzero.comp hφ.tendsto_atTop) hp hm
      (fun j => Eventually.of_forall fun i => hopp i j)
      (fun j l hjl => Eventually.of_forall fun i => hcp i j l hjl)
      (fun j l hjl => Eventually.of_forall fun i => hcm i j l hjl)
  let := mZ
  obtain ⟨i, hi⟩ := (happrox δ hδ hδone).exists
  exact hfail (χ i) ⟨Z, mZ, z, hi⟩

end DifferentialGeometry.Geometry.Metric.Approximation
