import DifferentialGeometry.Geometry.Metric.WarpedProduct.CuspVolume
import DifferentialGeometry.Geometry.Metric.WarpedProduct.Cusp
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators

universe uE uH uM uF uG uC

namespace DifferentialGeometry.Geometry.Metric

structure ExponentialCylindricalEnd
    {E : Type uE} {H : Type uH} {M : Type uM}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I M) : Type (max (uE + 1) (uH + 1) (uM + 1) (uF + 1) (uG + 1) (uC + 1)) where
  F : Type uF
  [normedF : NormedAddCommGroup F]
  [spaceF : NormedSpace ℝ F]
  [finiteF : FiniteDimensional ℝ F]
  G : Type uG
  [topG : TopologicalSpace G]
  J : ModelWithCorners ℝ F G
  C : Type uC
  [topC : TopologicalSpace C]
  [chartedC : ChartedSpace G C]
  [smoothC : IsManifold J ∞ C]
  [compactC : CompactSpace C]
  [t2C : T2Space C]
  h : SmoothRiemannianMetric J C
  κ : ℝ
  κ_pos : 0 < κ
  rate : ℝ
  rate_pos : 0 < rate
  rate_ge_one : 1 ≤ rate
  toFun : C × EuclideanHalfSpace 1 → M
  embedding : IsSmoothEmbedding (J.prod (𝓡∂ 1)) I ∞ toFun
  isometry : ∀ (p : C × EuclideanHalfSpace 1)
      (v w : TangentSpace (J.prod (𝓡∂ 1)) p),
    g.inner (toFun p) (mfderiv (J.prod (𝓡∂ 1)) I toFun p v)
      (mfderiv (J.prod (𝓡∂ 1)) I toFun p w) =
      (h.exponentialWarpedEnd κ).inner p v w

attribute [instance] ExponentialCylindricalEnd.normedF
  ExponentialCylindricalEnd.spaceF ExponentialCylindricalEnd.finiteF
  ExponentialCylindricalEnd.topG ExponentialCylindricalEnd.topC
  ExponentialCylindricalEnd.chartedC ExponentialCylindricalEnd.smoothC
  ExponentialCylindricalEnd.compactC ExponentialCylindricalEnd.t2C

structure HasFiniteExponentialCylindricalEnds
    {E : Type uE} {H : Type uH} {M : Type uM}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] (g : SmoothRiemannianMetric I M) (o : M) :
    Type (max (uE + 1) (uH + 1) (uM + 1) (uF + 1) (uG + 1) (uC + 1)) where
  core : Set M
  core_compact : IsCompact core
  core_dist : ∃ D > 0, ∀ q ∈ core, riemannianEDistOf g o q ≤ ENNReal.ofReal D
  n : ℕ
  ends : Fin n → ExponentialCylindricalEnd.{uE, uH, uM, uF, uG, uC} (E := E) (H := H) (M := M) (I := I) g
  cover : (Set.univ : Set M) ⊆ core ∪ ⋃ i, Set.range ((ends i).toFun)
  boundary_mem_core : ∀ i (x : (ends i).C),
    (ends i).toFun (x, (0 : EuclideanHalfSpace 1)) ∈ core
  end_dist : ∃ C > 0, ∀ i (p : (ends i).C × EuclideanHalfSpace 1),
    riemannianEDistOf g o ((ends i).toFun p) ≤ ENNReal.ofReal (C + p.2.val 0)
  ball_subset_tail : ∀ i (p : (ends i).C × EuclideanHalfSpace 1) {r : ℝ},
    0 < r → r < p.2.val 0 →
      riemannianBallOf g ((ends i).toFun p) r ⊆
        (ends i).toFun '' {q : (ends i).C × EuclideanHalfSpace 1 |
          p.2.val 0 - r < q.2.val 0}
  tail_volume : ∀ i {a : ℝ}, 0 ≤ a →
    riemannianVolumeMeasure (I := I) (M := M) g
        ((ends i).toFun '' {q : (ends i).C × EuclideanHalfSpace 1 |
          a < q.2.val 0}) =
      (riemannianVolumeMeasure (I := (ends i).J) (M := (ends i).C) (ends i).h)
          (Set.univ : Set (ends i).C) *
        ENNReal.ofReal (Real.exp (-(ends i).rate * a) / (ends i).rate)

end DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type uE} {H : Type uH} {M : Type uM}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]


theorem ExponentialCylindricalEnd.volume_ball_le
    (g : SmoothRiemannianMetric I M)
    (End : ExponentialCylindricalEnd.{uE, uH, uM, uF, uG, uC}
      (E := E) (H := H) (M := M) (I := I) g)
    (hball : ∀ (p : End.C × EuclideanHalfSpace 1) {r : ℝ}, 0 < r → r < p.2.val 0 →
      riemannianBallOf g (End.toFun p) r ⊆
        End.toFun '' {q : End.C × EuclideanHalfSpace 1 | p.2.val 0 - r < q.2.val 0})
    (htail : ∀ {a : ℝ}, 0 ≤ a →
      riemannianVolumeMeasure (I := I) (M := M) g
        (End.toFun '' {q : End.C × EuclideanHalfSpace 1 | a < q.2.val 0}) =
      (riemannianVolumeMeasure (I := End.J) (M := End.C) End.h)
        (Set.univ : Set End.C) *
        ENNReal.ofReal (Real.exp (-End.rate * a) / End.rate))
    (p : End.C × EuclideanHalfSpace 1) {r : ℝ} (hr : 0 < r) (hrp : r < p.2.val 0) :
    riemannianVolumeMeasure (I := I) (M := M) g
        (riemannianBallOf g (End.toFun p) r) ≤
      (riemannianVolumeMeasure (I := End.J) (M := End.C) End.h)
        (Set.univ : Set End.C) * ENNReal.ofReal (Real.exp (r - p.2.val 0)) := by
  have hmono : riemannianVolumeMeasure (I := I) (M := M) g
      (riemannianBallOf g (End.toFun p) r) ≤
      riemannianVolumeMeasure (I := I) (M := M) g
        (End.toFun '' {q : End.C × EuclideanHalfSpace 1 | p.2.val 0 - r < q.2.val 0}) :=
    measure_mono (hball p hr hrp)
  refine hmono.trans ?_
  rw [htail (sub_nonneg.mpr hrp.le)]
  have hrate : 1 ≤ End.rate := End.rate_ge_one
  have hpos : 0 < End.rate := End.rate_pos
  have hnonneg : 0 ≤ p.2.val 0 - r := sub_nonneg.mpr hrp.le
  have hfactor : Real.exp (-End.rate * (p.2.val 0 - r)) / End.rate ≤
      Real.exp (r - p.2.val 0) := by
    have hexp : Real.exp (-End.rate * (p.2.val 0 - r)) ≤
        Real.exp (r - p.2.val 0) := by
      apply Real.exp_le_exp.mpr
      have hmul : (1 : ℝ) * (p.2.val 0 - r) ≤ End.rate * (p.2.val 0 - r) :=
        mul_le_mul_of_nonneg_right hrate hnonneg
      nlinarith
    have hdiv : 1 / End.rate ≤ 1 := by
      rw [div_le_one hpos]
      exact hrate
    have hrew : Real.exp (-End.rate * (p.2.val 0 - r)) / End.rate =
        Real.exp (-End.rate * (p.2.val 0 - r)) * (1 / End.rate) := by ring
    rw [hrew]
    calc
      Real.exp (-End.rate * (p.2.val 0 - r)) * (1 / End.rate) ≤
          Real.exp (r - p.2.val 0) * 1 := by
        exact mul_le_mul hexp hdiv (by positivity) (Real.exp_pos _).le
      _ = Real.exp (r - p.2.val 0) := by rw [mul_one]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hfactor) (by positivity)

theorem exists_log_radius_volume_superlevel_subset_ball
    (g : SmoothRiemannianMetric I M) (_hg : RiemannianMetricComplete g)
    (hvol : (riemannianVolumeMeasure (I := I) (M := M) g) (Set.univ : Set M) < ⊤)
    (o : M) (hends : HasFiniteExponentialCylindricalEnds.{uE, uH, uM, uF, uG, uC} g o)
    {R : ℝ} (hR : 0 < R) :
    ∃ C > 0, ∀ w : ℝ, 0 < w → w ≤ 1 →
      {y : M | ENNReal.ofReal (w * R ^ (Module.finrank ℝ E : ℝ)) ≤
        (riemannianVolumeMeasure (I := I) (M := M) g) (riemannianBallOf g y R)} ⊆
        riemannianBallOf g o (C + Real.log (1 / w)) := by
  classical
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  have hV : μ (Set.univ : Set M) ≠ ⊤ := hvol.ne
  obtain ⟨D, hDpos, hcore⟩ := hends.core_dist
  obtain ⟨Cend, hCendpos, hend⟩ := hends.end_dist
  let A : Fin hends.n → ℝ := fun i =>
    ((riemannianVolumeMeasure (I := (hends.ends i).J) (M := (hends.ends i).C)
      (hends.ends i).h) (Set.univ : Set (hends.ends i).C)).toReal
  have hAfin (i : Fin hends.n) :
      riemannianVolumeMeasure (I := (hends.ends i).J) (M := (hends.ends i).C)
        (hends.ends i).h (Set.univ : Set (hends.ends i).C) < ⊤ :=
    (riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := (hends.ends i).J) (M := (hends.ends i).C) (hends.ends i).h).measure_univ_lt_top
  have hAeq (i : Fin hends.n) :
      riemannianVolumeMeasure (I := (hends.ends i).J) (M := (hends.ends i).C)
        (hends.ends i).h (Set.univ : Set (hends.ends i).C) = ENNReal.ofReal (A i) := by
    dsimp [A]
    rw [ENNReal.ofReal_toReal (hAfin i).ne]
  have hAnonneg (i : Fin hends.n) : 0 ≤ A i := ENNReal.toReal_nonneg
  let S : ℝ := (∑ i, A i) + 1
  have hSpos : 0 < S := by
    have hsum : 0 ≤ ∑ i, A i := Finset.sum_nonneg (fun i _ => hAnonneg i)
    dsimp [S]
    linarith
  have hAleS (i : Fin hends.n) : A i ≤ S := by
    have hsingle : A i ≤ ∑ j, A j :=
      Finset.single_le_sum (fun j _ => hAnonneg j) (Finset.mem_univ i)
    dsimp [S]
    linarith
  have htail_le (i : Fin hends.n) {a : ℝ} (ha : 0 ≤ a) :
      μ ((hends.ends i).toFun '' {q : (hends.ends i).C × EuclideanHalfSpace 1 |
          a < q.2.val 0}) ≤
        ENNReal.ofReal (S * Real.exp (-(hends.ends i).rate * a)) := by
    rw [hends.tail_volume i ha, hAeq i, ← ENNReal.ofReal_mul (hAnonneg i)]
    apply ENNReal.ofReal_le_ofReal
    have hκN : 1 ≤ (hends.ends i).rate := (hends.ends i).rate_ge_one
    have hpos : 0 < (hends.ends i).rate := (hends.ends i).rate_pos
    have hexp : 0 < Real.exp (-(hends.ends i).rate * a) := Real.exp_pos _
    have hfactor : Real.exp (-(hends.ends i).rate * a) /
          (hends.ends i).rate ≤ Real.exp (-(hends.ends i).rate * a) := by
      rw [div_le_iff₀ hpos]
      nlinarith [hexp]
    exact mul_le_mul (hAleS i) hfactor (by positivity) (by positivity)
  let C₁ : ℝ := max 0 (R + Real.log (S / R ^ (Module.finrank ℝ E : ℝ)))
  let Cfin : ℝ := max D (max (Cend + R) (Cend + C₁)) + 1
  have hCfinpos : 0 < Cfin := by
    dsimp [Cfin]
    have hmax : 0 ≤ max D (max (Cend + R) (Cend + C₁)) :=
      le_trans hDpos.le (le_max_left _ _)
    linarith
  have hDlt : D < Cfin := by
    dsimp [Cfin]
    have : D ≤ max D (max (Cend + R) (Cend + C₁)) := le_max_left _ _
    linarith
  have hCRlt : Cend + R < Cfin := by
    dsimp [Cfin]
    have h1 : Cend + R ≤ max (Cend + R) (Cend + C₁) := le_max_left _ _
    have h2 : max (Cend + R) (Cend + C₁) ≤ max D (max (Cend + R) (Cend + C₁)) :=
      le_max_right _ _
    linarith
  have hCC₁lt : Cend + C₁ < Cfin := by
    dsimp [Cfin]
    have h1 : Cend + C₁ ≤ max (Cend + R) (Cend + C₁) := le_max_right _ _
    have h2 : max (Cend + R) (Cend + C₁) ≤ max D (max (Cend + R) (Cend + C₁)) :=
      le_max_right _ _
    linarith
  refine ⟨Cfin, hCfinpos, ?_⟩
  intro w hw hw1 y hy
  have hlogw : 0 ≤ Real.log (1 / w) :=
    Real.log_nonneg ((one_le_div hw).mpr hw1)
  have htarget : 0 < Cfin + Real.log (1 / w) := add_pos_of_pos_of_nonneg hCfinpos hlogw
  rcases hends.cover (Set.mem_univ y) with hycore | hyend
  · refine lt_of_le_of_lt (hcore y hycore) ?_
    apply (ENNReal.ofReal_lt_ofReal_iff htarget).mpr
    have hle : D ≤ Cfin + Real.log (1 / w) := by linarith
    linarith
  · obtain ⟨i, p, rfl⟩ := mem_iUnion.mp hyend
    have hendle : riemannianEDistOf g o ((hends.ends i).toFun p) ≤
        ENNReal.ofReal (Cend + p.2.val 0) := hend i p
    by_cases hs : p.2.val 0 ≤ R
    · have h1 : ENNReal.ofReal (Cend + p.2.val 0) ≤
          ENNReal.ofReal (Cend + R) := by
        apply ENNReal.ofReal_le_ofReal
        linarith
      have h2 : ENNReal.ofReal (Cend + R) <
          ENNReal.ofReal (Cfin + Real.log (1 / w)) := by
        apply (ENNReal.ofReal_lt_ofReal_iff htarget).mpr
        have hle : Cend + R ≤ Cfin + Real.log (1 / w) := by linarith
        linarith
      exact lt_of_le_of_lt (hendle.trans h1) h2
    · have hsR : R < p.2.val 0 := lt_of_not_ge hs
      have hb := hends.ball_subset_tail i p hR hsR
      have hball : μ (riemannianBallOf g ((hends.ends i).toFun p) R) ≤
          μ ((hends.ends i).toFun '' {q : (hends.ends i).C × EuclideanHalfSpace 1 |
            p.2.val 0 - R < q.2.val 0}) := measure_mono hb
      have htail := htail_le i (a := p.2.val 0 - R) (sub_nonneg.mpr hsR.le)
      have hmass : ENNReal.ofReal (w * R ^ (Module.finrank ℝ E : ℝ)) ≤
          ENNReal.ofReal (S * Real.exp (-(hends.ends i).rate *
            (p.2.val 0 - R))) :=
        hy.trans (hball.trans htail)
      have hreal : w * R ^ (Module.finrank ℝ E : ℝ) ≤
          S * Real.exp (-(hends.ends i).rate * (p.2.val 0 - R)) :=
        (ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg hSpos.le (Real.exp_pos _).le)).mp hmass
      have hpowpos : 0 < R ^ (Module.finrank ℝ E : ℝ) :=
        Real.rpow_pos_of_pos hR _
      have hwRpos : 0 < w * R ^ (Module.finrank ℝ E : ℝ) := mul_pos hw hpowpos
      have hκN : 1 ≤ (hends.ends i).rate := (hends.ends i).rate_ge_one
      have hnonneg : 0 ≤ p.2.val 0 - R := sub_nonneg.mpr hsR.le
      have hexp_le : Real.exp (-(hends.ends i).rate * (p.2.val 0 - R)) ≤
          Real.exp (-(p.2.val 0 - R)) := by
        apply Real.exp_le_exp.mpr
        have hmul : (1 : ℝ) * (p.2.val 0 - R) ≤
            (hends.ends i).rate * (p.2.val 0 - R) :=
          mul_le_mul_of_nonneg_right hκN hnonneg
        nlinarith
      have hreal' : w * R ^ (Module.finrank ℝ E : ℝ) ≤
          S * Real.exp (-(p.2.val 0 - R)) := hreal.trans (by
            exact mul_le_mul_of_nonneg_left hexp_le hSpos.le)
      have hexp_bound : Real.exp (p.2.val 0 - R) ≤
          S / (w * R ^ (Module.finrank ℝ E : ℝ)) := by
        rw [Real.exp_neg] at hreal'
        have hmul := (le_div_iff₀ (Real.exp_pos _)).mp hreal'
        exact (le_div_iff₀ hwRpos).mpr (by simpa only [mul_comm] using hmul)
      have hlog := (Real.le_log_iff_exp_le (by positivity :
        0 < S / (w * R ^ (Module.finrank ℝ E : ℝ)))).mpr hexp_bound
      have hlogsplit : Real.log (S / (w * R ^ (Module.finrank ℝ E : ℝ))) =
          Real.log (S / R ^ (Module.finrank ℝ E : ℝ)) + Real.log (1 / w) := by
        have hRpow : R ^ (Module.finrank ℝ E : ℝ) ≠ 0 := hpowpos.ne'
        calc
          Real.log (S / (w * R ^ (Module.finrank ℝ E : ℝ))) =
              Real.log S - Real.log (w * R ^ (Module.finrank ℝ E : ℝ)) := by
            rw [Real.log_div hSpos.ne' (mul_ne_zero hw.ne' hRpow)]
          _ = Real.log S - (Real.log w + Real.log (R ^ (Module.finrank ℝ E : ℝ))) := by
            rw [Real.log_mul hw.ne' hRpow]
          _ = (Real.log S - Real.log (R ^ (Module.finrank ℝ E : ℝ))) - Real.log w := by
            ring
          _ = Real.log (S / R ^ (Module.finrank ℝ E : ℝ)) - Real.log w := by
            rw [Real.log_div hSpos.ne' hRpow]
          _ = Real.log (S / R ^ (Module.finrank ℝ E : ℝ)) + Real.log (1 / w) := by
            rw [one_div, Real.log_inv]
            ring
      have hsbound : p.2.val 0 - R ≤
          Real.log (S / R ^ (Module.finrank ℝ E : ℝ)) + Real.log (1 / w) := by
        simpa only [hlogsplit] using hlog
      have hC₁ : R + Real.log (S / R ^ (Module.finrank ℝ E : ℝ)) ≤ C₁ := le_max_right _ _
      have hsle : p.2.val 0 ≤ C₁ + Real.log (1 / w) := by linarith
      have h1 : ENNReal.ofReal (Cend + p.2.val 0) ≤
          ENNReal.ofReal (Cend + C₁ + Real.log (1 / w)) := by
        apply ENNReal.ofReal_le_ofReal
        linarith
      have h2 : ENNReal.ofReal (Cend + C₁ + Real.log (1 / w)) <
          ENNReal.ofReal (Cfin + Real.log (1 / w)) := by
        apply (ENNReal.ofReal_lt_ofReal_iff htarget).mpr
        have hle : Cend + C₁ ≤ Cfin := hCC₁lt.le
        linarith
      exact lt_of_le_of_lt (hendle.trans h1) h2

end DifferentialGeometry.Geometry.Metric
