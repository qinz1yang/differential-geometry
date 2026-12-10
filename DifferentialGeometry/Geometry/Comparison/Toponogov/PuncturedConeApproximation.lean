module

public import DifferentialGeometry.Geometry.Comparison.Toponogov.Completion
public import DifferentialGeometry.Geometry.Comparison.Toponogov.RadialNets

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Toponogov
open DifferentialGeometry.Geometry

universe u

section

variable {X : Type*} [MetricSpace X] {ι : Type*} {z : X}
  {L : ι → ℝ} {gamma : ι → ℝ → X}

theorem exists_finset_radial_cone_approximation
    (hrad : IsRadialFamily z L gamma) (hL : ∀ i, 0 < L i)
    (hmin : ∀ i, ∀ s ∈ Ioc 0 (L i), ∀ t ∈ Ioc 0 (L i), dist (gamma i s) (gamma i t) = |s - t|)
    (hmono : ∀ i j, CoordinatewiseNonincreasingOn (L i) (L j) (radialComparisonAngle gamma i j))
    (K : DifferentialGeometry.Topology.MetricSpace.AngleKernel ι) (hK : ∀ i j, K.angle i j = limitingRadialAngle L gamma i j)
    (htb : let _ := K.metricSpace; TotallyBounded (univ : Set (Quotient K.setoid)))
    {a b eps : ℝ} (ha : 0 < a) (hab : a ≤ b) (heps : 0 < eps)
    (P : Finset (ι × ℝ)) (hP : ∀ p ∈ P, p.2 ∈ Icc a b) :
    let _ := K.metricSpace
    ∃ S : Finset (ι × ℝ), P ⊆ S ∧ (∀ p ∈ S, p.2 ∈ Icc a b) ∧
      (∀ r ∈ Icc a b, ∀ q : UniformSpace.Completion (Quotient K.setoid),
        ∃ p ∈ S, Metric.coneDistance (r, q)
          (p.2, (K.classOf p.1 : UniformSpace.Completion (Quotient K.setoid))) < eps) ∧
      ∀ᶠ rho in 𝓝[>] (0 : ℝ),
        (∀ p ∈ S, rho * p.2 ∈ Ioc 0 (L p.1)) ∧
        (∀ i, ∀ r ∈ Icc a b, rho * r ≤ L i →
          ∃ p ∈ S, dist (gamma i (rho * r)) (gamma p.1 (rho * p.2)) / rho < eps) ∧
        (∀ p ∈ S, dist z (gamma p.1 (rho * p.2)) / rho = p.2) ∧
        ∀ p ∈ S, ∀ q ∈ S,
          |Metric.coneDistance (p.2, (K.classOf p.1 : UniformSpace.Completion (Quotient K.setoid)))
            (q.2, (K.classOf q.1 : UniformSpace.Completion (Quotient K.setoid))) -
            dist (gamma p.1 (rho * p.2)) (gamma q.1 (rho * q.2)) / rho| < eps := by
  classical
  let _ := K.metricSpace
  change ∃ S : Finset (ι × ℝ), _
  obtain ⟨S0, hS0, hcone, d, hd, hlen, hcover⟩ :=
    exists_finset_radial_annulus_net hrad hL hmin K hK htb ha hab heps
  let S := S0 ∪ P
  have hS (p : ι × ℝ) (hp : p ∈ S) : p.2 ∈ Icc a b := by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hS0 p hp
    · exact hP p hp
  have hdomain (p : ι × ℝ) (hp : p ∈ S) : ∀ᶠ rho in 𝓝[>] (0 : ℝ),
      rho * p.2 ∈ Ioc 0 (L p.1) := by
    have hp0 : 0 < p.2 := ha.trans_le (hS p hp).1
    filter_upwards [Ioc_mem_nhdsGT (div_pos (hL p.1) hp0)] with rho hrho
    exact ⟨mul_pos hrho.1 hp0, (le_div_iff₀ hp0).mp hrho.2⟩
  have hpair (p : ι × ℝ) (hp : p ∈ S) (q : ι × ℝ) (hq : q ∈ S) :
      ∀ᶠ rho in 𝓝[>] (0 : ℝ),
        |Metric.coneDistance (p.2, (K.classOf p.1 : UniformSpace.Completion (Quotient K.setoid)))
          (q.2, (K.classOf q.1 : UniformSpace.Completion (Quotient K.setoid))) -
          dist (gamma p.1 (rho * p.2)) (gamma q.1 (rho * q.2)) / rho| < eps := by
    have hlim := tendsto_rescaled_radial_distance hrad (hL p.1) (hL q.1) (hmono p.1 q.1)
      (ha.trans_le (hS p hp).1) (ha.trans_le (hS q hq).1)
    have hdist : dist (K.classOf p.1 : UniformSpace.Completion (Quotient K.setoid))
        (K.classOf q.1 : UniformSpace.Completion (Quotient K.setoid)) =
        limitingRadialAngle L gamma p.1 q.1 := by
      rw [UniformSpace.Completion.dist_eq]
      exact hK p.1 q.1
    have htheta := (limitingRadialAngle_mem_Icc gamma (hL p.1) (hL q.1)).2
    have hlim' : Tendsto (fun rho : ℝ => dist (gamma p.1 (rho * p.2))
        (gamma q.1 (rho * q.2)) / rho) (𝓝[>] (0 : ℝ))
        (𝓝 (Metric.coneDistance (p.2, (K.classOf p.1 : UniformSpace.Completion (Quotient K.setoid)))
          (q.2, (K.classOf q.1 : UniformSpace.Completion (Quotient K.setoid))))) := by
      simpa only [Metric.coneDistance, hdist, min_eq_right htheta] using hlim
    simpa only [Real.dist_eq, abs_sub_comm] using (Metric.tendsto_nhds.mp hlim') eps heps
  have hdomains := (eventually_all_finset S).mpr hdomain
  have hpairs := (eventually_all_finset S).mpr
    (fun p hp => (eventually_all_finset S).mpr (hpair p hp))
  refine ⟨S, Finset.subset_union_right, hS, ?_, ?_⟩
  · intro r hr q
    obtain ⟨p, hp, hnear⟩ := hcone r hr q
    exact ⟨p, Finset.mem_union_left P hp, hnear⟩
  · filter_upwards [Ioc_mem_nhdsGT hd, hdomains, hpairs] with rho hrho hdom hpair
    refine ⟨hdom, ?_, ?_, hpair⟩
    · intro i r hr hri
      obtain ⟨p, hp, hnear⟩ := hcover rho hrho i r hr hri
      exact ⟨p, Finset.mem_union_left P hp, hnear⟩
    · intro p hp
      rw [hrad p.1 (rho * p.2) (hdom p hp), mul_div_cancel_left₀ _ hrho.1.ne']

end

structure PuncturedConeApproximation {M : Type u} [MetricSpace M]
    (q : UniformSpace.Completion M) (r : ℝ) where
  radius_pos : 0 < r
  ray : {x : M // dist (x : UniformSpace.Completion M) q ∈ Ioo 0 (r / 3)} → C(ℝ, UniformSpace.Completion M)
  ray_start : ∀ i, ray i 0 = q
  ray_end : ∀ i, ray i (dist (i.val : UniformSpace.Completion M) q) = (i.val : UniformSpace.Completion M)
  ray_minimizing : ∀ i, ∀ s ∈ Icc 0 (dist (i.val : UniformSpace.Completion M) q),
    ∀ t ∈ Icc 0 (dist (i.val : UniformSpace.Completion M) q), dist (ray i s) (ray i t) = |s - t|
  angles : DifferentialGeometry.Topology.MetricSpace.AngleKernel {x : M // dist (x : UniformSpace.Completion M) q ∈ Ioo 0 (r / 3)}
  angle_eq : ∀ i j, angles.angle i j = limitingRadialAngle
    (fun x => dist (x.val : UniformSpace.Completion M) q) (fun i => ray i) i j
  directions_totallyBounded : let _ := angles.metricSpace
    TotallyBounded (univ : Set (Quotient angles.setoid))
  approximation : let _ := angles.metricSpace
    ∀ a b eps : ℝ, 0 < a → a ≤ b → 0 < eps →
      ∀ F : Finset ({x : M // dist (x : UniformSpace.Completion M) q ∈ Ioo 0 (r / 3)} × ℝ),
      (∀ p ∈ F, p.2 ∈ Icc a b) →
      ∃ S : Finset ({x : M // dist (x : UniformSpace.Completion M) q ∈ Ioo 0 (r / 3)} × ℝ),
        F ⊆ S ∧ (∀ p ∈ S, p.2 ∈ Icc a b) ∧
        (∀ t ∈ Icc a b, ∀ z : UniformSpace.Completion (Quotient angles.setoid),
          ∃ p ∈ S, Metric.coneDistance (t, z)
            (p.2, (angles.classOf p.1 : UniformSpace.Completion (Quotient angles.setoid))) < eps) ∧
        ∀ᶠ rho in 𝓝[>] (0 : ℝ),
          (∀ p ∈ S, rho * p.2 ∈ Ioc 0 (dist (p.1.val : UniformSpace.Completion M) q)) ∧
          (∀ p ∈ S, ray p.1 (rho * p.2) ∈ range (fun x : M => (x : UniformSpace.Completion M)) ∧
            dist q (ray p.1 (rho * p.2)) / rho = p.2) ∧
          (∀ x : M, dist (x : UniformSpace.Completion M) q / rho ∈ Icc a b →
            ∃ p ∈ S, dist (x : UniformSpace.Completion M) (ray p.1 (rho * p.2)) / rho < eps) ∧
          ∀ p ∈ S, ∀ z ∈ S,
            |Metric.coneDistance (p.2, (angles.classOf p.1 : UniformSpace.Completion (Quotient angles.setoid)))
              (z.2, (angles.classOf z.1 : UniformSpace.Completion (Quotient angles.setoid))) -
              dist (ray p.1 (rho * p.2)) (ray z.1 (rho * z.2)) / rho| < eps

theorem PuncturedConeApproximation.compact_directions {M : Type u} [MetricSpace M]
    {q : UniformSpace.Completion M} {r : ℝ} (C : PuncturedConeApproximation q r) :
    let _ := C.angles.metricSpace
    CompactSpace (UniformSpace.Completion (Quotient C.angles.setoid)) := by
  let _ := C.angles.metricSpace
  exact Metric.compactSpace_completion_of_totallyBounded C.directions_totallyBounded

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

private theorem exists_punctured_annulus_cone_approximation_data
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (hsec : HasNonnegativeSectionalCurvature g)
    {q : UniformSpace.Completion M}
    (hq : q ∉ range (fun x : M => (x : UniformSpace.Completion M)))
    {r : ℝ} (hr : 0 < r) (hcompact : IsCompact (Metric.closedBall q r))
    (hcover : Metric.closedBall q r ⊆ insert q (range (fun x : M => (x : UniformSpace.Completion M))))
    (havoid : ∀ (beta : ℝ → UniformSpace.Completion M) (u v w : ℝ), u < v → v < w →
      (∀ s ∈ Icc u w, ∀ t ∈ Icc u w, dist (beta s) (beta t) = |s - t|) → beta v ≠ q)
    (hdir : ∀ {ι : Type u} (L : ι → ℝ) (gamma : ι → C(ℝ, UniformSpace.Completion M)),
      (∀ i, 0 < L i) → (∀ i, L i < r / 3) → (∀ i, gamma i 0 = q) →
      (∀ i, ∀ s ∈ Icc 0 (L i), ∀ t ∈ Icc 0 (L i), dist (gamma i s) (gamma i t) = |s - t|) →
      ∃ K : DifferentialGeometry.Topology.MetricSpace.AngleKernel ι, (∀ i j, K.angle i j = limitingRadialAngle L (fun i => gamma i) i j) ∧
        let _ := K.metricSpace
        TotallyBounded (univ : Set (Quotient K.setoid))) :
    let P := {x : M // dist (x : UniformSpace.Completion M) q ∈ Ioo 0 (r / 3)}
    let L (x : P) := dist (x.val : UniformSpace.Completion M) q
    ∃ gamma : P → C(ℝ, UniformSpace.Completion M),
      (∀ i, gamma i 0 = q) ∧ (∀ i, gamma i (L i) = (i.val : UniformSpace.Completion M)) ∧
      (∀ i, ∀ s ∈ Icc 0 (L i), ∀ t ∈ Icc 0 (L i), dist (gamma i s) (gamma i t) = |s - t|) ∧
      ∃ K : DifferentialGeometry.Topology.MetricSpace.AngleKernel P,
        (∀ i j, K.angle i j = limitingRadialAngle L (fun i => gamma i) i j) ∧
        let _ := K.metricSpace
        TotallyBounded (univ : Set (Quotient K.setoid)) ∧
        CompactSpace (UniformSpace.Completion (Quotient K.setoid)) ∧
        ∀ a b eps : ℝ, 0 < a → a ≤ b → 0 < eps →
          ∀ F : Finset (P × ℝ), (∀ p ∈ F, p.2 ∈ Icc a b) →
          ∃ S : Finset (P × ℝ), F ⊆ S ∧ (∀ p ∈ S, p.2 ∈ Icc a b) ∧
            (∀ t ∈ Icc a b, ∀ z : UniformSpace.Completion (Quotient K.setoid),
              ∃ p ∈ S, Metric.coneDistance (t, z)
                (p.2, (K.classOf p.1 : UniformSpace.Completion (Quotient K.setoid))) < eps) ∧
            ∀ᶠ rho in 𝓝[>] (0 : ℝ),
              (∀ p ∈ S, rho * p.2 ∈ Ioc 0 (L p.1)) ∧
              (∀ p ∈ S, gamma p.1 (rho * p.2) ∈ range (fun x : M => (x : UniformSpace.Completion M)) ∧
                dist q (gamma p.1 (rho * p.2)) / rho = p.2) ∧
              (∀ x : M, dist (x : UniformSpace.Completion M) q / rho ∈ Icc a b →
                ∃ p ∈ S, dist (x : UniformSpace.Completion M) (gamma p.1 (rho * p.2)) / rho < eps) ∧
              ∀ p ∈ S, ∀ z ∈ S,
                |Metric.coneDistance (p.2, (K.classOf p.1 : UniformSpace.Completion (Quotient K.setoid)))
                  (z.2, (K.classOf z.1 : UniformSpace.Completion (Quotient K.setoid))) -
                  dist (gamma p.1 (rho * p.2)) (gamma z.1 (rho * z.2)) / rho| < eps := by
  classical
  let P := {x : M // dist (x : UniformSpace.Completion M) q ∈ Ioo 0 (r / 3)}
  let L (x : P) := dist (x.val : UniformSpace.Completion M) q
  change ∃ gamma : P → C(ℝ, UniformSpace.Completion M), _
  have hseg (x : P) := exists_radial_segment_of_isCompact_closedBall g hmetric hcompact
    x.val (x.property.2.trans (by linarith))
  choose gamma hzero hend hmin using hseg
  have hL (x : P) : 0 < L x := x.property.1
  have hLr (x : P) : L x < r / 3 := x.property.2
  have hrad : IsRadialFamily q L (fun i => gamma i) := by
    intro i s hs
    simpa only [hzero, sub_zero, abs_of_pos hs.1, dist_comm q] using
      hmin i s ⟨hs.1.le, hs.2⟩ 0 ⟨le_rfl, (hL i).le⟩
  obtain ⟨K, hK, htb⟩ := hdir L gamma hL hLr hzero hmin
  let _ := K.metricSpace
  have hmono (i j : P) := radialComparisonAngle_nonincreasing_of_completion_segments
    g hmetric hsec hq hcompact hcover havoid hL hLr hzero hmin i j
  refine ⟨gamma, hzero, hend, hmin, K, hK, htb,
    Metric.compactSpace_completion_of_totallyBounded htb, ?_⟩
  intro a b eps ha hab heps F hF
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨S, hFS, hS, hcone, happrox⟩ := exists_finset_radial_cone_approximation hrad hL
    (fun i s hs t ht => hmin i s ⟨hs.1.le, hs.2⟩ t ⟨ht.1.le, ht.2⟩)
    hmono K hK htb ha hab heps F hF
  refine ⟨S, hFS, hS, hcone, ?_⟩
  filter_upwards [happrox, Ioc_mem_nhdsGT (show 0 < r / (6 * b) by positivity)] with rho happ hrho
  obtain ⟨hdom, hsource, hradial, hpair⟩ := happ
  refine ⟨hdom, ?_, ?_, hpair⟩
  · intro p hp
    refine ⟨?_, hradial p hp⟩
    have hs := hdom p hp
    have hdist : dist (gamma p.1 (rho * p.2)) q = rho * p.2 := by
      rw [dist_comm]
      exact hrad p.1 _ hs
    have hball : gamma p.1 (rho * p.2) ∈ Metric.closedBall q r := by
      rw [Metric.mem_closedBall, hdist]
      exact hs.2.trans ((hLr p.1).le.trans (by linarith))
    rcases mem_insert_iff.mp (hcover hball) with hz | hz
    · rw [hz, dist_self] at hdist
      exact False.elim (hs.1.ne hdist)
    · exact hz
  · intro x hx
    have hxpos : 0 < dist (x : UniformSpace.Completion M) q :=
      dist_pos.mpr (fun h => hq ⟨x, h⟩)
    have hxr : dist (x : UniformSpace.Completion M) q < r / 3 := by
      have hle := (div_le_iff₀ hrho.1).mp hx.2
      have hscale := mul_le_mul_of_nonneg_right hrho.2 hb.le
      have heq : r / (6 * b) * b = r / 6 := by field_simp
      rw [heq] at hscale
      linarith only [hle, hscale, hr]
    let i : P := ⟨x, hxpos, hxr⟩
    have hparam : rho * (dist (x : UniformSpace.Completion M) q / rho) = L i := by
      dsimp only [L, i]
      field_simp [hrho.1.ne']
    obtain ⟨p, hp, hnear⟩ := hsource i (dist (x : UniformSpace.Completion M) q / rho) hx hparam.le
    refine ⟨p, hp, ?_⟩
    rw [hparam, hend] at hnear
    exact hnear

theorem exists_punctured_annulus_cone_approximation
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (hsec : HasNonnegativeSectionalCurvature g)
    {q : UniformSpace.Completion M}
    (hq : q ∉ range (fun x : M => (x : UniformSpace.Completion M)))
    {r : ℝ} (hr : 0 < r) (hcompact : IsCompact (Metric.closedBall q r))
    (hcover : Metric.closedBall q r ⊆ insert q (range (fun x : M => (x : UniformSpace.Completion M))))
    (havoid : ∀ (beta : ℝ → UniformSpace.Completion M) (u v w : ℝ), u < v → v < w →
      (∀ s ∈ Icc u w, ∀ t ∈ Icc u w, dist (beta s) (beta t) = |s - t|) → beta v ≠ q)
    (hdir : ∀ {ι : Type u} (L : ι → ℝ) (gamma : ι → C(ℝ, UniformSpace.Completion M)),
      (∀ i, 0 < L i) → (∀ i, L i < r / 3) → (∀ i, gamma i 0 = q) →
      (∀ i, ∀ s ∈ Icc 0 (L i), ∀ t ∈ Icc 0 (L i), dist (gamma i s) (gamma i t) = |s - t|) →
      ∃ K : DifferentialGeometry.Topology.MetricSpace.AngleKernel ι, (∀ i j, K.angle i j = limitingRadialAngle L (fun i => gamma i) i j) ∧
        let _ := K.metricSpace
        TotallyBounded (univ : Set (Quotient K.setoid))) :
    Nonempty (PuncturedConeApproximation q r) := by
  obtain ⟨gamma, hzero, hend, hmin, K, hK, htb, _, happrox⟩ :=
    exists_punctured_annulus_cone_approximation_data g hmetric hsec hq hr hcompact hcover havoid hdir
  exact ⟨{ radius_pos := hr
           ray := gamma
           ray_start := hzero
           ray_end := hend
           ray_minimizing := hmin
           angles := K
           angle_eq := hK
           directions_totallyBounded := htb
           approximation := happrox }⟩

end DifferentialGeometry.Toponogov
