module

public import DifferentialGeometry.Analysis.InnerProductSpace.HemispherePacking
public import DifferentialGeometry.Geometry.Comparison.AngularObstruction
public import DifferentialGeometry.Geometry.Comparison.EuclideanTangentDirections
public import DifferentialGeometry.Geometry.Comparison.GermCurvatureIndependence
public import DifferentialGeometry.Geometry.Comparison.LocalDenseEuclideanTangents
public import DifferentialGeometry.Geometry.Comparison.ModelAngleContinuity

@[expose] public section

set_option autoImplicit false

open Set Metric Real
open scoped NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

open Set Metric Filter
open _root_.Topology

variable {X ι : Type*} [MetricSpace X] [Finite ι] {q : X} [HasAnglesAt q]

theorem exists_common_shortening_angle_pattern
    {κ ε S : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (hS : 0 < S)
    (ξ : ι → SpaceOfDirections q) (b : ι → ι → ℝ)
    (hsep : ∀ i j, i ≠ j → b i j < dist (ξ i) (ξ j)) :
    ∃ (σ : ι → GeodesicRepresentative q) (s θ : ℝ),
      0 < s ∧ s < S ∧ 0 < θ ∧
      (∀ i, dist (ξ i) (σ i).direction < ε) ∧
      (∀ i, s ≤ (σ i).length) ∧ (∀ i, dist q ((σ i).path s) = s) ∧
      (∀ i j, i ≠ j → b i j + 6 * θ < dist (σ i).direction (σ j).direction) ∧
      (∀ i j, i ≠ j → b i j + 5 * θ <
        comparisonAngleNegCurvature κ (dist q ((σ i).path s))
          (dist q ((σ j).path s)) (dist ((σ i).path s) ((σ j).path s))) ∧
      ∀ cap : ℝ, 0 < cap → ∃ ρ : ℝ, 0 < ρ ∧ ρ < s / 8 ∧ ρ < cap ∧
        (∀ x ∈ ball q ρ, ∀ i, s / 2 < dist x ((σ i).path s)) ∧
        ∀ x ∈ ball q ρ, ∀ i j, i ≠ j → b i j + 4 * θ <
          comparisonAngleNegCurvature κ (dist x ((σ i).path s))
            (dist x ((σ j).path s)) (dist ((σ i).path s) ((σ j).path s)) := by
  have hmargin : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ i j : ι, i ≠ j →
      b i j + 8 * θ < dist (ξ i) (ξ j) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ h => (h hij).elim)
    have ht : Tendsto (fun θ : ℝ => b i j + 8 * θ)
        (𝓝[>] (0 : ℝ)) (𝓝 (b i j)) := by
      have hc : Continuous (fun θ : ℝ => b i j + 8 * θ) :=
        continuous_const.add (continuous_const.mul continuous_id)
      have hc0 : ContinuousAt (fun θ : ℝ => b i j + 8 * θ) 0 := hc.continuousAt
      have ht0 : Tendsto (fun θ : ℝ => b i j + 8 * θ)
          (𝓝[>] (0 : ℝ)) (𝓝 (b i j + 8 * 0)) :=
        hc0.tendsto.mono_left nhdsWithin_le_nhds
      simpa using ht0
    filter_upwards [ht.eventually (eventually_lt_nhds (hsep i j hij))] with θ h _ using h
  have hεev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Ioo 0 ε := Ioo_mem_nhdsGT hε
  obtain ⟨θ, hθε, hmarginθ⟩ := (hεev.and hmargin).exists
  choose σ hσ using fun i => (ξ i).exists_representative_dist_lt hθε.1
  have hdir (i j : ι) (hij : i ≠ j) :
      b i j + 6 * θ < dist (σ i).direction (σ j).direction := by
    have h₁ := dist_triangle (ξ i) (σ i).direction (ξ j)
    have h₂ := dist_triangle (σ i).direction (σ j).direction (ξ j)
    rw [dist_comm (σ j).direction (ξ j)] at h₂
    linarith [hσ i, hσ j, hmarginθ i j hij]
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i : ι, s ≤ (σ i).length := by
    apply eventually_all.mpr
    intro i
    filter_upwards [Ioc_mem_nhdsGT (σ i).length_pos] with s hs using hs.2
  have hcomp : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i j : ι, i ≠ j →
      b i j + 5 * θ < comparisonAngleNegCurvature κ s s
        (dist ((σ i).path s) ((σ j).path s)) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ h => (h hij).elim)
    have hlim := (σ i).tendsto_comparisonAngleNegCurvature_dist_direction (σ j) hκ
    have hdiag : Tendsto (fun s : ℝ => (s, s)) (𝓝[>] (0 : ℝ))
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) := tendsto_id.prodMk tendsto_id
    have hlim' : Tendsto (fun s : ℝ => comparisonAngleNegCurvature κ s s
        (dist ((σ i).path s) ((σ j).path s))) (𝓝[>] (0 : ℝ))
        (𝓝 (dist (σ i).direction (σ j).direction)) := by
      simpa only [Function.comp_def] using hlim.comp hdiag
    have hlt : b i j + 5 * θ < dist (σ i).direction (σ j).direction :=
      (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num : (5 : ℝ) < 6) hθε.1)
        (b i j)).trans (hdir i j hij)
    filter_upwards [hlim'.eventually (eventually_gt_nhds hlt)] with s hs _ using hs
  have hSev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 S := Ioo_mem_nhdsGT hS
  obtain ⟨s, hs, hsr, hsc⟩ := (hSev.and (hsmall.and hcomp)).exists
  have hrad (i : ι) : dist q ((σ i).path s) = s :=
    (σ i).dist_base_path ⟨hs.1.le, hsr i⟩
  refine ⟨σ, s, θ, hs.1, hs.2, hθε.1, (fun i => (hσ i).trans hθε.2),
    hsr, hrad, hdir, ?_, ?_⟩
  · intro i j hij
    rw [hrad i, hrad j]
    exact hsc i j hij
  · intro cap hcap
    have hne (i : ι) : q ≠ (σ i).path s := dist_pos.mp (by rw [hrad]; exact hs.1)
    have hcont (i j : ι) : ContinuousAt (fun x => comparisonAngleNegCurvature κ
        (dist x ((σ i).path s)) (dist x ((σ j).path s))
        (dist ((σ i).path s) ((σ j).path s))) q := by
      by_cases hk : κ = 0
      · subst κ
        simp only [comparisonAngleNegCurvature_zero]
        exact tendsto_comparisonAngle (a0 := dist q ((σ i).path s))
          (b0 := dist q ((σ j).path s))
          ((continuous_id.dist continuous_const).continuousAt.tendsto)
          ((continuous_id.dist continuous_const).continuousAt.tendsto)
          tendsto_const_nhds (dist_pos.mpr (hne i)) (dist_pos.mpr (hne j))
      · exact tendsto_comparisonAngleNegCurvature_of_pos (lt_of_le_of_ne hκ (Ne.symm hk))
          ((continuous_id.dist continuous_const).continuousAt.tendsto)
          ((continuous_id.dist continuous_const).continuousAt.tendsto) tendsto_const_nhds
          (dist_pos.mpr (hne i)) (dist_pos.mpr (hne j))
    have hev : ∀ᶠ x in 𝓝 q, ∀ i j, i ≠ j → b i j + 4 * θ <
        comparisonAngleNegCurvature κ (dist x ((σ i).path s))
          (dist x ((σ j).path s)) (dist ((σ i).path s) ((σ j).path s)) := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      by_cases hij : i = j
      · exact Eventually.of_forall (fun _ h => (h hij).elim)
      have hbase : b i j + 4 * θ < comparisonAngleNegCurvature κ
          (dist q ((σ i).path s)) (dist q ((σ j).path s))
          (dist ((σ i).path s) ((σ j).path s)) := by
        rw [hrad i, hrad j]
        exact (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num : (4 : ℝ) < 5)
          hθε.1) (b i j)).trans (hsc i j hij)
      exact ((tendsto_order.mp (hcont i j)).1 _ hbase).mono (fun _ h _ => h)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
    let ρ := min (r / 2) (min (s / 16) (cap / 2))
    have hs0 : 0 < s := hs.1
    have hρ : 0 < ρ := lt_min (div_pos hr (by norm_num))
      (lt_min (div_pos hs0 (by norm_num)) (div_pos hcap (by norm_num)))
    have hρr : ρ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
    have hρs : ρ ≤ s / 16 := (min_le_right _ _).trans (min_le_left _ _)
    have hρcap : ρ ≤ cap / 2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨ρ, hρ, by linarith, lt_of_le_of_lt hρcap (half_lt_self hcap), ?_, ?_⟩
    · intro x hx i
      have hx' : dist x q < ρ := hx
      have ht := dist_triangle q x ((σ i).path s)
      rw [hrad, dist_comm q x] at ht
      linarith
    · intro x hx
      exact hball (by exact (show dist x q < ρ from hx).trans hρr)

end DifferentialGeometry.Geometry.Comparison.Toponogov

namespace Metric.TangentCone

theorem angularObstruction_of_pointed_isometry
    {X E : Type*} [MetricSpace X] {p : X} [HasAnglesAt p]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module.Finite ℝ E]
    (e : TangentCone p ≃ᵢ E) (he : e EuclideanCone.tip = 0)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2) :
    AngularObstruction (SpaceOfDirections p) (Module.finrank ℝ E) θ := by
  rintro ⟨ξ, ζ, hζ, hξ⟩
  have hcard := InnerProductGeometry.card_le_finrank_of_angle_separation
    (fun i => (unitVector e he (ζ i)).val) (unitVector e he ξ).val
    (unitVector e he ξ).property (fun i => (unitVector e he (ζ i)).property) hθ hθpi
    (fun i => by rw [angle_unitVector]; exact hξ i)
    (fun i j hij => by rw [angle_unitVector]; exact hζ i j hij)
  rw [Fintype.card_fin] at hcard
  omega

end Metric.TangentCone

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_local_integer_dimH_and_angularObstruction_of_intrinsic_eight_comparison_and_dimH
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (p : X) {R : ℝ} (hR : 0 < R) {n : ℕ}
    (hdim : dimH (ball p (8 * R)) ≤ n)
    (hlocal : ∀ z : ball p (8 * R), ∃ Ω : Set (ball p (8 * R)),
      @IsOpen (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)).toUniformSpace.toTopologicalSpace Ω ∧
      @fourPointComparison (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)) 1 Ω ∧ z ∈ Ω) :
    ∃ m : ℕ, m ≤ n ∧ dimH (closedBall p R) = m ∧
      (∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ ball p (R / 2) → dimH V = m) ∧
      (∀ (q : X) (hq : q ∈ ball p (R / 2)),
        letI : HasAnglesAt q := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
          (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal
          (by change dist q p < 8 * R; have hh : dist q p < R / 2 := hq; linarith)
        dimH (univ : Set (TangentCone q)) = m) ∧
      ∀ (q : X) (hq : q ∈ ball p (R / 2)),
        letI : HasAnglesAt q := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
          (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal
          (by change dist q p < 8 * R; have hh : dist q p < R / 2 := hq; linarith)
        ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi / 2 →
          AngularObstruction (SpaceOfDirections q) m θ := by
  classical
  obtain ⟨m, hmn, hclosed, hopen, htangent, S, _, hDS, hregular⟩ :=
    exists_dense_euclidean_tangents_of_intrinsic_eight_comparison_and_dimH
      hcurves p hR hdim hlocal
  let : LocallyCompactSpace (ball p (8 * R)) :=
    locallyCompactSpace_ball_of_intrinsic_local_comparison_and_dimH hcurves p
      (by positivity : 0 < 8 * R) hdim hlocal
  refine ⟨m, hmn, hclosed, hopen, htangent, ?_⟩
  intro q hq
  let : HasAnglesAt q := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
    (by positivity : 0 < 8 * R) (zero_le_one : (0 : ℝ) ≤ 1) hlocal
    (by change dist q p < 8 * R; have hh : dist q p < R / 2 := hq; linarith only [hh, hR])
  intro θ hθ hθpi
  rintro ⟨ξ, ζ, hζ, hξ⟩
  let χ : Option (Fin (m + 1)) → SpaceOfDirections q := fun i => i.elim ξ ζ
  let b : Option (Fin (m + 1)) → Option (Fin (m + 1)) → ℝ := fun i j =>
    match i, j with
    | some _, some _ => Real.pi / 2 + θ
    | _, _ => Real.pi / 2 - θ
  have hsep : ∀ i j, i ≠ j → b i j < dist (χ i) (χ j) := by
    rintro (_ | i) (_ | j) hij
    · exact (hij rfl).elim
    · exact hξ j
    · simpa only [χ, Option.elim, dist_comm] using hξ i
    · exact hζ i j (fun h => hij (congrArg some h))
  obtain ⟨σ, s, η, hs, hsR, hη, _, _, hrad, _, _, hstable⟩ :=
    exists_common_shortening_angle_pattern (zero_le_one : (0 : ℝ) ≤ 1)
      zero_lt_one (by positivity : 0 < R / 2) χ b hsep
  let a : Option (Fin (m + 1)) → X := fun i => (σ i).path s
  have haR (i : Option (Fin (m + 1))) : a i ∈ ball p R := by
    have htri := dist_triangle (a i) q p
    have hd : dist (a i) q = s := by rw [dist_comm]; exact hrad i
    rw [hd] at htri
    change dist (a i) p < R
    have hqp : dist q p < R / 2 := hq
    linarith only [htri, hsR, hqp]
  obtain ⟨ρ, hρ, _, _, haway, hnear⟩ := hstable (R / 2) (by positivity)
  obtain ⟨u, huS, hu⟩ := hDS.exists_mem_open
    (isOpen_ball : IsOpen (ball (⟨q, hq⟩ : ball p (R / 2)) ρ))
    ⟨⟨q, hq⟩, mem_ball_self hρ⟩
  have huq : u.val ∈ ball q ρ := hu
  let : HasAnglesAt u.val := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
    (by positivity : 0 < 8 * R) (zero_le_one : (0 : ℝ) ≤ 1) hlocal
    (by change dist u.val p < 8 * R
        have hh : dist u.val p < R / 2 := u.property
        linarith only [hh, hR])
  obtain ⟨e, he⟩ := hregular u huS
  have hne (i : Option (Fin (m + 1))) : u.val ≠ a i :=
    dist_pos.mp (lt_trans (half_pos hs) (haway u.val huq i))
  obtain ⟨τ, _, hbound⟩ := exists_endpoint_representatives_of_intrinsic_eight_comparison
    hcurves p hR hlocal u.property a haR hne
  have hobs : AngularObstruction (SpaceOfDirections u.val) m θ := by
    simpa only [finrank_euclideanSpace_fin] using
      TangentCone.angularObstruction_of_pointed_isometry e he hθ hθpi
  apply hobs
  refine ⟨(τ none).direction, (fun i => (τ (some i)).direction), ?_, ?_⟩
  · intro i j hij
    have hc := hnear u.val huq (some i) (some j)
      (fun h => hij (Option.some.inj h))
    have hb := hbound (some i) (some j)
    change Real.pi / 2 + θ + 4 * η < comparisonAngleNegCurvature 1
      (dist u.val (a (some i))) (dist u.val (a (some j)))
      (dist (a (some i)) (a (some j))) at hc
    exact (by linarith only [hc, hη] : Real.pi / 2 + θ < comparisonAngleNegCurvature 1
      (dist u.val (a (some i))) (dist u.val (a (some j)))
      (dist (a (some i)) (a (some j)))).trans_le hb
  · intro j
    have hc := hnear u.val huq none (some j) (by simp)
    have hb := hbound none (some j)
    change Real.pi / 2 - θ + 4 * η < comparisonAngleNegCurvature 1
      (dist u.val (a none)) (dist u.val (a (some j)))
      (dist (a none) (a (some j))) at hc
    exact (by linarith only [hc, hη] : Real.pi / 2 - θ < comparisonAngleNegCurvature 1
      (dist u.val (a none)) (dist u.val (a (some j)))
      (dist (a none) (a (some j)))).trans_le hb

end DifferentialGeometry.Geometry.Comparison.Toponogov
