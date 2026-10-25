import Mathlib.Topology.EMetricSpace.Lipschitz
import DifferentialGeometry.Topology.MetricSpace.CompactMinimizingCurve
import DifferentialGeometry.Topology.MetricSpace.SegmentConcatenation
import DifferentialGeometry.Topology.SphereSeparation.ComplementPair

set_option autoImplicit false

open Set
open scoped Topology ENNReal NNReal

namespace Metric

theorem exists_mem_separator_of_continuousOn
    {X : Type*} [TopologicalSpace X]
    {A : Type*} [TopologicalSpace A] (U : TopologicalSpace.Opens X) (e : A ≃ₜ U)
    {S : Set A} (d : DifferentialGeometry.Topology.SphereSeparation.ComplementPair S)
    (a b : A) {γ : ℝ → X} {L : ℝ} (hL : 0 ≤ L)
    (hγ0 : γ 0 = e a) (hγL : γ L = e b)
    (hγcont : ContinuousOn γ (Icc 0 L))
    (hγU : ∀ t ∈ Icc 0 L, γ t ∈ U)
    (ha : a ∈ d.left) (hb : b ∈ d.right) :
    ∃ t ∈ Icc 0 L, γ t ∈ (fun z => (e z : X)) '' S := by
  let G : Icc 0 L → U := fun t => ⟨γ t, hγU t t.property⟩
  have hcont : Continuous (fun t : Icc 0 L => γ t) := by
    rw [continuousOn_iff_continuous_domRestrict] at hγcont
    change Continuous (γ ∘ (Subtype.val : Icc 0 L → ℝ)) at hγcont
    exact hγcont
  have hGc : Continuous G := by
    apply Continuous.subtype_mk
    exact hcont
  let lifted : Icc 0 L → A := fun t => e.symm (G t)
  have hlifted : Continuous lifted := e.symm.continuous.comp hGc
  have hG0 : G ⟨0, by constructor <;> linarith⟩ = e a := by
    apply Subtype.ext
    simp [G, hγ0]
  have hGL : G ⟨L, by constructor <;> linarith⟩ = e b := by
    apply Subtype.ext
    simp [G, hγL]
  have hstart : lifted ⟨0, by constructor <;> linarith⟩ = a := by
    apply e.injective
    rw [e.apply_symm_apply, hG0]
  have hend : lifted ⟨L, by constructor <;> linarith⟩ = b := by
    apply e.injective
    rw [e.apply_symm_apply, hGL]
  let liftedR : ℝ → A := fun t => if h : t ∈ Icc 0 L then lifted ⟨t, h⟩ else a
  have hliftedR : ContinuousOn liftedR (Icc 0 L) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (liftedR ∘ (Subtype.val : Icc 0 L → ℝ))
    have h_eq : (liftedR ∘ (Subtype.val : Icc 0 L → ℝ)) = lifted := by
      funext t
      dsimp [Function.comp, liftedR]
      rw [dite_eq_left t.property]
    rw [h_eq]
    exact hlifted
  have hcross : ∃ t ∈ Icc 0 L, liftedR t ∈ S := by
    by_contra hnone
    have havoid : liftedR '' Icc 0 L ⊆ Sᶜ := by
      rintro z ⟨t, ht, rfl⟩ hS
      exact hnone ⟨t, ht, hS⟩
    rcases d.subset_left_or_subset_right
      (isPreconnected_Icc.image liftedR hliftedR) havoid with hl | hr
    · have hLmem : L ∈ Icc 0 L := ⟨hL, le_rfl⟩
      have hLval : liftedR L = b := by
        dsimp [liftedR]
        rw [dite_eq_left hLmem]
        exact hend
      exact disjoint_left.mp d.disjoint (hLval ▸ hl ⟨L, hLmem, rfl⟩) hb
    · have h0mem : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL⟩
      have h0val : liftedR 0 = a := by
        dsimp [liftedR]
        rw [dite_eq_left h0mem]
        exact hstart
      exact disjoint_left.mp d.disjoint ha (h0val ▸ hr ⟨0, h0mem, rfl⟩)
  obtain ⟨t, ht, htS⟩ := hcross
  have htval : liftedR t = lifted ⟨t, ht⟩ := by
    dsimp [liftedR]
    rw [dite_eq_left ht]
  refine ⟨t, ht, ?_⟩
  refine ⟨lifted ⟨t, ht⟩, htval ▸ htS, ?_⟩
  change (e (lifted ⟨t, ht⟩) : X) = γ t
  rw [show e (lifted ⟨t, ht⟩) = G ⟨t, ht⟩ by exact e.apply_symm_apply (G ⟨t, ht⟩)]

theorem exists_minimizing_segment_meeting_separator
    {X : Type*} [MetricSpace X]
    (hX : ∀ x y : X, ∀ ε : ℝ, 0 < ε →
      ∃ γ : ℝ → X, ContinuousOn γ (Icc (0 : ℝ) 1) ∧ γ 0 = x ∧ γ 1 = y ∧
        ∀ a, a ∈ Icc (0 : ℝ) 1 → ∀ b, b ∈ Icc (0 : ℝ) 1 → a ≤ b →
          dist (γ a) (γ b) ≤ (b - a) * (dist x y + ε))
    {A : Type*} [TopologicalSpace A] (U : TopologicalSpace.Opens X) (e : A ≃ₜ U)
    {S : Set A} (d : DifferentialGeometry.Topology.SphereSeparation.ComplementPair S)
    (o : X) (a b : A) (ha : a ∈ d.left) (hb : b ∈ d.right) {R : ℝ} (_hR : 0 ≤ R)
    (hdistA : dist o (e a) ≤ R) (hdistB : dist o (e b) ≤ R)
    (hcompact : IsCompact (Metric.closedBall o (3 * R + 1)))
    (hcapture : Metric.closedBall o (3 * R) ⊆ U) :
    ∃ γ : ℝ → X, γ 0 = e a ∧ γ (dist (e a) (e b)) = e b ∧
      (∀ t ∈ Icc 0 (dist (e a) (e b)), γ t ∈ Metric.closedBall o (3 * R)) ∧
      (∀ s ∈ Icc 0 (dist (e a) (e b)), ∀ t ∈ Icc 0 (dist (e a) (e b)),
        dist (γ s) (γ t) = |s - t|) ∧
      ∃ t ∈ Icc 0 (dist (e a) (e b)), γ t ∈ (fun z => (e z : X)) '' S := by
  let aX : X := e a
  let bX : X := e b
  let L := dist aX bX
  have hL : 0 ≤ L := dist_nonneg
  have hAB : L ≤ 2 * R := by
    have h := dist_triangle aX o bX
    rw [dist_comm aX o] at h
    dsimp [L]
    linarith [h, hdistA, hdistB]
  have hcurves : ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = e a ∧ c 1 = e b ∧
        (∀ t, c t ∈ Metric.closedBall o (3 * R + 1)) ∧
        eVariationOn c univ < ENNReal.ofReal (L + ε) := by
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    obtain ⟨c, hc, hc0, hc1, hcseg⟩ := hX aX bX δ hδ
    let c' : unitInterval → X := fun t => c t
    have hc' : Continuous c' := hc.comp_continuous continuous_subtype_val (fun t => t.property)
    have hc0' : c' 0 = e a := by simpa [c'] using hc0
    have hc1' : c' 1 = e b := by simpa [c'] using hc1
    have hmem : ∀ t : unitInterval, c' t ∈ Metric.closedBall o (3 * R + 1) := by
      intro t
      have ht0 : (0 : ℝ) ≤ t := t.property.1
      have ht1 : (t : ℝ) ≤ 1 := t.property.2
      have hstep := hcseg 0 (by norm_num) t t.property ht0
      rw [hc0] at hstep
      have hd0 : dist (c t) aX ≤ L + δ := by
        rw [dist_comm]
        exact hstep.trans (by
          rw [sub_zero]
          have hle := mul_le_of_le_one_left (by positivity : (0 : ℝ) ≤ L + δ) ht1
          simpa [L] using hle)
      have hone : dist (c t) o ≤ 3 * R + 1 := by
        calc
          dist (c t) o ≤ dist (c t) aX + dist aX o := dist_triangle _ _ _
          _ ≤ (L + δ) + R := add_le_add hd0 (by simpa [dist_comm] using hdistA)
          _ ≤ 3 * R + 1 := by
            have hδhalf : δ ≤ 1 / 2 := min_le_right _ _
            linarith
      simpa [c', Metric.mem_closedBall] using hone
    let C : ℝ≥0 := ⟨L + δ, by positivity⟩
    have hLip : LipschitzOnWith C c' univ := by
      intro s hs t ht
      have hs' : (0 : ℝ) ≤ s := s.property.1
      have ht' : (t : ℝ) ≤ 1 := t.property.2
      rcases le_total (s : ℝ) (t : ℝ) with hst | hts
      · have hbound := hcseg s s.property t t.property hst
        have hd : dist (c s) (c t) ≤ (L + δ) * ((t : ℝ) - s) := by
          have h1 : dist (c s) (c t) ≤ ((t : ℝ) - s) * (L + δ) := by
            simpa [L] using hbound
          have h2 : ((t : ℝ) - s) * (L + δ) ≤ (L + δ) * ((t : ℝ) - s) := by
            rw [mul_comm]
          exact h1.trans h2
        calc
          edist (c' s) (c' t) = ENNReal.ofReal (dist (c s) (c t)) := edist_dist _ _
          _ ≤ ENNReal.ofReal ((L + δ) * ((t : ℝ) - s)) := ENNReal.ofReal_le_ofReal hd
          _ = (C : ℝ≥0∞) * edist s t := by
            rw [edist_dist, Subtype.dist_eq, Real.dist_eq,
              abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
            rw [show (C : ℝ≥0∞) = ENNReal.ofReal (L + δ) by
              rw [ENNReal.coe_nnreal_eq]
              rfl]
            rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ L + δ)]
      · have hbound := hcseg t t.property s s.property hts
        have hd : dist (c s) (c t) ≤ (L + δ) * ((s : ℝ) - t) := by
          rw [dist_comm]
          have h1 : dist (c t) (c s) ≤ ((s : ℝ) - t) * (L + δ) := by
            simpa [L] using hbound
          have h2 : ((s : ℝ) - t) * (L + δ) ≤ (L + δ) * ((s : ℝ) - t) := by
            rw [mul_comm]
          exact h1.trans h2
        calc
          edist (c' s) (c' t) = ENNReal.ofReal (dist (c s) (c t)) := edist_dist _ _
          _ ≤ ENNReal.ofReal ((L + δ) * ((s : ℝ) - t)) := ENNReal.ofReal_le_ofReal hd
          _ = (C : ℝ≥0∞) * edist s t := by
            rw [edist_dist, Subtype.dist_eq, Real.dist_eq,
              abs_of_nonneg (sub_nonneg.mpr hts)]
            rw [show (C : ℝ≥0∞) = ENNReal.ofReal (L + δ) by
              rw [ENNReal.coe_nnreal_eq]
              rfl]
            rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ L + δ)]
    have hvar : eVariationOn c' univ < ENNReal.ofReal (L + ε) := by
      have hcomp := hLip.comp_eVariationOn_le (g := id) (s := univ) (fun _ _ => mem_univ _)
      have hval : eVariationOn (fun t : unitInterval => (t : ℝ)) univ = 1 := by
        have hcomp := eVariationOn.comp_eq_of_monotoneOn (f := (id : ℝ → ℝ)) (t := univ)
          (fun t : unitInterval => (t : ℝ)) (fun _ _ _ _ h => h)
        have himage : (fun t : unitInterval => (t : ℝ)) '' univ = Icc (0 : ℝ) 1 := by
          ext x
          constructor
          · rintro ⟨t, -, rfl⟩
            exact t.property
          · intro hx
            exact ⟨⟨x, hx⟩, mem_univ _, rfl⟩
        rw [himage, eVariationOn_id_Icc] at hcomp
        norm_num at hcomp
        exact hcomp
      have hid : eVariationOn (id : unitInterval → unitInterval) univ = 1 := by
        have heq : eVariationOn (id : unitInterval → unitInterval) univ =
            eVariationOn (fun t : unitInterval => (t : ℝ)) univ := by
          apply le_antisymm
          · rw [eVariationOn]
            apply iSup_le
            rintro ⟨n, u, hu, us⟩
            have hsum : (∑ i ∈ Finset.range n,
                edist (id (u (i + 1))) (id (u i))) =
                ∑ i ∈ Finset.range n,
                  edist ((u (i + 1) : unitInterval) : ℝ) ((u i : unitInterval) : ℝ) := by
              apply Finset.sum_congr rfl
              intro i _
              simp only [id_eq, edist_dist, Subtype.dist_eq, Real.dist_eq]
            rw [hsum]
            exact eVariationOn.sum_le hu us
          · rw [eVariationOn]
            apply iSup_le
            rintro ⟨n, u, hu, us⟩
            have hsum : (∑ i ∈ Finset.range n,
                edist ((u (i + 1) : unitInterval) : ℝ) ((u i : unitInterval) : ℝ)) =
                ∑ i ∈ Finset.range n,
                  edist (id (u (i + 1))) (id (u i)) := by
              apply Finset.sum_congr rfl
              intro i _
              simp only [id_eq, edist_dist, Subtype.dist_eq, Real.dist_eq]
            rw [hsum]
            exact eVariationOn.sum_le hu us
        rw [heq, hval]
      have hle : eVariationOn c' univ ≤ ENNReal.ofReal (L + δ) := by
        calc
          eVariationOn c' univ = eVariationOn (c' ∘ id) univ := by simp
          _ ≤ (C : ℝ≥0∞) * eVariationOn id univ := hcomp
          _ = ENNReal.ofReal (L + δ) := by
            rw [hid, mul_one]
            rw [show (C : ℝ≥0∞) = ENNReal.ofReal (L + δ) by
              rw [ENNReal.coe_nnreal_eq]
              rfl]
      have hlt : L + δ < L + ε := by
        have : δ ≤ ε / 2 := min_le_left _ _
        linarith
      exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < L + ε)).mpr hlt)
    exact ⟨c', hc', hc0', hc1', hmem, hvar⟩
  obtain ⟨f, hf, hf0, hf1, hfmem, hfd⟩ :=
    exists_metric_segment_of_compact_arbitrarily_short_curves hcompact hcurves
  let f' : Icc (0 : ℝ) 1 → X := fun t => f ⟨t, t.property⟩
  have hf0' : f' ⟨0, by norm_num⟩ = e a := by simpa [f'] using hf0
  have hf1' : f' ⟨1, by norm_num⟩ = e b := by simpa [f'] using hf1
  have hfd' : ∀ s t : Icc (0 : ℝ) 1,
      dist (f' s) (f' t) = dist (e a : X) (e b : X) * dist s t := by
    intro s t
    change dist (f ⟨s, s.property⟩) (f ⟨t, t.property⟩) =
      dist (e a : X) (e b : X) * dist s t
    simpa using hfd ⟨s, s.property⟩ ⟨t, t.property⟩
  obtain ⟨σ, hσ, hσ0, hσL⟩ :=
    exists_isometric_segment_of_dist_eq_mul (x := (e a : X)) (y := (e b : X)) (f := f')
      hf0' hf1' hfd'
  let γ : ℝ → X := fun t => if h : t ∈ Icc 0 L then σ ⟨t, h⟩ else e a
  have hγ0 : γ 0 = e a := by
    have h0mem : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL⟩
    have h0 : γ 0 = σ ⟨0, h0mem⟩ := by
      dsimp [γ]
      rw [dite_eq_left h0mem]
    rw [h0]
    simpa using hσ0
  have hγL : γ L = e b := by
    have hLmem : L ∈ Icc 0 L := ⟨hL, le_rfl⟩
    have hL' : γ L = σ ⟨L, hLmem⟩ := by
      dsimp [γ]
      rw [dite_eq_left hLmem]
    rw [hL']
    simpa [L, aX, bX] using hσL
  have hγmem : ∀ t ∈ Icc 0 L, γ t ∈ Metric.closedBall o (3 * R) := by
    intro t ht
    have ht' : γ t = σ ⟨t, ht⟩ := by
      dsimp [γ]
      rw [dite_eq_left ht]
    have h0eq : aX = σ ⟨0, by constructor <;> linarith⟩ := by
      simpa [aX, L] using hσ0.symm
    have hdist : dist aX (γ t) = t := by
      rw [ht', h0eq, hσ.dist_eq]
      rw [Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht.1]
    have hdistA' : dist aX o ≤ R := by simpa [dist_comm] using hdistA
    calc
      dist (γ t) o ≤ dist (γ t) aX + dist aX o := dist_triangle _ _ _
      _ = t + dist aX o := by rw [dist_comm (γ t) aX, hdist]
      _ ≤ L + R := by linarith [ht.2]
      _ ≤ 3 * R := by linarith [hAB]
  have hγdist : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (γ s) (γ t) = |s - t| := by
    intro s hs t ht
    have hs' : γ s = σ ⟨s, hs⟩ := by
      dsimp [γ]
      rw [dite_eq_left hs]
    have ht' : γ t = σ ⟨t, ht⟩ := by
      dsimp [γ]
      rw [dite_eq_left ht]
    rw [hs', ht', hσ.dist_eq, Subtype.dist_eq, Real.dist_eq]
  have hcont : Continuous (fun t : Icc 0 L => γ t) := by
    have hfun : (fun t : Icc 0 L => γ t) =
        fun t : Icc 0 L => σ ⟨t, t.property⟩ := by
      funext t
      dsimp [γ]
      rw [dite_eq_left t.property]
    rw [hfun]
    exact hσ.continuous
  have hγcont : ContinuousOn γ (Icc 0 L) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (γ ∘ (Subtype.val : Icc 0 L → ℝ))
    exact hcont
  obtain ⟨t, ht, htS⟩ := exists_mem_separator_of_continuousOn U e d a b hL hγ0 hγL hγcont
    (fun t ht => hcapture (hγmem t ht)) ha hb
  exact ⟨γ, hγ0, hγL, hγmem, hγdist, t, ht, htS⟩

end Metric
