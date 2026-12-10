module

public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Metric

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Geometry.Comparison

open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel

variable {n : ℕ}

noncomputable def midPt (y y' : Hyperbolic.HUpper n) : Hyperbolic.HUpper n where
  val := (Real.sqrt (2 + 2 * (- Hyperbolic.lorB y.val y'.val)))⁻¹ • (y.val + y'.val)
  is_unit := by
    have h1 := Hyperbolic.HUpper.one_le_neg_lorB y y'
    have hpos : (0 : ℝ) < 2 + 2 * (- Hyperbolic.lorB y.val y'.val) := by linarith
    have hne : (2 : ℝ) + 2 * (- Hyperbolic.lorB y.val y'.val) ≠ 0 := ne_of_gt hpos
    have hexp : Hyperbolic.lorB (y.val + y'.val) (y.val + y'.val)
        = -(2 + 2 * (- Hyperbolic.lorB y.val y'.val)) := by
      rw [Hyperbolic.lorB_add_left, Hyperbolic.lorB_add_right, Hyperbolic.lorB_add_right, y.is_unit, y'.is_unit,
        Hyperbolic.lorB_comm y'.val y.val]
      ring
    rw [Hyperbolic.lorB_smul_left, Hyperbolic.lorB_smul_right, hexp, ← mul_assoc]
    have hs2 : (Real.sqrt (2 + 2 * (- Hyperbolic.lorB y.val y'.val)))⁻¹
        * (Real.sqrt (2 + 2 * (- Hyperbolic.lorB y.val y'.val)))⁻¹
        = (2 + 2 * (- Hyperbolic.lorB y.val y'.val))⁻¹ := by
      rw [← _root_.mul_inv_rev, Real.mul_self_sqrt hpos.le]
    rw [hs2, mul_neg, inv_mul_cancel₀ hne]
  future := by
    have h1 := Hyperbolic.HUpper.one_le_neg_lorB y y'
    have hpos : (0 : ℝ) < 2 + 2 * (- Hyperbolic.lorB y.val y'.val) := by linarith
    have hsmul : ∀ (r : ℝ) (v : Hyperbolic.LorVec n), Hyperbolic.tc (r • v) = r * Hyperbolic.tc v := by
      intro r v
      simpa only [Hyperbolic.tc, smul_eq_mul] using Pi.smul_apply r v (Sum.inr 0)
    rw [hsmul, Hyperbolic.tc_add]
    have h2 := Real.sqrt_pos.mpr hpos
    have h3 := y.future
    have h4 := y'.future
    positivity

theorem neg_lorB_midPt (p y y' : Hyperbolic.HUpper n) :
    -Hyperbolic.lorB p.val (midPt y y').val
      = ((-Hyperbolic.lorB p.val y.val) + (-Hyperbolic.lorB p.val y'.val))
        / Real.sqrt (2 + 2 * (-Hyperbolic.lorB y.val y'.val)) := by
  change -Hyperbolic.lorB p.val ((Real.sqrt (2 + 2 * (-Hyperbolic.lorB y.val y'.val)))⁻¹ • (y.val + y'.val)) = _
  rw [Hyperbolic.lorB_smul_right, Hyperbolic.lorB_add_right, div_eq_mul_inv]
  ring

theorem cosh_dist_midPt (p y y' : Hyperbolic.HUpper n) :
    Real.cosh (dist p (midPt y y'))
      = (Real.cosh (dist p y) + Real.cosh (dist p y'))
        / Real.sqrt (2 + 2 * Real.cosh (dist y y')) := by
  have hc1 : ∀ a b : Hyperbolic.HUpper n, Real.cosh (dist a b) = -Hyperbolic.lorB a.val b.val := fun a b => by
    change Real.cosh (Hyperbolic.HUpper.hdist a b) = -Hyperbolic.lorB a.val b.val
    unfold Hyperbolic.HUpper.hdist
    rw [Real.cosh_arcosh (Hyperbolic.HUpper.one_le_neg_lorB a b)]
  rw [hc1 p (midPt y y'), neg_lorB_midPt, hc1 p y, hc1 p y', hc1 y y']

private theorem continuous_sup' {ι : Type*} (φ : ι → Hyperbolic.HUpper n → ℝ) (hφ : ∀ i, Continuous (φ i))
    (T : Finset ι) (hT : T.Nonempty) :
    Continuous fun y => T.sup' hT (fun i => φ i y) := by
  classical
  induction hT using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact (hφ a).congr fun y => (Finset.sup'_singleton (f := fun i => φ i y)).symm
  | cons a s ha hs ih =>
    exact ((hφ a).max ih).congr fun y => (Finset.sup'_cons hs (fun i => φ i y)).symm

noncomputable def actionEnergy (G : Type*) [Group G] [MulAction G (Hyperbolic.HUpper n)]
    [Finite G] (p : Hyperbolic.HUpper n) (y : Hyperbolic.HUpper n) : ℝ :=
  (Set.finite_univ : (Set.univ : Set G).Finite).toFinset.sup'
    ⟨1, by rw [Set.Finite.mem_toFinset]; exact Set.mem_univ 1⟩
    (fun g : G => Real.cosh (dist y (g • p)))

noncomputable def actionOrbitRadius (G : Type*) [Group G] [MulAction G (Hyperbolic.HUpper n)]
    [Finite G] (p : Hyperbolic.HUpper n) : ℝ :=
  (Set.finite_univ : (Set.univ : Set G).Finite).toFinset.sup'
    ⟨1, by rw [Set.Finite.mem_toFinset]; exact Set.mem_univ 1⟩
    (fun g : G => dist p (g • p))

theorem cosh_dist_le_actionEnergy (G : Type*) [Group G] [MulAction G (Hyperbolic.HUpper n)]
    [Finite G] (p : Hyperbolic.HUpper n) (g : G) (y : Hyperbolic.HUpper n) :
    Real.cosh (dist y (g • p)) ≤ actionEnergy G p y :=
  Finset.le_sup' (fun g : G => Real.cosh (dist y (g • p))) (by
    rw [Set.Finite.mem_toFinset]
    exact Set.mem_univ g)

theorem actionEnergy_le (G : Type*) [Group G] [MulAction G (Hyperbolic.HUpper n)]
    [Finite G] (p : Hyperbolic.HUpper n) (B : ℝ) (y : Hyperbolic.HUpper n)
    (h : ∀ g : G, Real.cosh (dist y (g • p)) ≤ B) :
    actionEnergy G p y ≤ B :=
  Finset.sup'_le _ _ (fun g _ => h g)

theorem dist_le_actionOrbitRadius (G : Type*) [Group G] [MulAction G (Hyperbolic.HUpper n)]
    [Finite G] (p : Hyperbolic.HUpper n) (g : G) :
    dist p (g • p) ≤ actionOrbitRadius G p :=
  Finset.le_sup' (fun g : G => dist p (g • p)) (by
    rw [Set.Finite.mem_toFinset]
    exact Set.mem_univ g)

theorem actionOrbitRadius_nonneg (G : Type*) [Group G] [MulAction G (Hyperbolic.HUpper n)]
    [Finite G] (p : Hyperbolic.HUpper n) :
    0 ≤ actionOrbitRadius G p :=
  dist_nonneg.trans (dist_le_actionOrbitRadius G p 1)

theorem actionEnergy_basepoint_le (G : Type*) [Group G] [MulAction G (Hyperbolic.HUpper n)]
    [Finite G] (p : Hyperbolic.HUpper n) :
    actionEnergy G p p ≤ Real.cosh (actionOrbitRadius G p) := by
  apply actionEnergy_le
  intro g
  exact Real.cosh_strictMonoOn.monotoneOn (Set.mem_Ici.mpr dist_nonneg)
    (Set.mem_Ici.mpr (actionOrbitRadius_nonneg G p)) (dist_le_actionOrbitRadius G p g)

theorem continuous_actionEnergy (G : Type*) [Group G] [MulAction G (Hyperbolic.HUpper n)]
    [Finite G] (p : Hyperbolic.HUpper n) :
    Continuous (actionEnergy G p) := by
  change Continuous fun y : Hyperbolic.HUpper n =>
    (Set.finite_univ : (Set.univ : Set G).Finite).toFinset.sup'
      ⟨1, by rw [Set.Finite.mem_toFinset]; exact Set.mem_univ 1⟩
      (fun g : G => Real.cosh (dist y (g • p)))
  exact continuous_sup' _ (fun g => Real.continuous_cosh.comp
    (Continuous.dist continuous_id continuous_const)) _ _

theorem one_le_actionEnergy (G : Type*) [Group G] [MulAction G (Hyperbolic.HUpper n)]
    [Finite G] (p : Hyperbolic.HUpper n) (y : Hyperbolic.HUpper n) :
    (1 : ℝ) ≤ actionEnergy G p y :=
  (Real.one_le_cosh _).trans (cosh_dist_le_actionEnergy G p 1 y)

theorem exists_fixed_point_dist_le_of_isometric_action {G : Type*} [Group G]
    [MulAction G (Hyperbolic.HUpper n)] [Finite G] (p : Hyperbolic.HUpper n)
    (hact : ∀ g : G, Isometry (fun y : Hyperbolic.HUpper n => g • y)) {D : ℝ}
    (hD : ∀ g : G, dist p (g • p) ≤ D) :
    ∃ y : Hyperbolic.HUpper n, (∀ g : G, g • y = y) ∧
      ∀ g : G, dist y (g • p) ≤ D := by
  classical
  set C : Set (Hyperbolic.HUpper n) := {y | ∀ g : G, dist y (g • p) ≤ D} with hCdef
  have hD0 : 0 ≤ D := (hD 1).trans' dist_nonneg
  have hbaseC : p ∈ C := fun g => hD g
  have hCne : C.Nonempty := ⟨p, hbaseC⟩
  have hCclosed : IsClosed C := by
    have heq : C = ⋂ g : G, (fun y => dist y (g • p)) ⁻¹' Set.Iic D := by
      ext y
      simp [hCdef, Set.mem_iInter]
    rw [heq]
    apply isClosed_iInter
    intro g
    exact isClosed_Iic.preimage (Continuous.dist continuous_id continuous_const)
  have hCcompact : IsCompact C :=
    (isCompact_closedBall p D).of_isClosed_subset hCclosed (fun y hy =>
      Metric.mem_closedBall.mpr (by simpa only [one_smul] using hy 1))
  obtain ⟨y, hyC, hymin⟩ := hCcompact.exists_isMinOn hCne (continuous_actionEnergy G p).continuousOn
  have hymin' : ∀ z ∈ C, actionEnergy G p y ≤ actionEnergy G p z := isMinOn_iff.mp hymin
  have hyglobal : ∀ z : Hyperbolic.HUpper n, actionEnergy G p y ≤ actionEnergy G p z := by
    intro z
    by_cases hz : z ∈ C
    · exact hymin' z hz
    · have hz' : ∃ g : G, D < dist z (g • p) := by
        by_contra h
        exact hz fun g => le_of_not_gt (fun hg => h ⟨g, hg⟩)
      obtain ⟨g, hg⟩ := hz'
      have hle : actionEnergy G p y < actionEnergy G p z :=
        calc actionEnergy G p y ≤ actionEnergy G p p := hymin' _ hbaseC
          _ ≤ Real.cosh D := by
            apply actionEnergy_le
            intro g
            exact Real.cosh_strictMonoOn.monotoneOn (Set.mem_Ici.mpr dist_nonneg)
              (Set.mem_Ici.mpr hD0) (hD g)
          _ < Real.cosh (dist z (g • p)) :=
            (Real.cosh_strictMonoOn.lt_iff_lt
              (Set.mem_Ici.mpr hD0)
              (Set.mem_Ici.mpr dist_nonneg)).mpr hg
          _ ≤ actionEnergy G p z := cosh_dist_le_actionEnergy G p g z
      exact hle.le
  have huniq : ∀ a b : Hyperbolic.HUpper n, (∀ z, actionEnergy G p a ≤ actionEnergy G p z) →
      (∀ z, actionEnergy G p b ≤ actionEnergy G p z) → a = b := by
    intro a b ha hb
    by_contra hne
    have hdpos : 0 < dist a b := dist_pos.mpr hne
    have hρ : actionEnergy G p a = actionEnergy G p b := le_antisymm (ha b) (hb a)
    have hρ1 : (1 : ℝ) ≤ actionEnergy G p a := one_le_actionEnergy G p a
    have hc1 : (1 : ℝ) < Real.cosh (dist a b) := Real.one_lt_cosh.mpr (ne_of_gt hdpos)
    have hsqrt2 : (2 : ℝ) < Real.sqrt (2 + 2 * Real.cosh (dist a b)) := by
      have h4 : (4 : ℝ) < 2 + 2 * Real.cosh (dist a b) := by linarith
      have h := Real.sqrt_lt_sqrt (by norm_num) h4
      rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    have hspos : (0 : ℝ) < Real.sqrt (2 + 2 * Real.cosh (dist a b)) := lt_trans (by norm_num) hsqrt2
    set m := midPt a b with hmdef
    have hterm : ∀ g : G, Real.cosh (dist m (g • p))
        ≤ (actionEnergy G p a + actionEnergy G p a) / Real.sqrt (2 + 2 * Real.cosh (dist a b)) := by
      intro g
      rw [dist_comm m, cosh_dist_midPt (g • p) a b]
      rw [dist_comm (g • p) a, dist_comm (g • p) b]
      rw [div_le_iff₀ hspos]
      calc Real.cosh (dist a (g • p)) + Real.cosh (dist b (g • p))
          ≤ actionEnergy G p a + actionEnergy G p b :=
            add_le_add (cosh_dist_le_actionEnergy G p g a) (cosh_dist_le_actionEnergy G p g b)
        _ = actionEnergy G p a + actionEnergy G p a := by rw [← hρ]
        _ ≤ (actionEnergy G p a + actionEnergy G p a) / Real.sqrt (2 + 2 * Real.cosh (dist a b))
              * Real.sqrt (2 + 2 * Real.cosh (dist a b)) := by
            rw [div_mul_cancel₀ _ (ne_of_gt hspos)]
    have hMm : actionEnergy G p m
        ≤ (actionEnergy G p a + actionEnergy G p a) / Real.sqrt (2 + 2 * Real.cosh (dist a b)) :=
      actionEnergy_le G p _ m (fun g => hterm g)
    have hcontra : (actionEnergy G p a + actionEnergy G p a) / Real.sqrt (2 + 2 * Real.cosh (dist a b))
        < actionEnergy G p a := by
      rw [div_lt_iff₀ hspos]
      have hMa : (0 : ℝ) < actionEnergy G p a := lt_of_lt_of_le (by norm_num) hρ1
      calc actionEnergy G p a + actionEnergy G p a = actionEnergy G p a * 2 := by ring
        _ < actionEnergy G p a * Real.sqrt (2 + 2 * Real.cosh (dist a b)) :=
            mul_lt_mul_of_pos_left hsqrt2 hMa
    linarith [ha m, hMm, hcontra]
  have hinv : ∀ g₀ : G, actionEnergy G p (g₀ • y) = actionEnergy G p y := by
    intro g₀
    apply le_antisymm
    · apply actionEnergy_le
      intro g
      have hd : dist (g₀ • y) (g • p) = dist y ((g₀⁻¹ * g) • p) := by
        calc dist (g₀ • y) (g • p)
            = dist ((g₀ : G) • y) ((g₀ : G) • ((g₀⁻¹ * g) • p)) := by
              congr 1
              rw [← mul_smul, ← mul_assoc, mul_inv_cancel, one_mul]
          _ = dist y ((g₀⁻¹ * g) • p) := (hact g₀).dist_eq y _
      rw [hd]
      exact cosh_dist_le_actionEnergy G p _ y
    · apply actionEnergy_le
      intro g
      have hd : dist (g₀ • y) ((g₀ * g) • p) = dist y (g • p) := by
        calc dist (g₀ • y) ((g₀ * g) • p) = dist (g₀ • y) (g₀ • (g • p)) := by rw [mul_smul]
          _ = dist y (g • p) := (hact g₀).dist_eq y _
      rw [← hd]
      exact cosh_dist_le_actionEnergy G p _ _
  have hfix : ∀ g₀ : G, g₀ • y = y := fun g₀ =>
    huniq _ _ (fun z => (hinv g₀).symm ▸ hyglobal z) hyglobal
  exact ⟨y, hfix, fun g => hyC g⟩

private instance isometrySubgroupMulAction (G : Subgroup (Hyperbolic.HUpper n ≃ᵢ Hyperbolic.HUpper n)) :
    MulAction G (Hyperbolic.HUpper n) :=
  { smul := fun g x => (g : Hyperbolic.HUpper n ≃ᵢ Hyperbolic.HUpper n) x
    one_smul := by intro x; rfl
    mul_smul := by intro g h x; rfl }

theorem exists_fixed_point_of_finite_isometry_subgroup {n : ℕ}
    (G : Subgroup (Hyperbolic.HUpper n ≃ᵢ Hyperbolic.HUpper n)) [Finite G] :
    ∃ x : Hyperbolic.HUpper n, ∀ g ∈ G, (g : Hyperbolic.HUpper n ≃ᵢ Hyperbolic.HUpper n) x = x := by
  classical
  have hact : ∀ g : G, Isometry (fun x : Hyperbolic.HUpper n =>
      (g : Hyperbolic.HUpper n ≃ᵢ Hyperbolic.HUpper n) x) := fun g =>
    (g : Hyperbolic.HUpper n ≃ᵢ Hyperbolic.HUpper n).isometry_toFun
  have hD : ∀ g : G, dist (basepointH : Hyperbolic.HUpper n)
      (g • (basepointH : Hyperbolic.HUpper n)) ≤ actionOrbitRadius G basepointH :=
    fun g => dist_le_actionOrbitRadius G basepointH g
  obtain ⟨x, hfix, _⟩ := exists_fixed_point_dist_le_of_isometric_action basepointH hact hD
  exact ⟨x, fun g hg => hfix ⟨g, hg⟩⟩


end DifferentialGeometry.Geometry.Comparison
