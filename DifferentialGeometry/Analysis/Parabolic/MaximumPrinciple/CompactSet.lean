module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import DifferentialGeometry.Analysis.Parabolic.Operator

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Parabolic

noncomputable section

open Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem derivWithin_nonpos_of_isLocalMinOn_Icc_of_pos
    {phi : Real → Real} {T t : Real}
    (hmin : IsLocalMinOn phi (Set.Icc 0 T) t)
    (ht : t ∈ Set.Icc 0 T) (htpos : 0 < t)
    (_hphi : DifferentiableWithinAt Real phi (Set.Icc 0 T) t) :
    derivWithin phi (Set.Icc 0 T) t ≤ 0 := by
  have hdir : (0 : Real) - t ∈ posTangentConeAt (Set.Icc 0 T) t := by
    have hseg : segment Real t 0 ⊆ Set.Icc 0 T := by
      rw [segment_symm, segment_eq_Icc ht.1]
      intro y hy
      exact ⟨hy.1, hy.2.trans ht.2⟩
    exact sub_mem_posTangentConeAt_of_segment_subset hseg
  have hnonneg : 0 ≤
      (fderivWithin Real phi (Set.Icc 0 T) t : Real →L[Real] Real) (0 - t) :=
    hmin.fderivWithin_nonneg hdir
  have hlin :
      (fderivWithin Real phi (Set.Icc 0 T) t : Real →L[Real] Real) (0 - t) =
        (0 - t) * derivWithin phi (Set.Icc 0 T) t := by
    rw [← fderivWithin_derivWithin (f := phi) (s := Set.Icc 0 T) (x := t)]
    simpa [smul_eq_mul] using
      ((fderivWithin Real phi (Set.Icc 0 T) t : Real →L[Real] Real).map_smul
        (0 - t) (1 : Real))
  rw [hlin] at hnonneg
  exact nonpos_of_mul_nonneg_right hnonneg (sub_neg.mpr htpos)

omit [TopologicalSpace M] in
theorem derivWithin_add_eps_mul_time
    {w : Real → M → Real} {T t epsilon : Real} {x : M}
    (huniq : UniqueDiffWithinAt Real (Set.Icc 0 T) t)
    (hw : DifferentiableWithinAt Real (fun s => w s x) (Set.Icc 0 T) t) :
    derivWithin (fun s => w s x + epsilon * s) (Set.Icc 0 T) t =
      derivWithin (fun s => w s x) (Set.Icc 0 T) t + epsilon := by
  have hlinear : DifferentiableWithinAt Real (fun s => epsilon * s)
      (Set.Icc 0 T) t := by
    simpa using
      (differentiableWithinAt_fun_id (s := Set.Icc 0 T) (x := t)).const_mul epsilon
  have hderiv_linear : derivWithin (fun s => epsilon * s)
      (Set.Icc 0 T) t = epsilon := by
    rw [derivWithin_const_mul epsilon (d := fun s : Real => s)
      (s := Set.Icc 0 T) (x := t) differentiableWithinAt_id]
    rw [derivWithin_id' (s := Set.Icc 0 T) (x := t) huniq]
    ring
  rw [derivWithin_fun_add hw hlinear, hderiv_linear]

theorem nonnegative_of_parabolicOperator_nonneg_on_negative_interior
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (T : Real) (hT : 0 ≤ T)
    (X : Real → (x : M) → TangentSpace I x)
    {K : Set M} (hK : IsCompact K) (hKne : K.Nonempty)
    (w : Real → M → Real)
    (hKinterior : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ interior K,
      w t x < 0 → x ∈ I.interior M)
    (hw_cont : ContinuousOn (fun p : Real × M => w p.1 p.2)
      (Set.Icc 0 T ×ˢ K))
    (hw0 : ∀ x ∈ K, 0 ≤ w 0 x)
    (hw_boundary : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ frontier K, 0 ≤ w t x)
    (hw_time : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      w t x < 0 →
      DifferentiableWithinAt Real (fun s => w s x) (Set.Icc 0 T) t)
    (hw_mdiff : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      w t x < 0 → MDifferentiableAt I 𝓘(Real, Real) (w t) x)
    (hw_grad : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      w t x < 0 →
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (w t) y) x)
    (hnegative : ∀ t ∈ Set.Icc 0 T, 0 < t → ∀ x ∈ interior K,
      w t x < 0 →
        0 ≤ parabolicOperatorWithDrift (I := I) G T X w t x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ∈ K, 0 ≤ w t x := by
  have hbarrier : ∀ epsilon : Real, 0 < epsilon →
      ∀ t ∈ Set.Icc 0 T, ∀ x ∈ K, 0 ≤ w t x + epsilon * t := by
    intro epsilon hepsilon
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨tb, htb, xb, hxbK, hbneg⟩
    let Phi : Real × M → Real := fun p => w p.1 p.2 + epsilon * p.1
    have hPhi_cont : ContinuousOn Phi (Set.Icc 0 T ×ˢ K) := by
      exact hw_cont.add (continuous_const.mul continuous_fst).continuousOn
    have hslab_compact : IsCompact (Set.Icc 0 T ×ˢ K) :=
      isCompact_Icc.prod hK
    have hslab_nonempty : (Set.Icc 0 T ×ˢ K).Nonempty := by
      rcases hKne with ⟨x, hx⟩
      exact ⟨(0, x), ⟨⟨le_rfl, hT⟩, hx⟩⟩
    obtain ⟨p0, hp0, hp0min⟩ :=
      hslab_compact.exists_isMinOn hslab_nonempty hPhi_cont
    rcases p0 with ⟨t0, x0⟩
    have ht0 : t0 ∈ Set.Icc 0 T := hp0.1
    have hx0K : x0 ∈ K := hp0.2
    have hPhi_bad : Phi (t0, x0) ≤ Phi (tb, xb) :=
      hp0min ⟨htb, hxbK⟩
    have hPhi_neg : Phi (t0, x0) < 0 := lt_of_le_of_lt hPhi_bad hbneg
    have ht0_ne : t0 ≠ 0 := by
      intro ht0zero
      have hnonneg : 0 ≤ Phi (t0, x0) := by
        simp [Phi, ht0zero, hw0 x0 hx0K]
      exact not_lt_of_ge hnonneg hPhi_neg
    have ht0pos : 0 < t0 := lt_of_le_of_ne ht0.1 (Ne.symm ht0_ne)
    have hTpos : 0 < T := lt_of_lt_of_le ht0pos ht0.2
    have hx0_not_boundary : x0 ∉ frontier K := by
      intro hxfrontier
      have hw_nonneg := hw_boundary t0 ht0 x0 hxfrontier
      have heps_nonneg : 0 ≤ epsilon * t0 :=
        mul_nonneg hepsilon.le ht0.1
      dsimp [Phi] at hPhi_neg
      linarith
    have hx0int : x0 ∈ interior K :=
      (mem_interior_iff_notMem_frontier hx0K).mpr hx0_not_boundary
    have hwneg : w t0 x0 < 0 := by
      have heps_nonneg : 0 ≤ epsilon * t0 :=
        mul_nonneg hepsilon.le ht0.1
      dsimp [Phi] at hPhi_neg
      linarith
    have hx0man : x0 ∈ I.interior M :=
      hKinterior t0 ht0 x0 hx0int hwneg
    have huniq : UniqueDiffWithinAt Real (Set.Icc 0 T) t0 :=
      (uniqueDiffOn_Icc hTpos).uniqueDiffWithinAt ht0
    have htime_min : IsMinOn (fun s => w s x0 + epsilon * s)
        (Set.Icc 0 T) t0 := by
      intro s hs
      exact hp0min (show (s, x0) ∈ Set.Icc 0 T ×ˢ K from ⟨hs, hx0K⟩)
    have htime_diff : DifferentiableWithinAt Real
        (fun s => w s x0 + epsilon * s) (Set.Icc 0 T) t0 :=
      (hw_time t0 ht0 ht0pos x0 hx0int hwneg).add
        ((differentiableWithinAt_fun_id (s := Set.Icc 0 T) (x := t0)).const_mul epsilon)
    have hderiv_nonpos : derivWithin
        (fun s => w s x0 + epsilon * s) (Set.Icc 0 T) t0 ≤ 0 :=
      derivWithin_nonpos_of_isLocalMinOn_Icc_of_pos
        htime_min.isLocalMinOn ht0 ht0pos htime_diff
    have hderiv_eq : derivWithin
        (fun s => w s x0 + epsilon * s) (Set.Icc 0 T) t0 =
        derivWithin (fun s => w s x0) (Set.Icc 0 T) t0 + epsilon :=
      derivWithin_add_eps_mul_time (M := M) huniq
        (hw_time t0 ht0 ht0pos x0 hx0int hwneg)
    have hw_deriv_le : derivWithin (fun s => w s x0)
        (Set.Icc 0 T) t0 ≤ -epsilon := by
      linarith
    have hspatial_min : IsLocalMin (w t0) x0 := by
      unfold IsLocalMin IsMinFilter
      have hKnhds : K ∈ nhds x0 :=
        mem_of_superset (isOpen_interior.mem_nhds hx0int) interior_subset
      filter_upwards [hKnhds] with y hy
      have hymin := hp0min (show (t0, y) ∈ Set.Icc 0 T ×ˢ K from ⟨ht0, hy⟩)
      dsimp [Phi] at hymin
      linarith
    have hslice_cont : ContinuousWithinAt (fun y : M => w t0 y) K x0 := by
      have hpair : ContinuousWithinAt (fun y : M => (t0, y)) K x0 :=
        continuousWithinAt_const.prodMk continuousWithinAt_id
      exact (hw_cont (t0, x0) ⟨ht0, hx0K⟩).comp hpair
        (fun y hy => ⟨ht0, hy⟩)
    have hKnhds : K ∈ nhds x0 :=
      mem_of_superset (isOpen_interior.mem_nhds hx0int) interior_subset
    have hslice_at : ContinuousAt (fun y : M => w t0 y) x0 :=
      hslice_cont.continuousAt hKnhds
    have hneg_nhds : {y : M | w t0 y < 0} ∈ nhds x0 :=
      hslice_at.eventually (Iio_mem_nhds hwneg)
    have hnear : ∀ᶠ y in nhds x0,
        MDifferentiableAt I 𝓘(Real, Real) (w t0) y := by
      filter_upwards [isOpen_interior.mem_nhds hx0int, hneg_nhds]
        with y hyint hyneg
      exact hw_mdiff t0 ht0 ht0pos y hyint hyneg
    have hheat_nonneg : 0 ≤
        heatOperatorWithDrift (I := I) G t0 (X t0) (w t0) x0 :=
      heatOperatorWithDrift_at_spatial_min_nonneg_of_isInteriorPoint
        (I := I) G t0 (X t0) hspatial_min hx0man
        (hw_mdiff t0 ht0 ht0pos x0 hx0int hwneg)
        hnear
        (hw_grad t0 ht0 ht0pos x0 hx0int hwneg)
    have hPneg : parabolicOperatorWithDrift (I := I) G T X w t0 x0 < 0 := by
      unfold parabolicOperatorWithDrift
      linarith
    exact not_lt_of_ge
      (hnegative t0 ht0 ht0pos x0 hx0int hwneg) hPneg
  intro t ht x hxK
  by_contra hnot
  have hwneg : w t x < 0 := lt_of_not_ge hnot
  by_cases htzero : t = 0
  · exact not_lt_of_ge (by simpa [htzero] using hw0 x hxK) hwneg
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htzero)
    let epsilon : Real := -(w t x) / (2 * t)
    have hepsilon : 0 < epsilon :=
      div_pos (neg_pos.mpr hwneg) (mul_pos two_pos htpos)
    have hnonneg := hbarrier epsilon hepsilon t ht x hxK
    have hepsilon_mul : epsilon * t = -(w t x) / 2 := by
      dsimp [epsilon]
      field_simp [htzero]
    rw [hepsilon_mul] at hnonneg
    linarith

end

end DifferentialGeometry.Analysis.Parabolic
