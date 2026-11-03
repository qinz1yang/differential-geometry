module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import DifferentialGeometry.Topology.Ends.ComplementComponents
public import DifferentialGeometry.Topology.MetricSpace.Proper

@[expose] public section

noncomputable section

open Set Metric Topology
open DifferentialGeometry.Geometry.Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

private theorem isPreconnected_norm_ge
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hrank : 1 < Module.rank ℝ V) {R : ℝ} (hR : 0 < R) :
    IsPreconnected {v : V | R ≤ ‖v‖} := by
  have hsphere : IsPreconnected (sphere (0 : V) 1) :=
    (isConnected_sphere hrank (0 : V) zero_le_one).isPreconnected
  have hprod : IsPreconnected (sphere (0 : V) 1 ×ˢ Ici R) :=
    hsphere.prod isPreconnected_Ici
  have himage : (fun p : V × ℝ => p.2 • p.1) '' (sphere (0 : V) 1 ×ˢ Ici R) =
      {v : V | R ≤ ‖v‖} := by
    ext v
    constructor
    · rintro ⟨⟨u, r⟩, ⟨hu, hr⟩, rfl⟩
      have hunorm : ‖u‖ = 1 := by simpa [mem_sphere_iff_norm] using hu
      change R ≤ ‖r • u‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hR hr), hunorm, mul_one]
      exact hr
    · intro hv
      have hvne : v ≠ 0 := by
        intro hzero
        subst v
        norm_num at hv
        linarith
      have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hvne
      refine ⟨((‖v‖)⁻¹ • v, ‖v‖), ⟨?_, hv⟩, ?_⟩
      · rw [mem_sphere_iff_norm]
        change ‖(‖v‖)⁻¹ • v - 0‖ = 1
        rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hnorm]
      · simp [smul_smul, mul_inv_cancel₀ hnorm]
  rw [← himage]
  exact hprod.image (fun p : V × ℝ => p.2 • p.1)
    (continuous_snd.smul continuous_fst).continuousOn

private theorem not_hasAtLeastEnds_two_of_one_lt_rank
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    (hrank : 1 < Module.rank ℝ V) : ¬ HasAtLeastEnds V 2 := by
  rintro ⟨K, hK, x, hxK, hinj, hnc⟩
  obtain ⟨R, hRpos, hKR⟩ := hK.isBounded.subset_ball_lt 0 (0 : V)
  have hpre : IsPreconnected {v : V | R ≤ ‖v‖} := isPreconnected_norm_ge hrank hRpos
  have hsub : {v : V | R ≤ ‖v‖} ⊆ Kᶜ := by
    intro v hv hKv
    change R ≤ ‖v‖ at hv
    have hvR : ‖v‖ < R := by simpa [mem_ball, dist_zero_right] using hKR hKv
    exact (not_le_of_gt hvR) hv
  obtain ⟨s, hs⟩ := (isConnected_sphere hrank (0 : V) hRpos.le).nonempty
  have hsA : s ∈ {v : V | R ≤ ‖v‖} := by
    change R ≤ ‖s‖
    have hsR : ‖s‖ = R := by simpa [mem_sphere_iff_norm] using hs
    rw [hsR]
  have hsubcomp : {v : V | R ≤ ‖v‖} ⊆ connectedComponentIn Kᶜ s :=
    hpre.subset_connectedComponentIn hsA hsub
  have hEq (i : Fin 2) :
      connectedComponentIn Kᶜ (x i) = connectedComponentIn Kᶜ s := by
    by_cases hi : connectedComponentIn Kᶜ (x i) = connectedComponentIn Kᶜ s
    · exact hi
    · exfalso
      have hdisj : Disjoint (connectedComponentIn Kᶜ (x i)) (sphere (0 : V) R) := by
        apply Set.disjoint_left.mpr
        intro y hyC hyS
        have hyA : y ∈ {v : V | R ≤ ‖v‖} := by
          change R ≤ ‖y‖
          have hyR : ‖y‖ = R := by simpa [mem_sphere_iff_norm] using hyS
          rw [hyR]
        have hyComp : y ∈ connectedComponentIn Kᶜ s := hsubcomp hyA
        exact hi ((connectedComponentIn_eq hyC).trans
          (connectedComponentIn_eq hyComp).symm)
      have hball : connectedComponentIn Kᶜ (x i) ⊆ ball (0 : V) R := by
        intro y hyC
        rw [mem_ball, dist_zero_right]
        by_contra hyR
        have hyA : y ∈ {v : V | R ≤ ‖v‖} := le_of_not_gt hyR
        have hyComp : y ∈ connectedComponentIn Kᶜ s := hsubcomp hyA
        exact hi ((connectedComponentIn_eq hyC).trans
          (connectedComponentIn_eq hyComp).symm)
      have hxK' : x i ∈ Kᶜ := by simpa using hxK i
      have hxi : x i ∈ connectedComponentIn Kᶜ (x i) := mem_connectedComponentIn hxK'
      have hxiR : ‖x i‖ < R := by
        simpa [mem_ball, dist_zero_right] using hball hxi
      exact hnc i
        (DifferentialGeometry.Topology.isCompact_closure_of_isPreconnected_of_disjoint_sphere
          isPreconnected_connectedComponentIn hxi hxiR hdisj)
  have h01 : (0 : Fin 2) = 1 := hinj ((hEq 0).trans (hEq 1).symm)
  norm_num at h01

theorem exactly_one_compact_closure_of_two_complementary_components
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : 2 ≤ Module.finrank ℝ V)
    {S B E : Set V} (hS : IsCompact S)
    (hB : IsConnected B) (hE : IsConnected E)
    (hBopen : IsOpen B) (hEopen : IsOpen E) (hdisjoint : Disjoint B E)
    (hunion : B ∪ E = Sᶜ) :
    (IsCompact (closure B) ∧ ¬ IsCompact (closure E)) ∨
      (IsCompact (closure E) ∧ ¬ IsCompact (closure B)) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : NoncompactSpace V := NormedSpace.noncompactSpace ℝ V
  have hrank : 1 < Module.rank ℝ V := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (by omega : 1 < Module.finrank ℝ V)
  exact DifferentialGeometry.Geometry.Topology.exactly_one_compact_closure_of_not_hasAtLeastEnds_two
    (not_hasAtLeastEnds_two_of_one_lt_rank hrank) hS hB hE hBopen hEopen hdisjoint hunion

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
