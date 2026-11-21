module

public import DifferentialGeometry.Analysis.Calculus.Inverse.ScaledContractionGraphJets
public import DifferentialGeometry.Analysis.Calculus.ScaledLocalComposition
public import DifferentialGeometry.Analysis.InnerProductSpace.BufferedNormalGraph
public import DifferentialGeometry.Analysis.InnerProductSpace.BufferedNormalGraphQuantitativeProjection
public import DifferentialGeometry.Analysis.InnerProductSpace.NormalGraphAffineRemainderJets
public import DifferentialGeometry.Analysis.InnerProductSpace.NormalGraphRemainder
public import DifferentialGeometry.Analysis.InnerProductSpace.NormalGraphStationarity

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Analysis

section
open Set Metric
open scoped ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem norm_iteratedFDeriv_nearest_normal_equation_remainder_le
    (L : Submodule ℝ H) [CompleteSpace L] [CompleteSpace Lᗮ]
    (o : H) (g : L → Lᗮ) (R a : ℝ) (hR : 0 < R)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (j : ℕ)
    (hg : ContDiffOn ℝ (j + 1 : ℕ) g (ball (0 : L) (4 * R)))
    (hjet : ∀ i ≤ j + 1, ∀ t ∈ ball (0 : L) (4 * R),
      ‖iteratedFDeriv ℝ i g t‖ ≤ a * R * (R⁻¹) ^ i)
    (p : H × L) (hp : p ∈ ball o (2 * R) ×ˢ ball (0 : L) (2 * R)) :
    ‖iteratedFDeriv ℝ j (fun y : H × L =>
      (ContinuousLinearMap.adjoint
        (fderiv ℝ g (L.orthogonalProjectionOnto (y.1 - o) + y.2)))
          (g (L.orthogonalProjectionOnto (y.1 - o) + y.2) -
            Lᗮ.orthogonalProjectionOnto (y.1 - o))) p‖ ≤
      (3 * (4 : ℝ) ^ j) * a * R * (R⁻¹) ^ j := by
  let A : (H × L) →L[ℝ] L :=
    L.orthogonalProjectionOnto.coprod (ContinuousLinearMap.id ℝ L)
  let B : (H × L) →L[ℝ] Lᗮ :=
    Lᗮ.orthogonalProjectionOnto.comp (ContinuousLinearMap.fst ℝ H L)
  let a₀ : L := -L.orthogonalProjectionOnto o
  let b₀ : Lᗮ := -Lᗮ.orthogonalProjectionOnto o
  have hq (y : H × L) :
      a₀ + A y = L.orthogonalProjectionOnto (y.1 - o) + y.2 := by
    change -L.orthogonalProjectionOnto o +
      (L.orthogonalProjectionOnto y.1 + y.2) = _
    rw [map_sub]
    abel
  have hv (y : H × L) : b₀ + B y = Lᗮ.orthogonalProjectionOnto (y.1 - o) := by
    change -Lᗮ.orthogonalProjectionOnto o + Lᗮ.orthogonalProjectionOnto y.1 = _
    rw [map_sub]
    abel
  have hA : ‖A‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro y
    change ‖L.orthogonalProjectionOnto y.1 + y.2‖ ≤ 2 * ‖y‖
    have h1 := L.norm_orthogonalProjectionOnto_apply_le y.1
    have h2 : ‖y.1‖ ≤ ‖y‖ := le_max_left _ _
    have h3 : ‖y.2‖ ≤ ‖y‖ := le_max_right _ _
    have h4 := norm_add_le (L.orthogonalProjectionOnto y.1) y.2
    linarith
  have hB : ‖B‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    change ‖Lᗮ.orthogonalProjectionOnto y.1‖ ≤ 1 * ‖y‖
    simpa only [one_mul] using
      (Lᗮ.norm_orthogonalProjectionOnto_apply_le y.1).trans (norm_fst_le y)
  have hp1 : ‖p.1 - o‖ < 2 * R := by
    simpa only [mem_ball, dist_eq_norm] using hp.1
  have hp2 : ‖p.2‖ < 2 * R := by
    simpa only [mem_ball, dist_zero_right] using hp.2
  have hmem : a₀ + A p ∈ ball (0 : L) (4 * R) := by
    rw [hq, mem_ball, dist_zero_right]
    have h1 := (L.norm_orthogonalProjectionOnto_apply_le (p.1 - o)).trans_lt hp1
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hvnorm : ‖b₀ + B p‖ ≤ 2 * R := by
    rw [hv]
    exact (Lᗮ.norm_orthogonalProjectionOnto_apply_le (p.1 - o)).trans hp1.le
  have h := norm_iteratedFDeriv_affine_normal_graph_remainder_le_scaled
    g a₀ A b₀ B (ball (0 : L) (4 * R)) isOpen_ball j hg p hmem
    R a 2 hR ha0 ha1 (by norm_num) hA hB hvnorm
    (fun i hi => hjet i hi _ hmem)
  simpa only [hq, hv, show (2 : ℝ) * 2 = 4 by norm_num] using h

end

section
open Set Metric
open scoped ContDiff Topology
universe u

theorem exists_uniform_nearest_normal_equation_correction_jets
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (L : Submodule ℝ H) [CompleteSpace L]
        (o : H) (g : L → Lᗮ) (R a : ℝ),
        0 < R → 0 ≤ a → a ≤ 1 / 100 →
        ContDiffOn ℝ (m + 1 : ℕ) g (ball (0 : L) (4 * R)) →
        (∀ i ≤ m + 1, ∀ t ∈ ball (0 : L) (4 * R),
          ‖iteratedFDeriv ℝ i g t‖ ≤ a * R * (R⁻¹) ^ i) →
        let q : H × L → L := fun p => L.orthogonalProjectionOnto (p.1 - o) + p.2
        let e : H × L → L := fun p =>
          (ContinuousLinearMap.adjoint (fderiv ℝ g (q p)))
            (g (q p) - Lᗮ.orthogonalProjectionOnto (p.1 - o))
        ∃ h : H → L, ContDiffOn ℝ m h (ball o R) ∧
          (∀ z ∈ ball o R, ‖h z‖ ≤ R / 4 ∧ h z + e (z, h z) = 0) ∧
          (∀ z ∈ ball o R, ∀ n ∈ closedBall (0 : L) R,
            n + e (z, n) = 0 ↔ n = h z) ∧
          ∀ z ∈ ball o R, ∀ j ≤ m,
            ‖iteratedFDeriv ℝ j h z‖ ≤ B * a * R * (R⁻¹) ^ j := by
  obtain ⟨B, hB, hconstruct⟩ :=
    exists_uniform_scaled_contraction_graph_jets.{u,u} m (3 * (4 : ℝ) ^ m) (by positivity)
  refine ⟨B, hB, ?_⟩
  intro H _ _ _ L _ o g R a hR ha0 ha hg hjet
  have ha1 : a ≤ 1 := by linarith
  have hvalue (t : L) (ht : t ∈ ball (0 : L) (4 * R)) : ‖g t‖ ≤ a * R := by
    simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using hjet 0 (by omega) t ht
  have hfirst (t : L) (ht : t ∈ ball (0 : L) (4 * R)) : ‖fderiv ℝ g t‖ ≤ a := by
    have hh := hjet 1 (by omega) t ht
    simpa only [norm_iteratedFDeriv_one, pow_one, mul_assoc,
      mul_inv_cancel₀ hR.ne', mul_one] using hh
  have hsecond (t : L) (ht : t ∈ ball (0 : L) (4 * R)) :
      ‖fderiv ℝ (fderiv ℝ g) t‖ ≤ a / R := by
    have hn : ‖fderiv ℝ (fderiv ℝ g) t‖ = ‖iteratedFDeriv ℝ 2 g t‖ := by
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    rw [hn]
    calc
      _ ≤ a * R * (R⁻¹) ^ 2 := hjet 2 (by omega) t ht
      _ = a / R := by field_simp [hR.ne']
  let u : H → L := fun z => L.orthogonalProjectionOnto (z - o)
  let v : H → Lᗮ := fun z => Lᗮ.orthogonalProjectionOnto (z - o)
  let V : Set (H × L) := ball o (2 * R) ×ˢ ball 0 (2 * R)
  let q : H × L → L := fun p => u p.1 + p.2
  let e : H × L → L := fun p =>
    (ContinuousLinearMap.adjoint (fderiv ℝ g (q p))) (g (q p) - v p.1)
  let J : (L →L[ℝ] Lᗮ) →L[ℝ] (Lᗮ →L[ℝ] L) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have hu : ContDiff ℝ m u :=
    L.orthogonalProjectionOnto.contDiff.comp (contDiff_id.sub contDiff_const)
  have hv : ContDiff ℝ m v :=
    Lᗮ.orthogonalProjectionOnto.contDiff.comp (contDiff_id.sub contDiff_const)
  have hq : ContDiff ℝ m q := (hu.comp contDiff_fst).add contDiff_snd
  have hmaps : MapsTo q V (ball (0 : L) (4 * R)) := by
    intro p hp
    have h1 : ‖u p.1‖ < 2 * R :=
      (L.norm_orthogonalProjectionOnto_apply_le (p.1 - o)).trans_lt
        (by simpa only [mem_ball, dist_eq_norm] using hp.1)
    have h2 : ‖p.2‖ < 2 * R := by simpa only [mem_ball, dist_zero_right] using hp.2
    rw [mem_ball, dist_zero_right]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hdg : ContDiffOn ℝ m (fderiv ℝ g) (ball (0 : L) (4 * R)) :=
    hg.fderiv_of_isOpen isOpen_ball (by simp)
  have hgm : ContDiffOn ℝ m g (ball (0 : L) (4 * R)) := hg.of_le (by simp)
  have he : ContDiffOn ℝ m e V :=
    (J.contDiff.comp_contDiffOn (hdg.comp hq.contDiffOn hmaps)).clm_apply
      ((hgm.comp hq.contDiffOn hmaps).sub (hv.comp contDiff_fst).contDiffOn)
  have hmn : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hdiff (t : L) (ht : t ∈ ball (0 : L) (4 * R)) :
      DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ (fderiv ℝ g) t := by
    exact ⟨(hgm.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt hmn,
      (hdg.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt hmn⟩
  have hcylinder : ball o R ×ˢ closedBall (0 : L) R ⊆ V := by
    intro p hp
    constructor
    · change dist p.1 o < 2 * R
      have hh : dist p.1 o < R := hp.1
      linarith
    · change dist p.2 0 < 2 * R
      have hh : dist p.2 0 ≤ R := hp.2
      linarith
  have hscaled (z : H) (hz : z ∈ ball o R) (n : L)
      (hn : n ∈ closedBall (0 : L) R) :
      ‖e (z, n)‖ ≤ R / 4 ∧ ‖fderiv ℝ (fun w : L => e (z, w)) n‖ ≤ 1 / 2 := by
    have hp : (z, n) ∈ V := hcylinder ⟨hz, hn⟩
    have ht : q (z, n) ∈ ball (0 : L) (4 * R) := hmaps hp
    have hvnorm : ‖v z‖ ≤ R :=
      (Lᗮ.norm_orthogonalProjectionOnto_apply_le (z - o)).trans
        (by simpa only [mem_ball, dist_eq_norm] using (show dist z o < R from hz).le)
    have hh := normal_graph_remainder_small_of_scaled_bounds g (u z + n) (v z) R a hR ha
      (hdiff _ ht).1 (hdiff _ ht).2 (hvalue _ ht) (hfirst _ ht) (hsecond _ ht) hvnorm
    refine ⟨hh.1, ?_⟩
    change ‖fderiv ℝ (fun w : L =>
      (ContinuousLinearMap.adjoint (fderiv ℝ g (u z + w))) (g (u z + w) - v z)) n‖ ≤ _
    rw [fderiv_comp_add_left (f := fun t : L =>
      (ContinuousLinearMap.adjoint (fderiv ℝ g t)) (g t - v z)) (u z)]
    exact hh.2
  have herr (p : H × L) (hp : p ∈ V) (i : ℕ) (hi : i ≤ m) :
      ‖iteratedFDeriv ℝ i e p‖ ≤ (3 * (4 : ℝ) ^ m) * a * R * (R⁻¹) ^ i := by
    have hh := norm_iteratedFDeriv_nearest_normal_equation_remainder_le L o g R a
      hR ha0 ha1 i (hg.of_le (by exact_mod_cast (by omega : i + 1 ≤ m + 1)))
      (fun k hk t ht => hjet k (by omega) t ht) p hp
    change ‖iteratedFDeriv ℝ i e p‖ ≤ (3 * (4 : ℝ) ^ i) * a * R * (R⁻¹) ^ i at hh
    apply hh.trans
    have hpow : (4 : ℝ) ^ i ≤ 4 ^ m := pow_le_pow_right₀ (by norm_num) hi
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) ha0)
        hR.le) (by positivity)
  have hemax : ContDiffOn ℝ (max m 1 : ℕ) e V := by
    simpa only [max_eq_left hm] using he
  obtain ⟨h, hh, hroot, hunique, hjets⟩ := hconstruct L H
    (ball o R) V isOpen_ball (isOpen_ball.prod isOpen_ball) R a hR ha0 ha1
    hcylinder e hemax (fun z hz n hn => (hscaled z hz n hn).1)
    (fun z hz n hn => (hscaled z hz n hn).2) herr
  refine ⟨h, ?_, hroot, hunique, hjets⟩
  simpa only [max_eq_left hm] using hh

end

section
open Set Metric Filter
open scoped ContDiff Topology
universe u

theorem exists_bound_nearest_tangent_correction_jets (m : ℕ) (hm : 1 ≤ m) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (L : Submodule ℝ H) [CompleteSpace L]
        (o : H) (g : L → Lᗮ) (W : Set H) (P : H → H) (R a : ℝ),
        0 < R → 0 ≤ a → a ≤ 1 / 100 →
        ContDiffOn ℝ (m + 1 : ℕ) g (ball (0 : L) (4 * R)) →
        (∀ i ≤ m + 1, ∀ t ∈ ball (0 : L) (4 * R),
          ‖iteratedFDeriv ℝ i g t‖ ≤ a * R * (R⁻¹) ^ i) →
        (∀ t ∈ ball (0 : L) (4 * R),
          o + orthogonalCoordinateSum L (t, g t) ∈ W) →
        (∀ y ∈ W ∩ ball o (3 * R), ∃ t ∈ ball (0 : L) (4 * R),
          y = o + orthogonalCoordinateSum L (t, g t)) →
        (∀ z ∈ ball o R, P z ∈ W ∧ IsMinOn (fun w => dist z w) W (P z)) →
        let c : H → L := fun z =>
          L.orthogonalProjectionOnto (P z - o) - L.orthogonalProjectionOnto (z - o)
        ContDiffOn ℝ m c (ball o R) ∧
          ∀ z ∈ ball o R, ∀ j ≤ m,
            ‖iteratedFDeriv ℝ j c z‖ ≤ B * a * R * (R⁻¹) ^ j := by
  obtain ⟨B, hB, hconstruct⟩ :=
    exists_uniform_nearest_normal_equation_correction_jets.{u} m hm
  refine ⟨B, hB, ?_⟩
  intro H _ _ _ L _ o g W P R a hR ha0 ha hg hjet hgraph hsheet hnearest
  obtain ⟨h, hh, _hroot, hunique, hjets⟩ := hconstruct H L o g R a hR ha0 ha hg hjet
  have hvalue (t : L) (ht : t ∈ ball (0 : L) (4 * R)) : ‖g t‖ ≤ a * R := by
    simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using hjet 0 (by omega) t ht
  have hfirst (t : L) (ht : t ∈ ball (0 : L) (4 * R)) : ‖fderiv ℝ g t‖ ≤ a := by
    have hh := hjet 1 (by omega) t ht
    simpa only [norm_iteratedFDeriv_one, pow_one, mul_assoc,
      mul_inv_cancel₀ hR.ne', mul_one] using hh
  have hsecond (t : L) (ht : t ∈ ball (0 : L) (4 * R)) :
      ‖fderiv ℝ (fderiv ℝ g) t‖ ≤ a / R := by
    have hn : ‖fderiv ℝ (fderiv ℝ g) t‖ = ‖iteratedFDeriv ℝ 2 g t‖ := by
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    rw [hn]
    calc
      _ ≤ a * R * (R⁻¹) ^ 2 := hjet 2 (by omega) t ht
      _ = a / R := by field_simp [hR.ne']
  let u : H → L := fun z => L.orthogonalProjectionOnto (z - o)
  let v : H → Lᗮ := fun z => Lᗮ.orthogonalProjectionOnto (z - o)
  let c : H → L := fun z => L.orthogonalProjectionOnto (P z - o) - u z
  have hg2 : ContDiffOn ℝ 2 g (ball (0 : L) (4 * R)) :=
    hg.of_le (by exact_mod_cast (by omega : 2 ≤ m + 1))
  have hdg : ContDiffOn ℝ 1 (fderiv ℝ g) (ball (0 : L) (4 * R)) :=
    hg2.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hdiff (t : L) (ht : t ∈ ball (0 : L) (4 * R)) :
      DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ (fderiv ℝ g) t :=
    ⟨(hg2.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt (by norm_num),
      (hdg.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt (by norm_num)⟩
  have heq (z : H) (hz : z ∈ ball o R) : c z = h z := by
    obtain ⟨_, _, t, ht, hrep⟩ := minimizer_mem_buffered_normal_graph L o g W R a
      hR ha hvalue hgraph hsheet z (P z) hz (hnearest z hz).1 (hnearest z hz).2
    have ht4 : t ∈ ball (0 : L) (4 * R) := by
      have ht' : dist t 0 < 5 * R / 2 := ht
      change dist t 0 < 4 * R
      linarith
    have hproj : L.orthogonalProjectionOnto (P z - o) = t := by
      have hsub : P z - o = (t : H) + (g t : H) := by
        rw [hrep]
        change (o + ((t : H) + (g t : H))) - o = _
        abel
      rw [hsub, map_add, L.orthogonalProjectionOnto_mem_subspace_eq_self,
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (g t).property,
        add_zero]
    have huz : o + orthogonalCoordinateSum L (u z, v z) = z := by
      change o + (L.starProjection (z - o) + Lᗮ.starProjection (z - o)) = z
      rw [L.starProjection_add_starProjection_orthogonal]
      abel
    have hmin : IsMinOn (fun w => dist (o + orthogonalCoordinateSum L (u z, v z)) w)
        W (o + orthogonalCoordinateSum L (t, g t)) := by
      rw [huz, ← hrep]
      exact (hnearest z hz).2
    have hstation := normal_equation_of_isMinOn_normal_graph L o g (ball 0 (4 * R))
      W (u z) t (v z) (isOpen_ball.mem_nhds ht4) (hdiff t ht4).1 hgraph hmin
    have hvnorm : ‖v z‖ ≤ R :=
      (Lᗮ.norm_orthogonalProjectionOnto_apply_le (z - o)).trans
        (by simpa only [dist_eq_norm] using (show dist z o < R from hz).le)
    have hsmall := (normal_graph_remainder_small_of_scaled_bounds g t (v z) R a hR ha
      (hdiff t ht4).1 (hdiff t ht4).2 (hvalue t ht4) (hfirst t ht4)
      (hsecond t ht4) hvnorm).1
    have hnsmall : ‖t - u z‖ ≤ R / 4 := by
      rw [eq_neg_of_add_eq_zero_left hstation, norm_neg]
      exact hsmall
    have hnmem : t - u z ∈ closedBall (0 : L) R := by
      rw [mem_closedBall, dist_zero_right]
      linarith
    have hcorrect : u z + (t - u z) = t := by abel
    have hzero : (t - u z) +
        (ContinuousLinearMap.adjoint (fderiv ℝ g (u z + (t - u z))))
          (g (u z + (t - u z)) - v z) = 0 := by
      simpa only [hcorrect] using hstation
    have hid := (hunique z hz (t - u z) hnmem).mp hzero
    change L.orthogonalProjectionOnto (P z - o) - u z = h z
    simpa only [hproj] using hid
  change ContDiffOn ℝ m c (ball o R) ∧ _
  refine ⟨hh.congr heq, ?_⟩
  intro z hz j hj
  have hevent : c =ᶠ[𝓝 z] h := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact heq y hy
  rw [(hevent.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hjets z hz j hj

end

section
open Set Metric Filter
open scoped ContDiff Topology Nat
universe u

theorem exists_bound_nearest_projection_error_jet (q : ℕ) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (L : Submodule ℝ H) [CompleteSpace L]
        (o : H) (g : L → Lᗮ) (W : Set H) (P : H → H) (R a : ℝ),
        0 < R → 0 ≤ a → a ≤ 1 / 100 →
        ContDiffOn ℝ (q + 1 : ℕ) g (ball (0 : L) (4 * R)) →
        (∀ i ≤ q + 1, ∀ t ∈ ball (0 : L) (4 * R),
          ‖iteratedFDeriv ℝ i g t‖ ≤ a * R * (R⁻¹) ^ i) →
        (∀ t ∈ ball (0 : L) (4 * R),
          o + orthogonalCoordinateSum L (t, g t) ∈ W) →
        (∀ y ∈ W ∩ ball o (3 * R), ∃ t ∈ ball (0 : L) (4 * R),
          y = o + orthogonalCoordinateSum L (t, g t)) →
        (∀ z ∈ ball o R, P z ∈ W ∧ IsMinOn (fun w => dist z w) W (P z)) →
        ContDiffOn ℝ q (fun z => P z - (o + L.starProjection (z - o))) (ball o R) ∧
          ∀ z ∈ ball o R,
            ‖iteratedFDeriv ℝ q (fun y => P y - (o + L.starProjection (y - o))) z‖ ≤
              C * a * R * (R⁻¹) ^ q := by
  obtain ⟨B, hB, hcorrection⟩ := exists_bound_nearest_tangent_correction_jets.{u} q hq
  refine ⟨B + (q ! : ℝ) * (max (1 + B) 1) ^ q, by positivity, ?_⟩
  intro H _ _ _ L _ o g W P R a hR ha0 ha hg hjet hgraph hsheet hnearest
  let u : H → L := fun z => L.orthogonalProjectionOnto (z - o)
  let c : H → L := fun z => L.orthogonalProjectionOnto (P z - o) - u z
  let T : H → L := fun z => u z + c z
  obtain ⟨hc, hcjet⟩ := hcorrection H L o g W P R a hR ha0 ha hg hjet hgraph hsheet hnearest
  change ContDiffOn ℝ q c (ball o R) at hc
  change ∀ z ∈ ball o R, ∀ j ≤ q,
    ‖iteratedFDeriv ℝ j c z‖ ≤ B * a * R * (R⁻¹) ^ j at hcjet
  have hu : ContDiff ℝ q u :=
    L.orthogonalProjectionOnto.contDiff.comp (contDiff_id.sub contDiff_const)
  have hT : ContDiffOn ℝ q T (ball o R) := hu.contDiffOn.add hc
  have hTproj (z : H) : T z = L.orthogonalProjectionOnto (P z - o) := by
    dsimp only [T, c]
    abel
  have hvalue (t : L) (ht : t ∈ ball (0 : L) (4 * R)) : ‖g t‖ ≤ a * R := by
    simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using hjet 0 (by omega) t ht
  have hrepresentation (z : H) (hz : z ∈ ball o R) :
      T z ∈ ball (0 : L) (4 * R) ∧ P z = o + orthogonalCoordinateSum L (T z, g (T z)) := by
    obtain ⟨_, _, t, ht, hrep⟩ := minimizer_mem_buffered_normal_graph L o g W R a
      hR ha hvalue hgraph hsheet z (P z) hz (hnearest z hz).1 (hnearest z hz).2
    have hproj : T z = t := by
      rw [hTproj]
      have hsub : P z - o = (t : H) + (g t : H) := by
        rw [hrep]
        change (o + ((t : H) + (g t : H))) - o = _
        abel
      rw [hsub, map_add, L.orthogonalProjectionOnto_mem_subspace_eq_self,
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (g t).property, add_zero]
    have ht4 : t ∈ ball (0 : L) (4 * R) := by
      have hh : dist t 0 < 5 * R / 2 := ht
      change dist t 0 < 4 * R
      linarith
    exact ⟨hproj.symm ▸ ht4, by simpa only [hproj] using hrep⟩
  have hmaps : MapsTo T (ball o R) (ball (0 : L) (4 * R)) :=
    fun z hz => (hrepresentation z hz).1
  have hgq : ContDiffOn ℝ q g (ball (0 : L) (4 * R)) := hg.of_le (by simp)
  have hgT : ContDiffOn ℝ q (g ∘ T) (ball o R) := hgq.comp hT hmaps
  have hcin : ContDiffOn ℝ q (fun z => (c z : H)) (ball o R) :=
    L.subtypeL.contDiff.comp_contDiffOn hc
  have hgin : ContDiffOn ℝ q (fun z => (g (T z) : H)) (ball o R) :=
    Lᗮ.subtypeL.contDiff.comp_contDiffOn hgT
  let error : H → H := fun z => (c z : H) + (g (T z) : H)
  have herr : ContDiffOn ℝ q error (ball o R) := hcin.add hgin
  have heq (z : H) (hz : z ∈ ball o R) :
      P z - (o + L.starProjection (z - o)) = error z := by
    rw [(hrepresentation z hz).2]
    change (o + ((T z : H) + (g (T z) : H))) - (o + (u z : H)) =
      (c z : H) + (g (T z) : H)
    change (o + (((u z : H) + (c z : H)) + (g (T z) : H))) - (o + (u z : H)) = _
    abel
  have hud : fderiv ℝ u = fun _ => L.orthogonalProjectionOnto := by
    funext z
    have hd : HasFDerivAt u L.orthogonalProjectionOnto z := by
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using
        L.orthogonalProjectionOnto.hasFDerivAt.comp (f := fun y : H => y - o) z
          ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const o)
    exact hd.fderiv
  have hujet (z : H) (i : ℕ) (hi : 1 ≤ i) :
      ‖iteratedFDeriv ℝ i u z‖ ≤ R * (R⁻¹) ^ i := by
    cases i with
    | zero => omega
    | succ i =>
      cases i with
      | zero =>
        rw [norm_iteratedFDeriv_one, hud, pow_one, mul_inv_cancel₀ hR.ne']
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro w
        simpa only [one_mul] using L.norm_orthogonalProjectionOnto_apply_le w
      | succ i =>
        rw [← norm_iteratedFDeriv_fderiv, hud,
          iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
        positivity
  refine ⟨herr.congr heq, ?_⟩
  intro z hz
  have hTjets (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ q) :
      ‖iteratedFDeriv ℝ i T z‖ ≤ (1 + B) * R * (R⁻¹) ^ i := by
    change ‖iteratedFDeriv ℝ i (fun y => u y + c y) z‖ ≤ _
    rw [fun_iteratedFDeriv_add_apply (hu.contDiffAt.of_le (by exact_mod_cast hi))
      ((hc.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by exact_mod_cast hi))]
    have ha1 : a ≤ 1 := by linarith
    have hcsmall : ‖iteratedFDeriv ℝ i c z‖ ≤ B * R * (R⁻¹) ^ i := by
      apply (hcjet z hz i hi).trans
      have hBa : B * a ≤ B := by nlinarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBa hR.le) (by positivity)
    have hh := (norm_add_le _ _).trans (add_le_add (hujet z i hi1) hcsmall)
    convert hh using 1; ring
  have hnormal := norm_iteratedFDeriv_comp_le_scaled_on_open T g (ball o R)
    (ball (0 : L) (4 * R)) isOpen_ball isOpen_ball hmaps q hT hgq z hz R a (1 + B) hR
    (fun i hi => hjet i (by omega) _ (hmaps hz)) hTjets
  have hcinorm : ‖iteratedFDeriv ℝ q (fun y => (c y : H)) z‖ =
      ‖iteratedFDeriv ℝ q c z‖ :=
    L.subtypeₗᵢ.norm_iteratedFDeriv_comp_left (hc.contDiffAt (isOpen_ball.mem_nhds hz)) le_rfl
  have hginorm : ‖iteratedFDeriv ℝ q (fun y => (g (T y) : H)) z‖ =
      ‖iteratedFDeriv ℝ q (g ∘ T) z‖ :=
    Lᗮ.subtypeₗᵢ.norm_iteratedFDeriv_comp_left (hgT.contDiffAt (isOpen_ball.mem_nhds hz)) le_rfl
  have hevent : (fun y => P y - (o + L.starProjection (y - o))) =ᶠ[𝓝 z] error := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact heq y hy
  rw [(hevent.iteratedFDeriv ℝ q).eq_of_nhds]
  change ‖iteratedFDeriv ℝ q (fun y => (c y : H) + (g (T y) : H)) z‖ ≤ _
  rw [fun_iteratedFDeriv_add_apply (hcin.contDiffAt (isOpen_ball.mem_nhds hz))
    (hgin.contDiffAt (isOpen_ball.mem_nhds hz))]
  have hh := (norm_add_le _ _).trans (add_le_add
    (hcinorm.le.trans (hcjet z hz q le_rfl)) (hginorm.le.trans hnormal))
  convert hh using 1; ring

end

section
open Set Metric
open scoped ContDiff Topology
universe u

theorem exists_uniform_buffered_normal_graph_nearest_all_jets :
    ∃ c : ℕ → ℝ, (∀ q, 0 ≤ c q) ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (L : Submodule ℝ H) [FiniteDimensional ℝ L]
        (m : ℕ), 1 ≤ m →
        ∀ (o : H) (g : L → Lᗮ) (W : Set H) (R a : ℝ),
        0 < R → 0 ≤ a → a ≤ 1 / 100 →
        ContDiffOn ℝ (m + 1 : ℕ) g (ball (0 : L) (4 * R)) →
        (∀ i ≤ m + 1, ∀ t ∈ ball (0 : L) (4 * R),
          ‖iteratedFDeriv ℝ i g t‖ ≤ a * R * (R⁻¹) ^ i) →
        (∀ t ∈ ball (0 : L) (4 * R),
          o + orthogonalCoordinateSum L (t, g t) ∈ W) →
        (∀ y ∈ W ∩ ball o (3 * R), ∃ t ∈ ball (0 : L) (4 * R),
          y = o + orthogonalCoordinateSum L (t, g t)) →
        ∃ P : H → H, ContDiffOn ℝ m P (ball o R) ∧
          (∀ z ∈ ball o R, P z ∈ W ∧ IsMinOn (fun y => dist z y) W (P z) ∧
            (∀ y ∈ W, IsMinOn (fun w => dist z w) W y → y = P z) ∧
            ‖P z - (o + L.starProjection (z - o))‖ ≤ 3 * a * R ∧
            ‖fderiv ℝ P z - L.starProjection‖ ≤ 7 * a ∧
            Module.finrank ℝ (LinearMap.range (fderiv ℝ P z).toLinearMap) =
              Module.finrank ℝ L ∧
            ∀ q, 2 ≤ q → q ≤ m →
              ‖iteratedFDeriv ℝ q (fun y => P y - (o + L.starProjection (y - o))) z‖ ≤
                c q * a * R * (R⁻¹) ^ q) ∧
          (ContDiffOn ℝ ∞ g (ball (0 : L) (4 * R)) → ContDiffOn ℝ ∞ P (ball o R)) := by
  classical
  choose c hc hbound using
    (fun q : ℕ => exists_bound_nearest_projection_error_jet.{u} (max q 1) (le_max_right _ _))
  refine ⟨c, hc, ?_⟩
  intro H _ _ _ L _ m hm o g W R a hR ha0 ha hg hjet hgraph hsheet
  have hvalue (t : L) (ht : t ∈ ball (0 : L) (4 * R)) : ‖g t‖ ≤ a * R := by
    simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using hjet 0 (by omega) t ht
  have hfirst (t : L) (ht : t ∈ ball (0 : L) (4 * R)) : ‖fderiv ℝ g t‖ ≤ a := by
    have hh := hjet 1 (by omega) t ht
    simpa only [norm_iteratedFDeriv_one, pow_one, mul_assoc,
      mul_inv_cancel₀ hR.ne', mul_one] using hh
  have hsecond (t : L) (ht : t ∈ ball (0 : L) (4 * R)) :
      ‖fderiv ℝ (fderiv ℝ g) t‖ ≤ a / R := by
    have hn : ‖fderiv ℝ (fderiv ℝ g) t‖ = ‖iteratedFDeriv ℝ 2 g t‖ := by
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    rw [hn]
    calc
      _ ≤ a * R * (R⁻¹) ^ 2 := hjet 2 (by omega) t ht
      _ = a / R := by field_simp [hR.ne']
  obtain ⟨P, hP, hmin⟩ := exists_contDiffOn_unique_nearest_buffered_normal_graph_with_bounds
    L o g W R a m hm hR ha hg hvalue hfirst hsecond hgraph hsheet
  have hnearest : ∀ z ∈ ball o R, P z ∈ W ∧ IsMinOn (fun w => dist z w) W (P z) :=
    fun z hz => ⟨(hmin z hz).1, (hmin z hz).2.1⟩
  refine ⟨P, hP, ?_, ?_⟩
  · intro z hz
    have hp := hmin z hz
    refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
      hp.2.2.2.2.2, ?_⟩
    intro q hq2 hqm
    have hq1 : 1 ≤ q := by omega
    have hbq := hbound q
    rw [max_eq_left hq1] at hbq
    have hqg : ContDiffOn ℝ (q + 1 : ℕ) g (ball (0 : L) (4 * R)) :=
      hg.of_le (by exact_mod_cast (by omega : q + 1 ≤ m + 1))
    have hqjet : ∀ i ≤ q + 1, ∀ t ∈ ball (0 : L) (4 * R),
        ‖iteratedFDeriv ℝ i g t‖ ≤ a * R * (R⁻¹) ^ i :=
      fun i hi t ht => hjet i (by omega) t ht
    exact (hbq H L o g W P R a hR ha0 ha hqg hqjet hgraph hsheet hnearest).2 z hz
  · intro hgsmooth
    obtain ⟨Q, hQ, hQmin⟩ := exists_smooth_unique_nearest_buffered_normal_graph
      L o g W R a hR ha hgsmooth hvalue hfirst hsecond hgraph hsheet
    apply hQ.congr
    intro z hz
    exact ((hmin z hz).2.2.1 (Q z) (hQmin z hz).1 (hQmin z hz).2.1).symm

end

end DifferentialGeometry.Analysis
