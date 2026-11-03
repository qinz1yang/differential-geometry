module

public import DifferentialGeometry.Topology.Manifold.DiskPolarRemodel
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Nontrivial.Defs
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.FunLike.IsApply
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Abs
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Order.Group
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Function Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DifferentialGeometry.Topology.Manifold

section Plane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem contDiffOn_boundaryPolarMap_of_contDiffOn {G : E → ℝ} {W : Set E} (hW : IsOpen W)
    (hG : ContDiffOn ℝ ∞ G W) (c κ : ℝ) :
    ContDiffOn ℝ ∞ (boundaryPolarMap G c κ) (W ∩ {z | z ≠ 0}) := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  exact (contDiffAt_const.add (contDiffAt_const.mul
    ((hG.contDiffAt (hW.mem_nhds hz.1)).sub contDiffAt_const))).smul
    (((contDiffAt_norm ℝ hz.2).inv (norm_ne_zero_iff.mpr hz.2)).smul contDiffAt_id)

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem exists_planePolarGerm {G : E → ℝ} {W : Set E} (hW : IsOpen W)
    (hSW : sphere (0 : E) 1 ⊆ W) (hG : ContDiffOn ℝ ∞ G W) {c : ℝ}
    (hGc : ∀ y : E, ‖y‖ = 1 → G y = c) (hle : ∀ y ∈ W, ‖y‖ ≤ 1 → G y ≤ c)
    (hreg : ∀ y : E, ‖y‖ = 1 → fderiv ℝ G y ≠ 0) {κ : ℝ} (hκ : 0 < κ) :
    ∃ F : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞, sphere (0 : E) 1 ⊆ F.source ∧
      EqOn F id (sphere (0 : E) 1) ∧
      (∀ w ∈ F.source, F w ∈ W ∧ G (F w) = c + κ * (‖w‖ - 1)) ∧
      MapsTo F ((ball (0 : E) 1)ᶜ ∩ F.source) (ball (0 : E) 1)ᶜ := by
  exact DifferentialGeometry.Analysis.Calculus.exists_polar_normal_form hW hSW hG hGc hle hreg hκ

end Plane

section Disk

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

theorem exists_diskDiffeomorph_polar_twoSided {m : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N]
    (j : PartialDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) (EuclideanSpace ℝ (Fin (m + 1))) N ∞)
    (hj : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), ‖y‖ = 1 → y ∈ j.source)
    {T : N → ℝ} {V : Set N} (hV : IsOpen V)
    (hjV : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), ‖y‖ = 1 → j y ∈ V)
    (hT : ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ T V) {c : ℝ}
    (hTc : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), ‖y‖ = 1 → T (j y) = c)
    (hTle : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), ‖y‖ ≤ 1 → j y ∈ V → T (j y) ≤ c)
    (hreg : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), ‖y‖ = 1 →
      mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) T (j y) ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < η ∧
      ∃ ψ : ClosedCell (m + 1) ≃ₘ⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ ClosedCell (m + 1),
      ∃ C : PartialDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) (EuclideanSpace ℝ (Fin (m + 1))) N ∞,
        C.source = {z : EuclideanSpace ℝ (Fin (m + 1)) | |‖z‖ - 1| < δ} ∧
        (∀ z ∈ C.source, C z ∈ V ∧ T (C z) = c + κ * (‖z‖ - 1)) ∧
        (∀ z : EuclideanSpace ℝ (Fin (m + 1)), ‖z‖ = 1 → C z = j z) ∧
        (∀ z : ClosedCell (m + 1), 1 - δ < ‖(z : EuclideanSpace ℝ (Fin (m + 1)))‖ →
          C (z : EuclideanSpace ℝ (Fin (m + 1))) =
            j ((ψ z : ClosedCell (m + 1)) : EuclideanSpace ℝ (Fin (m + 1)))) ∧
        (∀ z : ClosedCell (m + 1), ‖(z : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 → ψ z = z) ∧
        (∀ z : ClosedCell (m + 1), ‖(z : EuclideanSpace ℝ (Fin (m + 1)))‖ ≤ 1 - η →
          ψ z = z) := by
  set W : Set (EuclideanSpace ℝ (Fin (m + 1))) := j.source ∩ j ⁻¹' V with hWdef
  have hW : IsOpen W := j.contMDiffOn.continuousOn.isOpen_inter_preimage j.open_source hV
  have hSW : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ⊆ W := fun y hy =>
    ⟨hj y (mem_sphere_zero_iff_norm.mp hy), hjV y (mem_sphere_zero_iff_norm.mp hy)⟩
  have hu : ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ (T ∘ j) W :=
    hT.comp (j.contMDiffOn.mono inter_subset_left) (fun y hy => hy.2)
  have hud : ContDiffOn ℝ ∞ (T ∘ j) W := contMDiffOn_iff_contDiffOn.mp hu
  have hureg : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), ‖y‖ = 1 → fderiv ℝ (T ∘ j) y ≠ 0 := by
    intro y hy h0
    have hys := hj y hy
    have hTd : MDifferentiableAt (𝓡 (m + 1)) 𝓘(ℝ, ℝ) T (j y) :=
      ((hT _ (hjV y hy)).contMDiffAt (hV.mem_nhds (hjV y hy))).mdifferentiableAt (by simp)
    have hjd : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) j y := j.mdifferentiableAt (by simp) hys
    have h0' : mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) (T ∘ j) y = 0 := by
      rw [mfderiv_eq_fderiv]
      exact h0
    rw [mfderiv_comp y hTd hjd] at h0'
    obtain ⟨e, he⟩ :=
      (PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ j hys).isInvertible_mfderiv (by simp)
    apply hreg y hy
    ext v
    have h1 := congrArg (fun L => L (e.symm v)) h0'
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at h1
    rw [← he, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at h1
    rw [h1, zero_apply]
  obtain ⟨F, hSF, hFfix, hFval, hFmap⟩ := exists_planePolarGerm hW hSW hud hTc
    (fun y hy hy1 => hTle y hy1 hy.2) hureg hκ
  have hOo : IsOpen {x : EuclideanSpace ℝ (Fin (m + 1)) | 1 - η < ‖x‖} :=
    isOpen_lt continuous_const continuous_norm
  have hSO : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ⊆
      {x : EuclideanSpace ℝ (Fin (m + 1)) | 1 - η < ‖x‖} := fun x hx => by
    change 1 - η < ‖x‖
    rw [mem_sphere_zero_iff_norm.mp hx]
    linarith
  obtain ⟨V', hV'o, hSV', hV'F, Φ, -, -, -, hΦ1, hfixΦ, hball, L, -, hLO, hLid⟩ :=
    F.exists_contDiff_compact_isotopy_eqOn_sphere_neighborhood_of_mapsTo_compl_ball one_pos hSF
      hFfix hFmap hOo hSO
  obtain ⟨δ₂, hδ₂, hthickV⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1).exists_thickening_subset_open hV'o
      hSV'
  let ψ := closedCellDiffeomorph (m := m) (Φ 1) (hball 1 ⟨zero_le_one, le_rfl⟩)
  set δ : ℝ := min δ₂ (η / 2) with hδdef
  have hδ0 : 0 < δ := lt_min hδ₂ (by positivity)
  have hδη : δ < η := (min_le_right _ _).trans_lt (by linarith)
  let A : Set (EuclideanSpace ℝ (Fin (m + 1))) := {z | |‖z‖ - 1| < δ}
  have hAo : IsOpen A := isOpen_lt ((continuous_norm.sub continuous_const).abs) continuous_const
  have hAV' : ∀ z ∈ A, z ∈ V' := by
    intro z hz
    have hz' : |‖z‖ - 1| < δ := hz
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hz'
      norm_num at hz'
      linarith [min_le_right δ₂ (η / 2)]
    exact hthickV (mem_thickening_sphere_of_abs_norm_sub_one_lt hz0
      (hz'.trans_le (min_le_left _ _)))
  let C := (DifferentialGeometry.Topology.PartialDiffeomorph.restrict F A hAo).trans j
  have hCapp : ∀ z, C z = j (F z) := fun _ => rfl
  have hCsrc : C.source = A := by
    ext z
    change z ∈ (F.source ∩ A) ∩ F ⁻¹' j.source ↔ z ∈ A
    constructor
    · intro hz
      exact hz.1.2
    · intro hz
      exact ⟨⟨hV'F (hAV' z hz), hz⟩, (hFval z (hV'F (hAV' z hz))).1.1⟩
  refine ⟨δ, hδ0, hδη, ψ, C, hCsrc, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [hCsrc] at hz
    obtain ⟨hFW, hFT⟩ := hFval z (hV'F (hAV' z hz))
    exact ⟨hFW.2, hFT⟩
  · intro z hz
    rw [hCapp, hFfix (mem_sphere_zero_iff_norm.mpr hz)]
    rfl
  · intro z hz
    have hz1 : ‖(z : EuclideanSpace ℝ (Fin (m + 1)))‖ ≤ 1 := z.2
    have hzA : (z : EuclideanSpace ℝ (Fin (m + 1))) ∈ A := by
      change |‖(z : EuclideanSpace ℝ (Fin (m + 1)))‖ - 1| < δ
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    have hψz : ((ψ z : ClosedCell (m + 1)) : EuclideanSpace ℝ (Fin (m + 1))) = F z :=
      hΦ1 (hAV' _ hzA)
    rw [hCapp, hψz]
  · intro z hz
    apply Subtype.ext
    exact (hfixΦ 1).1 (mem_sphere_zero_iff_norm.mpr hz)
  · intro z hz
    apply Subtype.ext
    have hzL : (z : EuclideanSpace ℝ (Fin (m + 1))) ∈ Lᶜ := fun hL => by
      have := hLO hL
      change 1 - η < ‖(z : EuclideanSpace ℝ (Fin (m + 1)))‖ at this
      linarith
    exact (hLid 1).1 hzL

theorem exists_diskModel_polar_twoSided {m : ℕ} {N S : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N] [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) S]
    (D₀ : ClosedCell (m + 1) ≃ₘ⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ S) (ι : S → N)
    (j : PartialDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) (EuclideanSpace ℝ (Fin (m + 1))) N ∞)
    (hj : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), ‖y‖ = 1 → y ∈ j.source)
    (hjD : ∀ z : ClosedCell (m + 1), j (z : EuclideanSpace ℝ (Fin (m + 1))) = ι (D₀ z))
    {T : N → ℝ} {V : Set N} (hV : IsOpen V)
    (hjV : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), ‖y‖ = 1 → j y ∈ V)
    (hT : ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ T V) {c : ℝ}
    (hTc : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), ‖y‖ = 1 → T (j y) = c)
    (hTle : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), ‖y‖ ≤ 1 → j y ∈ V → T (j y) ≤ c)
    (hreg : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), ‖y‖ = 1 →
      mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) T (j y) ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < η ∧
      ∃ D : ClosedCell (m + 1) ≃ₘ⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ S,
      ∃ C : PartialDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) (EuclideanSpace ℝ (Fin (m + 1))) N ∞,
        C.source = {z : EuclideanSpace ℝ (Fin (m + 1)) | |‖z‖ - 1| < δ} ∧
        (∀ z ∈ C.source, C z ∈ V ∧ T (C z) = c + κ * (‖z‖ - 1)) ∧
        (∀ z : EuclideanSpace ℝ (Fin (m + 1)), ‖z‖ = 1 → C z = j z) ∧
        (∀ z : ClosedCell (m + 1), 1 - δ < ‖(z : EuclideanSpace ℝ (Fin (m + 1)))‖ →
          ι (D z) = C (z : EuclideanSpace ℝ (Fin (m + 1)))) ∧
        (∀ z : ClosedCell (m + 1), ‖(z : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 → D z = D₀ z) ∧
        (∀ z : ClosedCell (m + 1), ‖(z : EuclideanSpace ℝ (Fin (m + 1)))‖ ≤ 1 - η →
          D z = D₀ z) := by
  obtain ⟨δ, hδ0, hδη, ψ, C, hCs, hCT, hCS, hCψ, hψS, hψη⟩ :=
    exists_diskDiffeomorph_polar_twoSided j hj hV hjV hT hTc hTle hreg hκ hη0 hη1
  refine ⟨δ, hδ0, hδη, ψ.trans D₀, C, hCs, hCT, hCS, ?_, ?_, ?_⟩
  · intro z hz
    change ι (D₀ (ψ z)) = C (z : EuclideanSpace ℝ (Fin (m + 1)))
    rw [← hjD, hCψ z hz]
  · intro z hz
    change D₀ (ψ z) = D₀ z
    rw [hψS z hz]
  · intro z hz
    change D₀ (ψ z) = D₀ z
    rw [hψη z hz]

theorem exists_polarCollar_twoSided_normSq (m : ℕ) {κ : ℝ} (hκ : 0 < κ) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < η ∧
      ∃ ψ : ClosedCell (m + 1) ≃ₘ⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ ClosedCell (m + 1),
      ∃ C : PartialDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) (EuclideanSpace ℝ (Fin (m + 1)))
          (EuclideanSpace ℝ (Fin (m + 1))) ∞,
        C.source = {z : EuclideanSpace ℝ (Fin (m + 1)) | |‖z‖ - 1| < δ} ∧
        (∀ z ∈ C.source, ‖C z‖ ^ 2 = 1 + κ * (‖z‖ - 1)) ∧
        (∀ z : EuclideanSpace ℝ (Fin (m + 1)), ‖z‖ = 1 → C z = z) ∧
        (∀ z : ClosedCell (m + 1), 1 - δ < ‖(z : EuclideanSpace ℝ (Fin (m + 1)))‖ →
          C (z : EuclideanSpace ℝ (Fin (m + 1))) =
            ((ψ z : ClosedCell (m + 1)) : EuclideanSpace ℝ (Fin (m + 1)))) ∧
        (∀ z : ClosedCell (m + 1), ‖(z : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 → ψ z = z) ∧
        (∀ z : ClosedCell (m + 1), ‖(z : EuclideanSpace ℝ (Fin (m + 1)))‖ ≤ 1 - η →
          ψ z = z) := by
  let j := (Diffeomorph.refl (𝓡 (m + 1)) (EuclideanSpace ℝ (Fin (m + 1))) ∞).toPartialDiffeomorph
  have hjapp : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), j y = y := fun _ => rfl
  have hreg : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), ‖y‖ = 1 →
      mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) (fun x : EuclideanSpace ℝ (Fin (m + 1)) => ‖x‖ ^ 2) (j y) ≠
        0 := by
    intro y hy h0
    rw [hjapp] at h0
    have h2 : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin (m + 1)) => ‖x‖ ^ 2) y = 0 := by
      rw [mfderiv_eq_fderiv] at h0
      exact h0
    rw [fderiv_norm_sq_apply] at h2
    have h1 := DFunLike.congr_fun h2 y
    simp [hy] at h1
  obtain ⟨δ, hδ0, hδη, ψ, C, hCs, hCT, hCS, hCψ, hψS, hψη⟩ :=
    exists_diskDiffeomorph_polar_twoSided j (fun y _ => mem_univ y) isOpen_univ
      (fun y _ => mem_univ (j y)) (contDiff_norm_sq ℝ).contMDiff.contMDiffOn (c := 1)
      (fun y hy => by rw [hjapp, hy, one_pow])
      (fun y hy _ => by rw [hjapp]; exact pow_le_one₀ (norm_nonneg y) hy) hreg hκ hη0 hη1
  exact ⟨δ, hδ0, hδη, ψ, C, hCs, fun z hz => (hCT z hz).2, hCS, hCψ, hψS, hψη⟩

end Disk

end DifferentialGeometry.Topology.Manifold
