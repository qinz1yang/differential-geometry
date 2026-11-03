module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

theorem dense_lipschitz
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [T2Space Y] [CompleteSpace Y] {D : Set X} (hD : Dense D) {K : NNReal}
    (F : D → Y) (hF : LipschitzWith K F) :
    LipschitzWith K (Dense.extend hD F) := by
  have hFcont : Continuous F := hF.continuous
  have hext_cont : Continuous (Dense.extend hD F) :=
    (hD.uniformContinuous_extend hF.uniformContinuous).continuous
  have hext_eq : ∀ x : D, Dense.extend hD F (x : X) = F x :=
    fun x ↦ hD.extend_eq hFcont x
  have hlipD : LipschitzOnWith K (Dense.extend hD F) D := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr (fun x hx y hy ↦ ?_)
    let xd : D := ⟨x, hx⟩
    let yd : D := ⟨y, hy⟩
    rw [show Dense.extend hD F x = F xd by simpa [xd] using hext_eq xd,
      show Dense.extend hD F y = F yd by simpa [yd] using hext_eq yd]
    simpa [xd, yd, Subtype.dist_eq] using hF.dist_le_mul xd yd
  have hlip_closure : LipschitzOnWith K (Dense.extend hD F) (closure D) :=
    hlipD.closure hext_cont.continuousOn
  rw [hD.closure_eq, lipschitzOnWith_univ] at hlip_closure
  exact hlip_closure

theorem mixed_of_dense
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] {D : Set X} (hD : Dense D)
    (N : X → Y) (hN : Continuous N) (J : X → Z) (hJ : Continuous J)
    (A B : Real)
    (hDense : ∀ x ∈ D, ∀ y ∈ D,
      ‖N x - N y‖ ≤
        A * max ‖J x‖ ‖J y‖ * ‖x - y‖ + B * ‖J (x - y)‖) :
    ∀ x y : X,
      ‖N x - N y‖ ≤
        A * max ‖J x‖ ‖J y‖ * ‖x - y‖ + B * ‖J (x - y)‖ := by
  let lhs : X × X → Real := fun p ↦ ‖N p.1 - N p.2‖
  let rhs : X × X → Real := fun p ↦
    A * max ‖J p.1‖ ‖J p.2‖ * ‖p.1 - p.2‖ + B * ‖J (p.1 - p.2)‖
  have hlhs : Continuous lhs := by
    dsimp only [lhs]
    exact ((hN.comp continuous_fst).sub (hN.comp continuous_snd)).norm
  have hrhs : Continuous rhs := by
    dsimp only [rhs]
    apply Continuous.add
    · exact (continuous_const.mul
        (((hJ.comp continuous_fst).norm).max
          ((hJ.comp continuous_snd).norm))).mul
        (continuous_fst.sub continuous_snd).norm
    · exact continuous_const.mul
        (hJ.comp (continuous_fst.sub continuous_snd)).norm
  have hclosed : IsClosed {p | lhs p ≤ rhs p} := isClosed_le hlhs hrhs
  have hsub : D ×ˢ D ⊆ {p | lhs p ≤ rhs p} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact hDense x hx y hy
  have huniv : {p | lhs p ≤ rhs p} = Set.univ := by
    refine Set.eq_univ_of_univ_subset ?_
    rw [← (hD.prod hD).closure_eq]
    exact hclosed.closure_subset_iff.mpr hsub
  intro x y
  have hxy : ((x, y) : X × X) ∈ {p | lhs p ≤ rhs p} := by
    rw [huniv]
    trivial
  exact hxy

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

end

namespace DifferentialGeometry.Analysis

theorem coercive_of_denseRange
    {X H : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (e : X → H) (he : DenseRange e) (hnorm : ∀ x, ‖e x‖ = ‖x‖)
    (B : H →L[ℝ] H →L[ℝ] ℝ) {c : ℝ} (_hc : 0 < c)
    (h : ∀ x, c * ‖x‖ ^ 2 ≤ B (e x) (e x)) :
    ∀ u : H, c * ‖u‖ ^ 2 ≤ B u u := by
  have hclosed : IsClosed {u : H | c * ‖u‖ ^ 2 ≤ B u u} := by
    exact isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      (B.continuous.clm_apply continuous_id)
  have hrange : Set.range e ⊆ {u : H | c * ‖u‖ ^ 2 ≤ B u u} := by
    rintro _ ⟨x, rfl⟩
    change c * ‖e x‖ ^ 2 ≤ B (e x) (e x)
    rw [hnorm x]
    exact h x
  have huniv : (Set.univ : Set H) ⊆ {u : H | c * ‖u‖ ^ 2 ≤ B u u} := by
    rw [← he.closure_eq]
    exact hclosed.closure_subset_iff.mpr hrange
  intro u
  exact huniv (Set.mem_univ u)

end DifferentialGeometry.Analysis
