module

public import DifferentialGeometry.Topology.Handle.Manifold
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPiece

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem hasGroupoid_chartedSpaceOfHomeomorph {n : ℕ} {X X' : Type*} [TopologicalSpace X]
    [TopologicalSpace X'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [HasGroupoid X (plGroupoid n)] (h : X' ≃ₜ X) :
    @HasGroupoid _ _ X' _ (Handle.chartedSpaceOfHomeomorph h) (plGroupoid n) := by
  let := Handle.chartedSpaceOfHomeomorph (H := EuclideanSpace ℝ (Fin n)) h
  have hmid : h.toOpenPartialHomeomorph.symm.trans h.toOpenPartialHomeomorph =
      (OpenPartialHomeomorph.refl X : OpenPartialHomeomorph X X) := by
    apply OpenPartialHomeomorph.ext
    · intro x
      change h.toPartialEquiv.toFun (h.toOpenPartialHomeomorph.symm x) = x
      exact h.right_inv x
    · intro x
      change h.toPartialEquiv.toFun (h.toOpenPartialHomeomorph.symm x) = x
      exact h.right_inv x
    · ext x
      simp
  refine ⟨fun he he' => ?_⟩
  rcases he with ⟨e₁, he₁, rfl⟩
  rcases he' with ⟨e₂, he₂, rfl⟩
  have htrans : (h.toOpenPartialHomeomorph.trans e₁).symm.trans
      (h.toOpenPartialHomeomorph.trans e₂) = e₁.symm.trans e₂ := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
      ← OpenPartialHomeomorph.trans_assoc (e'' := e₂), hmid]
    simp
  rw [htrans]
  exact HasGroupoid.compatible he₁ he₂

theorem nonempty_plPieceIn_preimage_of_homeomorph {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {X X' : Type*} [TopologicalSpace X]
    [TopologicalSpace X'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (h : X' ≃ₜ X) {Y : Set X}
    (S : PLPieceIn E n X Y) :
    Nonempty (@PLPieceIn E _ _ n X' _ (Handle.chartedSpaceOfHomeomorph h) (h ⁻¹' Y)) := by
  let := Handle.chartedSpaceOfHomeomorph (H := EuclideanSpace ℝ (Fin n)) h
  have hY : BijOn h.symm Y (h ⁻¹' Y) := by
    have hb := h.symm.injective.injOn.bijOn_image (s := Y)
    rwa [h.image_symm] at hb
  have hinj : InjOn (h.symm ∘ S.map) S.complex.space :=
    h.symm.injective.comp_injOn S.bijOn.injOn
  refine ⟨{
    complex := S.complex
    finite_faces := S.finite_faces
    map := h.symm ∘ S.map
    bijOn := hY.comp S.bijOn
    continuousOn := h.symm.continuous.comp_continuousOn S.continuousOn
    isPiecewiseAffineOn_chart := ?_
    isPiecewiseAffineOn_chart_symm := ?_ }⟩
  · rintro _ ⟨e₀, he₀, rfl⟩
    have hfun : (h.toOpenPartialHomeomorph.trans e₀) ∘ (h.symm ∘ S.map) = e₀ ∘ S.map :=
      funext fun z => by simp
    have hset : (h.symm ∘ S.map) ⁻¹' (h.toOpenPartialHomeomorph.trans e₀).source =
        S.map ⁻¹' e₀.source := by
      ext z
      simp
    rw [hfun, hset]
    exact S.isPiecewiseAffineOn_chart e₀ he₀
  · rintro _ ⟨e₀, he₀, rfl⟩
    have hset : (h.toOpenPartialHomeomorph.trans e₀).target ∩
        (h.toOpenPartialHomeomorph.trans e₀).symm ⁻¹' (h ⁻¹' Y) = e₀.target ∩ e₀.symm ⁻¹' Y := by
      ext w
      simp
    rw [hset]
    refine (S.isPiecewiseAffineOn_chart_symm e₀ he₀).congr ?_
    rintro w ⟨-, hw⟩
    obtain ⟨a, ha, haw⟩ := S.bijOn.surjOn hw
    have h1 : (h.toOpenPartialHomeomorph.trans e₀).symm w = (h.symm ∘ S.map) a := by
      simp [haw]
    simp only [Function.comp_apply]
    rw [h1, hinj.leftInvOn_invFunOn ha, ← haw, S.bijOn.injOn.leftInvOn_invFunOn ha]

end DifferentialGeometry.Topology.PiecewiseLinear
