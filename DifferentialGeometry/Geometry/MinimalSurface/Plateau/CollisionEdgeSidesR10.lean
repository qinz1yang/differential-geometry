import DifferentialGeometry.Geometry.MinimalSurface.Plateau.RelRegularNbhdR10
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexBoundary
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped Topology Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.Geometry

universe u

section Faces

variable {M : Type u}

def openImageFace_R10 (F : ℂ → M) (α : ℂ → ℂ) (s : Finset ℂ) : Set M :=
  F '' (α '' openSimplex s)

def IsHalfSheetGerm_R10 (F : ℂ → M) (T : _root_.Geometry.SimplicialComplex ℝ ℂ) (α : ℂ → ℂ)
    (e σ : Finset ℂ) : Prop :=
  σ ∈ T.faces ∧ σ.card = 3 ∧ ∃ e' ∈ T.faces, e'.card = 2 ∧ e' ⊆ σ ∧
    openImageFace_R10 F α e' = openImageFace_R10 F α e

end Faces

section Edge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M]

def IsTransverseCollisionEdge_R10 (F : ℂ → M) (α : ℂ → ℂ) (e : Finset ℂ) : Prop :=
  e.card = 2 ∧ ∀ z ∈ α '' openSimplex e,
    z ∈ Metric.ball (0 : ℂ) 1 ∧ (∃ w ∈ Metric.ball (0 : ℂ) 1, w ≠ z ∧ F w = F z) ∧
    ∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ z → F w = F z →
      Function.Surjective
        ((show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F z).coprod
          (-(show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F w)))

end Edge

section Sides

variable {M : Type u} [TopologicalSpace M]

def IsTwoSidedFace_R10 (Nb : Set M) (R : M → M) (O : Set M) (sd : Bool → Set M) : Prop :=
  Disjoint (sd true) (sd false) ∧ sd true ∪ sd false = frontier Nb ∩ R ⁻¹' O ∧
  ∀ b, IsPreconnected (sd b) ∧ InjOn R (sd b) ∧ R '' sd b = O ∧
    ∃ sec : M → M, ContinuousOn sec O ∧ ∀ y ∈ O, sec y ∈ sd b ∧ R (sec y) = y

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]

def HasRealizedRotationSystem_R10 (F : ℂ → M) (T : _root_.Geometry.SimplicialComplex ℝ ℂ)
    (α : ℂ → ℂ) (Nb : Set M) (R : M → M) (side : Finset ℂ → Bool → Set M) (e : Finset ℂ) :
    Prop :=
  ∃ (m : ℕ) (germ sheetEdge : Fin (2 * m) → Finset ℂ) (opp : Fin (2 * m) → Fin (2 * m))
    (out : Fin (2 * m) → Bool) (sector : Fin (2 * m) → Set M),
    0 < m ∧ Function.Injective germ ∧
    (∀ σ, IsHalfSheetGerm_R10 F T α e σ ↔ ∃ j, germ j = σ) ∧
    (∀ j, sheetEdge j ∈ T.faces ∧ (sheetEdge j).card = 2 ∧ sheetEdge j ⊆ germ j ∧
      openImageFace_R10 F α (sheetEdge j) = openImageFace_R10 F α e) ∧
    (∀ j, opp (opp j) = j ∧ opp j ≠ j ∧ sheetEdge (opp j) = sheetEdge j) ∧
    (IsTransverseCollisionEdge_R10 (E := E) F α e →
      ∀ j, sheetEdge (finRotate (2 * m) j) ≠ sheetEdge j) ∧
    (⋃ j, sector j) = frontier Nb ∩ R ⁻¹' openImageFace_R10 F α e ∧
    Pairwise (fun j k => Disjoint (sector j) (sector k)) ∧
    ∀ j, IsPreconnected (sector j) ∧ R '' sector j = openImageFace_R10 F α e ∧
      closure (side (germ j) (out j)) ∩ R ⁻¹' openImageFace_R10 F α e ⊆ sector j ∧
      closure (side (germ (finRotate (2 * m) j)) (!out (finRotate (2 * m) j))) ∩
        R ⁻¹' openImageFace_R10 F α e ⊆ sector j ∧
      (closure (side (germ j) (out j)) ∩ sector j).Nonempty ∧
      (closure (side (germ (finRotate (2 * m) j)) (!out (finRotate (2 * m) j))) ∩
        sector j).Nonempty

def IsSectorControlledCollapse_R10 (F : ℂ → M) (T : _root_.Geometry.SimplicialComplex ℝ ℂ)
    (α : ℂ → ℂ) (Nb : Set M) (R : M → M) : Prop :=
  ∃ side : Finset ℂ → Bool → Set M,
    (∀ σ ∈ T.faces, σ.card = 3 → IsTwoSidedFace_R10 Nb R (openImageFace_R10 F α σ) (side σ)) ∧
    ∀ e ∈ T.faces, e.card = 2 → α '' openSimplex e ⊆ Metric.ball (0 : ℂ) 1 →
      HasRealizedRotationSystem_R10 (E := E) F T α Nb R side e

end Sides

section Prepared

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem IsPreparedSheetComplex_FIX.image_openSimplex_subset_ball_R10 {f : C(closedDisk, M)}
    {F : ℂ → M} {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ} {N : ℕ}
    {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M}
    (hprep : IsPreparedSheetComplex_FIX (E := E) f F T α N A φ h) {σ : Finset ℂ}
    (hσ : σ ∈ T.faces) (hcard : σ.card = 3) :
    α '' openSimplex σ ⊆ Metric.ball (0 : ℂ) 1 := by
  rintro _ ⟨z, hz, rfl⟩
  have hfr : Module.finrank ℝ ℂ + 1 = 3 := by rw [Complex.finrank_real_complex]
  rw [← interior_convexHull_eq_openSimplex (T.indep hσ) (hcard.trans hfr.symm)] at hz
  have hzint : z ∈ interior T.space := interior_mono (T.convexHull_subset_space hσ) hz
  have hzT : z ∈ T.space := interior_subset hzint
  have hle : ‖α z‖ ≤ 1 := by
    have := hprep.alpha_bij.mapsTo hzT
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  have hne : ‖α z‖ ≠ 1 := fun h1 => ((hprep.alpha_bdry hzT).mp h1).2 hzint
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_of_le_of_ne hle hne

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
def HasLocalProductCollapse_R10 (f : C(closedDisk, M)) (F : ℂ → M)
    (T : _root_.Geometry.SimplicialComplex ℝ ℂ) (α : ℂ → ℂ) (Nb : Set M) : Prop :=
  ∃ (R : M → M) (H : unitInterval × M → M),
    ContinuousOn R Nb ∧ MapsTo R Nb (Set.range f) ∧ (∀ x ∈ Set.range f, R x = x) ∧
    ContinuousOn H (univ ×ˢ Nb) ∧ (∀ x ∈ Nb, H (0, x) = x) ∧ (∀ x ∈ Nb, H (1, x) = R x) ∧
    (∀ t, ∀ x ∈ Set.range f, H (t, x) = x) ∧ (∀ t, MapsTo (fun x => H (t, x)) Nb Nb) ∧
    IsSectorControlledCollapse_R10 (E := E) F T α Nb R

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem relative_regular_nbhd_sector_R10 {f : C(closedDisk, M)} {F : ℂ → M}
    {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ} {N : ℕ}
    {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M}
    (hprep : IsPreparedSheetComplex_FIX (E := E) f F T α N A φ h)
    (hlp : HasLocalProductCollapse_R10 (E := E) f F T α (h '' A.space)) :
    ∃ (Nb : Set M) (R : M → M), IsRelRegularNbhd_R10 f Nb R ∧
      IsSectorControlledCollapse_R10 (E := E) F T α Nb R ∧ Nb = h '' A.space := by
  obtain ⟨R, H, hRc, hRm, hRfix, hHc, hH0, hH1, hHfix, hHm, hsc⟩ := hlp
  have hLA : (preparedImageComplex_R10 T φ A).space ⊆ A.space := fun x hx => by
    obtain ⟨t, ht, hxt⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
    exact A.convexHull_subset_space ht.1 hxt
  have hLN : Set.range f ⊆ h '' A.space := by
    rw [hprep.range_eq_R10]
    exact image_mono hLA
  obtain ⟨hman, hbd, hint⟩ := hprep.nbhd_data
  exact ⟨h '' A.space, R, IsRelRegularNbhd_R10.of_collapse
    ((isCompact_space_of_finite_R10 A hprep.A_finite).image_of_continuousOn hprep.h_cont)
    hman hbd hint hLN hRc hRm hRfix H hHc hH0 hH1 hHfix hHm, hsc, rfl⟩

def HasAmbientCollar_R10 (Nb : Set M) : Prop :=
  ∃ (O : Set M) (G : unitInterval × M → M), IsOpen O ∧ Nb ⊆ O ∧
    ContinuousOn G (univ ×ˢ O) ∧ (∀ x ∈ O, G (0, x) = x) ∧ (∀ x ∈ O, G (1, x) ∈ Nb) ∧
    (∀ t, ∀ x ∈ Nb, G (t, x) = x) ∧ ∀ t, MapsTo (fun x => G (t, x)) O O

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem relative_regular_nbhd_sector_collar_R10 {f : C(closedDisk, M)} {F : ℂ → M}
    {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ} {N : ℕ}
    {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M}
    (hprep : IsPreparedSheetComplex_FIX (E := E) f F T α N A φ h)
    (hlp : HasLocalProductCollapse_R10 (E := E) f F T α (h '' A.space))
    (hcol : HasAmbientCollar_R10 (h '' A.space)) :
    ∃ (Nb : Set M) (R : M → M), IsRelRegularNbhd_R10 f Nb R ∧
      IsSectorControlledCollapse_R10 (E := E) F T α Nb R ∧ HasAmbientCollar_R10 Nb ∧
      Nb = h '' A.space := by
  obtain ⟨Nb, R, hN, hsc, rfl⟩ := relative_regular_nbhd_sector_R10 hprep hlp
  exact ⟨_, R, hN, hsc, hcol, rfl⟩

end Prepared

end DifferentialGeometry.Geometry
