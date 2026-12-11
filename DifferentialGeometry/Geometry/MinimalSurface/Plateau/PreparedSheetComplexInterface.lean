module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PreparedSheetComplexCurveDisk
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PreparedSheetComplexNotion
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PreparedSheetComplexSubdiv
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SingularCell

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Metric Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped Topology Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.Geometry

universe u

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

structure IsPlanarInterface (f : C(closedDisk, M)) (F : ℂ → M)
    (T : _root_.Geometry.SimplicialComplex ℝ ℂ) (α : ℂ → ℂ) : Prop where
  faces_finite : T.faces.Finite
  dim_le : ∀ s ∈ T.faces, s.card ≤ 3
  alpha_bij : BijOn α T.space (Metric.closedBall 0 1)
  alpha_cont : ContinuousOn α T.space
  alpha_bdry : ∀ {z : ℂ}, z ∈ T.space → (‖α z‖ = 1 ↔ z ∈ frontier T.space)
  alpha_lip : ∃ L : ℝ≥0, LipschitzOnWith L α T.space
  alpha_smooth : ∀ s ∈ T.faces, s.card = 3 →
    ContDiffOn ℝ ∞ α (convexHull ℝ (s : Set ℂ) \ (s : Set ℂ))
  alpha_rank : ∀ s ∈ T.faces, s.card = 3 → ∀ z ∈ convexHull ℝ (s : Set ℂ) \ (s : Set ℂ),
    Function.Injective (fderivWithin ℝ α (convexHull ℝ (s : Set ℂ)) z)
  ext : SmoothDiskExtension (E := E) f F
  rank : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F z)
  collar : ∃ μ : ℝ, μ < 1 ∧ ∀ z w : closedDisk, μ < ‖(z : ℂ)‖ → f z = f w → z = w
  collision_subcomplex : ∃ S ⊆ T.faces, α '' (⋃ s ∈ S, convexHull ℝ (s : Set ℂ)) =
    {z | z ∈ Metric.closedBall (0 : ℂ) 1 ∧ ∃ w ∈ Metric.closedBall (0 : ℂ) 1, w ≠ z ∧ F w = F z}
  tangency_vertices : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1, z ≠ w → F z = F w →
    ¬ Function.Surjective
      ((show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F z).coprod
        (-(show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F w))) →
    ∃ v ∈ T.vertices, α v = z
  nodal : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1, z ≠ w → F z = F w →
    IsCollisionNodalHalfOpen (E := E) F z w

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem IsCollaredPreparedSheetComplex.toPlanarInterface {f : C(closedDisk, M)} {F : ℂ → M}
    {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ} {N : ℕ}
    {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M}
    (hprep : IsCollaredPreparedSheetComplex (E := E) f F T α N A φ h) :
    IsPlanarInterface (E := E) f F T α where
  faces_finite := hprep.faces_finite
  dim_le := hprep.dim_le
  alpha_bij := hprep.alpha_bij
  alpha_cont := hprep.alpha_cont
  alpha_bdry := fun hz => hprep.alpha_bdry hz
  alpha_lip := hprep.alpha_lip
  alpha_smooth := hprep.alpha_smooth
  alpha_rank := hprep.alpha_rank
  ext := hprep.ext
  rank := hprep.rank
  collar := hprep.collar
  collision_subcomplex := hprep.collision_subcomplex
  tangency_vertices := hprep.tangency_vertices
  nodal := hprep.nodal

end Generic

theorem radialGrid_image_levelSet :
    radialGrid '' levelSet =
      {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ (‖z‖ = 1 / 2 ∨ ‖z‖ = 3 / 4)} := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    have hn := norm_radialGrid z
    rcases hz with h | h
    · refine ⟨?_, Or.inl (hn.trans h)⟩
      rw [mem_closedBall, dist_zero_right, hn, h]; norm_num
    · refine ⟨?_, Or.inr (hn.trans h)⟩
      rw [mem_closedBall, dist_zero_right, hn, h]; norm_num
  · rintro w ⟨hw, hn⟩
    obtain ⟨z, hz, hzw⟩ := radialGrid_surjOn hw
    have hg : triGauge z = ‖w‖ := by rw [← hzw, norm_radialGrid]
    exact ⟨z, by rcases hn with h | h
                 · exact Or.inl (hg.trans h)
                 · exact Or.inr (hg.trans h), hzw⟩

theorem radialGrid_smul {c : ℝ} (hc : 0 < c) (z : ℂ) :
    radialGrid (c • z) = c • radialGrid z := by
  by_cases hz : z = 0
  · subst hz; simp [radialGrid_zero]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  unfold radialGrid
  rw [triGauge_smul hc.le, norm_smul, Real.norm_of_nonneg hc.le, smul_smul, smul_smul]
  congr 1
  field_simp

theorem curve2_planar_interface :
    ∃ (T : _root_.Geometry.SimplicialComplex ℝ ℂ) (_ : Finite T.faces),
      IsPlanarInterface (E := EcR) curve2Disk curve2 T radialGrid ∧
      0 < (vertexCollisionPairs T (diskExtension curve2Disk ∘ radialGrid)).card := by
  classical
  obtain ⟨R, hfin, hsp, hRs, hlev, hvert⟩ := exists_subdiv
  have : Finite R.faces := hfin.to_subtype
  refine ⟨R, this, ⟨hfin, subdiv_dim_le R, ?_, ?_, ?_, ?_, subdiv_smooth hRs,
    subdiv_rank hRs, curve2_smoothDiskExtension, curve2_rank_closedDisk,
    curve2_collar_closedDisk, ?_, curve2_exists_vertex_of_not_surjective R radialGrid,
    curve2_isCollisionNodalHalfOpen⟩, ?_⟩
  · rw [hsp]; exact radialGrid_bijOn
  · rw [hsp]; exact radialGrid_continuous.continuousOn
  · intro z hz
    rw [hsp] at hz ⊢
    exact radialGrid_bdry hz
  · rw [hsp]; exact radialGrid_lip
  · refine ⟨{s | s ∈ R.faces ∧ convexHull ℝ (s : Set ℂ) ⊆ levelSet},
      fun s hs => hs.1, ?_⟩
    rw [hlev, radialGrid_image_levelSet, ← curve2_collision_set]
  · have hV1 : tri ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      norm_num [tri] at this
    have hgV : triGauge tri = 1 := triGauge_tri
    have hα1 : ‖radialGrid tri‖ = 1 := by rw [norm_radialGrid, hgV]
    set u : ℂ := (1 / 2 : ℝ) • tri with hu
    set u' : ℂ := (3 / 4 : ℝ) • tri with hu'
    have hαu : radialGrid u = (1 / 2 : ℝ) • radialGrid tri :=
      radialGrid_smul (by norm_num) _
    have hαu' : radialGrid u' = (3 / 4 : ℝ) • radialGrid tri :=
      radialGrid_smul (by norm_num) _
    have hn1 : ‖radialGrid u‖ = 1 / 2 := by
      rw [hαu, norm_smul, hα1, Real.norm_of_nonneg (by norm_num)]; norm_num
    have hrel : radialGrid u' = (3 / 2 : ℝ) • radialGrid u := by
      rw [hαu, hαu', smul_smul]; norm_num
    have hpair : curve2 (radialGrid u) = curve2 (radialGrid u') := by
      rw [hrel]; exact curve2_pair hn1
    have hb1 : ‖radialGrid u‖ ≤ 1 := by rw [hn1]; norm_num
    have hb2 : ‖radialGrid u'‖ ≤ 1 := by
      rw [hrel, norm_smul, hn1, Real.norm_of_nonneg (by norm_num)]; norm_num
    have hne : u ≠ u' := by
      intro h
      have h2 : ‖radialGrid u‖ = ‖radialGrid u'‖ := by rw [h]
      rw [hn1, hrel, norm_smul, hn1, Real.norm_of_nonneg (by norm_num)] at h2
      norm_num at h2
    have hmem : ({u, u'} : Finset ℂ) ∈ vertexCollisionPairs R
        (diskExtension curve2Disk ∘ radialGrid) := by
      rw [mem_vertexCollisionPairs]
      refine ⟨?_, Finset.card_pair hne, ?_⟩
      · intro x hx
        simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact hvert false
        · exact hvert true
      · intro hinj
        have hum : u ∈ (↑({u, u'} : Finset ℂ) : Set ℂ) := by simp
        have hum' : u' ∈ (↑({u, u'} : Finset ℂ) : Set ℂ) := by simp
        have hdu : diskExtension curve2Disk (radialGrid u) =
            curve2 (radialGrid u) :=
          diskExtension_coe curve2Disk ⟨_, mem_closedBall_zero_iff.mpr hb1⟩
        have hdu' : diskExtension curve2Disk (radialGrid u') =
            curve2 (radialGrid u') :=
          diskExtension_coe curve2Disk ⟨_, mem_closedBall_zero_iff.mpr hb2⟩
        have hf : (diskExtension curve2Disk ∘ radialGrid) u =
            (diskExtension curve2Disk ∘ radialGrid) u' := by
          simp only [Function.comp_apply]
          rw [hdu, hdu']
          exact hpair
        exact hne (hinj hum hum' hf)
    exact Finset.card_pos.mpr ⟨_, hmem⟩

end DifferentialGeometry.Geometry
