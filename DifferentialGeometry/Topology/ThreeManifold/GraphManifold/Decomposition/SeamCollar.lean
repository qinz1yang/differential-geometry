import Mathlib.Geometry.Manifold.Immersion
import DifferentialGeometry.Topology.Manifold.ContMDiff.OpenSubtype
import DifferentialGeometry.Topology.Manifold.MFDeriv.Interior
import DifferentialGeometry.Topology.Manifold.MFDeriv.ModelTransport
import DifferentialGeometry.Topology.Manifold.OpenEmbedding
import DifferentialGeometry.Topology.Manifold.RegularLevel.Collar.LevelAtlas
import DifferentialGeometry.Topology.Manifold.RegularLevel.Collar.ManifoldFlow
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Seams
import DifferentialGeometry.Topology.Manifold.RegularLevel.Collar.Isolated
import DifferentialGeometry.Topology.Manifold.RegularLevel.Isolation

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
  DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

abbrev interiorSeamRechart : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] MorseModel 3 :=
  EuclideanSpace.equiv (Fin 3) ℝ

abbrev interiorSeamModel : ModelWithCorners ℝ (MorseModel 3) (EuclideanSpace ℝ (Fin 3)) :=
  𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).transContinuousLinearEquiv interiorSeamRechart

instance interiorSeamModel_boundaryless : interiorSeamModel.Boundaryless where
  range_eq_univ := by
    rw [ModelWithCorners.transContinuousLinearEquiv_range, ModelWithCorners.range_eq_univ,
      image_univ]
    exact interiorSeamRechart.surjective.range_eq

section Interior

variable (W : CompactCarrier.{u}) (O : TopologicalSpace.Opens W.Carrier)

abbrev interiorSeamCharts : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (W.pieceInterior O) :=
  DifferentialGeometry.Manifold.interiorChartedSpace W.model ∞

theorem interiorSeamCharts_isManifold :
    letI := interiorSeamCharts W O
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (W.pieceInterior O) :=
  DifferentialGeometry.Manifold.interiorIsManifold W.model ∞

theorem contMDiff_val_interiorSeamModel :
    letI := interiorSeamCharts W O
    ContMDiff interiorSeamModel W.model ∞ (Subtype.val : W.pieceInterior O → W.Carrier) := by
  let _ := interiorSeamCharts W O
  have h : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) W.model ∞
      (Subtype.val : W.pieceInterior O → W.Carrier) :=
    (contMDiff_subtype_val (I := W.model)).comp
      (DifferentialGeometry.Manifold.contMDiff_interiorAtlas_id W.model ∞)
  exact interiorSeamRechart.contMDiff_transContinuousLinearEquiv_left.mpr h

theorem contMDiff_id_interiorSeamModel :
    letI := interiorSeamCharts W O
    ContMDiff W.model interiorSeamModel ∞ (id : W.pieceInterior O → W.pieceInterior O) := by
  let _ := interiorSeamCharts W O
  exact interiorSeamRechart.contMDiff_transContinuousLinearEquiv_right.mpr
    (DifferentialGeometry.Manifold.contMDiff_id_interiorAtlas W.model ∞)

theorem contMDiffAt_of_interiorSeamModel {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {K : ModelWithCorners ℝ F G} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace G Y] {g : W.Carrier → Y} (x : W.pieceInterior O) :
    letI := interiorSeamCharts W O
    ContMDiffAt interiorSeamModel K ∞ (g ∘ Subtype.val) x → ContMDiffAt W.model K ∞ g x := by
  let _ := interiorSeamCharts W O
  intro h
  have hid := (contMDiff_id_interiorSeamModel W O) x
  exact contMDiffAt_subtype_iff.mp (ContMDiffAt.comp (g := g ∘ Subtype.val) (f := id) x h hid)

theorem contMDiff_codRestrict_interiorSeamModel {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {K : ModelWithCorners ℝ F G} {X : Type*} [TopologicalSpace X]
    [ChartedSpace G X] {g : X → W.Carrier} (hg : ContMDiff K W.model ∞ g)
    (hgO : ∀ x, g x ∈ W.pieceInterior O) :
    letI := interiorSeamCharts W O
    ContMDiff K interiorSeamModel ∞ (fun x => (⟨g x, hgO x⟩ : W.pieceInterior O)) := by
  let _ := interiorSeamCharts W O
  have h : ContMDiff K W.model ∞ (fun x => (⟨g x, hgO x⟩ : W.pieceInterior O)) :=
    (DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff (W.pieceInterior O) _).mp hg
  exact (contMDiff_id_interiorSeamModel W O).comp h

end Interior

section MFDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

theorem mfderiv_interiorAtlas_of_mdifferentiableAt (I : ModelWithCorners ℝ E H)
    [IsManifold I ∞ M] [BoundarylessManifold I M] {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    let _ := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := M)
    (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) =
      (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) f x) := by
  let _ := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := M)
  change (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) =
    (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) f x)
  have hf' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x :=
    MDifferentiableAt.comp (g := f) (f := id) x hf
      (((DifferentialGeometry.Manifold.contMDiff_interiorAtlas_id I ∞) x).mdifferentiableAt
      (by simp))
  erw [DifferentialGeometry.Manifold.mfderiv_eq_fderiv_extChartAt_of_isInteriorPoint 𝓘(ℝ, E)
    hf' BoundarylessManifold.isInteriorPoint,
    DifferentialGeometry.Manifold.mfderiv_eq_fderiv_extChartAt_of_isInteriorPoint I
      hf BoundarylessManifold.isInteriorPoint]
  rfl

end MFDeriv

section Regular

variable (W : CompactCarrier.{u}) (O : TopologicalSpace.Opens W.Carrier)

theorem mfderiv_interiorSeamModel_ne_zero {f : W.Carrier → ℝ} (x : W.pieceInterior O)
    (hf : ContMDiffAt W.model 𝓘(ℝ, ℝ) ∞ f x) (hne : mfderiv W.model 𝓘(ℝ, ℝ) f x ≠ 0) :
    letI := interiorSeamCharts W O
    mfderiv interiorSeamModel 𝓘(ℝ, ℝ) (fun y : W.pieceInterior O => f y) x ≠ 0 := by
  let _ := interiorSeamCharts W O
  let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (W.pieceInterior O) :=
    interiorSeamCharts_isManifold W O
  let g : W.pieceInterior O → ℝ := fun y => f y
  have hfd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) f x := hf.mdifferentiableAt (by simp)
  have hg : MDifferentiableAt W.model 𝓘(ℝ, ℝ) g x :=
    hfd.comp x (((contMDiff_subtype_val (I := W.model) (n := ∞)) x).mdifferentiableAt (by simp))
  have hopen : (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv W.model 𝓘(ℝ, ℝ) g x) =
      (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv W.model 𝓘(ℝ, ℝ) f x) := by
    have hc := mfderiv_comp (I' := W.model) x hfd
      (((contMDiff_subtype_val (I := W.model) (n := ∞)) x).mdifferentiableAt (by simp))
    change mfderiv W.model 𝓘(ℝ, ℝ) (f ∘ Subtype.val) x = _
    rw [hc, DifferentialGeometry.mfderiv_subtype_val (I := W.model)]
    rfl
  have hint := mfderiv_interiorAtlas_of_mdifferentiableAt W.model hg
  have hgE : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) g x :=
    MDifferentiableAt.comp (g := g) (f := id) x hg
      (((DifferentialGeometry.Manifold.contMDiff_interiorAtlas_id W.model ∞) x).mdifferentiableAt
      (by simp))
  have htr := DifferentialGeometry.Manifold.mfderiv_transContinuousLinearEquiv
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) interiorSeamRechart hgE
  intro hz
  apply hne
  have hz' : (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv W.model 𝓘(ℝ, ℝ) f x).comp
      interiorSeamRechart.symm.toContinuousLinearMap = 0 := by
    rw [← hopen, ← hint]
    exact htr.symm.trans hz
  apply ContinuousLinearMap.ext
  intro v
  have hv := DFunLike.congr_fun hz' (interiorSeamRechart v)
  rw [ContinuousLinearMap.comp_apply] at hv
  change (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv W.model 𝓘(ℝ, ℝ) f x)
    (interiorSeamRechart.symm (interiorSeamRechart v)) = 0 at hv
  exact (congrArg (fun w : EuclideanSpace ℝ (Fin 3) =>
    (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv W.model 𝓘(ℝ, ℝ) f x) w)
    (interiorSeamRechart.symm_apply_apply v)).symm.trans hv

end Regular

section Core

variable {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} {S : Type*} [TopologicalSpace S] [ChartedSpace HS S]
  [CompactSpace S] [Nonempty S]

theorem exists_signedCollar_of_isolated_level (W : CompactCarrier.{u})
    (O : TopologicalSpace.Opens W.Carrier) (f : W.Carrier → ℝ) (c : ℝ)
    (hf : ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ f (W.pieceInterior O))
    (param : S → W.Carrier) (hparam : IsSmoothEmbedding IS W.model ∞ param)
    (hSO : range param ⊆ W.pieceInterior O) (hc : ∀ z, f (param z) = c)
    (hlev : ∀ x ∈ W.pieceInterior O, f x = c → x ∈ range param)
    (hreg : ∀ z, mfderiv W.model 𝓘(ℝ, ℝ) f (param z) ≠ 0) :
    ∃ (δ : ℝ) (_ : 0 < δ)
      (Φ : PartialDiffeomorph (IS.prod 𝓘(ℝ, ℝ)) W.model (S × ℝ) W.Carrier ∞),
      Φ.source = univ ×ˢ Ioo (-1) 1 ∧ Φ.target ⊆ W.pieceInterior O ∧
      (∀ z, Φ (z, 0) = param z) ∧ ∀ p ∈ Φ.source, f (Φ p) = c + δ * p.2 :=
  DifferentialGeometry.Manifold.RegularLevel.exists_signed_collar_of_isolated_level
    (m := 2) interiorSeamRechart (W.pieceInterior O) f c hf param hparam hSO
    (fun x hx => ⟨hlev x hx, by rintro ⟨z, rfl⟩; exact hc z⟩) hreg

end Core

section Isolation

variable {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
  [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} [IS.Boundaryless]
  {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S] [CompactSpace S]

theorem exists_isolating_open_of_regular_level (hdim : Module.finrank ℝ ES = 2)
    (W : CompactCarrier.{u}) (U : TopologicalSpace.Opens W.Carrier)
    (f : W.Carrier → ℝ) (c : ℝ) (hf : ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ f (W.pieceInterior U))
    (param : S → W.Carrier) (hparam : IsSmoothEmbedding IS W.model ∞ param)
    (hSU : range param ⊆ W.pieceInterior U) (hlev : ∀ z, f (param z) = c)
    (hreg : ∀ z, mfderiv W.model 𝓘(ℝ, ℝ) f (param z) ≠ 0) :
    ∃ V₀ : Set W.Carrier, IsOpen V₀ ∧ range param ⊆ V₀ ∧
      ∀ x ∈ V₀ ∩ W.pieceInterior U, f x = c → x ∈ range param := by
  let _ : FiniteDimensional ℝ ES := Module.finite_of_finrank_eq_succ (n := 1) (by rw [hdim])
  have hdim' : Module.finrank ℝ ES + 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [hdim]
    simp
  exact DifferentialGeometry.Manifold.RegularLevel.exists_isOpen_superset_of_isCompact_embedded_level
    (m := 2) interiorSeamRechart (W.pieceInterior U) f c hf param hparam hSU hlev hreg hdim'

end Isolation

section Frozen

instance closureSphere_nonempty : Nonempty ClosureSphere.{u} :=
  ⟨ULift.up ⟨EuclideanSpace.single 0 1, by simp⟩⟩

theorem univ_prod_Ioo_eq_signedCollarSource :
    (univ ×ˢ Ioo (-1 : ℝ) 1 : Set (Torus × ℝ)) = signedCollarSource := by
  ext p
  simp [signedCollarSource]

theorem exists_torusSeam_of_regular_level (W : CompactCarrier.{u})
    (U : TopologicalSpace.Opens W.Carrier) (hU : (U : Set W.Carrier) ⊆ W.interior)
    (f : W.Carrier → ℝ) (c : ℝ) (hf : ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ f U)
    (param : Torus → W.Carrier) (hparam : IsSmoothEmbedding torusModel W.model ∞ param)
    (hSU : range param ⊆ U) (hlev : ∀ t, f (param t) = c)
    (hreg : ∀ t, mfderiv W.model 𝓘(ℝ, ℝ) f (param t) ≠ 0)
    (hiso : ∃ V₀ : Set W.Carrier, IsOpen V₀ ∧ range param ⊆ V₀ ∧
      ∀ x ∈ V₀ ∩ U, f x = c → x ∈ range param)
    (V : Set W.Carrier) (hV : IsOpen V) (hSV : range param ⊆ V) :
    ∃ (δ : ℝ) (_ : 0 < δ) (S : TorusSeam W),
      S.collar.target ⊆ V ∩ U ∧ (∀ t, S.collar (t, 0) = param t) ∧
      ∀ p ∈ signedCollarSource, f (S.collar p) = c + δ * p.2 := by
  obtain ⟨V₀, hV₀, hSV₀, hiso⟩ := hiso
  let O : TopologicalSpace.Opens W.Carrier := ⟨V ∩ V₀ ∩ U, (hV.inter hV₀).inter U.isOpen⟩
  have hOsub : (W.pieceInterior O : Set W.Carrier) ⊆ V ∩ V₀ ∩ U := fun x hx => hx.1
  have hSO : range param ⊆ W.pieceInterior O :=
    fun x hx => ⟨⟨⟨hSV hx, hSV₀ hx⟩, hSU hx⟩, hU (hSU hx)⟩
  obtain ⟨δ, hδ, Φ, hsrc, htgt, hzero, hval⟩ := exists_signedCollar_of_isolated_level W O f c
    (hf.mono fun x hx => (hOsub hx).2) param hparam hSO hlev
    (fun x hx hfx => hiso x ⟨(hOsub hx).1.2, (hOsub hx).2⟩ hfx) hreg
  have hsrc' : Φ.source = signedCollarSource := hsrc.trans univ_prod_Ioo_eq_signedCollarSource
  refine ⟨δ, hδ, ⟨Φ, hsrc', fun y hy => (htgt hy).2⟩,
    fun y hy => ⟨(hOsub (htgt hy)).1.1, (hOsub (htgt hy)).2⟩, hzero, fun p hp => ?_⟩
  exact hval p (hsrc'.symm ▸ hp)

theorem exists_sphereSeam_of_regular_level (W : CompactCarrier.{u})
    (U : TopologicalSpace.Opens W.Carrier) (hU : (U : Set W.Carrier) ⊆ W.interior)
    (f : W.Carrier → ℝ) (c : ℝ) (hf : ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ f U)
    (param : ClosureSphere.{u} → W.Carrier) (hparam : IsSmoothEmbedding (𝓡 2) W.model ∞ param)
    (hSU : range param ⊆ U) (hlev : ∀ z, f (param z) = c)
    (hreg : ∀ z, mfderiv W.model 𝓘(ℝ, ℝ) f (param z) ≠ 0)
    (V : Set W.Carrier) (hV : IsOpen V) (hSV : range param ⊆ V) :
    ∃ (δ : ℝ) (_ : 0 < δ) (S : SphereSeam W),
      S.collar.target ⊆ V ∩ U ∧ (∀ z, S.collar (z, 0) = param z) ∧
      ∀ p ∈ sphereSignedCollarSource, f (S.collar p) = c + δ * p.2 := by
  have hUU : (W.pieceInterior U : Set W.Carrier) = U :=
    Set.inter_eq_left.mpr hU
  have hSU' : range param ⊆ W.pieceInterior U := fun x hx => ⟨hSU hx, hU (hSU hx)⟩
  obtain ⟨V₀, hV₀, hSV₀, hiso⟩ := exists_isolating_open_of_regular_level (by simp) W U f c
    (hf.mono fun x hx => hx.1) param hparam hSU' hlev hreg
  let O : TopologicalSpace.Opens W.Carrier := ⟨V ∩ V₀ ∩ U, (hV.inter hV₀).inter U.isOpen⟩
  have hOsub : (W.pieceInterior O : Set W.Carrier) ⊆ V ∩ V₀ ∩ U := fun x hx => hx.1
  have hSO : range param ⊆ W.pieceInterior O :=
    fun x hx => ⟨⟨⟨hSV hx, hSV₀ hx⟩, hSU hx⟩, hU (hSU hx)⟩
  obtain ⟨δ, hδ, Φ, hsrc, htgt, hzero, hval⟩ := exists_signedCollar_of_isolated_level W O f c
    (hf.mono fun x hx => (hOsub hx).2) param hparam hSO hlev
    (fun x hx hfx => hiso x ⟨(hOsub hx).1.2, hUU.symm ▸ (hOsub hx).2⟩ hfx) hreg
  refine ⟨δ, hδ, ⟨Φ, hsrc, fun y hy => (htgt hy).2⟩,
    fun y hy => ⟨(hOsub (htgt hy)).1.1, (hOsub (htgt hy)).2⟩, hzero, fun p hp => ?_⟩
  exact hval p (hsrc.symm ▸ hp)

end Frozen

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
