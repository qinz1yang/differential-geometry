module

public import DifferentialGeometry.Geometry.Collapse.CutPieceBallsImage
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormCompatibility
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open Set
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

section Admissible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

theorem curvatureAdmissible_anti (g : SmoothRiemannianMetric I X) (p : X) {r s : ℝ}
    (hs : 0 < s) (hsr : s ≤ r)
    (hP : ∀ q ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g q (-(r ^ 2)⁻¹)) :
    ∀ q ∈ riemannianBallOf g p s, SectionalBoundedBelowAt g q (-(s ^ 2)⁻¹) := by
  intro q hq
  refine (hP q (riemannianBallOf_mono g p hsr hq)).mono ?_
  exact neg_le_neg (inv_anti₀ (pow_pos hs 2) (pow_le_pow_left₀ hs.le hsr 2))

theorem min_iSup_ofReal_le_of_agree {P Q : ℝ → Prop} {d : ℝ≥0∞}
    (hP : ∀ r s : ℝ, 0 < s → s ≤ r → P r → P s)
    (hPQ : ∀ r : ℝ, 0 < r → ENNReal.ofReal r ≤ d → P r → Q r) :
    min (⨆ (r : ℝ) (_ : 0 < r) (_ : P r), ENNReal.ofReal r) d ≤
      min (⨆ (r : ℝ) (_ : 0 < r) (_ : Q r), ENNReal.ofReal r) d := by
  refine le_min ?_ (min_le_right _ _)
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨t, -, hlt1, hlt2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  have htP : ENNReal.ofReal t < ⨆ (r : ℝ) (_ : 0 < r) (_ : P r), ENNReal.ofReal r :=
    lt_of_lt_of_le hlt2 (min_le_left _ _)
  have htd : ENNReal.ofReal t ≤ d := (lt_of_lt_of_le hlt2 (min_le_right _ _)).le
  obtain ⟨r, hr⟩ := lt_iSup_iff.mp htP
  obtain ⟨hr0, hr⟩ := lt_iSup_iff.mp hr
  obtain ⟨hPr, hr⟩ := lt_iSup_iff.mp hr
  have htpos : 0 < t := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hlt1)
  have htr : t ≤ r := ((ENNReal.ofReal_lt_ofReal_iff hr0).mp hr).le
  have hQt : Q t := hPQ t htpos htd (hP r t htpos htr hPr)
  have hle : ENNReal.ofReal t ≤ ⨆ (r : ℝ) (_ : 0 < r) (_ : Q r), ENNReal.ofReal r :=
    le_iSup_of_le t (le_iSup_of_le htpos (le_iSup_of_le hQt le_rfl))
  exact (not_lt.mpr hle) hlt1

end Admissible

section CutPiece

variable {M : ConnectedClosedOrientedManifold.{u} 3}

theorem mfderiv_cutPieceInteriorMap_apply (D : TorusDecomposition M) (i : Fin D.components.count)
    (z : (D.component i).interior) (v : TangentSpace (D.component i).model z) :
    mfderiv (D.component i).model (𝓡 3) (cutPieceInteriorMap D i) z v =
      mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i) z.val v := by
  have hΦ : MDifferentiableAt (D.component i).model (𝓡 3) (cutPieceMap D i) z.val :=
    ((contMDiff_cutPieceMap D i) z.val).mdifferentiableAt (by simp)
  have hι : MDifferentiableAt (D.component i).model (D.component i).model
      (Subtype.val : (D.component i).interior → (D.component i).Carrier) z :=
    (hasMFDerivAt_subtype_val (I := (D.component i).model) (D.component i).interior z).mdifferentiableAt
  change mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i ∘ Subtype.val) z v = _
  rw [mfderiv_comp_apply z hΦ hι, mfderiv_subtype_val_apply]

theorem localPullMetric_subtype_val_eq_cutPiece (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) :
    localPullMetric h (Subtype.val : (D.component i).interior → (D.component i).Carrier)
        (isLocalDiffeomorph_subtype_val _) =
      localPullMetric g (cutPieceInteriorMap D i) (isLocalDiffeomorph_cutPieceInteriorMap D i) := by
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  rw [localPullMetric_inner, localPullMetric_inner, mfderiv_cutPieceInteriorMap_apply,
    mfderiv_cutPieceInteriorMap_apply, mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
  exact hind z.val v w

theorem curvatureDerivativeNorm_cutPieceMap_of_mem_interior
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) (k : ℕ) {q : (D.component i).Carrier}
    (hq : q ∈ (D.component i).interior) :
    curvatureDerivativeNorm h k q = curvatureDerivativeNorm g k (cutPieceMap D i q) := by
  rw [curvatureDerivativeNorm_eq_curvDerivNorm, curvatureDerivativeNorm_eq_curvDerivNorm]
  have h1 := CheegerGromovCompactness.curvDerivNorm_localPullMetric h
    (Subtype.val : (D.component i).interior → (D.component i).Carrier)
    (isLocalDiffeomorph_subtype_val _) k ⟨q, hq⟩
  have h2 := CheegerGromovCompactness.curvDerivNorm_localPullMetric g
    (cutPieceInteriorMap D i) (isLocalDiffeomorph_cutPieceInteriorMap D i) k ⟨q, hq⟩
  rw [localPullMetric_subtype_val_eq_cutPiece g D i h hind] at h1
  exact h1.symm.trans h2

theorem curvatureDerivativeNorm_cutPieceMap_of_mem_ball (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) (k : ℕ) {p : (D.component i).Carrier} {r : ℝ}
    (hd : ENNReal.ofReal r ≤ distanceToBoundary (D.component i) h p)
    {q : (D.component i).Carrier} (hq : q ∈ riemannianBallOf h p r) :
    curvatureDerivativeNorm h k q = curvatureDerivativeNorm g k (cutPieceMap D i q) :=
  curvatureDerivativeNorm_cutPieceMap_of_mem_interior g D i h hind k
    (riemannianBallOf_subset_interior (D.component i) h hd hq)

theorem metricRm04StandardAt_cutPieceMap_interior
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) (z : (D.component i).interior)
    (X Y Z T : TangentSpace (D.component i).model z) :
    metricRm04StandardAt h z.val X Y Z T =
      metricRm04StandardAt g (cutPieceMap D i z.val)
        (mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i) z.val X)
        (mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i) z.val Y)
        (mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i) z.val Z)
        (mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i) z.val T) := by
  have h1 := metricRm04StandardAt_localPullMetric h
    (Subtype.val : (D.component i).interior → (D.component i).Carrier)
    (isLocalDiffeomorph_subtype_val _) z X Y Z T
  have h2 := metricRm04StandardAt_localPullMetric g
    (cutPieceInteriorMap D i) (isLocalDiffeomorph_cutPieceInteriorMap D i) z X Y Z T
  simp only [localPullMetric_subtype_val_eq_cutPiece g D i h hind,
    mfderiv_subtype_val_apply] at h1
  simp only [mfderiv_cutPieceInteriorMap_apply] at h2
  exact h1.symm.trans h2

theorem metricRm04StandardAt_cutPieceMap_of_mem_interior
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) {q : (D.component i).Carrier}
    (hq : q ∈ (D.component i).interior) (X Y Z T : TangentSpace (D.component i).model q) :
    metricRm04StandardAt h q X Y Z T =
      metricRm04StandardAt g (cutPieceMap D i q)
        (mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i) q X)
        (mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i) q Y)
        (mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i) q Z)
        (mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i) q T) :=
  metricRm04StandardAt_cutPieceMap_interior g D i h hind ⟨q, hq⟩ X Y Z T

theorem sectionalBoundedBelowAt_cutPieceMap_iff_of_mem_interior
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier) {D : TorusDecomposition M}
    {i : Fin D.components.count}
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) {q : (D.component i).Carrier}
    (hq : q ∈ (D.component i).interior) {κ : ℝ} :
    SectionalBoundedBelowAt h q κ ↔ SectionalBoundedBelowAt g (cutPieceMap D i q) κ := by
  have hloc := isLocalDiffeomorphAt_cutPieceMap D i hq
  let e := hloc.mfderivToContinuousLinearEquiv (by simp)
  have he : ∀ v, e v = mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i) q v := fun _ => rfl
  constructor
  · intro hs a b
    obtain ⟨v, rfl⟩ := e.surjective a
    obtain ⟨w, rfl⟩ := e.surjective b
    simp only [he]
    rw [← hind q v v, ← hind q w w, ← hind q v w,
      ← metricRm04StandardAt_cutPieceMap_of_mem_interior g D i h hind hq]
    exact hs v w
  · intro hs v w
    rw [hind q v v, hind q w w, hind q v w,
      metricRm04StandardAt_cutPieceMap_of_mem_interior g D i h hind hq]
    exact hs _ _

theorem curvatureAdmissible_cutPieceMap_iff (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    {D : TorusDecomposition M} {i : Fin D.components.count}
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) {p : (D.component i).Carrier} {r : ℝ}
    (hd : ENNReal.ofReal r ≤ distanceToBoundary (D.component i) h p) {κ : ℝ} :
    (∀ q ∈ riemannianBallOf h p r, SectionalBoundedBelowAt h q κ) ↔
      ∀ y ∈ riemannianBallOf g (cutPieceMap D i p) r, SectionalBoundedBelowAt g y κ := by
  rw [← image_cutPieceMap_riemannianBallOf g D i h hind hd, Set.forall_mem_image]
  exact forall₂_congr fun q hq => sectionalBoundedBelowAt_cutPieceMap_iff_of_mem_interior g h hind
    (riemannianBallOf_subset_interior (D.component i) h hd hq)

theorem min_curvatureRadius_cutPieceMap (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) (p : (D.component i).Carrier) :
    min (curvatureRadius h p) (distanceToBoundary (D.component i) h p) =
      min (curvatureRadius g (cutPieceMap D i p)) (distanceToBoundary (D.component i) h p) := by
  unfold curvatureRadius
  apply le_antisymm
  · exact min_iSup_ofReal_le_of_agree
      (P := fun r => ∀ q ∈ riemannianBallOf h p r, SectionalBoundedBelowAt h q (-(r ^ 2)⁻¹))
      (Q := fun r => ∀ y ∈ riemannianBallOf g (cutPieceMap D i p) r,
        SectionalBoundedBelowAt g y (-(r ^ 2)⁻¹))
      (fun _ _ hs hsr hP => curvatureAdmissible_anti h p hs hsr hP)
      (fun _ _ hrd => (curvatureAdmissible_cutPieceMap_iff g h hind hrd).mp)
  · exact min_iSup_ofReal_le_of_agree
      (P := fun r => ∀ y ∈ riemannianBallOf g (cutPieceMap D i p) r,
        SectionalBoundedBelowAt g y (-(r ^ 2)⁻¹))
      (Q := fun r => ∀ q ∈ riemannianBallOf h p r, SectionalBoundedBelowAt h q (-(r ^ 2)⁻¹))
      (fun _ _ hs hsr hP => curvatureAdmissible_anti g _ hs hsr hP)
      (fun _ _ hrd => (curvatureAdmissible_cutPieceMap_iff g h hind hrd).mpr)

theorem curvatureRadius_cutPieceMap_eq_of_lt (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) {p : (D.component i).Carrier}
    (hlt : curvatureRadius h p < distanceToBoundary (D.component i) h p) :
    curvatureRadius g (cutPieceMap D i p) = curvatureRadius h p := by
  have hmin := min_curvatureRadius_cutPieceMap g D i h hind p
  rw [min_eq_left hlt.le] at hmin
  rcases le_total (curvatureRadius g (cutPieceMap D i p)) (distanceToBoundary (D.component i) h p)
    with hle | hle
  · rw [min_eq_left hle] at hmin
    exact hmin.symm
  · rw [min_eq_right hle] at hmin
    exact absurd hmin hlt.ne

theorem curvatureRadius_cutPieceMap_eq_of_lt' (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) {p : (D.component i).Carrier}
    (hlt : curvatureRadius g (cutPieceMap D i p) < distanceToBoundary (D.component i) h p) :
    curvatureRadius g (cutPieceMap D i p) = curvatureRadius h p := by
  have hmin := min_curvatureRadius_cutPieceMap g D i h hind p
  rw [min_eq_left hlt.le] at hmin
  rcases le_total (curvatureRadius h p) (distanceToBoundary (D.component i) h p) with hle | hle
  · rw [min_eq_left hle] at hmin
    exact hmin.symm
  · rw [min_eq_right hle] at hmin
    exact absurd hmin.symm hlt.ne

theorem ofReal_lt_curvatureRadius_cutPieceMap_iff (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    {D : TorusDecomposition M} {i : Fin D.components.count}
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) {p : (D.component i).Carrier} {r : ℝ}
    (hd : ENNReal.ofReal r < distanceToBoundary (D.component i) h p) :
    ENNReal.ofReal r < curvatureRadius h p ↔
      ENNReal.ofReal r < curvatureRadius g (cutPieceMap D i p) := by
  have hmin := min_curvatureRadius_cutPieceMap g D i h hind p
  constructor
  · intro hr
    have h1 : ENNReal.ofReal r <
        min (curvatureRadius g (cutPieceMap D i p)) (distanceToBoundary (D.component i) h p) :=
      hmin ▸ lt_min hr hd
    exact (lt_min_iff.mp h1).1
  · intro hr
    have h1 : ENNReal.ofReal r <
        min (curvatureRadius h p) (distanceToBoundary (D.component i) h p) :=
      hmin.symm ▸ lt_min hr hd
    exact (lt_min_iff.mp h1).1

theorem ballVolume_cutPieceMap_of_le (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) {p : (D.component i).Carrier} {r : ℝ}
    (hd : ENNReal.ofReal r ≤ distanceToBoundary (D.component i) h p) :
    ballVolume h p r = ballVolume g (cutPieceMap D i p) r :=
  riemannianVolumeMeasure_cutPieceMap_riemannianBallOf g D i h hind hd

theorem volumeCollapsedAtCurvatureScale_cutPieceMap_iff
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier) {D : TorusDecomposition M}
    {i : Fin D.components.count}
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) {w : ℝ} {p : (D.component i).Carrier}
    (hlt : curvatureRadius h p < distanceToBoundary (D.component i) h p) :
    volumeCollapsedAtCurvatureScale h w p ↔
      volumeCollapsedAtCurvatureScale g w (cutPieceMap D i p) := by
  have hR := curvatureRadius_cutPieceMap_eq_of_lt g D i h hind hlt
  unfold volumeCollapsedAtCurvatureScale
  rw [hR]
  refine forall₂_congr fun r _ => forall_congr' fun hr => ?_
  rw [ballVolume_cutPieceMap_of_le g D i h hind (hr ▸ hlt).le]

end CutPiece

end DifferentialGeometry.Geometry.Collapse
