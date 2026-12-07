module

public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Orientation
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationComparison
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationOpen
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
public import DifferentialGeometry.Topology.Manifold.DiffeomorphPullbackOrientation

public section

set_option autoImplicit false

noncomputable section

open Manifold
open TopologicalSpace (Opens)
open scoped Manifold ContDiff

namespace DifferentialGeometry.PartialDiffeomorph

open DifferentialGeometry.Topology.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
variable {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]

theorem tangentOrientationEquiv_eq_iff_of_isPreconnected
    (Φ : _root_.PartialDiffeomorph I J M N (∞ : WithTop ℕ∞))
    (oM : SmoothOrientation I M) (oN : SmoothOrientation J N)
    {s : Set M} (hs : IsPreconnected s) (hsource : s ⊆ Φ.source)
    {x y : M} (hx : x ∈ s) (hy : y ∈ s) :
    (tangentOrientationEquiv
      ((Φ.isLocalDiffeomorphAt I J ∞ (hsource hx)).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv (oM.val x) = oN.val (Φ x)) ↔
    (tangentOrientationEquiv
      ((Φ.isLocalDiffeomorphAt I J ∞ (hsource hy)).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv (oM.val y) = oN.val (Φ y)) := by
  let U : Opens M := ⟨Φ.source, Φ.open_source⟩
  let hU : (U : Set M) ⊆ Φ.source := fun _ hz => hz
  let a : s → U := fun z => ⟨z.val, hsource z.property⟩
  have ha : Continuous a := continuous_subtype_val.subtype_mk _
  let o₁ := restrictSmoothOrientation I U oM
  let o₂ := pullbackSmoothOrientation Φ hU oN
  have hconstant := (smoothOrientation_agreement_locallyConstant I o₁ o₂).comp_continuous ha
  let : PreconnectedSpace s := Subtype.preconnectedSpace hs
  have heq := hconstant.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩
  have hpoint (z : s) : (o₁.val (a z) = o₂.val (a z)) ↔
      (tangentOrientationEquiv
        ((Φ.isLocalDiffeomorphAt I J ∞ (hsource z.property)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv (oM.val z.val) = oN.val (Φ z.val)) := by
    rw [← pullbackSmoothOrientation_pushforward Φ hU oN (a z)]
    exact (tangentOrientationEquiv
      ((Φ.isLocalDiffeomorphAt I J ∞ (hsource z.property)).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv).injective.eq_iff.symm
  exact (hpoint ⟨x, hx⟩).symm.trans ((Iff.of_eq heq).trans (hpoint ⟨y, hy⟩))

end DifferentialGeometry.PartialDiffeomorph

namespace DifferentialGeometry.PartialDiffeomorph

open DifferentialGeometry.Topology.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
variable {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]

theorem tangentOrientationEquiv_eq_or_eq_neg_of_isPreconnected
    (Φ : _root_.PartialDiffeomorph I J M N (∞ : WithTop ℕ∞))
    (oM : SmoothOrientation I M) (oN : SmoothOrientation J N)
    {s : Set M} (hs : IsPreconnected s) (hsource : s ⊆ Φ.source) :
    (∀ (x : M) (hx : x ∈ s), tangentOrientationEquiv
      ((Φ.isLocalDiffeomorphAt I J ∞ (hsource hx)).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv (oM.val x) = oN.val (Φ x)) ∨
    (∀ (x : M) (hx : x ∈ s), tangentOrientationEquiv
      ((Φ.isLocalDiffeomorphAt I J ∞ (hsource hx)).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv (oM.val x) = -oN.val (Φ x)) := by
  rcases s.eq_empty_or_nonempty with hempty | ⟨p, hp⟩
  · left
    intro x hx
    simp only [hempty, Set.mem_empty_iff_false] at hx
  · let : FiniteDimensional ℝ (TangentSpace J (Φ p)) :=
      inferInstanceAs (FiniteDimensional ℝ F)
    rcases Orientation.eq_or_eq_neg
      (tangentOrientationEquiv
        ((Φ.isLocalDiffeomorphAt I J ∞ (hsource hp)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv (oM.val p)) (oN.val (Φ p)) (by simp) with hpos | hneg
    · left
      intro x hx
      exact (tangentOrientationEquiv_eq_iff_of_isPreconnected Φ oM oN hs hsource hp hx).mp hpos
    · right
      intro x hx
      exact (tangentOrientationEquiv_eq_iff_of_isPreconnected Φ oM (negSmoothOrientation J oN)
        hs hsource hp hx).mp hneg

omit [FiniteDimensional ℝ E] in
private theorem orientation_cast_apply_eq_reindex_local {a b : ℕ} (h : a = b)
    (O : ManifoldOrientation I M a) (x : M) :
    (cast (congrArg (fun k => ManifoldOrientation I M k) h) O).orientation x =
      Orientation.reindex ℝ (TangentSpace I x) (finCongr h) (O.orientation x) := by
  subst b
  change O.orientation x = Orientation.reindex ℝ (TangentSpace I x) (Equiv.refl _) _
  rw [Orientation.reindex_refl]
  rfl

private theorem exists_manifoldOrientation_pullback_local {n : ℕ}
    (hn : Module.finrank ℝ E = n) (f : M → N)
    (hf : ContMDiff I J ∞ f) (hbij : ∀ x, Function.Bijective (mfderiv I J f x))
    (O : ManifoldOrientation J N n) :
    ∃ OM : ManifoldOrientation I M n, ∀ x : M,
      Orientation.map (Fin n) (differentialEquivOfBijective I J f hbij x).toLinearEquiv
        (OM.orientation x) = O.orientation (f x) := by
  have hF := O.dimension_eq
  let O' : ManifoldOrientation J N (Module.finrank ℝ F) :=
    cast (congrArg (fun k => ManifoldOrientation J N k) hF.symm) O
  have hO' (y : N) : O'.orientation y =
      Orientation.reindex ℝ (TangentSpace J y) (finCongr hF.symm) (O.orientation y) :=
    orientation_cast_apply_eq_reindex_local hF.symm O y
  let s := smoothOrientationOfManifoldOrientation J O'
  let t := DifferentialGeometry.Topology.Manifold.pullbackSmoothOrientation I J f hf hbij s
  obtain ⟨OM, hOM⟩ := exists_manifoldOrientation_eq_of_smoothOrientation I t
  let OM' : ManifoldOrientation I M n :=
    cast (congrArg (fun k => ManifoldOrientation I M k) hn) OM
  have hOM' (x : M) : OM'.orientation x =
      Orientation.reindex ℝ (TangentSpace I x) (finCongr hn) (t.val x) := by
    rw [show OM'.orientation x = _ from orientation_cast_apply_eq_reindex_local hn OM x]
    rw [congrFun hOM x]
  refine ⟨OM', ?_⟩
  intro x
  rw [hOM']
  change Orientation.map (Fin n) (differentialEquivOfBijective I J f hbij x).toLinearEquiv
    (Orientation.reindex ℝ E (finCongr hn)
      (tangentOrientationEquiv (differentialEquivOfBijective I J f hbij x).symm.toLinearEquiv
        (O'.orientation (f x)))) = _
  rw [hO']
  exact tangentOrientationEquiv_symm_reindex_map
    (differentialEquivOfBijective I J f hbij x).toLinearEquiv hn hF (O.orientation (f x))

theorem exists_manifoldOrientation_eq_or_opposite {n : ℕ}
    (Φ : _root_.PartialDiffeomorph I J M N (∞ : WithTop ℕ∞))
    (oM : ManifoldOrientation I M n) (oN : ManifoldOrientation J N n)
    (hdim : Module.finrank ℝ E = n)
    (hbij : ∀ p : (⟨Φ.source, Φ.open_source⟩ : Opens M),
      Function.Bijective (mfderiv I J (fun q : (⟨Φ.source, Φ.open_source⟩ : Opens M) => Φ q.val) p))
    (hconn : IsPreconnected Φ.source) (p0 : M) (hp0 : p0 ∈ Φ.source) :
    ∃ O : ManifoldOrientation I M n, (O = oM ∨ O = oM.opposite) ∧
      ∀ p : (⟨Φ.source, Φ.open_source⟩ : Opens M),
        Orientation.map (Fin n)
          (differentialEquivOfBijective I J
            (fun q : (⟨Φ.source, Φ.open_source⟩ : Opens M) => Φ q.val) hbij p).toLinearEquiv
          (O.orientation p.val) = oN.orientation (Φ p.val) := by
  let U : Opens M := ⟨Φ.source, Φ.open_source⟩
  let f : U → N := fun p => Φ p.val
  have hf : ContMDiff I J ∞ f := by
    intro p
    rw [contMDiffAt_subtype_iff]
    exact Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds p.property)
  obtain ⟨P, hP⟩ := exists_manifoldOrientation_pullback_local (I := I) (J := J)
    hdim f hf hbij oN
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hconn
  have hc : Fintype.card (Fin n) = Module.finrank ℝ E := by
    simpa using oM.dimension_eq.symm
  let pU : U := ⟨p0, hp0⟩
  rcases Orientation.eq_or_eq_neg (P.orientation pU) ((oM.restrictOpen U).orientation pU) hc with h | h
  · have hPeq : P = oM.restrictOpen U :=
      ManifoldOrientation.eq_of_eq_at P (oM.restrictOpen U) pU h
    refine ⟨oM, Or.inl rfl, fun p => ?_⟩
    have hp := hP p
    rw [hPeq, ManifoldOrientation.restrictOpen_orientation] at hp
    simpa only [f, U] using hp
  · have hPeq : P = (oM.restrictOpen U).opposite :=
      ManifoldOrientation.eq_of_eq_at P (oM.restrictOpen U).opposite pU h
    refine ⟨oM.opposite, Or.inr rfl, fun p => ?_⟩
    have hp := hP p
    rw [hPeq, ManifoldOrientation.opposite_orientation,
      ManifoldOrientation.restrictOpen_orientation] at hp
    change Orientation.map (Fin n) (differentialEquivOfBijective I J f hbij p).toLinearEquiv
      (oM.opposite.orientation p.val) = oN.orientation (f p)
    rw [ManifoldOrientation.opposite_orientation]
    exact hp


theorem exists_manifoldOrientation_target_eq_or_opposite {n : ℕ}
    (Φ : _root_.PartialDiffeomorph I J M N (∞ : WithTop ℕ∞))
    (oM : ManifoldOrientation I M n) (oN : ManifoldOrientation J N n)
    (hdim : Module.finrank ℝ E = n)
    (hbij : ∀ p : (⟨Φ.source, Φ.open_source⟩ : Opens M),
      Function.Bijective (mfderiv I J (fun q : (⟨Φ.source, Φ.open_source⟩ : Opens M) => Φ q.val) p))
    (hconn : IsPreconnected Φ.source) (p0 : M) (hp0 : p0 ∈ Φ.source) :
    ∃ O : ManifoldOrientation J N n, (O = oN ∨ O = oN.opposite) ∧
      ∀ p : (⟨Φ.source, Φ.open_source⟩ : Opens M),
        Orientation.map (Fin n)
          (differentialEquivOfBijective I J
            (fun q : (⟨Φ.source, Φ.open_source⟩ : Opens M) => Φ q.val) hbij p).toLinearEquiv
          (oM.orientation p.val) = O.orientation (Φ p.val) := by
  let U : Opens M := ⟨Φ.source, Φ.open_source⟩
  let f : U → N := fun p => Φ p.val
  have hf : ContMDiff I J ∞ f := by
    intro p
    rw [contMDiffAt_subtype_iff]
    exact Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds p.property)
  obtain ⟨P, hP⟩ := exists_manifoldOrientation_pullback_local (I := I) (J := J)
    hdim f hf hbij oN
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hconn
  have hc : Fintype.card (Fin n) = Module.finrank ℝ E := by
    simpa using oM.dimension_eq.symm
  let pU : U := ⟨p0, hp0⟩
  rcases Orientation.eq_or_eq_neg (P.orientation pU)
    ((oM.restrictOpen U).orientation pU) hc with h | h
  · have hPeq : P = oM.restrictOpen U :=
      ManifoldOrientation.eq_of_eq_at P (oM.restrictOpen U) pU h
    refine ⟨oN, Or.inl rfl, fun p => ?_⟩
    have hp := hP p
    rw [hPeq, ManifoldOrientation.restrictOpen_orientation] at hp
    exact hp
  · have hPeq : P = (oM.restrictOpen U).opposite :=
      ManifoldOrientation.eq_of_eq_at P (oM.restrictOpen U).opposite pU h
    refine ⟨oN.opposite, Or.inr rfl, fun p => ?_⟩
    let pM : M := p.1
    let pN : N := f p
    have hp := hP p
    rw [hPeq, ManifoldOrientation.opposite_orientation,
      ManifoldOrientation.restrictOpen_orientation] at hp
    change Orientation.map (Fin n)
      (differentialEquivOfBijective I J f hbij p).toLinearEquiv
      (-oM.orientation pM) = oN.orientation pN at hp
    have hp' : Orientation.map (Fin n)
        (differentialEquivOfBijective I J f hbij p).toLinearEquiv
        (oM.orientation pM) = -oN.orientation pN := by
      have hneg : Orientation.map (Fin n)
          (differentialEquivOfBijective I J f hbij p).toLinearEquiv
          (-oM.orientation pM) =
          -Orientation.map (Fin n)
            (differentialEquivOfBijective I J f hbij p).toLinearEquiv
            (oM.orientation pM) := Orientation.map_neg _ _
      rw [hneg] at hp
      exact neg_eq_iff_eq_neg.mp hp
    rw [ManifoldOrientation.opposite_orientation]
    simpa only [pM, pN] using hp'

end DifferentialGeometry.PartialDiffeomorph
