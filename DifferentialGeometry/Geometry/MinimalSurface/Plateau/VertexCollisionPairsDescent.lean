module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PreparedSheetComplexFlat
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.RelRegularNbhd
public import DifferentialGeometry.Topology.PiecewiseLinear.VertexCollisionPairsDescent
public import Mathlib.Topology.FiberBundle.Constructions
public import Mathlib.Topology.Homotopy.Lifting
public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.SpanningDisk
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Separation.Connected
public import DifferentialGeometry.Topology.Homology.BettiNumber
public import DifferentialGeometry.Topology.PiecewiseLinear.DoubleCoverComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import DifferentialGeometry.Topology.Homology.SimplicialChain
public import DifferentialGeometry.Topology.SimplicialComplex.OrderedSimplicialSet
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSimplicialHomologyTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.Orientation
public import DifferentialGeometry.Topology.Covering.DoubleCover

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

universe u

section Prepared

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M M' : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace M'] [ChartedSpace E M']
  {f : C(closedDisk, M)} {F : ℂ → M} {f' : C(closedDisk, M')} {F' : ℂ → M'}
  {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ} {N N' : ℕ}
  {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
  {A' : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N'))}
  {φ : ℂ → EuclideanSpace ℝ (Fin N)} {φ' : ℂ → EuclideanSpace ℝ (Fin N')}
  {h : EuclideanSpace ℝ (Fin N) → M} {h' : EuclideanSpace ℝ (Fin N') → M'}

theorem vertexCollisionPairs_ssubset_of_prepared [Finite T.faces]
    (hprep : IsPreparedSheetComplex (E := E) f F T α N A φ h)
    (hprep' : IsPreparedSheetComplex (E := E) f' F' T α N' A' φ' h')
    (pr : M' → M) (hlift : ∀ z, pr (f' z) = f z)
    (hsep : ∃ x y : closedDisk, f x = f y ∧ f' x ≠ f' y) :
    vertexCollisionPairs T (diskExtension f' ∘ α) ⊂
      vertexCollisionPairs T (diskExtension f ∘ α) :=
  vertexCollisionPairs_ssubset_of_separated T α hprep.alpha_bij.surjOn pr hlift
    hprep.face_map hprep'.face_map hprep.h_inj hprep'.h_inj hprep.factor hprep'.factor hsep

theorem vertexCollisionPairs_ssubset_of_cover [Finite T.faces] [T2Space M']
    (hprep : IsPreparedSheetComplex (E := E) f F T α N A φ h)
    (hprep' : IsPreparedSheetComplex (E := E) f' F' T α N' A' φ' h')
    (pr : M' → M) (hlift : ∀ z, pr (f' z) = f z) (τ : M' → M') (hτc : Continuous τ)
    (hτ₁ : ∀ x, pr (τ x) = pr x) (hτ₃ : ∀ x, τ x ≠ x)
    (hfib : ∀ x y, pr x = pr y → y = x ∨ y = τ x)
    (hconn : IsConnected (pr ⁻¹' Set.range f)) :
    vertexCollisionPairs T (diskExtension f' ∘ α) ⊂
      vertexCollisionPairs T (diskExtension f ∘ α) :=
  vertexCollisionPairs_ssubset_of_isConnected T α hprep.alpha_bij.surjOn pr hlift τ hτc hτ₁
    hτ₃ hfib hconn hprep.face_map hprep'.face_map hprep.h_inj hprep'.h_inj hprep.factor
    hprep'.factor

theorem not_separated_of_complexity_zero [Finite T.faces]
    (hprep : IsPreparedSheetComplex (E := E) f F T α N A φ h)
    (hprep' : IsPreparedSheetComplex (E := E) f' F' T α N' A' φ' h')
    (pr : M' → M) (hlift : ∀ z, pr (f' z) = f z)
    (hzero : (vertexCollisionPairs T (diskExtension f ∘ α)).card = 0) :
    ¬ ∃ x y : closedDisk, f x = f y ∧ f' x ≠ f' y := fun hsep => by
  have h0 := vertexCollisionPairs_ssubset_of_prepared hprep hprep' pr hlift hsep
  rw [Finset.card_eq_zero.mp hzero] at h0
  exact Finset.not_ssubset_empty _ h0

end Prepared

theorem flatDisk_no_separated_pair {M' : Type} [TopologicalSpace M'] [ChartedSpace Euclidean3 M']
    {F' : ℂ → M'} {f' : C(closedDisk, M')} {N' : ℕ}
    {A' : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N'))}
    {φ' : ℂ → EuclideanSpace ℝ (Fin N')} {h' : EuclideanSpace ℝ (Fin N') → M'}
    (hprep' : IsPreparedSheetComplex (E := Euclidean3) f' F' triComplex radialGrid N' A'
      φ' h')
    (pr : M' → Euclidean3) (hlift : ∀ z, pr (f' z) = flatDisk z) :
    ¬ ∃ x y : closedDisk, flatDisk x = flatDisk y ∧ f' x ≠ f' y :=
  not_separated_of_complexity_zero flatDisk_prepared hprep' pr hlift
    flatDisk_complexity_zero

section RelNbhd

variable {M : Type u} [TopologicalSpace M] [T2Space M]

theorem exists_double_cover_of_isRelRegularNbhd {f : C(closedDisk, M)} {Nb : Set M}
    {R : M → M} (hN : IsRelRegularNbhd f Nb R)
    (hε : ∀ (N' : ℕ) (Ab : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N')))
      (hb : EuclideanSpace ℝ (Fin N') → M), Ab.faces.Finite → ContinuousOn hb Ab.space →
      InjOn hb Ab.space → hb '' Ab.space = Nb →
      ∃ ε : SimplicialBoolCocycle Ab, ¬ ε.IsCoboundary)
    {O : Set M} (hO : IsOpen O) (hNO : Nb ⊆ O) {G : unitInterval × M → M}
    (hGc : ContinuousOn G (univ ×ˢ O)) (hG0 : ∀ x ∈ O, G (0, x) = x)
    (hG1 : ∀ x ∈ O, G (1, x) ∈ Nb) (hGfix : ∀ t, ∀ x ∈ Nb, G (t, x) = x)
    (hGmaps : ∀ t, MapsTo (fun x => G (t, x)) O O) :
    ∃ (X' : Type u) (_ : TopologicalSpace X') (p : X' → M) (τ : X' → X') (f' : C(closedDisk, X')),
      T2Space X' ∧ Continuous p ∧ range p = O ∧ IsCoveringMapOn p O ∧ ConnectedSpace X' ∧
      IsConnected O ∧ Continuous τ ∧ (∀ x, p (τ x) = p x) ∧ (∀ x, τ (τ x) = x) ∧
      (∀ x, τ x ≠ x) ∧ (∀ x y, p x = p y → y = x ∨ y = τ x) ∧
      IsConnected (p ⁻¹' range f) ∧ (∀ z, p (f' z) = f z) := by
  obtain ⟨-, hconn, ⟨N', Ab, hb, hAb, -, hbc, hbi, hbN⟩, -, -, -, hRm, -, ⟨H, hHc, hH0, hH1, hHfix,
    hHm⟩, hLN, -⟩ := hN
  obtain ⟨ε, hεn⟩ := hε N' Ab hb hAb hbc hbi hbN
  exact exists_double_cover_of_relRegularNbhd hAb hbc hbi hbN hconn ε hεn hLN hRm hHc hH0 hH1
    hHfix hHm hO hNO hGc hG0 hG1 hGfix hGmaps

theorem r11_pl_half {T : _root_.Geometry.SimplicialComplex ℝ ℂ} [Finite T.faces]
    {α : ℂ → ℂ} (hα : SurjOn α T.space (Metric.closedBall 0 1)) {N : ℕ}
    {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M} {f : C(closedDisk, M)}
    (hφ : ∀ s ∈ T.faces, s.image φ ∈ A.faces ∧ (s.image φ).card = s.card)
    (hinj : InjOn h A.space)
    (hfac : ∀ z ∈ T.space, h (simplicialMap T φ z) = diskExtension f (α z))
    {Nb : Set M} {R : M → M} (hN : IsRelRegularNbhd f Nb R)
    (hε : ∀ (N' : ℕ) (Ab : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N')))
      (hb : EuclideanSpace ℝ (Fin N') → M), Ab.faces.Finite → ContinuousOn hb Ab.space →
      InjOn hb Ab.space → hb '' Ab.space = Nb →
      ∃ ε : SimplicialBoolCocycle Ab, ¬ ε.IsCoboundary)
    {O : Set M} (hO : IsOpen O) (hNO : Nb ⊆ O) {G : unitInterval × M → M}
    (hGc : ContinuousOn G (univ ×ˢ O)) (hG0 : ∀ x ∈ O, G (0, x) = x)
    (hG1 : ∀ x ∈ O, G (1, x) ∈ Nb) (hGfix : ∀ t, ∀ x ∈ Nb, G (t, x) = x)
    (hGmaps : ∀ t, MapsTo (fun x => G (t, x)) O O)
    (hup : ∀ (X' : Type u) (_ : TopologicalSpace X') (p : X' → M) (f' : C(closedDisk, X')),
      range p = O → IsCoveringMapOn p O → (∀ z, p (f' z) = f z) →
      ∃ (N' : ℕ) (A' : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N')))
        (φ' : ℂ → EuclideanSpace ℝ (Fin N')) (h' : EuclideanSpace ℝ (Fin N') → X'),
        (∀ s ∈ T.faces, s.image φ' ∈ A'.faces ∧ (s.image φ').card = s.card) ∧
        InjOn h' A'.space ∧
        ∀ z ∈ T.space, h' (simplicialMap T φ' z) = diskExtension f' (α z)) :
    ∃ (X' : Type u) (_ : TopologicalSpace X') (p : X' → M) (τ : X' → X') (f' : C(closedDisk, X')),
      range p = O ∧ IsCoveringMapOn p O ∧ ConnectedSpace X' ∧ Continuous τ ∧
      (∀ x, p (τ x) = p x) ∧ (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x) ∧
      (∀ x y, p x = p y → y = x ∨ y = τ x) ∧ IsConnected (p ⁻¹' range f) ∧ (∀ z, p (f' z) = f z) ∧
      vertexCollisionPairs T (diskExtension f' ∘ α) ⊂
        vertexCollisionPairs T (diskExtension f ∘ α) := by
  obtain ⟨X', _, p, τ, f', hT2, -, hrange, hcov, hconnX, -, hτc, hτ₁, hτ₂, hτ₃, hfib, hconn,
    hlift⟩ := exists_double_cover_of_isRelRegularNbhd hN hε hO hNO hGc hG0 hG1 hGfix
    hGmaps
  obtain ⟨N', A', φ', h', hφ', hinj', hfac'⟩ := hup X' ‹_› p f' hrange hcov hlift
  exact ⟨X', ‹_›, p, τ, f', hrange, hcov, hconnX, hτc, hτ₁, hτ₂, hτ₃, hfib, hconn, hlift,
    vertexCollisionPairs_ssubset_of_isConnected T α hα p hlift τ hτc hτ₁ hτ₃ hfib hconn hφ
      hφ' hinj hinj' hfac hfac'⟩

end RelNbhd

end DifferentialGeometry.Geometry
