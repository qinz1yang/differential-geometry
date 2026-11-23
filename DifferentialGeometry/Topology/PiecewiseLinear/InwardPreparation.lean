module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.PartitionOfUnity
public import Mathlib.Topology.NatEmbedding
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.Subpath
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSupportedMotionTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.PiercingInwardMotion
public import DifferentialGeometry.Topology.PiecewiseLinear.PiercingInwardPreprocessing

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : VertexIndex 𝒦 𝒦' → ℝ}
  {ends : EdgeIndex 𝒦 𝒦' →
    VertexIndex 𝒦 𝒦' × VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem exists_inward_preparation_fixing_first
    (hprep : VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : EdgeIndex 𝒦 𝒦') :
    ∃ G' : VertexIndex 𝒦 𝒦' → M₁ → M₂,
      PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁
        Sp Tp cnt Pg G' ∧
      (∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e)}) ∧
      (∀ d, d ≠ e → G' (ends d).1 '' Aa d = G (ends d).1 '' Aa d ∧
        G' (ends d).2 '' Bb d = G (ends d).2 '' Bb d) ∧
      G' (ends e).1 = G (ends e).1 ∧
      ∃ a ∈ G' (ends e).2 '' Bb e ∩ G' (ends e).1 '' Cp (ends e).1,
        ∃ b ∈ G' (ends e).2 '' Bb e \ G' (ends e).1 '' Cp (ends e).1,
          (∀ y ∈ G' (ends e).2 '' Bb e ∩ G' (ends e).1 '' Cp (ends e).1,
            y ∉ connectedComponentIn
              (G' (ends e).2 '' Bb e ∩ G' (ends e).1 '' Cp (ends e).1) a →
            closure (connectedComponentIn
              (G' (ends e).2 '' Bb e ∩ G' (ends e).1 '' Cp (ends e).1) y) ⊆ interior (Tp e)) ∧
          ∀ y ∈ G' (ends e).2 '' Bb e \ G' (ends e).1 '' Cp (ends e).1,
            y ∉ connectedComponentIn
              (G' (ends e).2 '' Bb e \ G' (ends e).1 '' Cp (ends e).1) b →
            closure (connectedComponentIn
              (G' (ends e).2 '' Bb e \ G' (ends e).1 '' Cp (ends e).1) y) ⊆ interior (Tp e) := by
  obtain ⟨O, ψ, -, -, hO, hfirst, hforeign, hrim, hfix, hψ, hcell, hTp, hpush, -⟩ :=
    exists_piercing_inward_motion hprep hpack e
  let G' := vertexModification G (ends e).2 ψ
  have hpack' := piercing_conditions_after_inward_motion hprep hpack e ψ
    hfix hO hfirst hforeign hrim hψ hcell hTp
  have hfixSp : EqOn ψ id (interior (Sp e))ᶜ := hfix.mono
    (compl_subset_compl.mpr fun x hx => (hO (subset_closure hx)).1.1)
  have hoff : ∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e)} :=
    fun w x hx => vertexModification_eqOn G (ends e).2 ψ hfixSp w hx.2
  have hne : (ends e).1 ≠ (ends e).2 := by
    obtain ⟨-, -, -, -, -, -, -, -, he, -⟩ := hprep
    exact (he e).1
  have hGa : G' (ends e).1 = G (ends e).1 :=
    vertexModification_of_ne G (ends e).2 ψ hne
  refine ⟨G', hpack', hoff,
    step_other_annulus_images hprep hpack G' e hoff, hGa, ?_⟩
  obtain ⟨a, ha, b, hb, hin, hout⟩ := piercing_components_trapped hprep hpack e
  have hB := (piercing_annuli hprep hpack e).2.isCompact.isClosed
  have htrap := Homeomorph.exists_piercing_components_interior_trapped ψ hcell hB
    hTp hpush ha hb hin hout
  change ∃ a ∈ G' (ends e).2 '' Bb e ∩ G' (ends e).1 '' Cp (ends e).1,
    ∃ b ∈ G' (ends e).2 '' Bb e \ G' (ends e).1 '' Cp (ends e).1,
      (∀ y ∈ G' (ends e).2 '' Bb e ∩ G' (ends e).1 '' Cp (ends e).1,
        y ∉ connectedComponentIn
          (G' (ends e).2 '' Bb e ∩ G' (ends e).1 '' Cp (ends e).1) a →
        closure (connectedComponentIn
          (G' (ends e).2 '' Bb e ∩ G' (ends e).1 '' Cp (ends e).1) y) ⊆ interior (Tp e)) ∧
      ∀ y ∈ G' (ends e).2 '' Bb e \ G' (ends e).1 '' Cp (ends e).1,
        y ∉ connectedComponentIn
          (G' (ends e).2 '' Bb e \ G' (ends e).1 '' Cp (ends e).1) b →
        closure (connectedComponentIn
          (G' (ends e).2 '' Bb e \ G' (ends e).1 '' Cp (ends e).1) y) ⊆ interior (Tp e)
  simpa only [G', vertexModification_self,
    vertexModification_of_ne G (ends e).2 ψ hne, image_comp] using htrap

theorem exists_inward_preparation
    (hprep : VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : EdgeIndex 𝒦 𝒦') :
    ∃ G' : VertexIndex 𝒦 𝒦' → M₁ → M₂,
      PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁
        Sp Tp cnt Pg G' ∧
      (∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e)}) ∧
      (∀ d, d ≠ e → G' (ends d).1 '' Aa d = G (ends d).1 '' Aa d ∧
        G' (ends d).2 '' Bb d = G (ends d).2 '' Bb d) ∧
      ∃ a ∈ G' (ends e).2 '' Bb e ∩ G' (ends e).1 '' Cp (ends e).1,
        ∃ b ∈ G' (ends e).2 '' Bb e \ G' (ends e).1 '' Cp (ends e).1,
          (∀ y ∈ G' (ends e).2 '' Bb e ∩ G' (ends e).1 '' Cp (ends e).1,
            y ∉ connectedComponentIn
              (G' (ends e).2 '' Bb e ∩ G' (ends e).1 '' Cp (ends e).1) a →
            closure (connectedComponentIn
              (G' (ends e).2 '' Bb e ∩ G' (ends e).1 '' Cp (ends e).1) y) ⊆ interior (Tp e)) ∧
          ∀ y ∈ G' (ends e).2 '' Bb e \ G' (ends e).1 '' Cp (ends e).1,
            y ∉ connectedComponentIn
              (G' (ends e).2 '' Bb e \ G' (ends e).1 '' Cp (ends e).1) b →
            closure (connectedComponentIn
              (G' (ends e).2 '' Bb e \ G' (ends e).1 '' Cp (ends e).1) y) ⊆ interior (Tp e) := by
  obtain ⟨G', hp, ho, hi, -, ha⟩ :=
    exists_inward_preparation_fixing_first hprep hpack e
  exact ⟨G', hp, ho, hi, ha⟩

end DifferentialGeometry.Topology.PiecewiseLinear
