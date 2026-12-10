module

public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.NormalFlowMap
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.SoulCarrierFlow
public import DifferentialGeometry.Geometry.Metric.Pullback.TransportedCarrier
public import DifferentialGeometry.Geometry.Thurston.FlatPrime
public import DifferentialGeometry.Geometry.Thurston.ProjectiveSumDihedral
public import DifferentialGeometry.Geometry.Thurston.SphericalProductUniversalCover
public import DifferentialGeometry.Topology.VectorBundle.DiscCoreExhaustion

@[expose] public section

set_option autoImplicit false

noncomputable section

section MoveCompactClassification

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def IsCompactNonnegativeType (P : ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  (∃ Γ : SphericalSpaceFormGroup, Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      P.toClosedOrientedManifold Γ.manifold.toClosedOrientedManifold)) ∨
    Nonempty (P.Carrier ≃ₘ⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ SphereTwoTimesCircle) ∨
    Nonempty (P.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier) ∨
    ((∃ G : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier, G.model = .euclidean) ∧
      ∃ p : E3 → P.Carrier, IsCoveringMap p ∧ Function.Surjective p ∧
        IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p)

theorem isCompactNonnegativeType_of_spherical (P : ConnectedClosedOrientedManifold.{u} 3)
    (G : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier) (hG : G.model = .spherical) :
    IsCompactNonnegativeType P := by
  have hA : DifferentialGeometry.Geometry.HasThurstonAtlas G.metric .spherical := hG ▸ G.atlas
  exact Or.inl
    (exists_orientedDiffeomorph_sphericalSpaceForm_of_constantPositiveSectionalCurvature P G.metric
      (DifferentialGeometry.Geometry.constantPositiveSectionalCurvatureMetric_of_hasThurstonAtlas_spherical hA))

theorem isCompactNonnegativeType_of_sphericalProduct (P : ConnectedClosedOrientedManifold.{u} 3)
    (G : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier) (hG : G.model = .sphericalProduct) :
    IsCompactNonnegativeType P := by
  obtain ⟨Γ, ⟨pr⟩, hcls⟩ :=
    DifferentialGeometry.Geometry.Thurston.exists_classified_presentation_of_universalCover
      DifferentialGeometry.Geometry.Thurston.sphericalProductUniversalCover P G hG
  rcases hcls with ⟨A, c, hA, hc, rfl⟩ | ⟨c₁, c₂, hne, rfl⟩
  · exact Or.inr (Or.inl
      (DifferentialGeometry.Geometry.Thurston.nonempty_diffeomorph_of_cyclic_presentation A c hA
        hc pr))
  · exact Or.inr (Or.inr (Or.inl
      (DifferentialGeometry.Geometry.Thurston.dihedralCylinderQuotientIsProjectiveSum P.Carrier c₁ c₂ hne
        pr)))

theorem isCompactNonnegativeType_of_euclidean (P : ConnectedClosedOrientedManifold.{u} 3)
    (G : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier) (hG : G.model = .euclidean) :
    IsCompactNonnegativeType P :=
  Or.inr (Or.inr (Or.inr ⟨⟨G, hG⟩, DifferentialGeometry.Geometry.Thurston.exists_isCoveringMap_of_euclidean P G hG⟩))

end DifferentialGeometry.Geometry.Collapse

end MoveCompactClassification

section MoveNoncompactCarrierData

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Comparison.FiniteSoul
open DifferentialGeometry.Topology (TransportedCarrier)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [CompleteSpace M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {B : Type*} [TopologicalSpace B] [ChartedSpace EB B] [IsManifold 𝓘(ℝ, EB) ∞ B] [CompactSpace B]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ s, NormedAddCommGroup (V s)]
  [∀ s, InnerProductSpace ℝ (V s)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, EB)] [IsContMDiffRiemannianBundle 𝓘(ℝ, EB) ∞ F V]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

theorem noncompact_carrier_data [NeZero (Module.finrank ℝ E)] {r : ℕ∞}
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {S : Set M} (hSc : IsCompact S) (hSne : S.Nonempty)
    (hout : ∀ q ∉ S, ∃ v : E, g.inner q v v = 1 ∧
      ∀ u ∈ g.finiteMinimizingDirectionsTo S q, g.inner q v u < 0)
    {ε : ℝ} (hε : 0 < ε) (ψ : M → TangentBundle I M)
    (hψs : ContMDiffOn I I.tangent ((r - 1 : ℕ∞) : ℕ∞ω) ψ {x | infDist x S < ε})
    (hψ : ∀ x, infDist x S < ε → ψ x ∈ normalSetFinite g S ∧ g.expMap (ψ x) = x ∧
      Real.sqrt (g.inner (ψ x).proj (ψ x).snd (ψ x).snd) = infDist x S)
    (hψexp : ∀ v ∈ normalSetFinite g S, Real.sqrt (g.inner v.proj v.snd v.snd) < ε →
      ψ (g.expMap v) = v ∧ infDist (g.expMap v) S = Real.sqrt (g.inner v.proj v.snd v.snd))
    (hdS : ContMDiffOn I 𝓘(ℝ, ℝ) ((r - 1 : ℕ∞) : ℕ∞ω) (fun x => infDist x S)
      {x | 0 < infDist x S ∧ infDist x S < ε})
    (b : B → M) (hbinj : Injective b) (hbS : range b = S)
    (hbinv : ∃ R : M → B, (∀ s, R (b s) = s) ∧
      ∀ x ∈ S, ContMDiffAt I 𝓘(ℝ, EB) ((r - 1 : ℕ∞) : ℕ∞ω) R x)
    (ι : TotalSpace F V → TangentBundle I M)
    (hι : ContMDiff (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) I.tangent ((r - 1 : ℕ∞) : ℕ∞ω) ι)
    (hιb : ∀ z, (ι z).proj = b z.proj)
    (hιlin : ∀ s : B, ∃ A : V s →L[ℝ] E, ∀ w : V s, @Eq E (ι ⟨s, w⟩).snd (A w))
    (hιnorm : ∀ z : TotalSpace F V, g.inner (ι z).proj (ι z).snd (ι z).snd = ‖z.2‖ ^ 2)
    (hιν : ∀ z, ι z ∈ normalSetFinite g S)
    (hιonto : ∀ v ∈ normalSetFinite g S, ∃ z, ι z = v) (p : M) :
    ∃ (X : (x : M) → TangentSpace I x) (ℓ A₂ : ℝ)
      (e : TotalSpace F V ≃ₘ^((r - 2 : ℕ∞) : ℕ∞ω)⟮𝓘(ℝ, EB).prod 𝓘(ℝ, F), I⟯ M),
      0 < ℓ ∧ 0 < A₂ ∧ (∀ x, g.inner x (X x) (X x) ≤ 4) ∧
      (∀ q, A₂ ≤ dist p q → ∀ u ∈ g.finiteMinimizingDirectionsTo {p} q,
        g.inner q (X q) u ≤ -(1 / 4)) ∧
      (∀ s : B, e ⟨s, 0⟩ = b s) ∧
      ∃ W : (y : TransportedCarrier e.toHomeomorph) → TangentSpace (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) y,
        ContMDiff (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) (𝓘(ℝ, EB).prod 𝓘(ℝ, F)).tangent ∞
          (fun y => (⟨y, W y⟩ :
            TangentBundle (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) (TransportedCarrier e.toHomeomorph))) ∧
        (∀ y, mfderiv (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) I (TransportedCarrier.identity e) y (W y) =
          X y.point) ∧
        (∀ (m' : ℕ∞ω) (hmn : m' ≤ (r : ℕ∞ω) + 1) (hmr : m' + 1 ≤ ((r - 2 : ℕ∞) : ℕ∞ω))
          (y : TransportedCarrier e.toHomeomorph),
          (DifferentialGeometry.Geometry.Metric.Pullback.metric e g hmn hmr).inner y (W y) (W y) ≤ 4) ∧
        (∀ y, ℓ < ‖((TransportedCarrier.diffeomorph (IX := 𝓘(ℝ, EB).prod 𝓘(ℝ, F))
            e.toHomeomorph).symm y).2‖ →
          mvfderiv (I := 𝓘(ℝ, EB).prod 𝓘(ℝ, F))
            (fun y' => ‖((TransportedCarrier.diffeomorph (IX := 𝓘(ℝ, EB).prod 𝓘(ℝ, F))
              e.toHomeomorph).symm y').2‖) y (W y) = 1) ∧
        Continuous (fun y => ‖((TransportedCarrier.diffeomorph (IX := 𝓘(ℝ, EB).prod 𝓘(ℝ, F))
            e.toHomeomorph).symm y).2‖) ∧
        (∀ T, IsCompact {y | ‖((TransportedCarrier.diffeomorph (IX := 𝓘(ℝ, EB).prod 𝓘(ℝ, F))
            e.toHomeomorph).symm y).2‖ ≤ T}) ∧
        ContMDiffOn (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
          (fun y => ‖((TransportedCarrier.diffeomorph (IX := 𝓘(ℝ, EB).prod 𝓘(ℝ, F))
            e.toHomeomorph).symm y).2‖)
          {y | 0 < ‖((TransportedCarrier.diffeomorph (IX := 𝓘(ℝ, EB).prod 𝓘(ℝ, F))
            e.toHomeomorph).symm y).2‖} ∧
        ∀ T : ℝ, 0 < T → ∃ Ψ : PartialDiffeomorph (𝓘(ℝ, EB).prod 𝓘(ℝ, F))
            (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) (TransportedCarrier e.toHomeomorph)
            (TransportedCarrier e.toHomeomorph) ∞,
          Ψ.source = interior {y | ‖((TransportedCarrier.diffeomorph
            (IX := 𝓘(ℝ, EB).prod 𝓘(ℝ, F)) e.toHomeomorph).symm y).2‖ ≤ T} ∧
          Ψ.target = univ := by
  obtain ⟨X, φ, ℓ, A₂, δ, prof, hℓ, hA₂, hδ, -, -, -, hXB, -, hφ0, hφadd, hφX, hmargin, -, -,
      hprof, hprof0, -, -, hXS, e, he0, -, hray, hXray, -, -, -⟩ :=
    exists_finite_normalFlowMap_tube g hr hnorm hsec hSc hSne hout hε ψ hψs hψ hψexp hdS b hbinj
      hbS hbinv ι hι hιb hιlin hιnorm hιν hιonto p
  have hXS' : ∀ s : B, X (e ⟨s, 0⟩) = 0 := fun s => by
    rw [he0 s]
    exact hXS (b s) (hbS ▸ mem_range_self s)
  obtain ⟨-, W, -, -, hW, hWX, -, -, hdu⟩ :=
    exists_smooth_carrierFlow hr e X hδ prof hprof hprof0 hXS' hXray φ hφ0 hφadd hφX hℓ.le hray
  obtain ⟨hu, hucpt, -, huW, hcore⟩ :=
    DifferentialGeometry.Topology.VectorBundle.discCore_regularity_and_interiorCharts (TransportedCarrier.diffeomorph (IX := 𝓘(ℝ, EB).prod 𝓘(ℝ, F))
      e.toHomeomorph)
  refine ⟨X, ℓ, A₂, e, hℓ, hA₂, hXB, hmargin, he0, W, hW, hWX, fun m' hmn hmr y => ?_, hdu, hu,
    hucpt, huW, hcore⟩
  rw [DifferentialGeometry.Geometry.Metric.Pullback.metric_inner, hWX y]
  exact hXB y.point

end DifferentialGeometry.Geometry.Collapse

end MoveNoncompactCarrierData
