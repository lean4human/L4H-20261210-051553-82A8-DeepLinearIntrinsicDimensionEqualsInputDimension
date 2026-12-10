import Mathlib.Probability.Distributions.Gaussian.Multivariate

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Independent standard Gaussian columns and an independent standard Gaussian offset. -/
noncomputable def deepLinearSampleLaw (ι : Type) [Fintype ι] (d : ℕ) :
    Measure ((Fin d → EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) :=
  (Measure.pi (fun _ : Fin d => stdGaussian (EuclideanSpace ℝ ι))).prod (stdGaussian (EuclideanSpace ℝ ι))

/-- The source's random affine d-plane, using its equivalent Gaussian column generator. -/
noncomputable def deepLinearAffinePlane {ι : Type} [Fintype ι] (d : ℕ)
    (z : (Fin d → EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι) :=
  if d = Fintype.card ι then Set.univ
  else {x | x - z.2 ∈ Submodule.span ℝ (Set.range z.1)}

/-- Equation (3); the empty infimum is infinity, and only dimensions 0 through p occur. -/
noncomputable def deepLinearIntrinsicDimension {ι : Type} [Fintype ι] (Θ : Set (EuclideanSpace ℝ ι)) : ℕ∞ :=
  sInf {n | ∃ d : ℕ, d ≤ Fintype.card ι ∧ n = (d : ℕ∞) ∧
    deepLinearSampleLaw ι d {z | (deepLinearAffinePlane d z ∩ Θ).Nonempty} = 1}

/-- W_(l+1), with zero only at unused indices l >= L. -/
noncomputable def deepLinearWeight {L : ℕ} {m : ℕ → ℕ}
    (θ : EuclideanSpace ℝ ((Σ l : Fin L, Fin (m (l.val + 1)) × Fin (m l.val)) ⊕ Fin (m L))) (l : ℕ)
    : Matrix (Fin (m (l + 1))) (Fin (m l)) ℝ :=
  fun i j => if h : l < L then θ (Sum.inl ⟨⟨l, h⟩, (i, j)⟩) else 0

/-- W_l ... W_1, with the identity at l = 0. -/
noncomputable def deepLinearWeightProduct {L : ℕ} {m : ℕ → ℕ}
    (θ : EuclideanSpace ℝ ((Σ l : Fin L, Fin (m (l.val + 1)) × Fin (m l.val)) ⊕ Fin (m L))) :
    (l : ℕ) → Matrix (Fin (m l)) (Fin (m 0)) ℝ
  | 0 => 1
  | l + 1 => deepLinearWeight θ l * deepLinearWeightProduct θ l

/-- W_1^T ... W_L^T a, using the transpose of the ordered matrix product. -/
noncomputable def deepLinearRealization {L : ℕ} {m : ℕ → ℕ}
    (θ : EuclideanSpace ℝ ((Σ l : Fin L, Fin (m (l.val + 1)) × Fin (m l.val)) ⊕ Fin (m L))) : Fin (m 0) → ℝ :=
  (deepLinearWeightProduct θ L).transpose.mulVec (fun i => θ (Sum.inr i))

/-- Equation (20), as an explicit polynomial fiber. -/
noncomputable def deepLinearSolutionSet {L : ℕ} {m : ℕ → ℕ} (u : Fin (m 0) → ℝ) :
    Set (EuclideanSpace ℝ ((Σ l : Fin L, Fin (m (l.val + 1)) × Fin (m l.val)) ⊕ Fin (m L))) :=
  {θ | deepLinearRealization θ = u}

/-- The predicted equality for every positive depth, input dimension, and width. -/
def wishpool_target_prop : Prop :=
  ∀ (L : ℕ) (m : ℕ → ℕ), 1 ≤ L → (∀ l : ℕ, l ≤ L → 1 ≤ m l) →
    ∀ u : Fin (m 0) → ℝ, u ≠ 0 →
      deepLinearIntrinsicDimension (deepLinearSolutionSet (L := L) u) = (m 0 : ℕ∞)
