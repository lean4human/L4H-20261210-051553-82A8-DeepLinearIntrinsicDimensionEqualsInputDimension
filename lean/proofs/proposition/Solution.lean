-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.QuadraticForms.DeepLinearIntrinsicDimensionRefutation

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

-- Adapt the pinned scalar counterexample to the definitions in Target.
set_option synthInstance.maxSize 512

private theorem gaussian_open_support (ι : Type) [Fintype ι] :
    (stdGaussian (EuclideanSpace ℝ ι)).IsOpenPosMeasure := by
  let : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  rw [← map_pi_eq_stdGaussian]
  exact (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).isOpenPosMeasure_map
    (Equiv.surjective (WithLp.equiv 2 (ι → ℝ)).symm)

private def w : ((Σ _ : Fin 1, Fin 1 × Fin 1) ⊕ Fin 1) := Sum.inl ⟨0, (0, 0)⟩
private def a : ((Σ _ : Fin 1, Fin 1 × Fin 1) ⊕ Fin 1) := Sum.inr 0

private def missZero :
    Set ((Fin 0 → EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1 × Fin 1) ⊕ Fin 1)) ×
      EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1 × Fin 1) ⊕ Fin 1)) :=
  {z | z.2 w * z.2 a < 1}
private def missOne :
    Set ((Fin 1 → EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1 × Fin 1) ⊕ Fin 1)) ×
      EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1 × Fin 1) ⊕ Fin 1)) :=
  {z | z.1 0 w * z.1 0 a < 0 ∧
    discrim (z.1 0 w * z.1 0 a)
      (z.2 w * z.1 0 a + z.1 0 w * z.2 a) (z.2 w * z.2 a - 1) < 0}

private theorem scalar_fiber (θ : EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1 × Fin 1) ⊕ Fin 1))
    (h : θ ∈ deepLinearSolutionSet (L := 1) (m := fun _ => 1) (fun _ => 1)) :
    θ w * θ a = 1 := by
  have hv := congrFun h 0
  simpa [deepLinearRealization, deepLinearWeightProduct, deepLinearWeight, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, w, a] using hv

private theorem miss_zero_open : IsOpen missZero := by
  exact isOpen_lt (by fun_prop) continuous_const

private theorem miss_one_open : IsOpen missOne := by
  exact (isOpen_lt
    (by fun_prop : Continuous
      (fun z : (Fin 1 → EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1 × Fin 1) ⊕ Fin 1)) ×
      EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1 × Fin 1) ⊕ Fin 1) => z.1 0 w * z.1 0 a))
    continuous_const).inter
    (isOpen_lt (by unfold discrim; fun_prop : Continuous
      (fun z : (Fin 1 → EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1 × Fin 1) ⊕ Fin 1)) ×
      EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1 × Fin 1) ⊕ Fin 1) => discrim (z.1 0 w * z.1 0 a)
        (z.2 w * z.1 0 a + z.1 0 w * z.2 a) (z.2 w * z.2 a - 1)))
      continuous_const)

private theorem miss_zero_nonempty : missZero.Nonempty := by
  exact ⟨(0, 0), by norm_num [missZero]⟩

private theorem miss_one_nonempty : missOne.Nonempty := by
  refine ⟨(fun _ => WithLp.toLp 2
    (fun i : ((Σ _ : Fin 1, Fin 1 × Fin 1) ⊕ Fin 1) =>
      Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) i), 0), ?_⟩
  norm_num [missOne, discrim, w, a]

private theorem miss_zero_disjoint :
    Disjoint missZero {z | (deepLinearAffinePlane 0 z ∩
      deepLinearSolutionSet (L := 1) (m := fun _ => 1) (fun _ => 1)).Nonempty} := by
  rw [Set.disjoint_left]
  intro z hz hx
  obtain ⟨θ, hθ, hs⟩ := hx
  have hzero : θ - z.2 = 0 := by
    simpa [deepLinearAffinePlane] using hθ
  have heq : θ = z.2 := sub_eq_zero.mp hzero
  have hf := scalar_fiber θ hs
  rw [heq] at hf
  exact (ne_of_lt hz) hf

private theorem miss_one_disjoint :
    Disjoint missOne {z | (deepLinearAffinePlane 1 z ∩
      deepLinearSolutionSet (L := 1) (m := fun _ => 1) (fun _ => 1)).Nonempty} := by
  rw [Set.disjoint_left]
  intro z hz hx
  obtain ⟨θ, hθ, hs⟩ := hx
  have hspan : θ - z.2 ∈ Submodule.span ℝ ({z.1 0} : Set (EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1 × Fin 1) ⊕ Fin 1))) := by
    simpa [deepLinearAffinePlane, Set.range_unique] using hθ
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hspan
  have heq : θ = z.2 + t • z.1 0 := Eq.symm (add_eq_of_eq_sub' ht)
  have hf := scalar_fiber θ hs
  rw [heq] at hf
  have hq : (z.1 0 w * z.1 0 a) * (t * t) +
      (z.2 w * z.1 0 a + z.1 0 w * z.2 a) * t + (z.2 w * z.2 a - 1) = 0 := by
    change (z.2 w + t * z.1 0 w) * (z.2 a + t * z.1 0 a) = 1 at hf
    nlinarith [hf]
  exact quadratic_ne_zero_of_discrim_ne_sq
    (fun s h => (not_le_of_gt hz.2) (h ▸ sq_nonneg s)) t hq

private theorem hit_zero_lt_one :
    deepLinearSampleLaw ((Σ _ : Fin 1, Fin 1 × Fin 1) ⊕ Fin 1) 0 {z | (deepLinearAffinePlane 0 z ∩
      deepLinearSolutionSet (L := 1) (m := fun _ => 1) (fun _ => 1)).Nonempty} < 1 := by
  let hGauss : (stdGaussian (EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1 × Fin 1) ⊕ Fin 1))).IsOpenPosMeasure := gaussian_open_support ((Σ _ : Fin 1, Fin 1 × Fin 1) ⊕ Fin 1)
  let : (deepLinearSampleLaw ((Σ _ : Fin 1, Fin 1 × Fin 1) ⊕ Fin 1) 0).IsOpenPosMeasure := by
    unfold deepLinearSampleLaw
    infer_instance
  let : IsProbabilityMeasure (deepLinearSampleLaw ((Σ _ : Fin 1, Fin 1 × Fin 1) ⊕ Fin 1) 0) := by
    unfold deepLinearSampleLaw
    infer_instance
  have hp := miss_zero_open.measure_pos (deepLinearSampleLaw ((Σ _ : Fin 1, Fin 1 × Fin 1) ⊕ Fin 1) 0) miss_zero_nonempty
  have hc := prob_compl_lt_one_sub_of_lt_prob hp miss_zero_open.measurableSet
  simp only [tsub_zero] at hc
  exact lt_of_le_of_lt
    (measure_mono (fun z hz hm => Set.disjoint_left.mp miss_zero_disjoint hm hz)) hc

private theorem hit_one_lt_one :
    deepLinearSampleLaw ((Σ _ : Fin 1, Fin 1 × Fin 1) ⊕ Fin 1) 1 {z | (deepLinearAffinePlane 1 z ∩
      deepLinearSolutionSet (L := 1) (m := fun _ => 1) (fun _ => 1)).Nonempty} < 1 := by
  let hGauss : (stdGaussian (EuclideanSpace ℝ ((Σ _ : Fin 1, Fin 1 × Fin 1) ⊕ Fin 1))).IsOpenPosMeasure := gaussian_open_support ((Σ _ : Fin 1, Fin 1 × Fin 1) ⊕ Fin 1)
  let : (deepLinearSampleLaw ((Σ _ : Fin 1, Fin 1 × Fin 1) ⊕ Fin 1) 1).IsOpenPosMeasure := by
    unfold deepLinearSampleLaw
    infer_instance
  let : IsProbabilityMeasure (deepLinearSampleLaw ((Σ _ : Fin 1, Fin 1 × Fin 1) ⊕ Fin 1) 1) := by
    unfold deepLinearSampleLaw
    infer_instance
  have hp := miss_one_open.measure_pos (deepLinearSampleLaw ((Σ _ : Fin 1, Fin 1 × Fin 1) ⊕ Fin 1) 1) miss_one_nonempty
  have hc := prob_compl_lt_one_sub_of_lt_prob hp miss_one_open.measurableSet
  simp only [tsub_zero] at hc
  exact lt_of_le_of_lt
    (measure_mono (fun z hz hm => Set.disjoint_left.mp miss_one_disjoint hm hz)) hc

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  have hh := h 1 (fun _ => 1) (by decide) (by intros; exact le_refl _) (fun _ => 1)
    (by intro hzero; have := congrFun hzero 0; norm_num at this)
  have hl : (2 : ℕ∞) ≤ deepLinearIntrinsicDimension
      (deepLinearSolutionSet (L := 1) (m := fun _ => 1) (fun _ => 1)) := by
    apply le_sInf
    rintro n ⟨d, hd, rfl, hp⟩
    by_cases htwo : 2 ≤ d
    · exact_mod_cast htwo
    · have hdlt : d < 2 := Nat.lt_of_not_ge htwo
      interval_cases d
      · exact False.elim ((ne_of_lt hit_zero_lt_one) hp)
      · exact False.elim ((ne_of_lt hit_one_lt_one) hp)
  rw [hh] at hl
  norm_num at hl

end
