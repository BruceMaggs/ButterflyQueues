module
public import ButterflyQueues.PoissonSourceDecoder
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PoissonPointLawRecovery
abbrev Code := (ℚ × ℚ) → ℝ≥0∞

theorem encode_zero : RealRationalCounts.encode (0 : Measure ℝ) = 0 := by
  funext ab
  rfl

def Valid (code : Code) : Prop := code = 0 ∨ code ∈ Set.range PoissonSourceDecoder.encode

theorem measurableSet_valid : MeasurableSet {code | Valid code} :=
  (measurableSet_singleton (0 : Code)).union PoissonSourceDecoder.embedding.measurableSet_range

/-- Recovery from countably many rational interval counts, with the
genuine empty point measure supplied explicitly for the zero code. -/
def recover (code : Code) : Measure ℝ := by
  classical
  exact if code = 0 then 0 else
    BilateralRenewal.state (PoissonSourceDecoder.embedding.invFun code).val

theorem measurable_recover : Measurable recover := by
  classical
  exact Measurable.ite (measurableSet_singleton (0 : Code)) measurable_const
    (BilateralRenewal.measurable_state.comp
      (measurable_subtypeVal.comp PoissonSourceDecoder.embedding.measurable_invFun))

theorem recover_encode (μ : Measure ℝ) (hValid : Valid (RealRationalCounts.encode μ)) :
    recover (RealRationalCounts.encode μ) = μ := by
  classical
  by_cases hz : RealRationalCounts.encode μ = 0
  · rw [recover, ite_eq_left hz]
    apply OrderedPointRecovery.eq_of_locallyFinite_encode_eq 0 μ
    · intro n; simp
    · rw [encode_zero]
      exact hz.symm
  · rw [recover, ite_eq_right hz]
    exact PoissonSourceDecoder.state_decode (hValid.resolve_left hz)

/-- Every Poisson source, including rate zero, is supported on codes
for which the decoder recovers the actual point measure. -/
theorem source_valid (rate : ℝ≥0) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate, Valid (RealRationalCounts.encode μ) := by
  by_cases hz : rate = 0
  · subst rate
    rw [EquilibriumExponential.sourceLaw, ite_eq_left rfl]
    exact (ae_dirac_iff (measurableSet_valid.preimage RealRationalCounts.measurable_encode)).mpr
      (Or.inl encode_zero)
  · exact (PoissonSourceDecoder.source_encode_mem_range (pos_iff_ne_zero.mpr hz)).mono
      (fun _ h => Or.inr h)

theorem eq_of_codes (P Q : Measure (Measure ℝ))
    (hCodes : P.map RealRationalCounts.encode = Q.map RealRationalCounts.encode)
    (hQ : ∀ᵐ μ ∂Q, Valid (RealRationalCounts.encode μ)) : P = Q := by
  have hm := RealRationalCounts.measurable_encode
  have hCodeQ : ∀ᵐ code ∂Q.map RealRationalCounts.encode, Valid code :=
    (ae_map_iff hm.aemeasurable measurableSet_valid).mpr hQ
  have hCodeP : ∀ᵐ code ∂P.map RealRationalCounts.encode, Valid code := by
    rw [hCodes]; exact hCodeQ
  have hP := (ae_map_iff hm.aemeasurable measurableSet_valid).mp hCodeP
  have hRecover (R : Measure (Measure ℝ))
      (hR : ∀ᵐ μ ∂R, Valid (RealRationalCounts.encode μ)) :
      (R.map RealRationalCounts.encode).map recover = R := by
    rw [Measure.map_map measurable_recover hm]
    calc
      _ = R.map id := Measure.map_congr (hR.mono (fun μ h => recover_encode μ h))
      _ = R := Measure.map_id
  exact (hRecover P hP).symm.trans ((congrArg (fun R => R.map recover) hCodes).trans (hRecover Q hQ))

variable {ι : Type*} [Countable ι]

def encodeFamily (points : ι → Measure ℝ) (i : ι) : Code := RealRationalCounts.encode (points i)
def recoverFamily (codes : ι → Code) (i : ι) : Measure ℝ := recover (codes i)
def ValidFamily (codes : ι → Code) : Prop := ∀ i, Valid (codes i)

theorem measurable_encodeFamily : Measurable (encodeFamily (ι := ι)) :=
  measurable_pi_iff.mpr (fun i => RealRationalCounts.measurable_encode.comp (measurable_pi_apply i))
theorem measurable_recoverFamily : Measurable (recoverFamily (ι := ι)) :=
  measurable_pi_iff.mpr (fun i => measurable_recover.comp (measurable_pi_apply i))
theorem measurableSet_validFamily : MeasurableSet {codes : ι → Code | ValidFamily codes} := by
  simp only [ValidFamily, Set.ofPred_forall]
  exact MeasurableSet.iInter (fun i => measurableSet_valid.preimage (measurable_pi_apply i))

/-- Joint rational-count laws identify the whole joint law of a Poisson
family. The competing law need not be assumed Poisson or locally finite. -/
theorem family_eq_of_codes (P Q : Measure (ι → Measure ℝ))
    (hCodes : P.map encodeFamily = Q.map encodeFamily)
    (hQ : ∀ᵐ μ ∂Q, ValidFamily (encodeFamily μ)) : P = Q := by
  have hm := measurable_encodeFamily (ι := ι)
  have hCodeQ : ∀ᵐ code ∂Q.map encodeFamily, ValidFamily code :=
    (ae_map_iff hm.aemeasurable measurableSet_validFamily).mpr hQ
  have hCodeP : ∀ᵐ code ∂P.map encodeFamily, ValidFamily code := by rw [hCodes]; exact hCodeQ
  have hP := (ae_map_iff hm.aemeasurable measurableSet_validFamily).mp hCodeP
  have hRecover (R : Measure (ι → Measure ℝ))
      (hR : ∀ᵐ μ ∂R, ValidFamily (encodeFamily μ)) :
      (R.map encodeFamily).map recoverFamily = R := by
    rw [Measure.map_map measurable_recoverFamily hm]
    calc
      _ = R.map id := by
        apply Measure.map_congr
        filter_upwards [hR] with μ hμ
        funext i
        exact recover_encode (μ i) (hμ i)
      _ = R := Measure.map_id
  exact (hRecover P hP).symm.trans
    ((congrArg (fun R => R.map recoverFamily) hCodes).trans (hRecover Q hQ))

theorem source_family_valid (rates : ι → ℝ≥0) :
    ∀ᵐ μ ∂Measure.infinitePi (fun i => EquilibriumExponential.sourceLaw (rates i)),
      ValidFamily (encodeFamily μ) := by
  letI : ∀ i, IsProbabilityMeasure (EquilibriumExponential.sourceLaw (rates i)) :=
    fun i => EquilibriumExponential.sourceLaw_probability (rates i)
  rw [show (fun μ => ValidFamily (encodeFamily μ)) = (fun μ => ∀ i, Valid (RealRationalCounts.encode (μ i))) from rfl]
  apply ae_all_iff.mpr
  intro i
  exact (measurePreserving_eval_infinitePi
    (fun i => EquilibriumExponential.sourceLaw (rates i)) i).quasiMeasurePreserving.ae (source_valid (rates i))

theorem family_source_law_eq (P : Measure (ι → Measure ℝ)) (rates : ι → ℝ≥0)
    (hCodes : P.map encodeFamily =
      (Measure.infinitePi (fun i => EquilibriumExponential.sourceLaw (rates i))).map encodeFamily) :
    P = Measure.infinitePi (fun i => EquilibriumExponential.sourceLaw (rates i)) :=
  family_eq_of_codes P _ hCodes (source_family_valid rates)
end ButterflyQueues.PoissonPointLawRecovery
