import Score

namespace BinaryGrid.Six

/-- Two copies pass the necessary scalar tests even with full room used.
This gives no matrices or subspaces. -/
theorem scalarLimit : Test 62 112 2 0 8 255 128 ∧
    128+128 = (256 : ℤ) ∧ (16:ℤ) ∣ 128 ∧ (512:ℤ)-62-62 = 388 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  constructor
  all_goals first | decide +kernel | (intro n hn; interval_cases n <;> decide +kernel)

/-- Without the equality test these two scores would sum to 125. -/
theorem beforeStability : Test 62 106 8 0 31 224 124 ∧ Test 63 113 4 0 16 251 132 := by
  constructor <;> constructor
  all_goals first | decide +kernel | (intro n hn; interval_cases n <;> decide +kernel)

#print axioms scalarLimit
#print axioms beforeStability
end BinaryGrid.Six
