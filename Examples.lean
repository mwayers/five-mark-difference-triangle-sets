import MixedFive

/- The two additional finite examples in Table 3. The first mark is implicit. -/
namespace MixedFive
set_option maxRecDepth 16000
set_option maxHeartbeats 24000000

def f12 : List Row := [
  ⟨6, 52, 89, 118⟩,
  ⟨9, 69, 90, 117⟩,
  ⟨7, 39, 80, 104⟩,
  ⟨13, 58, 91, 113⟩,
  ⟨5, 36, 79, 99⟩,
  ⟨15, 64, 102, 120⟩,
  ⟨11, 61, 86, 103⟩,
  ⟨2, 30, 84, 98⟩,
  ⟨12, 35, 88, 107⟩,
  ⟨1, 71, 111, 115⟩,
  ⟨3, 62, 109, 119⟩,
  ⟨8, 34, 85, 101⟩]

theorem finite12 :
    f12.length = 12 ∧ Valid f12 120 ∧ total f12 = 1314 ∧
    ∀ (R : List Row) (D : Nat), R.length = 12 → Valid R D →
      120 ≤ D ∧ 1314 ≤ total R := by
  refine ⟨rfl, ⟨?_, ?_⟩, rfl, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro R D len v
    have h := lower v
    rw [len] at h
    omega

#print axioms finite12

def f20 : List Row := [
  ⟨24, 76, 146, 192⟩,
  ⟨23, 90, 152, 195⟩,
  ⟨4, 100, 147, 187⟩,
  ⟨19, 68, 142, 180⟩,
  ⟨28, 84, 159, 198⟩,
  ⟨13, 98, 148, 184⟩,
  ⟨8, 65, 144, 175⟩,
  ⟨21, 115, 149, 178⟩,
  ⟨1, 92, 134, 156⟩,
  ⟨9, 111, 169, 199⟩,
  ⟨32, 93, 164, 197⟩,
  ⟨18, 59, 139, 176⟩,
  ⟨2, 101, 179, 196⟩,
  ⟨3, 72, 185, 191⟩,
  ⟨5, 53, 130, 150⟩,
  ⟨14, 103, 138, 154⟩,
  ⟨15, 60, 141, 166⟩,
  ⟨7, 73, 181, 193⟩,
  ⟨10, 54, 137, 163⟩,
  ⟨11, 118, 173, 200⟩]

theorem finite20 :
    f20.length = 20 ∧ Valid f20 200 ∧ total f20 = 3630 ∧
    ∀ (R : List Row) (D : Nat), R.length = 20 → Valid R D →
      200 ≤ D ∧ 3630 ≤ total R := by
  refine ⟨rfl, ⟨?_, ?_⟩, rfl, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro R D len v
    have h := lower v
    rw [len] at h
    omega

#print axioms finite20

end MixedFive
