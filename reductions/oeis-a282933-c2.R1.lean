import OMAStatements.S_oeis_a282933_c2
import Mathlib

-- Reduction oeis-a282933-c2.R1 of A282933, conjecture (i).
-- Credit: @thatoneguy006
-- Thanks to @mattdax for the scaling observation and @isaiahadams7 for the elementary cases.

namespace OMA.R_oeis_a282933_c2_R1

open OMA.S_oeis_a282933_c2

/-- Supplement an elementary representation by a different point on a parametrized ray. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ 16 ∣ n → ¬ Listed n →
    (¬ ∃ x a b : ℕ, 0 < a ∧ a < b ∧ n = x^4 + a^2 + b^2) →
    ∀ x y z w : ℕ, 0 < w → n = x^4 + y^2 + z^2 + w^2 → (y = 0 ∨ y = z) →
    ∃ i j k l : ℕ, 0 < l ∧ n = i^4 + j^2 + k^2 + l^2 ∧ (i,j,k,l) ≠ (x,y,z,w) ∧
      ∃ p q t : ℤ, 14 * (j : ℤ) = t * (p * (3*q - p)) ∧
        14 * (k : ℤ) = t * (2*q^2 - p^2)

/-- In the absence of elementary representations, find a point avoiding one excluded tuple. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ 16 ∣ n → ¬ Listed n →
    (¬ ∃ x y z w : ℕ, 0 < w ∧ n = x^4 + y^2 + z^2 + w^2 ∧ (y = 0 ∨ y = z)) →
    ∀ v : ℕ × ℕ × ℕ × ℕ,
    ∃ i j k l : ℕ, 0 < l ∧ n = i^4 + j^2 + k^2 + l^2 ∧ (i,j,k,l) ≠ v ∧
      ∃ p q t : ℤ, 14 * (j : ℤ) = t * (p * (3*q - p)) ∧
        14 * (k : ℤ) = t * (2*q^2 - p^2)

lemma ray (y z : ℕ) (p q t : ℤ) (hy : 14 * (y : ℤ) = t * (p * (3*q - p)))
    (hz : 14 * (z : ℤ) = t * (2*q^2 - p^2)) :
    IsSquare (8 * y ^ 2 - 8 * y * z + 9 * z ^ 2 : ℤ) := by
  refine ⟨8 * (y : ℤ) + 3 * (z : ℤ) + t * (p^2 - 2*p*q), ?_⟩
  apply mul_left_cancel₀ (show (196 : ℤ) ≠ 0 by norm_num)
  calc
    _ = 8 * (14 * (y : ℤ))^2 - 8 * (14 * (y : ℤ)) * (14 * (z : ℤ)) +
        9 * (14 * (z : ℤ))^2 := by ring
    _ = (8 * (14 * (y : ℤ)) + 3 * (14 * (z : ℤ)) + 14 * t * (p^2 - 2*p*q))^2 := by
      rw [hy, hz]
      ring
    _ = _ := by ring

lemma elementary (n x y z w : ℕ) (hw : 0 < w) (hn : n = x^4 + y^2 + z^2 + w^2)
    (h : y = 0 ∨ y = z) : Represents n (x,y,z,w) := by
  refine ⟨hw, hn, 3 * (z : ℤ), ?_⟩
  rcases h with h | h
  · simp [h] <;> ring
  · rw [h]
    ring

lemma table (m : ℕ) (hm : m ∈ ({1, 8, 15, 23, 39, 47, 71, 93, 239, 287, 311, 319, 383,
    391, 591, 632, 1663, 2639, 5591, 6236} : Finset ℕ)) : ∃ v, Represents m v := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0, 0, 0, 1), by decide, by decide, (0 : ℤ), by decide⟩
  · exact ⟨(0, 0, 2, 2), by decide, by decide, (6 : ℤ), by decide⟩
  · exact ⟨(1, 2, 1, 3), by decide, by decide, (5 : ℤ), by decide⟩
  · exact ⟨(1, 3, 3, 2), by decide, by decide, (9 : ℤ), by decide⟩
  · exact ⟨(1, 1, 1, 6), by decide, by decide, (3 : ℤ), by decide⟩
  · exact ⟨(1, 6, 3, 1), by decide, by decide, (15 : ℤ), by decide⟩
  · exact ⟨(1, 6, 3, 5), by decide, by decide, (15 : ℤ), by decide⟩
  · exact ⟨(3, 2, 2, 2), by decide, by decide, (6 : ℤ), by decide⟩
  · exact ⟨(1, 15, 3, 2), by decide, by decide, (39 : ℤ), by decide⟩
  · exact ⟨(3, 10, 5, 9), by decide, by decide, (25 : ℤ), by decide⟩
  · exact ⟨(3, 2, 1, 15), by decide, by decide, (5 : ℤ), by decide⟩
  · exact ⟨(3, 15, 3, 2), by decide, by decide, (39 : ℤ), by decide⟩
  · exact ⟨(1, 18, 7, 3), by decide, by decide, (45 : ℤ), by decide⟩
  · exact ⟨(1, 10, 1, 17), by decide, by decide, (27 : ℤ), by decide⟩
  · exact ⟨(3, 5, 1, 22), by decide, by decide, (13 : ℤ), by decide⟩
  · exact ⟨(4, 12, 6, 14), by decide, by decide, (30 : ℤ), by decide⟩
  · exact ⟨(3, 27, 23, 18), by decide, by decide, (75 : ℤ), by decide⟩
  · exact ⟨(7, 15, 3, 2), by decide, by decide, (39 : ℤ), by decide⟩
  · exact ⟨(5, 6, 21, 67), by decide, by decide, (57 : ℤ), by decide⟩
  · exact ⟨(1, 45, 31, 57), by decide, by decide, (117 : ℤ), by decide⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282933_c2.main := by
  intro supplement avoid
  let scale (v : ℕ × ℕ × ℕ × ℕ) := (2*v.1, 4*v.2.1, 4*v.2.2.1, 4*v.2.2.2)
  have injective : Function.Injective scale := by
    rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ eqn
    simp only [scale, Prod.mk.injEq] at eqn ⊢
    omega
  have liftRep : ∀ m v, Represents m v → Represents (16*m) (scale v) := by
    rintro m ⟨x,y,z,w⟩ ⟨hw, hn, s, hs⟩
    change Represents (16*m) (2*x,4*y,4*z,4*w)
    refine ⟨by omega, by rw [hn]; ring, 4*s, ?_⟩
    push_cast
    linear_combination 16 * hs
  intro n pos
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases div : 16 ∣ n
    · obtain ⟨m,rfl⟩ := div
      obtain ⟨⟨v,hv⟩, classify⟩ := ih m (by omega) (by omega)
      refine ⟨⟨scale v, liftRep m v hv⟩, ?_⟩
      rintro ⟨u, _, hu⟩
      have unique : ∃! w, Represents m w := by
        refine ⟨v, hv, fun w hw => injective ?_⟩
        exact (hu _ (liftRep m w hw)).trans (hu _ (liftRep m v hv)).symm
      obtain ⟨k,a,ha,hm⟩ := classify unique
      exact ⟨k+1, a, ha, by rw [hm, pow_succ', mul_assoc]⟩
    by_cases listed : Listed n
    · refine ⟨?_, fun _ => listed⟩
      obtain ⟨k,m,hm,hn⟩ := listed
      cases k with
      | zero =>
        rw [hn, pow_zero, one_mul]
        exact table m hm
      | succ k =>
        exact (div ⟨16^k*m, by rw [hn, pow_succ', mul_assoc]⟩).elim
    suffices two : ∃ u v, Represents n u ∧ Represents n v ∧ u ≠ v by
      obtain ⟨u,v,hu,hv,diff⟩ := two
      refine ⟨⟨u,hu⟩, ?_⟩
      rintro ⟨w, _, unique⟩
      exact (diff ((unique u hu).trans (unique v hv).symm)).elim
    by_cases pair : ∃ x a b : ℕ, 0 < a ∧ a < b ∧ n = x^4 + a^2 + b^2
    · obtain ⟨x,a,b,pa,ab,hn⟩ := pair
      refine ⟨(x,0,a,b), (x,0,b,a), ?_, ?_, ?_⟩
      · exact elementary n x 0 a b (by omega) (by simpa using hn) (.inl rfl)
      · exact elementary n x 0 b a pa (by rw [hn]; ring) (.inl rfl)
      · intro eqn
        have : a = b := congrArg (fun v : ℕ × ℕ × ℕ × ℕ => v.2.2.1) eqn
        omega
    by_cases first : ∃ x y z w : ℕ, 0 < w ∧ n = x^4 + y^2 + z^2 + w^2 ∧ (y = 0 ∨ y = z)
    · obtain ⟨x,y,z,w,hw,hn,el⟩ := first
      obtain ⟨i,j,k,l,hl,he,diff,p,q,t,hy,hz⟩ :=
        supplement n pos div listed pair x y z w hw hn el
      exact ⟨(i,j,k,l), (x,y,z,w), ⟨hl,he,ray j k p q t hy hz⟩,
        elementary n x y z w hw hn el, diff⟩
    · obtain ⟨x,y,z,w,hw,hn,_,p,q,t,hy,hz⟩ := avoid n pos div listed first (0,0,0,0)
      obtain ⟨i,j,k,l,hl,he,diff,r,s,u,hj,hk⟩ := avoid n pos div listed first (x,y,z,w)
      exact ⟨(i,j,k,l), (x,y,z,w), ⟨hl,he,ray j k r s u hj hk⟩,
        ⟨hw,hn,ray y z p q t hy hz⟩, diff⟩

end OMA.R_oeis_a282933_c2_R1
