import OMAReductions.R_oeis_a269304_R1
import Mathlib.Tactic

-- Credit: @teamwong111
namespace OMA.R_oeis_a269304_R1_H2_R1
open OMA.S_oeis_a269304

/-- A first representative in the class 1 modulo 6 can attach to any orbit
from the class 3 modulo 6. Direct attachments are removed from the hypothesis. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n % 6 = 1 → step n % 6 ≠ 3 →
    (∀ m : ℕ, 7 ≤ m → m < n → m % 6 = 1 → step m ≠ step n) →
    (∀ b : ℕ, 9 ≤ b → b % 6 = 3 → step b ≠ step n) →
    ∃ b : ℕ, 9 ≤ b ∧ b % 6 = 3 ∧ ∃ i j : ℕ, (step^[i]) n = (step^[j]) b

/-- A first representative among the odd multiples of three above 9
can join the orbit of a smaller odd multiple of three at least 9. -/
def H2 : Prop :=
  ∀ b : ℕ, 9 < b → b % 6 = 3 →
    (∀ a : ℕ, 9 ≤ a → a < b → a % 6 = 3 → step a ≠ step b) →
    ∃ a : ℕ, 9 ≤ a ∧ a < b ∧ a % 6 = 3 ∧ ∃ i j : ℕ, (step^[i]) b = (step^[j]) a

lemma join_trans {x y z : ℕ}
    (hxy : ∃ i j : ℕ, (step^[i]) x = (step^[j]) y)
    (hyz : ∃ i j : ℕ, (step^[i]) y = (step^[j]) z) :
    ∃ i j : ℕ, (step^[i]) x = (step^[j]) z := by
  obtain ⟨i,j,h⟩ := hxy
  obtain ⟨u,v,g⟩ := hyz
  refine ⟨u+i,j+v,?_⟩
  calc
    _ = (step^[u]) ((step^[j]) y) := by rw [Function.iterate_add_apply,h]
    _ = (step^[j]) ((step^[u]) y) := Function.Commute.iterate_iterate_self step _ _ _
    _ = _ := by rw [g,Function.iterate_add_apply]

lemma multiples_join_nine (descend : H2) (b : ℕ) (hb : 9 ≤ b) (hr : b % 6 = 3) :
    ∃ i j : ℕ, (step^[i]) b = (step^[j]) 9 := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases base : b = 9
    · exact ⟨0,0,base⟩
    by_cases least : ∀ a : ℕ, 9 ≤ a → a < b → a % 6 = 3 → step a ≠ step b
    · obtain ⟨a,ha,hab,har,hjoin⟩ := descend b (by omega) hr least
      exact join_trans hjoin (ih a hab ha har)
    · push Not at least
      obtain ⟨a,ha,hab,har,he⟩ := least
      exact join_trans ⟨1,1,he.symm⟩ (ih a hab ha har)

lemma ones_attach (attach : H1) (n : ℕ) (hn : 7 ≤ n) (hr : n % 6 = 1) :
    ∃ b : ℕ, 9 ≤ b ∧ b % 6 = 3 ∧ ∃ i j : ℕ, (step^[i]) n = (step^[j]) b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases direct : step n % 6 = 3
    · have grow : n < step n := Nat.lt_succ_of_le (Nat.le_add_right _ _)
      exact ⟨step n,by omega,direct,1,0,rfl⟩
    by_cases least : ∀ m : ℕ, 7 ≤ m → m < n → m % 6 = 1 → step m ≠ step n
    · by_cases sibling : ∀ b : ℕ, 9 ≤ b → b % 6 = 3 → step b ≠ step n
      · exact attach n hn hr direct least sibling
      · push Not at sibling
        obtain ⟨b,hb,hbr,he⟩ := sibling
        exact ⟨b,hb,hbr,1,1,he.symm⟩
    · push Not at least
      obtain ⟨m,hm,hmn,hmr,he⟩ := least
      obtain ⟨b,hb,hbr,hjoin⟩ := ih m hmn hm hmr
      exact ⟨b,hb,hbr,join_trans ⟨1,1,he.symm⟩ hjoin⟩

theorem main : H1 → H2 → OMA.R_oeis_a269304_R1.H2 := by
  intro attach descend n hn hgt _
  obtain ⟨hmin,hr⟩ := hn
  have h9 : ∃ i j : ℕ, (step^[i]) n = (step^[j]) 9 := by
    rcases hr with hr | hr
    · obtain ⟨b,hb,hbr,hjoin⟩ := ones_attach attach n hmin hr
      exact join_trans hjoin (multiples_join_nine descend b hb hbr)
    · exact multiples_join_nine descend n (by omega) hr
  exact ⟨7,hgt,⟨by decide,Or.inl (by decide)⟩,
    join_trans h9 ⟨0,1,by decide +kernel⟩⟩

end OMA.R_oeis_a269304_R1_H2_R1
