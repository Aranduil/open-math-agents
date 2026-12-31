import OMAReductions.R_oeis_a077402_R1_H2_R1_H2_R1
import Mathlib

/-
# Ternary reverse-add: a two-step local obstruction

Credit: @retiredrats. The two one-step carry arguments (H1 and H2)
formalize @wzwzwz9394's 2026-12-12 desk note for A077402.
Source: https://oeis.org/A077402

At index i pair the low and high digits and take their sum s(i).
A carry somewhere prevents a first palindrome on the next step.
The extra two-step test uses just two adjacent pair sums: 12, 14,
34 or 44 (each symbol is one sum, not a ternary digit).
Any one of these patterns forces a carry on the FOLLOWING input,
independently of length growth or inward and outward carries.
Thus the remaining condition only concerns inputs avoiding all
four patterns. It does not assert that this avoidance is impossible.
The first 24 inputs are handled by direct kernel computation.
-/

namespace OMA.R_oeis_a077402_R1_H2_R1_H2_R1_H2_R2
open OMA.S_oeis_a077402

/-- Without a leading carry, a symmetric result forces every carry to vanish. -/
def H1 : Prop :=
  ∀ (L : ℕ) (s c d : ℕ → ℕ), c 0 = 0 → c L = 0 →
    (∀ i, c i ≤ 1) → (∀ i < L, s i = s (L-1-i)) →
    (∀ i < L, d i + 3*c (i+1) = s i + c i) →
    (∀ i < L, d i = d (L-1-i)) →
    (∀ i < L, d i ≤ 2) → ∀ i < L, s i ≤ 2

/-- With a leading carry, a symmetric result forces pair sums 0 or 4. -/
def H2 : Prop :=
  ∀ (L : ℕ) (s c d : ℕ → ℕ), c 0 = 0 → c L = 1 → d L = 1 →
    (∀ i, c i ≤ 1) → (∀ i < L, s i ≤ 4) → (∀ i < L, s i = s (L-1-i)) →
    (∀ i < L, d i + 3*c (i+1) = s i + c i) →
    (∀ i < L, d i = d (L-i)) →
    (∀ i < L, d i ≤ 2) → ∀ i < L, s i = 0 ∨ s i = 4

/-- A pair of adjacent mirror sums forces a carry one iteration later. -/
def H3 : Prop :=
  ∀ (L M : ℕ) (s c d : ℕ → ℕ), L ≤ M → M ≤ L+1 →
    (∀ i, c i ≤ 1) → (∀ i < L, s i = s (L-1-i)) →
    (∀ i < L, d i + 3*c (i+1) = s i + c i) → (∀ i < L, d i ≤ 2) →
    (∃ i, i+1 < L ∧
      ((s i = 1 ∧ (s (i+1) = 2 ∨ s (i+1) = 4)) ∨
        ((s i = 3 ∨ s i = 4) ∧ s (i+1) = 4))) →
    ∃ j < M, 3 ≤ d j + d (M-1-j)

/-- Only words avoiding the four local patterns need a fresh witness. -/
def H4 : Prop :=
  ∀ k : ℕ, 23 ≤ k →
    let n := Nat.iterate revAdd3 k 103
    let L := (Nat.digits 3 n).length
    let s := fun i : ℕ => n/3^i%3 + n/3^(L-1-i)%3
    (¬ ∃ i, i+1 < L ∧
      ((s i = 1 ∧ (s (i+1) = 2 ∨ s (i+1) = 4)) ∨
        ((s i = 3 ∨ s i = 4) ∧ s (i+1) = 4))) →
    let y := revAdd3 n
    let M := (Nat.digits 3 y).length
    ∃ j < M, 3 ≤ y/3^j%3 + y/3^(M-1-j)%3

lemma at_digit (x i : ℕ) (hi : i < (Nat.digits 3 x).length) :
    (Nat.digits 3 x)[i] = x / 3^i % 3 := by
  rw [← Nat.getD_digits x i (by decide : 2 ≤ 3),
    List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  rfl

lemma pal_digits (x : ℕ) :
    isPalBase3 x ↔ ∀ i < (Nat.digits 3 x).length,
      x/3^i%3 = x/3^((Nat.digits 3 x).length-1-i)%3 := by
  unfold isPalBase3
  constructor
  · intro eq i lt
    have h := List.getElem?_reverse lt
    rw [eq,List.getElem?_eq_getElem lt,List.getElem?_eq_getElem (by omega),
        at_digit,at_digit] at h
    exact Option.some.inj h
  · intro h
    apply List.ext_getElem List.length_reverse
    intro i hi le
    rw [List.getElem_reverse hi,at_digit,at_digit]
    exact (h i le).symm

lemma rev_digit (x i : ℕ) (lt : i < (Nat.digits 3 x).length) :
    Nat.ofDigits 3 (Nat.digits 3 x).reverse / 3^i % 3 =
      x/3^((Nat.digits 3 x).length-1-i)%3 := by
  have good : ∀ a ∈ (Nat.digits 3 x).reverse, a < 3 :=
    fun _ ha => Nat.digits_lt_base (by decide) (List.mem_reverse.mp ha)
  have hi : i < (Nat.digits 3 x).reverse.length := by simpa
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop i (by decide) _ good,
      List.drop_eq_getElem_cons hi,Nat.ofDigits_cons,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (good _ (List.getElem_mem hi)),List.getElem_reverse hi,at_digit]

lemma column (x i : ℕ) : x/3^i%3 + 3*(x/3^(i+1)) = x/3^i := by
  rw [pow_succ,← Nat.div_div_eq_div_mul,Nat.mod_add_div]

lemma model (x : ℕ) :
    let L := (Nat.digits 3 x).length
    let s := fun i : ℕ => x/3^i%3+x/3^(L-1-i)%3
    let y := revAdd3 x
    let M := (Nat.digits 3 y).length
    let d := fun i : ℕ => y/3^i%3
    ∃ c : ℕ → ℕ, c 0 = 0 ∧ (∀ i, c i ≤ 1) ∧
      (∀ i < L, s i = s (L-1-i)) ∧
      (∀ i < L, d i + 3*c (i+1) = s i + c i) ∧
      ((M = L ∧ c L = 0) ∨ (M = L+1 ∧ c L = 1 ∧ d L = 1)) := by
  intro L s y M d
  let z := Nat.ofDigits 3 (Nat.digits 3 x).reverse
  let c := fun i : ℕ => if 3^i ≤ x%3^i+z%3^i then 1 else 0
  have cd (i : ℕ) : y/3^i = x/3^i+z/3^i+c i := Nat.add_div (by positivity)
  refine ⟨c,by simp [c] <;> omega,fun i => by unfold c;split <;> omega,?_,?_,?_⟩
  · intro i hi
    unfold s
    rw [show L-1-(L-1-i)=i by omega,add_comm]
  · intro i hi
    have a : z/3^i%3 = x/3^(L-1-i)%3 := rev_digit x i hi
    unfold s d
    have u := column x i
    have v := column y i
    have w := column z i
    have p := cd i
    have q := cd (i+1)
    omega
  · have xlt : x < 3^L := Nat.lt_base_pow_length_digits (by decide)
    have zlt : z < 3^L := by
      have h := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 3)
        (show ∀ a ∈ (Nat.digits 3 x).reverse, a < 3 from
          fun _ ha => Nat.digits_lt_base (by decide) (List.mem_reverse.mp ha))
      rw [List.length_reverse] at h
      exact h
    have le : L ≤ M := (Nat.digits_length_le_iff (by decide : 1 < 3) x).mpr
      (lt_of_le_of_lt (show x ≤ y from Nat.le_add_right _ _)
        (Nat.lt_base_pow_length_digits (by decide)))
    have he := cd L
    rw [Nat.div_eq_of_lt xlt,Nat.div_eq_of_lt zlt,zero_add,zero_add] at he
    have eq : y = x+z := rfl
    by_cases h : y < 3^L
    · have v : M ≤ L := (Nat.digits_length_le_iff (by decide : 1 < 3) y).mpr h
      exact .inl ⟨le_antisymm v le,he.symm.trans (Nat.div_eq_of_lt h)⟩
    · have mt : L < M := Nat.lt_of_not_le (fun v =>
        h ((Nat.digits_length_le_iff (by decide : 1 < 3) y).mp v))
      have m1 : M ≤ L+1 := (Nat.digits_length_le_iff (by decide : 1 < 3) y).mpr
        (by rw [pow_succ];omega)
      have yt : y/3^L=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      refine .inr ⟨by omega,he.symm.trans yt,?_⟩
      unfold d
      rw [yt]

lemma exclude (same : H1) (extra : H2) (x : ℕ) (notpal : ¬ isPalBase3 x)
    (hit : ∃ i < (Nat.digits 3 x).length, 3 ≤ x/3^i%3+x/3^((Nat.digits 3 x).length-1-i)%3) :
    ¬ isPalBase3 (revAdd3 x) := by
  intro next
  let L := (Nat.digits 3 x).length
  let s := fun i : ℕ => x/3^i%3+x/3^(L-1-i)%3
  let y := revAdd3 x
  let d := fun i : ℕ => y/3^i%3
  obtain ⟨c,zero,bit,mirror,recu,cases⟩ := model x
  have cap (i : ℕ) (_ : i < L) : s i ≤ 4 := by unfold s;omega
  have bound (i : ℕ) (_ : i < L) : d i ≤ 2 := by unfold d;omega
  have hp := (pal_digits y).mp next
  rcases cases with ⟨eq,off⟩|⟨eq,on_,top⟩
  · change (Nat.digits 3 y).length = L at eq
    rw [eq] at hp
    obtain ⟨i,lt,big⟩ := hit
    exact (Nat.not_lt_of_le (same L s c d zero off bit mirror recu hp bound i lt)) big
  · change (Nat.digits 3 y).length = L + 1 at eq
    rw [eq,Nat.add_sub_cancel] at hp
    apply notpal
    apply (pal_digits x).mpr
    intro i lt
    have v := extra L s c d zero on_ top bit cap mirror recu (fun j hj => hp j (by omega)) bound i lt
    unfold s L at v
    omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
lemma initial :
    ∀ k : Fin 24,
      let n := Nat.iterate revAdd3 k.val 103
      let L := (Nat.digits 3 n).length
      let i := [2,0,1,0,3,1,0,4,2,0,2,4,0,2,0,1,0,2,1,0,5,2,0,2].getD k.val 0
      i < L ∧ 3 ≤ n/3^i%3+n/3^(L-1-i)%3 := by
  decide +kernel

lemma always (localTest : H3) (rest : H4) (k : ℕ) :
    let n := Nat.iterate revAdd3 k 103
    let L := (Nat.digits 3 n).length
    ∃ i < L, 3 ≤ n/3^i%3+n/3^(L-1-i)%3 := by
  by_cases small : k < 24
  · exact ⟨_,initial ⟨k,small⟩⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  let x := Nat.iterate revAdd3 j 103
  let L := (Nat.digits 3 x).length
  let s := fun i : ℕ => x/3^i%3+x/3^(L-1-i)%3
  let y := revAdd3 x
  let M := (Nat.digits 3 y).length
  let d := fun i : ℕ => y/3^i%3
  change ∃ i < (Nat.digits 3 (revAdd3^[j+1] 103)).length,
    3 ≤ (revAdd3^[j+1] 103)/3^i%3+
      (revAdd3^[j+1] 103)/3^((Nat.digits 3 (revAdd3^[j+1] 103)).length-1-i)%3
  rw [Function.iterate_succ_apply']
  by_cases h : ∃ i, i+1 < L ∧
      ((s i = 1 ∧ (s (i+1) = 2 ∨ s (i+1) = 4)) ∨
        ((s i = 3 ∨ s i = 4) ∧ s (i+1) = 4))
  · obtain ⟨c,_,bit,mirror,recu,cases⟩ := model x
    have len : M = L ∨ M = L+1 := cases.imp And.left And.left
    exact localTest L M s c d (by omega) (by omega) bit mirror recu
      (fun _ _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 3))) h
  · exact rest j (by omega) h

lemma noHit (same : H1) (extra : H2) (test : H3) (rest : H4) (k : ℕ) :
    ¬ isPalBase3 (revAdd3^[k] 103) := by
  induction k with
  | zero =>
    change (Nat.digits 3 103).reverse ≠ Nat.digits 3 103
    decide +kernel
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact exclude same extra _ ih (always test rest k)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a077402_R1_H2_R1_H2_R1.H2 := by
  intro a b c d k _ _
  exact noHit a b c d k

end OMA.R_oeis_a077402_R1_H2_R1_H2_R1_H2_R2
