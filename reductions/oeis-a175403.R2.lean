import OMAStatements.S_oeis_a175403

/-
# A175403 via consecutive restricted digit products

Credit: @retiredrats
Source: https://oeis.org/A175403
The fold and one-step bound follow @perturbedmuffin's reduction R1.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a175403.R1.lean

It suffices to control two successive digit products on a thin set of
exponents. A tail product divisible by 2500 forces termination in at most
two steps. Bounded products feed into a finite set of states, even if a
state never terminates. Outside these cases the exponent runs over the
union of two strips of the 7-smooth numbers. In the box of exponents of
2,3,5,7 from 0 through h this uses at most 6*(h+1)^3 tuples.

H3 is only an eventual bound. It allows isolated zero-free powers and
does not require a zero digit in any specified power.
-/

namespace OMA.R_oeis_a175403_R2
open OMA.S_oeis_a175403

/-- A common modulus for all the relevant initial digits. -/
def H1 : Prop :=
  ∀ b e : ℕ, 2 ≤ b → b ≤ 9 → 0 < e → 2500 ∣ e → step (b^e) = 1

/-- Exponents outside the terminating family. -/
def H2 : Prop :=
  ∀ L : List ℕ, (∀ d ∈ L, d ≤ 9) → ¬ 2500 ∣ L.prod →
    ∃ i j k l : ℕ, L.prod = 2^i*3^j*5^k*7^l ∧ (i < 2 ∨ k < 4)

/-- Can both successive products stay large and outside the common modulus? -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ b i j k l : ℕ, 2 ≤ b → b ≤ 9 → (i < 2 ∨ k < 4) →
    let e := 2^i*3^j*5^k*7^l
    let u := (Nat.digits 10 (b^e)).reverse.tail.prod
    let v := (Nat.digits 10 (step (b^e))).reverse.tail.prod
    B < e → (u ≤ B ∨ 2500 ∣ u) ∨ (v ≤ B ∨ 2500 ∣ v)

lemma fold (L : List ℕ) (d : ℕ) :
    L.foldl (fun x y => x^y) d = d^L.prod := by
  induction L generalizing d with
  | nil => simp
  | cons a as ih => simp [List.foldl,ih,pow_mul]

lemma power (n : ℕ) :
    ∃ b : ℕ, b ≤ 9 ∧ step n = b^((Nat.digits 10 n).reverse.tail.prod) := by
  unfold step
  cases h : (Nat.digits 10 n).reverse with
  | nil => exact ⟨0,by decide,by simp [foldPow]⟩
  | cons b L =>
    have hb : b ∈ Nat.digits 10 n := List.mem_reverse.mp (by rw [h];simp)
    exact ⟨b,Nat.le_of_lt_succ (Nat.digits_lt_base (by decide) hb),fold L b⟩

lemma move {m C : ℕ} (h : ∀ r, Needs (step m) r → r ≤ C) :
    ∀ n, Needs m n → n ≤ C+1 := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    apply Nat.succ_le_succ
    refine h n ⟨?_,fun j hj => ?_⟩
    · simpa only [Function.iterate_succ_apply] using hn.1
    · simpa only [Function.iterate_succ_apply] using hn.2 (j+1) (Nat.succ_lt_succ hj)

lemma one_state (m : ℕ) : ∃ C : ℕ, ∀ n, Needs m n → n ≤ C := by
  by_cases h : ∃ C, Needs m C
  · obtain ⟨C,hC⟩ := h
    exact ⟨C, fun n hn => le_of_not_gt fun lt => Nat.not_le_of_lt hC.1 (hn.2 C lt)⟩
  · exact ⟨0, fun n hn => False.elim (h ⟨n,hn⟩)⟩

lemma finite_states (M : ℕ) : ∃ C : ℕ, ∀ m, m ≤ M → ∀ n, Needs m n → n ≤ C := by
  induction M with
  | zero =>
    obtain ⟨c,hc⟩ := one_state 0
    exact ⟨c,fun m hm => by rw [show m = 0 by omega]; exact hc⟩
  | succ M ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨d,hd⟩ := one_state (M+1)
    refine ⟨max c d,fun m hm n hn => ?_⟩
    rcases Nat.lt_or_eq_of_le hm with lt|eq
    · exact le_max_of_le_left (hc m (by omega) n hn)
    · subst m;exact le_max_of_le_right (hd n hn)

theorem good (finish : H1) {B C : ℕ}
    (hC : ∀ m, m ≤ 9^B → ∀ n, Needs m n → n ≤ C) (m : ℕ)
    (ok : (Nat.digits 10 m).reverse.tail.prod ≤ B ∨
      2500 ∣ (Nat.digits 10 m).reverse.tail.prod) :
    ∀ n, Needs m n → n ≤ C+2 := by
  obtain ⟨b,hb,eq⟩ := power m
  apply move
  rw [eq]
  have le : 1 ≤ 9^B := Nat.one_le_pow _ _ (by decide)
  by_cases low : (Nat.digits 10 m).reverse.tail.prod ≤ B
  · have bound := (Nat.pow_le_pow_left hb ((Nat.digits 10 m).reverse.tail.prod)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 9) low)
    exact fun n hn => Nat.le_succ_of_le (hC _ bound _ hn)
  by_cases small : b ≤ 1
  · have bound := Nat.pow_le_pow_left small ((Nat.digits 10 m).reverse.tail.prod)
    rw [one_pow] at bound
    exact fun n hn => Nat.le_succ_of_le (hC _ (bound.trans le) _ hn)
  apply move
  rw [finish b _ (by omega) hb (by omega) (ok.resolve_left low)]
  exact hC _ le

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a175403.main := by
  rintro finish classify ⟨B,tail⟩
  obtain ⟨C,hC⟩ := finite_states (9^B)
  apply (Set.finite_Iic (C+4)).subset
  rintro n ⟨m,hn⟩
  change n ≤ C+4
  let L := (Nat.digits 10 m).reverse.tail
  by_cases ok : L.prod ≤ B ∨ 2500 ∣ L.prod
  · have p := good finish hC m ok n hn
    omega
  have hL : ∀ d ∈ L, d ≤ 9 := by
    intro d hd
    have hd' : d ∈ Nat.digits 10 m := List.mem_reverse.mp (List.mem_of_mem_tail hd)
    exact Nat.le_of_lt_succ (Nat.digits_lt_base (by decide) hd')
  obtain ⟨i,j,k,l,eq,strip⟩ := classify L hL (fun d => ok (Or.inr d))
  obtain ⟨b,hb,step_eq⟩ := power m
  change step m = b^L.prod at step_eq
  refine move (m := m) (C := C+3) ?_ n hn
  rw [step_eq]
  by_cases small : b ≤ 1
  · have bound := Nat.pow_le_pow_left small L.prod
    rw [one_pow] at bound
    have le : 1 ≤ 9^B := Nat.one_le_pow _ _ (by decide)
    intro r hr
    have h := hC _ (bound.trans le) _ hr
    omega
  have big : B < L.prod := Nat.lt_of_not_ge fun h => ok (Or.inl h)
  rw [eq] at big ⊢
  rcases tail b i j k l (by omega) hb strip big with h|h
  · exact fun r hr => Nat.le_succ_of_le (good finish hC _ h r hr)
  · exact move (good finish hC _ h)

end OMA.R_oeis_a175403_R2
