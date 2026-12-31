import OMAReductions.R_oeis_a398403_R1_H2_R1_H2_R1

-- Credit: @vavo

-- The witness r = 376759 comes from @yidakra's proof of
-- oeis-a398403.R1.H2.R1.H1. Here all five primes use Lucas certificates.
namespace Chain398403

-- For larger entries a single gcd excludes all possible small divisors.
private def primeCheck (n : ℕ) : Bool :=
  if n ≤ 100 then decide n.Prime
  else Nat.blt n (101 ^ 2) && Nat.beq (n.gcd (Nat.factorial 100)) 1

private theorem primeSound (n : ℕ) (h : primeCheck n = true) : n.Prime := by
  unfold primeCheck at h
  split at h
  · exact of_decide_eq_true h
  · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro d hd hs dvd
    have ds := Nat.le_sqrt.mp hs
    have small : d ≤ 100 := by
      by_contra! hbig
      have := Nat.mul_self_le_mul_self (show 101 ≤ d by omega)
      omega
    have hdiv := Nat.dvd_gcd dvd (Nat.dvd_factorial (by omega) small)
    rw [h.2, Nat.dvd_one] at hdiv
    omega

private def residue (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % p
  | j + 1, a, e => (residue p j (a ^ 16 % p) (e / 16) * a ^ (e % 16)) % p

private lemma residue_eq (p : ℕ) : ∀ j a e : ℕ, e < 16 ^ j → residue p j a e = a ^ e % p
  | 0, a, e, h => by simp [residue, show e = 0 by simpa using h]
  | j + 1, a, e, h => by
    rw [residue, residue_eq p j _ _ (by rw [pow_succ] at h; omega),
      ← Nat.pow_mod, Nat.mod_mul_mod, ← pow_mul, ← pow_add, Nat.div_add_mod]

private lemma factor {q : ℕ} (hq : q.Prime) (xs : List ℕ)
    (h : q ∣ xs.prod) (hs : ∀ x ∈ xs, Nat.Prime x) : q ∈ xs := by
  induction xs with
  | nil => simp [Nat.Prime.ne_one hq] at h
  | cons x xs ih =>
    rw [List.prod_cons, hq.dvd_mul] at h
    rcases h with h | h
    · exact List.mem_cons.mpr (.inl (((Nat.dvd_prime (hs x (by simp))).mp h).resolve_left hq.ne_one))
    · exact List.mem_cons.mpr (.inr (ih h (fun y hy => hs y (by simp [hy]))))

private theorem certify (p a : ℕ) (xs : List ℕ) (hp : 1 < p) (hb : p < 16 ^ 18)
    (hx : p - 1 = xs.prod) (ha : residue p 18 a (p - 1) = 1)
    (hc : xs.all (fun q => primeCheck q && !(Nat.beq (residue p 18 a ((p - 1) / q)) 1)) = true) :
    p.Prime := by
  have tests (x : ℕ) (h : x ∈ xs) : x.Prime ∧ residue p 18 a ((p - 1) / x) ≠ 1 := by
    have hx' := List.all_eq_true.mp hc x h
    simp only [Bool.and_eq_true] at hx'
    exact ⟨primeSound x hx'.1, fun e => by simpa [e] using hx'.2⟩
  apply lucas_primality p (a : ZMod p)
  · rw [residue_eq _ _ _ _ (by omega)] at ha
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, ha, Nat.cast_one]
  · intro q hq hd he
    rw [hx] at hd
    have h := (tests q (factor hq xs hd (fun x h => (tests x h).1))).2
    rw [residue_eq _ _ _ _ (by have := Nat.div_le_self (p-1) q; omega)] at h
    rw [← Nat.cast_pow] at he
    have : NeZero p := ⟨by omega⟩
    apply h
    simpa only [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp] using
      congrArg ZMod.val he

end Chain398403

open Chain398403 in
set_option maxRecDepth 8000 in
theorem OMA.solution : OMA.R_oeis_a398403_R1_H2_R1_H2_R1.H1 := by
  intro bound _ hi
  refine ⟨376759, 47315781361, 746261055267318337441, 70973672041, 1119391582900977506161,
    by omega, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide⟩
  · apply certify 376759 3 [2, 3, 3, 3, 6977] <;> decide +kernel
  · apply certify 47315781361 11 [2, 2, 2, 2, 3, 3, 5, 6977, 9419] <;> decide +kernel
  · apply certify 746261055267318337441 11 [2, 2, 2, 2, 2, 3, 5, 269, 6977, 8863, 9419, 9923] <;> decide +kernel
  · apply certify 70973672041 7 [2, 2, 2, 3, 3, 3, 5, 6977, 9419] <;> decide +kernel
  · apply certify 1119391582900977506161 11 [2, 2, 2, 2, 3, 3, 5, 269, 6977, 8863, 9419, 9923] <;> decide +kernel
