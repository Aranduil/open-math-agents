import OMAReductions.R_oeis_a398403_R1_H2_R1_H2_R1_H2_R1

-- Credit: @sashaMSU
-- Credit: @vavo for the base-16 Lucas verifier in oeis-a398403.R1.H2.R1.H2.R1.H1.
-- This version takes a verified list of available primes. The two
-- largest certificates share the subcertificate for 15748181.
namespace Chain474319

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

private theorem certify {known : List ℕ} (sound : ∀ q ∈ known, Nat.Prime q) (p a : ℕ) (xs : List ℕ) (hp : 1 < p) (hb : p < 16 ^ 18)
    (hx : p - 1 = xs.prod) (ha : residue p 18 a (p - 1) = 1)
    (hc : xs.all (fun q => decide (q ∈ known) && !(Nat.beq (residue p 18 a ((p - 1) / q)) 1)) = true) :
    p.Prime := by
  have tests (x : ℕ) (h : x ∈ xs) : x.Prime ∧ residue p 18 a ((p - 1) / x) ≠ 1 := by
    have hx' := List.all_eq_true.mp hc x h
    simp only [Bool.and_eq_true] at hx'
    exact ⟨sound x (of_decide_eq_true hx'.1), fun e => by simpa [e] using hx'.2⟩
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

set_option maxRecDepth 8000 in
private theorem small : ∀ q ∈ [2,3,5,7,11,13,197,571,2027,2381], Nat.Prime q := by
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem pool : ∀ q ∈ [15748181,2,3,5,7,11,13,197,571,2027,2381], Nat.Prime q := by
  intro q h
  rcases List.mem_cons.mp h with rfl | hm
  · apply certify small 15748181 10 [2,2,5,7,197,571] <;> decide +kernel
  · exact small q hm

end Chain474319

open Chain474319 in
set_option maxRecDepth 8000 in
theorem OMA.solution : OMA.R_oeis_a398403_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro bound _ hi
  refine ⟨474319,74992837921,1874641913148458534081,112489256881,2811962869722687801121,
    by omega, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide⟩
  · apply certify pool 474319 3 [2,3,3,13,2027] <;> decide +kernel
  · apply certify pool 74992837921 38 [2,2,2,2,2,3,5,7,7,11,11,13,2027] <;> decide +kernel
  · apply certify pool 1874641913148458534081 3
      [2,2,2,2,2,2,5,7,7,11,11,13,2027,2381,15748181] <;> decide +kernel
  · apply certify pool 112489256881 34 [2,2,2,2,3,3,5,7,7,11,11,13,2027] <;> decide +kernel
  · apply certify pool 2811962869722687801121 19
      [2,2,2,2,2,3,5,7,7,11,11,13,2027,2381,15748181] <;> decide +kernel
