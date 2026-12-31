import OMAStatements.S_oeis_a084043
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Fintype.Pigeonhole

open OMA.S_oeis_a084043

open Nat

lemma decimal_period (n : ℕ) (hn : 0 < n) :
    ∃ k d : ℕ, 0 < d ∧ ∀ t : ℕ, 10 ^ k * 10 ^ (d * t) ≡ 10 ^ k [MOD n] := by
  let f (i : Fin (n + 1)) : Fin n := ⟨10 ^ i.val % n, Nat.mod_lt _ hn⟩
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hmod : (10 : ℕ) ^ i.val ≡ 10 ^ j.val [MOD n] := congrArg Fin.val he
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have step (k l : ℕ) (hlt : k < l) (hkl : 10 ^ l ≡ 10 ^ k [MOD n]) :
      ∃ k d : ℕ, 0 < d ∧ ∀ t : ℕ, 10 ^ k * 10 ^ (d * t) ≡ 10 ^ k [MOD n] := by
    let d := l - k
    have hd : 0 < d := by omega
    have hh : (10 : ℕ) ^ k * 10 ^ d ≡ 10 ^ k [MOD n] := by
      rw [← pow_add, show k + d = l by omega]
      exact hkl
    refine ⟨k, d, hd, fun t => ?_⟩
    induction t with
    | zero => simp [Nat.ModEq]
    | succ t ih =>
      rw [Nat.mul_succ, pow_add, ← mul_assoc]
      exact (ih.mul_right _).trans hh
  rcases lt_or_gt_of_ne hne with h | h
  · exact step _ _ h hmod.symm
  · exact step _ _ h hmod

abbrev copies (w : List ℕ) (n : ℕ) := (List.replicate n w).flatten

lemma more (w : List ℕ) (n) : copies w (n+1) = w ++ copies w n := by
  simp [copies,List.replicate_succ]

lemma value_copies {ae : List ℕ} {n : ℕ}
    (h : 10 ^ ae.length * Nat.ofDigits 10 ae ≡ Nat.ofDigits 10 ae [MOD n]) (t : ℕ) :
    Nat.ofDigits 10 (copies ae t) ≡ t * Nat.ofDigits 10 ae [MOD n] := by
  induction t with
  | zero => simp [copies, Nat.ModEq]
  | succ t ih =>
    rw [more, Nat.ofDigits_append, Nat.succ_mul]
    have hstep := (ih.mul_left (10 ^ ae.length)).trans (by
      simpa only [mul_left_comm] using h.mul_left t)
    simpa [add_comm] using (Nat.ModEq.refl (Nat.ofDigits 10 ae)).add hstep

-- Start with two copies of the original digits, separated by enough
-- zeroes to reach periodicity. Pad the palindrome to a multiple of
-- the period, so every copy contributes the same residue.
lemma witness (n : ℕ) (hn : 0<n) (no : ¬10 ∣ n) : ∃ m, admissible n m := by
  obtain ⟨k,d,hd,period⟩ := decimal_period n hn
  let p := digits 10 n
  have np : p ≠ [] := digits_ne_nil_iff_ne_zero.mpr hn.ne'
  let u := p ++ List.replicate k 0
  let q := u ++ p
  let a := 2*q.length
  let z := List.replicate (d*a-a) 0
  let w := q ++ z ++ q.reverse
  have pal : w.reverse=w := by simp [w,z,List.append_assoc]
  have len : w.length=d*a := by
    have := Nat.le_mul_of_pos_left a hd
    simp only [w,z,List.length_append,List.length_reverse,List.length_replicate]
    unfold a at *
    omega
  have stable : 10 ^ w.length * ofDigits 10 w ≡ ofDigits 10 w [MOD n] := by
    let r := p ++ z ++ q.reverse
    let c := 10 ^ p.length * ofDigits 10 r
    have val : ofDigits 10 w=n+10^k*c := by
      rw [show w=u++r by simp [w,q,r,List.append_assoc],ofDigits_append]
      simp [u,ofDigits_append_replicate_zero,ofDigits_digits,c,p,pow_add,mul_assoc,mul_left_comm]
    rw [val,mul_add,len,show 10^(d*a)*(10^k*c)=10^k*10^(d*a)*c by ac_rfl]
    have zero : n ≡ 0 [MOD n] := by simp [ModEq]
    exact ((zero.mul_left _).add ((period a).mul_right c)).trans
      (by simp [ModEq])
  let v := copies w n
  let m := ofDigits 10 v
  have dv : n ∣ m := Nat.dvd_of_mod_eq_zero (by simpa [ModEq] using value_copies stable n)
  have last : v.getLast? = some (n%10) := by
    rw [show v=copies w n from rfl,List.getLast?_flatten_replicate hn.ne',← List.head?_reverse,pal]
    simp [w,q,u,p,digits_def' (by decide : 1<10) hn]
  have eq : digits 10 m=v := by
    refine digits_ofDigits 10 (by decide) v (fun x hx => ?_) fun _ =>
      (List.getLast_of_getLast?_eq_some last).trans_ne (fun e => no (Nat.dvd_of_mod_eq_zero e))
    obtain ⟨l,h,hl⟩ := List.mem_flatten.mp hx
    rw [(List.mem_replicate.mp h).2] at hl
    have hh : x ∈ p ∨ x = 0 := by
      simp only [w,q,u,z,List.mem_append,List.mem_replicate,List.mem_reverse] at hl
      tauto
    rcases hh with h|rfl
    · exact digits_lt_base (by decide) h
    decide
  have pos : 0<m := Nat.pos_of_ne_zero fun e => by
    rw [e,digits_zero] at eq
    simp [←eq] at last
  refine ⟨m,pos,dv,by rw [eq]; simp [v,copies,List.reverse_flatten,List.map_replicate,pal],
    u,z ++ q.reverse ++ copies w (n-1),by simp [u,np],by simp [q,np], ?_⟩
  have h : v=w++copies w (n-1) := by rw [←more,Nat.sub_add_cancel hn]
  rw [eq,h]
  simp [w,q,p,List.append_assoc]

theorem OMA.solution : type_of% @OMA.S_oeis_a084043.main := by
  classical
  intro n hn
  by_cases hex : ∃ m, admissible n m
  · have hs := Nat.find_spec hex
    rw [a,dif_pos hex]
    refine iff_of_false hs.1.ne' fun h => getLast_digit_ne_zero 10 hs.1.ne' (List.getLast_of_getLast?_eq_some ?_)
    rw [←List.head?_reverse,hs.2.2.1,digits_def' (by decide : 1<10) hs.1,Nat.mod_eq_zero_of_dvd (h.trans hs.2.1)]
    rfl
  simp [a,hex,by_contra fun h => hex (witness n hn h)]
