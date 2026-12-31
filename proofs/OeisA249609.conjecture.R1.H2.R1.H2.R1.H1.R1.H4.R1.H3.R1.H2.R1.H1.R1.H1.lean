import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1

/-!
# A column for the first lift of 1460 modulo 9450

The bound 300 excludes even the least admissible q. We enlarge it to
q % 198450 < 10910, encompassing the whole class 1460 modulo 198450.
For that class column 21 works, starting at exponent 4733201.

We use PanPapag's periodic_column (PR 5614). The binary parity lemmas
and word assembly follow the column 20 reduction in this chain
(XOR fold from PR 8363). The new word uses base 2^64.
-/

namespace OMA.Column21At1460

open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1

private theorem weight_half (n : ℕ) :
    (Nat.digits 2 n).count 1 = (Nat.digits 2 (n/2)).count 1 + n%2 := by
  have hh := count_ones_append (n/2) 1 (n%2) (by simpa using Nat.mod_lt n (by decide : 0 < 2))
  rw [pow_one, Nat.div_add_mod'] at hh
  change (Nat.digits 2 n).count 1 = (Nat.digits 2 (n / 2)).count 1 + (Nat.digits 2 (n % 2)).count 1 at hh
  rw [hh]
  have h : n%2 = 0 ∨ n%2 = 1 := by omega
  rcases h with h | h <;> rw [h] <;> rfl

private theorem xor_weight (a b : ℕ) : (Nat.digits 2 (a ^^^ b)).count 1 % 2 = ((Nat.digits 2 a).count 1 + (Nat.digits 2 b).count 1) % 2 := by
  induction h : a+b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases hzero : n = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst a; subst b; rfl
    have half := ih (a/2+b/2) (by omega) (a/2) (b/2) rfl
    have ha := weight_half a
    have hb := weight_half b
    have hab := weight_half (a ^^^ b)
    rw [Nat.xor_div_two] at hab
    have hmod := Nat.xor_mod_two_eq (m := a) (n := b)
    omega

/-- Folding two halves by XOR preserves the parity of the binary digit sum. -/
private theorem parity_fold (j n : ℕ) :
    (Nat.rec (motive := fun _ => ℕ → ℕ)
      (fun v => (Nat.digits 2 v).count 1 % 2)
      (fun j f v => let width := 8 * 2^j
                    let high := v >>> width
                    f (high ^^^ (v - (high <<< width))))) j n = (Nat.digits 2 n).count 1 % 2 := by
  let parity := Nat.rec (motive := fun _ => ℕ → ℕ)
      (fun v => (Nat.digits 2 v).count 1 % 2)
      (fun j f v => let width := 8 * 2^j
                    let high := v >>> width
                    f (high ^^^ (v - (high <<< width))))
  change parity j n = _
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    let w := 8*2^j
    have splitLow : n - ((n >>> w) <<< w) = n % 2^w := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mul_comm]
      have h := Nat.mod_add_div n (2^w)
      omega
    change parity j ((n >>> w) ^^^ (n - ((n >>> w) <<< w))) = _
    rw [splitLow, Nat.shiftRight_eq_div_pow, ih, xor_weight]
    have h := count_ones_append (n/2^w) w (n%2^w) (Nat.mod_lt _ (by positivity))
    rw [Nat.div_add_mod'] at h
    exact congrArg (· % 2) h.symm

private lemma raise_mod {n m r s : ℕ} (b : ℕ)
    (h : 2^n ≡ r [MOD 194896477400625]) (hm : n*b = m) (hs : r^b % 194896477400625 = s) :
    2^m ≡ s [MOD 194896477400625] := by
  subst m s
  rw [pow_mul]
  exact (h.pow b).trans (Nat.mod_modEq _ _).symm

private theorem period : (2:ℕ)^321489000 % 194896477400625 = 1 % 194896477400625 := by
  have h0 : (2:ℕ)^81 ≡ 120805700435477 [MOD 194896477400625] := by decide
  have h1 : (2:ℕ)^6561 ≡ 101558629817702 [MOD 194896477400625] :=
    raise_mod (n := 81) (m := 6561) (r := 120805700435477) (s := 101558629817702)
      81 h0 (by decide) (by decide +kernel)
  have h2 : (2:ℕ)^820125 ≡ 15045778713932 [MOD 194896477400625] :=
    raise_mod (n := 6561) (m := 820125) (r := 101558629817702) (s := 15045778713932)
      125 h1 (by decide) (by decide +kernel)
  have h3 : (2:ℕ)^40186125 ≡ 110505277848932 [MOD 194896477400625] :=
    raise_mod (n := 820125) (m := 40186125) (r := 15045778713932) (s := 110505277848932)
      49 h2 (by decide) (by decide +kernel)
  have h4 : (2:ℕ)^321489000 ≡ 1 [MOD 194896477400625] :=
    raise_mod (n := 40186125) (m := 321489000) (r := 110505277848932) (s := 1)
      8 h3 (by decide) (by decide +kernel)
  exact h4

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- The column certificate holds for a full infinite progression of rows. -/
theorem column21 (q : ℕ) (hq : q % 198450 = 1460) :
    OeisA249609.isEvil ((2^(3240*q+2801)).choose 21) = true := by
  let ds : List (Bool × ℕ) := [
    (false, 0), (false, 2432902008176640000), (true, 9693796036947951616),
    (false, 13803759753640703999), (true, 5575812828558562816), (false, 8037811822645051775),
    (true, 14846764555761944416), (false, 1206647803780373359), (true, 18135410430548160976),
    (false, 63030812099294895), (true, 18436601773844040166), (false, 1307535010540394),
    (true, 18446608488526652086), (false, 11310276995380), (true, 18446743317598367116),
    (false, 40171771629), (true, 18446744072037270796), (false, 53327945),
    (true, 18446744073708294766), (false, 20614), (true, 18446744073709551406),
    (false, 0)]
  have falling (x B : ℕ) (hx : 0 < x) (hB : B = 18446744073709551616) :
      ds.foldr
        (fun s v => (v * x + (if s.1 then x-1 else 0)) * B + s.2) 0 =
        (x * B).descFactorial 21 := by
    let low (v c : ℕ) := (v * x + 0) * B + c
    let high (v c : ℕ) := (v * x + (x-1)) * B + c
    calc
      _ = (low (low (high
          (low (high (low (high (low (high (low (high
          (low (high (low (high (low (high (low (high
          (low (high (low 0 0)
            18446744073709551406) 20614) 18446744073708294766) 53327945)
            18446744072037270796) 40171771629) 18446743317598367116) 11310276995380)
            18446608488526652086) 1307535010540394) 18436601773844040166) 63030812099294895)
            18135410430548160976) 1206647803780373359) 14846764555761944416) 8037811822645051775)
            5575812828558562816) 13803759753640703999) 9693796036947951616) 2432902008176640000)
            0) := rfl
      _ = _ := by
        dsimp only [low, high]
        rw [hB]
        apply Int.ofNat_inj.mp
        norm_num [Nat.descFactorial]
        simp (disch := omega) only [Nat.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
        ring
  let word (w : ℕ) := ds.foldr
    (fun s v => (((v <<< w) + (if s.1 then (1 <<< w)-1 else 0)) <<< 64) + s.2) 0
  have assemble (w : ℕ) : word w = (2^(w+64)).descFactorial 21 := by
    rw [pow_add]
    simpa only [word, Nat.shiftLeft_eq, Nat.one_mul] using
      falling (2^w) (2^64) (Nat.two_pow_pos _) rfl
  apply (periodic_column (a := 3240*q+2801) (k := 21) (t := 64) (l := 321489000)
    (d := 194896477400625) (z := 18) (ds := ds) (by omega) (by decide) period
    (by dsimp only [ds]; decide) (fun w => by
      rw [pow_add 2 w 64]
      exact falling (2^w) (2^64) (Nat.two_pow_pos _) rfl) (by decide)).2
  have check : (Nat.digits 2 (word 4733137 / 194896477400625)).count 1 % 2 = 0 := by
    rw [← parity_fold 24]
    dsimp only [word, ds]
    decide +kernel
  rw [assemble] at check
  rwa [show 4733137+64 = (3240*q+2801-64)%(321489000+321489000)+64 by omega] at check

/-- Keep all translates of the least representative by the column period. -/
theorem first_lift (q : ℕ) (hq : q % 9450 = 1460) (h : q % 198450 < 10910) :
    ∃ k ∈ List.range' 1 (2^(3240*q+2801)),
      OeisA249609.isEvil ((2^(3240*q+2801)).choose k) = true := by
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ 3240*q+2801 by omega)
  exact ⟨21, List.mem_range'_1.mpr ⟨by decide, by omega⟩, column21 q (by omega)⟩

end OMA.Column21At1460

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro q hq hr
  exact OMA.Column21At1460.first_lift q hr ((Nat.mod_le q _).trans_lt (by omega))
