import OMAReductions.R_oeis_a236674_R1_H2_R1

-- 3^n for 10106 < n <= 11106: all ten digits already occur among the last 100 digits,
-- checked by a kernel Bool certificate on 3^n mod 10^100.
namespace OMA.A236674Low
open OMA.S_oeis_a236674
def hasD (d : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, m => if m = 0 then false else (m % 10 == d) || hasD d f (m / 10)

lemma hasD_sound (d : ℕ) : ∀ f m, hasD d f m = true → d ∈ Nat.digits 10 m := by
  intro f
  induction f with
  | zero => intro m h; simp [hasD] at h
  | succ f ih =>
    intro m h
    simp only [hasD] at h
    split_ifs at h with hm
    rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hm)]
    rcases Bool.or_eq_true_iff.mp h with h1 | h1
    · simp at h1; simp [h1]
    · exact List.mem_cons_of_mem _ (ih _ h1)

def allD (m : ℕ) : Bool := (List.range 10).all (fun d => hasD d 100 m)

def chk : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, c+1 => allD (3^lo % 10^100) && chk (lo+1) c

lemma chk_sound : ∀ c lo, chk lo c = true → ∀ i < c, allD (3^(lo+i) % 10^100) = true := by
  intro c
  induction c with
  | zero => intro lo _ i hi; omega
  | succ c ih =>
    intro lo h i hi
    simp only [chk, Bool.and_eq_true] at h
    rcases i with _ | i
    · simpa using h.1
    · have := ih (lo+1) h.2 i (by omega)
      rwa [show lo + 1 + i = lo + (i + 1) by omega] at this

lemma low (K x d : ℕ) (hx : 10 ^ K ≤ x) (hd : d ∈ Nat.digits 10 (x % 10 ^ K)) :
    d ∈ Nat.digits 10 x := by
  have hq : 0 < x / 10 ^ K := Nat.div_pos hx (by positivity)
  have hlen : (Nat.digits 10 (x % 10 ^ K)).length ≤ K :=
    (Nat.digits_length_le_iff (by norm_num) _).mpr (Nat.mod_lt _ (by positivity))
  have := Nat.digits_append_zeroes_append_digits (b := 10) (k := K - (Nat.digits 10 (x % 10 ^ K)).length)
    (m := x / 10 ^ K) (n := x % 10 ^ K) (by norm_num) hq
  rw [show (Nat.digits 10 (x % 10 ^ K)).length + (K - (Nat.digits 10 (x % 10 ^ K)).length) = K by omega,
    Nat.mod_add_div] at this
  rw [← this]
  simp [hd]

theorem key : ∀ n : ℕ, 10106 < n → n ≤ 11106 → AllDigits n := by
  have hc : chk 10107 1000 = true := by decide +kernel
  intro n h1 h2 d hd
  have h := chk_sound 1000 10107 hc (n - 10107) (by omega)
  rw [show 10107 + (n - 10107) = n by omega] at h
  apply low 100 _ d
  · calc 10 ^ 100 ≤ 3 ^ 300 := by decide +kernel
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  · apply hasD_sound d 100
    simp only [allD, List.all_eq_true, List.mem_range] at h
    exact h d hd
end OMA.A236674Low

theorem OMA.solution : OMA.R_oeis_a236674_R1_H2_R1.H1 := OMA.A236674Low.key
