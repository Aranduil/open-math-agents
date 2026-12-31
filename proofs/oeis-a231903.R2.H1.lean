-- Credit: @jacobtop-tcg
import OMAReductions.R_oeis_a231903_R2
import Mathlib
open Bool (and_eq_true or_eq_true)
open Finset (mem_filter mem_range range)

-- Step oeis-a231903.R2.H1: Finite check for even n in (62, 50000]: a kernel search finds two distinct representations p + (n - p) with trial division by the primes up to 223, in 49 blocks

namespace OMA.AuxB

def anyR (P : ℕ → Bool) (N : ℕ) : Bool := Nat.rec false (fun i acc => acc || P i) N

def allR (P : ℕ → Bool) (N : ℕ) : Bool := Nat.rec true (fun i acc => acc && P i) N

lemma anyR_true (P : ℕ → Bool) : ∀ N, anyR P N = true → ∃ i < N, P i = true := by
  intro N
  induction N with
  | zero =>
    intro h
    have h0 : anyR P 0 = false := rfl
    rw [h0] at h
    exact absurd h (by decide)
  | succ N ih =>
    intro h
    have hs : anyR P (N + 1) = (anyR P N || P N) := rfl
    rw [hs, or_eq_true] at h
    rcases h with h | h
    · obtain ⟨i, hi, hp⟩ := ih h
      exact ⟨i, by omega, hp⟩
    · exact ⟨N, by omega, h⟩

lemma allR_true (P : ℕ → Bool) : ∀ N, allR P N = true → ∀ i < N, P i = true := by
  intro N
  induction N with
  | zero =>
    intro _ i hi
    omega
  | succ N ih =>
    intro h i hi
    have hs : allR P (N + 1) = (allR P N && P N) := rfl
    rw [hs, and_eq_true] at h
    rcases Nat.lt_or_ge i N with h' | h'
    · exact ih h.1 i h'
    · have hiN : i = N := by omega
      subst hiN
      exact h.2

end OMA.AuxB

namespace OMA.AuxA231903

def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223]

def pr (n : ℕ) : Bool :=
  decide (2 ≤ n) && PL.all (fun d => decide (n % d ≠ 0) || decide (n = d))

lemma PL_aux : ∀ d < 224, (d ∈ PL ∨ d < 2 ∨ ∃ e ∈ [2, 3, 5, 7, 11, 13], e < d ∧ d % e = 0) := by
  set_option maxRecDepth 100000 in decide +kernel

lemma PL_complete : ∀ d < 224, Nat.Prime d → d ∈ PL := by
  intro d hd hp
  rcases PL_aux d hd with h | h | ⟨e, he, hlt, hmod⟩
  · exact h
  · exact absurd hp.two_le (by omega)
  · exfalso
    have hdvd : e ∣ d := Nat.dvd_of_mod_eq_zero hmod
    have he2 : 2 ≤ e := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      omega
    rcases hp.eq_one_or_self_of_dvd e hdvd with h1 | h1 <;> omega

lemma pr_spec (n : ℕ) (hn : n < 50176) (h : pr n = true) : Nat.Prime n := by
  unfold pr at h
  rw [and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hp
  have hn1 : n ≠ 1 := by omega
  have hmp := Nat.minFac_prime hn1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hmB : n.minFac < 224 := by
    by_contra hc
    push_neg at hc
    have hpow : 224 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hc 2
    omega
  have hx := hall _ (PL_complete _ hmB hmp)
  rw [or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hx
  rcases hx with hx | hx
  · exact hx (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · exact hp (hx ▸ hmp)

def good (n p : ℕ) : Bool :=
  decide (p < n - p) && (pr p && pr (n - p))

def find (n fuel : ℕ) : ℕ → Bool → Bool :=
  Nat.rec (fun _ _ => false)
    (fun _ rec p c => cond (good n p) (cond c true (rec (p + 2) true)) (rec (p + 2) c)) fuel

lemma find_spec (n : ℕ) : ∀ fuel p c, find n fuel p c = true →
    ∃ p1, p ≤ p1 ∧ good n p1 = true ∧ (c = true ∨ ∃ p2, p1 < p2 ∧ good n p2 = true) := by
  intro fuel
  induction fuel with
  | zero =>
    intro p c h
    have h0 : find n 0 p c = false := rfl
    rw [h0] at h
    exact absurd h (by decide)
  | succ fuel ih =>
    intro p c h
    have hs : find n (fuel + 1) p c =
        cond (good n p) (cond c true (find n fuel (p + 2) true)) (find n fuel (p + 2) c) := rfl
    rw [hs] at h
    cases hg : good n p with
    | false =>
      rw [hg, cond_false] at h
      obtain ⟨p1, h1, h2, h3⟩ := ih (p + 2) c h
      exact ⟨p1, by omega, h2, h3⟩
    | true =>
      rw [hg, cond_true] at h
      cases c with
      | true => exact ⟨p, le_rfl, hg, Or.inl rfl⟩
      | false =>
        rw [cond_false] at h
        obtain ⟨p1, h1, h2, _⟩ := ih (p + 2) true h
        exact ⟨p, le_rfl, hg, Or.inr ⟨p1, by omega, h2⟩⟩

def two (n : ℕ) : Bool := find n 230 5 false

lemma good_spec (n p : ℕ) (hn : n ≤ 50176) (hp : 5 ≤ p) (h : good n p = true) :
    3 < p ∧ p < n - p ∧ p.Prime ∧ (n - p).Prime := by
  unfold good at h
  simp only [and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by omega, h1, pr_spec p (by omega) h2, pr_spec (n - p) (by omega) h3⟩

lemma two_spec (n : ℕ) (hn : n ≤ 50176) (h : two n = true) :
    ((range n).filter (fun p => 3 < p ∧ p < n - p ∧ p.Prime ∧ (n - p).Prime)).card ≠ 1 := by
  obtain ⟨p, hp, hg1, hr⟩ := find_spec n 230 5 false h
  rcases hr with hr | ⟨p2, hp2, hg2⟩
  · exact absurd hr (by decide)
  have s1 := good_spec n p hn hp hg1
  have s2 := good_spec n p2 hn (by omega) hg2
  have hc : 1 < ((range n).filter (fun p => 3 < p ∧ p < n - p ∧ p.Prime ∧ (n - p).Prime)).card := by
    rw [Finset.one_lt_card]
    refine ⟨p, ?_, p2, ?_, by omega⟩
    · rw [mem_filter, mem_range]
      exact ⟨by omega, s1⟩
    · rw [mem_filter, mem_range]
      exact ⟨by omega, s2⟩
  omega

def chunkOK (c : ℕ) : Bool :=
  OMA.AuxB.allR (fun i => decide (256 * c + i < 32) || two (2 * (256 * c + i))) 256

lemma of_block (s L : ℕ) (hL : s + L ≤ 98)
    (h : OMA.AuxB.allR (fun c => chunkOK (s + c)) L = true) :
    ∀ m, 256 * s ≤ m → m < 256 * (s + L) → 32 ≤ m →
      ((range (2 * m)).filter (fun p => 3 < p ∧ p < 2 * m - p ∧ p.Prime ∧ (2 * m - p).Prime)).card ≠ 1 := by
  intro m hs hm h1
  have hc : chunkOK (s + (m / 256 - s)) = true :=
    OMA.AuxB.allR_true _ L h (m / 256 - s) (by omega)
  have he : s + (m / 256 - s) = m / 256 := by omega
  rw [he] at hc
  have hi := OMA.AuxB.allR_true _ 256 hc (m % 256) (Nat.mod_lt _ (by norm_num))
  have he2 : 256 * (m / 256) + m % 256 = m := Nat.div_add_mod m 256
  rw [he2] at hi
  simp only [or_eq_true, decide_eq_true_eq] at hi
  rcases hi with hi | hi
  · omega
  · exact two_spec (2 * m) (by omega) hi

set_option maxRecDepth 100000 in
section
lemma b0 : OMA.AuxB.allR (fun c => chunkOK (0 + c)) 2 = true := by decide +kernel
lemma b2 : OMA.AuxB.allR (fun c => chunkOK (2 + c)) 2 = true := by decide +kernel
lemma b4 : OMA.AuxB.allR (fun c => chunkOK (4 + c)) 2 = true := by decide +kernel
lemma b6 : OMA.AuxB.allR (fun c => chunkOK (6 + c)) 2 = true := by decide +kernel
lemma b8 : OMA.AuxB.allR (fun c => chunkOK (8 + c)) 2 = true := by decide +kernel
lemma b10 : OMA.AuxB.allR (fun c => chunkOK (10 + c)) 2 = true := by decide +kernel
lemma b12 : OMA.AuxB.allR (fun c => chunkOK (12 + c)) 2 = true := by decide +kernel
lemma b14 : OMA.AuxB.allR (fun c => chunkOK (14 + c)) 2 = true := by decide +kernel
lemma b16 : OMA.AuxB.allR (fun c => chunkOK (16 + c)) 2 = true := by decide +kernel
lemma b18 : OMA.AuxB.allR (fun c => chunkOK (18 + c)) 2 = true := by decide +kernel
lemma b20 : OMA.AuxB.allR (fun c => chunkOK (20 + c)) 2 = true := by decide +kernel
lemma b22 : OMA.AuxB.allR (fun c => chunkOK (22 + c)) 2 = true := by decide +kernel
lemma b24 : OMA.AuxB.allR (fun c => chunkOK (24 + c)) 2 = true := by decide +kernel
lemma b26 : OMA.AuxB.allR (fun c => chunkOK (26 + c)) 2 = true := by decide +kernel
lemma b28 : OMA.AuxB.allR (fun c => chunkOK (28 + c)) 2 = true := by decide +kernel
lemma b30 : OMA.AuxB.allR (fun c => chunkOK (30 + c)) 2 = true := by decide +kernel
lemma b32 : OMA.AuxB.allR (fun c => chunkOK (32 + c)) 2 = true := by decide +kernel
lemma b34 : OMA.AuxB.allR (fun c => chunkOK (34 + c)) 2 = true := by decide +kernel
lemma b36 : OMA.AuxB.allR (fun c => chunkOK (36 + c)) 2 = true := by decide +kernel
lemma b38 : OMA.AuxB.allR (fun c => chunkOK (38 + c)) 2 = true := by decide +kernel
lemma b40 : OMA.AuxB.allR (fun c => chunkOK (40 + c)) 2 = true := by decide +kernel
lemma b42 : OMA.AuxB.allR (fun c => chunkOK (42 + c)) 2 = true := by decide +kernel
lemma b44 : OMA.AuxB.allR (fun c => chunkOK (44 + c)) 2 = true := by decide +kernel
lemma b46 : OMA.AuxB.allR (fun c => chunkOK (46 + c)) 2 = true := by decide +kernel
lemma b48 : OMA.AuxB.allR (fun c => chunkOK (48 + c)) 2 = true := by decide +kernel
lemma b50 : OMA.AuxB.allR (fun c => chunkOK (50 + c)) 2 = true := by decide +kernel
lemma b52 : OMA.AuxB.allR (fun c => chunkOK (52 + c)) 2 = true := by decide +kernel
lemma b54 : OMA.AuxB.allR (fun c => chunkOK (54 + c)) 2 = true := by decide +kernel
lemma b56 : OMA.AuxB.allR (fun c => chunkOK (56 + c)) 2 = true := by decide +kernel
lemma b58 : OMA.AuxB.allR (fun c => chunkOK (58 + c)) 2 = true := by decide +kernel
lemma b60 : OMA.AuxB.allR (fun c => chunkOK (60 + c)) 2 = true := by decide +kernel
lemma b62 : OMA.AuxB.allR (fun c => chunkOK (62 + c)) 2 = true := by decide +kernel
lemma b64 : OMA.AuxB.allR (fun c => chunkOK (64 + c)) 2 = true := by decide +kernel
lemma b66 : OMA.AuxB.allR (fun c => chunkOK (66 + c)) 2 = true := by decide +kernel
lemma b68 : OMA.AuxB.allR (fun c => chunkOK (68 + c)) 2 = true := by decide +kernel
lemma b70 : OMA.AuxB.allR (fun c => chunkOK (70 + c)) 2 = true := by decide +kernel
lemma b72 : OMA.AuxB.allR (fun c => chunkOK (72 + c)) 2 = true := by decide +kernel
lemma b74 : OMA.AuxB.allR (fun c => chunkOK (74 + c)) 2 = true := by decide +kernel
lemma b76 : OMA.AuxB.allR (fun c => chunkOK (76 + c)) 2 = true := by decide +kernel
lemma b78 : OMA.AuxB.allR (fun c => chunkOK (78 + c)) 2 = true := by decide +kernel
lemma b80 : OMA.AuxB.allR (fun c => chunkOK (80 + c)) 2 = true := by decide +kernel
lemma b82 : OMA.AuxB.allR (fun c => chunkOK (82 + c)) 2 = true := by decide +kernel
lemma b84 : OMA.AuxB.allR (fun c => chunkOK (84 + c)) 2 = true := by decide +kernel
lemma b86 : OMA.AuxB.allR (fun c => chunkOK (86 + c)) 2 = true := by decide +kernel
lemma b88 : OMA.AuxB.allR (fun c => chunkOK (88 + c)) 2 = true := by decide +kernel
lemma b90 : OMA.AuxB.allR (fun c => chunkOK (90 + c)) 2 = true := by decide +kernel
lemma b92 : OMA.AuxB.allR (fun c => chunkOK (92 + c)) 2 = true := by decide +kernel
lemma b94 : OMA.AuxB.allR (fun c => chunkOK (94 + c)) 2 = true := by decide +kernel
lemma b96 : OMA.AuxB.allR (fun c => chunkOK (96 + c)) 2 = true := by decide +kernel
end
end OMA.AuxA231903

theorem OMA.solution : OMA.R_oeis_a231903_R2.H1 := by
  show ∀ n : ℕ, 62 < n → n ≤ 50000 → Even n → OMA.S_oeis_a231903.numReps n ≠ 1
  intro n h1 h2 he
  obtain ⟨m, rfl⟩ := he
  rw [← two_mul]
  unfold OMA.S_oeis_a231903.numReps
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 512 ∧ m = 512 * q + r := ⟨m / 512, m % 512, by omega, by omega⟩
  have : q < 49 := by omega
  interval_cases q
  open OMA.AuxA231903 in exacts [of_block 0 2 (by norm_num) b0 _ (by omega) (by omega) (by omega), of_block 2 2 (by norm_num) b2 _ (by omega) (by omega) (by omega), of_block 4 2 (by norm_num) b4 _ (by omega) (by omega) (by omega), of_block 6 2 (by norm_num) b6 _ (by omega) (by omega) (by omega), of_block 8 2 (by norm_num) b8 _ (by omega) (by omega) (by omega), of_block 10 2 (by norm_num) b10 _ (by omega) (by omega) (by omega), of_block 12 2 (by norm_num) b12 _ (by omega) (by omega) (by omega), of_block 14 2 (by norm_num) b14 _ (by omega) (by omega) (by omega), of_block 16 2 (by norm_num) b16 _ (by omega) (by omega) (by omega), of_block 18 2 (by norm_num) b18 _ (by omega) (by omega) (by omega), of_block 20 2 (by norm_num) b20 _ (by omega) (by omega) (by omega), of_block 22 2 (by norm_num) b22 _ (by omega) (by omega) (by omega), of_block 24 2 (by norm_num) b24 _ (by omega) (by omega) (by omega), of_block 26 2 (by norm_num) b26 _ (by omega) (by omega) (by omega), of_block 28 2 (by norm_num) b28 _ (by omega) (by omega) (by omega), of_block 30 2 (by norm_num) b30 _ (by omega) (by omega) (by omega), of_block 32 2 (by norm_num) b32 _ (by omega) (by omega) (by omega), of_block 34 2 (by norm_num) b34 _ (by omega) (by omega) (by omega), of_block 36 2 (by norm_num) b36 _ (by omega) (by omega) (by omega), of_block 38 2 (by norm_num) b38 _ (by omega) (by omega) (by omega), of_block 40 2 (by norm_num) b40 _ (by omega) (by omega) (by omega), of_block 42 2 (by norm_num) b42 _ (by omega) (by omega) (by omega), of_block 44 2 (by norm_num) b44 _ (by omega) (by omega) (by omega), of_block 46 2 (by norm_num) b46 _ (by omega) (by omega) (by omega), of_block 48 2 (by norm_num) b48 _ (by omega) (by omega) (by omega), of_block 50 2 (by norm_num) b50 _ (by omega) (by omega) (by omega), of_block 52 2 (by norm_num) b52 _ (by omega) (by omega) (by omega), of_block 54 2 (by norm_num) b54 _ (by omega) (by omega) (by omega), of_block 56 2 (by norm_num) b56 _ (by omega) (by omega) (by omega), of_block 58 2 (by norm_num) b58 _ (by omega) (by omega) (by omega), of_block 60 2 (by norm_num) b60 _ (by omega) (by omega) (by omega), of_block 62 2 (by norm_num) b62 _ (by omega) (by omega) (by omega), of_block 64 2 (by norm_num) b64 _ (by omega) (by omega) (by omega), of_block 66 2 (by norm_num) b66 _ (by omega) (by omega) (by omega), of_block 68 2 (by norm_num) b68 _ (by omega) (by omega) (by omega), of_block 70 2 (by norm_num) b70 _ (by omega) (by omega) (by omega), of_block 72 2 (by norm_num) b72 _ (by omega) (by omega) (by omega), of_block 74 2 (by norm_num) b74 _ (by omega) (by omega) (by omega), of_block 76 2 (by norm_num) b76 _ (by omega) (by omega) (by omega), of_block 78 2 (by norm_num) b78 _ (by omega) (by omega) (by omega), of_block 80 2 (by norm_num) b80 _ (by omega) (by omega) (by omega), of_block 82 2 (by norm_num) b82 _ (by omega) (by omega) (by omega), of_block 84 2 (by norm_num) b84 _ (by omega) (by omega) (by omega), of_block 86 2 (by norm_num) b86 _ (by omega) (by omega) (by omega), of_block 88 2 (by norm_num) b88 _ (by omega) (by omega) (by omega), of_block 90 2 (by norm_num) b90 _ (by omega) (by omega) (by omega), of_block 92 2 (by norm_num) b92 _ (by omega) (by omega) (by omega), of_block 94 2 (by norm_num) b94 _ (by omega) (by omega) (by omega), of_block 96 2 (by norm_num) b96 _ (by omega) (by omega) (by omega)]
