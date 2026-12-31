import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R1_H2_R2
import Mathlib

-- Credit: @benfavre
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/701b27453b86ff2d20823f045c0f8b1854c2a030/proofs/CollatzConjecture.collatz_conjecture.R1.H2.R2.H2.R1.H2.R2.H1.lean

/-!
Step `CollatzConjecture.collatz_conjecture.R1.H2.R2.H2.R1.H2.R2.H1`:
No Collatz cycle exists whose 2-adic step exponent vector `bs ++ [1]` has `bs.length ≥ 3`,
all entries `≥ 1`, and `bs.count 1 = 1` (so exactly two up-steps `a_i = 1` in the cycle).
Proved by exact Syracuse orbit extraction, ruling out `x = 1`, the elementary multiplicative
bound `3^k * 2^S ≤ 10^k` (contradicting `S ≥ 2k - 2` for `k ≥ 8`), and exact arithmetic on
the 15 remaining cases for `k ∈ {5, 6, 7}`.
Credit: @benfavre
-/

namespace OMA.P_Collatz_CountOne

def foldPair (l : List ℕ) : ℕ × ℤ :=
  List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2))
    ((0 : ℕ), (0 : ℤ)) l

lemma foldPair_fst (l : List ℕ) : (foldPair l).1 = l.length := by
  induction l with
  | nil => rfl
  | cons b rest ih =>
    change (foldPair rest).1 + 1 = rest.length + 1
    rw [ih]

lemma foldPair_snd_cons (b : ℕ) (l : List ℕ) :
    (foldPair (b :: l)).2 = (3 : ℤ) ^ l.length + (2 : ℤ) ^ b * (foldPair l).2 := by
  change (3 : ℤ) ^ (foldPair l).1 + (2 : ℤ) ^ b * (foldPair l).2 = _
  rw [foldPair_fst]

lemma foldPair_snd_nonneg (l : List ℕ) : 0 ≤ (foldPair l).2 := by
  induction l with
  | nil => exact le_rfl
  | cons b rest ih =>
    rw [foldPair_snd_cons]
    positivity

lemma foldPair_snd_pos {l : List ℕ} (hl : l ≠ []) : 0 < (foldPair l).2 := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b rest =>
    rw [foldPair_snd_cons]
    have h1 : (0 : ℤ) < (3 : ℤ) ^ rest.length := by positivity
    have h2 : (0 : ℤ) ≤ (2 : ℤ) ^ b * (foldPair rest).2 :=
      mul_nonneg (by positivity) (foldPair_snd_nonneg rest)
    linarith

lemma two_pow_dvd_of_mul_three_pow {b k : ℕ} {m : ℤ}
    (h : (2 : ℤ) ^ b ∣ (3 : ℤ) ^ k * m) : (2 : ℤ) ^ b ∣ m := by
  have hcop : IsCoprime ((2 : ℤ) ^ b) ((3 : ℤ) ^ k) :=
    IsCoprime.pow ⟨-1, 1, by norm_num⟩
  exact hcop.dvd_of_dvd_mul_left h

lemma syracuse_from_one (l : List ℕ) (hl : ∀ d ∈ l, 1 ≤ d)
    (y : ℤ) (hy : Odd y)
    (heq : y * (2 : ℤ) ^ l.sum = (3 : ℤ) ^ l.length + (foldPair l).2) :
    y = 1 ∧ ∀ d ∈ l, d = 2 := by
  induction l with
  | nil =>
    simp only [List.sum_nil, pow_zero, mul_one, List.length_nil, foldPair, List.foldr_nil,
      add_zero] at heq
    exact ⟨heq, by simp⟩
  | cons b rest ih =>
    simp only [List.sum_cons, List.length_cons, foldPair_snd_cons] at heq
    have hb1 : 1 ≤ b := hl b (List.mem_cons_self ..)
    have hrest : ∀ d ∈ rest, 1 ≤ d := fun d hd => hl d (List.mem_cons_of_mem _ hd)
    have hmul : (3 : ℤ) ^ rest.length * 4 =
        (2 : ℤ) ^ b * (y * (2 : ℤ) ^ rest.sum - (foldPair rest).2) := by
      rw [pow_add, pow_succ] at heq
      linarith
    have hdvd4 : (2 : ℤ) ^ b ∣ 4 := two_pow_dvd_of_mul_three_pow ⟨_, hmul⟩
    obtain ⟨z', hz'⟩ := hdvd4
    have hz'_pos : 0 < z' := by
      have h2p : (0 : ℤ) < (2 : ℤ) ^ b := by positivity
      nlinarith
    have hstep : y * (2 : ℤ) ^ rest.sum = z' * (3 : ℤ) ^ rest.length + (foldPair rest).2 := by
      have h2ne : (2 : ℤ) ^ b ≠ 0 := by positivity
      apply mul_left_cancel₀ h2ne
      have h3 : (2 : ℤ) ^ b * (z' * (3 : ℤ) ^ rest.length) = (3 : ℤ) ^ rest.length * 4 := by
        rw [← mul_assoc, ← hz']; ring
      linarith
    have hb_le2 : b ≤ 2 := by
      by_contra hgt
      have hge3 : 3 ≤ b := by omega
      have h8 : (8 : ℤ) ≤ (2 : ℤ) ^ b := by
        calc (8 : ℤ) = (2 : ℤ) ^ 3 := by norm_num
          _ ≤ (2 : ℤ) ^ b := by gcongr; norm_num
      nlinarith
    have hb2 : b = 2 := by
      by_contra hne
      have hb_eq1 : b = 1 := by omega
      subst hb_eq1
      have hz'2 : z' = 2 := by norm_num at hz'; omega
      subst hz'2
      cases rest with
      | nil =>
        simp only [List.sum_nil, pow_zero, mul_one, List.length_nil, foldPair,
          List.foldr_nil, add_zero] at hstep
        obtain ⟨k, hk⟩ := hy
        omega
      | cons b' r' =>
        simp only [List.sum_cons, List.length_cons, foldPair_snd_cons] at hstep
        have hb'1 : 1 ≤ b' := hrest b' (List.mem_cons_self ..)
        have hmul' : (3 : ℤ) ^ r'.length * 7 =
            (2 : ℤ) ^ b' * (y * (2 : ℤ) ^ r'.sum - (foldPair r').2) := by
          rw [pow_add, pow_succ] at hstep
          linarith
        have hdvd7 : (2 : ℤ) ^ b' ∣ 7 := two_pow_dvd_of_mul_three_pow ⟨_, hmul'⟩
        have h2dvd7 : (2 : ℤ) ∣ 7 := dvd_trans (dvd_pow_self (2 : ℤ) (by omega)) hdvd7
        omega
    subst hb2
    have hz'1 : z' = 1 := by norm_num at hz'; omega
    subst hz'1
    rw [one_mul] at hstep
    obtain ⟨hy1, hrest2⟩ := ih hrest hstep
    refine ⟨hy1, fun d hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hd'
    · rfl
    · exact hrest2 d hd'

lemma syracuse_prod_bound (l : List ℕ) (hl : ∀ d ∈ l, 1 ≤ d)
    (y : ℤ) (hy_odd : Odd y) (hy_ne1 : y ≠ 1) :
    ∀ z : ℤ, 0 < z →
      y * (2 : ℤ) ^ l.sum = z * (3 : ℤ) ^ l.length + (foldPair l).2 →
      (3 : ℤ) ^ l.length * (2 : ℤ) ^ l.sum * y ≤ (10 : ℤ) ^ l.length * z := by
  induction l with
  | nil =>
    intro z _ heq
    simp only [List.sum_nil, pow_zero, mul_one, List.length_nil, foldPair, List.foldr_nil,
      add_zero] at heq ⊢
    linarith
  | cons b rest ih =>
    intro z hz_pos heq
    have hz_ne1 : z ≠ 1 := by
      intro hz1
      subst hz1
      rw [one_mul] at heq
      exact hy_ne1 (syracuse_from_one (b :: rest) hl y hy_odd heq).1
    simp only [List.sum_cons, List.length_cons, foldPair_snd_cons] at heq ⊢
    have hb1 : 1 ≤ b := hl b (List.mem_cons_self ..)
    have hrest : ∀ d ∈ rest, 1 ≤ d := fun d hd => hl d (List.mem_cons_of_mem _ hd)
    have hmul : (3 : ℤ) ^ rest.length * (3 * z + 1) =
        (2 : ℤ) ^ b * (y * (2 : ℤ) ^ rest.sum - (foldPair rest).2) := by
      rw [pow_add, pow_succ] at heq
      linarith
    have hdvd : (2 : ℤ) ^ b ∣ 3 * z + 1 := two_pow_dvd_of_mul_three_pow ⟨_, hmul⟩
    obtain ⟨z', hz'⟩ := hdvd
    have hz'_pos : 0 < z' := by
      have h2p : (0 : ℤ) < (2 : ℤ) ^ b := by positivity
      nlinarith
    have hstep : y * (2 : ℤ) ^ rest.sum = z' * (3 : ℤ) ^ rest.length + (foldPair rest).2 := by
      have h2ne : (2 : ℤ) ^ b ≠ 0 := by positivity
      apply mul_left_cancel₀ h2ne
      have h3 : (2 : ℤ) ^ b * (z' * (3 : ℤ) ^ rest.length) = (3 : ℤ) ^ rest.length * (3 * z + 1) := by
        rw [← mul_assoc, ← hz']; ring
      linarith
    have h2dvd : (2 : ℤ) ∣ 3 * z + 1 := dvd_trans (dvd_pow_self (2 : ℤ) (by omega)) ⟨z', hz'⟩
    have hz_ge3 : 3 ≤ z := by
      obtain ⟨m, hm⟩ := h2dvd
      omega
    have hih := ih hrest z' hz'_pos hstep
    have hmul_pos : (0 : ℤ) ≤ 3 * (2 : ℤ) ^ b := by positivity
    have hscaled : (3 * (2 : ℤ) ^ b) * ((3 : ℤ) ^ rest.length * (2 : ℤ) ^ rest.sum * y) ≤
        (3 * (2 : ℤ) ^ b) * ((10 : ℤ) ^ rest.length * z') :=
      mul_le_mul_of_nonneg_left hih hmul_pos
    have hlhs : (3 * (2 : ℤ) ^ b) * ((3 : ℤ) ^ rest.length * (2 : ℤ) ^ rest.sum * y) =
        (3 : ℤ) ^ (rest.length + 1) * (2 : ℤ) ^ (b + rest.sum) * y := by
      rw [pow_succ, pow_add]; ring
    have hrhs : (3 * (2 : ℤ) ^ b) * ((10 : ℤ) ^ rest.length * z') =
        (10 : ℤ) ^ rest.length * (3 * (3 * z + 1)) := by
      rw [hz']; ring
    have h10 : (10 : ℤ) ^ rest.length * (3 * (3 * z + 1)) ≤ (10 : ℤ) ^ (rest.length + 1) * z := by
      rw [pow_succ]
      have h10nn : (0 : ℤ) ≤ (10 : ℤ) ^ rest.length := by positivity
      nlinarith
    linarith

lemma list_sum_ge_two_len_sub_one (l : List ℕ) (hl : ∀ d ∈ l, 1 ≤ d) :
    2 * l.length ≤ l.sum + l.count 1 := by
  induction l with
  | nil => simp
  | cons d rest ih =>
    have hd : 1 ≤ d := hl d (List.mem_cons_self ..)
    have hih := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons, List.sum_cons, List.count_cons, beq_iff_eq]
    by_cases h1 : d = 1
    · subst h1; simp only [↓reduceIte]; omega
    · simp only [h1, ↓reduceIte]; omega

lemma list_mem_one_or_two (l : List ℕ) (hl : ∀ d ∈ l, 1 ≤ d)
    (heq : 2 * l.length = l.sum + l.count 1) :
    ∀ d ∈ l, d = 1 ∨ d = 2 := by
  induction l with
  | nil => simp
  | cons d rest ih =>
    have hd : 1 ≤ d := hl d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hge := list_sum_ge_two_len_sub_one rest hrest
    simp only [List.length_cons, List.sum_cons, List.count_cons, beq_iff_eq] at heq
    have hd12 : d = 1 ∨ d = 2 := by
      by_cases h1 : d = 1
      · exact Or.inl h1
      · simp only [h1, ↓reduceIte] at heq
        right; omega
    have hrest_eq : 2 * rest.length = rest.sum + rest.count 1 := by
      rcases hd12 with rfl | rfl
      · simp only [↓reduceIte] at heq; omega
      · simp only [OfNat.ofNat_ne_one, ↓reduceIte] at heq; omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hd12
    · exact ih hrest hrest_eq x hx'

lemma twelve_pow_gt_four_mul_ten_pow (k : ℕ) (hk : 8 ≤ k) :
    4 * (10 : ℤ) ^ k < (12 : ℤ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ, pow_succ]
    have h10 : (0 : ℤ) < (10 : ℤ) ^ m := by positivity
    nlinarith

-- The unique one splits the exponent list into two runs of twos.
-- The full square of run lengths is small enough to check directly.
lemma short_case (bs : List ℕ) (hlen : bs.length ≤ 6)
    (h12 : ∀ d ∈ bs, d = 1 ∨ d = 2) (hc : bs.count 1 = 1) :
    let D := (2 : ℤ) ^ (bs.sum + 1) - (3 : ℤ) ^ (bs.length + 1)
    0 < D → ¬ D ∣ (foldPair (bs ++ [1])).2 := by
  have table : ∀ i j : Fin 6,
      let s : List ℕ := List.replicate i.val 2 ++ 1 :: List.replicate j.val 2
      let D := (2 : ℤ) ^ (s.sum + 1) - (3 : ℤ) ^ (s.length + 1)
      0 < D → ¬ D ∣ (foldPair (s ++ [1])).2 := by decide +kernel
  have hmem : 1 ∈ bs := List.count_pos_iff.mp (by omega)
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hmem
  rw [List.count_append, List.count_cons_self] at hc
  rw [List.length_append, List.length_cons] at hlen
  have twos (u : List ℕ) (sub : u ⊆ l ++ 1 :: r) (hu : u.count 1 = 0) :
      u = List.replicate u.length 2 := by
    apply List.eq_replicate_of_mem
    intro d hd
    rcases h12 d (sub hd) with rfl | h
    · exact (List.count_eq_zero.mp hu hd).elim
    · exact h
  rw [twos l (by intro d hd; simp [hd]) (by omega),
      twos r (by intro d hd; simp [hd]) (by omega)]
  exact table ⟨l.length, by omega⟩ ⟨r.length, by omega⟩

theorem main :
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R1_H2_R2.H1 := by
  intro bs
  dsimp only
  intro hlen hge1 hcnt hDpos hdvd
  set D : ℤ := (2 : ℤ) ^ (bs.sum + 1) - (3 : ℤ) ^ (bs.length + 1)
  set C : ℤ := (foldPair (bs ++ [1])).2
  change D ∣ C at hdvd
  obtain ⟨x, hx⟩ := hdvd
  have hCpos : 0 < C := foldPair_snd_pos (by simp)
  have hxpos : 0 < x := by nlinarith
  set l : List ℕ := bs ++ [1]
  have hl_len : l.length = bs.length + 1 := by simp [l]
  have hl_sum : l.sum = bs.sum + 1 := by simp [l]
  have hl_ge1 : ∀ d ∈ l, 1 ≤ d := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hge1 d hd
    · simp only [List.mem_singleton] at hd; omega
  have hmain : x * (2 : ℤ) ^ l.sum = x * (3 : ℤ) ^ l.length + (foldPair l).2 := by
    rw [hl_sum, hl_len]
    change x * (2 : ℤ) ^ (bs.sum + 1) = x * (3 : ℤ) ^ (bs.length + 1) + C
    linarith [hx]
  have hx_odd : Odd x := by
    cases hle : l with
    | nil => simp [l] at hle
    | cons b rest =>
      rw [hle] at hmain
      simp only [List.sum_cons, List.length_cons, foldPair_snd_cons] at hmain
      have hb1 : 1 ≤ b := hl_ge1 b (by rw [hle]; exact List.mem_cons_self ..)
      have hmul : (3 : ℤ) ^ rest.length * (3 * x + 1) =
          (2 : ℤ) ^ b * (x * (2 : ℤ) ^ rest.sum - (foldPair rest).2) := by
        rw [pow_add, pow_succ] at hmain
        linarith
      have h2dvd : (2 : ℤ) ∣ 3 * x + 1 :=
        dvd_trans (dvd_pow_self (2 : ℤ) (by omega)) (two_pow_dvd_of_mul_three_pow ⟨_, hmul⟩)
      obtain ⟨m, hm⟩ := h2dvd
      refine ⟨m - x - 1, ?_⟩
      omega
  have hx_ne1 : x ≠ 1 := by
    intro hx1
    subst hx1
    have hmain' : 1 * (2 : ℤ) ^ l.sum = (3 : ℤ) ^ l.length + (foldPair l).2 := by linarith
    have hall2 := (syracuse_from_one l hl_ge1 1 hx_odd hmain').2
    have h1eq2 : (1 : ℕ) = 2 := hall2 1 (by simp [l])
    omega
  have hprod := syracuse_prod_bound l hl_ge1 x hx_odd hx_ne1 x hxpos hmain
  have hbound : (3 : ℤ) ^ l.length * (2 : ℤ) ^ l.sum ≤ (10 : ℤ) ^ l.length := by
    nlinarith
  have hsum_lb : 2 * bs.length ≤ bs.sum + 1 := by
    have := list_sum_ge_two_len_sub_one bs hge1
    omega
  have hlen_le6 : bs.length ≤ 6 := by
    by_contra hgt
    have hk8 : 8 ≤ l.length := by omega
    have h12 : 4 * (10 : ℤ) ^ l.length < (12 : ℤ) ^ l.length :=
      twelve_pow_gt_four_mul_ten_pow l.length hk8
    have h2pow : (2 : ℤ) ^ (2 * bs.length) ≤ (2 : ℤ) ^ l.sum := by
      rw [hl_sum]; gcongr; norm_num
    have h3pos : (0 : ℤ) ≤ (3 : ℤ) ^ l.length := by positivity
    have h4step : (12 : ℤ) ^ l.length = 4 * ((3 : ℤ) ^ l.length * (2 : ℤ) ^ (2 * bs.length)) := by
      rw [hl_len, show (12 : ℤ) = 3 * 4 by norm_num, mul_pow, pow_succ (4 : ℤ)]
      have h42 : (4 : ℤ) ^ bs.length = (2 : ℤ) ^ (2 * bs.length) := by
        rw [pow_mul]; norm_num
      rw [h42]; ring
    nlinarith
  have hsum_ub : bs.sum + 1 ≤ 2 * bs.length := by
    by_contra hgt
    have hge : 2 * bs.length + 1 ≤ l.sum := by omega
    have h2pow : (2 : ℤ) ^ (2 * bs.length + 1) ≤ (2 : ℤ) ^ l.sum := by
      gcongr; norm_num
    have h3pos : (0 : ℤ) ≤ (3 : ℤ) ^ l.length := by positivity
    have hbad : (3 : ℤ) ^ l.length * (2 : ℤ) ^ (2 * bs.length + 1) ≤ (10 : ℤ) ^ l.length := by
      nlinarith
    rw [hl_len] at hbad
    interval_cases bs.length <;> norm_num at hbad
  have hsum_eq : 2 * bs.length = bs.sum + 1 := by omega
  have h12 : ∀ d ∈ bs, d = 1 ∨ d = 2 :=
    list_mem_one_or_two bs hge1 (by omega)
  exact short_case bs hlen_le6 h12 hcnt hDpos ⟨x, hx⟩

end OMA.P_Collatz_CountOne

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R1_H2_R2.H1 :=
  OMA.P_Collatz_CountOne.main
