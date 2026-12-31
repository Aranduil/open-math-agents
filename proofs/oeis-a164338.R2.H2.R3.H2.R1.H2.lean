import OMAReductions.R_oeis_a164338_R2_H2_R3_H2_R1

/-!
# Local Proof Development for H2 of oeis-a164338.R2.H2.R3.H2.R1

Target: exact statement of H2 from reductions/oeis-a164338.R2.H2.R3.H2.R1.lean.

Verified zero-sorry results in this file:
1. Schoolbook addition & carry-count identity (raw_digits_eq_addDigits).
2. no_gain_of_one_mem: any RATS-normal number containing digit 1 cannot gain a digit.
3. aligned_flat_no_zero_no_one: in any aligned pair (L(rats y) = L y, L(rats (rats y)) = L y + 1),
   the flat step y -> rats y has carry_out = 0, no 0s, and no 1s in its output.
4. flat_uniform_of_max_le_5: if max digit of y is <= 5, the flat step y -> rats y is
   automatically uniform 0-carry (S(rats y) = 2 * S y).
5. gain_uniform_of_min_ge_5: if min digit of rats y is >= 5, the gain step rats y -> rats (rats y)
   is automatically uniform full-carry (S(rats (rats y)) + 9 * L y = 2 * S(rats y)).
6. Clean top-level assembly prove_H2 : H2 reducing to one remaining finite-window lemma.
-/

namespace DevH2

open OMA.S_oeis_a164338

/-- Exact statement of H2 from reductions/oeis-a164338.R2.H2.R3.H2.R1.lean. -/
def H2 : Prop :=
  ∀ y k : ℕ,
    0 < y → (Nat.digits 10 y).Pairwise (· ≥ ·) → (∀ d ∈ Nat.digits 10 y, 0 < d) →
    241 ≤ (Nat.digits 10 y).length →
    (∀ i : ℕ, i < k →
      let x := (rats^[2 * i]) y
      241 ≤ (Nat.digits 10 x).length ∧
      (Nat.digits 10 (rats x)).length = (Nat.digits 10 x).length ∧
      (Nat.digits 10 (rats (rats x))).length = (Nat.digits 10 x).length + 1 ∧
      ¬ ∃ m : ℕ, x = Nat.ofDigits 10 ([4, 4, 4, 4] ++ List.replicate (m + 2) 3 ++ [2, 1])) →
    ∃ a1 b1 a2 b2 : ℕ,
      a1 ≤ b1 ∧ b1 ≤ k ∧ a2 ≤ b2 ∧ b2 ≤ k ∧
      (∀ i : ℕ, a1 ≤ i → i < b1 →
        let x := (rats^[2 * i]) y
        (Nat.digits 10 (rats x)).sum = 2 * (Nat.digits 10 x).sum ∧
        (Nat.digits 10 (rats (rats x))).sum + 9 * (Nat.digits 10 x).length =
          2 * (Nat.digits 10 (rats x)).sum) ∧
      (∀ i : ℕ, a2 ≤ i → i < b2 →
        let x := (rats^[2 * i]) y
        (Nat.digits 10 (rats x)).sum = 2 * (Nat.digits 10 x).sum ∧
        (Nat.digits 10 (rats (rats x))).sum + 9 * (Nat.digits 10 x).length =
          2 * (Nat.digits 10 (rats x)).sum) ∧
      k ≤ (b1 - a1) + (b2 - a2) + 10

abbrev L (n : ℕ) : ℕ := (Nat.digits 10 n).length
abbrev S (n : ℕ) : ℕ := (Nat.digits 10 n).sum

def isCreeper (y : ℕ) : Prop :=
  ∃ m : ℕ, y = Nat.ofDigits 10 ([4, 4, 4, 4] ++ List.replicate (m + 2) 3 ++ [2, 1])

def RatsNormal (y : ℕ) : Prop :=
  0 < y ∧ (Nat.digits 10 y).Pairwise (· ≥ ·) ∧ ∀ d ∈ Nat.digits 10 y, 0 < d

def IsUniformAligned (y : ℕ) : Prop :=
  S (rats y) = 2 * S y ∧ S (rats (rats y)) + 9 * L y = 2 * S (rats y)

def AlignedPair (y : ℕ) : Prop :=
  241 ≤ L y ∧ L (rats y) = L y ∧ L (rats (rats y)) = L y + 1 ∧ ¬ isCreeper y

/-! ### Part 1: RATS digits & schoolbook addition -/

lemma ofDigits_dropWhile_zero (l : List ℕ) :
    Nat.ofDigits 10 (l.reverse.dropWhile (· == 0)).reverse = Nat.ofDigits 10 l := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
    by_cases hx : x = 0
    · subst hx
      simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte]
      rw [ih, Nat.ofDigits_append, Nat.ofDigits_singleton]
      omega
    · have hne : (x == 0) = false := beq_false_of_ne hx
      simp only [List.dropWhile_cons, hne, Bool.false_eq_true, ↓reduceIte,
        List.reverse_cons, List.reverse_reverse]

lemma dropWhile_zero_getLast_ne_zero {l : List ℕ}
    (hne : (l.reverse.dropWhile (· == 0)).reverse ≠ []) :
    (l.reverse.dropWhile (· == 0)).reverse.getLast hne ≠ 0 := by
  have hne' : l.reverse.dropWhile (· == 0) ≠ [] := by
    intro h; apply hne; simp [h]
  rw [List.getLast_reverse]
  have hhead := List.head_dropWhile_not (p := (· == 0)) (l := l.reverse) hne'
  intro h0
  rw [h0] at hhead
  simp at hhead

lemma sum_dropWhile_zero (l : List ℕ) :
    (l.dropWhile (· == 0)).sum = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases ha : a = 0
    · subst ha; simp [ih]
    · have hne : (a == 0) = false := beq_false_of_ne ha
      simp [hne]

lemma length_dropWhile_zero_le (l : List ℕ) :
    (l.dropWhile (· == 0)).length ≤ l.length :=
  (List.dropWhile_sublist _).length_le

lemma dropWhile_zero_eq_self_of_length {l : List ℕ}
    (h : (l.dropWhile (· == 0)).length = l.length) :
    l.dropWhile (· == 0) = l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases ha : a = 0
    · subst ha
      simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte, List.length_cons] at h
      have hle := length_dropWhile_zero_le t
      omega
    · have hne : (a == 0) = false := beq_false_of_ne ha
      simp [hne]

lemma rats_digits_spec {n : ℕ} :
    let raw := n + Nat.ofDigits 10 (Nat.digits 10 n).reverse
    let s := (Nat.digits 10 raw).mergeSort (fun a b => decide (b ≤ a))
    Nat.digits 10 (rats n) = (s.reverse.dropWhile (· == 0)).reverse ∧
    S (rats n) = S raw ∧
    L (rats n) ≤ L raw ∧
    (L (rats n) = L raw → (Nat.digits 10 (rats n)).Perm (Nat.digits 10 raw)) ∧
    (0 ∈ Nat.digits 10 raw → L (rats n) + 1 ≤ L raw) ∧
    (∀ d, 0 < d → d ∈ Nat.digits 10 raw → d ∈ Nat.digits 10 (rats n)) := by
  let raw := n + Nat.ofDigits 10 (Nat.digits 10 n).reverse
  let s := (Nat.digits 10 raw).mergeSort (fun a b => decide (b ≤ a))
  have hperm : s.Perm (Nat.digits 10 raw) := List.mergeSort_perm _ _
  have hsort : s.Pairwise (· ≥ ·) := by
    have h := List.pairwise_mergeSort (l := Nat.digits 10 raw) (le := fun a b => decide (b ≤ a))
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; omega)
    exact h.imp (fun {a b} hab => by simp at hab; exact hab)
  have hs_lt : ∀ d ∈ s, d < 10 := fun d hd =>
    Nat.digits_lt_base (by norm_num) (hperm.subset hd)
  let t := (s.reverse.dropWhile (· == 0)).reverse
  have hrats : rats n = Nat.ofDigits 10 t := by
    unfold rats
    exact (ofDigits_dropWhile_zero s).symm
  have ht_sub : ∀ d ∈ t, d ∈ s := by
    intro d hd
    have h1 : d ∈ s.reverse.dropWhile (· == 0) := List.mem_reverse.mp hd
    exact List.mem_reverse.mp ((List.dropWhile_sublist _).subset h1)
  have ht_lt : ∀ d ∈ t, d < 10 := fun d hd => hs_lt d (ht_sub d hd)
  have ht_dig : Nat.digits 10 (rats n) = t := by
    rw [hrats]
    exact Nat.digits_ofDigits 10 (by norm_num) t ht_lt (fun h => dropWhile_zero_getLast_ne_zero h)
  have hrev_le : s.reverse.Pairwise (· ≤ ·) := List.pairwise_reverse.mpr hsort
  refine ⟨ht_dig, ?_, ?_, ?_, ?_, ?_⟩
  · unfold S
    rw [ht_dig]
    change t.sum = (Nat.digits 10 raw).sum
    rw [show t.sum = (s.reverse.dropWhile (· == 0)).sum by simp [t], sum_dropWhile_zero,
      List.sum_reverse, hperm.sum_eq]
  · unfold L
    rw [ht_dig]
    change t.length ≤ (Nat.digits 10 raw).length
    calc t.length = (s.reverse.dropWhile (· == 0)).length := by simp [t]
      _ ≤ s.reverse.length := length_dropWhile_zero_le _
      _ = s.length := List.length_reverse
      _ = (Nat.digits 10 raw).length := hperm.length_eq
  · intro hlen
    unfold L at hlen
    rw [ht_dig] at hlen
    have h1 : t.length = (s.reverse.dropWhile (· == 0)).length := by simp [t]
    have h2 : s.reverse.length = (Nat.digits 10 raw).length := by
      rw [List.length_reverse, hperm.length_eq]
    have hlen' : (s.reverse.dropWhile (· == 0)).length = s.reverse.length := by
      rw [← h1, h2]; exact hlen
    have hdw := dropWhile_zero_eq_self_of_length hlen'
    have hts : t = s := by simp [t, hdw]
    rw [ht_dig, hts]
    exact hperm
  · intro h0
    have h0s : 0 ∈ s.reverse := List.mem_reverse.mpr (hperm.symm.subset h0)
    -- Since s.reverse is sorted ascending and 0 ∈ s.reverse, head of s.reverse is 0!
    cases hsr : s.reverse with
    | nil => rw [hsr] at h0s; simp at h0s
    | cons a rest =>
      rw [hsr] at hrev_le h0s
      have ha0 : a = 0 := by
        rcases List.mem_cons.mp h0s with rfl | hrest
        · rfl
        · have := (List.pairwise_cons.mp hrev_le).1 0 hrest; omega
      subst ha0
      unfold L
      rw [ht_dig]
      change t.length + 1 ≤ (Nat.digits 10 raw).length
      have h1 : t.length = (s.reverse.dropWhile (· == 0)).length := by simp [t]
      have h2 : (Nat.digits 10 raw).length = s.reverse.length := by
        rw [List.length_reverse, hperm.length_eq]
      rw [h1, h2, hsr]
      simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]
      have := length_dropWhile_zero_le rest
      omega
  · intro d hdpos hdmem
    have hds : d ∈ s.reverse := List.mem_reverse.mpr (hperm.symm.subset hdmem)
    rw [ht_dig]
    change d ∈ (s.reverse.dropWhile (· == 0)).reverse
    rw [List.mem_reverse]
    -- Since d > 0 and d ∈ s.reverse, dropWhile (· == 0) cannot drop d!
    clear ht_dig hrats ht_sub ht_lt hsort hrev_le hperm hs_lt
    generalize s.reverse = l at hds ⊢
    induction l with
    | nil => simp at hds
    | cons a rest ih =>
      rcases List.mem_cons.mp hds with rfl | hrest
      · have hne : (d == 0) = false := beq_false_of_ne (by omega)
        simp [hne]
      · by_cases ha : a = 0
        · subst ha; simp [ih hrest]
        · have hne : (a == 0) = false := beq_false_of_ne ha
          simp [hne, hrest]

def addDigits : List ℕ → List ℕ → ℕ → List ℕ × ℕ
  | [], [], c => ([], c)
  | a :: as, b :: bs, c =>
    let s := a + b + c
    let res := addDigits as bs (s / 10)
    (s % 10 :: res.1, res.2)
  | _, _, c => ([], c)

def carryCount : List ℕ → List ℕ → ℕ → ℕ
  | [], [], _ => 0
  | a :: as, b :: bs, c =>
    let s := a + b + c
    s / 10 + carryCount as bs (s / 10)
  | _, _, _ => 0

lemma addDigits_length (as bs : List ℕ) (c : ℕ) (hlen : as.length = bs.length) :
    (addDigits as bs c).1.length = as.length := by
  induction as generalizing bs c with
  | nil => cases bs <;> simp [addDigits] at hlen ⊢
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [addDigits, List.length_cons] at hlen ⊢
      rw [ih bs _ (by omega)]

lemma addDigits_lt_ten (as bs : List ℕ) (c : ℕ) (hlen : as.length = bs.length) :
    ∀ d ∈ (addDigits as bs c).1, d < 10 := by
  induction as generalizing bs c with
  | nil => cases bs <;> simp [addDigits]
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [addDigits, List.mem_cons]
      rintro d (rfl | hd)
      · omega
      · exact ih bs _ (by simp at hlen; omega) d hd

lemma addDigits_carry_le_one (as bs : List ℕ) (c : ℕ) (hlen : as.length = bs.length)
    (ha : ∀ d ∈ as, d < 10) (hb : ∀ d ∈ bs, d < 10) (hc : c ≤ 1) :
    (addDigits as bs c).2 ≤ 1 ∧ carryCount as bs c ≤ as.length := by
  induction as generalizing bs c with
  | nil =>
    cases bs with
    | nil => simp [addDigits, carryCount, hc]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have ha0 : a < 10 := ha a (List.mem_cons_self ..)
      have hb0 : b < 10 := hb b (List.mem_cons_self ..)
      have hdiv : (a + b + c) / 10 ≤ 1 := by omega
      have hrec := ih bs ((a + b + c) / 10) (by simp at hlen; omega)
        (fun d hd => ha d (List.mem_cons_of_mem _ hd))
        (fun d hd => hb d (List.mem_cons_of_mem _ hd)) hdiv
      simp only [addDigits, carryCount, List.length_cons]
      exact ⟨hrec.1, by omega⟩

lemma ofDigits_addDigits (as bs : List ℕ) (c : ℕ) (hlen : as.length = bs.length) :
    Nat.ofDigits 10 (addDigits as bs c).1 + (addDigits as bs c).2 * 10 ^ as.length =
      Nat.ofDigits 10 as + Nat.ofDigits 10 bs + c := by
  induction as generalizing bs c with
  | nil =>
    cases bs with
    | nil => simp [addDigits]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [addDigits, Nat.ofDigits_cons, List.length_cons, pow_succ']
      have hrec := ih bs ((a + b + c) / 10) (by simp at hlen; omega)
      have hmod : (a + b + c) % 10 + 10 * ((a + b + c) / 10) = a + b + c := by omega
      linarith

lemma sum_addDigits (as bs : List ℕ) (c : ℕ) (hlen : as.length = bs.length) :
    (addDigits as bs c).1.sum + (addDigits as bs c).2 + 9 * carryCount as bs c =
      as.sum + bs.sum + c := by
  induction as generalizing bs c with
  | nil =>
    cases bs with
    | nil => simp [addDigits, carryCount]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [addDigits, carryCount, List.sum_cons]
      have hrec := ih bs ((a + b + c) / 10) (by simp at hlen; omega)
      have hmod : (a + b + c) % 10 + 10 * ((a + b + c) / 10) = a + b + c := by omega
      omega

lemma raw_digits_eq_addDigits {n : ℕ} (hn : RatsNormal n) :
    let d := Nat.digits 10 n
    let raw := n + Nat.ofDigits 10 d.reverse
    let res := addDigits d d.reverse 0
    Nat.digits 10 raw = (if res.2 = 0 then res.1 else res.1 ++ [res.2]) ∧
    S (rats n) + 9 * carryCount d d.reverse 0 = 2 * S n := by
  set d := Nat.digits 10 n
  set raw := n + Nat.ofDigits 10 d.reverse
  set res := addDigits d d.reverse 0
  have hlen : d.length = d.reverse.length := by simp
  have hd_lt : ∀ x ∈ d, x < 10 := fun x hx => Nat.digits_lt_base (by norm_num) hx
  have hdr_lt : ∀ x ∈ d.reverse, x < 10 := fun x hx => hd_lt x (List.mem_reverse.mp hx)
  have hres_le : res.2 ≤ 1 := (addDigits_carry_le_one d d.reverse 0 hlen hd_lt hdr_lt (by omega)).1
  have hres_lt : ∀ x ∈ res.1, x < 10 := addDigits_lt_ten d d.reverse 0 hlen
  have hres_len : res.1.length = d.length := addDigits_length d d.reverse 0 hlen
  have hof : Nat.ofDigits 10 res.1 + res.2 * 10 ^ d.length = raw := by
    have h1 := ofDigits_addDigits d d.reverse 0 hlen
    rw [Nat.ofDigits_digits] at h1
    omega
  have hdig : Nat.digits 10 raw = (if res.2 = 0 then res.1 else res.1 ++ [res.2]) := by
    by_cases hc : res.2 = 0
    · simp only [hc, ↓reduceIte]
      have hraw : raw = Nat.ofDigits 10 res.1 := by rw [← hof, hc]; omega
      rw [hraw]
      apply Nat.digits_ofDigits 10 (by norm_num) res.1 hres_lt
      intro hne
      by_contra h0
      have hlt : Nat.ofDigits 10 res.1 < 10 ^ (res.1.length - 1) := by
        rcases List.eq_nil_or_concat res.1 with hnil | ⟨l, a, hla⟩
        · exact absurd hnil hne
        · have ha0 : a = 0 := by
            have hlast : res.1.getLast hne = a := by simp [hla]
            omega
          rw [hla, List.concat_eq_append, ha0]
          simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
          rw [Nat.ofDigits_append, Nat.ofDigits_singleton]
          have hl_lt : ∀ x ∈ l, x < 10 := fun x hx => hres_lt x (by rw [hla]; simp [hx])
          have := Nat.ofDigits_lt_base_pow_length (b := 10) (by norm_num) hl_lt
          omega
      have hn0 : 0 < n := hn.1
      have hd_ne : d ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
      have hlen_pos : 0 < d.length := List.length_pos_iff_ne_nil.mpr hd_ne
      have hge : 10 ^ (d.length - 1) ≤ n := by
        by_contra hlt_n
        push Not at hlt_n
        have hle : d.length ≤ d.length - 1 :=
          (Nat.digits_length_le_iff (b := 10) (by norm_num) n (k := d.length - 1)).mpr hlt_n
        omega
      have hraw_ge : 10 ^ (d.length - 1) ≤ raw := by omega
      rw [hres_len, ← hraw] at hlt
      omega
    · simp only [hc, ↓reduceIte]
      have hraw : raw = Nat.ofDigits 10 (res.1 ++ [res.2]) := by
        rw [Nat.ofDigits_append, Nat.ofDigits_singleton, hres_len, ← hof]
        ring
      rw [hraw]
      apply Nat.digits_ofDigits 10 (by norm_num) (res.1 ++ [res.2])
      · intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact hres_lt x hx1
        · rw [List.mem_singleton.mp hx2]; omega
      · intro _; simp [hc]
  refine ⟨hdig, ?_⟩
  have hS : S (rats n) = S raw := (@rats_digits_spec n).2.1
  have hsum : res.1.sum + res.2 + 9 * carryCount d d.reverse 0 = d.sum + d.reverse.sum + 0 :=
    sum_addDigits d d.reverse 0 hlen
  have hrev_sum : d.reverse.sum = d.sum := List.sum_reverse d
  have hraw_sum : S raw = res.1.sum + res.2 := by
    unfold S; rw [hdig]
    by_cases hc : res.2 = 0 <;> simp [hc]
  have hSn : S n = d.sum := rfl
  omega

/-! ### Part 2: Core H2 structural obstructions (zero sorry) -/

/-- No RATS-normal number containing digit 1 can gain a digit under RATS. -/
theorem no_gain_of_one_mem {y : ℕ} (hy : RatsNormal y) (h1 : 1 ∈ Nat.digits 10 y) :
    L (rats y) ≤ L y := by
  have ⟨hdig, _⟩ := raw_digits_eq_addDigits hy
  set d := Nat.digits 10 y
  set raw := y + Nat.ofDigits 10 d.reverse
  set res := addDigits d d.reverse 0
  change Nat.digits 10 raw = (if res.2 = 0 then res.1 else res.1 ++ [res.2]) at hdig
  have hlen : d.length = d.reverse.length := by simp
  have hres_len : res.1.length = d.length := addDigits_length d d.reverse 0 hlen
  have hd_lt : ∀ x ∈ d, x < 10 := fun x hx => Nat.digits_lt_base (by norm_num) hx
  have hdr_lt : ∀ x ∈ d.reverse, x < 10 := fun x hx => hd_lt x (List.mem_reverse.mp hx)
  have hres_le : res.2 ≤ 1 := (addDigits_carry_le_one d d.reverse 0 hlen hd_lt hdr_lt (by omega)).1
  have hy0 : 0 < y := hy.1
  have hd_ne : d ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  by_cases hc : res.2 = 0
  · have hraw_L : L raw = L y := by
      unfold L; rw [hdig, hc]; simp only [↓reduceIte]; exact hres_len
    have hle := (@rats_digits_spec y).2.2.1
    change L (rats y) ≤ L raw at hle
    omega
  · -- res.2 = 1, so L raw = L y + 1; we show 0 ∈ Nat.digits 10 raw so L (rats y) <= L y!
    have hraw_L : L raw = L y + 1 := by
      unfold L; rw [hdig]; simp only [hc, ↓reduceIte, List.length_append, List.length_singleton]
      exact congrArg (· + 1) hres_len
    -- Since d is sorted descending with 1 ∈ d and all digits >= 1, last digit of d is 1!
    have hlast1 : d.getLast hd_ne = 1 := by
      have hge1 : 1 ≤ d.getLast hd_ne := hy.2.2 _ (List.getLast_mem hd_ne)
      rcases List.eq_nil_or_concat d with hnil | ⟨l, a, hla⟩
      · exact absurd hnil hd_ne
      · have hlast_eq : d.getLast hd_ne = a := by simp [hla]
        rw [hlast_eq] at hge1 ⊢
        have hsort : d.Pairwise (· ≥ ·) := hy.2.1
        rw [hla, List.concat_eq_append] at h1 hsort
        rw [List.pairwise_append] at hsort
        rcases List.mem_append.mp h1 with h1l | h1a
        · have := hsort.2.2 1 h1l a (List.mem_singleton_self a); omega
        · have := List.mem_singleton.mp h1a; omega
    -- Head of d.reverse is 1; head of d is d0 < 10.
    rcases List.exists_cons_of_ne_nil hd_ne with ⟨d0, dt, hd_eq⟩
    have hd0_lt : d0 < 10 := hd_lt d0 (by rw [hd_eq]; simp)
    have her_eq : ∃ ert, d.reverse = 1 :: ert := by
      have her_ne : d.reverse ≠ [] := by simp [hd_ne]
      rcases List.exists_cons_of_ne_nil her_ne with ⟨el, ert, her⟩
      have hel1 : el = 1 := by
        have h1' : (el :: ert).head (by simp) = d.getLast hd_ne := by
          simp only [← her]; exact List.head_reverse her_ne
        simpa [hlast1] using h1'
      exact ⟨ert, hel1 ▸ her⟩
    obtain ⟨ert, her⟩ := her_eq
    by_cases hd09 : d0 = 9
    · -- LSB is (9 + 1 + 0) % 10 = 0 ∈ res.1 ⊆ Nat.digits 10 raw!
      have h0mem : 0 ∈ Nat.digits 10 raw := by
        rw [hdig]; simp only [hc, ↓reduceIte, List.mem_append]
        left
        change 0 ∈ (addDigits d d.reverse 0).1
        rw [her, hd_eq, hd09]
        simp [addDigits]
      have hdrop := (@rats_digits_spec y).2.2.2.2.1 h0mem
      change L (rats y) + 1 ≤ L raw at hdrop
      omega
    · -- d0 <= 8, so y < 2 * 10^(L-1) and rev y < 9 * 10^(L-1), wait:
      -- Specifically: last digit of d is 1, so y < 2 * 10^(L-1), and head of d is d0 <= 8 so rev y < 9 * 10^(L-1)!
      -- Even simpler: y + rev y < 2 * 10^(L-1) + 9 * 10^(L-1) = 11 * 10^(L-1), so since res.2 = 1
      -- (raw >= 10^L), raw < 11 * 10^(L-1) means the second-from-top digit of raw is 0!
      have hlen_pos : 0 < d.length := List.length_pos_iff_ne_nil.mpr hd_ne
      have hy_lt : y < 2 * 10 ^ (d.length - 1) := by
        rcases List.eq_nil_or_concat d with hnil | ⟨l, a, hla⟩
        · exact absurd hnil hd_ne
        · have ha1 : a = 1 := by
            have : d.getLast hd_ne = a := by simp [hla]
            omega
          have hl_len : l.length = d.length - 1 := by rw [hla]; simp
          have hl_lt : ∀ x ∈ l, x < 10 := fun x hx => hd_lt x (by rw [hla]; simp [hx])
          have hof_l := Nat.ofDigits_lt_base_pow_length (b := 10) (by norm_num) hl_lt
          have hy_eq : y = Nat.ofDigits 10 d := (Nat.ofDigits_digits 10 y).symm
          rw [hl_len] at hof_l
          calc y = Nat.ofDigits 10 d := hy_eq
            _ = Nat.ofDigits 10 (l ++ [1]) := by rw [hla, List.concat_eq_append, ha1]
            _ = Nat.ofDigits 10 l + 10 ^ (d.length - 1) * 1 := by
              rw [Nat.ofDigits_append, Nat.ofDigits_singleton, hl_len]
            _ < 2 * 10 ^ (d.length - 1) := by omega
      have hrev_lt : Nat.ofDigits 10 d.reverse < 9 * 10 ^ (d.length - 1) := by
        have hrev_concat : d.reverse = dt.reverse ++ [d0] := by rw [hd_eq]; simp
        have hdt_len : dt.reverse.length = d.length - 1 := by rw [hd_eq]; simp
        have hdt_lt : ∀ x ∈ dt.reverse, x < 10 := fun x hx =>
          hd_lt x (by rw [hd_eq]; right; exact List.mem_reverse.mp hx)
        have hof_dt := Nat.ofDigits_lt_base_pow_length (b := 10) (by norm_num) hdt_lt
        rw [hdt_len] at hof_dt
        rw [hrev_concat, Nat.ofDigits_append, Nat.ofDigits_singleton, hdt_len]
        have hd0_le : d0 ≤ 8 := by omega
        have : 10 ^ (d.length - 1) * d0 ≤ 8 * 10 ^ (d.length - 1) := by
          rw [mul_comm]; exact Nat.mul_le_mul_right _ hd0_le
        omega
      have hraw_lt : raw < 11 * 10 ^ (d.length - 1) := by omega
      -- Since raw = ofDigits 10 (res.1 ++ [1]) and res.1.length = d.length >= 1,
      -- the last digit of res.1 must be 0 (otherwise raw >= 10^L + 10^(L-1) = 11 * 10^(L-1))!
      have hres1_ne : res.1 ≠ [] := by intro h; rw [h] at hres_len; simp at hres_len; omega
      rcases List.eq_nil_or_concat res.1 with hnil | ⟨l, a, hla⟩
      · exact absurd hnil hres1_ne
      · have hl_len : l.length = d.length - 1 := by rw [← hres_len, hla]; simp
        have hraw_eq : raw = Nat.ofDigits 10 (l ++ [a, 1]) := by
          have h1 := (Nat.ofDigits_digits 10 raw).symm
          rw [hdig] at h1
          simp only [hc, ↓reduceIte] at h1
          have hres2 : res.2 = 1 := by omega
          rw [hres2, hla, List.concat_eq_append, List.append_assoc] at h1
          exact h1
        have ha0 : a = 0 := by
          rw [hraw_eq, Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_singleton, hl_len] at hraw_lt
          by_contra hne0
          have h11 : 11 ≤ a + 10 * 1 := by omega
          have hmul : 10 ^ (d.length - 1) * 11 ≤ 10 ^ (d.length - 1) * (a + 10 * 1) :=
            Nat.mul_le_mul_left _ h11
          rw [mul_comm] at hmul
          omega
        have h0mem : 0 ∈ Nat.digits 10 raw := by
          rw [hdig]; simp only [hc, ↓reduceIte, List.mem_append]
          left; rw [hla, List.concat_eq_append, ha0]; simp
        have hdrop := (@rats_digits_spec y).2.2.2.2.1 h0mem
        change L (rats y) + 1 ≤ L raw at hdrop
        omega

/-- In any aligned pair (L(rats y) = L y, L(rats (rats y)) = L y + 1), the flat step
y -> rats y has carry_out = 0, no 0s, and no 1s in its digit list. -/
theorem aligned_flat_no_zero_no_one {y : ℕ} (hy : RatsNormal y)
    (hL1 : L (rats y) = L y) (hL2 : L (rats (rats y)) = L y + 1) :
    let d := Nat.digits 10 y
    let res := addDigits d d.reverse 0
    res.2 = 0 ∧ 0 ∉ res.1 ∧ 1 ∉ res.1 := by
  have hy1 : RatsNormal (rats y) := by
    have hsum_pos : 0 < y + Nat.ofDigits 10 (Nat.digits 10 y).reverse := by have := hy.1; omega
    let raw0 := y + Nat.ofDigits 10 (Nat.digits 10 y).reverse
    let s0 := (Nat.digits 10 raw0).mergeSort (fun a b => decide (b ≤ a))
    have hsort0 : s0.Pairwise (· ≥ ·) := by
      have h := List.pairwise_mergeSort (l := Nat.digits 10 raw0) (le := fun a b => decide (b ≤ a))
        (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
        (fun a b => by simp; omega)
      exact h.imp (fun {a b} hab => by simp at hab; exact hab)
    let t0 := (s0.reverse.dropWhile (· == 0)).reverse
    have ht0_dig : Nat.digits 10 (rats y) = t0 := (@rats_digits_spec y).1
    have ht0_ne : t0 ≠ [] := by
      intro ht0
      have hsum0 : S (rats y) = 0 := by unfold S; rw [ht0_dig, ht0]; simp
      have hS := (@rats_digits_spec y).2.1
      have hdig_ne : Nat.digits 10 raw0 ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
      have hlast_ne : (Nat.digits 10 raw0).getLast hdig_ne ≠ 0 := Nat.getLast_digit_ne_zero 10 (by omega)
      have hlast_le : (Nat.digits 10 raw0).getLast hdig_ne ≤ (Nat.digits 10 raw0).sum :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.getLast_mem hdig_ne)
      change S (rats y) = (Nat.digits 10 raw0).sum at hS
      omega
    have ht0_sort : t0.Pairwise (· ≥ ·) := by
      have hrev_le : s0.reverse.Pairwise (· ≤ ·) := List.pairwise_reverse.mpr hsort0
      have hdrop_le : (s0.reverse.dropWhile (· == 0)).Pairwise (· ≤ ·) :=
        hrev_le.sublist (List.dropWhile_sublist _)
      exact List.pairwise_reverse.mp (by simpa [t0] using hdrop_le)
    have ht0_pos : ∀ d ∈ t0, 0 < d := by
      intro d hd
      have hlast_ne : t0.getLast ht0_ne ≠ 0 := dropWhile_zero_getLast_ne_zero ht0_ne
      have hd_ge : d ≥ t0.getLast ht0_ne := by
        rcases List.eq_nil_or_concat t0 with h | ⟨l, a, hta⟩
        · exact absurd h ht0_ne
        · have hlast_eq : t0.getLast ht0_ne = a := by simp [hta]
          rw [hlast_eq]; rw [hta, List.concat_eq_append] at hd ht0_sort
          rw [List.pairwise_append] at ht0_sort
          rcases List.mem_append.mp hd with hdl | hda
          · exact ht0_sort.2.2 d hdl a (List.mem_singleton_self a)
          · rw [List.mem_singleton.mp hda]
      omega
    have hrats_pos : 0 < rats y := by
      by_contra h0; have hz : rats y = 0 := by omega
      rw [hz] at ht0_dig; simp at ht0_dig; exact ht0_ne ht0_dig
    exact ⟨hrats_pos, ht0_dig ▸ ht0_sort, fun d hd => ht0_pos d (ht0_dig ▸ hd)⟩
  have hno1_rats : 1 ∉ Nat.digits 10 (rats y) := by
    intro h1
    have := no_gain_of_one_mem hy1 h1
    omega
  have ⟨hdig, _⟩ := raw_digits_eq_addDigits hy
  set d := Nat.digits 10 y
  set raw := y + Nat.ofDigits 10 d.reverse
  set res := addDigits d d.reverse 0
  change Nat.digits 10 raw = (if res.2 = 0 then res.1 else res.1 ++ [res.2]) at hdig
  have hlen : d.length = d.reverse.length := by simp
  have hd_lt : ∀ x ∈ d, x < 10 := fun x hx => Nat.digits_lt_base (by norm_num) hx
  have hdr_lt : ∀ x ∈ d.reverse, x < 10 := fun x hx => hd_lt x (List.mem_reverse.mp hx)
  have hres_le : res.2 ≤ 1 := (addDigits_carry_le_one d d.reverse 0 hlen hd_lt hdr_lt (by omega)).1
  have hres_len : res.1.length = d.length := addDigits_length d d.reverse 0 hlen
  have hc0 : res.2 = 0 := by
    by_contra hc
    have hc1 : res.2 = 1 := by omega
    have h1raw : 1 ∈ Nat.digits 10 raw := by rw [hdig]; simp [hc1]
    have h1rats := (@rats_digits_spec y).2.2.2.2.2 1 (by omega) h1raw
    exact hno1_rats h1rats
  have hraw_L : L raw = L y := by
    unfold L; rw [hdig, hc0]; simp only [↓reduceIte]; exact hres_len
  refine ⟨hc0, ?_, ?_⟩
  · intro h0
    have h0raw : 0 ∈ Nat.digits 10 raw := by rw [hdig, hc0]; simp only [↓reduceIte]; exact h0
    have hdrop := (@rats_digits_spec y).2.2.2.2.1 h0raw
    change L (rats y) + 1 ≤ L raw at hdrop
    omega
  · intro h1
    have h1raw : 1 ∈ Nat.digits 10 raw := by rw [hdig, hc0]; simp only [↓reduceIte]; exact h1
    exact hno1_rats ((@rats_digits_spec y).2.2.2.2.2 1 (by omega) h1raw)

/-- Last-position carry bound: for any nonempty equal-length lists as, bs,
the final carry of addDigits as bs c is >= (as.getLast + bs.getLast) / 10. -/
lemma addDigits_last_sum_lt_ten_of_carry_zero (as bs : List ℕ) (c : ℕ)
    (hlen : as.length = bs.length) (hne : as ≠ [])
    (hc0 : (addDigits as bs c).2 = 0) :
    as.getLast hne + bs.getLast (by intro h; apply hne; exact List.length_eq_zero_iff.mp (by rw [hlen, h]; rfl)) < 10 := by
  induction as generalizing bs c with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      cases as with
      | nil =>
        cases bs with
        | nil =>
          simp only [addDigits] at hc0
          simp only [List.getLast_singleton]
          omega
        | cons _ _ => simp at hlen
      | cons a' as' =>
        cases bs with
        | nil => simp at hlen
        | cons b' bs' =>
          simp only [addDigits] at hc0
          have hrec := ih (b' :: bs') ((a + b + c) / 10) (by simp only [List.length_cons] at hlen ⊢; omega) (List.cons_ne_nil _ _) hc0
          simpa using hrec

/-- Every aligned pair y (uniform OR non-uniform!) has max digit <= 8 (no digit 9),
and d.head + d.getLast <= 9. -/
theorem head_add_last_le_nine_of_aligned {y : ℕ} (hy : RatsNormal y)
    (hL1 : L (rats y) = L y) (hL2 : L (rats (rats y)) = L y + 1) :
    ∀ d ∈ Nat.digits 10 y, d ≤ 8 := by
  have ⟨hc0, _, _⟩ := aligned_flat_no_zero_no_one hy hL1 hL2
  set ds := Nat.digits 10 y
  have hne : ds ≠ [] := by
    intro h; have := Nat.digits_eq_nil_iff_eq_zero.mp h; have := hy.1; omega
  have hlt := addDigits_last_sum_lt_ten_of_carry_zero ds ds.reverse 0 (by simp) hne hc0
  have hrev_last : ds.reverse.getLast (by simp [hne]) = ds.head hne := by
    rw [List.getLast_reverse]
  rw [hrev_last] at hlt
  have hlast_pos : 0 < ds.getLast hne := hy.2.2 _ (List.getLast_mem hne)
  have hhead_le8 : ds.head hne ≤ 8 := by omega
  intro d hd
  have hsort : List.Pairwise (· ≥ ·) ds := hy.2.1
  rcases hds : ds with _ | ⟨a, t⟩
  · exact absurd hds hne
  · simp only [hds, List.head_cons] at hhead_le8
    rw [hds] at hsort hd
    rw [List.pairwise_cons] at hsort
    rcases List.mem_cons.mp hd with rfl | hdt
    · exact hhead_le8
    · have := hsort.1 d hdt; omega

/-- If carryCount as bs 0 > 0 and addDigits as bs 0 produces no 0 or 1,
then there is an index i where as[i] + bs[i] >= 12. -/
lemma exists_pair_ge_12_of_carryCount_pos (as bs : List ℕ) (hlen : as.length = bs.length)
    (hpos : 0 < carryCount as bs 0)
    (hno0 : 0 ∉ (addDigits as bs 0).1) (hno1 : 1 ∉ (addDigits as bs 0).1) :
    ∃ (i : ℕ) (hi : i < as.length), 12 ≤ as[i] + bs[i]'(by omega) := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [carryCount] at hpos
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [addDigits, List.mem_cons, not_or] at hno0 hno1
      by_cases h10 : 10 ≤ a + b
      · have hne0 : (a + b + 0) % 10 ≠ 0 := fun h => hno0.1 h.symm
        have hne1 : (a + b + 0) % 10 ≠ 1 := fun h => hno1.1 h.symm
        exact ⟨0, Nat.zero_lt_succ _, by simp only [List.getElem_cons_zero]; omega⟩
      · have hd0 : (a + b + 0) / 10 = 0 := by omega
        simp only [carryCount, hd0] at hpos
        rw [hd0] at hno0 hno1
        obtain ⟨i, hi, hge⟩ := ih bs (by simp at hlen; omega) (by omega) hno0.2 hno1.2
        exact ⟨i + 1, Nat.succ_lt_succ hi, by simpa using hge⟩

/-- If carryCount as bs c < as.length (with digits < 10 and c <= 1),
then there is an index i where as[i] + bs[i] <= 9. -/
lemma exists_pair_le_9_of_carryCount_lt (as bs : List ℕ) (c : ℕ)
    (hlen : as.length = bs.length)
    (ha : ∀ d ∈ as, d < 10) (hb : ∀ d ∈ bs, d < 10) (hc : c ≤ 1)
    (hlt : carryCount as bs c < as.length) :
    ∃ (i : ℕ) (hi : i < as.length), as[i] + bs[i]'(by omega) ≤ 9 := by
  induction as generalizing bs c with
  | nil => simp at hlt
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have ha0 : a < 10 := ha a (List.mem_cons_self ..)
      have hb0 : b < 10 := hb b (List.mem_cons_self ..)
      by_cases h9 : a + b + c < 10
      · exact ⟨0, Nat.zero_lt_succ _, by simp only [List.getElem_cons_zero]; omega⟩
      · have hd1 : (a + b + c) / 10 = 1 := by omega
        simp only [carryCount, hd1, List.length_cons] at hlt
        obtain ⟨i, hi, hle⟩ := ih bs 1 (by simp at hlen; omega)
          (fun d hd => ha d (List.mem_cons_of_mem _ hd))
          (fun d hd => hb d (List.mem_cons_of_mem _ hd)) (by omega) (by omega)
        exact ⟨i + 1, Nat.succ_lt_succ hi, by simpa using hle⟩

/-- No uniform aligned pair can have 2 * S(y) <= 5 * L(y), since S(y') >= L(y) + 1. -/
lemma no_uniform_of_two_sum_le_five_len {y : ℕ} (hy2 : RatsNormal (rats (rats y)))
    (hL2 : L (rats (rats y)) = L y + 1)
    (hu : IsUniformAligned y) :
    5 * L y < 2 * S y := by
  have hge : L (rats (rats y)) ≤ S (rats (rats y)) := by
    have hpos : ∀ d ∈ Nat.digits 10 (rats (rats y)), 1 ≤ d :=
      fun d hd => hy2.2.2 d hd
    have := List.sum_le_sum (l := Nat.digits 10 (rats (rats y))) (f := fun _ => 1) (g := id)
      (fun d hd => hpos d hd)
    simpa [L, S] using this
  have h1 := hu.1
  have h2 := hu.2
  omega

/-- For any positive integer y, rats y is in RATS normal form. -/
lemma rats_normal_of_pos {y : ℕ} (hy : 0 < y) : RatsNormal (rats y) := by
  have hsum_pos : 0 < y + Nat.ofDigits 10 (Nat.digits 10 y).reverse := by omega
  let raw0 := y + Nat.ofDigits 10 (Nat.digits 10 y).reverse
  let s0 := (Nat.digits 10 raw0).mergeSort (fun a b => decide (b ≤ a))
  have hsort0 : s0.Pairwise (· ≥ ·) := by
    have h := List.pairwise_mergeSort (l := Nat.digits 10 raw0) (le := fun a b => decide (b ≤ a))
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; omega)
    exact h.imp (fun {a b} hab => by simp at hab; exact hab)
  let t0 := (s0.reverse.dropWhile (· == 0)).reverse
  have ht0_dig : Nat.digits 10 (rats y) = t0 := (@rats_digits_spec y).1
  have ht0_ne : t0 ≠ [] := by
    intro ht0
    have hsum0 : S (rats y) = 0 := by unfold S; rw [ht0_dig, ht0]; simp
    have hS := (@rats_digits_spec y).2.1
    have hdig_ne : Nat.digits 10 raw0 ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    have hlast_ne : (Nat.digits 10 raw0).getLast hdig_ne ≠ 0 := Nat.getLast_digit_ne_zero 10 (by omega)
    have hlast_le : (Nat.digits 10 raw0).getLast hdig_ne ≤ (Nat.digits 10 raw0).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.getLast_mem hdig_ne)
    change S (rats y) = (Nat.digits 10 raw0).sum at hS
    omega
  have ht0_sort : t0.Pairwise (· ≥ ·) := by
    have hrev_le : s0.reverse.Pairwise (· ≤ ·) := List.pairwise_reverse.mpr hsort0
    have hdrop_le : (s0.reverse.dropWhile (· == 0)).Pairwise (· ≤ ·) :=
      hrev_le.sublist (List.dropWhile_sublist _)
    exact List.pairwise_reverse.mp (by simpa [t0] using hdrop_le)
  have ht0_pos : ∀ d ∈ t0, 0 < d := by
    intro d hd
    have hlast_ne : t0.getLast ht0_ne ≠ 0 := dropWhile_zero_getLast_ne_zero ht0_ne
    have hd_ge : d ≥ t0.getLast ht0_ne := by
      rcases List.eq_nil_or_concat t0 with h | ⟨l, a, hta⟩
      · exact absurd h ht0_ne
      · have hlast_eq : t0.getLast ht0_ne = a := by simp [hta]
        rw [hlast_eq]; rw [hta, List.concat_eq_append] at hd ht0_sort
        rw [List.pairwise_append] at ht0_sort
        rcases List.mem_append.mp hd with hdl | hda
        · exact ht0_sort.2.2 d hdl a (List.mem_singleton_self a)
        · rw [List.mem_singleton.mp hda]
    omega
  have hrats_pos : 0 < rats y := by
    by_contra h0; have hz : rats y = 0 := by omega
    rw [hz] at ht0_dig; simp at ht0_dig; exact ht0_ne ht0_dig
  exact ⟨hrats_pos, ht0_dig ▸ ht0_sort, fun d hd => ht0_pos d (ht0_dig ▸ hd)⟩

/-- Splitting addDigits and carryCount at any prefix length k <= as.length. -/
lemma addDigits_split (as bs : List ℕ) (c k : ℕ) (hlen : as.length = bs.length) (hk : k ≤ as.length) :
    let pref := addDigits (as.take k) (bs.take k) c
    let suff := addDigits (as.drop k) (bs.drop k) pref.2
    (addDigits as bs c).1 = pref.1 ++ suff.1 ∧
    (addDigits as bs c).2 = suff.2 ∧
    carryCount as bs c = carryCount (as.take k) (bs.take k) c + carryCount (as.drop k) (bs.drop k) pref.2 := by
  induction k generalizing as bs c with
  | zero =>
    simp [addDigits, carryCount]
  | succ k ih =>
    rcases as with _ | ⟨a, as⟩
    · simp at hk
    rcases bs with _ | ⟨b, bs⟩
    · simp at hlen
    simp only [List.take_succ_cons, List.drop_succ_cons, addDigits, carryCount]
    have hrec := ih as bs ((a + b + c) / 10) (by simp at hlen; omega) (by simp at hk; omega)
    rcases hrec with ⟨h1, h2, h3⟩
    refine ⟨?_, h2, ?_⟩
    · simp only [h1, List.cons_append]
    · omega

/-- If every pair sum is <= 9 and incoming carry is 0, addDigits has 0 carries and outputs exact sums. -/
lemma addDigits_zero_carry_seg (as bs : List ℕ) (hlen : as.length = bs.length)
    (hle : ∀ (i : ℕ) (hi : i < as.length), as[i] + bs[i]'(by omega) ≤ 9) :
    (addDigits as bs 0).2 = 0 ∧
    carryCount as bs 0 = 0 ∧
    ∀ d ∈ (addDigits as bs 0).1, ∃ (i : ℕ) (hi : i < as.length), d = as[i] + bs[i]'(by omega) := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => simp [addDigits, carryCount]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have h0 : a + b ≤ 9 := by simpa using hle 0 (Nat.zero_lt_succ _)
      have hd0 : (a + b + 0) / 10 = 0 := by omega
      have hm0 : (a + b + 0) % 10 = a + b := by omega
      have hrec := ih bs (by simp at hlen; omega) (fun i hi => by
        simpa using hle (i + 1) (Nat.succ_lt_succ hi))
      rcases hrec with ⟨hc, hcc, hmem⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [addDigits, hd0]; exact hc
      · simp only [carryCount, hd0]; omega
      · intro d hd
        simp only [addDigits, hd0, hm0, List.mem_cons] at hd
        rcases hd with rfl | hdt
        · exact ⟨0, Nat.zero_lt_succ _, by simp⟩
        · obtain ⟨i, hi, heq⟩ := hmem d hdt
          exact ⟨i + 1, Nat.succ_lt_succ hi, by simpa using heq⟩

/-- If every pair sum is >= 10 (with digits < 10) on a nonempty segment, every position carries. -/
lemma addDigits_full_carry_seg (as bs : List ℕ) (c : ℕ) (hlen : as.length = bs.length)
    (hne : as ≠ []) (hc : c ≤ 1)
    (ha : ∀ d ∈ as, d < 10) (hb : ∀ d ∈ bs, d < 10)
    (hge : ∀ (i : ℕ) (hi : i < as.length), 10 ≤ as[i] + bs[i]'(by omega)) :
    (addDigits as bs c).2 = 1 ∧
    carryCount as bs c = as.length ∧
    ∀ d ∈ (addDigits as bs c).1, ∃ (i : ℕ) (hi : i < as.length), d ≤ as[i] + bs[i]'(by omega) + 1 - 10 := by
  induction as generalizing bs c with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have ha0 : a < 10 := ha a (List.mem_cons_self ..)
      have hb0 : b < 10 := hb b (List.mem_cons_self ..)
      have h0 : 10 ≤ a + b := by simpa using hge 0 (Nat.zero_lt_succ _)
      have hd1 : (a + b + c) / 10 = 1 := by omega
      have hm1 : (a + b + c) % 10 = a + b + c - 10 := by omega
      cases as with
      | nil =>
        cases bs with
        | nil =>
          refine ⟨by simp [addDigits, hd1], by simp [carryCount, hd1], ?_⟩
          intro d hd
          simp only [addDigits, hd1, hm1, List.mem_singleton] at hd
          exact ⟨0, Nat.zero_lt_succ _, by simp; omega⟩
        | cons _ _ => simp at hlen
      | cons a' as' =>
        have hrec := ih bs 1 (Nat.succ.inj hlen) (List.cons_ne_nil _ _) (by omega)
          (fun d hd => ha d (List.mem_cons_of_mem _ hd))
          (fun d hd => hb d (List.mem_cons_of_mem _ hd))
          (fun i hi => by simpa using hge (i + 1) (Nat.succ_lt_succ hi))
        rcases hrec with ⟨hc', hcc', hmem'⟩
        refine ⟨?_, ?_, ?_⟩
        · simp only [addDigits, hd1]; exact hc'
        · simp only [carryCount, hd1, List.length_cons] at hcc' ⊢; omega
        · intro d hd
          simp only [addDigits, hd1, hm1, List.mem_cons] at hd
          rcases hd with rfl | hdt
          · exact ⟨0, Nat.zero_lt_succ _, by simp; omega⟩
          · obtain ⟨i, hi, hle⟩ := hmem' d hdt
            exact ⟨i + 1, Nat.succ_lt_succ hi, by simpa using hle⟩

/-- If `carryCount as bs 0 = 0`, then `addDigits as bs 0` has outgoing carry `0` and
outputs the exact digitwise sum `as[i] + bs[i]` at every index `i < as.length`. -/
lemma addDigits_zero_carryCount_spec (as bs : List ℕ) (hlen : as.length = bs.length)
    (hcc : carryCount as bs 0 = 0) :
    (addDigits as bs 0).2 = 0 ∧
    ∀ (i : ℕ) (hi : i < as.length),
      (addDigits as bs 0).1[i]'(by rw [addDigits_length _ _ _ hlen]; exact hi) =
      as[i]'hi + bs[i]'(by omega) := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => exact ⟨by simp [addDigits], fun i hi => by simp at hi⟩
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hdiv0 : (a + b + 0) / 10 = 0 := by
        simp only [carryCount] at hcc; omega
      have hcc_tail : carryCount as bs 0 = 0 := by
        simp only [carryCount, hdiv0] at hcc; omega
      have hrec := ih bs (Nat.succ.inj hlen) hcc_tail
      refine ⟨?_, ?_⟩
      · simp only [addDigits, hdiv0]; exact hrec.1
      · intro i hi
        cases i with
        | zero =>
          simp only [addDigits, hdiv0, List.getElem_cons_zero]
          omega
        | succ j =>
          simp only [addDigits, hdiv0, List.getElem_cons_succ]
          exact hrec.2 j (Nat.lt_of_succ_lt_succ hi)

/-- If `carryCount as bs c = as.length` (with digits `< 10` and `c ≤ 1`), then every position
carries and `(addDigits as bs c).1[i] = as[i] + bs[i] + (if i = 0 then c else 1) - 10`. -/
lemma addDigits_full_carryCount_spec (as bs : List ℕ) (c : ℕ) (hlen : as.length = bs.length)
    (ha : ∀ d ∈ as, d < 10) (hb : ∀ d ∈ bs, d < 10) (hc : c ≤ 1)
    (hcc : carryCount as bs c = as.length) :
    (addDigits as bs c).2 = (if as = [] then c else 1) ∧
    ∀ (i : ℕ) (hi : i < as.length),
      10 ≤ as[i]'hi + bs[i]'(by omega) + (if i = 0 then c else 1) ∧
      (addDigits as bs c).1[i]'(by rw [addDigits_length _ _ _ hlen]; exact hi) =
        as[i]'hi + bs[i]'(by omega) + (if i = 0 then c else 1) - 10 := by
  induction as generalizing bs c with
  | nil =>
    cases bs with
    | nil => exact ⟨by simp [addDigits], fun i hi => by simp at hi⟩
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have ha0 : a < 10 := ha a (List.mem_cons_self ..)
      have hb0 : b < 10 := hb b (List.mem_cons_self ..)
      have hcc_tail_le : carryCount as bs ((a + b + c) / 10) ≤ as.length :=
        (addDigits_carry_le_one as bs ((a + b + c) / 10) (Nat.succ.inj hlen)
          (fun d hd => ha d (List.mem_cons_of_mem _ hd))
          (fun d hd => hb d (List.mem_cons_of_mem _ hd)) (by omega)).2
      have hdiv1 : (a + b + c) / 10 = 1 := by
        simp only [carryCount, List.length_cons] at hcc; omega
      have hcc_tail : carryCount as bs 1 = as.length := by
        simp only [carryCount, hdiv1, List.length_cons] at hcc; omega
      have hrec := ih bs 1 (Nat.succ.inj hlen)
        (fun d hd => ha d (List.mem_cons_of_mem _ hd))
        (fun d hd => hb d (List.mem_cons_of_mem _ hd)) (by omega) hcc_tail
      refine ⟨?_, ?_⟩
      · simp only [addDigits, hdiv1, reduceCtorEq, ↓reduceIte]
        rw [hrec.1]; split_ifs <;> rfl
      · intro i hi
        cases i with
        | zero =>
          simp only [addDigits, hdiv1, List.getElem_cons_zero, ↓reduceIte]
          omega
        | succ j =>
          simp only [addDigits, hdiv1, List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
          have h := hrec.2 j (Nat.lt_of_succ_lt_succ hi)
          by_cases hj0 : j = 0 <;> simp [hj0] at h ⊢ <;> exact h

/-- Helper: on a full-carry segment where every pair sums to `≥ 10` and NO pair sums to `11`,
`addDigits` outputs at most `1 - c` copies of digit `2`. -/
lemma addDigits_full_carry_no_sum11_count_two (as bs : List ℕ) (c : ℕ) (hlen : as.length = bs.length)
    (hc : c ≤ 1) (ha : ∀ d ∈ as, d < 10) (hb : ∀ d ∈ bs, d < 10)
    (hge : ∀ (i : ℕ) (hi : i < as.length), 10 ≤ as[i] + bs[i]'(by omega))
    (hne11 : ∀ (i : ℕ) (hi : i < as.length), as[i] + bs[i]'(by omega) ≠ 11) :
    (addDigits as bs c).1.count 2 ≤ 1 - c := by
  induction as generalizing bs c with
  | nil =>
    cases bs with
    | nil => simp [addDigits]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have ha0 : a < 10 := ha a (List.mem_cons_self ..)
      have hb0 : b < 10 := hb b (List.mem_cons_self ..)
      have h0 : 10 ≤ a + b := by simpa using hge 0 (Nat.zero_lt_succ _)
      have h11 : a + b ≠ 11 := by simpa using hne11 0 (Nat.zero_lt_succ _)
      have hd1 : (a + b + c) / 10 = 1 := by omega
      have hrec := ih bs 1 (Nat.succ.inj hlen) (by omega)
        (fun d hd => ha d (List.mem_cons_of_mem _ hd))
        (fun d hd => hb d (List.mem_cons_of_mem _ hd))
        (fun i hi => by simpa using hge (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi => by simpa using hne11 (i + 1) (Nat.succ_lt_succ hi))
      simp only [addDigits, hd1, List.count_cons]
      have hrec0 : (addDigits as bs 1).1.count 2 = 0 := by omega
      rw [hrec0]
      by_cases hc0 : c = 0
      · subst hc0
        have : (if ((a + b + 0) % 10 == 2) then 1 else 0) ≤ 1 := by split_ifs <;> omega
        omega
      · have hc1 : c = 1 := by omega
        subst hc1
        have hne2 : (a + b + 1) % 10 ≠ 2 := by omega
        simp [hne2]

set_option maxHeartbeats 600000 in
/-- Exact structure theorem for any non-uniform aligned flat step (F or B):
there is a symmetric boundary 1 <= p with 2*p + 1 <= L y such that:
- carryCount = L y - 2 * p (all carries occur in the middle block [p, L - 1 - p]),
- ds[p] <= 7, and
- 6 ∉ Nat.digits 10 (rats y)! -/
theorem flat_nonunif_exact_structure {y : ℕ} (hy : RatsNormal y)
    (hL1 : L (rats y) = L y) (hL2 : L (rats (rats y)) = L y + 1)
    (hnu : S (rats y) ≠ 2 * S y) :
    ∃ p : ℕ, 1 ≤ p ∧ 2 * p + 1 ≤ L y ∧
      carryCount (Nat.digits 10 y) (Nat.digits 10 y).reverse 0 = L y - 2 * p ∧
      3 ∉ Nat.digits 10 y ∧ 4 ∉ Nat.digits 10 y ∧
      6 ∉ Nat.digits 10 (rats y) ∧
      (∀ hp1 : p - 1 < (Nat.digits 10 y).length, (Nat.digits 10 y)[p - 1]'hp1 ≤ 7) ∧
      (5 ∉ Nat.digits 10 y → (Nat.digits 10 (rats y)).count 2 ≤ 1) ∧
      (5 ∈ Nat.digits 10 y → 8 ∈ Nat.digits 10 (rats y)) ∧
      (5 ∈ Nat.digits 10 y → 7 ∉ Nat.digits 10 (rats y)) ∧
      (2 ∈ Nat.digits 10 y → 6 ∈ Nat.digits 10 y) ∧
      (∀ hL1p : (Nat.digits 10 y).length - 1 - p < (Nat.digits 10 y).length,
        5 ≤ (Nat.digits 10 y)[(Nat.digits 10 y).length - 1 - p]'hL1p) := by
  have ⟨hc0, hno0, hno1⟩ := aligned_flat_no_zero_no_one hy hL1 hL2
  have ⟨hdig_raw, hcarry⟩ := raw_digits_eq_addDigits hy
  set ds := Nat.digits 10 y
  have hsort : ds.Pairwise (· ≥ ·) := hy.2.1
  have hpos : ∀ d ∈ ds, 0 < d := hy.2.2
  have hlt10 : ∀ d ∈ ds, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hcc_pos : 0 < carryCount ds ds.reverse 0 := by omega
  obtain ⟨i0, hi0, hge12_0⟩ := exists_pair_ge_12_of_carryCount_pos ds ds.reverse (by simp) hcc_pos hno0 hno1
  have hex : ∃ i : ℕ, ∃ hi : i < ds.length, 10 ≤ ds[i] + ds.reverse[i]'(by simp; omega) :=
    ⟨i0, hi0, by omega⟩
  classical
  let p := Nat.find hex
  have hp_spec : ∃ hi : p < ds.length, 10 ≤ ds[p] + ds.reverse[p]'(by simp; omega) := Nat.find_spec hex
  obtain ⟨hp_lt, hp_ge10⟩ := hp_spec
  have hp_min : ∀ j < p, ∀ hj : j < ds.length, ds[j] + ds.reverse[j]'(by simp; omega) ≤ 9 := by
    intro j hj hjl
    by_contra h
    exact Nat.find_min hex hj ⟨hjl, by omega⟩
  have hrev : ∀ (j : ℕ) (hj : j < ds.length), ds.reverse[j]'(by simp; omega) = ds[ds.length - 1 - j]'(by omega) :=
    fun j hj => by rw [List.getElem_reverse]
  -- p >= 1 since ds[0] + ds[L-1] <= 9 (by hc0)
  have hne : ds ≠ [] := by intro h; rw [h] at hp_lt; simp at hp_lt
  have h0_lt10 : ds[0]'(by omega) + ds[ds.length - 1]'(by omega) < 10 := by
    have hlt := addDigits_last_sum_lt_ten_of_carry_zero ds ds.reverse 0 (by simp) hne hc0
    have h1 : ds.getLast hne = ds[ds.length - 1]'(by omega) := List.getLast_eq_getElem hne
    have h2 : ds.reverse.getLast (by simp [hne]) = ds[0]'(by omega) := by
      rw [List.getLast_reverse, List.head_eq_getElem_zero]
    omega
  have hp_ge1 : 1 ≤ p := by
    by_contra hp0
    have hpz : p = 0 := by omega
    rw [hrev p hp_lt] at hp_ge10
    have h1 : ds[p]'hp_lt = ds[0]'(by omega) := by congr 1
    have h2 : ds[ds.length - 1 - p]'(by omega) = ds[ds.length - 1]'(by omega) := by congr 1; omega
    omega
  -- 2 * p + 1 <= ds.length (by minimality of p and palindromic symmetry)
  have hp_sym : 2 * p + 1 ≤ ds.length := by
    by_contra hgt
    have hlt : ds.length - 1 - p < p := by omega
    have h9 := hp_min (ds.length - 1 - p) hlt (by omega)
    rw [hrev p hp_lt] at hp_ge10
    rw [hrev (ds.length - 1 - p) (by omega)] at h9
    have hidx : ds.length - 1 - (ds.length - 1 - p) = p := by omega
    have heq : ds[ds.length - 1 - (ds.length - 1 - p)]'(by omega) = ds[p]'hp_lt := by congr 1
    omega
  -- Split at p: prefix [0..p-1] has 0 carries!
  have hsp1 := addDigits_split ds ds.reverse 0 p (by simp) (by omega)
  have hpref1 := addDigits_zero_carry_seg (ds.take p) (ds.reverse.take p)
    (by simp) (fun j hj => by
      have hjl : j < p := by simp at hj; omega
      have h1 : (ds.take p)[j]'hj = ds[j]'(by omega) := List.getElem_take
      have h2 : (ds.reverse.take p)[j]'(by simp; omega) = ds.reverse[j]'(by simp; omega) := List.getElem_take
      rw [h1, h2]
      exact hp_min j hjl (by omega))
  -- At index p, incoming carry is 0, so ds[p] + ds[L-1-p] >= 12 (since 0, 1 ∉ res.1)
  have hp_ge12 : 12 ≤ ds[p]'hp_lt + ds[ds.length - 1 - p]'(by omega) := by
    have htake_p : (ds.drop p) = ds[p]'hp_lt :: ds.drop (p + 1) := List.drop_eq_getElem_cons hp_lt
    have htake_r : (ds.reverse.drop p) = ds.reverse[p]'(by simp; omega) :: ds.reverse.drop (p + 1) :=
      List.drop_eq_getElem_cons (by simp; omega)
    have hmem_p : (ds[p]'hp_lt + ds.reverse[p]'(by simp; omega) + 0) % 10 ∈ (addDigits ds ds.reverse 0).1 := by
      rw [hsp1.1, hpref1.1, htake_p, htake_r]
      simp [addDigits]
    rw [hrev p hp_lt] at hmem_p hp_ge10
    have hne0 : (ds[p]'hp_lt + ds[ds.length - 1 - p]'(by omega) + 0) % 10 ≠ 0 := by
      intro h; rw [h] at hmem_p; exact hno0 hmem_p
    have hne1 : (ds[p]'hp_lt + ds[ds.length - 1 - p]'(by omega) + 0) % 10 ≠ 1 := by
      intro h; rw [h] at hmem_p; exact hno1 hmem_p
    have ha10 := hlt10 _ (List.getElem_mem hp_lt)
    have hb10 := hlt10 _ (List.getElem_mem (show ds.length - 1 - p < ds.length by omega))
    omega
  -- Now split ds.drop p at L - 2*p (the middle block [p, L-1-p])!
  have hge_idx : ∀ i j (hi : i < ds.length) (hj : j < ds.length), i ≤ j → ds[j] ≤ ds[i] := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsort i j hi hj hlt
  have hdp_ge6 : 6 ≤ ds[p]'hp_lt := by
    have hle := hge_idx p (ds.length - 1 - p) hp_lt (by omega) (by omega)
    omega
  -- Show ds[p-1] + ds[L-p] <= 8 (since at L-p incoming carry is 1 and 0 ∉ res.1!)
  -- First show middle block [p, L-1-p] has all pair sums >= 10!
  -- Wait: ds[p] <= 8 (head_add_last_le_nine_of_aligned), so ds[L-1-p] >= 4.
  -- Actually let's check: for j in [p, L-1-p], ds[j] >= ds[L-1-p] and ds[L-1-j] >= ds[L-1-p].
  -- Could ds[L-1-p] = 4? If ds[L-1-p] = 4, then ds[p] = 8, so ds[p-1] = 8, so ds[p-1] + ds[L-p] >= 9!
  -- Wait: ds[p-1] + ds[L-p] <= 9, and if ds[p-1] = 8, ds[L-p] = 1, so ds[L-p] + ds[p-1] = 9!
  -- We need c_{L-p} = 1! Even if ds[L-1-p] = 4, at position L-1-p itself, ds[L-1-p] + ds[p] >= 12,
  -- so c_{L-p} = (ds[L-1-p] + ds[p] + c_{L-1-p}) / 10 = 1 AUTOMATICALLY!
  have hc_Lp : (addDigits (ds.take (ds.length - p)) (ds.reverse.take (ds.length - p)) 0).2 = 1 := by
    have hspL := addDigits_split (ds.take (ds.length - p)) (ds.reverse.take (ds.length - p)) 0 (ds.length - p - 1)
      (by simp) (by simp)
    rw [hspL.2.1]
    have hdrop1 : (ds.take (ds.length - p)).drop (ds.length - p - 1) = [ds[ds.length - 1 - p]'(by omega)] := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      have hnil : ((ds.take (ds.length - p)).drop (ds.length - p - 1 + 1)) = [] := by
        rw [List.drop_eq_nil_iff]; simp; omega
      rw [hnil]; congr 1
      rw [List.getElem_take]; congr 1; omega
    have hdrop2 : (ds.reverse.take (ds.length - p)).drop (ds.length - p - 1) = [ds[p]'hp_lt] := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      have hnil : ((ds.reverse.take (ds.length - p)).drop (ds.length - p - 1 + 1)) = [] := by
        rw [List.drop_eq_nil_iff]; simp; omega
      rw [hnil]; congr 1
      rw [List.getElem_take, hrev (ds.length - p - 1) (by omega)]
      congr 1; omega
    rw [hdrop1, hdrop2]
    simp only [addDigits]
    have ha10 := hlt10 _ (List.getElem_mem hp_lt)
    have hb10 := hlt10 _ (List.getElem_mem (show ds.length - 1 - p < ds.length by omega))
    have hcle : (addDigits ((ds.take (ds.length - p)).take (ds.length - p - 1))
        ((ds.reverse.take (ds.length - p)).take (ds.length - p - 1)) 0).2 ≤ 1 :=
      (addDigits_carry_le_one _ _ 0 (by simp)
        (fun d hd => hlt10 d (List.mem_of_mem_take (List.mem_of_mem_take hd)))
        (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_take (List.mem_of_mem_take hd))))
        (by omega)).1
    omega
  -- Now at index L - p, incoming carry is 1, so ds[L-p] + ds[p-1] <= 8 (since 0 ∉ res.1 and <= 9)!
  have hsp_Lp := addDigits_split ds ds.reverse 0 (ds.length - p) (by simp) (by omega)
  have hLp_le8 : ds[p - 1]'(by omega) + ds[ds.length - p]'(by omega) ≤ 8 := by
    have h9 := hp_min (p - 1) (by omega) (by omega)
    rw [hrev (p - 1) (by omega)] at h9
    have hidx : ds.length - 1 - (p - 1) = ds.length - p := by omega
    have h9' : ds[p - 1]'(by omega) + ds[ds.length - p]'(by omega) ≤ 9 := by
      have : ds[ds.length - 1 - (p - 1)]'(by omega) = ds[ds.length - p]'(by omega) := by congr 1
      omega
    have hmem_Lp : (ds[ds.length - p]'(by omega) + ds[p - 1]'(by omega) + 1) % 10 ∈ (addDigits ds ds.reverse 0).1 := by
      rw [hsp_Lp.1, hc_Lp]
      have hd1 : ds.drop (ds.length - p) = ds[ds.length - p]'(by omega) :: ds.drop (ds.length - p + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have hd2 : ds.reverse.drop (ds.length - p) = ds[p - 1]'(by omega) :: ds.reverse.drop (ds.length - p + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega), hrev (ds.length - p) (by omega)]
        congr 1; congr 1; omega
      rw [hd1, hd2]; simp [addDigits]
    have hne0 : (ds[ds.length - p]'(by omega) + ds[p - 1]'(by omega) + 1) % 10 ≠ 0 :=
      fun h => hno0 (h ▸ hmem_Lp)
    omega
  -- Therefore ds[p] <= ds[p-1] <= 7, and ds[L-1-p] >= 5!
  have hdp_le7 : ds[p]'hp_lt ≤ 7 := by
    have h1 := hge_idx (p - 1) p (by omega) hp_lt (by omega)
    have h2 : 1 ≤ ds[ds.length - p]'(by omega) := hpos _ (List.getElem_mem _)
    omega
  have hdLp_ge5 : 5 ≤ ds[ds.length - 1 - p]'(by omega) := by omega
  -- Now middle block (ds.drop p).take (L - 2*p) has all pairs >= 10!
  set mid_len := ds.length - 2 * p
  have hsp_mid := addDigits_split (ds.drop p) (ds.reverse.drop p) 0 mid_len (by simp) (by simp; omega)
  have hmid := addDigits_full_carry_seg ((ds.drop p).take mid_len) ((ds.reverse.drop p).take mid_len) 0
    (by simp) (by intro h; have := congrArg List.length h; simp [mid_len] at this; omega) (by omega)
    (fun d hd => hlt10 d (List.mem_of_mem_drop (List.mem_of_mem_take hd)))
    (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take hd))))
    (fun j hj => by
      have hjl : j < mid_len := by simp at hj; omega
      have h1 : ((ds.drop p).take mid_len)[j]'hj = ds[p + j]'(by omega) := by
        rw [List.getElem_take, List.getElem_drop]
      have h2 : ((ds.reverse.drop p).take mid_len)[j]'(by simp; omega) = ds[ds.length - 1 - (p + j)]'(by omega) := by
        rw [List.getElem_take, List.getElem_drop, hrev (p + j) (by omega)]
      rw [h1, h2]
      have ha5 := hge_idx (p + j) (ds.length - 1 - p) (by omega) (by omega) (by omega)
      have hb5 := hge_idx (ds.length - 1 - (p + j)) (ds.length - 1 - p) (by omega) (by omega) (by omega)
      omega)
  -- And tail ds.drop (L - p) = head (L-p, carry 1 -> carry 0, digit in {8,9}) :: rest (carry 0, all pairs <= 9, digits >= 7)
  have hd1 : ds.drop (ds.length - p) = ds[ds.length - p]'(by omega) :: ds.drop (ds.length - p + 1) :=
    List.drop_eq_getElem_cons (by omega)
  have hd2 : ds.reverse.drop (ds.length - p) = ds[p - 1]'(by omega) :: ds.reverse.drop (ds.length - p + 1) := by
    rw [List.drop_eq_getElem_cons (by simp; omega), hrev (ds.length - p) (by omega)]
    congr 1; congr 1; omega
  have htail_rest := addDigits_zero_carry_seg (ds.drop (ds.length - p + 1)) (ds.reverse.drop (ds.length - p + 1))
    (by simp) (fun j hj => by
      have hjl : ds.length - p + 1 + j < ds.length := by simp at hj; omega
      have h1 : (ds.drop (ds.length - p + 1))[j]'hj = ds[ds.length - p + 1 + j]'hjl := List.getElem_drop
      have h2 : (ds.reverse.drop (ds.length - p + 1))[j]'(by simp; omega) = ds[p - 2 - j]'(by omega) := by
        rw [List.getElem_drop, hrev (ds.length - p + 1 + j) hjl]
        congr 1; omega
      rw [h1, h2]
      have h9 := hp_min (p - 2 - j) (by omega) (by omega)
      rw [hrev (p - 2 - j) (by omega)] at h9
      have hidx : ds.length - 1 - (p - 2 - j) = ds.length - p + 1 + j := by omega
      have heq : ds[ds.length - 1 - (p - 2 - j)]'(by omega) = ds[ds.length - p + 1 + j]'hjl := by congr 1
      omega)
  -- Compute carryCount = L - 2*p
  have hcc_eq : carryCount ds ds.reverse 0 = ds.length - 2 * p := by
    rw [hsp1.2.2, hpref1.1, hpref1.2.1, hsp_mid.2.2, hmid.1, hmid.2.1]
    have hdrop_eq1 : (ds.drop p).drop mid_len = ds.drop (ds.length - p) := by
      rw [List.drop_drop]; congr 1; omega
    have hdrop_eq2 : (ds.reverse.drop p).drop mid_len = ds.reverse.drop (ds.length - p) := by
      rw [List.drop_drop]; congr 1; omega
    rw [hdrop_eq1, hdrop_eq2, hd1, hd2]
    have hc_out0 : (ds[ds.length - p]'(by omega) + ds[p - 1]'(by omega) + 1) / 10 = 0 := by omega
    simp only [carryCount, hc_out0, htail_rest.2.1, List.length_take, List.length_drop]
    omega
  -- Show 6 ∉ (addDigits ds ds.reverse 0).1, hence 6 ∉ Nat.digits 10 (rats y)!
  have hno6_res : 6 ∉ (addDigits ds ds.reverse 0).1 := by
    rw [hsp1.1, hpref1.1, hsp_mid.1, hmid.1]
    have hdrop_eq1 : (ds.drop p).drop mid_len = ds.drop (ds.length - p) := by
      rw [List.drop_drop]; congr 1; omega
    have hdrop_eq2 : (ds.reverse.drop p).drop mid_len = ds.reverse.drop (ds.length - p) := by
      rw [List.drop_drop]; congr 1; omega
    rw [hdrop_eq1, hdrop_eq2, hd1, hd2]
    have hc_out0 : (ds[ds.length - p]'(by omega) + ds[p - 1]'(by omega) + 1) / 10 = 0 := by omega
    simp only [addDigits, hc_out0, List.mem_append, List.mem_cons, not_or]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Prefix [0..p-1]: every digit >= ds[p-1] + 1 >= 7
      intro h6
      obtain ⟨j, hj, heq⟩ := hpref1.2.2 6 h6
      have hjl : j < p := by simp at hj; omega
      have h1 : (ds.take p)[j]'hj = ds[j]'(by omega) := List.getElem_take
      have h2 : (ds.reverse.take p)[j]'(by simp; omega) = ds[ds.length - 1 - j]'(by omega) := by
        rw [List.getElem_take, hrev j (by omega)]
      rw [h1, h2] at heq
      have hge6 := hge_idx j p (by omega) hp_lt (by omega)
      have hge1 := hpos _ (List.getElem_mem (show ds.length - 1 - j < ds.length by omega))
      omega
    · -- Middle [p..L-1-p]: every digit <= 7 + 7 + 1 - 10 = 5
      intro h6
      obtain ⟨j, hj, hle⟩ := hmid.2.2 6 h6
      have hjl : j < mid_len := by simp at hj; omega
      have h1 : ((ds.drop p).take mid_len)[j]'hj = ds[p + j]'(by omega) := by
        rw [List.getElem_take, List.getElem_drop]
      have h2 : ((ds.reverse.drop p).take mid_len)[j]'(by simp; omega) = ds[ds.length - 1 - (p + j)]'(by omega) := by
        rw [List.getElem_take, List.getElem_drop, hrev (p + j) (by omega)]
      rw [h1, h2] at hle
      have ha7 := hge_idx p (p + j) hp_lt (by omega) (by omega)
      have hb7 := hge_idx p (ds.length - 1 - (p + j)) hp_lt (by omega) (by omega)
      omega
    · -- Position L - p: digit = ds[L-p] + ds[p-1] + 1 >= 1 + 6 + 1 = 8
      have hge6 := hge_idx (p - 1) p (by omega) hp_lt (by omega)
      have hge1 := hpos _ (List.getElem_mem (show ds.length - p < ds.length by omega))
      omega
    · -- Tail [L-p+1..L-1]: every digit >= 1 + 6 = 7
      intro h6
      obtain ⟨j, hj, heq⟩ := htail_rest.2.2 6 h6
      have hjl : ds.length - p + 1 + j < ds.length := by simp at hj; omega
      have h1 : (ds.drop (ds.length - p + 1))[j]'hj = ds[ds.length - p + 1 + j]'hjl := List.getElem_drop
      have h2 : (ds.reverse.drop (ds.length - p + 1))[j]'(by simp; omega) = ds[p - 2 - j]'(by omega) := by
        rw [List.getElem_drop, hrev (ds.length - p + 1 + j) hjl]; congr 1; omega
      rw [h1, h2] at heq
      have hge6 := hge_idx (p - 2 - j) p (by omega) hp_lt (by omega)
      have hge1 := hpos _ (List.getElem_mem hjl)
      omega
  have hno6_rats : 6 ∉ Nat.digits 10 (rats y) := by
    intro h6
    have hperm : (Nat.digits 10 (rats y)).Perm (Nat.digits 10 (y + Nat.ofDigits 10 ds.reverse)) := by
      apply (@rats_digits_spec y).2.2.2.1
      have hraw_len : L (y + Nat.ofDigits 10 ds.reverse) = L y := by
        unfold L; rw [hdig_raw, hc0, if_pos rfl]; exact addDigits_length ds ds.reverse 0 (by simp)
      exact hL1.trans hraw_len.symm
    have h6_raw : 6 ∈ Nat.digits 10 (y + Nat.ofDigits 10 ds.reverse) := hperm.subset h6
    rw [hdig_raw, hc0, if_pos rfl] at h6_raw
    exact hno6_res h6_raw
  -- Also 3 ∉ ds and 4 ∉ ds: for j <= L-1-p, ds[j] >= ds[L-1-p] >= 5; for j >= L-p, ds[j] <= ds[L-p] <= 2!
  have hno34 : 3 ∉ ds ∧ 4 ∉ ds := by
    have hdLp_le2 : ds[ds.length - p]'(by omega) ≤ 2 := by
      have hge6 := hge_idx (p - 1) p (by omega) hp_lt (by omega)
      omega
    have hnot : ∀ d ∈ ds, d ≠ 3 ∧ d ≠ 4 := by
      intro d hd
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
      by_cases hle : j ≤ ds.length - 1 - p
      · have := hge_idx j (ds.length - 1 - p) hj (by omega) hle; omega
      · have := hge_idx (ds.length - p) j (by omega) hj (by omega); omega
    exact ⟨fun h => (hnot 3 h).1 rfl, fun h => (hnot 4 h).2 rfl⟩
  have hp1_le7 : ∀ hp1 : p - 1 < (Nat.digits 10 y).length, (Nat.digits 10 y)[p - 1]'hp1 ≤ 7 := by
    intro hp1
    have hge1 := hpos _ (List.getElem_mem (show ds.length - p < ds.length by omega))
    change ds[p - 1]'hp1 ≤ 7
    omega
  -- Perm between Nat.digits 10 (rats y) and (addDigits ds ds.reverse 0).1
  have hperm_flat : (Nat.digits 10 (rats y)).Perm (addDigits ds ds.reverse 0).1 := by
    have hraw_len : L (y + Nat.ofDigits 10 ds.reverse) = L y := by
      unfold L; rw [hdig_raw, hc0, if_pos rfl]; exact addDigits_length ds ds.reverse 0 (by simp)
    have hp := (@rats_digits_spec y).2.2.2.1 (hL1.trans hraw_len.symm)
    rw [hdig_raw, hc0, if_pos rfl] at hp; exact hp
  -- Conjunct A: if 5 ∉ y, then count 2 (rats y) <= 1!
  have hc2_no5 : 5 ∉ Nat.digits 10 y → (Nat.digits 10 (rats y)).count 2 ≤ 1 := by
    intro hno5
    have hno5_ds : 5 ∉ ds := hno5
    have hmid_ne11 : ∀ (j : ℕ) (hj : j < ((ds.drop p).take mid_len).length),
        ((ds.drop p).take mid_len)[j]'hj + ((ds.reverse.drop p).take mid_len)[j]'(by simp; simp at hj; omega) ≠ 11 := by
      intro j hj
      have hjl : j < mid_len := by simp at hj; omega
      have h1 : ((ds.drop p).take mid_len)[j]'hj = ds[p + j]'(by omega) := by
        rw [List.getElem_take, List.getElem_drop]
      have h2 : ((ds.reverse.drop p).take mid_len)[j]'(by simp; omega) = ds[ds.length - 1 - (p + j)]'(by omega) := by
        rw [List.getElem_take, List.getElem_drop, hrev (p + j) (by omega)]
      rw [h1, h2]
      have ha5 := hge_idx (p + j) (ds.length - 1 - p) (by omega) (by omega) (by omega)
      have hb5 := hge_idx (ds.length - 1 - (p + j)) (ds.length - 1 - p) (by omega) (by omega) (by omega)
      have ha_ne5 : ds[p + j]'(by omega) ≠ 5 := fun h => hno5_ds (h ▸ List.getElem_mem _)
      have hb_ne5 : ds[ds.length - 1 - (p + j)]'(by omega) ≠ 5 := fun h => hno5_ds (h ▸ List.getElem_mem _)
      omega
    have hmid_c2 := addDigits_full_carry_no_sum11_count_two ((ds.drop p).take mid_len)
      ((ds.reverse.drop p).take mid_len) 0 (by simp) (by omega)
      (fun d hd => hlt10 d (List.mem_of_mem_drop (List.mem_of_mem_take hd)))
      (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take hd))))
      (fun j hj => by
        have hjl : j < mid_len := by simp at hj; omega
        rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop, hrev (p + j) (by omega)]
        have ha5 := hge_idx (p + j) (ds.length - 1 - p) (by omega) (by omega) (by omega)
        have hb5 := hge_idx (ds.length - 1 - (p + j)) (ds.length - 1 - p) (by omega) (by omega) (by omega)
        omega)
      hmid_ne11
    have hpref_no2 : 2 ∉ (addDigits (ds.take p) (ds.reverse.take p) 0).1 := by
      intro h2
      obtain ⟨j, hj, heq⟩ := hpref1.2.2 2 h2
      have hjl : j < p := by simp at hj; omega
      rw [List.getElem_take, List.getElem_take, hrev j (by omega)] at heq
      have hge6 := hge_idx j p (by omega) hp_lt (by omega)
      have hge1 := hpos _ (List.getElem_mem (show ds.length - 1 - j < ds.length by omega))
      omega
    have htail_no2 : 2 ∉ (addDigits (ds.drop (ds.length - p + 1)) (ds.reverse.drop (ds.length - p + 1)) 0).1 := by
      intro h2
      obtain ⟨j, hj, heq⟩ := htail_rest.2.2 2 h2
      have hjl : ds.length - p + 1 + j < ds.length := by simp at hj; omega
      have h1 : (ds.drop (ds.length - p + 1))[j]'hj = ds[ds.length - p + 1 + j]'hjl := List.getElem_drop
      have h2' : (ds.reverse.drop (ds.length - p + 1))[j]'(by simp; omega) = ds[p - 2 - j]'(by omega) := by
        rw [List.getElem_drop, hrev (ds.length - p + 1 + j) hjl]; congr 1; omega
      rw [h1, h2'] at heq
      have hge6 := hge_idx (p - 2 - j) p (by omega) hp_lt (by omega)
      have hge1 := hpos _ (List.getElem_mem hjl)
      omega
    rw [hperm_flat.count_eq, hsp1.1, hpref1.1, hsp_mid.1, hmid.1]
    have hdrop_eq1 : (ds.drop p).drop mid_len = ds.drop (ds.length - p) := by
      rw [List.drop_drop]; congr 1; omega
    have hdrop_eq2 : (ds.reverse.drop p).drop mid_len = ds.reverse.drop (ds.length - p) := by
      rw [List.drop_drop]; congr 1; omega
    rw [hdrop_eq1, hdrop_eq2, hd1, hd2]
    have hc_out0 : (ds[ds.length - p]'(by omega) + ds[p - 1]'(by omega) + 1) / 10 = 0 := by omega
    have hne2_Lp : (ds[ds.length - p]'(by omega) + ds[p - 1]'(by omega) + 1) % 10 ≠ 2 := by
      have hge6 := hge_idx (p - 1) p (by omega) hp_lt (by omega)
      have hge1 := hpos _ (List.getElem_mem (show ds.length - p < ds.length by omega))
      omega
    simp only [addDigits, hc_out0, List.count_append, List.count_cons, beq_iff_eq, hne2_Lp, ↓reduceIte, add_zero]
    rw [List.count_eq_zero.mpr hpref_no2, List.count_eq_zero.mpr htail_no2]
    omega
  -- Conjunct B: if 5 ∈ y, then 8 ∈ rats y!
  have h8_of_5 : 5 ∈ Nat.digits 10 y → 8 ∈ Nat.digits 10 (rats y) := by
    intro h5
    obtain ⟨i5, hi5, hget5⟩ := List.getElem_of_mem h5
    change ds[i5]'hi5 = 5 at hget5
    have hge6 := hge_idx (p - 1) p (by omega) hp_lt (by omega)
    have hdLp_le2 : ds[ds.length - p]'(by omega) ≤ 2 := by omega
    -- Since ds[L - p] <= 2 and ds[i5] = 5, i5 <= L - 1 - p, so ds[L - 1 - p] <= ds[i5] = 5, hence = 5!
    have hi5_le : i5 ≤ ds.length - 1 - p := by
      by_contra hgt
      have := hge_idx (ds.length - p) i5 (by omega) hi5 (by omega)
      omega
    have hLp1_eq5 : ds[ds.length - 1 - p]'(by omega) = 5 := by
      have := hge_idx i5 (ds.length - 1 - p) hi5 (by omega) hi5_le
      omega
    -- Then ds[p] >= 12 - 5 = 7 and ds[p] <= 7 => ds[p] = 7 => ds[p-1] = 7 => ds[L-p] = 1!
    have hp1_eq7 : ds[p - 1]'(by omega) = 7 := by
      have h1 := hp1_le7 (by change p - 1 < ds.length; omega)
      change ds[p - 1]'(by omega) ≤ 7 at h1
      omega
    have hLp_eq1 : ds[ds.length - p]'(by omega) = 1 := by
      have hge1 := hpos _ (List.getElem_mem (show ds.length - p < ds.length by omega))
      omega
    -- At index p - 1 in prefix [0..p-1], output digit is ds[p - 1] + ds[L - p] = 7 + 1 = 8!
    apply hperm_flat.mem_iff.mpr
    rw [hsp1.1]
    apply List.mem_append_left
    have hspec_pref := addDigits_zero_carryCount_spec (ds.take p) (ds.reverse.take p) (by simp) hpref1.2.1
    have hp1_len : p - 1 < (ds.take p).length := by simp; omega
    have hget8 : (addDigits (ds.take p) (ds.reverse.take p) 0).1[p - 1]'(by rw [addDigits_length _ _ 0 (by simp)]; exact hp1_len) = 8 := by
      rw [hspec_pref.2 (p - 1) hp1_len, List.getElem_take, List.getElem_take, hrev (p - 1) (by omega)]
      have hidx : ds.length - 1 - (p - 1) = ds.length - p := by omega
      have heq : ds[ds.length - 1 - (p - 1)]'(by omega) = ds[ds.length - p]'(by omega) := by congr 1
      rw [heq]; omega
    rw [← hget8]
    exact List.getElem_mem _
  -- Conjunct C: if 5 ∈ y, then 7 ∉ rats y!
  have hno7_of_5 : 5 ∈ Nat.digits 10 y → 7 ∉ Nat.digits 10 (rats y) := by
    intro h5 h7
    obtain ⟨i5, hi5, hget5⟩ := List.getElem_of_mem h5
    change ds[i5]'hi5 = 5 at hget5
    have hge6 := hge_idx (p - 1) p (by omega) hp_lt (by omega)
    have hdLp_le2 : ds[ds.length - p]'(by omega) ≤ 2 := by omega
    have hi5_le : i5 ≤ ds.length - 1 - p := by
      by_contra hgt
      have := hge_idx (ds.length - p) i5 (by omega) hi5 (by omega); omega
    have hLp1_eq5 : ds[ds.length - 1 - p]'(by omega) = 5 := by
      have := hge_idx i5 (ds.length - 1 - p) hi5 (by omega) hi5_le; omega
    have hp1_eq7 : ds[p - 1]'(by omega) = 7 := by
      have h1 := hp1_le7 (by change p - 1 < ds.length; omega)
      change ds[p - 1]'(by omega) ≤ 7 at h1; omega
    have h7_res := hperm_flat.mem_iff.mp h7
    rw [hsp1.1, hpref1.1, hsp_mid.1, hmid.1] at h7_res
    have hdrop_eq1 : (ds.drop p).drop mid_len = ds.drop (ds.length - p) := by
      rw [List.drop_drop]; congr 1; omega
    have hdrop_eq2 : (ds.reverse.drop p).drop mid_len = ds.reverse.drop (ds.length - p) := by
      rw [List.drop_drop]; congr 1; omega
    rw [hdrop_eq1, hdrop_eq2, hd1, hd2] at h7_res
    have hc_out0 : (ds[ds.length - p]'(by omega) + ds[p - 1]'(by omega) + 1) / 10 = 0 := by omega
    simp only [addDigits, hc_out0, List.mem_append, List.mem_cons] at h7_res
    rcases h7_res with h7_pref | h7_mid | h7_Lp | h7_tail
    · obtain ⟨j, hj, heq⟩ := hpref1.2.2 7 h7_pref
      have hjl : j < p := by simp at hj; omega
      rw [List.getElem_take, List.getElem_take, hrev j (by omega)] at heq
      have ha := hge_idx j (p - 1) (by omega) (by omega) (by omega)
      have hb := hpos _ (List.getElem_mem (show ds.length - 1 - j < ds.length by omega))
      omega
    · obtain ⟨j, hj, hle⟩ := hmid.2.2 7 h7_mid
      have hjl : j < mid_len := by simp at hj; omega
      rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop, hrev (p + j) (by omega)] at hle
      have ha := hge_idx p (p + j) hp_lt (by omega) (by omega)
      have hb := hge_idx p (ds.length - 1 - (p + j)) hp_lt (by omega) (by omega)
      omega
    · have hge1 := hpos _ (List.getElem_mem (show ds.length - p < ds.length by omega))
      omega
    · obtain ⟨j, hj, heq⟩ := htail_rest.2.2 7 h7_tail
      have hjl : ds.length - p + 1 + j < ds.length := by simp at hj; omega
      have h1 : (ds.drop (ds.length - p + 1))[j]'hj = ds[ds.length - p + 1 + j]'hjl := List.getElem_drop
      have h2 : (ds.reverse.drop (ds.length - p + 1))[j]'(by simp; omega) = ds[p - 2 - j]'(by omega) := by
        rw [List.getElem_drop, hrev (ds.length - p + 1 + j) hjl]; congr 1; omega
      rw [h1, h2] at heq
      have ha := hge_idx (p - 2 - j) (p - 1) (by omega) (by omega) (by omega)
      have hb := hpos _ (List.getElem_mem hjl)
      omega
  -- Conjunct D: if 2 ∈ y, then ds[p - 1] = 6, so 6 ∈ y!
  have h6_of_2 : 2 ∈ Nat.digits 10 y → 6 ∈ Nat.digits 10 y := by
    intro h2
    obtain ⟨i2, hi2, hget2⟩ := List.getElem_of_mem h2
    change ds[i2]'hi2 = 2 at hget2
    have hi2_ge : ds.length - p ≤ i2 := by
      by_contra hlt
      have := hge_idx i2 (ds.length - 1 - p) hi2 (by omega) (by omega); omega
    have hLp_ge2 : 2 ≤ ds[ds.length - p]'(by omega) := by
      have := hge_idx (ds.length - p) i2 (by omega) hi2 hi2_ge; omega
    have hp1_ge6 : 6 ≤ ds[p - 1]'(by omega) := by have := hge_idx (p - 1) p (by omega) hp_lt (by omega); omega
    have hp1_eq6 : ds[p - 1]'(by omega) = 6 := by omega
    rw [← hp1_eq6]; exact List.getElem_mem _
  exact ⟨p, hp_ge1, hp_sym, hcc_eq, hno34.1, hno34.2, hno6_rats, hp1_le7, hc2_no5, h8_of_5, hno7_of_5, h6_of_2, fun _ => by omega⟩

/-- Balance deviation `B(x) = S(x) - (3 * L(x) + 1)` in `ℤ`. -/
def balanceDev (x : ℕ) : ℤ := (S x : ℤ) - (3 * (L x : ℤ) + 1)

/-- Upper bound on carryCount: each position contributes at most 1 to carryCount. -/
lemma carryCount_le_length (as bs : List ℕ) (c : ℕ) (hlen : as.length = bs.length)
    (ha : ∀ d ∈ as, d < 10) (hb : ∀ d ∈ bs, d < 10) (hc : c ≤ 1) :
    carryCount as bs c ≤ as.length := by
  induction as generalizing bs c with
  | nil =>
    cases bs with
    | nil => simp [carryCount]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have ha0 : a < 10 := ha a (List.mem_cons_self ..)
      have hb0 : b < 10 := hb b (List.mem_cons_self ..)
      have hc' : (a + b + c) / 10 ≤ 1 := by omega
      have hrec := ih bs ((a + b + c) / 10) (by simp at hlen; omega)
        (fun d hd => ha d (List.mem_cons_of_mem _ hd))
        (fun d hd => hb d (List.mem_cons_of_mem _ hd)) hc'
      simp only [carryCount, List.length_cons]
      omega

/-- Any flat-uniform aligned step (U or G, i.e. `S (rats y) = 2 * S y`) satisfies
`2 * S y ≤ 9 * L y`, since every digit of `rats y` is `≤ 9`. -/
lemma flat_uniform_sum_upper_bound {y : ℕ}
    (hL1 : L (rats y) = L y) (hflat : S (rats y) = 2 * S y) :
    2 * S y ≤ 9 * L y := by
  have hle9 : S (rats y) ≤ 9 * L (rats y) := by
    have h9 : ∀ d ∈ Nat.digits 10 (rats y), d ≤ 9 :=
      fun d hd => Nat.le_of_lt_succ (Nat.digits_lt_base (by norm_num) hd)
    have := List.sum_le_sum (l := Nat.digits 10 (rats y)) (f := id) (g := fun _ => 9)
      (fun d hd => h9 d hd)
    simpa [L, S, mul_comm] using this
  omega

/-- Balance-deviation window on any uniform aligned step `U`:
`-(L y + 1) ≤ 2 * balanceDev y ≤ 3 * L y - 2`. -/
lemma uniform_balance_bounds {y : ℕ} (hy2 : RatsNormal (rats (rats y)))
    (hL1 : L (rats y) = L y) (hL2 : L (rats (rats y)) = L y + 1)
    (hu : IsUniformAligned y) :
    -((L y : ℤ) + 1) ≤ 2 * balanceDev y ∧ 2 * balanceDev y ≤ 3 * (L y : ℤ) - 2 := by
  have hlo := no_uniform_of_two_sum_le_five_len hy2 hL2 hu
  have hhi := flat_uniform_sum_upper_bound hL1 hu.1
  unfold balanceDev
  omega

/-- Exact master update identity for `balanceDev` across ANY aligned pair (U, G, F, or B):
`balanceDev x' = 4 * balanceDev x + 9 * (L x - c1) - 18 * c0`,
where `c0` and `c1` are the flat and gain carry counts. -/
lemma aligned_balanceDev_step {x : ℕ} (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hL2 : L (rats (rats x)) = L x + 1) :
    balanceDev (rats (rats x)) =
      4 * balanceDev x +
      9 * ((L x : ℤ) - (carryCount (Nat.digits 10 (rats x)) (Nat.digits 10 (rats x)).reverse 0 : ℤ)) -
      18 * (carryCount (Nat.digits 10 x) (Nat.digits 10 x).reverse 0 : ℤ) := by
  have h0 := (raw_digits_eq_addDigits hx).2
  have h1 := (raw_digits_eq_addDigits hx1).2
  have hL2z : (L (rats (rats x)) : ℤ) = (L x : ℤ) + 1 := by exact_mod_cast hL2
  unfold balanceDev
  rw [hL2z]
  omega

/-- Exact dual of `flat_nonunif_exact_structure` for any non-uniform gain step (`G` or `B`)
whose successor `rats z` has no digit `9` (and `z` has all digits `≥ 2`, which holds for every
`z = rats x` in an aligned pair by `aligned_flat_no_zero_no_one`):
the carries of `z + rev(z)` form a symmetric outer-carry pattern `1^q 0^(L - 2q) 1^q` with
`1 ≤ q`, `2 * q < L z`, `carryCount = 2 * q`, `es[q] + es[L - 1 - q] ≤ 7`,
`11 ≤ es[q - 1] + es[L - q]`, and a digit gap `es[q] + 4 ≤ es[q - 1]` (so at least 3
consecutive digits are missing from `z`). -/
theorem gain_nonunif_exact_structure {z : ℕ} (hz : RatsNormal z)
    (hge2 : ∀ d ∈ Nat.digits 10 z, 2 ≤ d)
    (hgain : L (rats z) = L z + 1)
    (hno9 : 9 ∉ Nat.digits 10 (rats z))
    (hnu : carryCount (Nat.digits 10 z) (Nat.digits 10 z).reverse 0 < L z) :
    ∃ q : ℕ, 1 ≤ q ∧ 2 * q + 1 ≤ L z ∧
      carryCount (Nat.digits 10 z) (Nat.digits 10 z).reverse 0 = 2 * q ∧
      ∃ (hq : q < (Nat.digits 10 z).length) (hql : (Nat.digits 10 z).length - 1 - q < (Nat.digits 10 z).length)
        (hqm : q - 1 < (Nat.digits 10 z).length) (hqr : (Nat.digits 10 z).length - q < (Nat.digits 10 z).length),
        (Nat.digits 10 z)[q]'hq + (Nat.digits 10 z)[(Nat.digits 10 z).length - 1 - q]'hql ≤ 7 ∧
        11 ≤ (Nat.digits 10 z)[q - 1]'hqm + (Nat.digits 10 z)[(Nat.digits 10 z).length - q]'hqr ∧
        (Nat.digits 10 z)[q]'hq + 4 ≤ (Nat.digits 10 z)[q - 1]'hqm ∧
        (∀ d ∈ Nat.digits 10 z, d ≤ (Nat.digits 10 z)[q]'hq ∨ (Nat.digits 10 z)[q - 1]'hqm ≤ d) := by
  have ⟨hdig_raw, _⟩ := raw_digits_eq_addDigits hz
  set es := Nat.digits 10 z
  set res := addDigits es es.reverse 0
  have hsort : es.Pairwise (· ≥ ·) := hz.2.1
  have hlt10 : ∀ d ∈ es, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hlen_res : res.1.length = es.length := addDigits_length es es.reverse 0 (by simp)
  have hc_le : res.2 ≤ 1 := (addDigits_carry_le_one es es.reverse 0 (by simp) hlt10
    (fun d hd => hlt10 d (List.mem_reverse.mp hd)) (by omega)).1
  have hLz : L z = es.length := rfl
  -- Since L (rats z) = L z + 1, we have res.2 = 1 and 0 ∉ res.1 and 9 ∉ res.1
  have hraw_len_ge : L (rats z) ≤ L (z + Nat.ofDigits 10 es.reverse) :=
    (@rats_digits_spec z).2.2.1
  have hc1 : res.2 = 1 := by
    by_contra hne1
    have hc0 : res.2 = 0 := by omega
    have hraw_len : L (z + Nat.ofDigits 10 es.reverse) = es.length := by
      unfold L; rw [hdig_raw]; simp [res, hc0, hlen_res]
    omega
  have hraw_len : L (z + Nat.ofDigits 10 (Nat.digits 10 z).reverse) = es.length + 1 := by
    unfold L; change (Nat.digits 10 (z + Nat.ofDigits 10 es.reverse)).length = es.length + 1
    rw [hdig_raw]; simp [res, hc1, hlen_res]
  have hno0 : 0 ∉ res.1 := by
    intro h0
    have h0_raw : 0 ∈ Nat.digits 10 (z + Nat.ofDigits 10 (Nat.digits 10 z).reverse) := by
      change 0 ∈ Nat.digits 10 (z + Nat.ofDigits 10 es.reverse)
      rw [hdig_raw]; simp [res, hc1, h0]
    have hdrop := (@rats_digits_spec z).2.2.2.2.1 h0_raw
    omega
  have hperm_raw : (Nat.digits 10 (rats z)).Perm (Nat.digits 10 (z + Nat.ofDigits 10 (Nat.digits 10 z).reverse)) :=
    (@rats_digits_spec z).2.2.2.1 (by omega)
  have hno9_res : 9 ∉ res.1 := by
    intro h9
    have h9_raw : 9 ∈ Nat.digits 10 (z + Nat.ofDigits 10 es.reverse) := by
      rw [hdig_raw]; simp [res, hc1, h9]
    exact hno9 (hperm_raw.mem_iff.mpr h9_raw)
  -- Existence of an index with pair sum <= 9
  obtain ⟨i0, hi0, hle9_0⟩ := exists_pair_le_9_of_carryCount_lt es es.reverse 0 (by simp)
    hlt10 (fun d hd => hlt10 d (List.mem_reverse.mp hd)) (by omega) (by simpa [L] using hnu)
  have hex : ∃ i : ℕ, ∃ hi : i < es.length, es[i] + es.reverse[i]'(by simp; omega) ≤ 9 :=
    ⟨i0, hi0, hle9_0⟩
  classical
  let q := Nat.find hex
  have hq_spec : ∃ hi : q < es.length, es[q] + es.reverse[q]'(by simp; omega) ≤ 9 := Nat.find_spec hex
  obtain ⟨hq_lt, hq_le9⟩ := hq_spec
  have hq_min : ∀ j < q, ∀ hj : j < es.length, 10 ≤ es[j] + es.reverse[j]'(by simp; omega) := by
    intro j hj hjl
    by_contra h
    exact Nat.find_min hex hj ⟨hjl, by omega⟩
  have hrev : ∀ (j : ℕ) (hj : j < es.length), es.reverse[j]'(by simp; omega) = es[es.length - 1 - j]'(by omega) :=
    fun j hj => by rw [List.getElem_reverse]
  have hge_idx : ∀ i j (hi : i < es.length) (hj : j < es.length), i ≤ j → es[j] ≤ es[i] := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsort i j hi hj hlt
  -- Prove q >= 1: if q = 0 then es[0] + es[L-1] <= 9, contradicting res.2 = 1 and 0 ∉ res.1 at the last position
  have hq_ge1 : 1 ≤ q := by
    by_contra hq0
    have hqz : q = 0 := by omega
    rw [hrev q hq_lt] at hq_le9
    have h0_le9 : es[0]'(by omega) + es[es.length - 1]'(by omega) ≤ 9 := by
      have h1 : es[q]'hq_lt = es[0]'(by omega) := by congr 1
      have h2 : es[es.length - 1 - q]'(by omega) = es[es.length - 1]'(by omega) := by congr 1; omega
      omega
    have hsp_last := addDigits_split es es.reverse 0 (es.length - 1) (by simp) (by omega)
    have htake_last : es.drop (es.length - 1) = [es[es.length - 1]'(by omega)] := by
      rw [List.drop_eq_getElem_cons (by omega)]
      have hnil : es.drop (es.length - 1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [hnil]
    have htake_rlast : es.reverse.drop (es.length - 1) = [es.reverse[es.length - 1]'(by simp; omega)] := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      have hnil : es.reverse.drop (es.length - 1 + 1) = [] := List.drop_eq_nil_of_le (by simp; omega)
      rw [hnil]
    set c_in := (addDigits (es.take (es.length - 1)) (es.reverse.take (es.length - 1)) 0).2
    have hcin_le : c_in ≤ 1 := (addDigits_carry_le_one _ _ 0 (by simp)
      (fun d hd => hlt10 d (List.mem_of_mem_take hd))
      (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_take hd))) (by omega)).1
    have hc_out_eq : res.2 = (es[es.length - 1]'(by omega) + es.reverse[es.length - 1]'(by simp; omega) + c_in) / 10 := by
      change (addDigits es es.reverse 0).2 = _
      rw [hsp_last.2.1, htake_last, htake_rlast]
      simp [addDigits, c_in]
    have hmem_last : (es[es.length - 1]'(by omega) + es.reverse[es.length - 1]'(by simp; omega) + c_in) % 10 ∈ res.1 := by
      change _ ∈ (addDigits es es.reverse 0).1
      rw [hsp_last.1, htake_last, htake_rlast]
      simp [addDigits, c_in]
    rw [hrev (es.length - 1) (by omega)] at hc_out_eq hmem_last
    have hidx0 : es.length - 1 - (es.length - 1) = 0 := by omega
    have h0eq : es[es.length - 1 - (es.length - 1)]'(by omega) = es[0]'(by omega) := by congr 1
    rw [h0eq] at hc_out_eq hmem_last
    have hsum10 : es[es.length - 1]'(by omega) + es[0]'(by omega) + c_in = 10 := by omega
    rw [hsum10] at hmem_last
    exact hno0 hmem_last
  -- 2 * q + 1 <= es.length (by minimality of q and symmetry)
  have hq_sym : 2 * q + 1 ≤ es.length := by
    by_contra hgt
    have hlt : es.length - 1 - q < q := by omega
    have h10 := hq_min (es.length - 1 - q) hlt (by omega)
    rw [hrev q hq_lt] at hq_le9
    rw [hrev (es.length - 1 - q) (by omega)] at h10
    have hidx : es.length - 1 - (es.length - 1 - q) = q := by omega
    have heq : es[es.length - 1 - (es.length - 1 - q)]'(by omega) = es[q]'hq_lt := by congr 1
    omega
  -- Split at q: prefix [0..q-1] has full carries (carryCount = q, outgoing carry = 1)
  have hsp1 := addDigits_split es es.reverse 0 q (by simp) (by omega)
  have hpref1 := addDigits_full_carry_seg (es.take q) (es.reverse.take q) 0
    (by simp) (by intro h; have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega) (by omega)
    (fun d hd => hlt10 d (List.mem_of_mem_take hd))
    (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_take hd)))
    (fun j hj => by
      have hjl : j < q := by simp at hj; omega
      have h1 : (es.take q)[j]'hj = es[j]'(by omega) := List.getElem_take
      have h2 : (es.reverse.take q)[j]'(by simp; omega) = es.reverse[j]'(by simp; omega) := List.getElem_take
      rw [h1, h2]
      exact hq_min j hjl (by omega))
  -- At index q, incoming carry is 1, and 0, 9 ∉ res.1, so es[q] + es[L-1-q] <= 7!
  have hq_le7 : es[q]'hq_lt + es[es.length - 1 - q]'(by omega) ≤ 7 := by
    have htake_q : es.drop q = es[q]'hq_lt :: es.drop (q + 1) := List.drop_eq_getElem_cons hq_lt
    have htake_rq : es.reverse.drop q = es.reverse[q]'(by simp; omega) :: es.reverse.drop (q + 1) :=
      List.drop_eq_getElem_cons (by simp; omega)
    have hmem_q : (es[q]'hq_lt + es.reverse[q]'(by simp; omega) + 1) % 10 ∈ res.1 := by
      change _ ∈ (addDigits es es.reverse 0).1
      rw [hsp1.1, hpref1.1, htake_q, htake_rq]
      simp [addDigits]
    rw [hrev q hq_lt] at hmem_q hq_le9
    have hne0 : (es[q]'hq_lt + es[es.length - 1 - q]'(by omega) + 1) % 10 ≠ 0 := by
      intro h; rw [h] at hmem_q; exact hno0 hmem_q
    have hne9 : (es[q]'hq_lt + es[es.length - 1 - q]'(by omega) + 1) % 10 ≠ 9 := by
      intro h; rw [h] at hmem_q; exact hno9_res hmem_q
    omega
  -- Since every digit of z is >= 2, es[q] <= 5!
  have hq_dig_le5 : es[q]'hq_lt ≤ 5 := by
    have hge2_r : 2 ≤ es[es.length - 1 - q]'(by omega) := hge2 _ (List.getElem_mem (show es.length - 1 - q < es.length by omega))
    omega
  -- Split es.drop (q + 1) from res after index q: outgoing carry from q is 0!
  have hsp_q1 := addDigits_split es es.reverse 0 (q + 1) (by simp) (by omega)
  have htake_q1_c : (addDigits (es.take (q + 1)) (es.reverse.take (q + 1)) 0).2 = 0 ∧
      carryCount (es.take (q + 1)) (es.reverse.take (q + 1)) 0 = q := by
    have hsp_inner := addDigits_split (es.take (q + 1)) (es.reverse.take (q + 1)) 0 q (by simp) (by simp; omega)
    have ht1 : (es.take (q + 1)).take q = es.take q := by rw [List.take_take]; simp
    have ht2 : (es.reverse.take (q + 1)).take q = es.reverse.take q := by rw [List.take_take]; simp
    have hd1 : (es.take (q + 1)).drop q = [es[q]'hq_lt] := by
      rw [List.drop_take, show q + 1 - q = 1 by omega, List.drop_eq_getElem_cons hq_lt]; rfl
    have hd2 : (es.reverse.take (q + 1)).drop q = [es.reverse[q]'(by simp; omega)] := by
      rw [List.drop_take, show q + 1 - q = 1 by omega, List.drop_eq_getElem_cons (by simp; omega)]; rfl
    dsimp only at hsp_inner
    rw [ht1, ht2, hd1, hd2, hpref1.1] at hsp_inner
    have hdiv0 : (es[q]'hq_lt + es.reverse[q]'(by simp; omega) + 1) / 10 = 0 := by
      rw [hrev q hq_lt]; omega
    refine ⟨?_, ?_⟩
    · rw [hsp_inner.2.1]; simp only [addDigits, hdiv0]
    · rw [hsp_inner.2.2, hpref1.2.1]; simp only [carryCount, hdiv0, List.length_take]; omega
  -- Every index j in [q+1, L-1-q] has es[j] + es[L-1-j] <= 9!
  have hmid_le9 : ∀ (j : ℕ) (hj1 : q + 1 ≤ j) (hj2 : j ≤ es.length - 1 - q),
      es[j]'(by omega) + es.reverse[j]'(by simp; omega) ≤ 9 := by
    by_contra hbad
    push Not at hbad
    have hex_bad : ∃ j, ∃ hj : j < es.length, q + 1 ≤ j ∧ j ≤ es.length - 1 - q ∧
        10 ≤ es[j]'hj + es.reverse[j]'(by simp; omega) := by
      rcases hbad with ⟨j, hj1, hj2, hgt⟩
      exact ⟨j, by omega, hj1, hj2, by omega⟩
    set j0 := Nat.find hex_bad
    have hj0_spec : ∃ hj : j0 < es.length, q + 1 ≤ j0 ∧ j0 ≤ es.length - 1 - q ∧
        10 ≤ es[j0]'hj + es.reverse[j0]'(by simp; omega) := Nat.find_spec hex_bad
    obtain ⟨hj0_lt, hj0_1, hj0_2, hj0_ge10⟩ := hj0_spec
    have hj0_min : ∀ (i : ℕ) (hi1 : q + 1 ≤ i) (hi2 : i < j0), es[i]'(by omega) + es.reverse[i]'(by simp; omega) ≤ 9 := by
      intro i hi1 hi2
      by_contra h
      exact Nat.find_min hex_bad hi2 ⟨by omega, hi1, by omega, by omega⟩
    -- Split es.drop (q+1) at j0 - (q+1): prefix has 0 carries so incoming carry at j0 is 0
    have hsp_j0 := addDigits_split (es.drop (q + 1)) (es.reverse.drop (q + 1)) 0 (j0 - (q + 1))
      (by simp) (by simp; omega)
    have hzero_j0 := addDigits_zero_carry_seg
      ((es.drop (q + 1)).take (j0 - (q + 1))) ((es.reverse.drop (q + 1)).take (j0 - (q + 1)))
      (by simp) (fun i hi => by
        have hil : i < j0 - (q + 1) := by simp at hi; omega
        have h1 : ((es.drop (q + 1)).take (j0 - (q + 1)))[i]'hi = es[q + 1 + i]'(by omega) := by
          rw [List.getElem_take, List.getElem_drop]
        have h2 : ((es.reverse.drop (q + 1)).take (j0 - (q + 1)))[i]'(by simp; omega) =
            es.reverse[q + 1 + i]'(by simp; omega) := by
          rw [List.getElem_take, List.getElem_drop]
        rw [h1, h2]
        exact hj0_min (q + 1 + i) (by omega) (by omega))
    -- At j0, es[j0] <= es[q] <= 5 and es[L-1-j0] <= es[q] <= 5, so sum = 10 -> 0 ∈ res.1!
    have hle5_a : es[j0]'(by omega) ≤ 5 :=
      le_trans (hge_idx q j0 hq_lt (by omega) (by omega)) hq_dig_le5
    have hle5_b : es[es.length - 1 - j0]'(by omega) ≤ 5 :=
      le_trans (hge_idx q (es.length - 1 - j0) hq_lt (by omega) (by omega)) hq_dig_le5
    rw [hrev j0 (by omega)] at hj0_ge10
    have hsum10 : es[j0]'(by omega) + es[es.length - 1 - j0]'(by omega) = 10 := by omega
    have hdrop_j0 : (es.drop (q + 1)).drop (j0 - (q + 1)) = es[j0]'(by omega) :: es.drop (j0 + 1) := by
      rw [List.drop_drop, show q + 1 + (j0 - (q + 1)) = j0 by omega, List.drop_eq_getElem_cons (by omega)]
    have hdrop_rj0 : (es.reverse.drop (q + 1)).drop (j0 - (q + 1)) =
        es.reverse[j0]'(by simp; omega) :: es.reverse.drop (j0 + 1) := by
      rw [List.drop_drop, show q + 1 + (j0 - (q + 1)) = j0 by omega, List.drop_eq_getElem_cons (by simp; omega)]
    have hmem0 : (es[j0]'(by omega) + es.reverse[j0]'(by simp; omega) + 0) % 10 ∈ res.1 := by
      change _ ∈ (addDigits es es.reverse 0).1
      rw [hsp_q1.1, htake_q1_c.1, hsp_j0.1, hzero_j0.1, hdrop_j0, hdrop_rj0]
      simp [addDigits]
    rw [hrev j0 (by omega), hsum10] at hmem0
    exact hno0 hmem0
  -- Split es.drop (q+1) at (es.length - 2*q - 1): middle [q+1 .. L-1-q] has 0 carries, suffix [L-q .. L-1] has full carries!
  let mlen := es.length - 2 * q - 1
  have hsp2 := addDigits_split (es.drop (q + 1)) (es.reverse.drop (q + 1)) 0 mlen
    (by simp) (by simp [mlen]; omega)
  have hmid_seg := addDigits_zero_carry_seg
    ((es.drop (q + 1)).take mlen) ((es.reverse.drop (q + 1)).take mlen)
    (by simp) (fun i hi => by
      have hil : i < mlen := by simp at hi; omega
      have h1 : ((es.drop (q + 1)).take mlen)[i]'hi = es[q + 1 + i]'(by omega) := by
        rw [List.getElem_take, List.getElem_drop]
      have h2 : ((es.reverse.drop (q + 1)).take mlen)[i]'(by simp; omega) =
          es.reverse[q + 1 + i]'(by simp; omega) := by
        rw [List.getElem_take, List.getElem_drop]
      rw [h1, h2]
      exact hmid_le9 (q + 1 + i) (by omega) (by omega))
  have hsuff_d1 : (es.drop (q + 1)).drop mlen = es.drop (es.length - q) := by
    rw [List.drop_drop]; congr 1; omega
  have hsuff_d2 : (es.reverse.drop (q + 1)).drop mlen = es.reverse.drop (es.length - q) := by
    rw [List.drop_drop]; congr 1; omega
  have hsuff_ge10 : ∀ (i : ℕ) (hi : i < (es.drop (es.length - q)).length),
      10 ≤ (es.drop (es.length - q))[i]'hi + (es.reverse.drop (es.length - q))[i]'(by simp at hi ⊢; omega) := by
    intro i hi
    have hil : i < q := by simp at hi; omega
    have h1 : (es.drop (es.length - q))[i]'hi = es[es.length - q + i]'(by omega) := List.getElem_drop
    have h2 : (es.reverse.drop (es.length - q))[i]'(by simp at hi ⊢; omega) =
        es.reverse[es.length - q + i]'(by simp; omega) := List.getElem_drop
    rw [h1, h2, hrev (es.length - q + i) (by omega)]
    have hidx : es.length - 1 - (es.length - q + i) = q - 1 - i := by omega
    have hmin := hq_min (q - 1 - i) (by omega) (by omega)
    rw [hrev (q - 1 - i) (by omega)] at hmin
    have hidx2 : es.length - 1 - (q - 1 - i) = es.length - q + i := by omega
    have he1 : es[es.length - 1 - (es.length - q + i)]'(by omega) = es[q - 1 - i]'(by omega) := by congr 1
    have he2 : es[es.length - 1 - (q - 1 - i)]'(by omega) = es[es.length - q + i]'(by omega) := by congr 1
    omega
  have hsuff_seg := addDigits_full_carry_seg (es.drop (es.length - q)) (es.reverse.drop (es.length - q)) 0
    (by simp) (by intro h; have := congrArg List.length h; simp only [List.length_take, List.length_drop, List.length_nil] at this; omega) (by omega)
    (fun d hd => hlt10 d (List.mem_of_mem_drop hd))
    (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_drop hd)))
    hsuff_ge10
  have hcc_eq : carryCount es es.reverse 0 = 2 * q := by
    rw [hsp_q1.2.2, htake_q1_c.1, htake_q1_c.2, hsp2.2.2, hmid_seg.1, hmid_seg.2.1,
      hsuff_d1, hsuff_d2, hsuff_seg.2.1]
    simp; omega
  -- At index L - q, incoming carry is 0 and 0 ∉ res.1, so es[q - 1] + es[L - q] >= 11!
  have hq_ge11 : 11 ≤ es[q - 1]'(by omega) + es[es.length - q]'(by omega) := by
    have htake_lq : es.drop (es.length - q) = es[es.length - q]'(by omega) :: es.drop (es.length - q + 1) :=
      List.drop_eq_getElem_cons (by omega)
    have htake_rlq : es.reverse.drop (es.length - q) =
        es.reverse[es.length - q]'(by simp; omega) :: es.reverse.drop (es.length - q + 1) :=
      List.drop_eq_getElem_cons (by simp; omega)
    have hmem_lq : (es[es.length - q]'(by omega) + es.reverse[es.length - q]'(by simp; omega) + 0) % 10 ∈ res.1 := by
      change _ ∈ (addDigits es es.reverse 0).1
      rw [hsp_q1.1, htake_q1_c.1, hsp2.1, hmid_seg.1, hsuff_d1, hsuff_d2, htake_lq, htake_rlq]
      simp [addDigits]
    rw [hrev (es.length - q) (by omega)] at hmem_lq
    have hidx : es.length - 1 - (es.length - q) = q - 1 := by omega
    have heq : es[es.length - 1 - (es.length - q)]'(by omega) = es[q - 1]'(by omega) := by congr 1
    rw [heq] at hmem_lq
    have h10 := hq_min (q - 1) (by omega) (by omega)
    rw [hrev (q - 1) (by omega)] at h10
    have hidx2 : es.length - 1 - (q - 1) = es.length - q := by omega
    have heq2 : es[es.length - 1 - (q - 1)]'(by omega) = es[es.length - q]'(by omega) := by congr 1
    rw [heq2] at h10
    have hne0 : (es[es.length - q]'(by omega) + es[q - 1]'(by omega) + 0) % 10 ≠ 0 := by
      intro h; rw [h] at hmem_lq; exact hno0 hmem_lq
    have ha10 := hlt10 _ (List.getElem_mem (show q - 1 < es.length by omega))
    have hb10 := hlt10 _ (List.getElem_mem (show es.length - q < es.length by omega))
    omega
  -- Gap >= 4: es[L - q] <= es[L - 1 - q] since es is sorted descending!
  have hgap : es[q]'hq_lt + 4 ≤ es[q - 1]'(by omega) := by
    have hle_r : es[es.length - q]'(by omega) ≤ es[es.length - 1 - q]'(by omega) :=
      hge_idx (es.length - 1 - q) (es.length - q) (by omega) (by omega) (by omega)
    omega
  -- No digit of es lies strictly between es[q] and es[q - 1]
  have hnodig : ∀ d ∈ es, d ≤ es[q]'hq_lt ∨ es[q - 1]'(by omega) ≤ d := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    by_cases hle : i ≤ q - 1
    · exact Or.inr (hge_idx i (q - 1) hi (by omega) hle)
    · exact Or.inl (hge_idx q i hq_lt hi (by omega))
  exact ⟨q, hq_ge1, hq_sym, hcc_eq, hq_lt, by omega, by omega, by omega,
    hq_le7, hq_ge11, hgap, hnodig⟩

/-- Wrapper of `gain_nonunif_exact_structure` for any aligned pair `x` whose gain step
`rats x → rats (rats x)` is non-uniform (`G` or `B`) and whose successor has `9 ∉ rats (rats x)`. -/
theorem aligned_gain_nonunif_structure {x : ℕ} (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hno9 : 9 ∉ Nat.digits 10 (rats (rats x)))
    (hnu : S (rats (rats x)) + 9 * L x ≠ 2 * S (rats x)) :
    ∃ q : ℕ, 1 ≤ q ∧ 2 * q + 1 ≤ L x ∧
      carryCount (Nat.digits 10 (rats x)) (Nat.digits 10 (rats x)).reverse 0 = 2 * q ∧
      ∃ (hq : q < (Nat.digits 10 (rats x)).length)
        (hql : (Nat.digits 10 (rats x)).length - 1 - q < (Nat.digits 10 (rats x)).length)
        (hqm : q - 1 < (Nat.digits 10 (rats x)).length)
        (hqr : (Nat.digits 10 (rats x)).length - q < (Nat.digits 10 (rats x)).length),
        (Nat.digits 10 (rats x))[q]'hq + (Nat.digits 10 (rats x))[(Nat.digits 10 (rats x)).length - 1 - q]'hql ≤ 7 ∧
        11 ≤ (Nat.digits 10 (rats x))[q - 1]'hqm + (Nat.digits 10 (rats x))[(Nat.digits 10 (rats x)).length - q]'hqr ∧
        (Nat.digits 10 (rats x))[q]'hq + 4 ≤ (Nat.digits 10 (rats x))[q - 1]'hqm ∧
        (∀ d ∈ Nat.digits 10 (rats x),
          d ≤ (Nat.digits 10 (rats x))[q]'hq ∨ (Nat.digits 10 (rats x))[q - 1]'hqm ≤ d) := by
  have ⟨hc0, hno0, hno1⟩ := aligned_flat_no_zero_no_one hx hL1 hL2
  have ⟨hdig_raw, _⟩ := raw_digits_eq_addDigits hx
  have hraw_len : L (x + Nat.ofDigits 10 (Nat.digits 10 x).reverse) = L x := by
    unfold L
    have hlen_res : (addDigits (Nat.digits 10 x) (Nat.digits 10 x).reverse 0).1.length = (Nat.digits 10 x).length :=
      addDigits_length _ _ 0 (by simp)
    rw [hdig_raw]; simp [hc0, hlen_res]
  have hperm : (Nat.digits 10 (rats x)).Perm (Nat.digits 10 (x + Nat.ofDigits 10 (Nat.digits 10 x).reverse)) :=
    (@rats_digits_spec x).2.2.2.1 (by omega)
  have hge2 : ∀ d ∈ Nat.digits 10 (rats x), 2 ≤ d := by
    intro d hd
    have hpos := hx1.2.2 d hd
    have hne1 : d ≠ 1 := by
      intro h1; subst h1
      have h1_raw : 1 ∈ Nat.digits 10 (x + Nat.ofDigits 10 (Nat.digits 10 x).reverse) :=
        hperm.mem_iff.mp hd
      rw [hdig_raw] at h1_raw; simp [hc0] at h1_raw
      exact hno1 h1_raw
    omega
  have hsum1 := (raw_digits_eq_addDigits hx1).2
  have hcc_le : carryCount (Nat.digits 10 (rats x)) (Nat.digits 10 (rats x)).reverse 0 ≤ L (rats x) :=
    carryCount_le_length _ _ 0 (by simp)
      (fun d hd => Nat.digits_lt_base (by norm_num) hd)
      (fun d hd => Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hd)) (by omega)
  have hcc_lt : carryCount (Nat.digits 10 (rats x)) (Nat.digits 10 (rats x)).reverse 0 < L (rats x) := by
    omega
  obtain ⟨q, hq1, hq2, hq3, hq4⟩ :=
    gain_nonunif_exact_structure hx1 hge2 (by omega) hno9 hcc_lt
  exact ⟨q, hq1, by omega, hq3, hq4⟩

private lemma list_sum_le_length_mul (l : List ℕ) (c : ℕ) (h : ∀ d ∈ l, d ≤ c) :
    l.sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha := h a (List.mem_cons_self ..)
    have has := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- On ANY non-uniform gain step (`G` or `B`) whose successor has `9 ∉ rats (rats x)`,
the digit sum of `rats x` satisfies `S (rats x) ≤ 6 * L x - 2`. -/
theorem gain_nonunif_rats_sum_le {x : ℕ} (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hno9 : 9 ∉ Nat.digits 10 (rats (rats x)))
    (hnu : S (rats (rats x)) + 9 * L x ≠ 2 * S (rats x)) :
    S (rats x) + 2 ≤ 6 * L x := by
  obtain ⟨q, hq1, hq_sym, _, hq_lt, hql_lt, hqm_lt, _, hle7, _, hgap, _⟩ :=
    aligned_gain_nonunif_structure hx hx1 hL1 hL2 hno9 hnu
  set es := Nat.digits 10 (rats x)
  change es[q]'hq_lt + es[es.length - 1 - q]'hql_lt ≤ 7 at hle7
  change es[q]'hq_lt + 4 ≤ es[q - 1]'hqm_lt at hgap
  have hlen : es.length = L x := hL1
  have hsort : es.Pairwise (· ≥ ·) := hx1.2.1
  have hge_idx : ∀ i j (hi : i < es.length) (hj : j < es.length), i ≤ j → es[j] ≤ es[i] := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsort i j hi hj hlt
  have hlt10 : ∀ d ∈ es, d ≤ 9 := fun d hd => Nat.le_of_lt_succ (Nat.digits_lt_base (by norm_num) hd)
  have he_le5 : es[q]'hq_lt ≤ 5 := by
    have h9 := hlt10 _ (List.getElem_mem hqm_lt)
    omega
  have hsplit1 : es = es.take q ++ es.drop q := (List.take_append_drop q es).symm
  have hsplit2 : es.drop q = (es.drop q).take (es.length - 2 * q) ++ (es.drop q).drop (es.length - 2 * q) :=
    (List.take_append_drop (es.length - 2 * q) (es.drop q)).symm
  have hdrop_eq : (es.drop q).drop (es.length - 2 * q) = es.drop (es.length - q) := by
    rw [List.drop_drop]; congr 1; omega
  have hsum_split : es.sum = (es.take q).sum + ((es.drop q).take (es.length - 2 * q)).sum +
      (es.drop (es.length - q)).sum := by
    conv_lhs => rw [hsplit1, hsplit2, hdrop_eq]
    simp [List.sum_append, add_assoc]
  have hb1 : (es.take q).sum ≤ q * 9 := by
    have h := list_sum_le_length_mul (es.take q) 9 (fun d hd => hlt10 d (List.mem_of_mem_take hd))
    rw [List.length_take, Nat.min_eq_left (by omega)] at h; exact h
  have hb2 : ((es.drop q).take (es.length - 2 * q)).sum ≤ (es.length - 2 * q) * es[q]'hq_lt := by
    have h := list_sum_le_length_mul ((es.drop q).take (es.length - 2 * q)) (es[q]'hq_lt) (by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
      have hget : ((es.drop q).take (es.length - 2 * q))[i]'hi = es[q + i]'(by simp at hi; omega) := by
        rw [List.getElem_take, List.getElem_drop]
      rw [hget]
      exact hge_idx q (q + i) hq_lt (by simp at hi; omega) (by omega))
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)] at h; exact h
  have hb3_a : (es.drop (es.length - q)).sum ≤ q * es[q]'hq_lt := by
    have h := list_sum_le_length_mul (es.drop (es.length - q)) (es[q]'hq_lt) (by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
      have hget : (es.drop (es.length - q))[i]'hi = es[es.length - q + i]'(by simp at hi; omega) :=
        List.getElem_drop
      rw [hget]
      exact hge_idx q (es.length - q + i) hq_lt (by simp at hi; omega) (by omega))
    rw [List.length_drop, show es.length - (es.length - q) = q by omega] at h; exact h
  have hb3_b : (es.drop (es.length - q)).sum ≤ q * (7 - es[q]'hq_lt) := by
    have h := list_sum_le_length_mul (es.drop (es.length - q)) (7 - es[q]'hq_lt) (by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
      have hget : (es.drop (es.length - q))[i]'hi = es[es.length - q + i]'(by simp at hi; omega) :=
        List.getElem_drop
      rw [hget]
      have h1 := hge_idx (es.length - 1 - q) (es.length - q + i) hql_lt (by simp at hi; omega) (by omega)
      omega)
    rw [List.length_drop, show es.length - (es.length - q) = q by omega] at h; exact h
  change es.sum + 2 ≤ 6 * L x
  set e := es[q]'hq_lt
  interval_cases e <;> omega

/-- On any `G` step (flat-uniform, gain-nonuniform) whose successor has `9 ∉ rats (rats x)`,
the balance deviation is strictly negative: `balanceDev x ≤ -2`. -/
theorem no_gain_nonunif_of_nonneg_balance {x : ℕ} (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hno9 : 9 ∉ Nat.digits 10 (rats (rats x)))
    (hflat : S (rats x) = 2 * S x) (hnu : ¬ IsUniformAligned x) :
    balanceDev x ≤ -2 := by
  have hnu_g : S (rats (rats x)) + 9 * L x ≠ 2 * S (rats x) := by
    intro heq
    exact hnu ⟨hflat, by omega⟩
  have hle := gain_nonunif_rats_sum_le hx hx1 hL1 hL2 hno9 hnu_g
  unfold balanceDev
  omega

/-- Helper: on a full-carry segment where every pair sums to `≥ 11`,
`addDigits` outputs at most `1` copy of digit `1` when `c = 0`, and `0` copies when `c = 1`. -/
lemma addDigits_full_carry_ge11_count_one (as bs : List ℕ) (c : ℕ) (hlen : as.length = bs.length)
    (hc : c ≤ 1) (ha : ∀ d ∈ as, d < 10) (hb : ∀ d ∈ bs, d < 10)
    (hge : ∀ (i : ℕ) (hi : i < as.length), 11 ≤ as[i] + bs[i]'(by omega)) :
    (addDigits as bs c).1.count 1 ≤ 1 - c := by
  induction as generalizing bs c with
  | nil =>
    cases bs with
    | nil => simp [addDigits]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have ha0 : a < 10 := ha a (List.mem_cons_self ..)
      have hb0 : b < 10 := hb b (List.mem_cons_self ..)
      have h0 : 11 ≤ a + b := by simpa using hge 0 (Nat.zero_lt_succ _)
      have hd1 : (a + b + c) / 10 = 1 := by omega
      have hrec := ih bs 1 (Nat.succ.inj hlen) (by omega)
        (fun d hd => ha d (List.mem_cons_of_mem _ hd))
        (fun d hd => hb d (List.mem_cons_of_mem _ hd))
        (fun i hi => by simpa using hge (i + 1) (Nat.succ_lt_succ hi))
      simp only [addDigits, hd1, List.count_cons]
      have hrec0 : (addDigits as bs 1).1.count 1 = 0 := by omega
      rw [hrec0]
      by_cases hc0 : c = 0
      · subst hc0
        have : (if ((a + b + 0) % 10 == 1) then 1 else 0) ≤ 1 := by split_ifs <;> omega
        omega
      · have hc1 : c = 1 := by omega
        subst hc1
        have hne1 : (a + b + 1) % 10 ≠ 1 := by omega
        simp [hne1]

/-- On any non-uniform gain step (`G` or `B`) with `9 ∉ rats (rats x)`,
both `6` and `7` are absent from `rats x`, and `rats x` contains a digit `≥ 8`. -/
theorem gain_nonunif_missing_6_7_and_max_ge_8 {x : ℕ} (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hno9 : 9 ∉ Nat.digits 10 (rats (rats x)))
    (hnu : S (rats (rats x)) + 9 * L x ≠ 2 * S (rats x)) :
    6 ∉ Nat.digits 10 (rats x) ∧
    7 ∉ Nat.digits 10 (rats x) ∧
    ∃ d ∈ Nat.digits 10 (rats x), 8 ≤ d := by
  set es := Nat.digits 10 (rats x)
  obtain ⟨q, hq1, hq2, _, hq, hql, hqm, hqr, hsum_le7, hsum_ge11, hgap, hno_mid⟩ :=
    aligned_gain_nonunif_structure hx hx1 hL1 hL2 hno9 hnu
  change q < es.length at hq
  change es.length - 1 - q < es.length at hql
  change q - 1 < es.length at hqm
  change es.length - q < es.length at hqr
  change es[q]'hq + es[es.length - 1 - q]'hql ≤ 7 at hsum_le7
  change 11 ≤ es[q - 1]'hqm + es[es.length - q]'hqr at hsum_ge11
  change es[q]'hq + 4 ≤ es[q - 1]'hqm at hgap
  change ∀ d ∈ es, d ≤ es[q]'hq ∨ es[q - 1]'hqm ≤ d at hno_mid
  have hlen_es : es.length = L x := hL1
  have hge_idx : ∀ i j (hi : i < es.length) (hj : j < es.length), i ≤ j → es[j]'hj ≤ es[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx1.2.1 i j hi hj hlt
  have hqr_le_q : es[es.length - q]'hqr ≤ es[q]'hq := hge_idx q (es.length - q) hq hqr (by omega)
  have hlt10 : es[q - 1]'hqm ≤ 9 := by
    have := Nat.digits_lt_base (by norm_num : 1 < 10) (List.getElem_mem hqm); omega
  have hge2_ql : 2 ≤ es[es.length - 1 - q]'hql := by
    have hpos := hx1.2.2 _ (List.getElem_mem hql)
    have ⟨hc0, _, hno1⟩ := aligned_flat_no_zero_no_one hx hL1 hL2
    have ⟨hdig_raw, _⟩ := raw_digits_eq_addDigits hx
    have hraw_len : L (x + Nat.ofDigits 10 (Nat.digits 10 x).reverse) = L x := by
      unfold L; rw [hdig_raw, hc0, if_pos rfl]; exact addDigits_length _ _ 0 (by simp)
    have hperm := (@rats_digits_spec x).2.2.2.1 (by omega)
    have hne1 : es[es.length - 1 - q]'hql ≠ 1 := by
      intro h1
      have hmem : 1 ∈ Nat.digits 10 (x + Nat.ofDigits 10 (Nat.digits 10 x).reverse) :=
        hperm.mem_iff.mp (h1 ▸ List.getElem_mem hql)
      rw [hdig_raw, hc0, if_pos rfl] at hmem
      exact hno1 hmem
    omega
  have hq_le5 : es[q]'hq ≤ 5 := by omega
  have hqm_ge8 : 8 ≤ es[q - 1]'hqm := by omega
  refine ⟨?_, ?_, es[q - 1]'hqm, List.getElem_mem hqm, hqm_ge8⟩
  · intro h6; rcases hno_mid 6 h6 with hle | hge <;> omega
  · intro h7; rcases hno_mid 7 h7 with hle | hge <;> omega

/-- Helper: on an aligned gain step `rats x → rats (rats x)`, the raw addition
`rats x + rev (rats x)` has carry-out `1`, its digits are a permutation of `Nat.digits 10 (rats (rats x))`,
and `0` does not appear in `(addDigits es es.reverse 0).1`. -/
private lemma gain_step_raw_perm {x : ℕ} (hx1 : RatsNormal (rats x))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1) :
    let es := Nat.digits 10 (rats x)
    (addDigits es es.reverse 0).2 = 1 ∧
    (Nat.digits 10 (rats (rats x))).Perm ((addDigits es es.reverse 0).1 ++ [1]) ∧
    0 ∉ (addDigits es es.reverse 0).1 := by
  intro es
  have hlt10 : ∀ d ∈ es, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have ⟨hdig_raw1, _⟩ := raw_digits_eq_addDigits hx1
  have hres1_len : (addDigits es es.reverse 0).1.length = L x := by
    rw [addDigits_length _ _ 0 (by simp)]; exact hL1
  have hc1_le1 : (addDigits es es.reverse 0).2 ≤ 1 :=
    (addDigits_carry_le_one es es.reverse 0 (by simp) hlt10
      (fun d hd => hlt10 d (List.mem_reverse.mp hd)) (by omega)).1
  have hraw1_len : L (rats x + Nat.ofDigits 10 es.reverse) = L x + 1 := by
    have hle_len := (@rats_digits_spec (rats x)).2.2.1
    change L (rats (rats x)) ≤ L (rats x + Nat.ofDigits 10 es.reverse) at hle_len
    have hdig_len : L (rats x + Nat.ofDigits 10 es.reverse) =
        (if (addDigits es es.reverse 0).2 = 0 then (addDigits es es.reverse 0).1
         else (addDigits es es.reverse 0).1 ++ [(addDigits es es.reverse 0).2]).length :=
      congrArg List.length hdig_raw1
    rw [hdig_len] at hle_len ⊢
    split_ifs at hle_len ⊢ with hc0'
    · omega
    · simp only [List.length_append, List.length_singleton] at hle_len ⊢; omega
  have hc_out1 : (addDigits es es.reverse 0).2 = 1 := by
    have hdig_len : L (rats x + Nat.ofDigits 10 es.reverse) =
        (if (addDigits es es.reverse 0).2 = 0 then (addDigits es es.reverse 0).1
         else (addDigits es es.reverse 0).1 ++ [(addDigits es es.reverse 0).2]).length :=
      congrArg List.length hdig_raw1
    rw [hdig_len] at hraw1_len
    split_ifs at hraw1_len with hc0' <;> omega
  have hperm1 : (Nat.digits 10 (rats (rats x))).Perm ((addDigits es es.reverse 0).1 ++ [1]) := by
    have hp := (@rats_digits_spec (rats x)).2.2.2.1 (hL2.trans hraw1_len.symm)
    rw [hdig_raw1, hc_out1] at hp
    simpa using hp
  have hno0 : 0 ∉ (addDigits es es.reverse 0).1 := by
    intro h0
    have h0_rats : 0 ∈ Nat.digits 10 (rats (rats x)) := hperm1.mem_iff.mpr (List.mem_append_left _ h0)
    exact Nat.lt_irrefl 0 ((rats_normal_of_pos hx1.1).2.2 0 h0_rats)
  exact ⟨hc_out1, hperm1, hno0⟩

/-- On any non-uniform gain step (`G` or `B`) whose successor has `9 ∉ rats (rats x)`
and whose intermediate state `rats x` has at most one digit `2`,
the multiplicity of digit `1` in `rats (rats x)` is at most `3`. -/
theorem gain_nonunif_c1_le_3_of_c2_le_1 {x : ℕ} (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hno9 : 9 ∉ Nat.digits 10 (rats (rats x)))
    (hnu : S (rats (rats x)) + 9 * L x ≠ 2 * S (rats x))
    (hc2 : (Nat.digits 10 (rats x)).count 2 ≤ 1) :
    (Nat.digits 10 (rats (rats x))).count 1 ≤ 3 := by
  set es := Nat.digits 10 (rats x)
  obtain ⟨q, hq1, hq2, hcc_eq, hq, hql, hqm, hqr, hsum_le7, hsum_ge11, hgap, _⟩ :=
    aligned_gain_nonunif_structure hx hx1 hL1 hL2 hno9 hnu
  change carryCount es es.reverse 0 = 2 * q at hcc_eq
  change q < es.length at hq
  change es.length - 1 - q < es.length at hql
  change q - 1 < es.length at hqm
  change es.length - q < es.length at hqr
  change es[q]'hq + es[es.length - 1 - q]'hql ≤ 7 at hsum_le7
  change 11 ≤ es[q - 1]'hqm + es[es.length - q]'hqr at hsum_ge11
  change es[q]'hq + 4 ≤ es[q - 1]'hqm at hgap
  have hlen_es : es.length = L x := hL1
  have hge_idx : ∀ i j (hi : i < es.length) (hj : j < es.length), i ≤ j → es[j]'hj ≤ es[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx1.2.1 i j hi hj hlt
  have hlt10 : ∀ d ∈ es, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hrev : ∀ (j : ℕ) (hj : j < es.length), es.reverse[j]'(by simp; omega) = es[es.length - 1 - j]'(by omega) :=
    fun j hj => by rw [List.getElem_reverse]
  have hge2 : ∀ d ∈ es, 2 ≤ d := by
    intro d hd
    have hpos := hx1.2.2 d hd
    have ⟨hc0, _, hno1⟩ := aligned_flat_no_zero_no_one hx hL1 hL2
    have ⟨hdig_raw, _⟩ := raw_digits_eq_addDigits hx
    have hraw_len : L (x + Nat.ofDigits 10 (Nat.digits 10 x).reverse) = L x := by
      unfold L; rw [hdig_raw, hc0, if_pos rfl]; exact addDigits_length _ _ 0 (by simp)
    have hperm := (@rats_digits_spec x).2.2.2.1 (by omega)
    have hne1 : d ≠ 1 := by
      intro h1; subst h1
      have hmem := hperm.mem_iff.mp hd
      rw [hdig_raw, hc0, if_pos rfl] at hmem; exact hno1 hmem
    omega
  have hge3_init : ∀ (j : ℕ) (hj : j < es.length - 1), 3 ≤ es[j]'(by omega) := by
    intro j hj
    by_contra hlt3
    have hj_eq2 : es[j]'(by omega) = 2 := by have := hge2 _ (List.getElem_mem (show j < es.length by omega)); omega
    have hlast_eq2 : es[es.length - 1]'(by omega) = 2 := by
      have h1 := hge_idx j (es.length - 1) (by omega) (by omega) (by omega)
      have h2 := hge2 _ (List.getElem_mem (show es.length - 1 < es.length by omega))
      omega
    have hsp : es = es.take (j + 1) ++ es.drop (j + 1) := (List.take_append_drop (j + 1) es).symm
    have h2_take : 2 ∈ es.take (j + 1) := by
      rw [← hj_eq2]
      have hget : (es.take (j + 1))[j]'(by simp; omega) = es[j]'(by omega) := List.getElem_take
      rw [← hget]; exact List.getElem_mem _
    have h2_drop : 2 ∈ es.drop (j + 1) := by
      rw [← hlast_eq2]
      have hget : (es.drop (j + 1))[es.length - 1 - (j + 1)]'(by simp; omega) = es[es.length - 1]'(by omega) := by
        rw [List.getElem_drop]; congr 1; omega
      rw [← hget]; exact List.getElem_mem _
    have hc_take : 1 ≤ (es.take (j + 1)).count 2 := List.count_pos_iff.mpr h2_take
    have hc_drop : 1 ≤ (es.drop (j + 1)).count 2 := List.count_pos_iff.mpr h2_drop
    have htot : es.count 2 = (es.take (j + 1)).count 2 + (es.drop (j + 1)).count 2 := by
      conv_lhs => rw [hsp]; rw [List.count_append]
    omega
  have hqm_ge8 : 8 ≤ es[q - 1]'hqm := by
    have hqr_le_q := hge_idx q (es.length - q) hq hqr (by omega)
    have hge2_ql := hge2 _ (List.getElem_mem hql)
    omega
  obtain ⟨hc_out1, hperm1, hno0_raw1⟩ := gain_step_raw_perm hx1 hL1 hL2
  -- At j = 0: es[0] + es[L - 1] >= 11
  have h0_ge11 : 11 ≤ es[0]'(by omega) + es[es.length - 1]'(by omega) := by
    have h1 := hge_idx 0 (q - 1) (by omega) hqm (by omega)
    have h2 := hge2 _ (List.getElem_mem (show es.length - 1 < es.length by omega))
    have hmem0 : (es[0]'(by omega) + es[es.length - 1]'(by omega) + 0) % 10 ∈ (addDigits es es.reverse 0).1 := by
      have he1 : es = es[0]'(by omega) :: es.drop 1 := by simpa using List.drop_eq_getElem_cons (show 0 < es.length by omega)
      have he2 : es.reverse = es.reverse[0]'(by simp; omega) :: es.reverse.drop 1 := by
        simpa using List.drop_eq_getElem_cons (show 0 < es.reverse.length by simp; omega)
      have heq_ad : addDigits es es.reverse 0 =
          addDigits (es[0]'(by omega) :: es.drop 1) (es.reverse[0]'(by simp; omega) :: es.reverse.drop 1) 0 := by
        congr 1
      rw [heq_ad, hrev 0 (by omega)]
      simp [addDigits]
    have hne10 : es[0]'(by omega) + es[es.length - 1]'(by omega) ≠ 10 := by
      intro h10; rw [h10] at hmem0; exact hno0_raw1 hmem0
    omega
  -- Segment 1: [0..q-1] every pair sum >= 11
  have hpref_ge11 : ∀ (j : ℕ) (hj : j < (es.take q).length),
      11 ≤ (es.take q)[j]'hj + (es.reverse.take q)[j]'(by simp; simp at hj; omega) := by
    intro j hj
    have hjl : j < q := by simp at hj; omega
    have h1 : (es.take q)[j]'hj = es[j]'(by omega) := List.getElem_take
    have h2 : (es.reverse.take q)[j]'(by simp; omega) = es[es.length - 1 - j]'(by omega) := by
      rw [List.getElem_take, hrev j (by omega)]
    rw [h1, h2]
    by_cases hj0 : j = 0
    · subst hj0
      have hsub : es.length - 1 - 0 = es.length - 1 := by omega
      have ha : es[es.length - 1 - 0]'(by omega) = es[es.length - 1]'(by omega) := by congr 1
      rw [ha]; exact h0_ge11
    · have ha := hge_idx j (q - 1) (by omega) hqm (by omega)
      have hb := hge3_init (es.length - 1 - j) (by omega)
      omega
  have hpref := addDigits_full_carry_seg (es.take q) (es.reverse.take q) 0
    (by simp) (by intro h; have := congrArg List.length h; simp only [List.length_take, List.length_drop, List.length_nil] at this; omega) (by omega)
    (fun d hd => hlt10 d (List.mem_of_mem_take hd))
    (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_take hd)))
    (fun j hj => by have := hpref_ge11 j hj; omega)
  have hpref_c1 := addDigits_full_carry_ge11_count_one (es.take q) (es.reverse.take q) 0
    (by simp) (by omega)
    (fun d hd => hlt10 d (List.mem_of_mem_take hd))
    (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_take hd)))
    hpref_ge11
  have hsp1 := addDigits_split es es.reverse 0 q (by simp) (by omega)
  have hdrop_q : es.drop q = es[q]'hq :: es.drop (q + 1) := List.drop_eq_getElem_cons hq
  have hrdrop_q : es.reverse.drop q = es.reverse[q]'(by simp; omega) :: es.reverse.drop (q + 1) :=
    List.drop_eq_getElem_cons (by simp; omega)
  have hdiv_q : (es[q]'hq + es.reverse[q]'(by simp; omega) + 1) / 10 = 0 := by
    rw [hrev q hq]; omega
  have hmod_q : (es[q]'hq + es.reverse[q]'(by simp; omega) + 1) % 10 ≠ 1 := by
    rw [hrev q hq]
    have ha := hge2 _ (List.getElem_mem hq)
    have hb := hge2 _ (List.getElem_mem hql)
    omega
  set mid_len := es.length - 2 * q - 1
  have hsp2 := addDigits_split (es.drop (q + 1)) (es.reverse.drop (q + 1)) 0 mid_len
    (by simp) (by simp; omega)
  have htail_eq1 : (es.drop (q + 1)).drop mid_len = es.drop (es.length - q) := by
    rw [List.drop_drop]; congr 1; omega
  have htail_eq2 : (es.reverse.drop (q + 1)).drop mid_len = es.reverse.drop (es.length - q) := by
    rw [List.drop_drop]; congr 1; omega
  have htail_ge11 : ∀ (j : ℕ) (hj : j < (es.drop (es.length - q)).length),
      11 ≤ (es.drop (es.length - q))[j]'hj +
        (es.reverse.drop (es.length - q))[j]'(by simp; simp at hj; omega) := by
    intro j hj
    have hjl : es.length - q + j < es.length := by simp at hj; omega
    have h1 : (es.drop (es.length - q))[j]'hj = es[es.length - q + j]'hjl := List.getElem_drop
    have h2 : (es.reverse.drop (es.length - q))[j]'(by simp; omega) = es[q - 1 - j]'(by omega) := by
      rw [List.getElem_drop, hrev (es.length - q + j) hjl]; congr 1; omega
    rw [h1, h2]
    by_cases hj_last : es.length - q + j = es.length - 1
    · have hq0 : q - 1 - j = 0 := by omega
      have ha : es[es.length - q + j]'hjl = es[es.length - 1]'(by omega) := by congr 1
      have hb : es[q - 1 - j]'(by omega) = es[0]'(by omega) := by congr 1
      rw [ha, hb]; omega
    · have ha := hge3_init (es.length - q + j) (by omega)
      have hb := hge_idx (q - 1 - j) (q - 1) (by omega) hqm (by omega)
      omega
  have hmid_c_le1 : (addDigits ((es.drop (q + 1)).take mid_len)
      ((es.reverse.drop (q + 1)).take mid_len) 0).2 ≤ 1 :=
    (addDigits_carry_le_one _ _ 0 (by simp)
      (fun d hd => hlt10 d (List.mem_of_mem_drop (List.mem_of_mem_take hd)))
      (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take hd))))
      (by omega)).1
  have htail := addDigits_full_carry_seg (es.drop (es.length - q)) (es.reverse.drop (es.length - q))
    (addDigits ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len) 0).2
    (by simp) (by intro h; have := congrArg List.length h; simp only [List.length_take, List.length_drop, List.length_nil] at this; omega) hmid_c_le1
    (fun d hd => hlt10 d (List.mem_of_mem_drop hd))
    (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_drop hd)))
    (fun j hj => by have := htail_ge11 j hj; omega)
  have hmid_cc0 : carryCount ((es.drop (q + 1)).take mid_len)
      ((es.reverse.drop (q + 1)).take mid_len) 0 = 0 := by
    have hcc1 := hsp1.2.2
    rw [hpref.1, hpref.2.1, hdrop_q, hrdrop_q] at hcc1
    simp only [carryCount, hdiv_q, zero_add] at hcc1
    have hcc2 := hsp2.2.2
    rw [htail_eq1, htail_eq2, htail.2.1] at hcc2
    simp only [List.length_drop, List.length_take] at hcc1 hcc2
    omega
  have hmid_spec := addDigits_zero_carryCount_spec ((es.drop (q + 1)).take mid_len)
    ((es.reverse.drop (q + 1)).take mid_len) (by simp) hmid_cc0
  have hmid_no1 : 1 ∉ (addDigits ((es.drop (q + 1)).take mid_len)
      ((es.reverse.drop (q + 1)).take mid_len) 0).1 := by
    intro h1
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem h1
    have hj_len : j < ((es.drop (q + 1)).take mid_len).length := by
      rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
    rw [hmid_spec.2 j hj_len] at hget
    have ha := hge2 _ (List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem hj_len)))
    have hb := hge2 _ (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take
      (List.getElem_mem (show j < ((es.reverse.drop (q + 1)).take mid_len).length by simp; simp at hj_len; omega)))))
    omega
  have hmid_c1 : (addDigits ((es.drop (q + 1)).take mid_len)
      ((es.reverse.drop (q + 1)).take mid_len) 0).1.count 1 = 0 :=
    List.count_eq_zero.mpr hmid_no1
  have htail_c1 := addDigits_full_carry_ge11_count_one (es.drop (es.length - q))
    (es.reverse.drop (es.length - q)) 0 (by simp) (by omega)
    (fun d hd => hlt10 d (List.mem_of_mem_drop hd))
    (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_drop hd)))
    htail_ge11
  rw [hperm1.count_eq, List.count_append]
  have h1_count : ([1] : List ℕ).count 1 = 1 := by simp
  rw [h1_count, hsp1.1, hpref.1, hdrop_q, hrdrop_q]
  simp only [addDigits, hdiv_q, List.count_append, List.count_cons, beq_iff_eq, hmod_q, ↓reduceIte, add_zero]
  rw [hsp2.1, hmid_spec.1, htail_eq1, htail_eq2, List.count_append, hmid_c1]
  omega

/-- No RATS-normal number with `9 ∉ x` and `2 * count 8 > L x` can form an aligned pair. -/
theorem no_aligned_of_majority_eights {x : ℕ} (hx : RatsNormal x)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hno9 : 9 ∉ Nat.digits 10 x) (h8 : (Nat.digits 10 x).count 8 * 2 > L x) :
    False := by
  set ds := Nat.digits 10 x
  have hlen_ds : ds.length = L x := rfl
  change ds.count 8 * 2 > L x at h8
  have hge_idx : ∀ i j (hi : i < ds.length) (hj : j < ds.length), i ≤ j → ds[j]'hj ≤ ds[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx.2.1 i j hi hj hlt
  have hle8 : ∀ d ∈ ds, d ≤ 8 := by
    intro d hd
    have hlt10 := Nat.digits_lt_base (by norm_num : 1 < 10) hd
    have hne9 : d ≠ 9 := fun h => hno9 (h ▸ hd)
    omega
  have hpref8 : ∀ (j : ℕ) (hj : j < ds.length), j < ds.count 8 → ds[j]'hj = 8 := by
    intro j hj hjc
    by_contra hne
    have hlt8 : ds[j]'hj ≤ 7 := by have := hle8 _ (List.getElem_mem hj); omega
    have hsp : ds = ds.take j ++ ds.drop j := (List.take_append_drop j ds).symm
    have hdrop_no8 : 8 ∉ ds.drop j := by
      intro hmem
      obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hmem
      rw [List.getElem_drop] at hget
      have := hge_idx j (j + r) hj (by simp at hr; omega) (by omega)
      omega
    have hcnt : ds.count 8 = (ds.take j).count 8 := by
      conv_lhs => rw [hsp]
      rw [List.count_append, List.count_eq_zero.mpr hdrop_no8, add_zero]
    have hle_len : (ds.take j).count 8 ≤ (ds.take j).length := List.count_le_length
    rw [List.length_take, Nat.min_eq_left (by omega)] at hle_len
    omega
  by_cases hflat : S (rats x) = 2 * S x
  · have ⟨hc0, _, _⟩ := aligned_flat_no_zero_no_one hx hL1 hL2
    have ⟨hdig_raw, hcc_sum⟩ := raw_digits_eq_addDigits hx
    have hraw_len : L (x + Nat.ofDigits 10 ds.reverse) = L x := by
      unfold L; rw [hdig_raw, hc0, if_pos rfl]; exact addDigits_length ds ds.reverse 0 (by simp)
    change S (rats x) + 9 * carryCount ds ds.reverse 0 = 2 * S x at hcc_sum
    have hcc0 : carryCount ds ds.reverse 0 = 0 := by omega
    have hpos_len : 0 < ds.length := by have := List.count_le_length (a := 8) (l := ds); omega
    set m := ds.length / 2
    have hm_lt : m < ds.length := by change ds.length / 2 < ds.length; omega
    have hmr_lt : ds.length - 1 - m < ds.length := by omega
    have h1 : ds[m]'hm_lt = 8 := hpref8 m hm_lt (by change ds.length / 2 < ds.count 8; omega)
    have h2 : ds[ds.length - 1 - m]'hmr_lt = 8 := hpref8 (ds.length - 1 - m) hmr_lt (by change ds.length - 1 - ds.length / 2 < ds.count 8; omega)
    have hsp := addDigits_split ds ds.reverse 0 m (by simp) (by omega)
    have hdrop1 : ds.drop m = ds[m]'hm_lt :: ds.drop (m + 1) := List.drop_eq_getElem_cons hm_lt
    have hdrop2 : ds.reverse.drop m = ds.reverse[m]'(by simp; omega) :: ds.reverse.drop (m + 1) :=
      List.drop_eq_getElem_cons (by simp; omega)
    have hcc_pos : 0 < carryCount (ds.drop m) (ds.reverse.drop m) (addDigits (ds.take m) (ds.reverse.take m) 0).2 := by
      rw [hdrop1, hdrop2]
      simp only [carryCount, List.getElem_reverse]
      have hdiv : 1 ≤ (ds[m]'hm_lt + ds[ds.length - 1 - m]'hmr_lt +
          (addDigits (ds.take m) (ds.reverse.take m) 0).2) / 10 := by omega
      omega
    omega
  · obtain ⟨p, hp1, hp2, _, _, _, _, hp_le7, _, _, _, _, _⟩ := flat_nonunif_exact_structure hx hL1 hL2 hflat
    have hp1_lt : p - 1 < ds.length := by omega
    have h8_p1 : ds[p - 1]'hp1_lt = 8 := hpref8 (p - 1) hp1_lt (by omega)
    have hle7 : ds[p - 1]'hp1_lt ≤ 7 := hp_le7 hp1_lt
    omega

/-- Helper: on a descending list `l` of positive digits, every index `j < l.length - l.count 1`
has `2 ≤ l[j]`. -/
private lemma descending_ge2_of_count_one {l : List ℕ} (hsort : l.Pairwise (· ≥ ·))
    (hpos : ∀ d ∈ l, 0 < d) (j : ℕ) (hj : j < l.length - l.count 1) :
    2 ≤ l[j]'(by omega) := by
  by_contra hlt2
  have hj1 : l[j]'(by omega) = 1 := by have := hpos _ (List.getElem_mem (show j < l.length by omega)); omega
  have hdrop_all1 : ∀ d ∈ l.drop j, d = 1 := by
    intro d hd
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hd
    rw [List.getElem_drop]
    have hle : l[j + r]'(by simp at hr; omega) ≤ l[j]'(by omega) := by
      cases r with
      | zero => exact le_rfl
      | succ r' => exact List.pairwise_iff_getElem.mp hsort j (j + (r' + 1)) (by omega) (by simp at hr; omega) (by omega)
    have hge1 := hpos _ (List.getElem_mem (show j + r < l.length by simp at hr; omega))
    omega
  have hdrop_cnt : (l.drop j).count 1 = (l.drop j).length :=
    List.count_eq_length.mpr (fun d hd => (hdrop_all1 d hd).symm)
  have hsp : l = l.take j ++ l.drop j := (List.take_append_drop j l).symm
  have hcnt : l.count 1 = (l.take j).count 1 + (l.drop j).count 1 := by
    conv_lhs => rw [hsp]; rw [List.count_append]
  rw [hdrop_cnt, List.length_drop] at hcnt
  omega

/-- On any `B` step with `5 ∉ x` and `9 ∉ x'`, `c_1(x') ≤ 3`. -/
theorem B_c1_le_3_of_no_five {x : ℕ} (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hno9 : 9 ∉ Nat.digits 10 (rats (rats x)))
    (hflat_nu : S (rats x) ≠ 2 * S x)
    (hgain_nu : S (rats (rats x)) + 9 * L x ≠ 2 * S (rats x))
    (hno5 : 5 ∉ Nat.digits 10 x) :
    (Nat.digits 10 (rats (rats x))).count 1 ≤ 3 := by
  obtain ⟨_, _, _, _, _, _, _, _, hc2_no5, _, _, _, _⟩ := flat_nonunif_exact_structure hx hL1 hL2 hflat_nu
  exact gain_nonunif_c1_le_3_of_c2_le_1 hx hx1 hL1 hL2 hno9 hgain_nu (hc2_no5 hno5)

/-- On any `G` step with `2 * c_1(x) ≤ L x` and `9 ∉ x'`, `2 ∉ rats x` and hence `c_1(x') ≤ 3`. -/
theorem G_c1_le_3_of_nonmajority_ones {x : ℕ} (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hno9 : 9 ∉ Nat.digits 10 (rats (rats x)))
    (hflat : S (rats x) = 2 * S x)
    (hgain_nu : S (rats (rats x)) + 9 * L x ≠ 2 * S (rats x))
    (hc1 : (Nat.digits 10 x).count 1 * 2 ≤ L x) :
    (Nat.digits 10 (rats (rats x))).count 1 ≤ 3 := by
  set ds := Nat.digits 10 x
  have hlen_ds : ds.length = L x := rfl
  change ds.count 1 * 2 ≤ L x at hc1
  have ⟨hc0, _, _⟩ := aligned_flat_no_zero_no_one hx hL1 hL2
  have ⟨hdig_raw0, hcc0_eq⟩ := raw_digits_eq_addDigits hx
  change S (rats x) + 9 * carryCount ds ds.reverse 0 = 2 * S x at hcc0_eq
  have hcc0 : carryCount ds ds.reverse 0 = 0 := by omega
  have hspec0 := addDigits_zero_carryCount_spec ds ds.reverse (by simp) hcc0
  have hraw0_len : L (x + Nat.ofDigits 10 ds.reverse) = L x := by
    unfold L; rw [hdig_raw0, hc0, if_pos rfl]; exact addDigits_length ds ds.reverse 0 (by simp)
  have hperm0 : (Nat.digits 10 (rats x)).Perm (addDigits ds ds.reverse 0).1 := by
    have hp := (@rats_digits_spec x).2.2.2.1 (hL1.trans hraw0_len.symm)
    rw [hdig_raw0, hc0, if_pos rfl] at hp; exact hp
  have hno2 : 2 ∉ Nat.digits 10 (rats x) := by
    intro h2
    have h2_raw := hperm0.mem_iff.mp h2
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem h2_raw
    have hjl : j < ds.length := by rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
    rw [hspec0.2 j hjl, List.getElem_reverse] at hget
    by_cases hj_lo : j < ds.length - ds.count 1
    · have ha : 2 ≤ ds[j]'hjl := descending_ge2_of_count_one hx.2.1 hx.2.2 j (by change j < ds.length - ds.count 1; omega)
      have hb := hx.2.2 _ (List.getElem_mem (show ds.length - 1 - j < ds.length by omega))
      omega
    · have ha := hx.2.2 _ (List.getElem_mem hjl)
      have hb : 2 ≤ ds[ds.length - 1 - j]'(by omega) :=
        descending_ge2_of_count_one hx.2.1 hx.2.2 (ds.length - 1 - j) (by change ds.length - 1 - j < ds.length - ds.count 1; omega)
      omega
  have hc2 : (Nat.digits 10 (rats x)).count 2 ≤ 1 := by
    rw [List.count_eq_zero.mpr hno2]; omega
  exact gain_nonunif_c1_le_3_of_c2_le_1 hx hx1 hL1 hL2 hno9 hgain_nu hc2

/-- On any `B` step with `5 ∈ x` and `9 ∉ x'`, digit `5` cannot appear in `x' = rats (rats x)`. -/
theorem B_no_five_after_five {x : ℕ} (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hno9 : 9 ∉ Nat.digits 10 (rats (rats x)))
    (hflat_nu : S (rats x) ≠ 2 * S x)
    (hgain_nu : S (rats (rats x)) + 9 * L x ≠ 2 * S (rats x))
    (h5 : 5 ∈ Nat.digits 10 x) :
    5 ∉ Nat.digits 10 (rats (rats x)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h8_of_5, _, _, _⟩ := flat_nonunif_exact_structure hx hL1 hL2 hflat_nu
  have h8_mem : 8 ∈ Nat.digits 10 (rats x) := h8_of_5 h5
  set es := Nat.digits 10 (rats x)
  obtain ⟨q, hq1, hq2, hcc_eq, hq, hql, hqm, hqr, hsum_le7, hsum_ge11, hgap, hno_mid⟩ :=
    aligned_gain_nonunif_structure hx hx1 hL1 hL2 hno9 hgain_nu
  change carryCount es es.reverse 0 = 2 * q at hcc_eq
  change q < es.length at hq
  change es.length - 1 - q < es.length at hql
  change q - 1 < es.length at hqm
  change es.length - q < es.length at hqr
  change es[q]'hq + es[es.length - 1 - q]'hql ≤ 7 at hsum_le7
  change 11 ≤ es[q - 1]'hqm + es[es.length - q]'hqr at hsum_ge11
  change es[q]'hq + 4 ≤ es[q - 1]'hqm at hgap
  change ∀ d ∈ es, d ≤ es[q]'hq ∨ es[q - 1]'hqm ≤ d at hno_mid
  have hlen_es : es.length = L x := hL1
  have hge_idx : ∀ i j (hi : i < es.length) (hj : j < es.length), i ≤ j → es[j]'hj ≤ es[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx1.2.1 i j hi hj hlt
  have hlt10 : ∀ d ∈ es, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hrev : ∀ (j : ℕ) (hj : j < es.length), es.reverse[j]'(by simp; omega) = es[es.length - 1 - j]'(by omega) :=
    fun j hj => by rw [List.getElem_reverse]
  have hge2 : ∀ d ∈ es, 2 ≤ d := by
    intro d hd
    have hpos := hx1.2.2 d hd
    have ⟨hc0, _, hno1⟩ := aligned_flat_no_zero_no_one hx hL1 hL2
    have ⟨hdig_raw, _⟩ := raw_digits_eq_addDigits hx
    have hraw_len : L (x + Nat.ofDigits 10 (Nat.digits 10 x).reverse) = L x := by
      unfold L; rw [hdig_raw, hc0, if_pos rfl]; exact addDigits_length _ _ 0 (by simp)
    have hperm := (@rats_digits_spec x).2.2.2.1 (by omega)
    have hne1 : d ≠ 1 := by
      intro h1; subst h1
      have hmem := hperm.mem_iff.mp hd
      rw [hdig_raw, hc0, if_pos rfl] at hmem; exact hno1 hmem
    omega
  -- Since 8 ∈ es, es[q] <= 5, and es[q - 1] >= 8, hno_mid forces es[q - 1] = 8!
  have hq_le5 : es[q]'hq ≤ 5 := by
    have := hge2 _ (List.getElem_mem hql); omega
  have hqm_ge8 : 8 ≤ es[q - 1]'hqm := by
    have := hge_idx q (es.length - q) hq hqr (by omega); omega
  have hqm_eq8 : es[q - 1]'hqm = 8 := by
    rcases hno_mid 8 h8_mem with hle | hge <;> omega
  -- Hence es[q] <= 4 and es[L - q] >= 3!
  have hq_le4 : es[q]'hq ≤ 4 := by omega
  have hqr_ge3 : 3 ≤ es[es.length - q]'hqr := by omega
  -- Split addDigits es es.reverse 0 into 4 segments and show 5 ∉ any segment!
  have hpref := addDigits_full_carry_seg (es.take q) (es.reverse.take q) 0
    (by simp) (by intro h; have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega) (by omega)
    (fun d hd => hlt10 d (List.mem_of_mem_take hd))
    (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_take hd)))
    (fun j hj => by
      have hjl : j < q := by simp at hj; omega
      rw [List.getElem_take, List.getElem_take, hrev j (by omega)]
      have ha := hge_idx j (q - 1) (by omega) hqm (by omega)
      have hb := hge2 _ (List.getElem_mem (show es.length - 1 - j < es.length by omega))
      omega)
  have hsp1 := addDigits_split es es.reverse 0 q (by simp) (by omega)
  have hdrop_q : es.drop q = es[q]'hq :: es.drop (q + 1) := List.drop_eq_getElem_cons hq
  have hrdrop_q : es.reverse.drop q = es.reverse[q]'(by simp; omega) :: es.reverse.drop (q + 1) :=
    List.drop_eq_getElem_cons (by simp; omega)
  have hdiv_q : (es[q]'hq + es.reverse[q]'(by simp; omega) + 1) / 10 = 0 := by
    rw [hrev q hq]; omega
  set mid_len := es.length - 2 * q - 1
  have hsp2 := addDigits_split (es.drop (q + 1)) (es.reverse.drop (q + 1)) 0 mid_len
    (by simp) (by simp; omega)
  have htail_eq1 : (es.drop (q + 1)).drop mid_len = es.drop (es.length - q) := by
    rw [List.drop_drop]; congr 1; omega
  have htail_eq2 : (es.reverse.drop (q + 1)).drop mid_len = es.reverse.drop (es.length - q) := by
    rw [List.drop_drop]; congr 1; omega
  have hmid_c_le1 : (addDigits ((es.drop (q + 1)).take mid_len)
      ((es.reverse.drop (q + 1)).take mid_len) 0).2 ≤ 1 :=
    (addDigits_carry_le_one _ _ 0 (by simp)
      (fun d hd => hlt10 d (List.mem_of_mem_drop (List.mem_of_mem_take hd)))
      (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take hd))))
      (by omega)).1
  have htail := addDigits_full_carry_seg (es.drop (es.length - q)) (es.reverse.drop (es.length - q))
    (addDigits ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len) 0).2
    (by simp) (by intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega) hmid_c_le1
    (fun d hd => hlt10 d (List.mem_of_mem_drop hd))
    (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_drop hd)))
    (fun j hj => by
      have hjl : es.length - q + j < es.length := by simp at hj; omega
      have h1 : (es.drop (es.length - q))[j]'hj = es[es.length - q + j]'hjl := List.getElem_drop
      have h2 : (es.reverse.drop (es.length - q))[j]'(by simp; omega) = es[q - 1 - j]'(by omega) := by
        rw [List.getElem_drop, hrev (es.length - q + j) hjl]; congr 1; omega
      rw [h1, h2]
      have ha := hge2 _ (List.getElem_mem hjl)
      have hb := hge_idx (q - 1 - j) (q - 1) (by omega) hqm (by omega)
      omega)
  have hmid_cc0 : carryCount ((es.drop (q + 1)).take mid_len)
      ((es.reverse.drop (q + 1)).take mid_len) 0 = 0 := by
    have hcc1 := hsp1.2.2
    rw [hpref.1, hpref.2.1, hdrop_q, hrdrop_q] at hcc1
    simp only [carryCount, hdiv_q, zero_add] at hcc1
    have hcc2 := hsp2.2.2
    rw [htail_eq1, htail_eq2, htail.2.1] at hcc2
    simp only [List.length_drop, List.length_take] at hcc1 hcc2
    omega
  have hmid_spec := addDigits_zero_carryCount_spec ((es.drop (q + 1)).take mid_len)
    ((es.reverse.drop (q + 1)).take mid_len) (by simp) hmid_cc0
  obtain ⟨_, hperm1, _⟩ := gain_step_raw_perm hx1 hL1 hL2
  intro h5_out
  have h5_raw := hperm1.mem_iff.mp h5_out
  simp only [List.mem_append, List.mem_singleton] at h5_raw
  rcases h5_raw with h5_res | h5_eq1
  · rw [hsp1.1, hpref.1, hdrop_q, hrdrop_q] at h5_res
    simp only [addDigits, hdiv_q, List.mem_append, List.mem_cons] at h5_res
    rcases h5_res with h5_pref | h5_q | h5_rest
    · -- Prefix [0..q-1]: every digit <= 9 + 4 + 1 - 10 = 4!
      obtain ⟨j, hj, hle⟩ := hpref.2.2 5 h5_pref
      have hjl : j < q := by simp at hj; omega
      rw [List.getElem_take, List.getElem_take, hrev j (by omega)] at hle
      have ha := hlt10 _ (List.getElem_mem (show j < es.length by omega))
      have hb := hge_idx q (es.length - 1 - j) hq (by omega) (by omega)
      omega
    · -- Position q: es[q] >= es[L - 1 - q] >= es[L - q] >= 3 => sum + 1 >= 7!
      rw [hrev q hq] at h5_q
      have ha := hge_idx q (es.length - q) hq hqr (by omega)
      have hb := hge_idx (es.length - 1 - q) (es.length - q) hql hqr (by omega)
      omega
    · rw [hsp2.1, htail_eq1, htail_eq2, List.mem_append] at h5_rest
      rcases h5_rest with h5_mid | h5_tail
      · -- Middle [q+1..L-q-1]: both digits >= es[L - q] >= 3 => sum >= 6!
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem h5_mid
        have hjl : j < ((es.drop (q + 1)).take mid_len).length := by
          rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
        have hjl' : j < mid_len := by simp at hjl; omega
        rw [hmid_spec.2 j hjl, List.getElem_take, List.getElem_drop,
          List.getElem_take, List.getElem_drop, hrev (q + 1 + j) (by omega)] at hget
        have ha := hge_idx (q + 1 + j) (es.length - q) (by omega) hqr (by omega)
        have hb := hge_idx (es.length - 1 - (q + 1 + j)) (es.length - q) (by omega) hqr (by omega)
        omega
      · -- Tail [L-q..L-1]: every digit <= 4 + 9 + 1 - 10 = 4!
        obtain ⟨j, hj, hle⟩ := htail.2.2 5 h5_tail
        have hjl : es.length - q + j < es.length := by simp at hj; omega
        have h1 : (es.drop (es.length - q))[j]'hj = es[es.length - q + j]'hjl := List.getElem_drop
        have h2 : (es.reverse.drop (es.length - q))[j]'(by simp; omega) = es[q - 1 - j]'(by omega) := by
          rw [List.getElem_drop, hrev (es.length - q + j) hjl]; congr 1; omega
        rw [h1, h2] at hle
        have ha := hge_idx q (es.length - q + j) hq hjl (by omega)
        have hb := hlt10 _ (List.getElem_mem (show q - 1 - j < es.length by omega))
        omega
  · omega

private lemma flat_nonunif_to_flat_nonunif_c1_le_3_core (es ds' : List ℕ)
    (hes_pos : 2 ≤ es.length)
    (hno6_es : 6 ∉ es)
    (hno3' : 3 ∉ ds') (hno4' : 4 ∉ ds')
    (h6_of_2' : 2 ∈ ds' → 6 ∈ ds')
    (hge_es : ∀ i j (hi : i < es.length) (hj : j < es.length), i ≤ j → es[j]'hj ≤ es[i]'hi)
    (hlt10_es : ∀ d ∈ es, d < 10)
    (hge2_es : ∀ d ∈ es, 2 ≤ d)
    (hrev_es : ∀ (j : ℕ) (hj : j < es.length), es.reverse[j]'(by simp; omega) = es[es.length - 1 - j]'(by omega))
    (hspec : ((addDigits es es.reverse 0).2 = if es = [] then 0 else 1) ∧
      ∀ (j : ℕ) (hj : j < es.length),
        10 ≤ es[j]'hj + es.reverse[j]'(by simp; omega) + (if j = 0 then 0 else 1) ∧
        (addDigits es es.reverse 0).1[j]'(by rw [addDigits_length _ _ 0 (by simp)]; exact hj) =
          es[j]'hj + es.reverse[j]'(by simp; omega) + (if j = 0 then 0 else 1) - 10)
    (hperm1 : ds'.Perm ((addDigits es es.reverse 0).1 ++ [1]))
    (hno0_raw1 : 0 ∉ (addDigits es es.reverse 0).1)
    (hmem_ds' : ∀ (j : ℕ) (hj : j < es.length),
      es[j]'hj + es[es.length - 1 - j]'(by omega) + (if j = 0 then 0 else 1) - 10 ∈ ds')
    (hex_ge6 : ∃ d ∈ ds', 6 ≤ d)
    (hno_both : ¬ (7 ∈ es ∧ 2 ≤ es.count 2)) :
    ds'.count 1 ≤ 3 := by
  by_contra hgt3
  have hcnt1_raw : 3 ≤ (addDigits es es.reverse 0).1.count 1 := by
    have h := hperm1.count_eq (a := 1)
    rw [List.count_append] at h
    have h1 : ([1] : List ℕ).count 1 = 1 := by simp
    rw [h1] at h
    change ds'.count 1 = (addDigits es es.reverse 0).1.count 1 + 1 at h
    omega
  -- Hence there is an index j0 with 1 <= j0 < es.length - 1 (wait: 1 <= j0 < es.length) having output digit 1!
  have hex_j0 : ∃ (j0 : ℕ) (hj0 : j0 < es.length), 1 ≤ j0 ∧
      es[j0]'hj0 + es[es.length - 1 - j0]'(by omega) = 10 := by
    by_contra hnone
    push Not at hnone
    -- Then no element of (addDigits es es.reverse 0).1.drop 1 equals 1!
    set res1 := (addDigits es es.reverse 0).1
    have hres1_len : res1.length = es.length := addDigits_length _ _ 0 (by simp)
    have hdrop_no1 : 1 ∉ res1.drop 1 := by
      intro h1
      obtain ⟨r, hr, hget⟩ := List.getElem_of_mem h1
      rw [List.getElem_drop] at hget
      have hrl : 1 + r < es.length := by simp at hr; omega
      have hsp := hspec.2 (1 + r) hrl
      rw [hrev_es (1 + r) hrl] at hsp
      simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte] at hsp
      have hne10 := hnone (1 + r) hrl (by omega)
      have hsp2 : res1[1 + r]'(by omega) = es[1 + r]'hrl + es[es.length - 1 - (1 + r)]'(by omega) + 1 - 10 := hsp.2
      omega
    have hsp_r : res1 = res1.take 1 ++ res1.drop 1 := (List.take_append_drop 1 res1).symm
    have hcnt : res1.count 1 = (res1.take 1).count 1 := by
      conv_lhs => rw [hsp_r]; rw [List.count_append, List.count_eq_zero.mpr hdrop_no1, add_zero]
    have hle1 : (res1.take 1).count 1 ≤ 1 := (List.count_le_length).trans (by simp)
    omega
  obtain ⟨j0, hj0, hj0_ge1, hsum10_j0⟩ := hex_j0
  -- Look at d0 = es[0] + es[L - 1] - 10 ∈ ds' and d0 + 1 ∈ ds' (from j = L - 1)!
  have h0_ge11 : 11 ≤ es[0]'(by omega) + es[es.length - 1]'(by omega) := by
    have hsp0 := hspec.2 0 (by omega)
    rw [hrev_es 0 (by omega)] at hsp0
    have hsub : es.length - 1 - 0 = es.length - 1 := by omega
    have heq : es[es.length - 1 - 0]'(by omega) = es[es.length - 1]'(by omega) := by congr 1
    rw [heq] at hsp0
    simp only [↓reduceIte, add_zero] at hsp0
    have hmem0 : (addDigits es es.reverse 0).1[0]'(by rw [addDigits_length _ _ 0 (by simp)]; omega) ∈
        (addDigits es es.reverse 0).1 := List.getElem_mem _
    have hne0 : (addDigits es es.reverse 0).1[0]'(by rw [addDigits_length _ _ 0 (by simp)]; omega) ≠ 0 := by
      intro h0; rw [h0] at hmem0; exact hno0_raw1 hmem0
    omega
  have hd0_mem : es[0]'(by omega) + es[es.length - 1]'(by omega) - 10 ∈ ds' := by
    have h := hmem_ds' 0 (by omega)
    have hsub : es.length - 1 - 0 = es.length - 1 := by omega
    have heq : es[es.length - 1 - 0]'(by omega) = es[es.length - 1]'(by omega) := by congr 1
    rw [heq] at h; simpa using h
  have hd0_succ_mem : es[0]'(by omega) + es[es.length - 1]'(by omega) - 9 ∈ ds' := by
    have h := hmem_ds' (es.length - 1) (by omega)
    have hne0 : es.length - 1 ≠ 0 := by omega
    have hsub : es.length - 1 - (es.length - 1) = 0 := by omega
    have heq : es[es.length - 1 - (es.length - 1)]'(by omega) = es[0]'(by omega) := by congr 1
    rw [heq, if_neg hne0] at h
    have heq_val : es[0]'(by omega) + es[es.length - 1]'(by omega) - 9 =
        es[es.length - 1]'(by omega) + es[0]'(by omega) + 1 - 10 := by omega
    rw [heq_val]; exact h
  -- Since es[j0] + es[L - 1 - j0] = 10, es[L - 1] <= 5, so es[0] + es[L - 1] <= 14!
  have hlast_le5 : es[es.length - 1]'(by omega) ≤ 5 := by
    have h1 := hge_es j0 (es.length - 1) hj0 (by omega) (by omega)
    have h2 := hge_es (es.length - 1 - j0) (es.length - 1) (by omega) (by omega) (by omega)
    omega
  have h0_le9 : es[0]'(by omega) ≤ 9 := by have := hlt10_es _ (List.getElem_mem (show 0 < es.length by omega)); omega
  -- Since 3, 4 ∉ ds', d0 = 1 (i.e. es[0] + es[L - 1] = 11) and 2 ∈ ds'!
  have h0_eq11 : es[0]'(by omega) + es[es.length - 1]'(by omega) = 11 := by
    have hne3 : es[0]'(by omega) + es[es.length - 1]'(by omega) - 10 ≠ 3 := by intro h; rw [h] at hd0_mem; exact hno3' hd0_mem
    have hne4 : es[0]'(by omega) + es[es.length - 1]'(by omega) - 10 ≠ 4 := by intro h; rw [h] at hd0_mem; exact hno4' hd0_mem
    have hne3s : es[0]'(by omega) + es[es.length - 1]'(by omega) - 9 ≠ 3 := by intro h; rw [h] at hd0_succ_mem; exact hno3' hd0_succ_mem
    have hne4s : es[0]'(by omega) + es[es.length - 1]'(by omega) - 9 ≠ 4 := by intro h; rw [h] at hd0_succ_mem; exact hno4' hd0_succ_mem
    omega
  have h2_mem_ds' : 2 ∈ ds' := by
    have : es[0]'(by omega) + es[es.length - 1]'(by omega) - 9 = 2 := by omega
    rw [← this]; exact hd0_succ_mem
  -- Also j0 < es.length - 1 (since at j0 = L - 1, sum is 11 != 10)!
  have hj0_lt_last : j0 < es.length - 1 := by
    by_contra hge
    have heq_j0 : j0 = es.length - 1 := by omega
    have h1 : es[j0]'hj0 = es[es.length - 1]'(by omega) := by congr 1
    have h2 : es[es.length - 1 - j0]'(by omega) = es[0]'(by omega) := by congr 1; omega
    omega
  -- Symmetric index r0 = min(j0, L - 1 - j0): 1 <= r0, r0 <= L - 1 - r0, es[r0] + es[L - 1 - r0] = 10
  set r0 := min j0 (es.length - 1 - j0)
  have hr0_ge1 : 1 ≤ r0 := by dsimp only [r0]; omega
  have hr0_le : r0 ≤ es.length - 1 - r0 := by dsimp only [r0]; omega
  have hr0_sum10 : es[r0]'(by omega) + es[es.length - 1 - r0]'(by omega) = 10 := by
    by_cases h : j0 ≤ es.length - 1 - j0
    · have hr : r0 = j0 := Nat.min_eq_left h
      have ha : es[r0]'(by omega) = es[j0]'hj0 := by congr 1
      have hb : es[es.length - 1 - r0]'(by omega) = es[es.length - 1 - j0]'(by omega) := by congr 1; omega
      omega
    · have hr : r0 = es.length - 1 - j0 := Nat.min_eq_right (by omega)
      have ha : es[r0]'(by omega) = es[es.length - 1 - j0]'(by omega) := by congr 1
      have hb : es[es.length - 1 - r0]'(by omega) = es[j0]'hj0 := by congr 1; omega
      omega
  -- Since 6 ∉ es and es[L-1] >= 2 and es[0] + es[L-1] = 11, es[0] ∈ {7, 8, 9}!
  have hlast_ge2 : 2 ≤ es[es.length - 1]'(by omega) := hge2_es _ (List.getElem_mem _)
  have h0_ne6 : es[0]'(by omega) ≠ 6 := fun h => hno6_es (h ▸ List.getElem_mem _)
  -- Helper: any d ∈ ds' with d >= 6 comes from some 1 <= r <= L - 1 - r with es[r] + es[L - 1 - r] = d + 9!
  have hpair_of_mem_ge6 : ∀ d ∈ ds', 6 ≤ d →
      ∃ (r : ℕ) (hr : r < es.length), r ≤ es.length - 1 - r ∧
        es[r]'hr + es[es.length - 1 - r]'(by omega) = d + 9 := by
    intro d hd hd6
    have hd_raw := hperm1.mem_iff.mp hd
    simp only [List.mem_append, List.mem_singleton] at hd_raw
    rcases hd_raw with hd_res | hd_eq1
    · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hd_res
      have hjl : j < es.length := by rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
      change (addDigits es es.reverse 0).1[j]'hj = d at hget
      have hsp := hspec.2 j hjl
      rw [hrev_es j hjl] at hsp
      have hj_ne0 : j ≠ 0 := by
        intro hj0'; subst hj0'
        have heq : es[es.length - 1 - 0]'(by omega) = es[es.length - 1]'(by omega) := by congr 1
        rw [heq] at hsp; simp only [↓reduceIte, add_zero] at hsp; omega
      rw [if_neg hj_ne0] at hsp
      set r := min j (es.length - 1 - j)
      refine ⟨r, by dsimp only [r]; omega, by dsimp only [r]; omega, ?_⟩
      by_cases h : j ≤ es.length - 1 - j
      · have hr : r = j := Nat.min_eq_left h
        have ha : es[r]'(by omega) = es[j]'hjl := by congr 1
        have hb : es[es.length - 1 - r]'(by omega) = es[es.length - 1 - j]'(by omega) := by congr 1; omega
        omega
      · have hr : r = es.length - 1 - j := Nat.min_eq_right (by omega)
        have ha : es[r]'(by omega) = es[es.length - 1 - j]'(by omega) := by congr 1
        have hb : es[es.length - 1 - r]'(by omega) = es[j]'hjl := by congr 1; omega
        omega
    · omega
  -- Case split on es[0] ∈ {7, 8, 9}
  have h0_cases : es[0]'(by omega) = 7 ∨ es[0]'(by omega) = 8 ∨ es[0]'(by omega) = 9 := by omega
  rcases h0_cases with h0_7 | h0_8 | h0_9
  · -- Case es[0] = 7: every pair sums to <= 14, contradicting hex_ge6!
    obtain ⟨d, hd, hd6⟩ := hex_ge6
    obtain ⟨r, hr, _, hsum⟩ := hpair_of_mem_ge6 d hd hd6
    have ha := hge_es 0 r (by omega) hr (by omega)
    have hb := hge_es 0 (es.length - 1 - r) (by omega) (by omega) (by omega)
    omega
  · -- Case es[0] = 8 (so es[L - 1] = 3): hex_ge6 gives pair sum >= 15 => es[L - 1 - r1] >= 7 => r0 < r1 => es[r0] >= es[r1] >= 7!
    obtain ⟨d, hd, hd6⟩ := hex_ge6
    obtain ⟨r1, hr1, hr1_le, hsum1⟩ := hpair_of_mem_ge6 d hd hd6
    have ha1 := hge_es 0 r1 (by omega) hr1 (by omega)
    have hb1 := hge_es 0 (es.length - 1 - r1) (by omega) (by omega) (by omega)
    have hle1 := hge_es r1 (es.length - 1 - r1) hr1 (by omega) hr1_le
    -- Both es[r1] and es[L-1-r1] are >= 7, and at least one is 8; since r1 <= L-1-r1, es[r1] = 8 and es[L-1-r1] >= 7!
    have hlo0 : es[es.length - 1 - r0]'(by omega) ≤ 5 := by
      have := hge_es r0 (es.length - 1 - r0) (by omega) (by omega) hr0_le; omega
    have hr0_lt_r1 : r0 < r1 := by
      by_contra hge
      have := hge_es (es.length - 1 - r0) (es.length - 1 - r1) (by omega) (by omega) (by omega)
      omega
    have hro_ge := hge_es r0 r1 (by omega) hr1 (by omega)
    have hlo0_ge3 := hge_es (es.length - 1 - r0) (es.length - 1) (by omega) (by omega) (by omega)
    omega
  · -- Case es[0] = 9 (so es[L - 1] = 2):
    -- Since 2 ∈ ds' and x' is F or B, flat_nonunif_exact_structure immediately gives 6 ∈ ds'!
    have h6_mem_ds' : 6 ∈ ds' := h6_of_2' h2_mem_ds'
    -- Step C: Since 6 ∈ ds' and 6 ∉ es, hpair_of_mem_ge6 gives es[r2] = 8, es[L - 1 - r2] = 7, so 7 ∈ es!
    obtain ⟨r2, hr2, hr2_le, hsum2⟩ := hpair_of_mem_ge6 6 h6_mem_ds' (by omega)
    have ha2 := hlt10_es _ (List.getElem_mem hr2)
    have hb2 := hlt10_es _ (List.getElem_mem (show es.length - 1 - r2 < es.length by omega))
    have hle2 := hge_es r2 (es.length - 1 - r2) hr2 (by omega) hr2_le
    have hne6_lo : es[es.length - 1 - r2]'(by omega) ≠ 6 := fun h => hno6_es (h ▸ List.getElem_mem _)
    have h7_mem_es : 7 ∈ es := by
      have h7eq : es[es.length - 1 - r2]'(by omega) = 7 := by omega
      rw [← h7eq]; exact List.getElem_mem _
    -- Step D: r0 < r2 => es[r0] >= 8 => es[r0] = 8, es[L - 1 - r0] = 2 => es.count 2 >= 2!
    have hlo0 : es[es.length - 1 - r0]'(by omega) ≤ 5 := by
      have := hge_es r0 (es.length - 1 - r0) (by omega) (by omega) hr0_le; omega
    have hr0_lt_r2 : r0 < r2 := by
      by_contra hge
      have := hge_es (es.length - 1 - r0) (es.length - 1 - r2) (by omega) (by omega) (by omega)
      omega
    have hr0_ge8 := hge_es r0 r2 (by omega) hr2 (by omega)
    have hlo0_ge2 := hge2_es _ (List.getElem_mem (show es.length - 1 - r0 < es.length by omega))
    have hlo0_eq2 : es[es.length - 1 - r0]'(by omega) = 2 := by omega
    have hlast_eq2 : es[es.length - 1]'(by omega) = 2 := by omega
    have hc2_ge2 : 2 ≤ es.count 2 := by
      have hlt_idx : es.length - 1 - r0 < es.length - 1 := by omega
      have hsp : es = es.take (es.length - 1) ++ es.drop (es.length - 1) :=
        (List.take_append_drop (es.length - 1) es).symm
      have h2_take : 2 ∈ es.take (es.length - 1) := by
        rw [← hlo0_eq2]
        have hget : (es.take (es.length - 1))[es.length - 1 - r0]'(by simp; omega) = es[es.length - 1 - r0]'(by omega) :=
          List.getElem_take
        rw [← hget]; exact List.getElem_mem _
      have h2_drop : 2 ∈ es.drop (es.length - 1) := by
        rw [← hlast_eq2]
        have hget : (es.drop (es.length - 1))[0]'(by simp; omega) = es[es.length - 1]'(by omega) := by
          rw [List.getElem_drop]; simp
        rw [← hget]; exact List.getElem_mem _
      have h1 : 1 ≤ (es.take (es.length - 1)).count 2 := List.count_pos_iff.mpr h2_take
      have h2 : 1 ≤ (es.drop (es.length - 1)).count 2 := List.count_pos_iff.mpr h2_drop
      have htot : es.count 2 = (es.take (es.length - 1)).count 2 + (es.drop (es.length - 1)).count 2 := by
        conv_lhs => rw [hsp]; rw [List.count_append]
      omega
    exact hno_both ⟨h7_mem_es, hc2_ge2⟩

/-- On any `F → (F or B)` transition with `9 ∉ x'`, the intermediate state `x' = rats (rats x)`
has at most `3` copies of digit `1` (in fact `≤ 2`). -/
theorem flat_nonunif_to_flat_nonunif_c1_le_3 {x : ℕ}
    (hx : RatsNormal x) (hx1 : RatsNormal (rats x)) (hx2 : RatsNormal (rats (rats x)))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hL3 : L (rats (rats (rats x))) = L x + 1) (hL4 : L (rats (rats (rats (rats x)))) = L x + 2)
    (hno9' : 9 ∉ Nat.digits 10 (rats (rats x)))
    (hflat_nu : S (rats x) ≠ 2 * S x)
    (hgain_u : S (rats (rats x)) + 9 * L x = 2 * S (rats x))
    (hflat_nu' : S (rats (rats (rats x))) ≠ 2 * S (rats (rats x))) :
    (Nat.digits 10 (rats (rats x))).count 1 ≤ 3 := by
  set es := Nat.digits 10 (rats x)
  set ds' := Nat.digits 10 (rats (rats x))
  have hlen_es : es.length = L x := hL1
  have hlen_ds' : ds'.length = L x + 1 := hL2
  -- Structural facts from F on x
  obtain ⟨p, hp1, hp2, _, _, _, hno6_es, _, hc2_no5, _, hno7_of_5, _, _⟩ :=
    flat_nonunif_exact_structure hx hL1 hL2 hflat_nu
  -- Structural facts from F/B on x'
  obtain ⟨p', hp'1, hp'2, hcc_ds', hno3', hno4', _, _, _, _, _, h6_of_2', _⟩ :=
    flat_nonunif_exact_structure hx2 (by rw [hL2, hL3]) (by rw [hL2, hL4]) hflat_nu'
  have hge_es : ∀ i j (hi : i < es.length) (hj : j < es.length), i ≤ j → es[j]'hj ≤ es[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx1.2.1 i j hi hj hlt
  have hlt10_es : ∀ d ∈ es, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hge2_es : ∀ d ∈ es, 2 ≤ d := by
    intro d hd
    have hpos := hx1.2.2 d hd
    have ⟨hc0, _, hno1⟩ := aligned_flat_no_zero_no_one hx hL1 hL2
    have ⟨hdig_raw, _⟩ := raw_digits_eq_addDigits hx
    have hraw_len : L (x + Nat.ofDigits 10 (Nat.digits 10 x).reverse) = L x := by
      unfold L; rw [hdig_raw, hc0, if_pos rfl]; exact addDigits_length _ _ 0 (by simp)
    have hperm := (@rats_digits_spec x).2.2.2.1 (hL1.trans hraw_len.symm)
    have hne1 : d ≠ 1 := fun h1 => by
      have hmem := hperm.mem_iff.mp (h1 ▸ hd)
      rw [hdig_raw, hc0, if_pos rfl] at hmem; exact hno1 hmem
    omega
  have hrev_es : ∀ (j : ℕ) (hj : j < es.length), es.reverse[j]'(by simp; omega) = es[es.length - 1 - j]'(by omega) :=
    fun j hj => by rw [List.getElem_reverse]
  -- Gain-uniform spec on es + es.reverse
  have ⟨_, hcc_sum1⟩ := raw_digits_eq_addDigits hx1
  change S (rats (rats x)) + 9 * carryCount es es.reverse 0 = 2 * S (rats x) at hcc_sum1
  have hcc_full : carryCount es es.reverse 0 = es.length := by omega
  have hspec := addDigits_full_carryCount_spec es es.reverse 0 (by simp) hlt10_es
    (fun d hd => hlt10_es d (List.mem_reverse.mp hd)) (by omega) hcc_full
  obtain ⟨_, hperm1, hno0_raw1⟩ := gain_step_raw_perm hx1 hL1 hL2
  have hmem_ds' : ∀ (j : ℕ) (hj : j < es.length),
      es[j]'hj + es[es.length - 1 - j]'(by omega) + (if j = 0 then 0 else 1) - 10 ∈ ds' := by
    intro j hj
    have hget := (hspec.2 j hj).2
    rw [hrev_es j hj] at hget
    rw [← hget]
    exact hperm1.mem_iff.mpr (List.mem_append_left _ (List.getElem_mem _))
  -- Also x' has a digit >= 6 (since carryCount ds' ds'.reverse 0 > 0)
  have hex_ge6 : ∃ d ∈ ds', 6 ≤ d := by
    have ⟨_, hno0', hno1'⟩ := aligned_flat_no_zero_no_one hx2 (by rw [hL2, hL3]) (by rw [hL2, hL4])
    have hcc_pos : 0 < carryCount ds' ds'.reverse 0 := by change carryCount ds' ds'.reverse 0 = L (rats (rats x)) - 2 * p' at hcc_ds'; omega
    obtain ⟨i0, hi0, hge12⟩ := exists_pair_ge_12_of_carryCount_pos ds' ds'.reverse (by simp) hcc_pos hno0' hno1'
    rw [List.getElem_reverse] at hge12
    by_cases h : 6 ≤ ds'[i0]'hi0
    · exact ⟨ds'[i0]'hi0, List.getElem_mem hi0, h⟩
    · exact ⟨ds'[ds'.length - 1 - i0]'(by omega), List.getElem_mem _, by omega⟩
  -- Suppose for contradiction that ds'.count 1 >= 4!
  exact flat_nonunif_to_flat_nonunif_c1_le_3_core es ds' (by omega) hno6_es hno3' hno4' h6_of_2'
    hge_es hlt10_es hge2_es hrev_es hspec hperm1 hno0_raw1 hmem_ds' hex_ge6
    (fun ⟨h7, hc2⟩ => by
      have h5_mem : 5 ∈ Nat.digits 10 x := by
        by_contra hno5
        have hle := hc2_no5 hno5
        change es.count 2 ≤ 1 at hle
        omega
      exact hno7_of_5 h5_mem h7)


private lemma addDigits_carry_ones_le_left (as bs : List ℕ) (c d : ℕ)
    (hlen : as.length = bs.length) (hc : c ≤ 1)
    (ha : ∀ a ∈ as, a < 10) (hb : ∀ b ∈ bs, b < 10)
    (h : ∀ (i : ℕ) (hi : i < as.length),
      10 ≤ as[i] + bs[i]'(by omega) ∧
      (as[i] + bs[i]'(by omega) = 10 → as[i] = d)) :
    (addDigits as bs c).1.count 1 ≤ as.count d + (1 - c) := by
  induction as generalizing bs c with
  | nil =>
    cases bs with
    | nil => simp [addDigits]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have ha0 : a < 10 := ha a (List.mem_cons_self ..)
      have hb0 : b < 10 := hb b (List.mem_cons_self ..)
      have h0 : 10 ≤ a + b ∧ (a + b = 10 → a = d) := by simpa using h 0 (Nat.zero_lt_succ _)
      have hd1 : (a + b + c) / 10 = 1 := by omega
      have hrec := ih bs 1 (Nat.succ.inj hlen) (by omega)
        (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        (fun x hx => hb x (List.mem_cons_of_mem _ hx))
        (fun i hi => by simpa using h (i + 1) (Nat.succ_lt_succ hi))
      simp only [addDigits, hd1, List.count_cons, beq_iff_eq]
      split_ifs <;> omega

private lemma addDigits_carry_ones_le_right (as bs : List ℕ) (c d : ℕ)
    (hlen : as.length = bs.length) (hc : c ≤ 1)
    (ha : ∀ a ∈ as, a < 10) (hb : ∀ b ∈ bs, b < 10)
    (h : ∀ (i : ℕ) (hi : i < as.length),
      10 ≤ as[i] + bs[i]'(by omega) ∧
      (as[i] + bs[i]'(by omega) = 10 → bs[i]'(by omega) = d)) :
    (addDigits as bs c).1.count 1 ≤ bs.count d + (1 - c) := by
  induction as generalizing bs c with
  | nil =>
    cases bs with
    | nil => simp [addDigits]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have ha0 : a < 10 := ha a (List.mem_cons_self ..)
      have hb0 : b < 10 := hb b (List.mem_cons_self ..)
      have h0 : 10 ≤ a + b ∧ (a + b = 10 → b = d) := by simpa using h 0 (Nat.zero_lt_succ _)
      have hd1 : (a + b + c) / 10 = 1 := by omega
      have hrec := ih bs 1 (Nat.succ.inj hlen) (by omega)
        (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        (fun x hx => hb x (List.mem_cons_of_mem _ hx))
        (fun i hi => by simpa using h (i + 1) (Nat.succ_lt_succ hi))
      simp only [addDigits, hd1, List.count_cons, beq_iff_eq]
      split_ifs <;> omega

/-- On any non-uniform gain step (G or B) with 9 absent from the successor, the number of ones
in the successor is bounded by both twice the number of twos and twice the number of eights
in the intermediate state, plus three. -/
theorem gain_nonunif_c1_le_twice_c2_and_twice_c8 {x : ℕ} (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hno9 : 9 ∉ Nat.digits 10 (rats (rats x)))
    (hnu : S (rats (rats x)) + 9 * L x ≠ 2 * S (rats x)) :
    (Nat.digits 10 (rats (rats x))).count 1 ≤ 2 * (Nat.digits 10 (rats x)).count 2 + 3 ∧
    (Nat.digits 10 (rats (rats x))).count 1 ≤ 2 * (Nat.digits 10 (rats x)).count 8 + 3 := by
  set es := Nat.digits 10 (rats x)
  obtain ⟨q, hq1, hq2, hcc_eq, hq, hql, hqm, hqr, hsum_le7, hsum_ge11, hgap, _⟩ :=
    aligned_gain_nonunif_structure hx hx1 hL1 hL2 hno9 hnu
  change carryCount es es.reverse 0 = 2 * q at hcc_eq
  change q < es.length at hq
  change es.length - 1 - q < es.length at hql
  change q - 1 < es.length at hqm
  change es.length - q < es.length at hqr
  change es[q]'hq + es[es.length - 1 - q]'hql ≤ 7 at hsum_le7
  change 11 ≤ es[q - 1]'hqm + es[es.length - q]'hqr at hsum_ge11
  change es[q]'hq + 4 ≤ es[q - 1]'hqm at hgap
  have hlen_es : es.length = L x := hL1
  have hge_idx : ∀ i j (hi : i < es.length) (hj : j < es.length), i ≤ j → es[j]'hj ≤ es[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx1.2.1 i j hi hj hlt
  have hlt10 : ∀ d ∈ es, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hrev : ∀ (j : ℕ) (hj : j < es.length), es.reverse[j]'(by simp; omega) = es[es.length - 1 - j]'(by omega) :=
    fun j hj => by rw [List.getElem_reverse]
  have hge2 : ∀ d ∈ es, 2 ≤ d := by
    intro d hd
    have hpos := hx1.2.2 d hd
    have ⟨hc0, _, hno1⟩ := aligned_flat_no_zero_no_one hx hL1 hL2
    have ⟨hdig_raw, _⟩ := raw_digits_eq_addDigits hx
    have hraw_len : L (x + Nat.ofDigits 10 (Nat.digits 10 x).reverse) = L x := by
      unfold L; rw [hdig_raw, hc0, if_pos rfl]; exact addDigits_length _ _ 0 (by simp)
    have hperm := (@rats_digits_spec x).2.2.2.1 (by omega)
    have hne1 : d ≠ 1 := by
      intro h1; subst h1
      have hmem := hperm.mem_iff.mp hd
      rw [hdig_raw, hc0, if_pos rfl] at hmem; exact hno1 hmem
    omega
  have hq_le5 : es[q]'hq ≤ 5 := by
    have := hge_idx q (es.length - q) hq hqr (by omega)
    have := hge2 _ (List.getElem_mem hql)
    omega
  have hqm_ge8 : 8 ≤ es[q - 1]'hqm := by
    have := hge_idx q (es.length - q) hq hqr (by omega)
    have := hge2 _ (List.getElem_mem hql)
    omega
  obtain ⟨_, hperm1, _⟩ := gain_step_raw_perm hx1 hL1 hL2
  have hpref_props : ∀ (j : ℕ) (hj : j < (es.take q).length),
      8 ≤ (es.take q)[j]'hj ∧
      2 ≤ (es.reverse.take q)[j]'(by simp; simp at hj; omega) ∧
      (es.reverse.take q)[j]'(by simp; simp at hj; omega) ≤ 5 := by
    intro j hj
    have hjl : j < q := by simp at hj; omega
    simp only [List.getElem_take]
    rw [hrev j (by omega)]
    have h1 := hge_idx j (q - 1) (by omega) hqm (by omega)
    have h2 := hge_idx q (es.length - 1 - j) hq (by omega) (by omega)
    have h3 := hge2 _ (List.getElem_mem (show es.length - 1 - j < es.length by omega))
    omega
  have htail_props : ∀ (j : ℕ) (hj : j < (es.drop (es.length - q)).length),
      2 ≤ (es.drop (es.length - q))[j]'hj ∧
      (es.drop (es.length - q))[j]'hj ≤ 5 ∧
      8 ≤ (es.reverse.drop (es.length - q))[j]'(by simp; simp at hj; omega) := by
    intro j hj
    have hjl : es.length - q + j < es.length := by simp at hj; omega
    simp only [List.getElem_drop]
    rw [hrev (es.length - q + j) hjl]
    have h1 := hge_idx (es.length - 1 - (es.length - q + j)) (q - 1) (by omega) hqm (by omega)
    have h2 := hge_idx q (es.length - q + j) hq hjl (by omega)
    have h3 := hge2 _ (List.getElem_mem hjl)
    omega
  have hpref := addDigits_full_carry_seg (es.take q) (es.reverse.take q) 0
    (by simp) (by intro h; have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega) (by omega)
    (fun d hd => hlt10 d (List.mem_of_mem_take hd))
    (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_take hd)))
    (fun j hj => by have := hpref_props j hj; omega)
  have hsp1 := addDigits_split es es.reverse 0 q (by simp) (by omega)
  have hdrop_q : es.drop q = es[q]'hq :: es.drop (q + 1) := List.drop_eq_getElem_cons hq
  have hrdrop_q : es.reverse.drop q = es.reverse[q]'(by simp; omega) :: es.reverse.drop (q + 1) :=
    List.drop_eq_getElem_cons (by simp; omega)
  have hdiv_q : (es[q]'hq + es.reverse[q]'(by simp; omega) + 1) / 10 = 0 := by
    rw [hrev q hq]; omega
  have hmod_q : (es[q]'hq + es.reverse[q]'(by simp; omega) + 1) % 10 ≠ 1 := by
    rw [hrev q hq]
    have ha := hge2 _ (List.getElem_mem hq)
    have hb := hge2 _ (List.getElem_mem hql)
    omega
  set mid_len := es.length - 2 * q - 1
  have hsp2 := addDigits_split (es.drop (q + 1)) (es.reverse.drop (q + 1)) 0 mid_len
    (by simp) (by simp; omega)
  have htail_eq1 : (es.drop (q + 1)).drop mid_len = es.drop (es.length - q) := by
    rw [List.drop_drop]; congr 1; omega
  have htail_eq2 : (es.reverse.drop (q + 1)).drop mid_len = es.reverse.drop (es.length - q) := by
    rw [List.drop_drop]; congr 1; omega
  have hmid_c_le1 : (addDigits ((es.drop (q + 1)).take mid_len)
      ((es.reverse.drop (q + 1)).take mid_len) 0).2 ≤ 1 :=
    (addDigits_carry_le_one _ _ 0 (by simp)
      (fun d hd => hlt10 d (List.mem_of_mem_drop (List.mem_of_mem_take hd)))
      (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take hd))))
      (by omega)).1
  have htail := addDigits_full_carry_seg (es.drop (es.length - q)) (es.reverse.drop (es.length - q))
    (addDigits ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len) 0).2
    (by simp) (by intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega) hmid_c_le1
    (fun d hd => hlt10 d (List.mem_of_mem_drop hd))
    (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_drop hd)))
    (fun j hj => by have := htail_props j hj; omega)
  have hmid_cc0 : carryCount ((es.drop (q + 1)).take mid_len)
      ((es.reverse.drop (q + 1)).take mid_len) 0 = 0 := by
    have hcc1 := hsp1.2.2
    rw [hpref.1, hpref.2.1, hdrop_q, hrdrop_q] at hcc1
    simp only [carryCount, hdiv_q, zero_add] at hcc1
    have hcc2 := hsp2.2.2
    rw [htail_eq1, htail_eq2, htail.2.1] at hcc2
    simp only [List.length_drop, List.length_take] at hcc1 hcc2
    omega
  have hmid_spec := addDigits_zero_carryCount_spec ((es.drop (q + 1)).take mid_len)
    ((es.reverse.drop (q + 1)).take mid_len) (by simp) hmid_cc0
  have hmid_no1 : 1 ∉ (addDigits ((es.drop (q + 1)).take mid_len)
      ((es.reverse.drop (q + 1)).take mid_len) 0).1 := by
    intro h1
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem h1
    have hj_len : j < ((es.drop (q + 1)).take mid_len).length := by
      rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
    rw [hmid_spec.2 j hj_len] at hget
    have ha := hge2 _ (List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem hj_len)))
    have hb := hge2 _ (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take
      (List.getElem_mem (show j < ((es.reverse.drop (q + 1)).take mid_len).length by simp; simp at hj_len; omega)))))
    omega
  have hmid_c1 : (addDigits ((es.drop (q + 1)).take mid_len)
      ((es.reverse.drop (q + 1)).take mid_len) 0).1.count 1 = 0 :=
    List.count_eq_zero.mpr hmid_no1
  set ct := (addDigits ((es.drop (q + 1)).take mid_len)
      ((es.reverse.drop (q + 1)).take mid_len) 0).2
  have hp2 := addDigits_carry_ones_le_right (es.take q) (es.reverse.take q) 0 2
    (by simp) (by omega)
    (fun d hd => hlt10 d (List.mem_of_mem_take hd))
    (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_take hd)))
    (fun j hj => by have := hpref_props j hj; omega)
  have hp8 := addDigits_carry_ones_le_left (es.take q) (es.reverse.take q) 0 8
    (by simp) (by omega)
    (fun d hd => hlt10 d (List.mem_of_mem_take hd))
    (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_take hd)))
    (fun j hj => by have := hpref_props j hj; omega)
  have ht2 := addDigits_carry_ones_le_left (es.drop (es.length - q)) (es.reverse.drop (es.length - q)) ct 2
    (by simp) hmid_c_le1
    (fun d hd => hlt10 d (List.mem_of_mem_drop hd))
    (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_drop hd)))
    (fun j hj => by have := htail_props j hj; omega)
  have ht8 := addDigits_carry_ones_le_right (es.drop (es.length - q)) (es.reverse.drop (es.length - q)) ct 8
    (by simp) hmid_c_le1
    (fun d hd => hlt10 d (List.mem_of_mem_drop hd))
    (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_drop hd)))
    (fun j hj => by have := htail_props j hj; omega)
  have hsub1 := (List.take_sublist q es).count_le 8
  have hsub2 := (List.take_sublist q es.reverse).count_le 2
  have hsub3 := (List.drop_sublist (es.length - q) es).count_le 2
  have hsub4 := (List.drop_sublist (es.length - q) es.reverse).count_le 8
  simp only [List.count_reverse] at hsub2 hsub4
  have htotal : (Nat.digits 10 (rats (rats x))).count 1 ≤
      (addDigits (es.take q) (es.reverse.take q) 0).1.count 1 +
      (addDigits (es.drop (es.length - q)) (es.reverse.drop (es.length - q)) ct).1.count 1 + 1 := by
    rw [hperm1.count_eq, List.count_append]
    have h1_count : ([1] : List ℕ).count 1 = 1 := by simp
    rw [h1_count, hsp1.1, hpref.1, hdrop_q, hrdrop_q]
    simp only [addDigits, hdiv_q, List.count_append, List.count_cons, beq_iff_eq, hmod_q, ↓reduceIte, add_zero]
    rw [hsp2.1, htail_eq1, htail_eq2, List.count_append, hmid_c1]
    dsimp only [ct]
    omega
  change (Nat.digits 10 (rats (rats x))).count 1 ≤ 2 * es.count 2 + 3 ∧
    (Nat.digits 10 (rats (rats x))).count 1 ≤ 2 * es.count 8 + 3
  omega

private lemma descending_suffix_ones {l : List ℕ} (hsort : l.Pairwise (· ≥ ·))
    (hpos : ∀ d ∈ l, 0 < d) :
    ∀ d ∈ l.drop (l.length - l.count 1), d = 1 := by
  have he1 := descending_ge2_of_count_one hsort hpos
  have hle : l.count 1 ≤ l.length := List.count_le_length
  have htake : (l.take (l.length - l.count 1)).count 1 = 0 := by
    rw [List.count_eq_zero]
    intro hmem
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    have hj' : j < l.length - l.count 1 := by simp at hj; omega
    rw [List.getElem_take] at hget
    have := he1 j hj'
    omega
  have hc : l.count 1 = (l.drop (l.length - l.count 1)).count 1 := by
    conv_lhs => rw [← List.take_append_drop (l.length - l.count 1) l]
    rw [List.count_append, htake, zero_add]
  have hall : (l.drop (l.length - l.count 1)).count 1 =
      (l.drop (l.length - l.count 1)).length := by
    rw [List.length_drop]; omega
  intro d hd
  exact ((List.count_eq_length.mp hall) d hd).symm

private lemma zero_carry_add_right_ones (as bs : List ℕ) (hlen : as.length = bs.length)
    (hcc : carryCount as bs 0 = 0) (hb : ∀ b ∈ bs, b = 1) :
    (addDigits as bs 0).1 = as.map (· + 1) := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [addDigits]
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hb1 : b = 1 := hb b (List.mem_cons_self ..)
      have hdiv : (a + b + 0) / 10 = 0 := by simp only [carryCount] at hcc; omega
      have hcc' : carryCount as bs 0 = 0 := by
        simp only [carryCount, hdiv, zero_add] at hcc; exact hcc
      have hmod : (a + b + 0) % 10 = a + 1 := by omega
      have ht := ih bs (Nat.succ.inj hlen) hcc' (fun x hx => hb x (List.mem_cons_of_mem _ hx))
      simp only [addDigits, hdiv, hmod, ht, List.map_cons]

private lemma zero_carry_add_left_ones (as bs : List ℕ) (hlen : as.length = bs.length)
    (hcc : carryCount as bs 0 = 0) (ha : ∀ a ∈ as, a = 1) :
    (addDigits as bs 0).1 = bs.map (· + 1) := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [addDigits]
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have ha1 : a = 1 := ha a (List.mem_cons_self ..)
      have hdiv : (a + b + 0) / 10 = 0 := by simp only [carryCount] at hcc; omega
      have hcc' : carryCount as bs 0 = 0 := by
        simp only [carryCount, hdiv, zero_add] at hcc; exact hcc
      have hmod : (a + b + 0) % 10 = b + 1 := by omega
      have ht := ih bs (Nat.succ.inj hlen) hcc' (fun x hx => ha x (List.mem_cons_of_mem _ hx))
      simp only [addDigits, hdiv, hmod, ht, List.map_cons]

private lemma count_map_succ (l : List ℕ) (d : ℕ) :
    (l.map (· + 1)).count (d + 1) = l.count d := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.count_cons, ih, beq_iff_eq]
    have : (a + 1 = d + 1) ↔ a = d := by omega
    simp only [this]

private lemma flat_zero_carry_perm {x : ℕ} (hx : RatsNormal x)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hflat : S (rats x) = 2 * S x) :
    carryCount (Nat.digits 10 x) (Nat.digits 10 x).reverse 0 = 0 ∧
    (Nat.digits 10 (rats x)).Perm
      (addDigits (Nat.digits 10 x) (Nat.digits 10 x).reverse 0).1 := by
  have ⟨hc0, _, _⟩ := aligned_flat_no_zero_no_one hx hL1 hL2
  have ⟨hdig, hcc⟩ := raw_digits_eq_addDigits hx
  have hraw : L (x + Nat.ofDigits 10 (Nat.digits 10 x).reverse) = L x := by
    unfold L; rw [hdig, hc0, if_pos rfl]; exact addDigits_length _ _ 0 (by simp)
  refine ⟨by omega, ?_⟩
  have hp := (@rats_digits_spec x).2.2.2.1 (hL1.trans hraw.symm)
  rw [hdig, hc0, if_pos rfl] at hp
  exact hp

/-- For a flat-uniform aligned step with a strict majority of ones, the intermediate state
is obtained by retaining the central one-pairs as twos and incrementing every non-one digit twice. -/
theorem flat_uniform_majority_intermediate {x : ℕ} (hx : RatsNormal x)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hflat : S (rats x) = 2 * S x)
    (hmajor : L x < 2 * (Nat.digits 10 x).count 1) :
    (Nat.digits 10 (rats x)).count 2 + L x = 2 * (Nat.digits 10 x).count 1 ∧
    (∀ d : ℕ, 2 ≤ d →
      (Nat.digits 10 (rats x)).count (d + 1) = 2 * (Nat.digits 10 x).count d) := by
  obtain ⟨hcc0, hperm0⟩ := flat_zero_carry_perm hx hL1 hL2 hflat
  set ds := Nat.digits 10 x with hds
  change L x < 2 * ds.count 1 at hmajor
  have hlen : ds.length = L x := rfl
  set c := ds.count 1 with hcdef
  set r := ds.length - c with hrdef
  have hc_le : c ≤ ds.length := List.count_le_length
  have hr_lt : r < c := by omega
  have hrc : r + c = ds.length := by omega
  set A := ds.take r with hA
  set M := (ds.drop r).take (c - r) with hM
  set T := ds.drop c with hT
  have hT' : (ds.drop r).drop (c - r) = T := by
    rw [List.drop_drop, hT]; congr 1; omega
  have hsplit : ds = A ++ (M ++ T) := by
    rw [hA, hM, ← hT', List.take_append_drop, List.take_append_drop]
  have hsuf : ∀ d ∈ ds.drop r, d = 1 := descending_suffix_ones hx.2.1 hx.2.2
  have hM1 : ∀ d ∈ M, d = 1 := fun d hd => hsuf d (List.mem_of_mem_take hd)
  have hT1 : ∀ d ∈ T, d = 1 := by
    intro d hd
    rw [← hT'] at hd
    exact hsuf d (List.mem_of_mem_drop hd)
  have hA2 : ∀ d ∈ A, 2 ≤ d := by
    intro d hd
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hd
    have hj' : j < r := by rw [hA] at hj; simp at hj; omega
    have hget' : ds[j]'(by omega) = d :=
      (List.getElem_take (h := (show j < (ds.take r).length by simp; omega))).symm.trans hget
    clear hget
    have hget := hget'
    rw [← hget]
    exact descending_ge2_of_count_one hx.2.1 hx.2.2 j hj'
  set AR := ds.reverse.take r with hAR
  set MR := (ds.reverse.drop r).take (c - r) with hMR
  set TR := ds.reverse.drop c with hTR
  have hTR' : (ds.reverse.drop r).drop (c - r) = TR := by
    rw [List.drop_drop, hTR]; congr 1; omega
  have hARget : ∀ (j : ℕ) (_hj : j < r), ds.reverse[j]'(by simp; omega) = 1 := by
    intro j hj
    rw [List.getElem_reverse]
    have hidx : ds.length - 1 - j < ds.length := by omega
    have hdrop : ds.length - 1 - j - r < (ds.drop r).length := by simp; omega
    have hm := List.getElem_mem hdrop
    have := hsuf _ hm
    rw [List.getElem_drop] at this
    convert this using 1
    congr 1
    omega
  have hAR1 : ∀ d ∈ AR, d = 1 := by
    intro d hd
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hd
    have hj' : j < r := by rw [hAR] at hj; simp at hj; omega
    have hget' : ds.reverse[j]'(by simp; omega) = d :=
      (List.getElem_take (h := (show j < (ds.reverse.take r).length by simp; omega))).symm.trans hget
    clear hget
    have hget := hget'
    rw [← hget]
    exact hARget j hj'
  have hMR1 : ∀ d ∈ MR, d = 1 := by
    intro d hd
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hd
    have hj' : j < c - r := by rw [hMR] at hj; simp at hj; omega
    have hget' : ds[ds.length - 1 - (r + j)]'(by omega) = d := by
      rw [← hget]
      simp only [hMR, List.getElem_take, List.getElem_drop, List.getElem_reverse]
    clear hget
    have hget := hget'
    have hdrop : ds.length - 1 - (r + j) - r < (ds.drop r).length := by simp; omega
    have := hsuf _ (List.getElem_mem hdrop)
    rw [List.getElem_drop] at this
    rw [← hget]
    convert this using 1
    congr 1
    omega
  have hTRA : TR = A.reverse := by
    have he : ds.length - c = r := by omega
    rw [hTR, hA, List.drop_reverse, he]

  have sp1 := addDigits_split ds ds.reverse 0 r (by simp) (by omega)
  have hA_len : A.length = r := by rw [hA]; simp; omega
  have sp2 := addDigits_split (ds.drop r) (ds.reverse.drop r) 0 (c - r) (by simp) (by simp; omega)
  have hcc1 := sp1.2.2
  have hccA : carryCount A AR 0 = 0 := by
    rw [hA, hAR]; omega
  have hAcarry : (addDigits (ds.take r) (ds.reverse.take r) 0).2 = 0 :=
    (addDigits_zero_carryCount_spec (ds.take r) (ds.reverse.take r) (by simp) hccA).1
  have hccRest : carryCount (ds.drop r) (ds.reverse.drop r) 0 = 0 := by
    rw [hAcarry] at hcc1; omega
  have hcc2 := sp2.2.2
  have hccM : carryCount M MR 0 = 0 := by rw [hM, hMR]; omega
  have hMcarry : (addDigits ((ds.drop r).take (c-r)) ((ds.reverse.drop r).take (c-r)) 0).2 = 0 :=
    (addDigits_zero_carryCount_spec ((ds.drop r).take (c-r)) ((ds.reverse.drop r).take (c-r)) (by simp) hccM).1
  have hccT : carryCount T TR 0 = 0 := by
    rw [hMcarry, hT', hTR', ← hM, ← hMR] at hcc2
    omega
  have hM_len : M.length = c - r := by rw [hM]; simp; omega
  have houtdec : (addDigits ds ds.reverse 0).1 =
      A.map (· + 1) ++ (M.map (· + 1) ++ A.reverse.map (· + 1)) := by
    rw [sp1.1, hAcarry, sp2.1, hMcarry, hT', hTR']
    change (addDigits A AR 0).1 ++ ((addDigits M MR 0).1 ++ (addDigits T TR 0).1) = _
    rw [zero_carry_add_right_ones A AR (by rw [hA,hAR, List.length_take, List.length_take, List.length_reverse]) hccA hAR1,
        zero_carry_add_right_ones M MR (by rw [hM,hMR, List.length_take, List.length_take, List.length_drop, List.length_drop, List.length_reverse]) hccM hMR1,
        zero_carry_add_left_ones T TR (by rw [hT,hTR]; simp) hccT hT1, hTRA]
  have hmapM : M.map (· + 1) = List.replicate M.length 2 := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp, ?_⟩
    intro d hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    rw [hM1 e he]
  have hA_no2 : (A.map (· + 1)).count 2 = 0 := by
    rw [List.count_eq_zero]
    intro hmem
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
    have := hA2 e he
    change e + 1 = 2 at heq
    omega
  have hconst : ∀ (l : List ℕ), (∀ d ∈ l, d = 1) → ∀ d : ℕ, 2 ≤ d → l.count d = 0 := by
    intro l hl d hd
    rw [List.count_eq_zero]
    intro hm
    have := hl d hm
    omega
  constructor
  · rw [hperm0.count_eq, houtdec, hmapM]
    simp only [List.count_append, List.map_reverse, List.count_reverse, hA_no2]
    simp
    omega
  · intro d hd
    rw [hperm0.count_eq, houtdec]
    have hm : (M.map (· + 1)).count (d+1) = 0 := by
      rw [count_map_succ]; exact hconst M hM1 d hd
    have hxdec : ds.count d = A.count d := by
      conv_lhs => rw [hsplit]
      rw [List.count_append, List.count_append, hconst M hM1 d hd, hconst T hT1 d hd]
      omega
    simp only [List.count_append, count_map_succ, hm, List.count_reverse]
    change _ = 2 * ds.count d
    omega

set_option maxHeartbeats 800000 in
/-- On ANY `G` or `B` step (gain-nonuniform) with `9 ∉ x'` and `4 ≤ c_1(x')`:
1. `3, 4, 5 ∉ x'`;
2. If additionally `4 ∉ rats x ∧ 5 ∉ rats x`, then `8 ∉ x'`. -/
theorem gain_nonunif_gt3_structure {x : ℕ}
    (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hno9' : 9 ∉ Nat.digits 10 (rats (rats x)))
    (hgain_nu : S (rats (rats x)) + 9 * L x ≠ 2 * S (rats x))
    (hc1_ge4 : 4 ≤ (Nat.digits 10 (rats (rats x))).count 1) :
    (3 ∉ Nat.digits 10 (rats (rats x)) ∧
     4 ∉ Nat.digits 10 (rats (rats x)) ∧
     5 ∉ Nat.digits 10 (rats (rats x))) ∧
    (4 ∉ Nat.digits 10 (rats x) → 5 ∉ Nat.digits 10 (rats x) →
     8 ∉ Nat.digits 10 (rats (rats x))) := by
  set es := Nat.digits 10 (rats x)
  obtain ⟨q, hq1, hq2, hcc_eq, hq, hql, hqm, hqr, hsum_le7, hsum_ge11, hgap, hno_mid⟩ :=
    aligned_gain_nonunif_structure hx hx1 hL1 hL2 hno9' hgain_nu
  change carryCount es es.reverse 0 = 2 * q at hcc_eq
  change q < es.length at hq
  change es.length - 1 - q < es.length at hql
  change q - 1 < es.length at hqm
  change es.length - q < es.length at hqr
  change es[q]'hq + es[es.length - 1 - q]'hql ≤ 7 at hsum_le7
  change 11 ≤ es[q - 1]'hqm + es[es.length - q]'hqr at hsum_ge11
  change es[q]'hq + 4 ≤ es[q - 1]'hqm at hgap
  change ∀ d ∈ es, d ≤ es[q]'hq ∨ es[q - 1]'hqm ≤ d at hno_mid
  have hlen_es : es.length = L x := hL1
  have hge_idx : ∀ i j (hi : i < es.length) (hj : j < es.length), i ≤ j → es[j]'hj ≤ es[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx1.2.1 i j hi hj hlt
  have hlt10 : ∀ d ∈ es, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hrev : ∀ (j : ℕ) (hj : j < es.length),
      es.reverse[j]'(by simp; omega) = es[es.length - 1 - j]'(by omega) :=
    fun j hj => by rw [List.getElem_reverse]
  have hge2 : ∀ d ∈ es, 2 ≤ d := by
    intro d hd
    have hpos := hx1.2.2 d hd
    have ⟨hc0, _, hno1⟩ := aligned_flat_no_zero_no_one hx hL1 hL2
    have ⟨hdig_raw, _⟩ := raw_digits_eq_addDigits hx
    have hraw_len : L (x + Nat.ofDigits 10 (Nat.digits 10 x).reverse) = L x := by
      unfold L; rw [hdig_raw, hc0, if_pos rfl]; exact addDigits_length _ _ 0 (by simp)
    have hperm := (@rats_digits_spec x).2.2.2.1 (by omega)
    have hne1 : d ≠ 1 := by
      intro h1; subst h1
      have hmem := hperm.mem_iff.mp hd
      rw [hdig_raw, hc0, if_pos rfl] at hmem; exact hno1 hmem
    omega
  have hq_le5 : es[q]'hq ≤ 5 := by have := hge2 _ (List.getElem_mem hql); omega
  have hqm_ge8 : 8 ≤ es[q - 1]'hqm := by
    have := hge_idx q (es.length - q) hq hqr (by omega); omega
  have hqm_le9 : es[q - 1]'hqm ≤ 9 := by have := hlt10 _ (List.getElem_mem hqm); omega
  -- Split addDigits es es.reverse 0 into prefix [0..q-1], index q, mid [q+1..L-1-q], tail [L-q..L-1]
  have hpref := addDigits_full_carry_seg (es.take q) (es.reverse.take q) 0
    (by simp) (by intro h; have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega) (by omega)
    (fun d hd => hlt10 d (List.mem_of_mem_take hd))
    (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_take hd)))
    (fun j hj => by
      have hjl : j < q := by simp at hj; omega
      rw [List.getElem_take, List.getElem_take, hrev j (by omega)]
      have ha := hge_idx j (q - 1) (by omega) hqm (by omega)
      have hb := hge2 _ (List.getElem_mem (show es.length - 1 - j < es.length by omega))
      omega)
  have hsp1 := addDigits_split es es.reverse 0 q (by simp) (by omega)
  have hdrop_q : es.drop q = es[q]'hq :: es.drop (q + 1) := List.drop_eq_getElem_cons hq
  have hrdrop_q : es.reverse.drop q = es.reverse[q]'(by simp; omega) :: es.reverse.drop (q + 1) :=
    List.drop_eq_getElem_cons (by simp; omega)
  have hdiv_q : (es[q]'hq + es.reverse[q]'(by simp; omega) + 1) / 10 = 0 := by
    rw [hrev q hq]; omega
  set mid_len := es.length - 2 * q - 1
  have hsp2 := addDigits_split (es.drop (q + 1)) (es.reverse.drop (q + 1)) 0 mid_len
    (by simp) (by simp; omega)
  have htail_eq1 : (es.drop (q + 1)).drop mid_len = es.drop (es.length - q) := by
    rw [List.drop_drop]; congr 1; omega
  have htail_eq2 : (es.reverse.drop (q + 1)).drop mid_len = es.reverse.drop (es.length - q) := by
    rw [List.drop_drop]; congr 1; omega
  -- Show mid has carryCount = 0 AND tail has carryCount = q!
  have hmid_cc_and_tail :
      carryCount ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len) 0 = 0 ∧
      (addDigits ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len) 0).2 = 0 ∧
      carryCount (es.drop (es.length - q)) (es.reverse.drop (es.length - q)) 0 = q := by
    -- Wait: tail has length q and carry-in c_mid <= 1, and EVERY pair in tail has sum >= 10!
    -- Even better: for ANY c_mid ∈ {0, 1}, tail has full carry q (since es[L-q] + es[q-1] >= 11 and all later pairs >= 2 + 8 = 10)!
    set c_mid := (addDigits ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len) 0).2
    have hc_mid_le1 : c_mid ≤ 1 := (addDigits_carry_le_one
      ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len) 0 (by simp)
      (fun d hd => hlt10 d (List.mem_of_mem_drop (List.mem_of_mem_take hd)))
      (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take hd))))
      (by omega)).1
    have htail_any := addDigits_full_carry_seg (es.drop (es.length - q)) (es.reverse.drop (es.length - q)) c_mid
      (by simp) (by intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega)
      hc_mid_le1
      (fun d hd => hlt10 d (List.mem_of_mem_drop hd))
      (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_drop hd)))
      (fun j hj => by
        have hjl : es.length - q + j < es.length := by simp at hj; omega
        rw [List.getElem_drop, List.getElem_drop, hrev (es.length - q + j) hjl]
        have ha := hge_idx (es.length - 1 - (es.length - q + j)) (q - 1) (by omega) hqm (by omega)
        have hb := hge2 _ (List.getElem_mem hjl)
        by_cases hj0 : j = 0
        · subst hj0
          have h1 : es[es.length - q + 0]'hjl = es[es.length - q]'hqr := by congr 1
          have h2 : es[es.length - 1 - (es.length - q + 0)]'(by omega) = es[q - 1]'hqm := by congr 1; omega
          rw [h1, h2]; omega
        · omega)
    have hcc_tot : carryCount es es.reverse 0 =
        q + carryCount ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len) 0 + q := by
      rw [hsp1.2.2, hpref.2.1, hpref.1, hdrop_q, hrdrop_q]
      simp only [carryCount, hdiv_q, zero_add, hsp2.2.2, htail_eq1, htail_eq2]
      have ht := htail_any.2.1
      simp only [List.length_drop] at ht
      have hlen_tail : es.length - (es.length - q) = q := by omega
      have hlen_pref : (es.take q).length = q := by simp; omega
      rw [ht, hlen_tail, hlen_pref]; omega
    have hmid_cc0 : carryCount ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len) 0 = 0 := by omega
    have hmid_c0 : c_mid = 0 :=
      (addDigits_zero_carryCount_spec ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len)
        (by simp) hmid_cc0).1
    have htail_cc : carryCount (es.drop (es.length - q)) (es.reverse.drop (es.length - q)) 0 = q := by
      have ht := htail_any.2.1
      rw [hmid_c0] at ht
      simp only [List.length_drop] at ht; omega
    exact ⟨hmid_cc0, hmid_c0, htail_cc⟩
  have hmid_spec := addDigits_zero_carryCount_spec
    ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len) (by simp)
    hmid_cc_and_tail.1
  have htail_spec := addDigits_full_carryCount_spec
    (es.drop (es.length - q)) (es.reverse.drop (es.length - q)) 0 (by simp)
    (fun d hd => hlt10 d (List.mem_of_mem_drop hd))
    (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_drop hd))) (by omega)
    (by rw [hmid_cc_and_tail.2.2, List.length_drop]; omega)
  have hpref_spec := addDigits_full_carryCount_spec
    (es.take q) (es.reverse.take q) 0 (by simp)
    (fun d hd => hlt10 d (List.mem_of_mem_take hd))
    (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_take hd))) (by omega)
    hpref.2.1
  -- Express raw output digits as concatenation of the 4 pieces
  set raw_pref := (addDigits (es.take q) (es.reverse.take q) 0).1
  set d_q := (es[q]'hq + es.reverse[q]'(by simp; omega) + 1) % 10
  set raw_mid := (addDigits ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len) 0).1
  set raw_tail := (addDigits (es.drop (es.length - q)) (es.reverse.drop (es.length - q)) 0).1
  have hraw_eq : (addDigits es es.reverse 0).1 = raw_pref ++ (d_q :: (raw_mid ++ raw_tail)) := by
    rw [hsp1.1, hpref.1, hdrop_q, hrdrop_q]
    simp only [addDigits, hdiv_q, raw_pref, d_q]
    rw [hsp2.1, hmid_cc_and_tail.2.1, htail_eq1, htail_eq2]
  have ⟨_, hperm, _⟩ := gain_step_raw_perm hx1 hL1 hL2
  -- Show there exists r0 < q with es[r0] = 8 and es[L - 1 - r0] = 2 (else c_1(x') <= 3!)
  have hex_r0 : ∃ (r0 : ℕ) (hr0 : r0 < q),
      es[r0]'(by omega) = 8 ∧ es[es.length - 1 - r0]'(by omega) = 2 := by
    by_contra hnone
    push Not at hnone
    -- Count 1s in each of the 4 pieces: raw_pref <= 1, d_q != 1, raw_mid = 0, raw_tail <= 1 => total <= 3!
    have hdq_ne1 : d_q ≠ 1 := by
      dsimp only [d_q]; rw [hrev q hq]
      have ha := hge2 _ (List.getElem_mem hq)
      have hb := hge2 _ (List.getElem_mem hql)
      omega
    have hmid_no1 : 1 ∉ raw_mid := by
      intro h1
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem h1
      have hjl : j < ((es.drop (q + 1)).take mid_len).length := by
        rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
      have hsp := hmid_spec.2 j hjl
      change raw_mid[j]'hj = _ at hsp
      have h1a := hge2 _ (List.getElem_mem hjl |> List.mem_of_mem_take |> List.mem_of_mem_drop)
      have h1b := hge2 _ (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem (show j < ((es.reverse.drop (q + 1)).take mid_len).length by simp at hjl ⊢; omega)))))
      omega
    have hpref_le1 : raw_pref.count 1 ≤ 1 := by
      have hdrop_no1 : 1 ∉ raw_pref.drop 1 := by
        intro h1
        obtain ⟨r, hr, hget⟩ := List.getElem_of_mem h1
        rw [List.getElem_drop] at hget
        have hrl : 1 + r < (es.take q).length := by
          simp only [List.length_drop] at hr
          have hl : raw_pref.length = (es.take q).length := addDigits_length (es.take q) (es.reverse.take q) 0 (by simp)
          omega
        have hqlt : 1 + r < q := by simp at hrl; omega
        have hsp := hpref_spec.2 (1 + r) hrl
        rw [List.getElem_take, List.getElem_take, hrev (1 + r) (by omega)] at hsp
        simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte] at hsp
        have hsp2 : raw_pref[1 + r]'(by rw [addDigits_length _ _ 0 (by simp)]; exact hrl) =
            es[1 + r]'(by omega) + es[es.length - 1 - (1 + r)]'(by omega) + 1 - 10 := hsp.2
        have ha := hge_idx (1 + r) (q - 1) (by omega) hqm (by omega)
        have hb := hge2 _ (List.getElem_mem (show es.length - 1 - (1 + r) < es.length by omega))
        have hne := hnone (1 + r) hqlt
        by_cases h8 : es[1 + r]'(by omega) = 8
        · have := hne h8; omega
        · omega
      have hsp := (List.take_append_drop 1 raw_pref).symm
      have hc : raw_pref.count 1 = (raw_pref.take 1).count 1 := by
        conv_lhs => rw [hsp]; rw [List.count_append, List.count_eq_zero.mpr hdrop_no1, add_zero]
      have hle : (raw_pref.take 1).count 1 ≤ 1 := List.count_le_length.trans (by simp)
      omega
    have htail_le1 : raw_tail.count 1 ≤ 1 := by
      have hdrop_no1 : 1 ∉ raw_tail.drop 1 := by
        intro h1
        obtain ⟨r, hr, hget⟩ := List.getElem_of_mem h1
        rw [List.getElem_drop] at hget
        have hrl : 1 + r < (es.drop (es.length - q)).length := by
          simp only [List.length_drop] at hr
          have hl : raw_tail.length = (es.drop (es.length - q)).length :=
            addDigits_length (es.drop (es.length - q)) (es.reverse.drop (es.length - q)) 0 (by simp)
          omega
        have hqlt : es.length - q + (1 + r) < es.length := by simp at hrl; omega
        have hsp := htail_spec.2 (1 + r) hrl
        rw [List.getElem_drop, List.getElem_drop, hrev (es.length - q + (1 + r)) hqlt] at hsp
        simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte] at hsp
        have hsp2 : raw_tail[1 + r]'(by rw [addDigits_length _ _ 0 (by simp)]; exact hrl) =
            es[es.length - q + (1 + r)]'hqlt + es[es.length - 1 - (es.length - q + (1 + r))]'(by omega) + 1 - 10 := hsp.2
        set r' := es.length - 1 - (es.length - q + (1 + r))
        have hr'_lt : r' < q := by dsimp only [r']; omega
        have hr'_es : r' < es.length := by omega
        have hsp2' : raw_tail[1 + r]'(by rw [addDigits_length _ _ 0 (by simp)]; exact hrl) =
            es[es.length - q + (1 + r)]'hqlt + es[r']'hr'_es + 1 - 10 := hsp2
        have hmirror : es.length - 1 - r' = es.length - q + (1 + r) := by dsimp only [r']; omega
        have ha := hge_idx r' (q - 1) hr'_es hqm (by omega)
        have hb := hge2 _ (List.getElem_mem hqlt)
        have hne := hnone r' hr'_lt
        have heq_m : es[es.length - 1 - r']'(by omega) = es[es.length - q + (1 + r)]'hqlt := by congr 1
        by_cases h8 : es[r']'hr'_es = 8
        · have := hne h8; omega
        · omega
      have hsp := (List.take_append_drop 1 raw_tail).symm
      have hc : raw_tail.count 1 = (raw_tail.take 1).count 1 := by
        conv_lhs => rw [hsp]; rw [List.count_append, List.count_eq_zero.mpr hdrop_no1, add_zero]
      have hle : (raw_tail.take 1).count 1 ≤ 1 := List.count_le_length.trans (by simp)
      omega
    have hcnt := hperm.count_eq (a := 1)
    rw [List.count_append] at hcnt
    have h1s : ([1] : List ℕ).count 1 = 1 := by simp
    rw [h1s] at hcnt
    change (Nat.digits 10 (rats (rats x))).count 1 = (addDigits es es.reverse 0).1.count 1 + 1 at hcnt
    rw [hraw_eq, List.count_append, List.count_cons, List.count_append,
      List.count_eq_zero.mpr hmid_no1] at hcnt
    have hbeq : (d_q == 1) = false := beq_false_of_ne hdq_ne1
    rw [hbeq] at hcnt; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hcnt
    omega
  obtain ⟨r0, hr0_lt, hr0_8, hr0_2⟩ := hex_r0
  -- Hence es[q - 1] = 8, es[L - q] = 3, es[L - 1 - q] = 3!
  have hqm_eq8 : es[q - 1]'hqm = 8 := by
    have := hge_idx r0 (q - 1) (by omega) hqm (by omega); omega
  have hqr_ge3 : 3 ≤ es[es.length - q]'hqr := by omega
  have hql_le3 : es[es.length - 1 - q]'hql ≤ 3 := by
    have := hge_idx q (es.length - 1 - q) hq hql (by omega); omega
  have hqr_le_ql : es[es.length - q]'hqr ≤ es[es.length - 1 - q]'hql :=
    hge_idx (es.length - 1 - q) (es.length - q) hql hqr (by omega)
  have hqr_eq3 : es[es.length - q]'hqr = 3 := by omega
  have hql_eq3 : es[es.length - 1 - q]'hql = 3 := by omega
  -- Helper: every digit in raw_pref and raw_tail is <= 2!
  have hpref_le2 : ∀ d ∈ raw_pref, d ≤ 2 := by
    intro d hd
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hd
    have hjl : j < (es.take q).length := by rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
    have hjq : j < q := by simp at hjl; omega
    have hsp := hpref_spec.2 j hjl
    rw [List.getElem_take, List.getElem_take, hrev j (by omega)] at hsp
    have hsp2 : raw_pref[j]'hj =
        es[j]'(by omega) + es[es.length - 1 - j]'(by omega) + (if j = 0 then 0 else 1) - 10 := hsp.2
    by_cases hjr : j < r0
    · have hb := hge_idx (es.length - 1 - r0) (es.length - 1 - j) (by omega) (by omega) (by omega)
      have ha := hlt10 _ (List.getElem_mem (show j < es.length by omega))
      split_ifs at hsp2 <;> omega
    · have ha := hge_idx r0 j (by omega) (by omega) (by omega)
      have hb := hge_idx (es.length - q) (es.length - 1 - j) hqr (by omega) (by omega)
      split_ifs at hsp2 <;> omega
  have htail_le2 : ∀ d ∈ raw_tail, d ≤ 2 := by
    intro d hd
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hd
    have hjl : j < (es.drop (es.length - q)).length := by rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
    have hjq : es.length - q + j < es.length := by simp at hjl; omega
    have hsp := htail_spec.2 j hjl
    rw [List.getElem_drop, List.getElem_drop, hrev (es.length - q + j) hjq] at hsp
    have hsp2 : raw_tail[j]'hj =
        es[es.length - q + j]'hjq + es[es.length - 1 - (es.length - q + j)]'(by omega) + (if j = 0 then 0 else 1) - 10 := hsp.2
    set r := es.length - 1 - (es.length - q + j)
    have hr_lt : r < es.length := by dsimp only [r]; omega
    have hsp2' : raw_tail[j]'hj =
        es[es.length - q + j]'hjq + es[r]'hr_lt + (if j = 0 then 0 else 1) - 10 := hsp2
    by_cases hrr : r < r0
    · have hb := hge_idx (es.length - 1 - r0) (es.length - q + j) (by omega) hjq (by omega)
      have ha := hlt10 _ (List.getElem_mem hr_lt)
      split_ifs at hsp2' <;> omega
    · have ha := hge_idx r0 r (by omega) hr_lt (by omega)
      have hb := hge_idx (es.length - q) (es.length - q + j) hqr hjq (by omega)
      split_ifs at hsp2' <;> omega
  -- Helper: d_q >= 6 and every digit in raw_mid is >= 6!
  have hdq_ge6 : 6 ≤ d_q := by
    dsimp only [d_q]; rw [hrev q hq]
    have ha := hge_idx q (es.length - 1 - q) hq hql (by omega)
    omega
  have hmid_ge6 : ∀ d ∈ raw_mid, 6 ≤ d := by
    intro d hd
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hd
    have hjl : j < ((es.drop (q + 1)).take mid_len).length := by
      rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
    have hjl' : j < mid_len := by simp at hjl; omega
    have hsp := hmid_spec.2 j hjl
    rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop,
      hrev (q + 1 + j) (by omega)] at hsp
    have hsp2 : raw_mid[j]'hj = es[q + 1 + j]'(by omega) + es[es.length - 1 - (q + 1 + j)]'(by omega) := hsp
    have ha := hge_idx (q + 1 + j) (es.length - 1 - q) (by omega) hql (by omega)
    have hb := hge_idx (es.length - 1 - (q + 1 + j)) (es.length - 1 - q) (by omega) hql (by omega)
    omega
  -- Part 1: 3, 4, 5 ∉ x'!
  have hno_345 : ∀ d ∈ Nat.digits 10 (rats (rats x)), d ≠ 3 ∧ d ≠ 4 ∧ d ≠ 5 := by
    intro d hd
    have hd_raw := hperm.mem_iff.mp hd
    simp only [List.mem_append, List.mem_singleton] at hd_raw
    rcases hd_raw with hd_res | rfl
    · change d ∈ (addDigits es es.reverse 0).1 at hd_res
      rw [hraw_eq] at hd_res
      simp only [List.mem_append, List.mem_cons] at hd_res
      rcases hd_res with hp | rfl | hm | ht
      · have := hpref_le2 d hp; omega
      · omega
      · have := hmid_ge6 d hm; omega
      · have := htail_le2 d ht; omega
    · omega
  -- Part 2: if 4 ∉ es ∧ 5 ∉ es, then es[q] = 3, so d_q = 7 and every digit in raw_mid is = 6, hence 8 ∉ x'!
  have hno8_of : 4 ∉ es → 5 ∉ es → 8 ∉ Nat.digits 10 (rats (rats x)) := by
    intro hno4 hno5 h8
    have hq_le4 : es[q]'hq ≤ 4 := by omega
    have hq_eq3 : es[q]'hq = 3 := by
      have hge := hge_idx q (es.length - 1 - q) hq hql (by omega)
      have hne4 : es[q]'hq ≠ 4 := fun h => hno4 (h ▸ List.getElem_mem hq)
      omega
    have h8_raw := hperm.mem_iff.mp h8
    simp only [List.mem_append, List.mem_singleton] at h8_raw
    rcases h8_raw with h8_res | h18
    · change 8 ∈ (addDigits es es.reverse 0).1 at h8_res
      rw [hraw_eq] at h8_res
      simp only [List.mem_append, List.mem_cons] at h8_res
      rcases h8_res with hp | hdq8 | hm | ht
      · have := hpref_le2 8 hp; omega
      · dsimp only [d_q] at hdq8; rw [hrev q hq] at hdq8; omega
      · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hm
        have hjl : j < ((es.drop (q + 1)).take mid_len).length := by
          rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
        have hjl' : j < mid_len := by simp at hjl; omega
        have hsp := hmid_spec.2 j hjl
        rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop,
          hrev (q + 1 + j) (by omega)] at hsp
        have hsp2 : raw_mid[j]'hj = es[q + 1 + j]'(by omega) + es[es.length - 1 - (q + 1 + j)]'(by omega) := hsp
        have ha := hge_idx q (q + 1 + j) hq (by omega) (by omega)
        have hb := hge_idx q (es.length - 1 - (q + 1 + j)) hq (by omega) (by omega)
        omega
      · have := htail_le2 8 ht; omega
    · omega
  exact ⟨⟨fun h => (hno_345 3 h).1 rfl, fun h => (hno_345 4 h).2.1 rfl, fun h => (hno_345 5 h).2.2 rfl⟩, hno8_of⟩

/-- On a `G` step with `2 * c_1(x) > L x`, `3, 4, 5, 9 ∉ x`, `9 ∉ x'`, and `4 ≤ c_1(x')`,
digit `8` cannot appear in `x' = rats (rats x)`. -/
theorem G_maj1_no_345_next_no_8 {x : ℕ}
    (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hflat : S (rats x) = 2 * S x)
    (hnu_g : S (rats (rats x)) + 9 * L x ≠ 2 * S (rats x))
    (hno3 : 3 ∉ Nat.digits 10 x) (hno4 : 4 ∉ Nat.digits 10 x)
    (hno9' : 9 ∉ Nat.digits 10 (rats (rats x)))
    (hmaj1 : L x < 2 * (Nat.digits 10 x).count 1)
    (hc1_ge4 : 4 ≤ (Nat.digits 10 (rats (rats x))).count 1) :
    8 ∉ Nat.digits 10 (rats (rats x)) := by
  -- On flat-uniform x -> rats x with 2 * c_1(x) > L x, every digit of rats x is either 2 or d + 1 for some d ∈ x!
  set ds := Nat.digits 10 x
  set c1 := ds.count 1
  have hlen_ds : ds.length = L x := rfl
  have hmaj1' : ds.length < 2 * c1 := hmaj1
  have hge_ds : ∀ i j (hi : i < ds.length) (hj : j < ds.length), i ≤ j → ds[j]'hj ≤ ds[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx.2.1 i j hi hj hlt
  have hge1_ds : ∀ d ∈ ds, 1 ≤ d := hx.2.2
  have hlt10_ds : ∀ d ∈ ds, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  -- Last c1 entries of ds are all 1!
  have hlast_one : ∀ j (hj : j < ds.length), ds.length - c1 ≤ j → ds[j]'hj = 1 := by
    intro j hj hge
    by_contra hne1
    have hgt1 : 2 ≤ ds[j]'hj := by have := hge1_ds _ (List.getElem_mem hj); omega
    -- Then ds.take (j + 1) has NO 1s, so ds.count 1 = (ds.drop (j + 1)).count 1 <= ds.length - (j + 1) < c1!
    have hno1_take : 1 ∉ ds.take (j + 1) := by
      intro h1
      obtain ⟨r, hr, hget⟩ := List.getElem_of_mem h1
      rw [List.getElem_take] at hget
      have hrl : r < j + 1 := by simp at hr; omega
      have := hge_ds r j (by omega) hj (by omega); omega
    have hsp := (List.take_append_drop (j + 1) ds).symm
    have hc : ds.count 1 = (ds.drop (j + 1)).count 1 := by
      conv_lhs => rw [hsp]; rw [List.count_append, List.count_eq_zero.mpr hno1_take, zero_add]
    have hle : (ds.drop (j + 1)).count 1 ≤ ds.length - (j + 1) :=
      List.count_le_length.trans (by simp)
    omega
  -- Flat-uniform spec: every digit of rats x is ds[j] + ds[L - 1 - j]!
  have ⟨hdig_raw, hsum_raw⟩ := raw_digits_eq_addDigits hx
  have hcc0 : carryCount ds ds.reverse 0 = 0 := by
    change S (rats x) + 9 * carryCount ds ds.reverse 0 = 2 * S x at hsum_raw; omega
  have hspec0 := addDigits_zero_carryCount_spec ds ds.reverse (by simp) hcc0
  have hdig_ds : Nat.digits 10 (x + Nat.ofDigits 10 ds.reverse) =
      (addDigits ds ds.reverse 0).1 := by
    change Nat.digits 10 (x + Nat.ofDigits 10 ds.reverse) =
      (if (addDigits ds ds.reverse 0).2 = 0 then (addDigits ds ds.reverse 0).1
       else (addDigits ds ds.reverse 0).1 ++ [(addDigits ds ds.reverse 0).2]) at hdig_raw
    rw [hdig_raw, hspec0.1, if_pos rfl]
  have hraw_len : L (x + Nat.ofDigits 10 (Nat.digits 10 x).reverse) = L x := by
    unfold L
    change (Nat.digits 10 (x + Nat.ofDigits 10 ds.reverse)).length = ds.length
    rw [hdig_ds]; exact addDigits_length _ _ 0 (by simp)
  have hperm0 := (@rats_digits_spec x).2.2.2.1 (by omega)
  have hmem_pair : ∀ d ∈ Nat.digits 10 (rats x),
      ∃ (j : ℕ) (hj : j < ds.length), d = ds[j]'hj + ds[ds.length - 1 - j]'(by omega) := by
    intro d hd
    have h1 := hperm0.mem_iff.mp hd
    rw [hdig_ds] at h1
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem h1
    have hjl : j < ds.length := by rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
    have hsp := hspec0.2 j hjl
    rw [List.getElem_reverse] at hsp
    change (addDigits ds ds.reverse 0).1[j]'hj = d at hget
    exact ⟨j, hjl, by omega⟩
  -- Hence 4 ∉ rats x and 5 ∉ rats x (since at least one of j, L-1-j is >= L - c1, so that digit is 1!)
  have hno4_es : 4 ∉ Nat.digits 10 (rats x) := by
    intro h4
    obtain ⟨j, hj, heq⟩ := hmem_pair 4 h4
    by_cases h1 : ds.length - c1 ≤ j
    · have hdj := hlast_one j hj h1
      have h3 : ds[ds.length - 1 - j]'(by omega) = 3 := by omega
      exact hno3 (h3 ▸ List.getElem_mem _)
    · have h2 : ds.length - c1 ≤ ds.length - 1 - j := by omega
      have hdj := hlast_one (ds.length - 1 - j) (by omega) h2
      have h3 : ds[j]'hj = 3 := by omega
      exact hno3 (h3 ▸ List.getElem_mem _)
  have hno5_es : 5 ∉ Nat.digits 10 (rats x) := by
    intro h5
    obtain ⟨j, hj, heq⟩ := hmem_pair 5 h5
    by_cases h1 : ds.length - c1 ≤ j
    · have hdj := hlast_one j hj h1
      have h4 : ds[ds.length - 1 - j]'(by omega) = 4 := by omega
      exact hno4 (h4 ▸ List.getElem_mem _)
    · have h2 : ds.length - c1 ≤ ds.length - 1 - j := by omega
      have hdj := hlast_one (ds.length - 1 - j) (by omega) h2
      have h4 : ds[j]'hj = 4 := by omega
      exact hno4 (h4 ▸ List.getElem_mem _)
  exact (gain_nonunif_gt3_structure hx hx1 hL1 hL2 hno9' hnu_g hc1_ge4).2 hno4_es hno5_es

/-- If `8 ∉ x`, `9 ∉ x`, and `2 * c_1(x) > L x`, then `x` CANNOT be a `G` step with `9 ∉ x'`. -/
theorem no_G_maj1_of_no_8 {x : ℕ}
    (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hflat : S (rats x) = 2 * S x)
    (hnu_g : S (rats (rats x)) + 9 * L x ≠ 2 * S (rats x))
    (hno8 : 8 ∉ Nat.digits 10 x) (hno9 : 9 ∉ Nat.digits 10 x)
    (hno9' : 9 ∉ Nat.digits 10 (rats (rats x)))
    (hmaj1 : L x < 2 * (Nat.digits 10 x).count 1) : False := by
  set ds := Nat.digits 10 x
  set c1 := ds.count 1
  have hlen_ds : ds.length = L x := rfl
  have hmaj1' : ds.length < 2 * c1 := hmaj1
  have hge_ds : ∀ i j (hi : i < ds.length) (hj : j < ds.length), i ≤ j → ds[j]'hj ≤ ds[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx.2.1 i j hi hj hlt
  have hge1_ds : ∀ d ∈ ds, 1 ≤ d := hx.2.2
  have hle7_ds : ∀ d ∈ ds, d ≤ 7 := by
    intro d hd
    have hlt := Nat.digits_lt_base (by norm_num) hd
    have h8 : d ≠ 8 := fun h => hno8 (h ▸ hd)
    have h9 : d ≠ 9 := fun h => hno9 (h ▸ hd)
    omega
  have hlast_one : ∀ j (hj : j < ds.length), ds.length - c1 ≤ j → ds[j]'hj = 1 := by
    intro j hj hge
    by_contra hne1
    have hgt1 : 2 ≤ ds[j]'hj := by have := hge1_ds _ (List.getElem_mem hj); omega
    have hno1_take : 1 ∉ ds.take (j + 1) := by
      intro h1
      obtain ⟨r, hr, hget⟩ := List.getElem_of_mem h1
      rw [List.getElem_take] at hget
      have hrl : r < j + 1 := by simp at hr; omega
      have := hge_ds r j (by omega) hj (by omega); omega
    have hsp := (List.take_append_drop (j + 1) ds).symm
    have hc : ds.count 1 = (ds.drop (j + 1)).count 1 := by
      conv_lhs => rw [hsp]; rw [List.count_append, List.count_eq_zero.mpr hno1_take, zero_add]
    have hle : (ds.drop (j + 1)).count 1 ≤ ds.length - (j + 1) :=
      List.count_le_length.trans (by simp)
    omega
  have ⟨hdig_raw, hsum_raw⟩ := raw_digits_eq_addDigits hx
  have hcc0 : carryCount ds ds.reverse 0 = 0 := by
    change S (rats x) + 9 * carryCount ds ds.reverse 0 = 2 * S x at hsum_raw; omega
  have hspec0 := addDigits_zero_carryCount_spec ds ds.reverse (by simp) hcc0
  have hdig_ds : Nat.digits 10 (x + Nat.ofDigits 10 ds.reverse) =
      (addDigits ds ds.reverse 0).1 := by
    change Nat.digits 10 (x + Nat.ofDigits 10 ds.reverse) =
      (if (addDigits ds ds.reverse 0).2 = 0 then (addDigits ds ds.reverse 0).1
       else (addDigits ds ds.reverse 0).1 ++ [(addDigits ds ds.reverse 0).2]) at hdig_raw
    rw [hdig_raw, hspec0.1, if_pos rfl]
  have hraw_len : L (x + Nat.ofDigits 10 (Nat.digits 10 x).reverse) = L x := by
    unfold L
    change (Nat.digits 10 (x + Nat.ofDigits 10 ds.reverse)).length = ds.length
    rw [hdig_ds]; exact addDigits_length _ _ 0 (by simp)
  have hperm0 := (@rats_digits_spec x).2.2.2.1 (by omega)
  -- Every digit of rats x is <= 8 (since at least one of ds[j], ds[L-1-j] is 1, and the other <= 7)!
  have hle8_es : ∀ d ∈ Nat.digits 10 (rats x), d ≤ 8 := by
    intro d hd
    have h1 := hperm0.mem_iff.mp hd
    rw [hdig_ds] at h1
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem h1
    have hjl : j < ds.length := by rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
    have hsp := hspec0.2 j hjl
    rw [List.getElem_reverse] at hsp
    change (addDigits ds ds.reverse 0).1[j]'hj = d at hget
    have ha := hle7_ds _ (List.getElem_mem hjl)
    have hb := hle7_ds _ (List.getElem_mem (show ds.length - 1 - j < ds.length by omega))
    by_cases h : ds.length - c1 ≤ j
    · have := hlast_one j hjl h; omega
    · have := hlast_one (ds.length - 1 - j) (by omega) (by omega); omega
  -- And 2 ∈ rats x (at j = ds.length - c1, both ds[j] = 1 and ds[L - 1 - j] = 1)!
  have hc1_le : c1 ≤ ds.length := List.count_le_length
  have h2_es : 2 ∈ Nat.digits 10 (rats x) := by
    have hj : ds.length - c1 < ds.length := by omega
    have hsp := hspec0.2 (ds.length - c1) hj
    rw [List.getElem_reverse] at hsp
    have h1a := hlast_one (ds.length - c1) hj le_rfl
    have h1b := hlast_one (ds.length - 1 - (ds.length - c1)) (by omega) (by omega)
    have h2_raw : 2 ∈ (addDigits ds ds.reverse 0).1 := by
      have hget : (addDigits ds ds.reverse 0).1[ds.length - c1]'(by rw [addDigits_length _ _ 0 (by simp)]; exact hj) = 2 := by omega
      rw [← hget]; exact List.getElem_mem _
    have h2_dig : 2 ∈ Nat.digits 10 (x + Nat.ofDigits 10 ds.reverse) := by
      rw [hdig_ds]; exact h2_raw
    exact hperm0.mem_iff.mpr h2_dig
  -- So es[0] <= 8 and es[L - 1] = 2!
  set es := Nat.digits 10 (rats x)
  have hlen_es : es.length = L x := hL1
  have hL_pos : 0 < es.length := by omega
  have h0_le8 : es[0]'hL_pos ≤ 8 := hle8_es _ (List.getElem_mem hL_pos)
  have hlast_le2 : es[es.length - 1]'(by omega) ≤ 2 := by
    have h2_es' : 2 ∈ es := h2_es
    obtain ⟨i2, hi2, hget2⟩ := List.getElem_of_mem h2_es'
    have hge : ∀ i j (hi : i < es.length) (hj : j < es.length), i < j → es[j]'hj ≤ es[i]'hi :=
      List.pairwise_iff_getElem.mp hx1.2.1
    rcases eq_or_lt_of_le (show i2 ≤ es.length - 1 by omega) with rfl | hlt
    · omega
    · have := hge i2 (es.length - 1) hi2 (by omega) hlt; omega
  -- But on G (gain-nonuniform), es[0] + es[L - 1] >= 11 (since at j = 0, carry-in = 0, carry-out = 1, and 0 ∉ x')!
  obtain ⟨q, hq1, hq2, hcc_eq, hq, hql, hqm, hqr, hsum_le7, hsum_ge11, hgap, _⟩ :=
    aligned_gain_nonunif_structure hx hx1 hL1 hL2 hno9' hnu_g
  change q < es.length at hq
  change es.length - 1 - q < es.length at hql
  change q - 1 < es.length at hqm
  change es.length - q < es.length at hqr
  change es[q]'hq + es[es.length - 1 - q]'hql ≤ 7 at hsum_le7
  change 11 ≤ es[q - 1]'hqm + es[es.length - q]'hqr at hsum_ge11
  change es[q]'hq + 4 ≤ es[q - 1]'hqm at hgap
  -- Even simpler: by hpref_spec at j = 0, or directly: es[0] + es[L - 1] >= 11!
  have hge_es : ∀ i j (hi : i < es.length) (hj : j < es.length), i ≤ j → es[j]'hj ≤ es[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx1.2.1 i j hi hj hlt
  have hpref := addDigits_full_carry_seg (es.take q) (es.reverse.take q) 0
    (by simp) (by intro h; have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega) (by omega)
    (fun d hd => by have := hle8_es d (List.mem_of_mem_take hd); omega)
    (fun d hd => by have := hle8_es d (List.mem_reverse.mp (List.mem_of_mem_take hd)); omega)
    (fun j hj => by
      have hjl : j < q := by simp at hj; omega
      rw [List.getElem_take, List.getElem_take, List.getElem_reverse]
      have ha := hge_es j (q - 1) (by omega) hqm (by omega)
      have hb : 2 ≤ es[es.length - 1 - j]'(by omega) := by
        have hpos := hx1.2.2 _ (List.getElem_mem (show es.length - 1 - j < es.length by omega))
        have ⟨hc0, _, hno1⟩ := aligned_flat_no_zero_no_one hx hL1 hL2
        have hne1 : es[es.length - 1 - j]'(by omega) ≠ 1 := by
          intro h1
          have hmem := hperm0.mem_iff.mp (h1 ▸ List.getElem_mem (show es.length - 1 - j < es.length by omega))
          rw [hdig_raw, hc0, if_pos rfl] at hmem; exact hno1 hmem
        omega
      have hqm_ge8 : 8 ≤ es[q - 1]'hqm := by
        have := hge_es q (es.length - q) hq hqr (by omega)
        omega
      omega)
  have hsp1 := addDigits_split es es.reverse 0 q (by simp) (by omega)
  have h0_mem : (addDigits (es.take q) (es.reverse.take q) 0).1[0]'(by rw [addDigits_length _ _ 0 (by simp)]; simp; omega) ∈
      (addDigits es es.reverse 0).1 := by
    rw [hsp1.1]; exact List.mem_append_left _ (List.getElem_mem _)
  have ⟨_, _, hno0_raw⟩ := gain_step_raw_perm hx1 hL1 hL2
  change 0 ∉ (addDigits es es.reverse 0).1 at hno0_raw
  have h0_ne0 : (addDigits (es.take q) (es.reverse.take q) 0).1[0]'(by rw [addDigits_length _ _ 0 (by simp)]; simp; omega) ≠ 0 := by
    intro h0
    rw [h0] at h0_mem
    exact hno0_raw h0_mem
  have hpref_spec := addDigits_full_carryCount_spec (es.take q) (es.reverse.take q) 0 (by simp)
    (fun d hd => by have := hle8_es d (List.mem_of_mem_take hd); omega)
    (fun d hd => by have := hle8_es d (List.mem_reverse.mp (List.mem_of_mem_take hd)); omega) (by omega)
    hpref.2.1
  have hsp0 := hpref_spec.2 0 (by simp; omega)
  rw [List.getElem_take, List.getElem_take, List.getElem_reverse] at hsp0
  simp only [↓reduceIte, add_zero] at hsp0
  have heq_last : es[es.length - 1 - 0]'(by omega) = es[es.length - 1]'(by omega) := by congr 1
  rw [heq_last] at hsp0
  omega

set_option maxHeartbeats 600000 in
/-- Helper on `es → ds'`: if `es` is a gain-nonuniform step with `9 ∉ ds'`, `3 ∉ ds'`,
    `9 ∈ es`, and `2 ≤ es.countP (8 ≤ ·)`, then `2 ∈ es`. -/
private theorem gain_nonunif_nine_two_ge8_imp_two {x : ℕ}
    (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hno9' : 9 ∉ Nat.digits 10 (rats (rats x)))
    (hno3' : 3 ∉ Nat.digits 10 (rats (rats x)))
    (hgain_nu : S (rats (rats x)) + 9 * L x ≠ 2 * S (rats x))
    (h9_es : 9 ∈ Nat.digits 10 (rats x))
    (hcnt_ge2 : 2 ≤ (Nat.digits 10 (rats x)).countP (fun d => decide (8 ≤ d))) :
    2 ∈ Nat.digits 10 (rats x) := by
  set es := Nat.digits 10 (rats x)
  set ds' := Nat.digits 10 (rats (rats x))
  have hlen_es : es.length = L x := hL1
  have hlt10_es : ∀ d ∈ es, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hge_es : ∀ i j (hi : i < es.length) (hj : j < es.length), i ≤ j → es[j]'hj ≤ es[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx1.2.1 i j hi hj hlt
  have hrev_es : ∀ i (hi : i < es.length), es.reverse[i]'(by simp; omega) = es[es.length - 1 - i]'(by omega) :=
    fun i hi => by rw [List.getElem_reverse]
  have hge2_es : ∀ d ∈ es, 2 ≤ d := by
    intro d hd
    have hpos := hx1.2.2 d hd
    have ⟨hc0, _, hno1⟩ := aligned_flat_no_zero_no_one hx hL1 hL2
    have ⟨hdig_raw, _⟩ := raw_digits_eq_addDigits hx
    have hraw_len : L (x + Nat.ofDigits 10 (Nat.digits 10 x).reverse) = L x := by
      unfold L; rw [hdig_raw, hc0, if_pos rfl]; exact addDigits_length _ _ 0 (by simp)
    have hperm := (@rats_digits_spec x).2.2.2.1 (by omega)
    have hne1 : d ≠ 1 := by
      intro h1; subst h1
      have hmem := hperm.mem_iff.mp hd
      rw [hdig_raw, hc0, if_pos rfl] at hmem; exact hno1 hmem
    omega
  obtain ⟨q, hq1, hq2, hcc_es, hq, hql, hqm, hqr, hsum_le7, hsum_ge11, hgap, _⟩ :=
    aligned_gain_nonunif_structure hx hx1 hL1 hL2 hno9' hgain_nu
  change carryCount es es.reverse 0 = 2 * q at hcc_es
  change q < es.length at hq
  change es.length - 1 - q < es.length at hql
  change q - 1 < es.length at hqm
  change es.length - q < es.length at hqr
  change es[q]'hq + es[es.length - 1 - q]'hql ≤ 7 at hsum_le7
  change 11 ≤ es[q - 1]'hqm + es[es.length - q]'hqr at hsum_ge11
  change es[q]'hq + 4 ≤ es[q - 1]'hqm at hgap
  have hq_le5 : es[q]'hq ≤ 5 := by have := hge2_es _ (List.getElem_mem hql); omega
  have hqm_ge8 : 8 ≤ es[q - 1]'hqm := by have := hge_es q (es.length - q) hq hqr (by omega); omega
  have hql_le3 : es[es.length - 1 - q]'hql ≤ 3 := by
    have := hge_es q (es.length - 1 - q) hq hql (by omega); omega
  have hqr_le3 : es[es.length - q]'hqr ≤ 3 := (hge_es (es.length - 1 - q) (es.length - q) hql hqr (by omega)).trans hql_le3
  have hlast_le3 : es[es.length - 1]'(by omega) ≤ 3 :=
    (hge_es (es.length - q) (es.length - 1) hqr (by omega) (by omega)).trans hqr_le3
  have hq_ge2 : 2 ≤ q := by
    by_contra hlt2
    have hq_eq1 : q = 1 := by omega
    have hno8_drop : ∀ d ∈ es.drop 1, ¬ (8 ≤ d) := by
      intro d hd
      obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hd
      rw [List.getElem_drop] at hget
      have hle := hge_es q (1 + r) hq (by simp at hr; omega) (by omega)
      omega
    have hsp := (List.take_append_drop 1 es).symm
    have hcd : (es.drop 1).countP (fun d => decide (8 ≤ d)) = 0 :=
      List.countP_eq_zero.mpr (fun d hd => by simp [hno8_drop d hd])
    have hc : es.countP (fun d => decide (8 ≤ d)) = (es.take 1).countP (fun d => decide (8 ≤ d)) := by
      conv_lhs => rw [hsp]; rw [List.countP_append, hcd, add_zero]
    have hle1 : (es.take 1).countP (fun d => decide (8 ≤ d)) ≤ 1 := List.countP_le_length.trans (by simp)
    omega
  have hes0_eq9 : es[0]'(by omega) = 9 := by
    obtain ⟨i9, hi9, hget9⟩ := List.getElem_of_mem h9_es
    have hge := hge_es 0 i9 (by omega) hi9 (by omega)
    have hlt := hlt10_es _ (List.getElem_mem (show 0 < es.length by omega))
    omega
  by_contra hno2_es
  have hes_last_eq3 : es[es.length - 1]'(by omega) = 3 := by
    have hne2 : es[es.length - 1]'(by omega) ≠ 2 := fun h => hno2_es (h ▸ List.getElem_mem _)
    have hge2 := hge2_es _ (List.getElem_mem (show es.length - 1 < es.length by omega))
    omega
  have hpref := addDigits_full_carry_seg (es.take q) (es.reverse.take q) 0
    (by simp) (by intro h; have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega) (by omega)
    (fun d hd => hlt10_es d (List.mem_of_mem_take hd))
    (fun d hd => hlt10_es d (List.mem_reverse.mp (List.mem_of_mem_take hd)))
    (fun j hj => by
      have hjl : j < q := by simp at hj; omega
      rw [List.getElem_take, List.getElem_take, hrev_es j (by omega)]
      have ha := hge_es j (q - 1) (by omega) hqm (by omega)
      have hb := hge2_es _ (List.getElem_mem (show es.length - 1 - j < es.length by omega))
      omega)
  have hsp1 := addDigits_split es es.reverse 0 q (by simp) (by omega)
  have hdrop_q : es.drop q = es[q]'hq :: es.drop (q + 1) := List.drop_eq_getElem_cons hq
  have hrdrop_q : es.reverse.drop q = es.reverse[q]'(by simp; omega) :: es.reverse.drop (q + 1) :=
    List.drop_eq_getElem_cons (by simp; omega)
  have hdiv_q : (es[q]'hq + es.reverse[q]'(by simp; omega) + 1) / 10 = 0 := by rw [hrev_es q hq]; omega
  set mid_len := es.length - 2 * q - 1
  have hsp2 := addDigits_split (es.drop (q + 1)) (es.reverse.drop (q + 1)) 0 mid_len (by simp) (by simp; omega)
  have htail_eq1 : (es.drop (q + 1)).drop mid_len = es.drop (es.length - q) := by rw [List.drop_drop]; congr 1; omega
  have htail_eq2 : (es.reverse.drop (q + 1)).drop mid_len = es.reverse.drop (es.length - q) := by rw [List.drop_drop]; congr 1; omega
  have hmid_cc_and_tail :
      (addDigits ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len) 0).2 = 0 ∧
      carryCount (es.drop (es.length - q)) (es.reverse.drop (es.length - q)) 0 = q := by
    set c_mid := (addDigits ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len) 0).2
    have hc_mid_le1 : c_mid ≤ 1 := (addDigits_carry_le_one
      ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len) 0 (by simp)
      (fun d hd => hlt10_es d (List.mem_of_mem_drop (List.mem_of_mem_take hd)))
      (fun d hd => hlt10_es d (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take hd))))
      (by omega)).1
    have htail_any := addDigits_full_carry_seg (es.drop (es.length - q)) (es.reverse.drop (es.length - q)) c_mid
      (by simp) (by intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega)
      hc_mid_le1
      (fun d hd => hlt10_es d (List.mem_of_mem_drop hd))
      (fun d hd => hlt10_es d (List.mem_reverse.mp (List.mem_of_mem_drop hd)))
      (fun j hj => by
        have hjl : es.length - q + j < es.length := by simp at hj; omega
        rw [List.getElem_drop, List.getElem_drop, hrev_es (es.length - q + j) hjl]
        have ha := hge_es (es.length - 1 - (es.length - q + j)) (q - 1) (by omega) hqm (by omega)
        have hb := hge2_es _ (List.getElem_mem hjl)
        by_cases hj0 : j = 0
        · subst hj0
          have h1 : es[es.length - q + 0]'hjl = es[es.length - q]'hqr := by congr 1
          have h2 : es[es.length - 1 - (es.length - q + 0)]'(by omega) = es[q - 1]'hqm := by congr 1; omega
          rw [h1, h2]; omega
        · omega)
    have hcc_tot : carryCount es es.reverse 0 =
        q + carryCount ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len) 0 + q := by
      rw [hsp1.2.2, hpref.2.1, hpref.1, hdrop_q, hrdrop_q]
      simp only [carryCount, hdiv_q, zero_add, hsp2.2.2, htail_eq1, htail_eq2]
      have ht := htail_any.2.1; simp only [List.length_drop] at ht
      have hlen_tail : es.length - (es.length - q) = q := by omega
      have hlen_pref : (es.take q).length = q := by simp; omega
      rw [ht, hlen_tail, hlen_pref]; omega
    have hmid_cc0 : carryCount ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len) 0 = 0 := by omega
    have hmid_c0 : c_mid = 0 :=
      (addDigits_zero_carryCount_spec ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len)
        (by simp) hmid_cc0).1
    have htail_cc : carryCount (es.drop (es.length - q)) (es.reverse.drop (es.length - q)) 0 = q := by
      have ht := htail_any.2.1; rw [hmid_c0] at ht; simp only [List.length_drop] at ht; omega
    exact ⟨hmid_c0, htail_cc⟩
  have htail_spec := addDigits_full_carryCount_spec
    (es.drop (es.length - q)) (es.reverse.drop (es.length - q)) 0 (by simp)
    (fun d hd => hlt10_es d (List.mem_of_mem_drop hd))
    (fun d hd => hlt10_es d (List.mem_reverse.mp (List.mem_of_mem_drop hd))) (by omega)
    (by rw [hmid_cc_and_tail.2, List.length_drop]; omega)
  have hraw_eq : (addDigits es es.reverse 0).1 =
      (addDigits (es.take q) (es.reverse.take q) 0).1 ++
      (((es[q]'hq + es.reverse[q]'(by simp; omega) + 1) % 10) ::
      ((addDigits ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len) 0).1 ++
       (addDigits (es.drop (es.length - q)) (es.reverse.drop (es.length - q)) 0).1)) := by
    rw [hsp1.1, hpref.1, hdrop_q, hrdrop_q]
    simp only [addDigits, hdiv_q]
    rw [hsp2.1, hmid_cc_and_tail.1, htail_eq1, htail_eq2]
  have ⟨_, hperm1, _⟩ := gain_step_raw_perm hx1 hL1 hL2
  have hsp := htail_spec.2 (q - 1) (by simp; omega)
  rw [List.getElem_drop, List.getElem_drop, hrev_es (es.length - q + (q - 1)) (by omega)] at hsp
  have hne0 : q - 1 ≠ 0 := by omega
  rw [if_neg hne0] at hsp
  have heq1 : es[es.length - q + (q - 1)]'(by omega) = es[es.length - 1]'(by omega) := by congr 1; omega
  have heq2 : es[es.length - 1 - (es.length - q + (q - 1))]'(by omega) = es[0]'(by omega) := by congr 1; omega
  rw [heq1, heq2] at hsp
  have h3_tail : 3 ∈ (addDigits (es.drop (es.length - q)) (es.reverse.drop (es.length - q)) 0).1 := by
    have hg : (addDigits (es.drop (es.length - q)) (es.reverse.drop (es.length - q)) 0).1[q - 1]'(by rw [addDigits_length _ _ 0 (by simp)]; simp; omega) = 3 := by
      have hsp2 := hsp.2; omega
    rw [← hg]; exact List.getElem_mem _
  exact hno3' (hperm1.symm.mem_iff.mp (List.mem_append_left _ (by rw [hraw_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ h3_tail)))))


set_option maxHeartbeats 600000 in
/-- Helper on `x → es`: proves exact digit constraints on `es = digits(rats x)` without keeping `es → ds'` in context. -/
private theorem B_no_five_to_flat_nonunif_es_props {x : ℕ}
    (hx : RatsNormal x) (hx1 : RatsNormal (rats x)) (hx2 : RatsNormal (rats (rats x)))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hL3 : L (rats (rats (rats x))) = L x + 1)
    (hL4 : L (rats (rats (rats (rats x)))) = L x + 2)
    (hno5 : 5 ∉ Nat.digits 10 x)
    (hno9' : 9 ∉ Nat.digits 10 (rats (rats x)))
    (hflat_nu : S (rats x) ≠ 2 * S x)
    (hgain_nu : S (rats (rats x)) + 9 * L x ≠ 2 * S (rats x))
    (hflat_nu' : S (rats (rats (rats x))) ≠ 2 * S (rats (rats x))) :
    2 ∈ Nat.digits 10 (rats x) ∧
    4 ∉ Nat.digits 10 (rats x) ∧
    5 ∉ Nat.digits 10 (rats x) ∧
    2 ≤ (Nat.digits 10 (rats x)).countP (fun d => decide (8 ≤ d)) := by
  set ds := Nat.digits 10 x
  set es := Nat.digits 10 (rats x)
  have hlen_ds : ds.length = L x := rfl
  have hlt10_ds : ∀ d ∈ ds, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hge_ds : ∀ i j (hi : i < ds.length) (hj : j < ds.length), i ≤ j → ds[j]'hj ≤ ds[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx.2.1 i j hi hj hlt
  have hrev_ds : ∀ i (hi : i < ds.length), ds.reverse[i]'(by simp; omega) = ds[ds.length - 1 - i]'(by omega) :=
    fun i hi => by rw [List.getElem_reverse]
  obtain ⟨p, hp1, hp2, hcc_ds, _, _, _, hp1_le7, _, _, _, _, hL1p_ge5⟩ :=
    flat_nonunif_exact_structure hx hL1 hL2 hflat_nu
  obtain ⟨_, _, _, _, hno3', _, _, _, _, _, _, _, _⟩ :=
    flat_nonunif_exact_structure hx2 (by rw [hL2, hL3]) (by rw [hL2, hL4]) hflat_nu'
  have ⟨_, hno7_es, _⟩ := gain_nonunif_missing_6_7_and_max_ge_8 hx hx1 hL1 hL2 hno9' hgain_nu
  have hp_lt : p < ds.length := by omega
  have hp1_lt : p - 1 < ds.length := by omega
  have hLp_lt : ds.length - p < ds.length := by omega
  have hL1p_lt : ds.length - 1 - p < ds.length := by omega
  have hL1p_ge6 : 6 ≤ ds[ds.length - 1 - p]'hL1p_lt := by
    have h5 : 5 ≤ ds[ds.length - 1 - p]'hL1p_lt := hL1p_ge5 hL1p_lt
    have hne5 : ds[ds.length - 1 - p]'hL1p_lt ≠ 5 := fun h => hno5 (h ▸ List.getElem_mem hL1p_lt)
    omega
  have hds_p1_le7 : ds[p - 1]'hp1_lt ≤ 7 := hp1_le7 hp1_lt
  have hds_p_le7 : ds[p]'hp_lt ≤ 7 := (hge_ds (p - 1) p hp1_lt hp_lt (by omega)).trans hds_p1_le7
  have ⟨hdig0, _⟩ := raw_digits_eq_addDigits hx
  have ⟨hc0_flat, _, _⟩ := aligned_flat_no_zero_no_one hx hL1 hL2
  have hraw0_len : L (x + Nat.ofDigits 10 (Nat.digits 10 x).reverse) = L x := by
    unfold L; rw [hdig0, hc0_flat, if_pos rfl]; exact addDigits_length _ _ 0 (by simp)
  have hperm0' : es.Perm (addDigits ds ds.reverse 0).1 := by
    have h := (@rats_digits_spec x).2.2.2.1 (by omega)
    rw [hdig0, hc0_flat, if_pos rfl] at h; exact h
  have hxsp1 := addDigits_split ds ds.reverse 0 p (by simp) (by omega)
  set xmid_len := ds.length - 2 * p
  have hxsp2 := addDigits_split (ds.drop p) (ds.reverse.drop p)
    (addDigits (ds.take p) (ds.reverse.take p) 0).2 xmid_len (by simp) (by simp [xmid_len]; omega)
  have hxtail1 : (ds.drop p).drop xmid_len = ds.drop (ds.length - p) := by rw [List.drop_drop]; congr 1; omega
  have hxtail2 : (ds.reverse.drop p).drop xmid_len = ds.reverse.drop (ds.length - p) := by rw [List.drop_drop]; congr 1; omega
  have hx_cc :
      carryCount (ds.take p) (ds.reverse.take p) 0 = 0 ∧
      (addDigits (ds.take p) (ds.reverse.take p) 0).2 = 0 ∧
      carryCount ((ds.drop p).take xmid_len) ((ds.reverse.drop p).take xmid_len) 0 = xmid_len ∧
      (addDigits ((ds.drop p).take xmid_len) ((ds.reverse.drop p).take xmid_len) 0).2 = 1 ∧
      carryCount (ds.drop (ds.length - p)) (ds.reverse.drop (ds.length - p)) 1 = 0 := by
    have hmid_full := addDigits_full_carry_seg
      ((ds.drop p).take xmid_len) ((ds.reverse.drop p).take xmid_len)
      (addDigits (ds.take p) (ds.reverse.take p) 0).2 (by simp)
      (by intro h; have := congrArg List.length h; simp only [List.length_take, List.length_drop, List.length_nil] at this; omega)
      (addDigits_carry_le_one (ds.take p) (ds.reverse.take p) 0 (by simp)
        (fun d hd => hlt10_ds d (List.mem_of_mem_take hd))
        (fun d hd => hlt10_ds d (List.mem_reverse.mp (List.mem_of_mem_take hd))) (by omega)).1
      (fun d hd => hlt10_ds d (List.mem_of_mem_drop (List.mem_of_mem_take hd)))
      (fun d hd => hlt10_ds d (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take hd))))
      (fun j hj => by
        have hjl : j < xmid_len := by simp at hj; omega
        rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop, hrev_ds (p + j) (by omega)]
        have ha := hge_ds (p + j) (ds.length - 1 - p) (by omega) hL1p_lt (by omega)
        have hb := hge_ds (ds.length - 1 - (p + j)) (ds.length - 1 - p) (by omega) hL1p_lt (by omega)
        omega)
    have hcc_eq : carryCount ds ds.reverse 0 =
        carryCount (ds.take p) (ds.reverse.take p) 0 + xmid_len +
        carryCount (ds.drop (ds.length - p)) (ds.reverse.drop (ds.length - p)) 1 := by
      rw [hxsp1.2.2, hxsp2.2.2, hxtail1, hxtail2, hmid_full.2.1, hmid_full.1]
      have hl : ((ds.drop p).take xmid_len).length = xmid_len := by simp [xmid_len]; omega
      rw [hl]; omega
    change carryCount ds ds.reverse 0 = ds.length - 2 * p at hcc_ds
    have hcp0 : carryCount (ds.take p) (ds.reverse.take p) 0 = 0 := by omega
    have hct0 : carryCount (ds.drop (ds.length - p)) (ds.reverse.drop (ds.length - p)) 1 = 0 := by omega
    have hpc0 : (addDigits (ds.take p) (ds.reverse.take p) 0).2 = 0 :=
      (addDigits_zero_carryCount_spec (ds.take p) (ds.reverse.take p) (by simp) hcp0).1
    have hmid_cc : carryCount ((ds.drop p).take xmid_len) ((ds.reverse.drop p).take xmid_len) 0 = xmid_len := by
      have h := hmid_full.2.1; rw [hpc0] at h
      have hl : ((ds.drop p).take xmid_len).length = xmid_len := by simp [xmid_len]; omega
      rw [hl] at h; exact h
    have hmid_c1 : (addDigits ((ds.drop p).take xmid_len) ((ds.reverse.drop p).take xmid_len) 0).2 = 1 := by
      have h := hmid_full.1; rw [hpc0] at h; exact h
    exact ⟨hcp0, hpc0, hmid_cc, hmid_c1, hct0⟩
  have hxpref_spec := addDigits_zero_carryCount_spec (ds.take p) (ds.reverse.take p) (by simp) hx_cc.1
  have hxmid_spec := addDigits_full_carryCount_spec
    ((ds.drop p).take xmid_len) ((ds.reverse.drop p).take xmid_len) 0 (by simp)
    (fun d hd => hlt10_ds d (List.mem_of_mem_drop (List.mem_of_mem_take hd)))
    (fun d hd => hlt10_ds d (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take hd)))) (by omega)
    (by rw [hx_cc.2.2.1]; simp [xmid_len]; omega)
  set xraw_pref := (addDigits (ds.take p) (ds.reverse.take p) 0).1
  set xraw_mid := (addDigits ((ds.drop p).take xmid_len) ((ds.reverse.drop p).take xmid_len) 0).1
  set xraw_tail := (addDigits (ds.drop (ds.length - p)) (ds.reverse.drop (ds.length - p)) 1).1
  have hxraw_eq : (addDigits ds ds.reverse 0).1 = xraw_pref ++ (xraw_mid ++ xraw_tail) := by
    have h2 := hxsp2.1; rw [hx_cc.2.1] at h2
    rw [hxsp1.1, hx_cc.2.1, h2, hx_cc.2.2.2.1, hxtail1, hxtail2]
  have hxtail_drop : ds.drop (ds.length - p) = ds[ds.length - p]'hLp_lt :: ds.drop (ds.length - p + 1) :=
    List.drop_eq_getElem_cons hLp_lt
  have hxtail_rdrop : ds.reverse.drop (ds.length - p) =
      ds.reverse[ds.length - p]'(by simp; omega) :: ds.reverse.drop (ds.length - p + 1) :=
    List.drop_eq_getElem_cons (by simp; omega)
  have hxtail_hd_lt10 : ds[ds.length - p]'hLp_lt + ds.reverse[ds.length - p]'(by simp; omega) + 1 < 10 := by
    have hct := hx_cc.2.2.2.2; rw [hxtail_drop, hxtail_rdrop] at hct; simp only [carryCount] at hct; omega
  have hxtail_div0 : (ds[ds.length - p]'hLp_lt + ds.reverse[ds.length - p]'(by simp; omega) + 1) / 10 = 0 := by omega
  have hxtail_cc0 : carryCount (ds.drop (ds.length - p + 1)) (ds.reverse.drop (ds.length - p + 1)) 0 = 0 := by
    have hct := hx_cc.2.2.2.2; rw [hxtail_drop, hxtail_rdrop] at hct; simp only [carryCount, hxtail_div0] at hct; omega
  have hxtail_eq : xraw_tail =
      ((ds[ds.length - p]'hLp_lt + ds.reverse[ds.length - p]'(by simp; omega) + 1) % 10) ::
      (addDigits (ds.drop (ds.length - p + 1)) (ds.reverse.drop (ds.length - p + 1)) 0).1 := by
    dsimp only [xraw_tail]; rw [hxtail_drop, hxtail_rdrop]; simp only [addDigits, hxtail_div0]
  have hxtail_spec := addDigits_zero_carryCount_spec
    (ds.drop (ds.length - p + 1)) (ds.reverse.drop (ds.length - p + 1)) (by simp) hxtail_cc0
  have hcnt_ge2 : 2 ≤ es.countP (fun d => decide (8 ≤ d)) := by
    have hp0_ge7 : 7 ≤ xraw_pref[0]'(by rw [addDigits_length _ _ 0 (by simp)]; simp; omega) := by
      have hsp := hxpref_spec.2 0 (by simp; omega)
      rw [List.getElem_take, List.getElem_take, hrev_ds 0 (by omega)] at hsp
      have ha := hge_ds 0 (ds.length - 1 - p) (by omega) hL1p_lt (by omega)
      have hb := hx.2.2 _ (List.getElem_mem (show ds.length - 1 - 0 < ds.length by omega))
      change xraw_pref[0]'_ = _ at hsp; omega
    have ht0_ge7 : 7 ≤ xraw_tail[0]'(by rw [addDigits_length _ _ 1 (by simp)]; simp; omega) := by
      have hget : xraw_tail[0]'(by rw [addDigits_length _ _ 1 (by simp)]; simp; omega) =
          (ds[ds.length - p]'hLp_lt + ds.reverse[ds.length - p]'(by simp; omega) + 1) % 10 := by simp [hxtail_eq]
      rw [hrev_ds (ds.length - p) hLp_lt] at hget hxtail_hd_lt10
      have ha : 6 ≤ ds[ds.length - 1 - (ds.length - p)]'(by omega) :=
        hL1p_ge6.trans (hge_ds (ds.length - 1 - (ds.length - p)) (ds.length - 1 - p) (by omega) hL1p_lt (by omega))
      have hb := hx.2.2 _ (List.getElem_mem hLp_lt); omega
    have hp0_mem : xraw_pref[0]'(by rw [addDigits_length _ _ 0 (by simp)]; simp; omega) ∈ es :=
      hperm0'.mem_iff.mpr (by rw [hxraw_eq]; exact List.mem_append_left _ (List.getElem_mem _))
    have ht0_mem : xraw_tail[0]'(by rw [addDigits_length _ _ 1 (by simp)]; simp; omega) ∈ es :=
      hperm0'.mem_iff.mpr (by rw [hxraw_eq]; exact List.mem_append_right _ (List.mem_append_right _ (List.getElem_mem _)))
    have hp0_ge8 : 8 ≤ xraw_pref[0]'(by rw [addDigits_length _ _ 0 (by simp)]; simp; omega) := by
      have hne7 : xraw_pref[0]'(by rw [addDigits_length _ _ 0 (by simp)]; simp; omega) ≠ 7 := fun h => hno7_es (h ▸ hp0_mem)
      omega
    have ht0_ge8 : 8 ≤ xraw_tail[0]'(by rw [addDigits_length _ _ 1 (by simp)]; simp; omega) := by
      have hne7 : xraw_tail[0]'(by rw [addDigits_length _ _ 1 (by simp)]; simp; omega) ≠ 7 := fun h => hno7_es (h ▸ ht0_mem)
      omega
    rw [hperm0'.countP_eq, hxraw_eq, List.countP_append, List.countP_append]
    have h1 : 1 ≤ xraw_pref.countP (fun d => decide (8 ≤ d)) :=
      List.countP_pos_iff.mpr ⟨_, List.getElem_mem _, decide_eq_true hp0_ge8⟩
    have h2 : 1 ≤ xraw_tail.countP (fun d => decide (8 ≤ d)) :=
      List.countP_pos_iff.mpr ⟨_, List.getElem_mem _, decide_eq_true ht0_ge8⟩
    omega
  -- Prove ds[p] = 6!
  have hds_p_eq6 : ds[p]'hp_lt = 6 := by
    by_contra hne6
    have hds_p_eq7 : ds[p]'hp_lt = 7 := by
      have hge := hge_ds p (ds.length - 1 - p) hp_lt hL1p_lt (by omega); omega
    have hds_p1_eq7 : ds[p - 1]'hp1_lt = 7 := by
      have hge := hge_ds (p - 1) p hp1_lt hp_lt (by omega); omega
    have h9_es : 9 ∈ es := by
      have hget : xraw_tail[0]'(by rw [addDigits_length _ _ 1 (by simp)]; simp; omega) = 9 := by
        have hg0 : xraw_tail[0]'(by rw [addDigits_length _ _ 1 (by simp)]; simp; omega) =
            (ds[ds.length - p]'hLp_lt + ds.reverse[ds.length - p]'(by simp; omega) + 1) % 10 := by simp [hxtail_eq]
        rw [hg0]; rw [hrev_ds (ds.length - p) hLp_lt] at hxtail_hd_lt10 ⊢
        have heq_p1 : ds[ds.length - 1 - (ds.length - p)]'(by omega) = ds[p - 1]'hp1_lt := by congr 1; omega
        rw [heq_p1] at hxtail_hd_lt10 ⊢
        have hb := hx.2.2 _ (List.getElem_mem hLp_lt); omega
      rw [← hget]
      exact hperm0'.mem_iff.mpr (by rw [hxraw_eq]; exact List.mem_append_right _ (List.mem_append_right _ (List.getElem_mem _)))
    have h2_es := gain_nonunif_nine_two_ge8_imp_two hx hx1 hL1 hL2 hno9' hno3' hgain_nu h9_es hcnt_ge2
    have h2_raw := hperm0'.mem_iff.mp h2_es
    rw [hxraw_eq] at h2_raw; simp only [List.mem_append] at h2_raw
    rcases h2_raw with hp_m | hm_m | ht_m
    · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hp_m
      have hjl : j < (ds.take p).length := by rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
      have hsp := hxpref_spec.2 j hjl
      rw [List.getElem_take, List.getElem_take, hrev_ds j (by simp at hjl; omega)] at hsp
      change xraw_pref[j]'hj = _ at hsp
      have ha := hge_ds j (ds.length - 1 - p) (by simp at hjl; omega) hL1p_lt (by simp at hjl; omega)
      have hb := hx.2.2 _ (List.getElem_mem (show ds.length - 1 - j < ds.length by simp at hjl; omega))
      omega
    · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hm_m
      have hjl : j < ((ds.drop p).take xmid_len).length := by rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
      have hjl' : j < xmid_len := by simp at hjl; omega
      have hsp := hxmid_spec.2 j hjl
      rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop, hrev_ds (p + j) (by omega)] at hsp
      have hsp2 : xraw_mid[j]'hj = ds[p + j]'(by omega) + ds[ds.length - 1 - (p + j)]'(by omega) + (if j = 0 then 0 else 1) - 10 := hsp.2
      by_cases hj0 : j = 0
      · subst hj0
        have heq1 : ds[p + 0]'(by omega) = ds[p]'hp_lt := by congr 1
        have heq2 : ds[ds.length - 1 - (p + 0)]'(by omega) = ds[ds.length - 1 - p]'hL1p_lt := by congr 1
        rw [heq1, heq2] at hsp2; simp only [↓reduceIte, add_zero] at hsp2; omega
      · have ha := hge_ds (p + j) (ds.length - 1 - p) (by omega) hL1p_lt (by omega)
        have hb := hge_ds (ds.length - 1 - (p + j)) (ds.length - 1 - p) (by omega) hL1p_lt (by omega)
        rw [if_neg hj0] at hsp2; omega
    · rw [hxtail_eq, List.mem_cons] at ht_m
      rcases ht_m with hhd | htl
      · rw [hrev_ds (ds.length - p) hLp_lt] at hhd hxtail_hd_lt10
        have ha : 6 ≤ ds[ds.length - 1 - (ds.length - p)]'(by omega) :=
          hL1p_ge6.trans (hge_ds (ds.length - 1 - (ds.length - p)) (ds.length - 1 - p) (by omega) hL1p_lt (by omega))
        have hb := hx.2.2 _ (List.getElem_mem hLp_lt); omega
      · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem htl
        have hjl : j < (ds.drop (ds.length - p + 1)).length := by rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
        have hsp := hxtail_spec.2 j hjl
        rw [List.getElem_drop, List.getElem_drop, hrev_ds (ds.length - p + 1 + j) (by simp at hjl; omega)] at hsp
        have ha : 6 ≤ ds[ds.length - 1 - (ds.length - p + 1 + j)]'(by simp at hjl; omega) :=
          hL1p_ge6.trans (hge_ds _ (ds.length - 1 - p) (by simp at hjl; omega) hL1p_lt (by simp at hjl; omega))
        have hb := hx.2.2 _ (List.getElem_mem (show ds.length - p + 1 + j < ds.length by simp at hjl; omega))
        omega
  have h2_es : 2 ∈ es := by
    have hsp := hxmid_spec.2 0 (by simp [xmid_len]; omega)
    rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop, hrev_ds (p + 0) (by omega)] at hsp
    simp only [↓reduceIte, add_zero] at hsp
    have h1 : ds[p + 0]'(by omega) = 6 := by
      have : ds[p + 0]'(by omega) = ds[p]'hp_lt := by congr 1
      omega
    have h2 : ds[ds.length - 1 - p]'hL1p_lt = 6 := by
      have := hge_ds p (ds.length - 1 - p) hp_lt hL1p_lt (by omega); omega
    have hsp2 : xraw_mid[0]'(by rw [addDigits_length _ _ 0 (by simp)]; simp [xmid_len]; omega) = 2 := by
      have h' : xraw_mid[0]'(by rw [addDigits_length _ _ 0 (by simp)]; simp [xmid_len]; omega) =
          ds[p + 0]'(by omega) + ds[ds.length - 1 - p]'hL1p_lt - 10 := hsp.2
      omega
    rw [← hsp2]
    exact hperm0'.mem_iff.mpr (by rw [hxraw_eq]; exact List.mem_append_right _ (List.mem_append_left _ (List.getElem_mem _)))
  have hno4_es : 4 ∉ es ∧ 5 ∉ es := by
    suffices h : ∀ d ∈ es, d ≠ 4 ∧ d ≠ 5 by exact ⟨fun h4 => (h 4 h4).1 rfl, fun h5 => (h 5 h5).2 rfl⟩
    intro d hd
    have hd_raw := hperm0'.mem_iff.mp hd
    rw [hxraw_eq] at hd_raw; simp only [List.mem_append] at hd_raw
    rcases hd_raw with hp_m | hm_m | ht_m
    · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hp_m
      have hjl : j < (ds.take p).length := by rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
      have hsp := hxpref_spec.2 j hjl
      rw [List.getElem_take, List.getElem_take, hrev_ds j (by simp at hjl; omega)] at hsp
      change xraw_pref[j]'hj = _ at hsp
      have ha := hge_ds j (ds.length - 1 - p) (by simp at hjl; omega) hL1p_lt (by simp at hjl; omega)
      have hb := hx.2.2 _ (List.getElem_mem (show ds.length - 1 - j < ds.length by simp at hjl; omega))
      omega
    · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hm_m
      have hjl : j < ((ds.drop p).take xmid_len).length := by rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
      have hjl' : j < xmid_len := by simp at hjl; omega
      have hsp := hxmid_spec.2 j hjl
      rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop, hrev_ds (p + j) (by omega)] at hsp
      have hsp2 : xraw_mid[j]'hj = ds[p + j]'(by omega) + ds[ds.length - 1 - (p + j)]'(by omega) + (if j = 0 then 0 else 1) - 10 := hsp.2
      have ha := hge_ds p (p + j) hp_lt (by omega) (by omega)
      have hb := hge_ds p (ds.length - 1 - (p + j)) hp_lt (by omega) (by omega)
      split_ifs at hsp2 <;> omega
    · rw [hxtail_eq, List.mem_cons] at ht_m
      rcases ht_m with hhd | htl
      · rw [hrev_ds (ds.length - p) hLp_lt] at hhd hxtail_hd_lt10
        have ha : 6 ≤ ds[ds.length - 1 - (ds.length - p)]'(by omega) :=
          hL1p_ge6.trans (hge_ds (ds.length - 1 - (ds.length - p)) (ds.length - 1 - p) (by omega) hL1p_lt (by omega))
        have hb := hx.2.2 _ (List.getElem_mem hLp_lt); omega
      · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem htl
        have hjl : j < (ds.drop (ds.length - p + 1)).length := by rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
        have hsp := hxtail_spec.2 j hjl
        rw [List.getElem_drop, List.getElem_drop, hrev_ds (ds.length - p + 1 + j) (by simp at hjl; omega)] at hsp
        have ha : 6 ≤ ds[ds.length - 1 - (ds.length - p + 1 + j)]'(by simp at hjl; omega) :=
          hL1p_ge6.trans (hge_ds _ (ds.length - 1 - p) (by simp at hjl; omega) hL1p_lt (by simp at hjl; omega))
        have hb := hx.2.2 _ (List.getElem_mem (show ds.length - p + 1 + j < ds.length by simp at hjl; omega))
        omega
  exact ⟨h2_es, hno4_es.1, hno4_es.2, hcnt_ge2⟩


private lemma B_no_five_prop5_seven_mem {x' : ℕ}
    (hx2 : RatsNormal x')
    (hL3' : L (rats x') = L x') (hL4' : L (rats (rats x')) = L x' + 1)
    (hno9' : 9 ∉ Nat.digits 10 x')
    (hc1_ge2 : 2 ≤ (Nat.digits 10 x').count 1)
    (hc7_le1 : (Nat.digits 10 x').count 7 ≤ 1)
    (hno5' : 5 ∉ Nat.digits 10 x') (hno8' : 8 ∉ Nat.digits 10 x')
    {p' : ℕ} (hp'1 : 1 ≤ p') (hp'2 : 2 * p' < L x')
    (hcc_ds' : carryCount (Nat.digits 10 x') (Nat.digits 10 x').reverse 0 = L x' - 2 * p')
    (hL1p'_ge5 : ∀ (h : (Nat.digits 10 x').length - 1 - p' < (Nat.digits 10 x').length),
      5 ≤ (Nat.digits 10 x')[(Nat.digits 10 x').length - 1 - p']'h) :
    7 ∈ Nat.digits 10 (rats x') := by
  set ds' := Nat.digits 10 x'
  have hlen_ds' : ds'.length = L x' := rfl
  have hpos_ds' : ∀ d ∈ ds', 0 < d := hx2.2.2
  have hlt10_ds' : ∀ d ∈ ds', d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hge_ds' : ∀ i j (hi : i < ds'.length) (hj : j < ds'.length), i ≤ j → ds'[j]'hj ≤ ds'[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx2.2.1 i j hi hj hlt
  have hrev_ds' : ∀ (j : ℕ) (hj : j < ds'.length), ds'.reverse[j]'(by simp; omega) = ds'[ds'.length - 1 - j]'(by omega) :=
    fun j hj => by rw [List.getElem_reverse]
  have hL1p'_lt : ds'.length - 1 - p' < ds'.length := by omega
  have hL1p'_ge6 : 6 ≤ ds'[ds'.length - 1 - p']'hL1p'_lt := by
    have h5 : 5 ≤ ds'[ds'.length - 1 - p']'hL1p'_lt := hL1p'_ge5 hL1p'_lt
    have hne5 : ds'[ds'.length - 1 - p']'hL1p'_lt ≠ 5 := fun h => hno5' (h ▸ List.getElem_mem hL1p'_lt)
    omega
  -- Last 2 digits of ds' are 1, so p' >= 2!
  have hlast2_eq1 : ds'[ds'.length - 2]'(by omega) = 1 := by
    by_contra hne1
    have hgt1 : 2 ≤ ds'[ds'.length - 2]'(by omega) := by have := hpos_ds' _ (List.getElem_mem (show ds'.length - 2 < ds'.length by omega)); omega
    have hno1_tk : 1 ∉ ds'.take (ds'.length - 1) := by
      intro h1
      obtain ⟨r, hr, hget⟩ := List.getElem_of_mem h1
      rw [List.getElem_take] at hget
      have hrl : r < ds'.length - 1 := by simp at hr; omega
      have := hge_ds' r (ds'.length - 2) (by omega) (by omega) (by omega); omega
    have hsp := (List.take_append_drop (ds'.length - 1) ds').symm
    have hc : ds'.count 1 = (ds'.drop (ds'.length - 1)).count 1 := by
      conv_lhs => rw [hsp]; rw [List.count_append, List.count_eq_zero.mpr hno1_tk, zero_add]
    have hle : (ds'.drop (ds'.length - 1)).count 1 ≤ 1 := List.count_le_length.trans (by simp; omega)
    omega
  have hp'_ge2 : 2 ≤ p' := by
    by_contra hlt2
    have hp'_eq1 : p' = 1 := by omega
    have heq : ds'[ds'.length - 1 - p']'hL1p'_lt = ds'[ds'.length - 2]'(by omega) := by congr 1; omega
    omega
  -- ds'[1] = 6!
  have hds'1_eq6 : ds'[1]'(by omega) = 6 := by
    have hge6 : 6 ≤ ds'[1]'(by omega) := hL1p'_ge6.trans (hge_ds' 1 (ds'.length - 1 - p') (by omega) hL1p'_lt (by omega))
    have hle7 : ds'[1]'(by omega) ≤ 7 := by
      have hlt := hlt10_ds' _ (List.getElem_mem (show 1 < ds'.length by omega))
      have h8 : ds'[1]'(by omega) ≠ 8 := fun h => hno8' (h ▸ List.getElem_mem _)
      have h9 : ds'[1]'(by omega) ≠ 9 := fun h => hno9' (h ▸ List.getElem_mem _)
      omega
    by_contra hne6
    have h1_7 : ds'[1]'(by omega) = 7 := by omega
    have h0_7 : ds'[0]'(by omega) = 7 := by
      have hge := hge_ds' 0 1 (by omega) (by omega) (by omega)
      have hlt := hlt10_ds' _ (List.getElem_mem (show 0 < ds'.length by omega))
      have h8 : ds'[0]'(by omega) ≠ 8 := fun h => hno8' (h ▸ List.getElem_mem _)
      have h9 : ds'[0]'(by omega) ≠ 9 := fun h => hno9' (h ▸ List.getElem_mem _)
      omega
    have hsp := (List.take_append_drop 1 ds').symm
    have h7_tk : 7 ∈ ds'.take 1 := by
      rw [← h0_7]
      have hg : (ds'.take 1)[0]'(by simp; omega) = ds'[0]'(by omega) := List.getElem_take
      rw [← hg]; exact List.getElem_mem _
    have h7_dr : 7 ∈ ds'.drop 1 := by
      rw [← h1_7]
      have hg : (ds'.drop 1)[0]'(by simp; omega) = ds'[1]'(by omega) := by rw [List.getElem_drop]
      rw [← hg]; exact List.getElem_mem _
    have hc : ds'.count 7 = (ds'.take 1).count 7 + (ds'.drop 1).count 7 := by
      conv_lhs => rw [hsp]; rw [List.count_append]
    have h1 := List.count_pos_iff.mpr h7_tk
    have h2 := List.count_pos_iff.mpr h7_dr
    omega
  -- Split x' -> rats x' at p': prefix [0..p'-1] has carryCount = 0, so index 1 outputs ds'[1] + ds'[L'-2] = 6 + 1 = 7!
  have hx'sp1 := addDigits_split ds' ds'.reverse 0 p' (by simp) (by omega)
  set x'mid_len := ds'.length - 2 * p'
  have hx'sp2 := addDigits_split (ds'.drop p') (ds'.reverse.drop p')
    (addDigits (ds'.take p') (ds'.reverse.take p') 0).2 x'mid_len (by simp) (by simp [x'mid_len]; omega)
  have hx'tail1 : (ds'.drop p').drop x'mid_len = ds'.drop (ds'.length - p') := by rw [List.drop_drop]; congr 1; omega
  have hx'tail2 : (ds'.reverse.drop p').drop x'mid_len = ds'.reverse.drop (ds'.length - p') := by rw [List.drop_drop]; congr 1; omega
  have hx'mid_full := addDigits_full_carry_seg
    ((ds'.drop p').take x'mid_len) ((ds'.reverse.drop p').take x'mid_len)
    (addDigits (ds'.take p') (ds'.reverse.take p') 0).2 (by simp)
    (by intro h; have := congrArg List.length h; simp only [List.length_take, List.length_drop, List.length_nil] at this; omega)
    (addDigits_carry_le_one (ds'.take p') (ds'.reverse.take p') 0 (by simp)
      (fun d hd => hlt10_ds' d (List.mem_of_mem_take hd))
      (fun d hd => hlt10_ds' d (List.mem_reverse.mp (List.mem_of_mem_take hd))) (by omega)).1
    (fun d hd => hlt10_ds' d (List.mem_of_mem_drop (List.mem_of_mem_take hd)))
    (fun d hd => hlt10_ds' d (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take hd))))
    (fun j hj => by
      have hjl : j < x'mid_len := by simp at hj; omega
      rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop, hrev_ds' (p' + j) (by omega)]
      have ha := hge_ds' (p' + j) (ds'.length - 1 - p') (by omega) hL1p'_lt (by omega)
      have hb := hge_ds' (ds'.length - 1 - (p' + j)) (ds'.length - 1 - p') (by omega) hL1p'_lt (by omega)
      omega)
  have hcc'_eq : carryCount ds' ds'.reverse 0 =
      carryCount (ds'.take p') (ds'.reverse.take p') 0 + x'mid_len +
      carryCount (ds'.drop (ds'.length - p')) (ds'.reverse.drop (ds'.length - p')) 1 := by
    rw [hx'sp1.2.2, hx'sp2.2.2, hx'tail1, hx'tail2, hx'mid_full.2.1, hx'mid_full.1]
    have hl : ((ds'.drop p').take x'mid_len).length = x'mid_len := by simp [x'mid_len]; omega
    rw [hl]; omega
  change carryCount ds' ds'.reverse 0 = ds'.length - 2 * p' at hcc_ds'
  have hcp'0 : carryCount (ds'.take p') (ds'.reverse.take p') 0 = 0 := by omega
  have hx'pref_spec := addDigits_zero_carryCount_spec (ds'.take p') (ds'.reverse.take p') (by simp) hcp'0
  have hsp_1 := hx'pref_spec.2 1 (by simp; omega)
  rw [List.getElem_take, List.getElem_take, hrev_ds' 1 (by omega)] at hsp_1
  have heq_l2 : ds'[ds'.length - 1 - 1]'(by omega) = ds'[ds'.length - 2]'(by omega) := by congr 1
  rw [heq_l2] at hsp_1
  have h7_raw' : 7 ∈ (addDigits ds' ds'.reverse 0).1 := by
    rw [hx'sp1.1]
    have hg : (addDigits (ds'.take p') (ds'.reverse.take p') 0).1[1]'(by rw [addDigits_length _ _ 0 (by simp)]; simp; omega) = 7 := by omega
    rw [← hg]; exact List.mem_append_left _ (List.getElem_mem _)
  have ⟨hdig', _⟩ := raw_digits_eq_addDigits hx2
  have ⟨hc0', _, _⟩ := aligned_flat_no_zero_no_one hx2 (hL3') (hL4')
  have hraw'_len : L (x' + Nat.ofDigits 10 (Nat.digits 10 (x')).reverse) = L (x') := by
    unfold L; rw [hdig', hc0', if_pos rfl]; exact addDigits_length _ _ 0 (by simp)
  have hperm' := (@rats_digits_spec (x')).2.2.2.1 (by omega)
  rw [hdig', hc0', if_pos rfl] at hperm'
  exact hperm'.mem_iff.mpr h7_raw'

set_option maxHeartbeats 600000 in
private lemma B_no_five_es_to_ds'_core (es ds' : List ℕ)
    (hlt10_es : ∀ d ∈ es, d < 10)
    (hge_es : ∀ i j (hi : i < es.length) (hj : j < es.length), i ≤ j → es[j]'hj ≤ es[i]'hi)
    (hrev_es : ∀ i (hi : i < es.length), es.reverse[i]'(by simp; omega) = es[es.length - 1 - i]'(by omega))
    (hge2_es : ∀ d ∈ es, 2 ≤ d)
    (h2_es : 2 ∈ es)
    (hcnt_ge2 : 2 ≤ es.countP (fun d => decide (8 ≤ d)))
    (hno4_es : 4 ∉ es ∧ 5 ∉ es)
    (hes_pos : 0 < es.length)
    (hes_last_eq2 : es[es.length - 1]'(by omega) = 2)
    (hc2_es_le1 : es.count 2 ≤ 1)
    (hno3' : 3 ∉ ds') (hno4' : 4 ∉ ds')
    {q : ℕ} (hq1 : 1 ≤ q) (hq2 : 2 * q < es.length)
    (hcc_es : carryCount es es.reverse 0 = 2 * q)
    (hq : q < es.length) (hql : es.length - 1 - q < es.length)
    (hqm : q - 1 < es.length) (hqr : es.length - q < es.length)
    (hsum_le7 : es[q]'hq + es[es.length - 1 - q]'hql ≤ 7)
    (hsum_ge11 : 11 ≤ es[q - 1]'hqm + es[es.length - q]'hqr)
    (hgap : es[q]'hq + 4 ≤ es[q - 1]'hqm)
    (hperm1 : ds'.Perm ((addDigits es es.reverse 0).1 ++ [1]))
    (hno0_raw1 : 0 ∉ (addDigits es es.reverse 0).1) :
    2 ≤ ds'.count 1 ∧ ds'.count 7 ≤ 1 ∧ 5 ∉ ds' ∧ 8 ∉ ds' := by
  -- 4-segment split of es -> ds'
  have hq_le5 : es[q]'hq ≤ 5 := by have := hge2_es _ (List.getElem_mem hql); omega
  have hqm_ge8 : 8 ≤ es[q - 1]'hqm := by have := hge_es q (es.length - q) hq hqr (by omega); omega
  have hpref := addDigits_full_carry_seg (es.take q) (es.reverse.take q) 0
    (by simp) (by intro h; have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega) (by omega)
    (fun d hd => hlt10_es d (List.mem_of_mem_take hd))
    (fun d hd => hlt10_es d (List.mem_reverse.mp (List.mem_of_mem_take hd)))
    (fun j hj => by
      have hjl : j < q := by simp at hj; omega
      rw [List.getElem_take, List.getElem_take, hrev_es j (by omega)]
      have ha := hge_es j (q - 1) (by omega) hqm (by omega)
      have hb := hge2_es _ (List.getElem_mem (show es.length - 1 - j < es.length by omega))
      omega)
  have hsp1 := addDigits_split es es.reverse 0 q (by simp) (by omega)
  have hdrop_q : es.drop q = es[q]'hq :: es.drop (q + 1) := List.drop_eq_getElem_cons hq
  have hrdrop_q : es.reverse.drop q = es.reverse[q]'(by simp; omega) :: es.reverse.drop (q + 1) :=
    List.drop_eq_getElem_cons (by simp; omega)
  have hdiv_q : (es[q]'hq + es.reverse[q]'(by simp; omega) + 1) / 10 = 0 := by rw [hrev_es q hq]; omega
  set mid_len := es.length - 2 * q - 1
  have hsp2 := addDigits_split (es.drop (q + 1)) (es.reverse.drop (q + 1)) 0 mid_len (by simp) (by simp; omega)
  have htail_eq1 : (es.drop (q + 1)).drop mid_len = es.drop (es.length - q) := by rw [List.drop_drop]; congr 1; omega
  have htail_eq2 : (es.reverse.drop (q + 1)).drop mid_len = es.reverse.drop (es.length - q) := by rw [List.drop_drop]; congr 1; omega
  have hmid_cc_and_tail :
      carryCount ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len) 0 = 0 ∧
      (addDigits ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len) 0).2 = 0 ∧
      carryCount (es.drop (es.length - q)) (es.reverse.drop (es.length - q)) 0 = q := by
    set c_mid := (addDigits ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len) 0).2
    have hc_mid_le1 : c_mid ≤ 1 := (addDigits_carry_le_one
      ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len) 0 (by simp)
      (fun d hd => hlt10_es d (List.mem_of_mem_drop (List.mem_of_mem_take hd)))
      (fun d hd => hlt10_es d (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take hd))))
      (by omega)).1
    have htail_any := addDigits_full_carry_seg (es.drop (es.length - q)) (es.reverse.drop (es.length - q)) c_mid
      (by simp) (by intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega)
      hc_mid_le1
      (fun d hd => hlt10_es d (List.mem_of_mem_drop hd))
      (fun d hd => hlt10_es d (List.mem_reverse.mp (List.mem_of_mem_drop hd)))
      (fun j hj => by
        have hjl : es.length - q + j < es.length := by simp at hj; omega
        rw [List.getElem_drop, List.getElem_drop, hrev_es (es.length - q + j) hjl]
        have ha := hge_es (es.length - 1 - (es.length - q + j)) (q - 1) (by omega) hqm (by omega)
        have hb := hge2_es _ (List.getElem_mem hjl)
        by_cases hj0 : j = 0
        · subst hj0
          have h1 : es[es.length - q + 0]'hjl = es[es.length - q]'hqr := by congr 1
          have h2 : es[es.length - 1 - (es.length - q + 0)]'(by omega) = es[q - 1]'hqm := by congr 1; omega
          rw [h1, h2]; omega
        · omega)
    have hcc_tot : carryCount es es.reverse 0 =
        q + carryCount ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len) 0 + q := by
      rw [hsp1.2.2, hpref.2.1, hpref.1, hdrop_q, hrdrop_q]
      simp only [carryCount, hdiv_q, zero_add, hsp2.2.2, htail_eq1, htail_eq2]
      have ht := htail_any.2.1
      simp only [List.length_drop] at ht
      have hlen_tail : es.length - (es.length - q) = q := by omega
      have hlen_pref : (es.take q).length = q := by simp; omega
      rw [ht, hlen_tail, hlen_pref]; omega
    have hmid_cc0 : carryCount ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len) 0 = 0 := by omega
    have hmid_c0 : c_mid = 0 :=
      (addDigits_zero_carryCount_spec ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len)
        (by simp) hmid_cc0).1
    have htail_cc : carryCount (es.drop (es.length - q)) (es.reverse.drop (es.length - q)) 0 = q := by
      have ht := htail_any.2.1; rw [hmid_c0] at ht; simp only [List.length_drop] at ht; omega
    exact ⟨hmid_cc0, hmid_c0, htail_cc⟩
  have hmid_spec := addDigits_zero_carryCount_spec
    ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len) (by simp) hmid_cc_and_tail.1
  have htail_spec := addDigits_full_carryCount_spec
    (es.drop (es.length - q)) (es.reverse.drop (es.length - q)) 0 (by simp)
    (fun d hd => hlt10_es d (List.mem_of_mem_drop hd))
    (fun d hd => hlt10_es d (List.mem_reverse.mp (List.mem_of_mem_drop hd))) (by omega)
    (by rw [hmid_cc_and_tail.2.2, List.length_drop]; omega)
  have hpref_spec := addDigits_full_carryCount_spec
    (es.take q) (es.reverse.take q) 0 (by simp)
    (fun d hd => hlt10_es d (List.mem_of_mem_take hd))
    (fun d hd => hlt10_es d (List.mem_reverse.mp (List.mem_of_mem_take hd))) (by omega)
    hpref.2.1
  set raw_pref := (addDigits (es.take q) (es.reverse.take q) 0).1
  set d_q := (es[q]'hq + es.reverse[q]'(by simp; omega) + 1) % 10
  set raw_mid := (addDigits ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len) 0).1
  set raw_tail := (addDigits (es.drop (es.length - q)) (es.reverse.drop (es.length - q)) 0).1
  have hraw_eq : (addDigits es es.reverse 0).1 = raw_pref ++ (d_q :: (raw_mid ++ raw_tail)) := by
    rw [hsp1.1, hpref.1, hdrop_q, hrdrop_q]
    simp only [addDigits, hdiv_q, raw_pref, d_q]
    rw [hsp2.1, hmid_cc_and_tail.2.1, htail_eq1, htail_eq2]
  -- Step 1: es[j] = 8 for 1 <= j < q, es[L - 1 - j] = 3 for 1 <= j < q, and es[0] = 9 implies es[L - 1] = 2!
  have hql_le3 : es[es.length - 1 - q]'hql ≤ 3 := by
    have := hge_es q (es.length - 1 - q) hq hql (by omega); omega
  have hqr_le3 : es[es.length - q]'hqr ≤ 3 := (hge_es (es.length - 1 - q) (es.length - q) hql hqr (by omega)).trans hql_le3
  have hlast_le3 : es[es.length - 1]'(by omega) ≤ 3 :=
    (hge_es (es.length - q) (es.length - 1) hqr (by omega) (by omega)).trans hqr_le3
  -- At j = L - 1 (last index of raw_tail, which is q - 1): if q >= 2, carry-in = 1, so es[L - 1] + es[0] + 1 - 10 ∈ ds'!
  -- If q = 1, at j = L - 1 (index 0 of raw_tail), carry-in = 0, so es[L - 1] + es[0] - 10 ∈ ds'!
  -- Actually: at j = 0 of raw_pref, output is es[0] + es[L - 1] - 10 ∈ ds'; at j = q - 1 of raw_tail (when q >= 2), output is es[L - 1] + es[0] + 1 - 10 ∈ ds'!

  have hq_ge2 : 2 ≤ q := by
    by_contra hlt2
    have hq_eq1 : q = 1 := by omega
    have hno8_drop : ∀ d ∈ es.drop 1, ¬ (8 ≤ d) := by
      intro d hd
      obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hd
      rw [List.getElem_drop] at hget
      have hle := hge_es q (1 + r) hq (by simp at hr; omega) (by omega)
      omega
    have hsp := (List.take_append_drop 1 es).symm
    have hcd : (es.drop 1).countP (fun d => decide (8 ≤ d)) = 0 :=
      List.countP_eq_zero.mpr (fun d hd => by simp [hno8_drop d hd])
    have hc : es.countP (fun d => decide (8 ≤ d)) = (es.take 1).countP (fun d => decide (8 ≤ d)) := by
      conv_lhs => rw [hsp]; rw [List.countP_append, hcd, add_zero]
    have hle1 : (es.take 1).countP (fun d => decide (8 ≤ d)) ≤ 1 := List.countP_le_length.trans (by simp)
    omega

  -- Step 4: Deduce exact properties of ds'!
  -- Since 4, 5 ∉ es and es[q] <= 5 and es[L - 1 - q] >= 3 (as q >= 2 => L - 1 - q < L - 1, and c_2(es) <= 1!),
  -- EVERY digit in es[q .. L - 1 - q] is 3!
  have hge3_before_last : ∀ i (hi : i < es.length - 1), 3 ≤ es[i]'(by omega) := by
    intro i hi
    by_contra hlt3
    have hi_eq2 : es[i]'(by omega) = 2 := by have := hge2_es _ (List.getElem_mem (show i < es.length by omega)); omega
    have hsp := (List.take_append_drop (es.length - 1) es).symm
    have h2_tk : 2 ∈ es.take (es.length - 1) := by
      rw [← hi_eq2]
      have hg : (es.take (es.length - 1))[i]'(by simp; omega) = es[i]'(by omega) := List.getElem_take
      rw [← hg]; exact List.getElem_mem _
    have h2_dr : 2 ∈ es.drop (es.length - 1) := by
      rw [← hes_last_eq2]
      have hg : (es.drop (es.length - 1))[0]'(by simp; omega) = es[es.length - 1]'(by omega) := by
        rw [List.getElem_drop]; simp
      rw [← hg]; exact List.getElem_mem _
    have hc : es.count 2 = (es.take (es.length - 1)).count 2 + (es.drop (es.length - 1)).count 2 := by
      conv_lhs => rw [hsp]; rw [List.count_append]
    have h1 := List.count_pos_iff.mpr h2_tk
    have h2 := List.count_pos_iff.mpr h2_dr
    omega
  have hq_eq3 : es[q]'hq = 3 := by
    have hge := hge3_before_last q (by omega)
    have hne4 : es[q]'hq ≠ 4 := fun h => hno4_es.1 (h ▸ List.getElem_mem hq)
    have hne5 : es[q]'hq ≠ 5 := fun h => hno4_es.2 (h ▸ List.getElem_mem hq)
    omega
  have hql_eq3 : es[es.length - 1 - q]'hql = 3 := by
    have hge := hge3_before_last (es.length - 1 - q) (by omega); omega
  have hqr_eq3 : es[es.length - q]'hqr = 3 := by
    have hge := hge3_before_last (es.length - q) (by omega); omega
  -- Hence es[0] = 9 (since es[0] + es[L - 1] >= 11 at j = 0, and es[L - 1] = 2!)
  have hes0_eq9 : es[0]'(by omega) = 9 := by
    have hsp0 := hpref_spec.2 0 (by simp; omega)
    rw [List.getElem_take, List.getElem_take, hrev_es 0 (by omega)] at hsp0
    simp only [↓reduceIte, add_zero] at hsp0
    have heq : es[es.length - 1 - 0]'(by omega) = es[es.length - 1]'(by omega) := by congr 1
    rw [heq] at hsp0
    change 0 ∉ (addDigits es es.reverse 0).1 at hno0_raw1
    have h0_mem : raw_pref[0]'(by rw [addDigits_length _ _ 0 (by simp)]; simp; omega) ∈ (addDigits es es.reverse 0).1 := by
      rw [hraw_eq]; exact List.mem_append_left _ (List.getElem_mem _)
    have h0_ne0 : raw_pref[0]'(by rw [addDigits_length _ _ 0 (by simp)]; simp; omega) ≠ 0 := by
      intro h0; rw [h0] at h0_mem; exact hno0_raw1 h0_mem
    have hsp02 : raw_pref[0]'(by rw [addDigits_length _ _ 0 (by simp)]; simp; omega) =
        es[0]'(by omega) + es[es.length - 1]'(by omega) - 10 := hsp0.2
    have hlt := hlt10_es _ (List.getElem_mem (show 0 < es.length by omega))
    omega
  -- Property 1: 2 <= ds'.count 1 (carry-out 1 + raw_pref[0] = 9 + 2 - 10 = 1!)
  have hc1_ge2 : 2 ≤ ds'.count 1 := by
    have h1_pref : 1 ∈ raw_pref := by
      have hsp0 := hpref_spec.2 0 (by simp; omega)
      rw [List.getElem_take, List.getElem_take, hrev_es 0 (by omega)] at hsp0
      simp only [↓reduceIte, add_zero] at hsp0
      have heq : es[es.length - 1 - 0]'(by omega) = es[es.length - 1]'(by omega) := by congr 1
      rw [heq] at hsp0
      have hg : raw_pref[0]'(by rw [addDigits_length _ _ 0 (by simp)]; simp; omega) = 1 := by
        have hsp02 : raw_pref[0]'(by rw [addDigits_length _ _ 0 (by simp)]; simp; omega) =
            es[0]'(by omega) + es[es.length - 1]'(by omega) - 10 := hsp0.2
        omega
      rw [← hg]; exact List.getElem_mem _
    have hcnt := hperm1.count_eq (a := 1)
    rw [List.count_append] at hcnt
    have h1s : ([1] : List ℕ).count 1 = 1 := by simp
    rw [h1s] at hcnt
    change ds'.count 1 = (addDigits es es.reverse 0).1.count 1 + 1 at hcnt
    rw [hraw_eq, List.count_append] at hcnt
    have hp1 := List.count_pos_iff.mpr h1_pref
    omega
  -- Bounds on raw_pref, raw_tail, raw_mid:
  -- raw_pref and raw_tail: every digit <= 2 (since es[0] = 9 pairs with 2, and for 1 <= j < q, es[j] = 8 pairs with 3!)
  have hno9_ge1 : ∀ j (hj : j < es.length), 1 ≤ j → j < q → es[j]'hj ≠ 9 := by
    intro j hj hj1 hjq h9
    have hsp := hpref_spec.2 j (by simp; omega)
    rw [List.getElem_take, List.getElem_take, hrev_es j hj] at hsp
    have hne0 : j ≠ 0 := by omega
    rw [if_neg hne0] at hsp
    have hge3 := hge3_before_last (es.length - 1 - j) (by omega)
    have hle3 := (hge_es (es.length - q) (es.length - 1 - j) hqr (by omega) (by omega)).trans hqr_le3
    have h3 : raw_pref[j]'(by rw [addDigits_length _ _ 0 (by simp)]; simp; omega) = 3 := by
      have h' : raw_pref[j]'(by rw [addDigits_length _ _ 0 (by simp)]; simp; omega) =
          es[j]'hj + es[es.length - 1 - j]'(by omega) + 1 - 10 := hsp.2
      omega
    have h3_mem : 3 ∈ raw_pref := by rw [← h3]; exact List.getElem_mem _
    exact hno3' (hperm1.symm.mem_iff.mp (List.mem_append_left _ (by rw [hraw_eq]; exact List.mem_append_left _ h3_mem)))
  have hpref_le2 : ∀ d ∈ raw_pref, d ≤ 2 := by
    intro d hd
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hd
    have hjl : j < (es.take q).length := by rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
    have hjq : j < q := by simp at hjl; omega
    have hsp := hpref_spec.2 j hjl
    rw [List.getElem_take, List.getElem_take, hrev_es j (by omega)] at hsp
    have hsp2 : raw_pref[j]'hj = es[j]'(by omega) + es[es.length - 1 - j]'(by omega) + (if j = 0 then 0 else 1) - 10 := hsp.2
    by_cases hj0 : j = 0
    · subst hj0
      have heq : es[es.length - 1 - 0]'(by omega) = es[es.length - 1]'(by omega) := by congr 1
      rw [heq] at hsp2; simp only [↓reduceIte, add_zero] at hsp2; omega
    · have hne9 := hno9_ge1 j (by omega) (by omega) hjq
      have ha := hlt10_es _ (List.getElem_mem (show j < es.length by omega))
      have hb := hge_es (es.length - q) (es.length - 1 - j) hqr (by omega) (by omega)
      rw [if_neg hj0] at hsp2; omega
  have htail_le2 : ∀ d ∈ raw_tail, d ≤ 2 := by
    intro d hd
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hd
    have hjl : j < (es.drop (es.length - q)).length := by rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
    have hjq : es.length - q + j < es.length := by simp at hjl; omega
    have hsp := htail_spec.2 j hjl
    rw [List.getElem_drop, List.getElem_drop, hrev_es (es.length - q + j) hjq] at hsp
    set r := es.length - 1 - (es.length - q + j)
    have hr_lt : r < es.length := by dsimp only [r]; omega
    have hsp2 : raw_tail[j]'hj = es[es.length - q + j]'hjq + es[r]'hr_lt + (if j = 0 then 0 else 1) - 10 := hsp.2
    by_cases hr0 : r = 0
    · have hj_last : es.length - q + j = es.length - 1 := by dsimp only [r] at hr0; omega
      have heq1 : es[es.length - q + j]'hjq = es[es.length - 1]'(by omega) := by congr 1
      have heq2 : es[r]'hr_lt = es[0]'(by omega) := by congr 1
      rw [heq1, heq2] at hsp2; split_ifs at hsp2 <;> omega
    · have hne9 := hno9_ge1 r hr_lt (by omega) (by dsimp only [r]; omega)
      have ha := hlt10_es _ (List.getElem_mem hr_lt)
      have hb := hge_es (es.length - q) (es.length - q + j) hqr hjq (by omega)
      split_ifs at hsp2 <;> omega
  have hmid_eq6 : ∀ d ∈ raw_mid, d = 6 := by
    intro d hd
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hd
    have hjl : j < ((es.drop (q + 1)).take mid_len).length := by rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
    have hjl' : j < mid_len := by simp at hjl; omega
    have hsp := hmid_spec.2 j hjl
    rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop, hrev_es (q + 1 + j) (by omega)] at hsp
    have hsp2 : raw_mid[j]'hj = es[q + 1 + j]'(by omega) + es[es.length - 1 - (q + 1 + j)]'(by omega) := hsp
    have ha1 := hge_es q (q + 1 + j) hq (by omega) (by omega)
    have ha2 := hge_es (q + 1 + j) (es.length - 1 - q) (by omega) hql (by omega)
    have hb1 := hge_es q (es.length - 1 - (q + 1 + j)) hq (by omega) (by omega)
    have hb2 := hge_es (es.length - 1 - (q + 1 + j)) (es.length - 1 - q) (by omega) hql (by omega)
    omega
  have hdq_eq7 : d_q = 7 := by dsimp only [d_q]; rw [hrev_es q hq]; omega
  -- Property 2: ds'.count 7 <= 1 (ONLY d_q = 7!)
  have hc7_le1 : ds'.count 7 ≤ 1 := by
    have hcnt := hperm1.count_eq (a := 7)
    rw [List.count_append] at hcnt
    have h1s : ([1] : List ℕ).count 7 = 0 := by simp
    rw [h1s, add_zero] at hcnt
    change ds'.count 7 = (addDigits es es.reverse 0).1.count 7 at hcnt
    rw [hraw_eq, List.count_append, List.count_cons, List.count_append] at hcnt
    have hp7 : 7 ∉ raw_pref := fun h => by have := hpref_le2 7 h; omega
    have hm7 : 7 ∉ raw_mid := fun h => by have := hmid_eq6 7 h; omega
    have ht7 : 7 ∉ raw_tail := fun h => by have := htail_le2 7 h; omega
    rw [List.count_eq_zero.mpr hp7, List.count_eq_zero.mpr hm7, List.count_eq_zero.mpr ht7] at hcnt
    simp only [hdq_eq7, beq_self_eq_true, ↓reduceIte, zero_add, add_zero] at hcnt
    omega
  -- Property 3 & 4: 5 ∉ ds' and 8 ∉ ds'
  have hno58_ds' : 5 ∉ ds' ∧ 8 ∉ ds' := by
    suffices h : ∀ d ∈ ds', d ≠ 5 ∧ d ≠ 8 by exact ⟨fun h5 => (h 5 h5).1 rfl, fun h8 => (h 8 h8).2 rfl⟩
    intro d hd
    have hd_raw := hperm1.mem_iff.mp hd
    simp only [List.mem_append, List.mem_singleton] at hd_raw
    rcases hd_raw with hd_res | rfl
    · change d ∈ (addDigits es es.reverse 0).1 at hd_res
      rw [hraw_eq] at hd_res
      simp only [List.mem_append, List.mem_cons] at hd_res
      rcases hd_res with hp | rfl | hm | ht
      · have := hpref_le2 d hp; omega
      · omega
      · have := hmid_eq6 d hm; omega
      · have := htail_le2 d ht; omega
    · omega
  exact ⟨hc1_ge2, hc7_le1, hno58_ds'.1, hno58_ds'.2⟩

/-- **Step B (B with `5 ∉ x` → F/B)**: On ANY `B` step `x → x'` with `5 ∉ x` and `9 ∉ x'`,
if `x'` is `F` or `B` (`3, 4 ∉ x'`), then `x'` has `2 ≤ c_1(x')`, `c_7(x') ≤ 1`, `5, 8 ∉ x'`,
and `7 ∈ rats x'`! -/
theorem B_no_five_to_flat_nonunif_structure {x : ℕ}
    (hx : RatsNormal x) (hx1 : RatsNormal (rats x)) (hx2 : RatsNormal (rats (rats x)))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hL3 : L (rats (rats (rats x))) = L x + 1)
    (hL4 : L (rats (rats (rats (rats x)))) = L x + 2)
    (hno5 : 5 ∉ Nat.digits 10 x)
    (hno9' : 9 ∉ Nat.digits 10 (rats (rats x)))
    (hflat_nu : S (rats x) ≠ 2 * S x)
    (hgain_nu : S (rats (rats x)) + 9 * L x ≠ 2 * S (rats x))
    (hflat_nu' : S (rats (rats (rats x))) ≠ 2 * S (rats (rats x))) :
    2 ≤ (Nat.digits 10 (rats (rats x))).count 1 ∧
    (Nat.digits 10 (rats (rats x))).count 7 ≤ 1 ∧
    5 ∉ Nat.digits 10 (rats (rats x)) ∧
    8 ∉ Nat.digits 10 (rats (rats x)) ∧
    7 ∈ Nat.digits 10 (rats (rats (rats x))) := by
  set ds := Nat.digits 10 x
  set es := Nat.digits 10 (rats x)
  set ds' := Nat.digits 10 (rats (rats x))
  have hlen_ds : ds.length = L x := rfl
  have hlen_es : es.length = L x := hL1
  have hlen_ds' : ds'.length = L x + 1 := hL2
  have hlt10_ds : ∀ d ∈ ds, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hlt10_es : ∀ d ∈ es, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hlt10_ds' : ∀ d ∈ ds', d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hge_ds : ∀ i j (hi : i < ds.length) (hj : j < ds.length), i ≤ j → ds[j]'hj ≤ ds[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx.2.1 i j hi hj hlt
  have hge_es : ∀ i j (hi : i < es.length) (hj : j < es.length), i ≤ j → es[j]'hj ≤ es[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx1.2.1 i j hi hj hlt
  have hge_ds' : ∀ i j (hi : i < ds'.length) (hj : j < ds'.length), i ≤ j → ds'[j]'hj ≤ ds'[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx2.2.1 i j hi hj hlt
  have hrev_ds : ∀ i (hi : i < ds.length), ds.reverse[i]'(by simp; omega) = ds[ds.length - 1 - i]'(by omega) :=
    fun i hi => by rw [List.getElem_reverse]
  have hrev_es : ∀ i (hi : i < es.length), es.reverse[i]'(by simp; omega) = es[es.length - 1 - i]'(by omega) :=
    fun i hi => by rw [List.getElem_reverse]
  have hrev_ds' : ∀ i (hi : i < ds'.length), ds'.reverse[i]'(by simp; omega) = ds'[ds'.length - 1 - i]'(by omega) :=
    fun i hi => by rw [List.getElem_reverse]
  have hge2_es : ∀ d ∈ es, 2 ≤ d := by
    intro d hd
    have hpos := hx1.2.2 d hd
    have ⟨hc0, _, hno1⟩ := aligned_flat_no_zero_no_one hx hL1 hL2
    have ⟨hdig_raw, _⟩ := raw_digits_eq_addDigits hx
    have hraw_len : L (x + Nat.ofDigits 10 (Nat.digits 10 x).reverse) = L x := by
      unfold L; rw [hdig_raw, hc0, if_pos rfl]; exact addDigits_length _ _ 0 (by simp)
    have hperm := (@rats_digits_spec x).2.2.2.1 (by omega)
    have hne1 : d ≠ 1 := by
      intro h1; subst h1
      have hmem := hperm.mem_iff.mp hd
      rw [hdig_raw, hc0, if_pos rfl] at hmem; exact hno1 hmem
    omega
  have ⟨h2_es, hno4_es1, hno5_es1, hcnt_ge2⟩ :=
    B_no_five_to_flat_nonunif_es_props hx hx1 hx2 hL1 hL2 hL3 hL4 hno5 hno9' hflat_nu hgain_nu hflat_nu'
  change 2 ∈ es at h2_es
  change 2 ≤ es.countP (fun d => decide (8 ≤ d)) at hcnt_ge2
  have hno4_es : 4 ∉ es ∧ 5 ∉ es := ⟨hno4_es1, hno5_es1⟩
  have hes_pos : 0 < es.length := List.length_pos_of_mem h2_es
  have hes_last_eq2 : es[es.length - 1]'(by omega) = 2 := by
    obtain ⟨i2, hi2, hget2⟩ := List.getElem_of_mem h2_es
    have h1 := hge_es i2 (es.length - 1) hi2 (by omega) (by omega)
    have h2 := hge2_es _ (List.getElem_mem (show es.length - 1 < es.length by omega))
    omega
  -- Flat-nonunif structure on x and x'
  obtain ⟨p, hp1, hp2, hcc_ds, hno3_ds, hno4_ds, _, hp1_le7, hc2_no5, _, _, _, hL1p_ge5⟩ :=
    flat_nonunif_exact_structure hx hL1 hL2 hflat_nu
  have hc2_es_le1 : es.count 2 ≤ 1 := hc2_no5 hno5
  obtain ⟨p', hp'1, hp'2, hcc_ds', hno3', hno4', _, hp'1_le7, _, _, _, _, hL1p'_ge5⟩ :=
    flat_nonunif_exact_structure hx2 (by rw [hL2, hL3]) (by rw [hL2, hL4]) hflat_nu'
  change 3 ∉ ds' at hno3'
  change 4 ∉ ds' at hno4'
  -- Gain-nonunif structure on es = rats x
  obtain ⟨q, hq1, hq2, hcc_es, hq, hql, hqm, hqr, hsum_le7, hsum_ge11, hgap, _⟩ :=
    aligned_gain_nonunif_structure hx hx1 hL1 hL2 hno9' hgain_nu
  change carryCount es es.reverse 0 = 2 * q at hcc_es
  change q < es.length at hq
  change es.length - 1 - q < es.length at hql
  change q - 1 < es.length at hqm
  change es.length - q < es.length at hqr
  change es[q]'hq + es[es.length - 1 - q]'hql ≤ 7 at hsum_le7
  change 11 ≤ es[q - 1]'hqm + es[es.length - q]'hqr at hsum_ge11
  change es[q]'hq + 4 ≤ es[q - 1]'hqm at hgap
  have ⟨_, hperm1, hno0_raw1⟩ := gain_step_raw_perm hx1 hL1 hL2
  have ⟨hc1_ge2, hc7_le1, hno5_ds', hno8_ds'⟩ :=
    B_no_five_es_to_ds'_core es ds' hlt10_es hge_es hrev_es hge2_es h2_es hcnt_ge2 hno4_es
      hes_pos hes_last_eq2 hc2_es_le1 hno3' hno4' hq1 (by omega) hcc_es hq hql hqm hqr
      hsum_le7 hsum_ge11 hgap hperm1 hno0_raw1
  have hno58_ds' : 5 ∉ ds' ∧ 8 ∉ ds' := ⟨hno5_ds', hno8_ds'⟩
  -- Property 5: 7 ∈ rats x'!
  -- Since 2 <= ds'.count 1, ds'[L' - 1] = 1 and ds'[L' - 2] = 1; since ds'[L' - 1 - p'] >= 5, p' >= 2!
  -- Since ds'.count 7 <= 1 and 8, 9 ∉ ds', ds'[1] <= 6; and since 1 < p', ds'[1] >= ds'[L' - 1 - p'] >= 6 (as 5 ∉ ds')!
  -- Thus ds'[1] = 6 and ds'[L' - 2] = 1, and j = 1 < p' is in the non-carrying prefix of x' -> rats x', giving 6 + 1 = 7 ∈ rats x'!
  have h7_rats' : 7 ∈ Nat.digits 10 (rats (rats (rats x))) :=
    B_no_five_prop5_seven_mem hx2 (by rw [hL2, hL3]) (by rw [hL2, hL4]) hno9'
      hc1_ge2 hc7_le1 hno58_ds'.1 hno58_ds'.2 hp'1 hp'2 hcc_ds' hL1p'_ge5
  exact ⟨hc1_ge2, hc7_le1, hno58_ds'.1, hno58_ds'.2, h7_rats'⟩

/-- **Corollary (`B(5 ∉ x) → B` is impossible!)**: On ANY `B` step with `5 ∉ x` and `9 ∉ x'`,
the successor `x' = rats (rats x)` CANNOT be a `B` step (with `9 ∉ x''`)! -/
theorem no_B_after_B_no_five {x : ℕ}
    (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hx2 : RatsNormal (rats (rats x))) (hx3 : RatsNormal (rats (rats (rats x))))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hL3 : L (rats (rats (rats x))) = L x + 1)
    (hL4 : L (rats (rats (rats (rats x)))) = L x + 2)
    (hno5 : 5 ∉ Nat.digits 10 x)
    (hno9' : 9 ∉ Nat.digits 10 (rats (rats x)))
    (hno9'' : 9 ∉ Nat.digits 10 (rats (rats (rats (rats x)))))
    (hflat_nu : S (rats x) ≠ 2 * S x)
    (hgain_nu : S (rats (rats x)) + 9 * L x ≠ 2 * S (rats x))
    (hflat_nu' : S (rats (rats (rats x))) ≠ 2 * S (rats (rats x)))
    (hgain_nu' : S (rats (rats (rats (rats x)))) + 9 * L (rats (rats x)) ≠ 2 * S (rats (rats (rats x)))) :
    False := by
  have h7 := (B_no_five_to_flat_nonunif_structure hx hx1 hx2 hL1 hL2 hL3 hL4 hno5 hno9' hflat_nu hgain_nu hflat_nu').2.2.2.2
  have hno7 := (gain_nonunif_missing_6_7_and_max_ge_8 hx2 hx3 (by rw [hL2, hL3]) (by rw [hL2, hL4]) hno9'' hgain_nu').2.1
  exact hno7 h7

private lemma U_nonmaj_to_flat_nonunif_c1_le_3_core (es ds' : List ℕ)
    (hes_pos : 2 ≤ es.length)
    (hno3' : 3 ∉ ds') (hno4' : 4 ∉ ds')
    (hge_es : ∀ i j (hi : i < es.length) (hj : j < es.length), i ≤ j → es[j]'hj ≤ es[i]'hi)
    (hlt10_es : ∀ d ∈ es, d < 10)
    (hge3_es : ∀ d ∈ es, 3 ≤ d)
    (hrev_es : ∀ (j : ℕ) (hj : j < es.length), es.reverse[j]'(by simp; omega) = es[es.length - 1 - j]'(by omega))
    (hspec : ((addDigits es es.reverse 0).2 = if es = [] then 0 else 1) ∧
      ∀ (j : ℕ) (hj : j < es.length),
        10 ≤ es[j]'hj + es.reverse[j]'(by simp; omega) + (if j = 0 then 0 else 1) ∧
        (addDigits es es.reverse 0).1[j]'(by rw [addDigits_length _ _ 0 (by simp)]; exact hj) =
          es[j]'hj + es.reverse[j]'(by simp; omega) + (if j = 0 then 0 else 1) - 10)
    (hperm1 : ds'.Perm ((addDigits es es.reverse 0).1 ++ [1]))
    (hno0_raw1 : 0 ∉ (addDigits es es.reverse 0).1)
    (hmem_ds' : ∀ (j : ℕ) (hj : j < es.length),
      es[j]'hj + es[es.length - 1 - j]'(by omega) + (if j = 0 then 0 else 1) - 10 ∈ ds')
    (hex_ge6 : ∃ d ∈ ds', 6 ≤ d) :
    ds'.count 1 ≤ 3 := by
  by_contra hgt3
  have hcnt1_raw : 3 ≤ (addDigits es es.reverse 0).1.count 1 := by
    have h := hperm1.count_eq (a := 1)
    rw [List.count_append] at h
    have h1 : ([1] : List ℕ).count 1 = 1 := by simp
    rw [h1] at h
    change ds'.count 1 = (addDigits es es.reverse 0).1.count 1 + 1 at h
    omega
  have hex_j0 : ∃ (j0 : ℕ) (hj0 : j0 < es.length), 1 ≤ j0 ∧
      es[j0]'hj0 + es[es.length - 1 - j0]'(by omega) = 10 := by
    by_contra hnone
    push Not at hnone
    set res1 := (addDigits es es.reverse 0).1
    have hres1_len : res1.length = es.length := addDigits_length _ _ 0 (by simp)
    have hdrop_no1 : 1 ∉ res1.drop 1 := by
      intro h1
      obtain ⟨r, hr, hget⟩ := List.getElem_of_mem h1
      rw [List.getElem_drop] at hget
      have hrl : 1 + r < es.length := by simp at hr; omega
      have hsp := hspec.2 (1 + r) hrl
      rw [hrev_es (1 + r) hrl] at hsp
      simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte] at hsp
      have hne10 := hnone (1 + r) hrl (by omega)
      have hsp2 : res1[1 + r]'(by omega) = es[1 + r]'hrl + es[es.length - 1 - (1 + r)]'(by omega) + 1 - 10 := hsp.2
      omega
    have hsp_r : res1 = res1.take 1 ++ res1.drop 1 := (List.take_append_drop 1 res1).symm
    have hcnt : res1.count 1 = (res1.take 1).count 1 := by
      conv_lhs => rw [hsp_r]; rw [List.count_append, List.count_eq_zero.mpr hdrop_no1, add_zero]
    have hle1 : (res1.take 1).count 1 ≤ 1 := (List.count_le_length).trans (by simp)
    omega
  obtain ⟨j0, hj0, hj0_ge1, hsum10_j0⟩ := hex_j0
  have h0_ge11 : 11 ≤ es[0]'(by omega) + es[es.length - 1]'(by omega) := by
    have hsp0 := hspec.2 0 (by omega)
    rw [hrev_es 0 (by omega)] at hsp0
    have heq : es[es.length - 1 - 0]'(by omega) = es[es.length - 1]'(by omega) := by congr 1
    rw [heq] at hsp0
    simp only [↓reduceIte, add_zero] at hsp0
    have hmem0 : (addDigits es es.reverse 0).1[0]'(by rw [addDigits_length _ _ 0 (by simp)]; omega) ∈
        (addDigits es es.reverse 0).1 := List.getElem_mem _
    have hne0 : (addDigits es es.reverse 0).1[0]'(by rw [addDigits_length _ _ 0 (by simp)]; omega) ≠ 0 := by
      intro h0; rw [h0] at hmem0; exact hno0_raw1 hmem0
    omega
  have hd0_mem : es[0]'(by omega) + es[es.length - 1]'(by omega) - 10 ∈ ds' := by
    have h := hmem_ds' 0 (by omega)
    have heq : es[es.length - 1 - 0]'(by omega) = es[es.length - 1]'(by omega) := by congr 1
    rw [heq] at h; simpa using h
  have hd0_succ_mem : es[0]'(by omega) + es[es.length - 1]'(by omega) - 9 ∈ ds' := by
    have h := hmem_ds' (es.length - 1) (by omega)
    have hne0 : es.length - 1 ≠ 0 := by omega
    have heq : es[es.length - 1 - (es.length - 1)]'(by omega) = es[0]'(by omega) := by congr 1; omega
    rw [heq, if_neg hne0] at h
    have heq_val : es[0]'(by omega) + es[es.length - 1]'(by omega) - 9 =
        es[es.length - 1]'(by omega) + es[0]'(by omega) + 1 - 10 := by omega
    rw [heq_val]; exact h
  have hlast_le5 : es[es.length - 1]'(by omega) ≤ 5 := by
    have h1 := hge_es j0 (es.length - 1) hj0 (by omega) (by omega)
    have h2 := hge_es (es.length - 1 - j0) (es.length - 1) (by omega) (by omega) (by omega)
    omega
  have h0_le9 : es[0]'(by omega) ≤ 9 := by have := hlt10_es _ (List.getElem_mem (show 0 < es.length by omega)); omega
  have h0_eq11 : es[0]'(by omega) + es[es.length - 1]'(by omega) = 11 := by
    have hne3 : es[0]'(by omega) + es[es.length - 1]'(by omega) - 10 ≠ 3 := by intro h; rw [h] at hd0_mem; exact hno3' hd0_mem
    have hne4 : es[0]'(by omega) + es[es.length - 1]'(by omega) - 10 ≠ 4 := by intro h; rw [h] at hd0_mem; exact hno4' hd0_mem
    have hne3s : es[0]'(by omega) + es[es.length - 1]'(by omega) - 9 ≠ 3 := by intro h; rw [h] at hd0_succ_mem; exact hno3' hd0_succ_mem
    have hne4s : es[0]'(by omega) + es[es.length - 1]'(by omega) - 9 ≠ 4 := by intro h; rw [h] at hd0_succ_mem; exact hno4' hd0_succ_mem
    omega
  have hj0_lt_last : j0 < es.length - 1 := by
    by_contra hge
    have heq_j0 : j0 = es.length - 1 := by omega
    have h1 : es[j0]'hj0 = es[es.length - 1]'(by omega) := by congr 1
    have h2 : es[es.length - 1 - j0]'(by omega) = es[0]'(by omega) := by congr 1; omega
    omega
  set r0 := min j0 (es.length - 1 - j0)
  have hr0_ge1 : 1 ≤ r0 := by dsimp only [r0]; omega
  have hr0_le : r0 ≤ es.length - 1 - r0 := by dsimp only [r0]; omega
  have hr0_sum10 : es[r0]'(by omega) + es[es.length - 1 - r0]'(by omega) = 10 := by
    by_cases h : j0 ≤ es.length - 1 - j0
    · have hr : r0 = j0 := Nat.min_eq_left h
      have ha : es[r0]'(by omega) = es[j0]'hj0 := by congr 1
      have hb : es[es.length - 1 - r0]'(by omega) = es[es.length - 1 - j0]'(by omega) := by congr 1; omega
      omega
    · have hr : r0 = es.length - 1 - j0 := Nat.min_eq_right (by omega)
      have ha : es[r0]'(by omega) = es[es.length - 1 - j0]'(by omega) := by congr 1
      have hb : es[es.length - 1 - r0]'(by omega) = es[j0]'hj0 := by congr 1; omega
      omega
  have hlast_ge3 : 3 ≤ es[es.length - 1]'(by omega) := hge3_es _ (List.getElem_mem _)
  have hpair_of_mem_ge6 : ∀ d ∈ ds', 6 ≤ d →
      ∃ (r : ℕ) (hr : r < es.length), r ≤ es.length - 1 - r ∧
        es[r]'hr + es[es.length - 1 - r]'(by omega) = d + 9 := by
    intro d hd hd6
    have hd_raw := hperm1.mem_iff.mp hd
    simp only [List.mem_append, List.mem_singleton] at hd_raw
    rcases hd_raw with hd_res | hd_eq1
    · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hd_res
      have hjl : j < es.length := by rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
      change (addDigits es es.reverse 0).1[j]'hj = d at hget
      have hsp := hspec.2 j hjl
      rw [hrev_es j hjl] at hsp
      have hj_ne0 : j ≠ 0 := by
        intro hj0'; subst hj0'
        have heq : es[es.length - 1 - 0]'(by omega) = es[es.length - 1]'(by omega) := by congr 1
        rw [heq] at hsp; simp only [↓reduceIte, add_zero] at hsp; omega
      rw [if_neg hj_ne0] at hsp
      set r := min j (es.length - 1 - j)
      refine ⟨r, by dsimp only [r]; omega, by dsimp only [r]; omega, ?_⟩
      by_cases h : j ≤ es.length - 1 - j
      · have hr : r = j := Nat.min_eq_left h
        have ha : es[r]'(by omega) = es[j]'hjl := by congr 1
        have hb : es[es.length - 1 - r]'(by omega) = es[es.length - 1 - j]'(by omega) := by congr 1; omega
        omega
      · have hr : r = es.length - 1 - j := Nat.min_eq_right (by omega)
        have ha : es[r]'(by omega) = es[es.length - 1 - j]'(by omega) := by congr 1
        have hb : es[es.length - 1 - r]'(by omega) = es[j]'hjl := by congr 1; omega
        omega
    · omega
  -- Since es[L-1] >= 3 and es[0] + es[L-1] = 11, es[0] <= 8!
  obtain ⟨d, hd, hd6⟩ := hex_ge6
  obtain ⟨r1, hr1, hr1_le, hsum1⟩ := hpair_of_mem_ge6 d hd hd6
  have ha1 := hge_es 0 r1 (by omega) hr1 (by omega)
  have hb1 := hge_es 0 (es.length - 1 - r1) (by omega) (by omega) (by omega)
  have hle1 := hge_es r1 (es.length - 1 - r1) hr1 (by omega) hr1_le
  -- Pair sum >= 15 with es[0] <= 8 forces es[0] = 8, es[r1] = 8, es[L-1-r1] >= 7, es[L-1] = 3!
  have hlo0 : es[es.length - 1 - r0]'(by omega) ≤ 5 := by
    have := hge_es r0 (es.length - 1 - r0) (by omega) (by omega) hr0_le; omega
  have hr0_lt_r1 : r0 < r1 := by
    by_contra hge
    have := hge_es (es.length - 1 - r0) (es.length - 1 - r1) (by omega) (by omega) (by omega)
    omega
  have hro_ge := hge_es r0 r1 (by omega) hr1 (by omega)
  have hlo0_ge3 := hge_es (es.length - 1 - r0) (es.length - 1) (by omega) (by omega) (by omega)
  omega

/-- On any `U → (F or B)` transition with `2 * c₁(x) ≤ L x`, the intermediate state
`x' = rats (rats x)` has at most `3` copies of digit `1`. -/
theorem U_nonmaj_to_flat_nonunif_c1_le_3 {x : ℕ}
    (hx : RatsNormal x) (hx1 : RatsNormal (rats x)) (hx2 : RatsNormal (rats (rats x)))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hL3 : L (rats (rats (rats x))) = L x + 1) (hL4 : L (rats (rats (rats (rats x)))) = L x + 2)
    (hflat_u : S (rats x) = 2 * S x)
    (hgain_u : S (rats (rats x)) + 9 * L x = 2 * S (rats x))
    (hc1 : (Nat.digits 10 x).count 1 * 2 ≤ L x)
    (hflat_nu' : S (rats (rats (rats x))) ≠ 2 * S (rats (rats x))) :
    (Nat.digits 10 (rats (rats x))).count 1 ≤ 3 := by
  set ds := Nat.digits 10 x
  set es := Nat.digits 10 (rats x)
  set ds' := Nat.digits 10 (rats (rats x))
  have hlen_ds : ds.length = L x := rfl
  have hlen_es : es.length = L x := hL1
  have hlen_ds' : ds'.length = L x + 1 := hL2
  change ds.count 1 * 2 ≤ L x at hc1
  -- Structural facts from F/B on x'
  obtain ⟨p', hp'1, hp'2, hcc_ds', hno3', hno4', _, _, _, _, _, _, _⟩ :=
    flat_nonunif_exact_structure hx2 (by rw [hL2, hL3]) (by rw [hL2, hL4]) hflat_nu'
  have hge_es : ∀ i j (hi : i < es.length) (hj : j < es.length), i ≤ j → es[j]'hj ≤ es[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx1.2.1 i j hi hj hlt
  have hlt10_es : ∀ d ∈ es, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  -- On flat-uniform x → rats x with 2 * c₁(x) ≤ L x, every digit of es is ≥ 3!
  have hge3_es : ∀ d ∈ es, 3 ≤ d := by
    have ⟨hc0, _, _⟩ := aligned_flat_no_zero_no_one hx hL1 hL2
    have ⟨hdig_raw0, hcc0_eq⟩ := raw_digits_eq_addDigits hx
    change S (rats x) + 9 * carryCount ds ds.reverse 0 = 2 * S x at hcc0_eq
    have hcc0 : carryCount ds ds.reverse 0 = 0 := by omega
    have hspec0 := addDigits_zero_carryCount_spec ds ds.reverse (by simp) hcc0
    have hraw0_len : L (x + Nat.ofDigits 10 ds.reverse) = L x := by
      unfold L; rw [hdig_raw0, hc0, if_pos rfl]; exact addDigits_length ds ds.reverse 0 (by simp)
    have hperm0 : es.Perm (addDigits ds ds.reverse 0).1 := by
      have hp := (@rats_digits_spec x).2.2.2.1 (hL1.trans hraw0_len.symm)
      rw [hdig_raw0, hc0, if_pos rfl] at hp; exact hp
    intro d hd
    have hd_raw := hperm0.mem_iff.mp hd
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hd_raw
    have hjl : j < ds.length := by rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
    rw [hspec0.2 j hjl, List.getElem_reverse] at hget
    by_cases hj_lo : j < ds.length - ds.count 1
    · have ha : 2 ≤ ds[j]'hjl := descending_ge2_of_count_one hx.2.1 hx.2.2 j (by change j < ds.length - ds.count 1; omega)
      have hb := hx.2.2 _ (List.getElem_mem (show ds.length - 1 - j < ds.length by omega))
      omega
    · have ha := hx.2.2 _ (List.getElem_mem hjl)
      have hb : 2 ≤ ds[ds.length - 1 - j]'(by omega) :=
        descending_ge2_of_count_one hx.2.1 hx.2.2 (ds.length - 1 - j) (by change ds.length - 1 - j < ds.length - ds.count 1; omega)
      omega
  have hrev_es : ∀ (j : ℕ) (hj : j < es.length), es.reverse[j]'(by simp; omega) = es[es.length - 1 - j]'(by omega) :=
    fun j hj => by rw [List.getElem_reverse]
  -- Gain-uniform spec on es + es.reverse
  have ⟨_, hcc_sum1⟩ := raw_digits_eq_addDigits hx1
  change S (rats (rats x)) + 9 * carryCount es es.reverse 0 = 2 * S (rats x) at hcc_sum1
  have hcc_full : carryCount es es.reverse 0 = es.length := by omega
  have hspec := addDigits_full_carryCount_spec es es.reverse 0 (by simp) hlt10_es
    (fun d hd => hlt10_es d (List.mem_reverse.mp hd)) (by omega) hcc_full
  obtain ⟨_, hperm1, hno0_raw1⟩ := gain_step_raw_perm hx1 hL1 hL2
  have hmem_ds' : ∀ (j : ℕ) (hj : j < es.length),
      es[j]'hj + es[es.length - 1 - j]'(by omega) + (if j = 0 then 0 else 1) - 10 ∈ ds' := by
    intro j hj
    have hget := (hspec.2 j hj).2
    rw [hrev_es j hj] at hget
    rw [← hget]
    exact hperm1.mem_iff.mpr (List.mem_append_left _ (List.getElem_mem _))
  -- x' has a digit >= 6 (since carryCount ds' ds'.reverse 0 > 0)
  have hex_ge6 : ∃ d ∈ ds', 6 ≤ d := by
    have ⟨_, hno0', hno1'⟩ := aligned_flat_no_zero_no_one hx2 (by rw [hL2, hL3]) (by rw [hL2, hL4])
    have hcc_pos : 0 < carryCount ds' ds'.reverse 0 := by change carryCount ds' ds'.reverse 0 = L (rats (rats x)) - 2 * p' at hcc_ds'; omega
    obtain ⟨i0, hi0, hge12⟩ := exists_pair_ge_12_of_carryCount_pos ds' ds'.reverse (by simp) hcc_pos hno0' hno1'
    rw [List.getElem_reverse] at hge12
    by_cases h : 6 ≤ ds'[i0]'hi0
    · exact ⟨ds'[i0]'hi0, List.getElem_mem hi0, h⟩
    · exact ⟨ds'[ds'.length - 1 - i0]'(by omega), List.getElem_mem _, by omega⟩
  -- Suppose for contradiction that ds'.count 1 >= 4
  exact U_nonmaj_to_flat_nonunif_c1_le_3_core es ds' (by omega) hno3' hno4'
    hge_es hlt10_es hge3_es hrev_es hspec hperm1 hno0_raw1 hmem_ds' hex_ge6


/-- Helper: if `p` holds on every element of `l` at indices `a ≤ j < b ≤ l.length`,
then `b - a ≤ l.countP p`. -/
lemma list_countP_ge_of_slice {α : Type*} (l : List α) (p : α → Bool) (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ l.length)
    (h : ∀ (j : ℕ) (hj : j < l.length), a ≤ j → j < b → p (l[j]'hj) = true) :
    b - a ≤ l.countP p := by
  have hsp1 : l = l.take a ++ l.drop a := (List.take_append_drop a l).symm
  have hsp2 : l.drop a = (l.drop a).take (b - a) ++ (l.drop a).drop (b - a) :=
    (List.take_append_drop (b - a) (l.drop a)).symm
  have hle : ((l.drop a).take (b - a)).countP p ≤ l.countP p := by
    conv_rhs => rw [hsp1, List.countP_append, hsp2, List.countP_append]
    omega
  have hall : ∀ x ∈ (l.drop a).take (b - a), p x = true := by
    intro x hx
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hx
    have hlt : i < b - a := by simp only [List.length_take, List.length_drop] at hi; omega
    rw [List.getElem_take, List.getElem_drop] at hget
    rw [← hget]
    exact h (a + i) (by omega) (by omega) (by omega)
  have hlen : ((l.drop a).take (b - a)).length = b - a := by
    simp only [List.length_take, List.length_drop]; omega
  rw [List.countP_eq_length.mpr hall, hlen] at hle
  exact hle

/-- Exact 4-segment index specification of `addDigits ds ds.reverse 0` on any flat-nonuniform step. -/
lemma flat_nonunif_addDigits_spec {x : ℕ} (hx : RatsNormal x)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (p : ℕ) (hp1 : 1 ≤ p) (hp2 : 2 * p + 1 ≤ L x)
    (hcc : carryCount (Nat.digits 10 x) (Nat.digits 10 x).reverse 0 = L x - 2 * p)
    (hL1p_ge5 : ∀ hL1p : (Nat.digits 10 x).length - 1 - p < (Nat.digits 10 x).length,
      5 ≤ (Nat.digits 10 x)[(Nat.digits 10 x).length - 1 - p]'hL1p) :
    (Nat.digits 10 (rats x)).Perm (addDigits (Nat.digits 10 x) (Nat.digits 10 x).reverse 0).1 ∧
    (addDigits (Nat.digits 10 x) (Nat.digits 10 x).reverse 0).1.length = (Nat.digits 10 x).length ∧
    (∀ (j : ℕ) (hj : j < (Nat.digits 10 x).length), j < p →
      (Nat.digits 10 x)[j]'hj + (Nat.digits 10 x)[(Nat.digits 10 x).length - 1 - j]'(by omega) ≤ 9 ∧
      (addDigits (Nat.digits 10 x) (Nat.digits 10 x).reverse 0).1[j]'(by rw [addDigits_length _ _ 0 (by simp)]; exact hj) =
        (Nat.digits 10 x)[j]'hj + (Nat.digits 10 x)[(Nat.digits 10 x).length - 1 - j]'(by omega)) ∧
    (∀ (j : ℕ) (hj : j < (Nat.digits 10 x).length), p ≤ j → j ≤ (Nat.digits 10 x).length - 1 - p →
      10 ≤ (Nat.digits 10 x)[j]'hj + (Nat.digits 10 x)[(Nat.digits 10 x).length - 1 - j]'(by omega) ∧
      (addDigits (Nat.digits 10 x) (Nat.digits 10 x).reverse 0).1[j]'(by rw [addDigits_length _ _ 0 (by simp)]; exact hj) =
        (Nat.digits 10 x)[j]'hj + (Nat.digits 10 x)[(Nat.digits 10 x).length - 1 - j]'(by omega) + (if j = p then 0 else 1) - 10) ∧
    (∀ (hp1' : p - 1 < (Nat.digits 10 x).length) (hLp' : (Nat.digits 10 x).length - p < (Nat.digits 10 x).length),
      (Nat.digits 10 x)[p - 1]'hp1' + (Nat.digits 10 x)[(Nat.digits 10 x).length - p]'hLp' ≤ 8 ∧
      (addDigits (Nat.digits 10 x) (Nat.digits 10 x).reverse 0).1[(Nat.digits 10 x).length - p]'(by rw [addDigits_length _ _ 0 (by simp)]; exact hLp') =
        (Nat.digits 10 x)[(Nat.digits 10 x).length - p]'hLp' + (Nat.digits 10 x)[p - 1]'hp1' + 1) ∧
    (∀ (j : ℕ) (hj : j < (Nat.digits 10 x).length), (Nat.digits 10 x).length - p < j →
      (Nat.digits 10 x)[j]'hj + (Nat.digits 10 x)[(Nat.digits 10 x).length - 1 - j]'(by omega) ≤ 9 ∧
      (addDigits (Nat.digits 10 x) (Nat.digits 10 x).reverse 0).1[j]'(by rw [addDigits_length _ _ 0 (by simp)]; exact hj) =
        (Nat.digits 10 x)[j]'hj + (Nat.digits 10 x)[(Nat.digits 10 x).length - 1 - j]'(by omega)) := by
  set ds := Nat.digits 10 x
  set res := (addDigits ds ds.reverse 0).1
  have hlen_ds : ds.length = L x := rfl
  change carryCount ds ds.reverse 0 = ds.length - 2 * p at hcc
  have hlen_res : res.length = ds.length := addDigits_length _ _ 0 (by simp)
  have hlt10 : ∀ d ∈ ds, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hge_ds : ∀ i j (hi : i < ds.length) (hj : j < ds.length), i ≤ j → ds[j]'hj ≤ ds[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx.2.1 i j hi hj hlt
  have hrev : ∀ (j : ℕ) (hj : j < ds.length), ds.reverse[j]'(by simp; omega) = ds[ds.length - 1 - j]'(by omega) :=
    fun j hj => by rw [List.getElem_reverse]
  have ⟨hc0, _, _⟩ := aligned_flat_no_zero_no_one hx hL1 hL2
  have ⟨hdig_raw, _⟩ := raw_digits_eq_addDigits hx
  have hraw_len : L (x + Nat.ofDigits 10 ds.reverse) = L x := by
    unfold L; rw [hdig_raw, hc0, if_pos rfl]; exact hlen_res
  have hperm : (Nat.digits 10 (rats x)).Perm res := by
    have hp := (@rats_digits_spec x).2.2.2.1 (hL1.trans hraw_len.symm)
    rw [hdig_raw, hc0, if_pos rfl] at hp; exact hp
  set mid_len := ds.length - 2 * p
  have hsp1 := addDigits_split ds ds.reverse 0 p (by simp) (by omega)
  set c_pref := (addDigits (ds.take p) (ds.reverse.take p) 0).2
  have hc_pref_le1 : c_pref ≤ 1 :=
    (addDigits_carry_le_one (ds.take p) (ds.reverse.take p) 0 (by simp)
      (fun d hd => hlt10 d (List.mem_of_mem_take hd))
      (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_take hd))) (by omega)).1
  have hsp2 := addDigits_split (ds.drop p) (ds.reverse.drop p) c_pref mid_len (by simp) (by simp; omega)
  have hmid_full := addDigits_full_carry_seg ((ds.drop p).take mid_len) ((ds.reverse.drop p).take mid_len) c_pref
    (by simp) (by intro h; have := congrArg List.length h; simp only [List.length_take, List.length_drop, List.length_nil] at this; omega)
    hc_pref_le1
    (fun d hd => hlt10 d (List.mem_of_mem_drop (List.mem_of_mem_take hd)))
    (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take hd))))
    (fun j hj => by
      have hjl : j < mid_len := by simp only [List.length_take, List.length_drop] at hj; omega
      rw [List.getElem_take, List.getElem_take, List.getElem_drop, List.getElem_drop, hrev (p + j) (by omega)]
      have h1 := hge_ds (p + j) (ds.length - 1 - p) (by omega) (by omega) (by omega)
      have h2 := hge_ds (ds.length - 1 - (p + j)) (ds.length - 1 - p) (by omega) (by omega) (by omega)
      have h5 := hL1p_ge5 (by omega)
      omega)
  have hmid_len_eq : ((ds.drop p).take mid_len).length = mid_len := by simp only [List.length_take, List.length_drop]; omega
  have hcc_pref0 : carryCount (ds.take p) (ds.reverse.take p) 0 = 0 := by
    have h1 := hsp1.2.2; have h2 := hsp2.2.2; have h3 := hmid_full.2.1; rw [hmid_len_eq] at h3; dsimp only [c_pref, mid_len] at h2 h3; omega
  have hcc_tail0 : carryCount ((ds.drop p).drop mid_len) ((ds.reverse.drop p).drop mid_len)
      (addDigits ((ds.drop p).take mid_len) ((ds.reverse.drop p).take mid_len) c_pref).2 = 0 := by
    have h1 := hsp1.2.2; have h2 := hsp2.2.2; have h3 := hmid_full.2.1; rw [hmid_len_eq] at h3; dsimp only [c_pref, mid_len] at h2 h3 ⊢; omega
  have hspec_pref := addDigits_zero_carryCount_spec (ds.take p) (ds.reverse.take p) (by simp) hcc_pref0
  have hc_pref_eq0 : c_pref = 0 := hspec_pref.1
  have hmid_c_eq1 : (addDigits ((ds.drop p).take mid_len) ((ds.reverse.drop p).take mid_len) c_pref).2 = 1 := hmid_full.1
  have hspec_mid := addDigits_full_carryCount_spec ((ds.drop p).take mid_len) ((ds.reverse.drop p).take mid_len) c_pref
    (by simp)
    (fun d hd => hlt10 d (List.mem_of_mem_drop (List.mem_of_mem_take hd)))
    (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take hd))))
    hc_pref_le1 hmid_full.2.1
  have htail_eq1 : (ds.drop p).drop mid_len = ds.drop (ds.length - p) := by
    rw [List.drop_drop]; congr 1; omega
  have htail_eq2 : (ds.reverse.drop p).drop mid_len = ds.reverse.drop (ds.length - p) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hmid_c_eq1, htail_eq1, htail_eq2] at hcc_tail0
  have htail_cons1 : ds.drop (ds.length - p) = ds[ds.length - p]'(by omega) :: ds.drop (ds.length - p + 1) :=
    List.drop_eq_getElem_cons (by omega)
  have htail_cons2 : ds.reverse.drop (ds.length - p) = ds.reverse[ds.length - p]'(by simp; omega) :: ds.reverse.drop (ds.length - p + 1) :=
    List.drop_eq_getElem_cons (by simp; omega)
  rw [htail_cons1, htail_cons2] at hcc_tail0
  simp only [carryCount] at hcc_tail0
  have hlp_sum_le8 : ds[p - 1]'(by omega) + ds[ds.length - p]'(by omega) ≤ 8 := by
    rw [hrev (ds.length - p) (by omega)] at hcc_tail0
    have heq : ds[ds.length - 1 - (ds.length - p)]'(by omega) = ds[p - 1]'(by omega) := by congr 1; omega
    rw [heq] at hcc_tail0
    omega
  have hlp_div : (ds[ds.length - p]'(by omega) + ds.reverse[ds.length - p]'(by simp; omega) + 1) / 10 = 0 := by
    rw [hrev (ds.length - p) (by omega)]
    have heq : ds[ds.length - 1 - (ds.length - p)]'(by omega) = ds[p - 1]'(by omega) := by congr 1; omega
    rw [heq]; omega
  have hcc_rest0 : carryCount (ds.drop (ds.length - p + 1)) (ds.reverse.drop (ds.length - p + 1)) 0 = 0 := by
    rw [hlp_div] at hcc_tail0
    omega
  have hspec_rest := addDigits_zero_carryCount_spec (ds.drop (ds.length - p + 1)) (ds.reverse.drop (ds.length - p + 1))
    (by simp) hcc_rest0
  have hres_eq : res =
      (addDigits (ds.take p) (ds.reverse.take p) 0).1 ++
      (addDigits ((ds.drop p).take mid_len) ((ds.reverse.drop p).take mid_len) c_pref).1 ++
      ((ds[ds.length - p]'(by omega) + ds.reverse[ds.length - p]'(by simp; omega) + 1) % 10 ::
        (addDigits (ds.drop (ds.length - p + 1)) (ds.reverse.drop (ds.length - p + 1)) 0).1) := by
    have h1 := hsp1.1
    have h2 := hsp2.1
    rw [hmid_c_eq1, htail_eq1, htail_eq2, htail_cons1, htail_cons2] at h2
    simp only [addDigits, hlp_div] at h2
    change res = _ at h1
    rw [h1, h2, List.append_assoc]
  have hpref_len : (addDigits (ds.take p) (ds.reverse.take p) 0).1.length = p := by
    rw [addDigits_length _ _ 0 (by simp), List.length_take]; omega
  have hmid_res_len : (addDigits ((ds.drop p).take mid_len) ((ds.reverse.drop p).take mid_len) c_pref).1.length = mid_len := by
    rw [addDigits_length _ _ c_pref (by simp), hmid_len_eq]
  change (Nat.digits 10 (rats x)).Perm res ∧ res.length = ds.length ∧
    (∀ (j : ℕ) (hj : j < ds.length), j < p → ds[j]'hj + ds[ds.length - 1 - j]'(by omega) ≤ 9 ∧ res[j]'(by omega) = ds[j]'hj + ds[ds.length - 1 - j]'(by omega)) ∧
    (∀ (j : ℕ) (hj : j < ds.length), p ≤ j → j ≤ ds.length - 1 - p → 10 ≤ ds[j]'hj + ds[ds.length - 1 - j]'(by omega) ∧ res[j]'(by omega) = ds[j]'hj + ds[ds.length - 1 - j]'(by omega) + (if j = p then 0 else 1) - 10) ∧
    (∀ (hp1' : p - 1 < ds.length) (hLp' : ds.length - p < ds.length), ds[p - 1]'hp1' + ds[ds.length - p]'hLp' ≤ 8 ∧ res[ds.length - p]'(by omega) = ds[ds.length - p]'hLp' + ds[p - 1]'hp1' + 1) ∧
    (∀ (j : ℕ) (hj : j < ds.length), ds.length - p < j → ds[j]'hj + ds[ds.length - 1 - j]'(by omega) ≤ 9 ∧ res[j]'(by omega) = ds[j]'hj + ds[ds.length - 1 - j]'(by omega))
  refine ⟨hperm, hlen_res, ?_, ?_, ?_, ?_⟩
  · intro j hj hjp
    have hsp := hspec_pref.2 j (by simp only [List.length_take]; omega)
    rw [List.getElem_take, List.getElem_take, hrev j hj] at hsp
    have hget : res[j]'(by omega) = (addDigits (ds.take p) (ds.reverse.take p) 0).1[j]'(by omega) := by
      conv_lhs => simp only [hres_eq]
      rw [List.getElem_append_left (by rw [List.length_append, hpref_len]; omega),
          List.getElem_append_left (by omega)]
    have heq_j : res[j]'(by omega) = ds[j]'hj + ds[ds.length - 1 - j]'(by omega) := hget.trans hsp
    have hlt10_pref : res[j]'(by omega) < 10 :=
      Nat.digits_lt_base (by norm_num) (hperm.mem_iff.mpr (List.getElem_mem _))
    exact ⟨by omega, heq_j⟩
  · intro j hj hjp1 hjp2
    have h1 := hge_ds j (ds.length - 1 - p) hj (by omega) hjp2
    have h2 := hge_ds (ds.length - 1 - j) (ds.length - 1 - p) (by omega) (by omega) (by omega)
    have h5 := hL1p_ge5 (by omega)
    refine ⟨by omega, ?_⟩
    have hsp := hspec_mid.2 (j - p) (by rw [hmid_len_eq]; omega)
    rw [List.getElem_take, List.getElem_take, List.getElem_drop, List.getElem_drop] at hsp
    have ha : ds[p + (j - p)]'(by omega) = ds[j]'hj := by congr 1; omega
    have hb : ds.reverse[p + (j - p)]'(by simp; omega) = ds[ds.length - 1 - j]'(by omega) := by
      rw [hrev (p + (j - p)) (by omega)]; congr 1; omega
    rw [ha, hb] at hsp
    have hget : res[j]'(by omega) =
        (addDigits ((ds.drop p).take mid_len) ((ds.reverse.drop p).take mid_len) c_pref).1[j - p]'(by omega) := by
      conv_lhs => simp only [hres_eq]
      rw [List.getElem_append_left (by rw [List.length_append, hpref_len, hmid_res_len]; omega),
          List.getElem_append_right (by omega)]
      congr 1; omega
    rw [hget, hsp.2]
    split_ifs with hjp hjp' <;> omega
  · intro hp1' hLp'
    refine ⟨hlp_sum_le8, ?_⟩
    have hget : res[ds.length - p]'(by omega) =
        (ds[ds.length - p]'(by omega) + ds.reverse[ds.length - p]'(by simp; omega) + 1) % 10 := by
      conv_lhs => simp only [hres_eq]
      rw [List.getElem_append_right (by rw [List.length_append, hpref_len, hmid_res_len]; omega)]
      have hsub : ds.length - p - ((addDigits (ds.take p) (ds.reverse.take p) 0).1 ++
          (addDigits ((ds.drop p).take mid_len) ((ds.reverse.drop p).take mid_len) c_pref).1).length = 0 := by
        rw [List.length_append, hpref_len, hmid_res_len]; omega
      simp only [hsub, List.getElem_cons_zero]
    rw [hget, hrev (ds.length - p) (by omega)]
    have heq : ds[ds.length - 1 - (ds.length - p)]'(by omega) = ds[p - 1]'(by omega) := by congr 1; omega
    rw [heq]; omega
  · intro j hj hgt
    have hr := hspec_rest.2 (j - (ds.length - p + 1)) (by simp only [List.length_drop]; omega)
    rw [List.getElem_drop, List.getElem_drop] at hr
    have ha : ds[ds.length - p + 1 + (j - (ds.length - p + 1))]'(by omega) = ds[j]'hj := by congr 1; omega
    have hb : ds.reverse[ds.length - p + 1 + (j - (ds.length - p + 1))]'(by simp; omega) =
        ds[ds.length - 1 - j]'(by omega) := by
      rw [hrev _ (by omega)]; congr 1; omega
    rw [ha, hb] at hr
    have hget : res[j]'(by omega) =
        (addDigits (ds.drop (ds.length - p + 1)) (ds.reverse.drop (ds.length - p + 1)) 0).1[j - (ds.length - p + 1)]'(by
          rw [addDigits_length _ _ 0 (by simp), List.length_drop]; omega) := by
      conv_lhs => simp only [hres_eq]
      rw [List.getElem_append_right (by rw [List.length_append, hpref_len, hmid_res_len]; omega)]
      have hsub : j - ((addDigits (ds.take p) (ds.reverse.take p) 0).1 ++
          (addDigits ((ds.drop p).take mid_len) ((ds.reverse.drop p).take mid_len) c_pref).1).length =
          (j - (ds.length - p + 1)) + 1 := by
        rw [List.length_append, hpref_len, hmid_res_len]; omega
      simp only [hsub, List.getElem_cons_succ]
    have heq_j : res[j]'(by omega) = ds[j]'hj + ds[ds.length - 1 - j]'(by omega) := hget.trans hr
    have hlt10_r : res[j]'(by omega) < 10 :=
      Nat.digits_lt_base (by norm_num) (hperm.mem_iff.mpr (List.getElem_mem _))
    exact ⟨by omega, heq_j⟩

/-- If `rats x` is RATS-normal with every digit `≥ 2`, `2 ≤ L x`, `L (rats x) = L x`,
`L (rats (rats x)) = L x + 1`, and `2 * count 9 > L x`, then `9 ∈ rats (rats x)`. -/
lemma majority_nines_gain_has_nine {x : ℕ} (hx1 : RatsNormal (rats x))
    (hL : 2 ≤ L x) (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hge2 : ∀ d ∈ Nat.digits 10 (rats x), 2 ≤ d)
    (hmaj9 : L x < 2 * (Nat.digits 10 (rats x)).count 9) :
    9 ∈ Nat.digits 10 (rats (rats x)) := by
  set es := Nat.digits 10 (rats x)
  have hlen : es.length = L x := hL1
  change L x < 2 * es.count 9 at hmaj9
  have hlt10 : ∀ d ∈ es, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hge_es : ∀ i j (hi : i < es.length) (hj : j < es.length), i ≤ j → es[j]'hj ≤ es[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx1.2.1 i j hi hj hlt
  have hpref9 : ∀ (j : ℕ) (hj : j < es.length), j < es.count 9 → es[j]'hj = 9 := by
    intro j hj hjc
    by_contra hne
    have hlt9 : es[j]'hj ≤ 8 := by have := hlt10 _ (List.getElem_mem hj); omega
    have hsp : es = es.take j ++ es.drop j := (List.take_append_drop j es).symm
    have hdrop_no9 : 9 ∉ es.drop j := by
      intro h9
      obtain ⟨r, hr, hget⟩ := List.getElem_of_mem h9
      rw [List.getElem_drop] at hget
      have hrl : j + r < es.length := by simp at hr; omega
      have := hge_es j (j + r) hj hrl (by omega)
      omega
    have hcnt : es.count 9 = (es.take j).count 9 := by
      conv_lhs => rw [hsp]; rw [List.count_append, List.count_eq_zero.mpr hdrop_no9, add_zero]
    have hle : (es.take j).count 9 ≤ j := (List.count_le_length).trans (by simp)
    omega
  have hfull := addDigits_full_carry_seg es es.reverse 0 (by simp)
    (by intro h; have := congrArg List.length h; simp only [List.length_nil] at this; omega) (by omega)
    hlt10 (fun d hd => hlt10 d (List.mem_reverse.mp hd))
    (fun j hj => by
      rw [List.getElem_reverse]
      by_cases h : j < es.count 9
      · have h1 := hpref9 j hj h
        have h2 := hge2 _ (List.getElem_mem (show es.length - 1 - j < es.length by omega))
        omega
      · have h1 := hge2 _ (List.getElem_mem hj)
        have h2 := hpref9 (es.length - 1 - j) (by omega) (by omega)
        omega)
  have hspec := addDigits_full_carryCount_spec es es.reverse 0 (by simp) hlt10
    (fun d hd => hlt10 d (List.mem_reverse.mp hd)) (by omega) hfull.2.1
  obtain ⟨_, hperm, _⟩ := gain_step_raw_perm hx1 hL1 hL2
  set m := es.length / 2
  have hm_ge1 : 1 ≤ m := by omega
  have hm_lt : m < es.length := by omega
  have hsp := (hspec.2 m hm_lt).2
  rw [List.getElem_reverse, if_neg (by omega)] at hsp
  have ha := hpref9 m hm_lt (by omega)
  have hb := hpref9 (es.length - 1 - m) (by omega) (by omega)
  have hval : (addDigits es es.reverse 0).1[m]'(by rw [addDigits_length _ _ 0 (by simp)]; exact hm_lt) = 9 := by omega
  rw [← hval]
  exact hperm.mem_iff.mpr (List.mem_append_left _ (List.getElem_mem _))

/-- Helper: complementary `countP` sum for a threshold `k`: `l.length = countP (≤ k) + countP (k + 1 ≤ ·)`. -/
lemma list_length_eq_countP_le_add_ge (l : List ℕ) (k k1 : ℕ) (hk : k1 = k + 1) :
    l.length = l.countP (fun d => decide (d ≤ k)) + l.countP (fun d => decide (k1 ≤ d)) := by
  subst hk
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.countP_cons]
    by_cases h : a ≤ k
    · have h2 : ¬ (k + 1 ≤ a) := by omega
      simp only [h, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    · have h2 : k + 1 ≤ a := by omega
      simp only [h, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

set_option maxHeartbeats 800000 in
/-- Helper for Case B of `no_flat_nonunif_after_F_of_c1_le_3`: on a flat-nonuniform step `x → rats x`
with `c₁(x) ≤ 3` and `c₁(x) < p`, `es = digits (rats x)` has at least `L - 2*p` digits `≤ 3`
and at least `2*p - 6` digits `≥ 8`. -/
lemma flat_nonunif_c1_le_3_es_counts {x : ℕ}
    (hx : RatsNormal x) (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hc1 : (Nat.digits 10 x).count 1 ≤ 3)
    (hflat_nu : S (rats x) ≠ 2 * S x)
    (p : ℕ) (hp1 : 1 ≤ p) (hp2 : 2 * p + 1 ≤ L x)
    (hcc_ds : carryCount (Nat.digits 10 x) (Nat.digits 10 x).reverse 0 = L x - 2 * p)
    (hno3_ds : 3 ∉ Nat.digits 10 x) (hno6_es : 6 ∉ Nat.digits 10 (rats x))
    (hno7_of_5 : 5 ∈ Nat.digits 10 x → 7 ∉ Nat.digits 10 (rats x))
    (hL1p_ge5 : ∀ hL1p : (Nat.digits 10 x).length - 1 - p < (Nat.digits 10 x).length,
      5 ≤ (Nat.digits 10 x)[(Nat.digits 10 x).length - 1 - p]'hL1p)
    (hp_gt : (Nat.digits 10 x).count 1 < p) :
    (Nat.digits 10 (rats x)).length - 2 * p ≤ (Nat.digits 10 (rats x)).countP (fun d => decide (d ≤ 3)) ∧
    2 * p - 6 ≤ (Nat.digits 10 (rats x)).countP (fun d => decide (8 ≤ d)) := by
  set ds := Nat.digits 10 x
  set es := Nat.digits 10 (rats x)
  have hlen_ds : ds.length = L x := rfl
  have hlen_es : es.length = L x := hL1
  change ds.count 1 ≤ 3 at hc1
  change ds.count 1 < p at hp_gt
  change 3 ∉ ds at hno3_ds
  change 6 ∉ es at hno6_es
  change 5 ∈ ds → 7 ∉ es at hno7_of_5
  change ∀ hL1p : ds.length - 1 - p < ds.length, 5 ≤ ds[ds.length - 1 - p]'hL1p at hL1p_ge5
  have hge_ds : ∀ i j (hi : i < ds.length) (hj : j < ds.length), i ≤ j → ds[j]'hj ≤ ds[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx.2.1 i j hi hj hlt
  have hspec0 := flat_nonunif_addDigits_spec hx hL1 hL2 p hp1 hp2 hcc_ds hL1p_ge5
  set res0 := (addDigits ds ds.reverse 0).1
  have hperm0 : es.Perm res0 := hspec0.1
  have hlen_res0 : res0.length = ds.length := hspec0.2.1
  have hspec0_lp : ds[p - 1]'(by omega) + ds[ds.length - p]'(by omega) ≤ 8 ∧
      res0[ds.length - p]'(by omega) = ds[ds.length - p]'(by omega) + ds[p - 1]'(by omega) + 1 :=
    hspec0.2.2.2.2.1 (show p - 1 < ds.length by omega) (show ds.length - p < ds.length by omega)
  have hdp1_ge5 : 5 ≤ ds[p - 1]'(by omega) :=
    le_trans (hL1p_ge5 (by omega)) (hge_ds (p - 1) (ds.length - 1 - p) (by omega) (by omega) (by omega))
  have hLp_le3 : ds[ds.length - p]'(by omega) ≤ 3 := by have := hspec0_lp.1; omega
  have hLp_ge2 : 2 ≤ ds[ds.length - p]'(by omega) :=
    descending_ge2_of_count_one hx.2.1 hx.2.2 (ds.length - p) (by change ds.length - p < ds.length - ds.count 1; omega)
  have hLp_ne3 : ds[ds.length - p]'(by omega) ≠ 3 := fun h => hno3_ds (h ▸ List.getElem_mem _)
  have hLp_eq2 : ds[ds.length - p]'(by omega) = 2 := by omega
  have hdp1_le6 : ds[p - 1]'(by omega) ≤ 6 := by have := hspec0_lp.1; omega
  have hmid_le3 : ∀ (j : ℕ) (hj : j < res0.length), p ≤ j → j ≤ ds.length - 1 - p → res0[j]'hj ≤ 3 := by
    intro j hj hjp1 hjp2
    have hjl : j < ds.length := by omega
    have hsp : res0[j]'hj = ds[j]'hjl + ds[ds.length - 1 - j]'(by omega) + (if j = p then 0 else 1) - 10 :=
      (hspec0.2.2.2.1 j hjl hjp1 hjp2).2
    have ha := hge_ds (p - 1) j (by omega) hjl (by omega)
    have hb := hge_ds (p - 1) (ds.length - 1 - j) (by omega) (by omega) (by omega)
    split_ifs at hsp <;> omega
  have hcnt_le3_es : es.length - 2 * p ≤ es.countP (fun d => decide (d ≤ 3)) := by
    rw [hperm0.countP_eq]
    have := list_countP_ge_of_slice res0 (fun d => decide (d ≤ 3)) p (ds.length - p) (by omega) (by omega)
      (fun j hj h1 h2 => by simp only [decide_eq_true_eq]; exact hmid_le3 j hj h1 (by omega))
    omega
  have hcnt_ge8_es : 2 * p - 6 ≤ es.countP (fun d => decide (8 ≤ d)) := by
    rw [hperm0.countP_eq]
    by_cases h5 : 5 ∈ ds
    · have hno7 : 7 ∉ es := hno7_of_5 h5
      have hpref_ge8 : p ≤ (res0.take p).countP (fun d => decide (8 ≤ d)) := by
        have hall : ∀ d ∈ res0.take p, decide (8 ≤ d) = true := by
          intro d hd
          obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hd
          have hjp : j < p := by simp at hj; omega
          rw [List.getElem_take] at hget
          have hsp : res0[j]'(by omega) = ds[j]'(by omega) + ds[ds.length - 1 - j]'(by omega) :=
            (hspec0.2.2.1 j (show j < ds.length by omega) hjp).2
          have ha := le_trans (hL1p_ge5 (by omega)) (hge_ds j (ds.length - 1 - p) (by omega) (by omega) (by omega))
          have hb := hx.2.2 _ (List.getElem_mem (show ds.length - 1 - j < ds.length by omega))
          have hd_es : d ∈ es := hperm0.mem_iff.mpr (hget ▸ List.getElem_mem _)
          have hne6 : d ≠ 6 := fun h => hno6_es (h ▸ hd_es)
          have hne7 : d ≠ 7 := fun h => hno7 (h ▸ hd_es)
          simp only [decide_eq_true_eq]; omega
        rw [List.countP_eq_length.mpr hall, List.length_take]; omega
      have htail_ge8 : p ≤ (res0.drop (ds.length - p)).countP (fun d => decide (8 ≤ d)) := by
        have hall : ∀ d ∈ res0.drop (ds.length - p), decide (8 ≤ d) = true := by
          intro d hd
          obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hd
          have hrp : r < p := by simp at hr; omega
          rw [List.getElem_drop] at hget
          have hd_es : d ∈ es := hperm0.mem_iff.mpr (hget ▸ List.getElem_mem _)
          have hne6 : d ≠ 6 := fun h => hno6_es (h ▸ hd_es)
          have hne7 : d ≠ 7 := fun h => hno7 (h ▸ hd_es)
          by_cases hr0 : r = 0
          · subst hr0
            have hsp := hspec0_lp.2
            have : d = ds[ds.length - p]'(by omega) + ds[p - 1]'(by omega) + 1 := by
              have heq : res0[ds.length - p + 0]'(by omega) = res0[ds.length - p]'(by omega) := by congr 1
              rw [← hget, heq, hsp]
            simp only [decide_eq_true_eq]; omega
          · have hsp : res0[ds.length - p + r]'(by omega) =
                ds[ds.length - p + r]'(by omega) + ds[ds.length - 1 - (ds.length - p + r)]'(by omega) :=
              (hspec0.2.2.2.2.2 (ds.length - p + r) (show ds.length - p + r < ds.length by omega) (show ds.length - p < ds.length - p + r by omega)).2
            have ha := hx.2.2 _ (List.getElem_mem (show ds.length - p + r < ds.length by omega))
            have hb := le_trans (hL1p_ge5 (by omega)) (hge_ds (ds.length - 1 - (ds.length - p + r)) (ds.length - 1 - p) (by omega) (by omega) (by omega))
            simp only [decide_eq_true_eq]; omega
        rw [List.countP_eq_length.mpr hall, List.length_drop]; omega
      have hsp1 : res0 = res0.take p ++ res0.drop p := (List.take_append_drop p res0).symm
      have hsp2 : res0.drop p = (res0.drop p).take (ds.length - 2 * p) ++ res0.drop (ds.length - p) := by
        have := (List.take_append_drop (ds.length - 2 * p) (res0.drop p)).symm
        rw [List.drop_drop] at this
        have heq : p + (ds.length - 2 * p) = ds.length - p := by omega
        rw [heq] at this; exact this
      conv_rhs => rw [hsp1, List.countP_append, hsp2, List.countP_append]
      omega
    · have hge6_ds : ∀ (j : ℕ) (hj : j < ds.length), j ≤ ds.length - 1 - p → 6 ≤ ds[j]'hj := by
        intro j hj hle
        have h5' := le_trans (hL1p_ge5 (by omega)) (hge_ds j (ds.length - 1 - p) hj (by omega) hle)
        have hne5 : ds[j]'hj ≠ 5 := fun h => h5 (h ▸ List.getElem_mem hj)
        omega
      set c1 := ds.count 1
      have hpref_ge8 : p - c1 ≤ (res0.take p).countP (fun d => decide (8 ≤ d)) :=
        list_countP_ge_of_slice (res0.take p) (fun d => decide (8 ≤ d)) c1 p (by omega) (by simp; omega)
          (fun j hj h1 h2 => by
            rw [List.getElem_take]
            have hsp : res0[j]'(by omega) = ds[j]'(by omega) + ds[ds.length - 1 - j]'(by omega) :=
              (hspec0.2.2.1 j (show j < ds.length by omega) h2).2
            have ha := hge6_ds j (by omega) (by omega)
            have hb : 2 ≤ ds[ds.length - 1 - j]'(by omega) :=
              descending_ge2_of_count_one hx.2.1 hx.2.2 (ds.length - 1 - j) (by change ds.length - 1 - j < ds.length - c1; omega)
            simp only [decide_eq_true_eq]; omega)
      have htail_ge8 : p - c1 ≤ (res0.drop (ds.length - p)).countP (fun d => decide (8 ≤ d)) := by
        have h1 := list_countP_ge_of_slice (res0.drop (ds.length - p)) (fun d => decide (8 ≤ d)) 0 (p - c1) (by omega) (by simp; omega)
          (fun r hr _ hrlt => by
            rw [List.getElem_drop]
            by_cases hr0 : r = 0
            · subst hr0
              have hsp := hspec0_lp.2
              have ha := hge6_ds (p - 1) (by omega) (by omega)
              have heq : res0[ds.length - p + 0]'(by omega) = res0[ds.length - p]'(by omega) := by congr 1
              simp only [decide_eq_true_eq]; rw [heq, hsp]; omega
            · have hsp : res0[ds.length - p + r]'(by omega) =
                  ds[ds.length - p + r]'(by omega) + ds[ds.length - 1 - (ds.length - p + r)]'(by omega) :=
                (hspec0.2.2.2.2.2 (ds.length - p + r) (show ds.length - p + r < ds.length by omega) (show ds.length - p < ds.length - p + r by omega)).2
              have ha : 2 ≤ ds[ds.length - p + r]'(by omega) :=
                descending_ge2_of_count_one hx.2.1 hx.2.2 (ds.length - p + r) (by change ds.length - p + r < ds.length - c1; omega)
              have hb := hge6_ds (ds.length - 1 - (ds.length - p + r)) (by omega) (by omega)
              simp only [decide_eq_true_eq]; omega)
        omega
      have hsp1 : res0 = res0.take p ++ res0.drop p := (List.take_append_drop p res0).symm
      have hsp2 : res0.drop p = (res0.drop p).take (ds.length - 2 * p) ++ res0.drop (ds.length - p) := by
        have := (List.take_append_drop (ds.length - 2 * p) (res0.drop p)).symm
        rw [List.drop_drop] at this
        have heq : p + (ds.length - 2 * p) = ds.length - p := by omega
        rw [heq] at this; exact this
      conv_rhs => rw [hsp1, List.countP_append, hsp2, List.countP_append]
      omega
  exact ⟨hcnt_le3_es, hcnt_ge8_es⟩

set_option maxHeartbeats 600000 in
/-- Part 1 of Case B of `no_flat_nonunif_after_F_of_c1_le_3`: derives the `ds'` digit-count
and pivot bounds from the `es` bounds. -/
lemma flat_nonunif_c1_le_3_caseB_ds'_bounds {x : ℕ}
    (hx1 : RatsNormal (rats x)) (hx2 : RatsNormal (rats (rats x)))
    (hL : 241 ≤ L x)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hgain_u : S (rats (rats x)) + 9 * L x = 2 * S (rats x))
    (p : ℕ) (hp1 : 1 ≤ p) (hp2 : 2 * p + 1 ≤ L x)
    (hcnt_le3_es : (Nat.digits 10 (rats x)).length - 2 * p ≤ (Nat.digits 10 (rats x)).countP (fun d => decide (d ≤ 3)))
    (hcnt_ge8_es : 2 * p - 6 ≤ (Nat.digits 10 (rats x)).countP (fun d => decide (8 ≤ d)))
    (p' : ℕ) (hp'1 : 1 ≤ p') (hp'2 : 2 * p' + 1 ≤ L (rats (rats x)))
    (hno3' : 3 ∉ Nat.digits 10 (rats (rats x)))
    (hL1p'_ge5 : ∀ hL1p : (Nat.digits 10 (rats (rats x))).length - 1 - p' < (Nat.digits 10 (rats (rats x))).length,
      5 ≤ (Nat.digits 10 (rats (rats x)))[(Nat.digits 10 (rats (rats x))).length - 1 - p']'hL1p) :
    2 ∈ Nat.digits 10 (rats (rats x)) ∧
    2 * (L x - 2 * p) + 1 ≤ p' ∧
    4 * p - L x - 12 ≤ (Nat.digits 10 (rats (rats x))).countP (fun d => decide (7 ≤ d)) ∧
    3 * L x + 2 ≤ 8 * p := by
  set es := Nat.digits 10 (rats x)
  set ds' := Nat.digits 10 (rats (rats x))
  have hlen_es : es.length = L x := hL1
  have hlen_ds' : ds'.length = L x + 1 := hL2
  change 3 ∉ ds' at hno3'
  change ∀ hL1p : ds'.length - 1 - p' < ds'.length, 5 ≤ ds'[ds'.length - 1 - p']'hL1p at hL1p'_ge5
  have hlt10_es : ∀ d ∈ es, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hge_es : ∀ i j (hi : i < es.length) (hj : j < es.length), i ≤ j → es[j]'hj ≤ es[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx1.2.1 i j hi hj hlt
  have hge_ds' : ∀ i j (hi : i < ds'.length) (hj : j < ds'.length), i ≤ j → ds'[j]'hj ≤ ds'[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx2.2.1 i j hi hj hlt
  have hrev_es : ∀ (j : ℕ) (hj : j < es.length), es.reverse[j]'(by simp; omega) = es[es.length - 1 - j]'(by omega) :=
    fun j hj => by rw [List.getElem_reverse]
  have hcc_sum1 := (raw_digits_eq_addDigits hx1).2
  change S (rats (rats x)) + 9 * carryCount es es.reverse 0 = 2 * S (rats x) at hcc_sum1
  have hcc_full1 : carryCount es es.reverse 0 = es.length := by omega
  have hspec1 := addDigits_full_carryCount_spec es es.reverse 0 (by simp) hlt10_es
    (fun d hd => hlt10_es d (List.mem_reverse.mp hd)) (by omega) hcc_full1
  have hperm1 := (gain_step_raw_perm hx1 hL1 hL2).2.1
  have hno0_raw1 := (gain_step_raw_perm hx1 hL1 hL2).2.2
  have hlen_res1_raw : (addDigits es es.reverse 0).1.length = es.length := addDigits_length _ _ 0 (by simp)
  obtain ⟨res1, hres1_eq⟩ : ∃ r : List ℕ, r = (addDigits es es.reverse 0).1 := ⟨_, rfl⟩
  change ds'.Perm ((addDigits es es.reverse 0).1 ++ [1]) at hperm1
  change 0 ∉ (addDigits es es.reverse 0).1 at hno0_raw1
  rw [← hres1_eq] at hperm1 hno0_raw1 hlen_res1_raw
  have hlen_res1 : res1.length = es.length := hlen_res1_raw
  have hspec1_get : ∀ (i : ℕ) (hi : i < es.length),
      (10 ≤ es[i]'hi + es[es.length - 1 - i]'(by omega) + (if i = 0 then 0 else 1)) ∧
      res1[i]'(by omega) = es[i]'hi + es[es.length - 1 - i]'(by omega) + (if i = 0 then 0 else 1) - 10 := by
    intro i hi
    have h := hspec1.2 i hi
    rw [hrev_es i hi] at h
    exact ⟨h.1, by simpa [hres1_eq] using h.2⟩
  clear hspec1 hres1_eq
  change es.length - 2 * p ≤ es.countP (fun d => decide (d ≤ 3)) at hcnt_le3_es
  change 2 * p - 6 ≤ es.countP (fun d => decide (8 ≤ d)) at hcnt_ge8_es
  have hes_bot_le3 : ∀ (j : ℕ) (hj : j < es.length), 2 * p ≤ j → es[j]'hj ≤ 3 := by
    intro j hj hge
    by_contra hgt3
    have hgt_cnt : j + 1 ≤ es.countP (fun d => decide (4 ≤ d)) :=
      list_countP_ge_of_slice es (fun d => decide (4 ≤ d)) 0 (j + 1) (by omega) (by omega)
        (fun i hi _ hilt => by have := hge_es i j hi hj (by omega); simp only [decide_eq_true_eq]; omega)
    have htot : es.length = es.countP (fun d => decide (d ≤ 3)) + es.countP (fun d => decide (4 ≤ d)) := list_length_eq_countP_le_add_ge es 3 4 rfl; omega
  have hes_top_ge8 : ∀ (j : ℕ) (hj : j < es.length), j < 2 * p - 6 → 8 ≤ es[j]'hj := by
    intro j hj hlt
    by_contra hlt8
    have hle_cnt : es.length - j ≤ es.countP (fun d => decide (d ≤ 7)) :=
      list_countP_ge_of_slice es (fun d => decide (d ≤ 7)) j es.length (by omega) (by omega)
        (fun i hi hge _ => by have := hge_es j i hj hi hge; simp only [decide_eq_true_eq]; omega)
    have htot : es.length = es.countP (fun d => decide (d ≤ 7)) + es.countP (fun d => decide (8 ≤ d)) := list_length_eq_countP_le_add_ge es 7 8 rfl; omega
  have h4p_ge_L : es.length ≤ 4 * p := by
    by_contra hlt
    set m := es.length / 2
    have hm_lt : m < es.length := by omega
    have hsp := (hspec1_get m hm_lt).1
    rw [if_neg (by omega)] at hsp
    have ha := hes_bot_le3 m hm_lt (by omega)
    have hb := hes_bot_le3 (es.length - 1 - m) (by omega) (by omega)
    omega
  have hres1_le2 : ∀ (j : ℕ) (hj : j < res1.length), (j < es.length - 2 * p ∨ 2 * p ≤ j) → res1[j]'hj ≤ 2 := by
    intro j hj hcase
    have hjl : j < es.length := hlen_res1 ▸ hj
    have hsp := (hspec1_get j hjl).2
    have hd_mem : res1[j]'hj ∈ ds' := hperm1.mem_iff.mpr (List.mem_append_left _ (List.getElem_mem hj))
    have hne3 : res1[j]'hj ≠ 3 := fun h => hno3' (h ▸ hd_mem)
    rcases hcase with hlt | hge
    · have ha := hlt10_es _ (List.getElem_mem hjl)
      have hb := hes_bot_le3 (es.length - 1 - j) (by omega) (by omega)
      split_ifs at hsp <;> omega
    · have ha := hes_bot_le3 j hjl hge
      have hb := hlt10_es _ (List.getElem_mem (show es.length - 1 - j < es.length by omega))
      split_ifs at hsp <;> omega
  have h2_mem_ds' : 2 ∈ ds' := by
    have hlast_lt : es.length - 1 < res1.length := by omega
    have hle2 := hres1_le2 (es.length - 1) hlast_lt (Or.inr (by omega))
    have hsp0 := hspec1_get 0 (by omega)
    have heq0 : es[es.length - 1 - 0]'(by omega) = es[es.length - 1]'(by omega) := by congr 1
    rw [heq0, if_pos rfl, add_zero] at hsp0
    have hne0 : res1[0]'(by omega) ≠ 0 := fun h => hno0_raw1 (h ▸ List.getElem_mem _)
    have hsum0_ge11 : 11 ≤ es[0]'(by omega) + es[es.length - 1]'(by omega) := by omega
    have hspL : res1[es.length - 1]'hlast_lt = es[es.length - 1]'(by omega) + es[0]'(by omega) + 1 - 10 := by
      have h := (hspec1_get (es.length - 1) (by omega)).2
      rw [if_neg (by omega)] at h
      have heqL : es[es.length - 1 - (es.length - 1)]'(by omega) = es[0]'(by omega) := by congr 1; omega
      rw [heqL] at h; exact h
    have hval2 : res1[es.length - 1]'hlast_lt = 2 := by omega
    rw [← hval2]
    exact hperm1.mem_iff.mpr (List.mem_append_left _ (List.getElem_mem hlast_lt))
  have hcnt_le2_ds' : 2 * (es.length - 2 * p) + 1 ≤ ds'.countP (fun d => decide (d ≤ 2)) := by
    rw [hperm1.countP_eq, List.countP_append]
    have h1_c : ([1] : List ℕ).countP (fun d => decide (d ≤ 2)) = 1 := by simp
    rw [h1_c]
    have hpref := list_countP_ge_of_slice (res1.take (es.length - 2 * p)) (fun d => decide (d ≤ 2))
      0 (es.length - 2 * p) (by omega) (by simp; omega)
      (fun j hj _ hlt => by rw [List.getElem_take]; simp only [decide_eq_true_eq]; exact hres1_le2 j (by omega) (Or.inl hlt))
    have htail := list_countP_ge_of_slice (res1.drop (2 * p)) (fun d => decide (d ≤ 2))
      0 (es.length - 2 * p) (by omega) (by simp; omega)
      (fun r hr _ hlt => by rw [List.getElem_drop]; simp only [decide_eq_true_eq]; exact hres1_le2 (2 * p + r) (by omega) (Or.inr (by omega)))
    have hsp1 : res1 = res1.take (es.length - 2 * p) ++ res1.drop (es.length - 2 * p) :=
      (List.take_append_drop _ _).symm
    have hsp2 : res1.drop (es.length - 2 * p) =
        (res1.drop (es.length - 2 * p)).take (4 * p - es.length) ++ res1.drop (2 * p) := by
      have := (List.take_append_drop (4 * p - es.length) (res1.drop (es.length - 2 * p))).symm
      rw [List.drop_drop] at this
      have heq : (es.length - 2 * p) + (4 * p - es.length) = 2 * p := by omega
      rw [heq] at this; exact this
    conv_rhs => rw [hsp1, List.countP_append, hsp2, List.countP_append]
    omega
  have hp'_ge : 2 * (es.length - 2 * p) + 1 ≤ p' := by
    have hge5_cnt : ds'.length - p' ≤ ds'.countP (fun d => decide (5 ≤ d)) :=
      list_countP_ge_of_slice ds' (fun d => decide (5 ≤ d)) 0 (ds'.length - p') (by omega) (by omega)
        (fun j hj _ hlt => by
          have := le_trans (hL1p'_ge5 (by omega)) (hge_ds' j (ds'.length - 1 - p') hj (by omega) (by omega))
          simp only [decide_eq_true_eq]; omega)
    have htot : ds'.length = ds'.countP (fun d => decide (d ≤ 2)) + ds'.countP (fun d => decide (3 ≤ d)) := list_length_eq_countP_le_add_ge ds' 2 3 rfl
    have hsub : ds'.countP (fun d => decide (5 ≤ d)) ≤ ds'.countP (fun d => decide (3 ≤ d)) := by
      apply List.countP_mono_left; intro d _ hd; simp at hd ⊢; omega
    omega
  have hcnt_ge7_ds' : 4 * p - es.length - 12 ≤ ds'.countP (fun d => decide (7 ≤ d)) := by
    by_cases hbig : 4 * p - es.length ≤ 12
    · omega
    · rw [hperm1.countP_eq, List.countP_append]
      have hmid := list_countP_ge_of_slice res1 (fun d => decide (7 ≤ d))
        (es.length - 2 * p + 6) (2 * p - 6) (by omega) (by omega)
        (fun j hj h1 h2 => by
          have hjl : j < es.length := hlen_res1 ▸ hj
          have hsp : res1[j]'hj = es[j]'hjl + es[es.length - 1 - j]'(by omega) + 1 - 10 := by
            have h := (hspec1_get j hjl).2; rw [if_neg (by omega)] at h; exact h
          have ha := hes_top_ge8 j hjl h2
          have hb := hes_top_ge8 (es.length - 1 - j) (by omega) (by omega)
          simp only [decide_eq_true_eq]; change 7 ≤ res1[j]'hj; omega)
      exact le_trans (by omega) (le_trans hmid (Nat.le_add_right _ _))
  refine ⟨h2_mem_ds', by omega, ?_, by omega⟩
  change 4 * p - L x - 12 ≤ ds'.countP (fun d => decide (7 ≤ d))
  rw [← hlen_es]; exact hcnt_ge7_ds'

set_option maxHeartbeats 600000 in
/-- Part 2 of Case B of `no_flat_nonunif_after_F_of_c1_le_3`: derives `False` from
the `es` digit-count bounds via majority-9s on `es'`. -/
lemma flat_nonunif_c1_le_3_caseB_contra {x : ℕ}
    (hx1 : RatsNormal (rats x)) (hx2 : RatsNormal (rats (rats x)))
    (hx3 : RatsNormal (rats (rats (rats x))))
    (hL : 241 ≤ L x)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hL3 : L (rats (rats (rats x))) = L x + 1) (hL4 : L (rats (rats (rats (rats x)))) = L x + 2)
    (hno9'' : 9 ∉ Nat.digits 10 (rats (rats (rats (rats x)))))
    (hgain_u : S (rats (rats x)) + 9 * L x = 2 * S (rats x))
    (hc1' : (Nat.digits 10 (rats (rats x))).count 1 ≤ 3)
    (p : ℕ) (hp1 : 1 ≤ p) (hp2 : 2 * p + 1 ≤ L x)
    (hcnt_le3_es : (Nat.digits 10 (rats x)).length - 2 * p ≤ (Nat.digits 10 (rats x)).countP (fun d => decide (d ≤ 3)))
    (hcnt_ge8_es : 2 * p - 6 ≤ (Nat.digits 10 (rats x)).countP (fun d => decide (8 ≤ d)))
    (p' : ℕ) (hp'1 : 1 ≤ p') (hp'2 : 2 * p' + 1 ≤ L (rats (rats x)))
    (hcc_ds' : carryCount (Nat.digits 10 (rats (rats x))) (Nat.digits 10 (rats (rats x))).reverse 0 = L (rats (rats x)) - 2 * p')
    (hno3' : 3 ∉ Nat.digits 10 (rats (rats x)))
    (hL1p'_ge5 : ∀ hL1p : (Nat.digits 10 (rats (rats x))).length - 1 - p' < (Nat.digits 10 (rats (rats x))).length,
      5 ≤ (Nat.digits 10 (rats (rats x)))[(Nat.digits 10 (rats (rats x))).length - 1 - p']'hL1p) :
    False := by
  have ⟨h2_mem_ds', hp'_ge, hcnt_ge7_ds', h4p_ge_3L⟩ :=
    flat_nonunif_c1_le_3_caseB_ds'_bounds hx1 hx2 hL hL1 hL2 hgain_u p hp1 hp2 hcnt_le3_es hcnt_ge8_es p' hp'1 hp'2 hno3' hL1p'_ge5
  set ds' := Nat.digits 10 (rats (rats x))
  set es' := Nat.digits 10 (rats (rats (rats x)))
  have hlen_ds' : ds'.length = L x + 1 := hL2
  have hlen_es' : es'.length = L x + 1 := hL3
  change ds'.count 1 ≤ 3 at hc1'
  change 3 ∉ ds' at hno3'
  change 2 ∈ ds' at h2_mem_ds'
  change 4 * p - L x - 12 ≤ ds'.countP (fun d => decide (7 ≤ d)) at hcnt_ge7_ds'
  change ∀ hL1p : ds'.length - 1 - p' < ds'.length, 5 ≤ ds'[ds'.length - 1 - p']'hL1p at hL1p'_ge5
  have hge_ds' : ∀ i j (hi : i < ds'.length) (hj : j < ds'.length), i ≤ j → ds'[j]'hj ≤ ds'[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx2.2.1 i j hi hj hlt
  have hspec2 := flat_nonunif_addDigits_spec hx2 (by rw [hL2, hL3]) (by rw [hL2, hL4]) p' hp'1 hp'2 hcc_ds' hL1p'_ge5
  obtain ⟨res2, hres2_eq⟩ : ∃ r : List ℕ, r = (addDigits ds' ds'.reverse 0).1 := ⟨_, rfl⟩
  have hlen_res2 : res2.length = ds'.length := hres2_eq ▸ hspec2.2.1
  have hperm2 : es'.Perm res2 := hres2_eq ▸ hspec2.1
  have hspec2_lp : ds'[p' - 1]'(by omega) + ds'[ds'.length - p']'(by omega) ≤ 8 :=
    (hspec2.2.2.2.2.1 (show p' - 1 < ds'.length by omega) (show ds'.length - p' < ds'.length by omega)).1
  have hspec2_pref : ∀ (j : ℕ) (hj : j < ds'.length), j < p' →
      ds'[j]'hj + ds'[ds'.length - 1 - j]'(by omega) ≤ 9 ∧
      res2[j]'(by omega) = ds'[j]'hj + ds'[ds'.length - 1 - j]'(by omega) := by
    intro j hj hlt
    have h := hspec2.2.2.1 j hj hlt
    exact ⟨h.1, by simpa [hres2_eq] using h.2⟩
  have hspec2_tail : ∀ (j : ℕ) (hj : j < ds'.length), ds'.length - p' < j →
      ds'[j]'hj + ds'[ds'.length - 1 - j]'(by omega) ≤ 9 ∧
      res2[j]'(by omega) = ds'[j]'hj + ds'[ds'.length - 1 - j]'(by omega) := by
    intro j hj hgt
    have h := hspec2.2.2.2.2.2 j hj hgt
    exact ⟨h.1, by simpa [hres2_eq] using h.2⟩
  clear hspec2 hres2_eq
  have hLp'_eq2 : ds'[ds'.length - p']'(by omega) = 2 := by
    have hdp1'_ge5 : 5 ≤ ds'[p' - 1]'(by omega) :=
      le_trans (hL1p'_ge5 (by omega)) (hge_ds' (p' - 1) (ds'.length - 1 - p') (by omega) (by omega) (by omega))
    have hLp'_le3 : ds'[ds'.length - p']'(by omega) ≤ 3 := by omega
    have hLp'_ne3 : ds'[ds'.length - p']'(by omega) ≠ 3 := fun h => hno3' (h ▸ List.getElem_mem _)
    obtain ⟨i2, hi2, hget2⟩ := List.getElem_of_mem h2_mem_ds'
    have hi2_ge : ds'.length - p' ≤ i2 := by
      by_contra hlt
      have := le_trans (hL1p'_ge5 (by omega)) (hge_ds' i2 (ds'.length - 1 - p') hi2 (by omega) (by omega))
      omega
    have hge2 := hge_ds' (ds'.length - p') i2 (by omega) hi2 hi2_ge
    omega
  have hdp1'_le6 : ds'[p' - 1]'(by omega) ≤ 6 := by omega
  set c78 := ds'.countP (fun d => decide (7 ≤ d))
  have hc78_le : c78 ≤ p' - 1 := by
    have hle6_cnt : ds'.length - (p' - 1) ≤ ds'.countP (fun d => decide (d ≤ 6)) :=
      list_countP_ge_of_slice ds' (fun d => decide (d ≤ 6)) (p' - 1) ds'.length (by omega) (by omega)
        (fun j hj hge _ => by have := hge_ds' (p' - 1) j (by omega) hj hge; simp only [decide_eq_true_eq]; omega)
    have htot : ds'.length = ds'.countP (fun d => decide (d ≤ 6)) + c78 := list_length_eq_countP_le_add_ge ds' 6 7 rfl; omega
  have hds'_top_ge7 : ∀ (j : ℕ) (hj : j < ds'.length), j < c78 → 7 ≤ ds'[j]'hj := by
    intro j hj hlt
    by_contra hlt7
    have hle6_cnt : ds'.length - j ≤ ds'.countP (fun d => decide (d ≤ 6)) :=
      list_countP_ge_of_slice ds' (fun d => decide (d ≤ 6)) j ds'.length (by omega) (by omega)
        (fun i hi hge _ => by have := hge_ds' j i hj hi hge; simp only [decide_eq_true_eq]; omega)
    have htot : ds'.length = ds'.countP (fun d => decide (d ≤ 6)) + c78 := list_length_eq_countP_le_add_ge ds' 6 7 rfl; omega
  set c1' := ds'.count 1
  have hc78_big : ds'.length / 2 - 12 ≤ c78 := by omega
  have hc9_res2 : 2 * (c78 - c1') ≤ res2.count 9 := by
    have hpref9 := list_countP_ge_of_slice (res2.take p') (fun d => decide (d = 9)) c1' c78
      (by omega) (by simp [hlen_res2]; omega)
      (fun j hj h1 h2 => by
        rw [List.getElem_take]
        have hsp := hspec2_pref j (by omega) (by omega)
        have ha := hds'_top_ge7 j (by omega) h2
        have hb : 2 ≤ ds'[ds'.length - 1 - j]'(by omega) :=
          descending_ge2_of_count_one hx2.2.1 hx2.2.2 (ds'.length - 1 - j) (by change ds'.length - 1 - j < ds'.length - c1'; omega)
        simp only [decide_eq_true_eq]; omega)
    have htail9 := list_countP_ge_of_slice (res2.drop (ds'.length - p')) (fun d => decide (d = 9))
      (p' - c78) (p' - c1') (by omega) (by simp [hlen_res2]; omega)
      (fun r hr h1 h2 => by
        rw [List.getElem_drop]
        have hr_pos : 0 < r := by omega
        have hsp := hspec2_tail (ds'.length - p' + r) (by omega) (by omega)
        have ha : 2 ≤ ds'[ds'.length - p' + r]'(by omega) :=
          descending_ge2_of_count_one hx2.2.1 hx2.2.2 (ds'.length - p' + r) (by change ds'.length - p' + r < ds'.length - c1'; omega)
        have hb := hds'_top_ge7 (ds'.length - 1 - (ds'.length - p' + r)) (by omega) (by omega)
        simp only [decide_eq_true_eq]; omega)
    have hsp1 : res2 = res2.take p' ++ res2.drop p' := (List.take_append_drop p' res2).symm
    have hsp2 : res2.drop p' = (res2.drop p').take (ds'.length - 2 * p') ++ res2.drop (ds'.length - p') := by
      have := (List.take_append_drop (ds'.length - 2 * p') (res2.drop p')).symm
      rw [List.drop_drop] at this
      have heq : p' + (ds'.length - 2 * p') = ds'.length - p' := by omega
      rw [heq] at this; exact this
    have hbeq : res2.count 9 = res2.countP (fun d => decide (d = 9)) := by rw [List.count_eq_countP]; exact List.countP_congr (fun d _ => by simp [beq_iff_eq])
    rw [hbeq]
    conv_rhs => rw [hsp1, List.countP_append, hsp2, List.countP_append]
    omega
  have hmaj9 : L (rats (rats x)) < 2 * es'.count 9 := by
    rw [hperm2.count_eq]; omega
  have hge2_es' : ∀ d ∈ es', 2 ≤ d := by
    intro d hd
    have hpos := hx3.2.2 d hd
    have ⟨hc0', _, hno1'⟩ := aligned_flat_no_zero_no_one hx2 (by rw [hL2, hL3]) (by rw [hL2, hL4])
    have hdig_raw' := (raw_digits_eq_addDigits hx2).1
    have hraw_len' : L (rats (rats x) + Nat.ofDigits 10 ds'.reverse) = L (rats (rats x)) := by
      unfold L; rw [hdig_raw', hc0', if_pos rfl]; exact addDigits_length _ _ 0 (by simp)
    have hp' := (@rats_digits_spec (rats (rats x))).2.2.2.1 (by change L (rats (rats (rats x))) = L (rats (rats x) + Nat.ofDigits 10 ds'.reverse); rw [hraw_len', hL2, hL3])
    have hne1 : d ≠ 1 := fun h1 => by
      have hmem := hp'.mem_iff.mp (h1 ▸ hd)
      rw [hdig_raw', hc0', if_pos rfl] at hmem; exact hno1' hmem
    omega
  exact hno9'' (majority_nines_gain_has_nine hx3 (by omega) (by rw [hL2, hL3]) (by rw [hL2, hL4]) hge2_es' hmaj9)


set_option maxHeartbeats 600000 in
/-- Helper for Case A of `no_flat_nonunif_after_F_of_c1_le_3` (`p ≤ c₁(x) ≤ 3`). -/
lemma flat_nonunif_c1_le_3_caseA_contra {x : ℕ}
    (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hL : 241 ≤ L x) (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hno9 : 9 ∉ Nat.digits 10 x)
    (hc1 : (Nat.digits 10 x).count 1 ≤ 3)
    (hgain_u : S (rats (rats x)) + 9 * L x = 2 * S (rats x))
    (hc1' : (Nat.digits 10 (rats (rats x))).count 1 ≤ 3)
    (p : ℕ) (hp1 : 1 ≤ p) (hp2 : 2 * p + 1 ≤ L x)
    (hcc_ds : carryCount (Nat.digits 10 x) (Nat.digits 10 x).reverse 0 = L x - 2 * p)
    (hno6_es : 6 ∉ Nat.digits 10 (rats x))
    (hL1p_ge5 : ∀ hL1p : (Nat.digits 10 x).length - 1 - p < (Nat.digits 10 x).length,
      5 ≤ (Nat.digits 10 x)[(Nat.digits 10 x).length - 1 - p]'hL1p)
    (hp_le : p ≤ (Nat.digits 10 x).count 1) :
    False := by
  set ds := Nat.digits 10 x
  set es := Nat.digits 10 (rats x)
  set ds' := Nat.digits 10 (rats (rats x))
  have hlen_ds : ds.length = L x := rfl
  have hlen_es : es.length = L x := hL1
  change ds.count 1 ≤ 3 at hc1
  change ds'.count 1 ≤ 3 at hc1'
  change p ≤ ds.count 1 at hp_le
  change 6 ∉ es at hno6_es
  change ∀ hL1p : ds.length - 1 - p < ds.length, 5 ≤ ds[ds.length - 1 - p]'hL1p at hL1p_ge5
  have hlt10_ds : ∀ d ∈ ds, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hlt10_es : ∀ d ∈ es, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hle8_ds : ∀ d ∈ ds, d ≤ 8 := fun d hd => by
    have := hlt10_ds d hd; have : d ≠ 9 := fun h => hno9 (h ▸ hd); omega
  have hge_ds : ∀ i j (hi : i < ds.length) (hj : j < ds.length), i ≤ j → ds[j]'hj ≤ ds[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx.2.1 i j hi hj hlt
  have hge_es : ∀ i j (hi : i < es.length) (hj : j < es.length), i ≤ j → es[j]'hj ≤ es[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx1.2.1 i j hi hj hlt
  have hrev_es : ∀ (j : ℕ) (hj : j < es.length), es.reverse[j]'(by simp; omega) = es[es.length - 1 - j]'(by omega) :=
    fun j hj => by rw [List.getElem_reverse]
  have hcnt_le5 : es.length - 2 * p ≤ es.countP (fun d => decide (d ≤ 5)) := by
    have hspec0 := flat_nonunif_addDigits_spec hx hL1 hL2 p hp1 hp2 hcc_ds hL1p_ge5
    set res0 := (addDigits ds ds.reverse 0).1
    have hperm0 : es.Perm res0 := hspec0.1
    have hlen_res0 : res0.length = ds.length := hspec0.2.1
    have hmid_le5 : ∀ (j : ℕ) (hj : j < res0.length), p ≤ j → j ≤ ds.length - 1 - p → res0[j]'hj ≤ 5 := by
      intro j hj hjp1 hjp2
      have hjl : j < ds.length := by omega
      have hsp : res0[j]'hj = ds[j]'hjl + ds[ds.length - 1 - j]'(by omega) + (if j = p then 0 else 1) - 10 :=
        (hspec0.2.2.2.1 j hjl hjp1 hjp2).2
      have ha := hle8_ds _ (List.getElem_mem hjl)
      have hb := hle8_ds _ (List.getElem_mem (show ds.length - 1 - j < ds.length by omega))
      have hne6 : res0[j]'hj ≠ 6 := fun h6 => hno6_es (hperm0.mem_iff.mpr (h6 ▸ List.getElem_mem hj))
      by_contra hgt5
      have h8a : ds[j]'hjl = 8 := by split_ifs at hsp <;> omega
      have h8b : ds[ds.length - 1 - j]'(by omega) = 8 := by split_ifs at hsp <;> omega
      set m := max j (ds.length - 1 - j)
      have hm_lt : m < ds.length := by dsimp only [m]; omega
      have hm_ge : ds.length ≤ 2 * m + 1 := by dsimp only [m]; omega
      have hdm : ds[m]'hm_lt = 8 := by
        by_cases h : j ≤ ds.length - 1 - j
        · have : m = ds.length - 1 - j := Nat.max_eq_right h
          have heq : ds[m]'hm_lt = ds[ds.length - 1 - j]'(by omega) := by congr 1
          omega
        · have : m = j := Nat.max_eq_left (by omega)
          have heq : ds[m]'hm_lt = ds[j]'hjl := by congr 1
          omega
      have hc8_ge : m + 1 ≤ ds.count 8 := by
        have hcp := list_countP_ge_of_slice ds (fun d => decide (d = 8)) 0 (m + 1) (by omega) (by omega)
          (fun i hi _ hilt => by
            have h1 := hge_ds i m hi hm_lt (by omega)
            have h2 := hle8_ds _ (List.getElem_mem hi)
            simp only [decide_eq_true_eq]; omega)
        have hbeq : ds.count 8 = ds.countP (fun d => decide (d = 8)) := by
          rw [List.count_eq_countP]; exact List.countP_congr (fun d _ => by simp [beq_iff_eq])
        rw [hbeq]; omega
      exact no_aligned_of_majority_eights hx hL1 hL2 hno9 (by change ds.count 8 * 2 > L x; omega)
    rw [hperm0.countP_eq]
    have := list_countP_ge_of_slice res0 (fun d => decide (d ≤ 5)) p (ds.length - p) (by omega) (by omega)
      (fun j hj h1 h2 => by simp only [decide_eq_true_eq]; exact hmid_le5 j hj h1 (by omega))
    omega
  have hcnt_ge6 : es.countP (fun d => decide (6 ≤ d)) ≤ 6 := by
    have htot := list_length_eq_countP_le_add_ge es 5 6 rfl; omega
  have hes_le5 : ∀ (j : ℕ) (hj : j < es.length), 6 ≤ j → es[j]'hj ≤ 5 := by
    intro j hj hj6
    by_contra hgt5
    have hcp := list_countP_ge_of_slice es (fun d => decide (6 ≤ d)) 0 (j + 1) (by omega) (by omega)
      (fun i hi _ hilt => by have := hge_es i j hi hj (by omega); simp only [decide_eq_true_eq]; omega)
    omega
  have hcc_sum1 := (raw_digits_eq_addDigits hx1).2
  change S (rats (rats x)) + 9 * carryCount es es.reverse 0 = 2 * S (rats x) at hcc_sum1
  have hcc_full1 : carryCount es es.reverse 0 = es.length := by omega
  have hspec1 := addDigits_full_carryCount_spec es es.reverse 0 (by simp) hlt10_es
    (fun d hd => hlt10_es d (List.mem_reverse.mp hd)) (by omega) hcc_full1
  have hperm1 := (gain_step_raw_perm hx1 hL1 hL2).2.1
  have hno0_raw1 := (gain_step_raw_perm hx1 hL1 hL2).2.2
  have hlen_res1_raw : (addDigits es es.reverse 0).1.length = es.length := addDigits_length _ _ 0 (by simp)
  obtain ⟨res1, hres1_eq⟩ : ∃ r : List ℕ, r = (addDigits es es.reverse 0).1 := ⟨_, rfl⟩
  change ds'.Perm ((addDigits es es.reverse 0).1 ++ [1]) at hperm1
  change 0 ∉ (addDigits es es.reverse 0).1 at hno0_raw1
  rw [← hres1_eq] at hperm1 hno0_raw1 hlen_res1_raw
  have hlen_res1 : res1.length = es.length := hlen_res1_raw
  have hspec1_get : ∀ (i : ℕ) (hi : i < es.length),
      (10 ≤ es[i]'hi + es[es.length - 1 - i]'(by omega) + (if i = 0 then 0 else 1)) ∧
      res1[i]'(by omega) = es[i]'hi + es[es.length - 1 - i]'(by omega) + (if i = 0 then 0 else 1) - 10 := by
    intro i hi
    have h := hspec1.2 i hi
    rw [hrev_es i hi] at h
    exact ⟨h.1, by simpa [hres1_eq] using h.2⟩
  clear hspec1 hres1_eq
  have hc1_raw : es.length - 12 ≤ res1.count 1 := by
    have hcp := list_countP_ge_of_slice res1 (fun d => decide (d = 1)) 6 (es.length - 6) (by omega) (by omega)
      (fun j hj h1 h2 => by
        have hjl : j < es.length := hlen_res1 ▸ hj
        have hsp := hspec1_get j hjl
        rw [if_neg (by omega)] at hsp
        have hne0 : res1[j]'hj ≠ 0 := fun h0 => hno0_raw1 (h0 ▸ List.getElem_mem hj)
        have ha := hes_le5 j hjl h1
        have hb := hes_le5 (es.length - 1 - j) (by omega) (by omega)
        simp only [decide_eq_true_eq]; change res1[j]'hj = 1; omega)
    have hbeq : res1.count 1 = res1.countP (fun d => decide (d = 1)) := by
      rw [List.count_eq_countP]; exact List.countP_congr (fun d _ => by simp [beq_iff_eq])
    rw [hbeq]; omega
  have hc1_ds' : es.length - 11 ≤ ds'.count 1 := by
    have h := hperm1.count_eq (a := 1)
    rw [List.count_append] at h
    have h1 : ([1] : List ℕ).count 1 = 1 := by simp
    rw [h1] at h
    change ds'.count 1 = res1.count 1 + 1 at h
    omega
  omega

/-- No `F(c₁ ≤ 3) → (F or B)` transition can end with `9 ∉ x''` when `241 ≤ L x`. -/
theorem no_flat_nonunif_after_F_of_c1_le_3 {x : ℕ}
    (hx : RatsNormal x) (hx1 : RatsNormal (rats x)) (hx2 : RatsNormal (rats (rats x)))
    (hx3 : RatsNormal (rats (rats (rats x))))
    (hL : 241 ≤ L x)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hL3 : L (rats (rats (rats x))) = L x + 1) (hL4 : L (rats (rats (rats (rats x)))) = L x + 2)
    (hno9 : 9 ∉ Nat.digits 10 x)
    (hno9' : 9 ∉ Nat.digits 10 (rats (rats x)))
    (hno9'' : 9 ∉ Nat.digits 10 (rats (rats (rats (rats x)))))
    (hc1 : (Nat.digits 10 x).count 1 ≤ 3)
    (hflat_nu : S (rats x) ≠ 2 * S x)
    (hgain_u : S (rats (rats x)) + 9 * L x = 2 * S (rats x))
    (hflat_nu' : S (rats (rats (rats x))) ≠ 2 * S (rats (rats x))) :
    False := by
  have hc1' := flat_nonunif_to_flat_nonunif_c1_le_3 hx hx1 hx2 hL1 hL2 hL3 hL4 hno9' hflat_nu hgain_u hflat_nu'
  obtain ⟨p, hp1, hp2, hcc_ds, hno3_ds, _, hno6_es, _, _, _, hno7_of_5, _, hL1p_ge5⟩ :=
    flat_nonunif_exact_structure hx hL1 hL2 hflat_nu
  obtain ⟨p', hp'1, hp'2, hcc_ds', hno3', _, _, _, _, _, _, _, hL1p'_ge5⟩ :=
    flat_nonunif_exact_structure hx2 (by rw [hL2, hL3]) (by rw [hL2, hL4]) hflat_nu'
  by_cases hp_le : p ≤ (Nat.digits 10 x).count 1
  · exact flat_nonunif_c1_le_3_caseA_contra hx hx1 hL hL1 hL2 hno9 hc1 hgain_u hc1'
      p hp1 hp2 hcc_ds hno6_es hL1p_ge5 hp_le
  · push Not at hp_le
    have ⟨hcnt_le3_es, hcnt_ge8_es⟩ :=
      flat_nonunif_c1_le_3_es_counts hx hL1 hL2 hc1 hflat_nu p hp1 hp2 hcc_ds hno3_ds hno6_es hno7_of_5 hL1p_ge5 hp_le
    exact flat_nonunif_c1_le_3_caseB_contra hx1 hx2 hx3 hL hL1 hL2 hL3 hL4 hno9'' hgain_u hc1'
      p hp1 hp2 hcnt_le3_es hcnt_ge8_es p' hp'1 hp'2 hcc_ds' hno3' hL1p'_ge5
/-- **6-line structural miracle**: on ANY aligned gain-uniform step `x → rats x → rats (rats x)`
(whether `x` is `U` or `F`), if `8 ∈ rats (rats x)`, then `(rats (rats x)).count 1 ≤ 2`.
Proof: `8 ∈ x'` forces some index `i` with `es[i] = 9` and `es[L-1-i] ≥ 8`; then for every `j ≥ 1`,
either `j < i` or `L-1-j < i` (pairing `9` with `≥ 2`, sum `≥ 11`) or `i ≤ j ≤ L-1-i`
(pairing `≥ 8` with `≥ 8`, sum `≥ 16`), so no `j ≥ 1` outputs `1`. -/
lemma gain_uniform_has_eight_c1_le_2 {x : ℕ}
    (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hgain_u : S (rats (rats x)) + 9 * L x = 2 * S (rats x))
    (h8 : 8 ∈ Nat.digits 10 (rats (rats x))) :
    (Nat.digits 10 (rats (rats x))).count 1 ≤ 2 := by
  set es := Nat.digits 10 (rats x)
  set ds' := Nat.digits 10 (rats (rats x))
  have hlen_es : es.length = L x := hL1
  have hge_es : ∀ i j (hi : i < es.length) (hj : j < es.length), i ≤ j → es[j]'hj ≤ es[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx1.2.1 i j hi hj hlt
  have hlt10_es : ∀ d ∈ es, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hge2_es : ∀ d ∈ es, 2 ≤ d := by
    intro d hd
    have hpos := hx1.2.2 d hd
    have ⟨hc0, _, hno1⟩ := aligned_flat_no_zero_no_one hx hL1 hL2
    have hdig_raw := (raw_digits_eq_addDigits hx).1
    have hraw_len : L (x + Nat.ofDigits 10 (Nat.digits 10 x).reverse) = L x := by
      unfold L; rw [hdig_raw, hc0, if_pos rfl]; exact addDigits_length _ _ 0 (by simp)
    have hp := (@rats_digits_spec x).2.2.2.1 (by rw [hL1, hraw_len])
    have hne1 : d ≠ 1 := fun h1 => by
      have hmem := hp.mem_iff.mp (h1 ▸ hd)
      rw [hdig_raw, hc0, if_pos rfl] at hmem; exact hno1 hmem
    omega
  have hcc_sum : S (rats (rats x)) + 9 * carryCount es es.reverse 0 = 2 * S (rats x) :=
    (raw_digits_eq_addDigits hx1).2
  have hcc_full : carryCount es es.reverse 0 = es.length := by omega
  have hspec := addDigits_full_carryCount_spec es es.reverse 0 (by simp) hlt10_es
    (fun d hd => hlt10_es d (List.mem_reverse.mp hd)) (by omega) hcc_full
  have hperm := (gain_step_raw_perm hx1 hL1 hL2).2.1
  obtain ⟨res, hres_eq⟩ : ∃ r : List ℕ, r = (addDigits es es.reverse 0).1 := ⟨_, rfl⟩
  have hperm' : ds'.Perm (res ++ [1]) := hres_eq ▸ hperm
  have hlen_res : res.length = es.length := hres_eq ▸ addDigits_length _ _ 0 (by simp)
  have hspec_get : ∀ (j : ℕ) (hj : j < es.length),
      res[j]'(by omega) = es[j]'hj + es[es.length - 1 - j]'(by omega) + (if j = 0 then 0 else 1) - 10 := by
    intro j hj
    have h := (hspec.2 j hj).2
    rw [List.getElem_reverse] at h
    simpa [hres_eq] using h
  -- Extract j1 where res[j1] = 8, hence es[j1] + es[L - 1 - j1] ≥ 17
  have h8_res : 8 ∈ res := by
    have hm := hperm'.mem_iff.mp h8
    rcases List.mem_append.mp hm with h | h
    · exact h
    · simp at h
  obtain ⟨j1, hj1, hget8⟩ := List.getElem_of_mem h8_res
  have hj1_l : j1 < es.length := hlen_res ▸ hj1
  have hsp1 := hspec_get j1 hj1_l
  have hsum17 : 17 ≤ es[j1]'hj1_l + es[es.length - 1 - j1]'(by omega) := by rw [hget8] at hsp1; split_ifs at hsp1 <;> omega
  set i0 := min j1 (es.length - 1 - j1)
  have hi0_lt : i0 < es.length := by omega
  have hmi0_lt : es.length - 1 - i0 < es.length := by omega
  have hesi0_9 : es[i0]'hi0_lt = 9 := by
    have hle1 : es[j1]'hj1_l ≤ es[i0]'hi0_lt := hge_es i0 j1 hi0_lt hj1_l (min_le_left _ _)
    have hle2 : es[es.length - 1 - j1]'(by omega) ≤ es[i0]'hi0_lt := hge_es i0 (es.length - 1 - j1) hi0_lt (by omega) (min_le_right _ _)
    have hlt := hlt10_es _ (List.getElem_mem hi0_lt)
    omega
  have hesmi0_8 : 8 ≤ es[es.length - 1 - i0]'hmi0_lt := by
    have hlt1 := hlt10_es _ (List.getElem_mem hj1_l)
    have hlt2 := hlt10_es _ (List.getElem_mem (show es.length - 1 - j1 < es.length by omega))
    have hcase : es.length - 1 - i0 = j1 ∨ es.length - 1 - i0 = es.length - 1 - j1 := by omega
    rcases hcase with h | h
    · have : es[es.length - 1 - i0]'hmi0_lt = es[j1]'hj1_l := by congr 1
      omega
    · have : es[es.length - 1 - i0]'hmi0_lt = es[es.length - 1 - j1]'(by omega) := by congr 1
      omega
  -- No j ≥ 1 outputs 1 in res
  have hdrop_no1 : 1 ∉ res.drop 1 := by
    intro h1
    obtain ⟨r, hr, hget1⟩ := List.getElem_of_mem h1
    rw [List.getElem_drop] at hget1
    have hrl : 1 + r < es.length := by simp at hr; omega
    have hsp := hspec_get (1 + r) hrl
    rw [if_neg (by omega)] at hsp
    have ha_ge2 := hge2_es _ (List.getElem_mem hrl)
    have hb_ge2 := hge2_es _ (List.getElem_mem (show es.length - 1 - (1 + r) < es.length by omega))
    by_cases hlt_i : 1 + r < i0
    · have := hge_es (1 + r) i0 hrl hi0_lt (by omega)
      omega
    · by_cases hgt_mi : es.length - 1 - i0 < 1 + r
      · have := hge_es (es.length - 1 - (1 + r)) i0 (by omega) hi0_lt (by omega)
        omega
      · have h1a := hge_es (1 + r) (es.length - 1 - i0) hrl hmi0_lt (by omega)
        have h1b := hge_es (es.length - 1 - (1 + r)) (es.length - 1 - i0) (by omega) hmi0_lt (by omega)
        omega
  have hres_c1 : res.count 1 ≤ 1 := by
    have hsp : res = res.take 1 ++ res.drop 1 := (List.take_append_drop 1 res).symm
    conv_lhs => rw [hsp, List.count_append]
    rw [List.count_eq_zero.mpr hdrop_no1]
    have hle := List.count_le_length (a := 1) (l := res.take 1)
    simp at hle; omega
  have hc_eq := hperm'.count_eq (a := 1)
  rw [List.count_append] at hc_eq
  have h1c : ([1] : List ℕ).count 1 = 1 := by simp
  rw [h1c] at hc_eq
  change ds'.count 1 ≤ 2
  omega

/-- After ANY aligned gain-uniform step (`U` or `F`), the successor `x' = rats (rats x)`
cannot be a majority-one `U` step (when `5 ≤ L x`): a majority-one `U` step has `2 ∈ rats x'`,
which on gain-uniform `rats x' → x''` forces `9 ∈ rats x'`, hence `8 ∈ x'`, contradicting
`c₁(x') ≤ 2` from `gain_uniform_has_eight_c1_le_2`. -/
theorem no_U_maj_after_gain_uniform {x : ℕ}
    (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hx2 : RatsNormal (rats (rats x))) (hx3 : RatsNormal (rats (rats (rats x))))
    (hL : 5 ≤ L x)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hL3 : L (rats (rats (rats x))) = L x + 1) (hL4 : L (rats (rats (rats (rats x)))) = L x + 2)
    (hgain_u : S (rats (rats x)) + 9 * L x = 2 * S (rats x))
    (hu' : IsUniformAligned (rats (rats x))) :
    2 * (Nat.digits 10 (rats (rats x))).count 1 ≤ L (rats (rats x)) := by
  by_contra hmaj
  push Not at hmaj
  have hmaj' := flat_uniform_majority_intermediate hx2 (by rw [hL2, hL3]) (by rw [hL2, hL4]) hu'.1 hmaj
  have h2_mem : 2 ∈ Nat.digits 10 (rats (rats (rats x))) := List.count_pos_iff.mp (by omega)
  set es' := Nat.digits 10 (rats (rats (rats x)))
  have hlen_es' : es'.length = L x + 1 := hL3
  have hlt10_es' : ∀ d ∈ es', d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hcc_sum' : S (rats (rats (rats (rats x)))) + 9 * carryCount es' es'.reverse 0 = 2 * S (rats (rats (rats x))) :=
    (raw_digits_eq_addDigits hx3).2
  have hgain_u' : S (rats (rats (rats (rats x)))) + 9 * L (rats (rats x)) = 2 * S (rats (rats (rats x))) := hu'.2
  have hcc_full' : carryCount es' es'.reverse 0 = es'.length := by omega
  have hspec' := addDigits_full_carryCount_spec es' es'.reverse 0 (by simp) hlt10_es'
    (fun d hd => hlt10_es' d (List.mem_reverse.mp hd)) (by omega) hcc_full'
  have hno0' := (gain_step_raw_perm hx3 (by rw [hL2, hL3]) (by rw [hL2, hL4])).2.2
  have hge2_es' : ∀ d ∈ es', 2 ≤ d := by
    intro d hd
    have hpos := hx3.2.2 d hd
    have ⟨hc0, _, hno1⟩ := aligned_flat_no_zero_no_one hx2 (by rw [hL2, hL3]) (by rw [hL2, hL4])
    have hdig_raw := (raw_digits_eq_addDigits hx2).1
    have hraw_len : L (rats (rats x) + Nat.ofDigits 10 (Nat.digits 10 (rats (rats x))).reverse) = L (rats (rats x)) := by
      unfold L; rw [hdig_raw, hc0, if_pos rfl]; exact addDigits_length _ _ 0 (by simp)
    have hp := (@rats_digits_spec (rats (rats x))).2.2.2.1 (by rw [hL3, hraw_len, hL2])
    have hne1 : d ≠ 1 := fun h1 => by
      have hmem := hp.mem_iff.mp (h1 ▸ hd)
      rw [hdig_raw, hc0, if_pos rfl] at hmem; exact hno1 hmem
    omega
  -- Since 2 ∈ es' and es' is descending with all digits ≥ 2, es'[L' - 1] = 2
  have hlast2 : es'[es'.length - 1]'(by omega) = 2 := by
    obtain ⟨i2, hi2, hget2⟩ := List.getElem_of_mem h2_mem
    change i2 < es'.length at hi2; change es'[i2]'hi2 = 2 at hget2
    have hge := hge2_es' _ (List.getElem_mem (show es'.length - 1 < es'.length by omega))
    have hle : es'[es'.length - 1]'(by omega) ≤ es'[i2]'hi2 := by
      rcases eq_or_lt_of_le (show i2 ≤ es'.length - 1 by omega) with h | h
      · subst h; exact le_rfl
      · exact List.pairwise_iff_getElem.mp hx3.2.1 i2 (es'.length - 1) hi2 (show es'.length - 1 < es'.length by omega) h
    omega
  -- At j = 0: es'[0] + 2 ≥ 10 and ≠ 10 (since 0 ∉ raw), so es'[0] = 9!
  have hsp0 := hspec'.2 0 (by omega)
  rw [List.getElem_reverse] at hsp0
  simp only [Nat.sub_zero, ↓reduceIte, add_zero] at hsp0
  have hne0 : (addDigits es' es'.reverse 0).1[0]'(by rw [addDigits_length _ _ 0 (by simp)]; omega) ≠ 0 := by
    intro h
    have hm := List.getElem_mem (l := (addDigits es' es'.reverse 0).1) (n := 0) (by rw [addDigits_length _ _ 0 (by simp)]; omega)
    rw [h] at hm; exact hno0' hm
  have hlt0 := hlt10_es' _ (List.getElem_mem (show 0 < es'.length by omega))
  have hfirst9 : es'[0]'(by omega) = 9 := by omega
  have h9_mem : 9 ∈ es' := hfirst9 ▸ List.getElem_mem _
  have hc9_pos : 0 < es'.count 9 := List.count_pos_iff.mpr h9_mem
  have h8_cnt : es'.count 9 = 2 * (Nat.digits 10 (rats (rats x))).count 8 := hmaj'.2 8 (by omega)
  have h8_mem : 8 ∈ Nat.digits 10 (rats (rats x)) := List.count_pos_iff.mp (by omega)
  have hc1_le2 := gain_uniform_has_eight_c1_le_2 hx hx1 hL1 hL2 hgain_u h8_mem
  omega

lemma addDigits_head_eq (as bs : List ℕ) (c : ℕ) (ha : 0 < as.length) (hb : as.length = bs.length) :
    (addDigits as bs c).1[0]'(by rw [addDigits_length as bs c hb]; exact ha) =
      (as[0]'ha + bs[0]'(by omega) + c) % 10 := by
  cases as with
  | nil => simp at ha
  | cons a as =>
    cases bs with
    | nil => simp at hb
    | cons b bs => simp [addDigits]

set_option maxHeartbeats 400000 in
/-- After ANY aligned gain-uniform step (`U` or `F`), the successor `x' = rats (rats x)`
cannot be a majority-one `G` step (when `5 ≤ L x` and `9 ∉ x''`): `G` forces `8 ∈ x'`
(via `gain_nonunif_missing_6_7_and_max_ge_8` on `y'` + `flat_uniform_majority_intermediate`),
contradicting `c₁(x') ≤ 2`. -/
theorem no_G_maj_after_gain_uniform {x : ℕ}
    (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hx2 : RatsNormal (rats (rats x))) (hx3 : RatsNormal (rats (rats (rats x))))
    (hL : 5 ≤ L x)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hL3 : L (rats (rats (rats x))) = L x + 1) (hL4 : L (rats (rats (rats (rats x)))) = L x + 2)
    (hno9'' : 9 ∉ Nat.digits 10 (rats (rats (rats (rats x)))))
    (hgain_u : S (rats (rats x)) + 9 * L x = 2 * S (rats x))
    (hflat' : S (rats (rats (rats x))) = 2 * S (rats (rats x)))
    (hgain_nu' : S (rats (rats (rats (rats x)))) + 9 * L (rats (rats x)) ≠ 2 * S (rats (rats (rats x)))) :
    2 * (Nat.digits 10 (rats (rats x))).count 1 ≤ L (rats (rats x)) := by
  by_contra hmaj
  push Not at hmaj
  have hmaj' := flat_uniform_majority_intermediate hx2 (by rw [hL2, hL3]) (by rw [hL2, hL4]) hflat' hmaj
  have h2_mem : 2 ∈ Nat.digits 10 (rats (rats (rats x))) := List.count_pos_iff.mp (by omega)
  set es' := Nat.digits 10 (rats (rats (rats x)))
  have hlen_es' : es'.length = L x + 1 := hL3
  have hlt10_es' : ∀ d ∈ es', d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hge_es' : ∀ i j (hi : i < es'.length) (hj : j < es'.length), i ≤ j → es'[j]'hj ≤ es'[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx3.2.1 i j hi hj hlt
  -- Wait: on G_maj, es'[0] ≥ 8 (from gain_nonunif_missing_6_7_and_max_ge_8), and in fact es'[0] = 9 or 8 ∈ es'!
  -- Actually, if es'[0] = 9 then 8 ∈ x' (by hmaj'.2 8); what if es'[0] = 8? Then es'[q-1] + es'[L'-q] ≥ 11 forces es'[L'-q] ≥ 3,
  -- Wait: does 8 ∈ es' give 7 ∈ x' (not 8 ∈ x')? Let's check: on G_maj, es'[L'-1] = 2 and es'[0] + es'[L'-1] ≥ 11!
  have hge2_es' : ∀ d ∈ es', 2 ≤ d := by
    intro d hd
    have hpos := hx3.2.2 d hd
    have ⟨hc0, _, hno1⟩ := aligned_flat_no_zero_no_one hx2 (by rw [hL2, hL3]) (by rw [hL2, hL4])
    have hdig_raw := (raw_digits_eq_addDigits hx2).1
    have hraw_len : L (rats (rats x) + Nat.ofDigits 10 (Nat.digits 10 (rats (rats x))).reverse) = L (rats (rats x)) := by
      unfold L; rw [hdig_raw, hc0, if_pos rfl]; exact addDigits_length _ _ 0 (by simp)
    have hp := (@rats_digits_spec (rats (rats x))).2.2.2.1 (by rw [hL3, hraw_len, hL2])
    have hne1 : d ≠ 1 := fun h1 => by
      have hmem := hp.mem_iff.mp (h1 ▸ hd)
      rw [hdig_raw, hc0, if_pos rfl] at hmem; exact hno1 hmem
    omega
  have hlast2 : es'[es'.length - 1]'(by omega) = 2 := by
    obtain ⟨i2, hi2, hget2⟩ := List.getElem_of_mem h2_mem
    change i2 < es'.length at hi2; change es'[i2]'hi2 = 2 at hget2
    have hge := hge2_es' _ (List.getElem_mem (show es'.length - 1 < es'.length by omega))
    have hle := hge_es' i2 (es'.length - 1) hi2 (by omega) (by omega)
    omega
  -- At j = 0: carry-out is 1 (since q ≥ 1 and carryCount = 2q, actually es'[0] + es'[L'-1] ≥ 11 because 0 ∉ raw!)
  have h9_mem : 9 ∈ es' := by
    have hno0' := (gain_step_raw_perm hx3 (by rw [hL2, hL3]) (by rw [hL2, hL4])).2.2
    -- In addDigits es' es'.reverse 0, index 0 is (es'[0] + es'[L'-1]) % 10, and since q ≥ 1,
    -- wait: carry at index 0 is 1 (since es'[0] + es'[L'-1] ≥ 10), and ≠ 10 (else digit 0 ∈ raw)!
    have hsum0_ge10 : 10 ≤ es'[0]'(by omega) + es'[es'.length - 1]'(by omega) := by
      -- Since carryCount = 2*q > 0, if es'[0] + es'[L'-1] ≤ 9 then... actually use hsum_ge11?
      -- No: es'[0] ≥ es'[q-1] and es'[L'-1] ≤ es'[L'-q], so hsum_ge11 doesn't directly bound es'[0]+es'[L'-1]!
      -- Use gain_nonunif_missing_6_7_and_max_ge_8 or direct: index 0 has carry 1 because carryCount_split!
      by_contra hlt10
      -- If es'[0] + es'[L'-1] ≤ 9, then es'[0] ≤ 7, contradicting max(es') ≥ 8!
      have hmax8 := (gain_nonunif_missing_6_7_and_max_ge_8 hx2 hx3 (by rw [hL2, hL3]) (by rw [hL2, hL4]) hno9'' hgain_nu').2.2
      obtain ⟨d8, hd8_mem, hd8_ge⟩ := hmax8
      obtain ⟨i8, hi8, hget8⟩ := List.getElem_of_mem hd8_mem
      change i8 < es'.length at hi8; change es'[i8]'hi8 = d8 at hget8
      have := hge_es' 0 i8 (by omega) hi8 (by omega)
      omega
    have h0_eq : (addDigits es' es'.reverse 0).1[0]'(by rw [addDigits_length _ _ 0 (by simp)]; omega) =
        (es'[0]'(by omega) + es'[es'.length - 1]'(by omega)) % 10 := by
      have h := addDigits_head_eq es' es'.reverse 0 (by omega) (by simp)
      rw [List.getElem_reverse] at h
      simpa using h
    have hne0 : (addDigits es' es'.reverse 0).1[0]'(by rw [addDigits_length _ _ 0 (by simp)]; omega) ≠ 0 := by
      intro h
      have hm := List.getElem_mem (l := (addDigits es' es'.reverse 0).1) (n := 0) (by rw [addDigits_length _ _ 0 (by simp)]; omega)
      rw [h] at hm; exact hno0' hm
    have hlt0 := hlt10_es' _ (List.getElem_mem (show 0 < es'.length by omega))
    have hfirst9 : es'[0]'(by omega) = 9 := by omega
    exact hfirst9 ▸ List.getElem_mem _
  have hc9_pos : 0 < es'.count 9 := List.count_pos_iff.mpr h9_mem
  have h8_cnt : es'.count 9 = 2 * (Nat.digits 10 (rats (rats x))).count 8 := hmaj'.2 8 (by omega)
  have h8_mem : 8 ∈ Nat.digits 10 (rats (rats x)) := List.count_pos_iff.mp (by omega)
  have hc1_le2 := gain_uniform_has_eight_c1_le_2 hx hx1 hL1 hL2 hgain_u h8_mem
  omega

/-- **Theorem A key corollary (both `B₀ > 0` and `B₀ < 0`)**:
- On `U → U → (F or B)`, `c₁(x₂) ≤ 3` (via `no_U_maj_after_gain_uniform` + `U_nonmaj_to_flat_nonunif_c1_le_3`).
- On `U → G → *`, `c₁(x₂) ≤ 3` (via `no_G_maj_after_gain_uniform` + `G_c1_le_3_of_nonmajority_ones`). -/
theorem U_U_to_flat_nonunif_c1_le_3 {x : ℕ}
    (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hx2 : RatsNormal (rats (rats x))) (hx3 : RatsNormal (rats (rats (rats x))))
    (hx4 : RatsNormal (rats (rats (rats (rats x)))))
    (hL : 5 ≤ L x)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hL3 : L (rats (rats (rats x))) = L x + 1) (hL4 : L (rats (rats (rats (rats x)))) = L x + 2)
    (hL5 : L (rats (rats (rats (rats (rats x))))) = L x + 2)
    (hL6 : L (rats (rats (rats (rats (rats (rats x)))))) = L x + 3)
    (hu0 : IsUniformAligned x) (hu1 : IsUniformAligned (rats (rats x)))
    (hflat_nu2 : S (rats (rats (rats (rats (rats x))))) ≠ 2 * S (rats (rats (rats (rats x))))) :
    (Nat.digits 10 (rats (rats (rats (rats x))))).count 1 ≤ 3 := by
  have hnonmaj := no_U_maj_after_gain_uniform hx hx1 hx2 hx3 hL hL1 hL2 hL3 hL4 hu0.2 hu1
  exact U_nonmaj_to_flat_nonunif_c1_le_3 hx2 hx3 hx4 (by omega) (by omega) (by omega) (by omega)
    hu1.1 hu1.2 (by omega) hflat_nu2

/-- **Second 6-line structural miracle**: on ANY aligned `U` step with `2 * c₁(x) ≤ L x`,
if `∃ d ∈ rats (rats x), 7 ≤ d`, then `(rats (rats x)).count 1 ≤ 2`.
Proof: `2 * c₁ ≤ L` forces every digit of `es = digits (rats x)` to be `≥ 3`.
A digit `≥ 7` in `x'` forces `es[i0] ≥ 8` and `es[L - 1 - i0] ≥ 7`; then for every `j ≥ 1`,
either `j < i0` or `L - 1 - j < i0` (sum `≥ 8 + 3 = 11`) or `i0 ≤ j ≤ L - 1 - i0`
(sum `≥ 7 + 7 = 14`), so no `j ≥ 1` outputs `1`. -/
lemma U_nonmaj_has_ge7_c1_le_2 {x : ℕ}
    (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hu : IsUniformAligned x)
    (hc1 : 2 * (Nat.digits 10 x).count 1 ≤ L x)
    (hge7 : ∃ d ∈ Nat.digits 10 (rats (rats x)), 7 ≤ d) :
    (Nat.digits 10 (rats (rats x))).count 1 ≤ 2 := by
  set ds := Nat.digits 10 x
  set es := Nat.digits 10 (rats x)
  set ds' := Nat.digits 10 (rats (rats x))
  have hlen_ds : ds.length = L x := rfl
  have hlen_es : es.length = L x := hL1
  have hge_es : ∀ i j (hi : i < es.length) (hj : j < es.length), i ≤ j → es[j]'hj ≤ es[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx1.2.1 i j hi hj hlt
  have hlt10_es : ∀ d ∈ es, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  -- Every digit of es is ≥ 3 (from flat-uniform x → rats x and 2 * c₁ ≤ L)
  have hge3_es : ∀ d ∈ es, 3 ≤ d := by
    have ⟨hc0, _, _⟩ := aligned_flat_no_zero_no_one hx hL1 hL2
    have ⟨hdig_raw0, hcc0_eq⟩ := raw_digits_eq_addDigits hx
    have hflat_u := hu.1
    change S (rats x) + 9 * carryCount ds ds.reverse 0 = 2 * S x at hcc0_eq
    have hcc0 : carryCount ds ds.reverse 0 = 0 := by omega
    have hspec0 := addDigits_zero_carryCount_spec ds ds.reverse (by simp) hcc0
    have hraw0_len : L (x + Nat.ofDigits 10 ds.reverse) = L x := by
      unfold L; rw [hdig_raw0, hc0, if_pos rfl]; exact addDigits_length ds ds.reverse 0 (by simp)
    have hperm0 : es.Perm (addDigits ds ds.reverse 0).1 := by
      have hp := (@rats_digits_spec x).2.2.2.1 (hL1.trans hraw0_len.symm)
      rw [hdig_raw0, hc0, if_pos rfl] at hp; exact hp
    intro d hd
    have hd_raw := hperm0.mem_iff.mp hd
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hd_raw
    have hjl : j < ds.length := by rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
    rw [hspec0.2 j hjl, List.getElem_reverse] at hget
    by_cases hj_lo : j < ds.length - ds.count 1
    · have ha : 2 ≤ ds[j]'hjl := descending_ge2_of_count_one hx.2.1 hx.2.2 j (by change j < ds.length - ds.count 1; omega)
      have hb := hx.2.2 _ (List.getElem_mem (show ds.length - 1 - j < ds.length by omega))
      omega
    · have ha := hx.2.2 _ (List.getElem_mem hjl)
      have hb : 2 ≤ ds[ds.length - 1 - j]'(by omega) :=
        descending_ge2_of_count_one hx.2.1 hx.2.2 (ds.length - 1 - j) (by change ds.length - 1 - j < ds.length - ds.count 1; omega)
      omega
  have hgain_u := hu.2
  have hcc_sum : S (rats (rats x)) + 9 * carryCount es es.reverse 0 = 2 * S (rats x) :=
    (raw_digits_eq_addDigits hx1).2
  have hcc_full : carryCount es es.reverse 0 = es.length := by omega
  have hspec := addDigits_full_carryCount_spec es es.reverse 0 (by simp) hlt10_es
    (fun d hd => hlt10_es d (List.mem_reverse.mp hd)) (by omega) hcc_full
  have hperm := (gain_step_raw_perm hx1 hL1 hL2).2.1
  obtain ⟨res, hres_eq⟩ : ∃ r : List ℕ, r = (addDigits es es.reverse 0).1 := ⟨_, rfl⟩
  have hperm' : ds'.Perm (res ++ [1]) := hres_eq ▸ hperm
  have hlen_res : res.length = es.length := hres_eq ▸ addDigits_length _ _ 0 (by simp)
  have hspec_get : ∀ (j : ℕ) (hj : j < es.length),
      res[j]'(by omega) = es[j]'hj + es[es.length - 1 - j]'(by omega) + (if j = 0 then 0 else 1) - 10 := by
    intro j hj
    have h := (hspec.2 j hj).2
    rw [List.getElem_reverse] at h
    simpa [hres_eq] using h
  obtain ⟨d7, hd7_mem, hd7_ge⟩ := hge7
  have hd7_res : d7 ∈ res := by
    have hm := hperm'.mem_iff.mp hd7_mem
    rcases List.mem_append.mp hm with h | h
    · exact h
    · simp at h; omega
  obtain ⟨j1, hj1, hget7⟩ := List.getElem_of_mem hd7_res
  have hj1_l : j1 < es.length := hlen_res ▸ hj1
  have hsp1 := hspec_get j1 hj1_l
  have hsum16 : 16 ≤ es[j1]'hj1_l + es[es.length - 1 - j1]'(by omega) := by
    rw [hget7] at hsp1; split_ifs at hsp1 <;> omega
  set i0 := min j1 (es.length - 1 - j1)
  have hi0_lt : i0 < es.length := by omega
  have hmi0_lt : es.length - 1 - i0 < es.length := by omega
  have hesi0_8 : 8 ≤ es[i0]'hi0_lt := by
    have hle1 : es[j1]'hj1_l ≤ es[i0]'hi0_lt := hge_es i0 j1 hi0_lt hj1_l (min_le_left _ _)
    have hle2 : es[es.length - 1 - j1]'(by omega) ≤ es[i0]'hi0_lt := hge_es i0 (es.length - 1 - j1) hi0_lt (by omega) (min_le_right _ _)
    omega
  have hesmi0_7 : 7 ≤ es[es.length - 1 - i0]'hmi0_lt := by
    have hlt1 := hlt10_es _ (List.getElem_mem hj1_l)
    have hlt2 := hlt10_es _ (List.getElem_mem (show es.length - 1 - j1 < es.length by omega))
    have hcase : es.length - 1 - i0 = j1 ∨ es.length - 1 - i0 = es.length - 1 - j1 := by omega
    rcases hcase with h | h
    · have : es[es.length - 1 - i0]'hmi0_lt = es[j1]'hj1_l := by congr 1
      omega
    · have : es[es.length - 1 - i0]'hmi0_lt = es[es.length - 1 - j1]'(by omega) := by congr 1
      omega
  have hdrop_no1 : 1 ∉ res.drop 1 := by
    intro h1
    obtain ⟨r, hr, hget1⟩ := List.getElem_of_mem h1
    rw [List.getElem_drop] at hget1
    have hrl : 1 + r < es.length := by simp at hr; omega
    have hsp := hspec_get (1 + r) hrl
    rw [if_neg (by omega)] at hsp
    have ha_ge3 := hge3_es _ (List.getElem_mem hrl)
    have hb_ge3 := hge3_es _ (List.getElem_mem (show es.length - 1 - (1 + r) < es.length by omega))
    by_cases hlt_i : 1 + r < i0
    · have := hge_es (1 + r) i0 hrl hi0_lt (by omega)
      omega
    · by_cases hgt_mi : es.length - 1 - i0 < 1 + r
      · have := hge_es (es.length - 1 - (1 + r)) i0 (by omega) hi0_lt (by omega)
        omega
      · have h1a := hge_es (1 + r) (es.length - 1 - i0) hrl hmi0_lt (by omega)
        have h1b := hge_es (es.length - 1 - (1 + r)) (es.length - 1 - i0) (by omega) hmi0_lt (by omega)
        omega
  have hres_c1 : res.count 1 ≤ 1 := by
    have hsp : res = res.take 1 ++ res.drop 1 := (List.take_append_drop 1 res).symm
    conv_lhs => rw [hsp, List.count_append]
    rw [List.count_eq_zero.mpr hdrop_no1]
    have hle := List.count_le_length (a := 1) (l := res.take 1)
    simp at hle; omega
  have hc_eq := hperm'.count_eq (a := 1)
  rw [List.count_append] at hc_eq
  have h1c : ([1] : List ℕ).count 1 = 1 := by simp
  rw [h1c] at hc_eq
  change ds'.count 1 ≤ 2
  omega

/-- On `U(2 * c₁ ≤ L) → G`, the `G` state `x' = rats (rats x)` has `c₁(x') ≤ 3`
(and hence immediately dies on the next step by `no_aligned_after_G_of_c1_le_3`!). -/
theorem U_nonmaj_to_G_c1_le_3 {x : ℕ}
    (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hx2 : RatsNormal (rats (rats x))) (hx3 : RatsNormal (rats (rats (rats x))))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hL3 : L (rats (rats (rats x))) = L x + 1) (hL4 : L (rats (rats (rats (rats x)))) = L x + 2)
    (hno9'' : 9 ∉ Nat.digits 10 (rats (rats (rats (rats x)))))
    (hu : IsUniformAligned x)
    (hc1 : 2 * (Nat.digits 10 x).count 1 ≤ L x)
    (hflat' : S (rats (rats (rats x))) = 2 * S (rats (rats x)))
    (hgain_nu' : S (rats (rats (rats (rats x)))) + 9 * L (rats (rats x)) ≠ 2 * S (rats (rats (rats x)))) :
    (Nat.digits 10 (rats (rats x))).count 1 ≤ 3 := by
  by_contra hgt3
  push Not at hgt3
  set ds' := Nat.digits 10 (rats (rats x))
  set es' := Nat.digits 10 (rats (rats (rats x)))
  have hlen_ds' : ds'.length = L x + 1 := hL2
  have hlen_es' : es'.length = L x + 1 := hL3
  have hge_ds' : ∀ i j (hi : i < ds'.length) (hj : j < ds'.length), i ≤ j → ds'[j]'hj ≤ ds'[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx2.2.1 i j hi hj hlt
  have hle6_ds' : ∀ d ∈ ds', d ≤ 6 := by
    intro d hd
    by_contra hge7
    have : ds'.count 1 ≤ 2 := U_nonmaj_has_ge7_c1_le_2 hx hx1 hL1 hL2 hu hc1 ⟨d, hd, by omega⟩
    omega
  have ⟨hc0', _, _⟩ := aligned_flat_no_zero_no_one hx2 (by rw [hL2, hL3]) (by rw [hL2, hL4])
  have ⟨hdig_raw', hcc0_eq'⟩ := raw_digits_eq_addDigits hx2
  change S (rats (rats (rats x))) + 9 * carryCount ds' ds'.reverse 0 = 2 * S (rats (rats x)) at hcc0_eq'
  have hcc0' : carryCount ds' ds'.reverse 0 = 0 := by omega
  have hspec0' := addDigits_zero_carryCount_spec ds' ds'.reverse (by simp) hcc0'
  have hraw_len' : L (rats (rats x) + Nat.ofDigits 10 ds'.reverse) = L (rats (rats x)) := by
    unfold L; rw [hdig_raw', hc0', if_pos rfl]; exact addDigits_length ds' ds'.reverse 0 (by simp)
  have hperm0' : es'.Perm (addDigits ds' ds'.reverse 0).1 := by
    have hp := (@rats_digits_spec (rats (rats x))).2.2.2.1 (by rw [hL3, hraw_len', hL2])
    rw [hdig_raw', hc0', if_pos rfl] at hp; exact hp
  have hlast1 : ds'[ds'.length - 1]'(by omega) = 1 := by
    have h1m : 1 ∈ ds' := List.count_pos_iff.mp (by omega)
    obtain ⟨i1, hi1, hget1⟩ := List.getElem_of_mem h1m
    have hpos : 0 < ds'[ds'.length - 1]'(by omega) := hx2.2.2 _ (List.getElem_mem _)
    have hle := hge_ds' i1 (ds'.length - 1) hi1 (by omega) (by omega)
    omega
  have hd0_plus1_mem : ds'[0]'(by omega) + 1 ∈ es' := by
    have h0 := hspec0'.2 0 (by omega)
    rw [List.getElem_reverse] at h0
    simp only [Nat.sub_zero] at h0
    rw [hlast1] at h0
    rw [← h0]
    exact hperm0'.mem_iff.mpr (List.getElem_mem _)
  obtain ⟨h6', h7', d8, hd8_mem, hd8_ge⟩ :=
    gain_nonunif_missing_6_7_and_max_ge_8 hx2 hx3 (by rw [hL2, hL3]) (by rw [hL2, hL4]) hno9'' hgain_nu'
  have hd0_le6 : ds'[0]'(by omega) ≤ 6 := hle6_ds' _ (List.getElem_mem _)
  have hd0_le4 : ds'[0]'(by omega) ≤ 4 := by
    have hne5 : ds'[0]'(by omega) ≠ 5 := fun h => h6' (by rw [h] at hd0_plus1_mem; exact hd0_plus1_mem)
    have hne6 : ds'[0]'(by omega) ≠ 6 := fun h => h7' (by rw [h] at hd0_plus1_mem; exact hd0_plus1_mem)
    omega
  have hle8_es' : ∀ d ∈ es', d ≤ 8 := by
    intro d hd
    have hd_raw := hperm0'.mem_iff.mp hd
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hd_raw
    have hjl : j < ds'.length := by rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
    rw [hspec0'.2 j hjl, List.getElem_reverse] at hget
    have ha := hge_ds' 0 j (by omega) hjl (by omega)
    have hb := hge_ds' 0 (ds'.length - 1 - j) (by omega) (by omega) (by omega)
    omega
  have hd0_eq4 : ds'[0]'(by omega) = 4 := by
    by_contra hne4
    have hd0_le3 : ds'[0]'(by omega) ≤ 3 := by omega
    have hd8_raw := hperm0'.mem_iff.mp hd8_mem
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hd8_raw
    have hjl : j < ds'.length := by rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
    rw [hspec0'.2 j hjl, List.getElem_reverse] at hget
    have ha := hge_ds' 0 j (by omega) hjl (by omega)
    have hb := hge_ds' 0 (ds'.length - 1 - j) (by omega) (by omega) (by omega)
    omega
  have h5_mem : 5 ∈ es' := by rw [hd0_eq4] at hd0_plus1_mem; exact hd0_plus1_mem
  obtain ⟨q', _, _, _, hq', _, hqm', _, _, _, hgap', hno_mid'⟩ :=
    aligned_gain_nonunif_structure hx2 hx3 (by rw [hL2, hL3]) (by rw [hL2, hL4]) hno9'' hgain_nu'
  change q' < es'.length at hq'
  change q' - 1 < es'.length at hqm'
  change es'[q']'hq' + 4 ≤ es'[q' - 1]'hqm' at hgap'
  change ∀ d ∈ es', d ≤ es'[q']'hq' ∨ es'[q' - 1]'hqm' ≤ d at hno_mid'
  have hqm_le8 : es'[q' - 1]'hqm' ≤ 8 := hle8_es' _ (List.getElem_mem hqm')
  have h5_split := hno_mid' 5 h5_mem
  have hge2_es' : 2 ≤ es'[q']'hq' := by
    have hpos : 0 < es'[q']'hq' := hx3.2.2 _ (List.getElem_mem hq')
    have ⟨_, _, hno1'⟩ := aligned_flat_no_zero_no_one hx2 (by rw [hL2, hL3]) (by rw [hL2, hL4])
    have hne1 : es'[q']'hq' ≠ 1 := fun h1 => hno1' (hperm0'.mem_iff.mp (h1 ▸ List.getElem_mem hq'))
    omega
  omega

set_option maxHeartbeats 400000 in
/-- **Exact `balanceDev` lower bound after `B(5 ∉ x)`**:
On any `B` step `x` with `9 ∉ x`, `5 ∉ x`, and flat-carry pivot `p`, every middle digit of
`es = digits (rats x)` is `≤ 5` (since `ds[j] ≤ 8` and `6, 7 ∉ es`), so `es` has at most `2 * p`
digits `≥ 6`, forcing `q ≤ 2 * p`. Combined with `S x ≥ 6 * L x - 5 * p` and `aligned_balanceDev_step`,
this gives `3 * L x - 20 * p - 4 ≤ balanceDev (rats (rats x))`. -/
theorem B_no_five_balanceDev_lower_bound {x : ℕ}
    (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hno9 : 9 ∉ Nat.digits 10 x)
    (hno9' : 9 ∉ Nat.digits 10 (rats (rats x)))
    (hno5 : 5 ∉ Nat.digits 10 x)
    (hflat_nu : S (rats x) ≠ 2 * S x)
    (hgain_nu : S (rats (rats x)) + 9 * L x ≠ 2 * S (rats x)) :
    ∃ p : ℕ, 1 ≤ p ∧ 2 * p + 1 ≤ L x ∧
      carryCount (Nat.digits 10 x) (Nat.digits 10 x).reverse 0 = L x - 2 * p ∧
      3 * (L x : ℤ) - 20 * (p : ℤ) - 4 ≤ balanceDev (rats (rats x)) := by
  set ds := Nat.digits 10 x
  set es := Nat.digits 10 (rats x)
  have hlen_ds : ds.length = L x := rfl
  have hlen_es : es.length = L x := hL1
  have hge_ds : ∀ i j (hi : i < ds.length) (hj : j < ds.length), i ≤ j → ds[j]'hj ≤ ds[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx.2.1 i j hi hj hlt
  have hge_es : ∀ i j (hi : i < es.length) (hj : j < es.length), i ≤ j → es[j]'hj ≤ es[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx1.2.1 i j hi hj hlt
  have hle8_ds : ∀ d ∈ ds, d ≤ 8 := fun d hd => by
    have hlt := Nat.digits_lt_base (by norm_num) hd
    have hne9 : d ≠ 9 := fun h => hno9 (h ▸ hd)
    omega
  obtain ⟨p, hp1, hp2, hcc_ds, _, _, _, _, _, _, _, _, hL1p_ge5⟩ :=
    flat_nonunif_exact_structure hx hL1 hL2 hflat_nu
  have hL1p_ge5' : ∀ h : ds.length - 1 - p < ds.length, 5 ≤ ds[ds.length - 1 - p]'h := hL1p_ge5
  have hL1p_ge6 : 6 ≤ ds[ds.length - 1 - p]'(by omega) := by
    have h5 := hL1p_ge5' (by omega)
    have hne5 : ds[ds.length - 1 - p]'(by omega) ≠ 5 := fun h => hno5 (h ▸ List.getElem_mem _)
    omega
  have hS_ge : 6 * L x - 5 * p ≤ S x := by
    have hsp : ds = ds.take (ds.length - p) ++ ds.drop (ds.length - p) := (List.take_append_drop _ _).symm
    have hsum_take : 6 * (ds.length - p) ≤ (ds.take (ds.length - p)).sum := by
      have hlen_t : (ds.take (ds.length - p)).length = ds.length - p := by simp
      have hall : ∀ d ∈ ds.take (ds.length - p), 6 ≤ d := by
        intro d hd
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hd
        rw [List.getElem_take] at hget
        have := hge_ds j (ds.length - 1 - p) (by omega) (by omega) (by omega)
        omega
      have h := List.sum_le_sum (l := ds.take (ds.length - p)) (f := fun _ => 6) (g := id) hall
      simpa [hlen_t, mul_comm] using h
    have hsum_drop : p ≤ (ds.drop (ds.length - p)).sum := by
      have hlen_d : (ds.drop (ds.length - p)).length = p := by simp; omega
      have hall : ∀ d ∈ ds.drop (ds.length - p), 1 ≤ d := fun d hd => hx.2.2 d (List.mem_of_mem_drop hd)
      have h := List.sum_le_sum (l := ds.drop (ds.length - p)) (f := fun _ => 1) (g := id) hall
      simp [hlen_d] at h; omega
    have hSx : S x = ds.sum := rfl
    rw [hSx]; conv_rhs => rw [hsp, List.sum_append]
    omega
  have hspec0 := flat_nonunif_addDigits_spec hx hL1 hL2 p hp1 hp2 hcc_ds hL1p_ge5
  obtain ⟨res0, hres0_eq⟩ : ∃ r : List ℕ, r = (addDigits ds ds.reverse 0).1 := ⟨_, rfl⟩
  have hperm0 : es.Perm res0 := hres0_eq ▸ hspec0.1
  have hlen_res0 : res0.length = ds.length := hres0_eq ▸ hspec0.2.1
  obtain ⟨h6_es, h7_es, _⟩ := gain_nonunif_missing_6_7_and_max_ge_8 hx hx1 hL1 hL2 hno9' hgain_nu
  have hle5_cnt : ds.length - 2 * p ≤ es.countP (fun d => decide (d ≤ 5)) := by
    rw [hperm0.countP_eq]
    exact le_trans (by omega) (list_countP_ge_of_slice res0 (fun d => decide (d ≤ 5)) p (ds.length - p) (by omega) (by omega)
      (fun j hj h1 h2 => by
        have hjl : j < ds.length := hlen_res0 ▸ hj
        have hsp := hspec0.2.2.2.1 j hjl h1 (show j ≤ ds.length - 1 - p by omega)
        have hget : res0[j]'hj = ds[j]'hjl + ds[ds.length - 1 - j]'(by omega) + (if j = p then 0 else 1) - 10 := by
          simpa [hres0_eq] using hsp.2
        have hmem_es : res0[j]'hj ∈ es := hperm0.mem_iff.mpr (List.getElem_mem hj)
        have hne6 : res0[j]'hj ≠ 6 := fun h => h6_es (h ▸ hmem_es)
        have hne7 : res0[j]'hj ≠ 7 := fun h => h7_es (h ▸ hmem_es)
        have ha := hle8_ds _ (List.getElem_mem hjl)
        have hb := hle8_ds _ (List.getElem_mem (show ds.length - 1 - j < ds.length by omega))
        simp only [decide_eq_true_eq]
        split_ifs at hget <;> omega))
  obtain ⟨q, hq1, _, hcc_es, hq, _, hqm, _, _, _, hgap, _⟩ :=
    aligned_gain_nonunif_structure hx hx1 hL1 hL2 hno9' hgain_nu
  change carryCount es es.reverse 0 = 2 * q at hcc_es
  change q < es.length at hq
  change q - 1 < es.length at hqm
  change es[q]'hq + 4 ≤ es[q - 1]'hqm at hgap
  have hge2_es : 2 ≤ es[q]'hq := by
    have hpos : 0 < es[q]'hq := hx1.2.2 _ (List.getElem_mem hq)
    have ⟨_, _, hno1⟩ := aligned_flat_no_zero_no_one hx hL1 hL2
    have hne1 : es[q]'hq ≠ 1 := fun h1 => hno1 (hres0_eq ▸ hperm0.mem_iff.mp (h1 ▸ List.getElem_mem hq))
    omega
  have hq_le_2p : q ≤ 2 * p := by
    have hge6_cnt : q ≤ es.countP (fun d => decide (6 ≤ d)) :=
      list_countP_ge_of_slice es (fun d => decide (6 ≤ d)) 0 q (by omega) (by omega)
        (fun j hj _ hlt => by
          have := hge_es j (q - 1) hj hqm (by omega)
          simp only [decide_eq_true_eq]; omega)
    have htot : es.length = es.countP (fun d => decide (d ≤ 5)) + es.countP (fun d => decide (6 ≤ d)) :=
      list_length_eq_countP_le_add_ge es 5 6 rfl
    omega
  have hmaster := aligned_balanceDev_step hx hx1 hL2
  change balanceDev (rats (rats x)) =
    4 * balanceDev x + 9 * ((L x : ℤ) - (carryCount es es.reverse 0 : ℤ)) -
    18 * (carryCount ds ds.reverse 0 : ℤ) at hmaster
  change carryCount ds ds.reverse 0 = L x - 2 * p at hcc_ds
  rw [hcc_es, hcc_ds] at hmaster
  have hbal_ge : 3 * (L x : ℤ) - 5 * (p : ℤ) - 1 ≤ balanceDev x := by
    unfold balanceDev; omega
  refine ⟨p, hp1, hp2, hcc_ds, ?_⟩
  omega

/-- Corollary: on any `B(5 ∉ x)` step with `9 ∉ x`, `9 ∉ x'`, and `40 * p + 9 < 3 * L x`
(in particular `p ≤ 17` for `L x ≥ 241`), `x' = rats (rats x)` CANNOT be `U` (nor `G` nor `B`). -/
theorem no_U_after_B_no_five_of_small_p {x : ℕ}
    (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hx4 : RatsNormal (rats (rats (rats (rats x)))))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hL3 : L (rats (rats (rats x))) = L x + 1) (hL4 : L (rats (rats (rats (rats x)))) = L x + 2)
    (hno9 : 9 ∉ Nat.digits 10 x)
    (hno9' : 9 ∉ Nat.digits 10 (rats (rats x)))
    (hno5 : 5 ∉ Nat.digits 10 x)
    (hflat_nu : S (rats x) ≠ 2 * S x)
    (hgain_nu : S (rats (rats x)) + 9 * L x ≠ 2 * S (rats x))
    (p : ℕ) (hcc : carryCount (Nat.digits 10 x) (Nat.digits 10 x).reverse 0 = L x - 2 * p)
    (hp_small : 40 * p + 9 < 3 * L x) :
    ¬ IsUniformAligned (rats (rats x)) := by
  intro hu'
  obtain ⟨p0, _, _, hcc0, hbal⟩ :=
    B_no_five_balanceDev_lower_bound hx hx1 hL1 hL2 hno9 hno9' hno5 hflat_nu hgain_nu
  have hp_eq : p0 = p := by omega
  subst hp_eq
  have hub := (uniform_balance_bounds hx4 (by rw [hL2, hL3]) (by rw [hL2, hL4]) hu').2
  have hL2z : (L (rats (rats x)) : ℤ) = (L x : ℤ) + 1 := by exact_mod_cast hL2
  rw [hL2z] at hub
  omega

lemma list_count_ge_two_of_two_indices (l : List ℕ) (a b d : ℕ)
    (hab : a < b) (hb : b < l.length)
    (ha : l[a]'(by omega) = d) (hb' : l[b]'hb = d) :
    2 ≤ l.count d := by
  have hsp : l = l.take (a + 1) ++ l.drop (a + 1) := (List.take_append_drop _ _).symm
  have ha_lt : a < (l.take (a + 1)).length := by simp; omega
  have ha_mem : d ∈ l.take (a + 1) := by
    have : (l.take (a + 1))[a]'ha_lt = d := by rw [List.getElem_take]; exact ha
    exact this ▸ List.getElem_mem ha_lt
  have hb_lt : b - (a + 1) < (l.drop (a + 1)).length := by simp; omega
  have hb_mem : d ∈ l.drop (a + 1) := by
    have : (l.drop (a + 1))[b - (a + 1)]'hb_lt = d := by
      rw [List.getElem_drop]
      have heq : a + 1 + (b - (a + 1)) = b := by omega
      simpa [heq] using hb'
    exact this ▸ List.getElem_mem hb_lt
  have hca : 1 ≤ (l.take (a + 1)).count d := List.count_pos_iff.mpr ha_mem
  have hcb : 1 ≤ (l.drop (a + 1)).count d := List.count_pos_iff.mpr hb_mem
  conv_rhs => rw [hsp, List.count_append]
  omega

private lemma U_strict_nonmaj_c2_le_1_core
    (ds es ds' res0 res1 : List ℕ)
    (hds_sort : ds.Pairwise (· ≥ ·)) (hds_pos : ∀ d ∈ ds, 0 < d)
    (hes_sort : es.Pairwise (· ≥ ·)) (hes_lt10 : ∀ d ∈ es, d < 10)
    (hlen_es : es.length = ds.length) (hlen_res0 : res0.length = ds.length)
    (hlen_res1 : res1.length = es.length)
    (hperm0 : es.Perm res0) (hperm1 : ds'.Perm (res1 ++ [1]))
    (hspec0 : ∀ (j : ℕ) (hj : j < ds.length),
      res0[j]'(by omega) = ds[j]'hj + ds[ds.length - 1 - j]'(by omega))
    (hspec1 : ∀ (j : ℕ) (hj : j < es.length),
      res1[j]'(by omega) = es[j]'hj + es[es.length - 1 - j]'(by omega) + (if j = 0 then 0 else 1) - 10)
    (hc1 : 2 * ds.count 1 < ds.length)
    (hno3' : 3 ∉ ds')
    (hex_ge6 : ∃ d ∈ ds', 6 ≤ d) :
    ds'.count 2 ≤ 1 := by
  by_contra hgt1
  push Not at hgt1
  have hge_ds : ∀ i j (hi : i < ds.length) (hj : j < ds.length), i ≤ j → ds[j]'hj ≤ ds[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hds_sort i j hi hj hlt
  have hge_es : ∀ i j (hi : i < es.length) (hj : j < es.length), i ≤ j → es[j]'hj ≤ es[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hes_sort i j hi hj hlt
  have hge3_es : ∀ d ∈ es, 3 ≤ d := by
    intro d hd
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem (hperm0.mem_iff.mp hd)
    have hjl : j < ds.length := hlen_res0 ▸ hj
    have hsp := hspec0 j hjl
    by_cases hj_lo : j < ds.length - ds.count 1
    · have ha : 2 ≤ ds[j]'hjl := descending_ge2_of_count_one hds_sort hds_pos j hj_lo
      have hb := hds_pos _ (List.getElem_mem (show ds.length - 1 - j < ds.length by omega))
      omega
    · have ha := hds_pos _ (List.getElem_mem hjl)
      have hb : 2 ≤ ds[ds.length - 1 - j]'(by omega) :=
        descending_ge2_of_count_one hds_sort hds_pos (ds.length - 1 - j) (by omega)
      omega
  -- Extract i0 from hex_ge6: es[i0] ≥ 8 and es[L - 1 - i0] ≥ 6
  obtain ⟨d6, hd6_mem, hd6_ge⟩ := hex_ge6
  have hd6_res : d6 ∈ res1 := by
    rcases List.mem_append.mp (hperm1.mem_iff.mp hd6_mem) with h | h
    · exact h
    · simp at h; omega
  obtain ⟨j1, hj1, hget6⟩ := List.getElem_of_mem hd6_res
  have hj1_l : j1 < es.length := hlen_res1 ▸ hj1
  have hsp1 := hspec1 j1 hj1_l
  have hsum15 : 15 ≤ es[j1]'hj1_l + es[es.length - 1 - j1]'(by omega) := by
    rw [hget6] at hsp1; split_ifs at hsp1 <;> omega
  let i0 := min j1 (es.length - 1 - j1)
  have hi0_le1 : i0 ≤ j1 := min_le_left _ _
  have hi0_le2 : i0 ≤ es.length - 1 - j1 := min_le_right _ _
  have hi0_lt : i0 < es.length := by omega
  have hmi0_lt : es.length - 1 - i0 < es.length := by omega
  have hesi0_8 : 8 ≤ es[i0]'hi0_lt := by
    have hle1 := hge_es i0 j1 hi0_lt hj1_l hi0_le1
    have hle2 := hge_es i0 (es.length - 1 - j1) hi0_lt (by omega) hi0_le2
    omega
  have hesmi0_6 : 6 ≤ es[es.length - 1 - i0]'hmi0_lt := by
    have hlt1 := hes_lt10 _ (List.getElem_mem hj1_l)
    have hlt2 := hes_lt10 _ (List.getElem_mem (show es.length - 1 - j1 < es.length by omega))
    have hcase : es.length - 1 - i0 = j1 ∨ es.length - 1 - i0 = es.length - 1 - j1 := by omega
    rcases hcase with h | h
    · have : es[es.length - 1 - i0]'hmi0_lt = es[j1]'hj1_l := by congr 1
      omega
    · have : es[es.length - 1 - i0]'hmi0_lt = es[es.length - 1 - j1]'(by omega) := by congr 1
      omega
  -- Since ds'.count 2 ≥ 2 and 2 ≠ 1, res1.count 2 ≥ 2, so 2 ∈ res1.drop 1
  have hres1_c2 : 2 ≤ res1.count 2 := by
    have h := hperm1.count_eq (a := 2)
    rw [List.count_append] at h
    have h1 : ([1] : List ℕ).count 2 = 0 := by simp
    rw [h1] at h; omega
  have h2_drop : 2 ∈ res1.drop 1 := by
    by_contra hno
    have hsp : res1 = res1.take 1 ++ res1.drop 1 := (List.take_append_drop 1 res1).symm
    have hc : res1.count 2 ≤ 1 := by
      conv_lhs => rw [hsp, List.count_append]
      rw [List.count_eq_zero.mpr hno]
      have hle := List.count_le_length (a := 2) (l := res1.take 1)
      simp at hle; omega
    omega
  obtain ⟨r0, hr0, hget2⟩ := List.getElem_of_mem h2_drop
  rw [List.getElem_drop] at hget2
  have hj0_l : 1 + r0 < es.length := by simp at hr0; omega
  have hsp0 := hspec1 (1 + r0) hj0_l
  rw [if_neg (by omega)] at hsp0
  -- At j0 = 1 + r0, es[j0] + es[L - 1 - j0] = 11, forcing 3 ∈ es
  have h3_mem_es : 3 ∈ es := by
    have ha3 := hge3_es _ (List.getElem_mem hj0_l)
    have hb3 := hge3_es _ (List.getElem_mem (show es.length - 1 - (1 + r0) < es.length by omega))
    by_cases hlt_i : 1 + r0 < i0
    · have h1 := hge_es (1 + r0) i0 hj0_l hi0_lt (le_of_lt hlt_i)
      have hb_eq3 : es[es.length - 1 - (1 + r0)]'(by omega) = 3 := by omega
      exact hb_eq3 ▸ List.getElem_mem _
    · by_cases hgt_mi : es.length - 1 - i0 < 1 + r0
      · have hle_i : es.length - 1 - (1 + r0) ≤ i0 := by omega
        have h1 := hge_es (es.length - 1 - (1 + r0)) i0 (by omega) hi0_lt hle_i
        have ha_eq3 : es[1 + r0]'hj0_l = 3 := by omega
        exact ha_eq3 ▸ List.getElem_mem _
      · have h1a := hge_es (1 + r0) (es.length - 1 - i0) hj0_l hmi0_lt (by omega)
        have h1b := hge_es (es.length - 1 - (1 + r0)) (es.length - 1 - i0) (by omega) hmi0_lt (by omega)
        omega
  -- Any odd digit d in es has es.count d ≥ 2
  have hodd_c2 : ∀ d : ℕ, d % 2 = 1 → d ∈ es → 2 ≤ es.count d := by
    intro d hodd hd
    rw [hperm0.count_eq]
    obtain ⟨k, hk, hgetk⟩ := List.getElem_of_mem (hperm0.mem_iff.mp hd)
    have hkl : k < ds.length := hlen_res0 ▸ hk
    have hsp_k := hspec0 k hkl
    have hkne : k ≠ ds.length - 1 - k := by
      intro heq
      have hsame : ds[ds.length - 1 - k]'(by omega) = ds[k]'hkl := by congr 1; exact heq.symm
      omega
    have hval_mk : res0[ds.length - 1 - k]'(by omega) = d := by
      have h2 := hspec0 (ds.length - 1 - k) (by omega)
      have h3 : ds[ds.length - 1 - (ds.length - 1 - k)]'(by omega) = ds[k]'hkl := by congr 1; omega
      omega
    by_cases hlt : k < ds.length - 1 - k
    · exact list_count_ge_two_of_two_indices res0 k (ds.length - 1 - k) d hlt (by omega) hgetk hval_mk
    · exact list_count_ge_two_of_two_indices res0 (ds.length - 1 - k) k d (by omega) hk hval_mk hgetk
  -- 9 ∉ es (else es[1] = 9, es[L - 2] = 3 -> res1[1] = 3 ∈ ds')
  have hno9_es : 9 ∉ es := by
    intro h9
    have hc9 := hodd_c2 9 (by norm_num) h9
    have hc3 := hodd_c2 3 (by norm_num) h3_mem_es
    have hes1_9 : es[1]'(by omega) = 9 := by
      by_contra hne9
      have hle8 : es[1]'(by omega) ≤ 8 := by have := hes_lt10 _ (List.getElem_mem (show 1 < es.length by omega)); omega
      have hle8_cnt : es.length - 1 ≤ es.countP (fun d => decide (d ≤ 8)) :=
        list_countP_ge_of_slice es (fun d => decide (d ≤ 8)) 1 es.length (by omega) (by omega)
          (fun j hj hge _ => by have := hge_es 1 j (by omega) hj hge; simp only [decide_eq_true_eq]; omega)
      have htot := list_length_eq_countP_le_add_ge es 8 9 rfl
      have h9eq : es.count 9 = es.countP (fun d => decide (9 ≤ d)) := by
        rw [List.count_eq_countP]; exact List.countP_congr (fun d hd => by have := hes_lt10 d hd; simp [beq_iff_eq]; omega)
      omega
    have hesL2_3 : es[es.length - 2]'(by omega) = 3 := by
      by_contra hne3
      have hge4 : 4 ≤ es[es.length - 2]'(by omega) := by have := hge3_es _ (List.getElem_mem (show es.length - 2 < es.length by omega)); omega
      have hge4_cnt : es.length - 1 ≤ es.countP (fun d => decide (4 ≤ d)) :=
        list_countP_ge_of_slice es (fun d => decide (4 ≤ d)) 0 (es.length - 1) (by omega) (by omega)
          (fun j hj _ hlt => by have := hge_es j (es.length - 2) hj (by omega) (by omega); simp only [decide_eq_true_eq]; omega)
      have htot := list_length_eq_countP_le_add_ge es 3 4 rfl
      have h3eq : es.count 3 = es.countP (fun d => decide (d ≤ 3)) := by
        rw [List.count_eq_countP]; exact List.countP_congr (fun d hd => by have := hge3_es d hd; simp [beq_iff_eq]; omega)
      omega
    have hsp := hspec1 1 (by omega)
    rw [if_neg (by omega)] at hsp
    have h3_res : res1[1]'(by omega) = 3 := by
      have : es[es.length - 1 - 1]'(by omega) = es[es.length - 2]'(by omega) := by congr 1
      omega
    exact hno3' (hperm1.mem_iff.mpr (List.mem_append_left _ (h3_res ▸ List.getElem_mem (show 1 < res1.length by omega))))
  -- 3 ∈ es and 2 * ds.count 1 < ds.length imply 4 ∈ es
  have h4_mem_es : 4 ∈ es := by
    obtain ⟨k0, hk0, hget3⟩ := List.getElem_of_mem (hperm0.mem_iff.mp h3_mem_es)
    have hk0l : k0 < ds.length := hlen_res0 ▸ hk0
    have hspk0 := hspec0 k0 hk0l
    have hk0_pos := hds_pos _ (List.getElem_mem hk0l)
    have hmk0_pos := hds_pos _ (List.getElem_mem (show ds.length - 1 - k0 < ds.length by omega))
    let k := min k0 (ds.length - 1 - k0)
    have hk_le1 : k ≤ k0 := min_le_left _ _
    have hk_le2 : k ≤ ds.length - 1 - k0 := min_le_right _ _
    have hk_lt : k < ds.length := by omega
    have hdk_eq2 : ds[k]'hk_lt = 2 := by
      have h1 := hge_ds k k0 hk_lt hk0l hk_le1
      have h2 := hge_ds k (ds.length - 1 - k0) hk_lt (by omega) hk_le2
      have hcase : k = k0 ∨ k = ds.length - 1 - k0 := by omega
      rcases hcase with h | h
      · have : ds[k]'hk_lt = ds[k0]'hk0l := by congr 1
        omega
      · have : ds[k]'hk_lt = ds[ds.length - 1 - k0]'(by omega) := by congr 1
        omega
    let m := ds.length / 2
    have hm_lt : m < ds.length := by omega
    have hmm_lt : ds.length - 1 - m < ds.length := by omega
    have hdm_ge2 : 2 ≤ ds[m]'hm_lt := descending_ge2_of_count_one hds_sort hds_pos m (by omega)
    have hdmm_ge2 : 2 ≤ ds[ds.length - 1 - m]'hmm_lt := descending_ge2_of_count_one hds_sort hds_pos (ds.length - 1 - m) (by omega)
    have hdm_le2 := hge_ds k m hk_lt hm_lt (by omega)
    have hdmm_le2 := hge_ds k (ds.length - 1 - m) hk_lt hmm_lt (by omega)
    have hspm := hspec0 m hm_lt
    have h4_val : res0[m]'(by omega) = 4 := by omega
    exact hperm0.mem_iff.mpr (h4_val ▸ List.getElem_mem (show m < res0.length by omega))
  -- 4 ∈ es pairs with 8 to produce 3 ∈ ds', contradiction
  obtain ⟨r, hr, hget4⟩ := List.getElem_of_mem h4_mem_es
  have hr_gt : es.length - 1 - i0 < r := by
    by_contra hle
    have := hge_es r (es.length - 1 - i0) hr hmi0_lt (by omega)
    omega
  have hes_mr_eq8 : es[es.length - 1 - r]'(by omega) = 8 := by
    have hge8 := le_trans hesi0_8 (hge_es (es.length - 1 - r) i0 (by omega) hi0_lt (by omega))
    have hlt10 := hes_lt10 _ (List.getElem_mem (show es.length - 1 - r < es.length by omega))
    have hne9 : es[es.length - 1 - r]'(by omega) ≠ 9 := fun h => hno9_es (h ▸ List.getElem_mem _)
    omega
  have hspr := hspec1 r hr
  rw [if_neg (by omega)] at hspr
  have h3_res : res1[r]'(by omega) = 3 := by omega
  exact hno3' (hperm1.mem_iff.mpr (List.mem_append_left _ (h3_res ▸ List.getElem_mem (show r < res1.length by omega))))

/-- **`c₂(x') ≤ 1` on any strict-nonmajority `U → (F or B)` step**:
If `x` is `U` with `2 * c₁(x) < L x` and `x' = rats (rats x)` is `F` or `B`, then `c₂(x') ≤ 1`. -/
theorem U_strict_nonmaj_to_flat_nonunif_c2_le_1 {x : ℕ}
    (hx : RatsNormal x) (hx1 : RatsNormal (rats x)) (hx2 : RatsNormal (rats (rats x)))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hL3 : L (rats (rats (rats x))) = L x + 1) (hL4 : L (rats (rats (rats (rats x)))) = L x + 2)
    (hu : IsUniformAligned x)
    (hc1 : 2 * (Nat.digits 10 x).count 1 < L x)
    (hflat_nu' : S (rats (rats (rats x))) ≠ 2 * S (rats (rats x))) :
    (Nat.digits 10 (rats (rats x))).count 2 ≤ 1 := by
  let ds := Nat.digits 10 x
  let es := Nat.digits 10 (rats x)
  let ds' := Nat.digits 10 (rats (rats x))
  have hlt10_es : ∀ d ∈ es, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  obtain ⟨p', hp'1, hp'2, hcc_ds', hno3', _, _, _, _, _, _, _, _⟩ :=
    flat_nonunif_exact_structure hx2 (by rw [hL2, hL3]) (by rw [hL2, hL4]) hflat_nu'
  have hex_ge6 : ∃ d ∈ ds', 6 ≤ d := by
    have ⟨_, hno0', hno1'⟩ := aligned_flat_no_zero_no_one hx2 (by rw [hL2, hL3]) (by rw [hL2, hL4])
    have hcc_pos : 0 < carryCount ds' ds'.reverse 0 := by
      change carryCount ds' ds'.reverse 0 = L (rats (rats x)) - 2 * p' at hcc_ds'; omega
    obtain ⟨i0, hi0, hge12⟩ := exists_pair_ge_12_of_carryCount_pos ds' ds'.reverse (by simp) hcc_pos hno0' hno1'
    rw [List.getElem_reverse] at hge12
    by_cases h : 6 ≤ ds'[i0]'hi0
    · exact ⟨ds'[i0]'hi0, List.getElem_mem hi0, h⟩
    · exact ⟨ds'[ds'.length - 1 - i0]'(by omega), List.getElem_mem _, by omega⟩
  have ⟨hc0, _, _⟩ := aligned_flat_no_zero_no_one hx hL1 hL2
  have ⟨hdig_raw0, hcc0_eq⟩ := raw_digits_eq_addDigits hx
  have hflat_u := hu.1
  change S (rats x) + 9 * carryCount ds ds.reverse 0 = 2 * S x at hcc0_eq
  have hcc0 : carryCount ds ds.reverse 0 = 0 := by omega
  have hspec0 := addDigits_zero_carryCount_spec ds ds.reverse (by simp) hcc0
  have hraw0_len : L (x + Nat.ofDigits 10 ds.reverse) = L x := by
    unfold L; rw [hdig_raw0, hc0, if_pos rfl]; exact addDigits_length ds ds.reverse 0 (by simp)
  have hperm0 : es.Perm (addDigits ds ds.reverse 0).1 := by
    have hp := (@rats_digits_spec x).2.2.2.1 (hL1.trans hraw0_len.symm)
    rw [hdig_raw0, hc0, if_pos rfl] at hp; exact hp
  have hgain_u := hu.2
  have hcc_sum1 : S (rats (rats x)) + 9 * carryCount es es.reverse 0 = 2 * S (rats x) :=
    (raw_digits_eq_addDigits hx1).2
  have hcc_full : carryCount es es.reverse 0 = es.length := by
    change es.length = L x at hL1; omega
  have hspec1 := addDigits_full_carryCount_spec es es.reverse 0 (by simp) hlt10_es
    (fun d hd => hlt10_es d (List.mem_reverse.mp hd)) (by omega) hcc_full
  have hperm1 := (gain_step_raw_perm hx1 hL1 hL2).2.1
  exact U_strict_nonmaj_c2_le_1_core ds es ds' (addDigits ds ds.reverse 0).1 (addDigits es es.reverse 0).1
    hx.2.1 hx.2.2 hx1.2.1 hlt10_es hL1 (addDigits_length ds ds.reverse 0 (by simp))
    (addDigits_length es es.reverse 0 (by simp)) hperm0 hperm1
    (fun j hj => by have h := hspec0.2 j hj; rw [List.getElem_reverse] at h; exact h)
    (fun j hj => by have h := (hspec1.2 j hj).2; rw [List.getElem_reverse] at h; exact h)
    hc1 hno3' hex_ge6

private lemma descending_eq1_of_count_one {l : List ℕ} (hsort : l.Pairwise (· ≥ ·))
    (hpos : ∀ d ∈ l, 0 < d) (j : ℕ) (hge : l.length - l.count 1 ≤ j) (hj : j < l.length) :
    l[j]'hj = 1 := by
  by_contra hne
  have hge2 : 2 ≤ l[j]'hj := by have := hpos _ (List.getElem_mem hj); omega
  have hcnt2 : j + 1 ≤ l.countP (fun d => decide (2 ≤ d)) :=
    list_countP_ge_of_slice l (fun d => decide (2 ≤ d)) 0 (j + 1) (by omega) (by omega)
      (fun i hi _ hilt => by
        have hle : l[j]'hj ≤ l[i]'hi := by
          rcases eq_or_lt_of_le (show i ≤ j by omega) with rfl | hlt
          · exact le_rfl
          · exact List.pairwise_iff_getElem.mp hsort i j hi hj hlt
        simp only [decide_eq_true_eq]; omega)
  have htot := list_length_eq_countP_le_add_ge l 1 2 rfl
  have h1eq : l.count 1 = l.countP (fun d => decide (d ≤ 1)) := by
    rw [List.count_eq_countP]
    exact List.countP_congr (fun d hd => by have := hpos d hd; simp [beq_iff_eq]; omega)
  omega

private lemma F_small_p_next_majority_ones_core
    (ds es ds' res0 res1 : List ℕ) (p : ℕ)
    (hds_sort : ds.Pairwise (· ≥ ·)) (hds_pos : ∀ d ∈ ds, 0 < d)
    (hes_sort : es.Pairwise (· ≥ ·)) (hds'_pos : ∀ d ∈ ds', 0 < d)
    (hlen_es : es.length = ds.length) (hlen_res0 : res0.length = ds.length)
    (hlen_res1 : res1.length = es.length)
    (hperm0 : es.Perm res0) (hperm1 : ds'.Perm (res1 ++ [1]))
    (hp1 : 1 ≤ p) (hp_small : 8 * p + 2 < ds.length)
    (hp_le7 : ∀ hp1' : p - 1 < ds.length, ds[p - 1]'hp1' ≤ 7)
    (hspec0_mid : ∀ (j : ℕ) (hj : j < ds.length), p ≤ j → j ≤ ds.length - 1 - p →
      res0[j]'(by omega) = ds[j]'hj + ds[ds.length - 1 - j]'(by omega) + (if j = p then 0 else 1) - 10)
    (hspec1 : ∀ (j : ℕ) (hj : j < es.length),
      res1[j]'(by omega) = es[j]'hj + es[es.length - 1 - j]'(by omega) + (if j = 0 then 0 else 1) - 10) :
    ds.length + 1 < 2 * ds'.count 1 := by
  have hge_ds : ∀ i j (hi : i < ds.length) (hj : j < ds.length), i ≤ j → ds[j]'hj ≤ ds[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hds_sort i j hi hj hlt
  have hge_es : ∀ i j (hi : i < es.length) (hj : j < es.length), i ≤ j → es[j]'hj ≤ es[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hes_sort i j hi hj hlt
  have hdp1_le7 : ds[p - 1]'(by omega) ≤ 7 := hp_le7 (by omega)
  have hcnt5_res0 : ds.length - 2 * p ≤ res0.countP (fun d => decide (d ≤ 5)) := by
    have h := list_countP_ge_of_slice res0 (fun d => decide (d ≤ 5)) p (ds.length - p) (by omega) (by omega)
      (fun j hj hge hlt => by
        have hjl : j < ds.length := by omega
        have hsp := hspec0_mid j hjl hge (by omega)
        have ha := le_trans (hge_ds (p - 1) j (by omega) hjl (by omega)) hdp1_le7
        have hb := le_trans (hge_ds (p - 1) (ds.length - 1 - j) (by omega) (by omega) (by omega)) hdp1_le7
        simp only [decide_eq_true_eq]; split_ifs at hsp <;> omega)
    omega
  have hcnt5_es : es.length - 2 * p ≤ es.countP (fun d => decide (d ≤ 5)) := by
    rw [hperm0.countP_eq]; omega
  have hes_le5 : ∀ (j : ℕ) (hj : j < es.length), 2 * p ≤ j → es[j]'hj ≤ 5 := by
    intro j hj hge
    by_contra hgt
    have hge6 : 6 ≤ es[j]'hj := by omega
    have hcnt6 : j + 1 ≤ es.countP (fun d => decide (6 ≤ d)) :=
      list_countP_ge_of_slice es (fun d => decide (6 ≤ d)) 0 (j + 1) (by omega) (by omega)
        (fun i hi _ hilt => by
          have := hge_es i j hi hj (by omega)
          simp only [decide_eq_true_eq]; omega)
    have htot := list_length_eq_countP_le_add_ge es 5 6 rfl
    omega
  have hcnt1_res1 : es.length - 4 * p ≤ res1.countP (fun d => decide (d = 1)) := by
    have h := list_countP_ge_of_slice res1 (fun d => decide (d = 1)) (2 * p) (es.length - 2 * p) (by omega) (by omega)
      (fun j hj hge hlt => by
        have hjl : j < es.length := by omega
        have hsp := hspec1 j hjl
        rw [if_neg (by omega)] at hsp
        have ha := hes_le5 j hjl hge
        have hb := hes_le5 (es.length - 1 - j) (by omega) (by omega)
        have hpos : 0 < res1[j]'hj := hds'_pos _ (hperm1.mem_iff.mpr (List.mem_append_left _ (List.getElem_mem hj)))
        simp only [decide_eq_true_eq]; omega)
    omega
  have hc1_res1 : es.length - 4 * p ≤ res1.count 1 := by
    rw [List.count_eq_countP]
    have heq : res1.countP (fun d => decide (d = 1)) = res1.countP (fun d => d == 1) :=
      List.countP_congr (fun d _ => by simp [beq_iff_eq])
    omega
  have hc1_ds' : ds'.count 1 = res1.count 1 + 1 := by
    rw [hperm1.count_eq, List.count_append]; simp
  omega

private lemma list_countP_le2_eq_count1_add_count2 (l : List ℕ) (hpos : ∀ d ∈ l, 0 < d) :
    l.countP (fun d => decide (d ≤ 2)) = l.count 1 + l.count 2 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : 0 < a := hpos a (by simp)
    have ht := ih (fun d hd => hpos d (by simp [hd]))
    simp only [List.countP_cons, List.count_cons, beq_iff_eq]
    by_cases ha1 : a = 1 <;> by_cases ha2 : a = 2 <;> by_cases hle : a ≤ 2 <;> simp [ha1, ha2, hle] <;> omega

set_option maxHeartbeats 600000 in
/-- **Small-`p` `F` immediately terminates**:
If `x` is `F` (flat-nonuniform + gain-uniform) with `8 * (c₁(x) + c₂(x)) + 2 < L x`
and `9 ∉ rats (rats (rats (rats x)))`, then `x' = rats (rats x)` CANNOT be aligned! -/

private lemma descending_count1_le_of_ge5_at {l : List ℕ} (hsort : l.Pairwise (· ≥ ·))
    {p : ℕ} (hp : p < l.length) (h5 : 5 ≤ l[l.length - 1 - p]'(by omega)) :
    l.count 1 ≤ p := by
  have hcnt5 : l.length - p ≤ l.countP (fun d => decide (5 ≤ d)) := by
    have h := list_countP_ge_of_slice l (fun d => decide (5 ≤ d)) 0 (l.length - p) (by omega) (by omega)
      (fun j hj _ hlt => by
        have hle : l[l.length - 1 - p]'(by omega) ≤ l[j]'hj := by
          rcases eq_or_lt_of_le (show j ≤ l.length - 1 - p by omega) with rfl | hlt'
          · exact le_rfl
          · exact List.pairwise_iff_getElem.mp hsort j (l.length - 1 - p) hj (by omega) hlt'
        simp only [decide_eq_true_eq]; omega)
    omega
  have htot := list_length_eq_countP_le_add_ge l 4 5 rfl
  have hc1 : l.count 1 ≤ l.countP (fun d => decide (d ≤ 4)) := by
    rw [List.count_eq_countP]
    exact List.countP_mono_left (fun d _ hd => by simp [beq_iff_eq] at hd; simp [hd])
  omega

set_option maxHeartbeats 600000 in
theorem no_aligned_after_F_of_small_p {x : ℕ}
    (hx0 : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hx2 : RatsNormal (rats (rats x))) (hx3 : RatsNormal (rats (rats (rats x))))
    (hL : 5 ≤ L x)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hflat_nu : S (rats x) ≠ 2 * S x)
    (hgain_u : S (rats (rats x)) + 9 * L x = 2 * S (rats x))
    (hp_small : 8 * ((Nat.digits 10 x).count 1 + (Nat.digits 10 x).count 2) + 2 < L x)
    (hno9'' : 9 ∉ Nat.digits 10 (rats (rats (rats (rats x))))) :
    ¬ AlignedPair (rats (rats x)) := by
  intro hal'
  have hL3 : L (rats (rats (rats x))) = L x + 1 := by rw [hal'.2.1, hL2]
  have hL4 : L (rats (rats (rats (rats x)))) = L x + 2 := by rw [hal'.2.2.1, hL2]
  set ds := Nat.digits 10 x
  set es := Nat.digits 10 (rats x)
  set ds' := Nat.digits 10 (rats (rats x))
  have hsort_ds : ds.Pairwise (· ≥ ·) := hx0.2.1
  have hlen_ds : ds.length = L x := rfl
  have hlen_dig : (Nat.digits 10 x).length = L x := rfl
  have hlen_es : es.length = L x := hL1
  have hlen_ds' : ds'.length = L (rats (rats x)) := rfl
  have hlen_dig' : (Nat.digits 10 (rats (rats x))).length = L (rats (rats x)) := rfl
  obtain ⟨p, hp1, hp2, hcc, hno3, _, _, hp_le7, _, _, _, _, hL1p_ge5⟩ :=
    flat_nonunif_exact_structure hx0 hL1 hL2 hflat_nu
  have hspec0 := flat_nonunif_addDigits_spec hx0 hL1 hL2 p hp1 hp2 hcc hL1p_ge5
  have hp_le_c12 : p ≤ ds.count 1 + ds.count 2 := by
    have hsum8 : ds[p - 1]'(by omega) + ds[ds.length - p]'(by omega) ≤ 8 :=
      (hspec0.2.2.2.2.1 (by omega) (by omega)).1
    have hge5_L1p : 5 ≤ ds[ds.length - 1 - p]'(by omega) := hL1p_ge5 (by omega)
    have hge5_p1 : 5 ≤ ds[p - 1]'(by omega) := by
      rcases eq_or_lt_of_le (show p - 1 ≤ ds.length - 1 - p by omega) with heq | hlt
      · have : ds[p - 1]'(by omega) = ds[ds.length - 1 - p]'(by omega) := by congr 1
        omega
      · have := List.pairwise_iff_getElem.mp hsort_ds (p - 1) (ds.length - 1 - p) (by omega) (by omega) hlt
        omega
    have hLp_le2 : ds[ds.length - p]'(by omega) ≤ 2 := by
      have hne3 : ds[ds.length - p]'(by omega) ≠ 3 := fun h => hno3 (h ▸ List.getElem_mem _)
      omega
    have hcnt2 : p ≤ ds.countP (fun d => decide (d ≤ 2)) := by
      have h := list_countP_ge_of_slice ds (fun d => decide (d ≤ 2)) (ds.length - p) ds.length (by omega) le_rfl
        (fun j hj hge _ => by
          have hle : ds[j]'hj ≤ ds[ds.length - p]'(by omega) := by
            rcases eq_or_lt_of_le hge with rfl | hlt
            · exact le_rfl
            · exact List.pairwise_iff_getElem.mp hsort_ds (ds.length - p) j (by omega) hj hlt
          simp only [decide_eq_true_eq]; omega)
      omega
    rw [list_countP_le2_eq_count1_add_count2 ds hx0.2.2] at hcnt2
    exact hcnt2
  have hlt10_es : ∀ d ∈ es, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hcc_sum1 : S (rats (rats x)) + 9 * carryCount es es.reverse 0 = 2 * S (rats x) :=
    (raw_digits_eq_addDigits hx1).2
  have hcc_full : carryCount es es.reverse 0 = es.length := by omega
  have hspec1 := addDigits_full_carryCount_spec es es.reverse 0 (by simp) hlt10_es
    (fun d hd => hlt10_es d (List.mem_reverse.mp hd)) (by omega) hcc_full
  have hperm1 := (gain_step_raw_perm hx1 hL1 hL2).2.1
  have hmaj' : L (rats (rats x)) < 2 * (Nat.digits 10 (rats (rats x))).count 1 := by
    have h := F_small_p_next_majority_ones_core ds es ds'
      (addDigits ds ds.reverse 0).1 (addDigits es es.reverse 0).1 p
      hx0.2.1 hx0.2.2 hx1.2.1 hx2.2.2 hL1 (addDigits_length _ _ 0 (by simp))
      (addDigits_length _ _ 0 (by simp)) hspec0.1 hperm1 hp1 (by change 8 * p + 2 < L x; omega)
      hp_le7 (fun j hj h1 h2 => (hspec0.2.2.2.1 j hj h1 h2).2)
      (fun j hj => by have hh := (hspec1.2 j hj).2; rw [List.getElem_reverse] at hh; exact hh)
    change L x + 1 < 2 * (Nat.digits 10 (rats (rats x))).count 1 at h
    omega
  by_cases hflat' : S (rats (rats (rats x))) = 2 * S (rats (rats x))
  · by_cases hgain' : S (rats (rats (rats (rats x)))) + 9 * L (rats (rats x)) = 2 * S (rats (rats (rats x)))
    · have hnm := no_U_maj_after_gain_uniform hx0 hx1 hx2 hx3 hL hL1 hL2 hL3 hL4 hgain_u ⟨hflat', hgain'⟩
      omega
    · have hnm := no_G_maj_after_gain_uniform hx0 hx1 hx2 hx3 hL hL1 hL2 hL3 hL4 hno9'' hgain_u hflat' hgain'
      omega
  · obtain ⟨p', _, hp'2, _, _, _, _, _, _, _, _, _, hL1p'⟩ :=
      flat_nonunif_exact_structure hx2 (by omega) (by omega) hflat'
    have hc1_le := descending_count1_le_of_ge5_at hx2.2.1 (by omega) (hL1p' (by omega))
    omega

private lemma F_no8_c7_le1_small_p_contra_core
    (ds es res0 : List ℕ) (p : ℕ)
    (hds_sort : ds.Pairwise (· ≥ ·))
    (hes_sort : es.Pairwise (· ≥ ·))
    (hlen_es : es.length = ds.length)
    (hlen_res0 : res0.length = ds.length)
    (hperm0 : es.Perm res0)
    (hp1 : 1 ≤ p)
    (hp_small : 4 * p + 4 < ds.length)
    (hds_le7 : ∀ d ∈ ds, d ≤ 7)
    (hc7 : ds.count 7 ≤ 1)
    (hspec0_mid : ∀ (j : ℕ) (hj : j < ds.length), p ≤ j → j ≤ ds.length - 1 - p →
      res0[j]'(by omega) = (ds[j]'hj + ds[ds.length - 1 - j]'(by omega) + if j = p then 0 else 1) - 10)
    (hgain_mid : 10 ≤ es[es.length / 2]'(by omega) + es[es.length - 1 - es.length / 2]'(by omega) + 1) :
    False := by
  have hge_ds : ∀ (i j : ℕ) (hi : i < ds.length) (hj : j < ds.length), i ≤ j → ds[j]'hj ≤ ds[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hds_sort i j hi hj hlt
  have hge_es : ∀ (i j : ℕ) (hi : i < es.length) (hj : j < es.length), i ≤ j → es[j]'hj ≤ es[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hes_sort i j hi hj hlt
  have hds1_le6 : ∀ (j : ℕ) (hj : j < ds.length), 1 ≤ j → ds[j]'hj ≤ 6 := by
    intro j hj hj1
    by_contra hgt
    have hd7 : ds[j]'hj = 7 := by have := hds_le7 _ (List.getElem_mem hj); omega
    have hd0 : ds[0]'(by omega) = 7 := by
      have h1 := hge_ds 0 j (by omega) hj (by omega)
      have h2 := hds_le7 _ (List.getElem_mem (show 0 < ds.length by omega))
      omega
    have h2 := list_count_ge_two_of_two_indices ds 0 j 7 (by omega) hj hd0 hd7
    omega
  have hcnt3_res0 : ds.length - 2 * p ≤ res0.countP (fun d => decide (d ≤ 3)) := by
    have h := list_countP_ge_of_slice res0 (fun d => decide (d ≤ 3)) p (ds.length - p) (by omega) (by omega)
      (fun j hj h1 h2 => by
        have hjl : j < ds.length := by omega
        have heq := hspec0_mid j hjl h1 (by omega)
        have ha := hds1_le6 j hjl (by omega)
        have hb := hds1_le6 (ds.length - 1 - j) (by omega) (by omega)
        simp only [decide_eq_true_eq]
        split_ifs at heq <;> omega)
    omega
  have hcnt3_es : es.length - 2 * p ≤ es.countP (fun d => decide (d ≤ 3)) := by
    rw [hperm0.countP_eq]; omega
  have hes_le3 : ∀ (j : ℕ) (hj : j < es.length), 2 * p ≤ j → es[j]'hj ≤ 3 := by
    intro j hj h2p
    by_contra hgt
    have hcnt4 : j + 1 ≤ es.countP (fun d => decide (4 ≤ d)) := by
      have h := list_countP_ge_of_slice es (fun d => decide (4 ≤ d)) 0 (j + 1) (by omega) (by omega)
        (fun i hi _ hlt => by
          have := hge_es i j hi hj (by omega)
          simp only [decide_eq_true_eq]; omega)
      omega
    have htot := list_length_eq_countP_le_add_ge es 3 4 rfl
    omega
  have ha := hes_le3 (es.length / 2) (by omega) (by omega)
  have hb := hes_le3 (es.length - 1 - es.length / 2) (by omega) (by omega)
  omega

/-- **No U_maj without digit 8**: if x is uniform-aligned with 8 ∉ x, 9 ∉ x, then 2 * c₁(x) ≤ L x. -/
theorem no_U_maj_of_no_8 {x : ℕ}
    (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hno8 : 8 ∉ Nat.digits 10 x) (hno9 : 9 ∉ Nat.digits 10 x)
    (hu : IsUniformAligned x) :
    2 * (Nat.digits 10 x).count 1 ≤ L x := by
  by_contra hmaj
  push_neg at hmaj
  have hmid := flat_uniform_majority_intermediate hx hL1 hL2 hu.1 (by omega)
  set es := Nat.digits 10 (rats x)
  have hlen_es : es.length = L x := hL1
  have hsort_es : es.Pairwise (· ≥ ·) := hx1.2.1
  have hL_pos : 0 < es.length := by
    have hne : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hx.1)
    have : 0 < L x := List.length_pos_of_ne_nil hne
    omega
  have hc9_es : es.count 9 = 0 := by
    have h8 := hmid.2 8 (by omega)
    rw [List.count_eq_zero.mpr hno8] at h8
    exact h8
  have hno9_es : 9 ∉ es := List.count_eq_zero.mp hc9_es
  have h2_mem : 2 ∈ es := List.count_pos_iff.mp (by omega)
  have hes0_le8 : es[0]'hL_pos ≤ 8 := by
    have hlt := Nat.digits_lt_base (by norm_num) (List.getElem_mem hL_pos)
    have hne9 : es[0]'hL_pos ≠ 9 := fun h => hno9_es (h ▸ List.getElem_mem hL_pos)
    omega
  have hesL_le2 : es[es.length - 1]'(by omega) ≤ 2 := by
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem h2_mem
    rcases eq_or_lt_of_le (show k ≤ es.length - 1 by omega) with rfl | hlt
    · omega
    · have := List.pairwise_iff_getElem.mp hsort_es k (es.length - 1) hk (by omega) hlt
      omega
  have hlt10_es : ∀ d ∈ es, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hcc_sum1 : S (rats (rats x)) + 9 * carryCount es es.reverse 0 = 2 * S (rats x) :=
    (raw_digits_eq_addDigits hx1).2
  have hcc_full : carryCount es es.reverse 0 = es.length := by have := hu.2; omega
  have hspec1 := addDigits_full_carryCount_spec es es.reverse 0 (by simp) hlt10_es
    (fun d hd => hlt10_es d (List.mem_reverse.mp hd)) (by omega) hcc_full
  obtain ⟨_, _, hno0_res1⟩ := gain_step_raw_perm hx1 hL1 hL2
  have h0_spec := hspec1.2 0 hL_pos
  rw [List.getElem_reverse] at h0_spec
  simp only [Nat.sub_zero, ite_true, add_zero] at h0_spec
  have hres0_zero : (addDigits es es.reverse 0).1[0]'(by rw [addDigits_length _ _ 0 (by simp)]; exact hL_pos) = 0 := by
    omega
  have hmem0 : (addDigits es es.reverse 0).1[0]'(by rw [addDigits_length _ _ 0 (by simp)]; exact hL_pos) ∈
      (addDigits es es.reverse 0).1 := List.getElem_mem _
  rw [hres0_zero] at hmem0
  exact hno0_res1 hmem0

/-- Key 4-line obstruction: on ANY flat-nonuniform aligned step (F or B) with 5 ∈ x,
we MUST have p ≤ c₁(x). -/
theorem flat_nonunif_has_five_p_le_c1 {x : ℕ} (hx : RatsNormal x)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hflat_nu : S (rats x) ≠ 2 * S x)
    (h5 : 5 ∈ Nat.digits 10 x)
    (p : ℕ) (hcc : carryCount (Nat.digits 10 x) (Nat.digits 10 x).reverse 0 = L x - 2 * p) :
    p ≤ (Nat.digits 10 x).count 1 := by
  obtain ⟨p0, hp1, hp2, hcc0, hno3, _, _, _, _, _, _, _, hL1p_ge5⟩ :=
    flat_nonunif_exact_structure hx hL1 hL2 hflat_nu
  have hp_eq : p0 = p := by omega
  subst p0
  have hspec0 := flat_nonunif_addDigits_spec hx hL1 hL2 p hp1 hp2 hcc0 hL1p_ge5
  have ⟨_, hno0, hno1⟩ := aligned_flat_no_zero_no_one hx hL1 hL2
  set ds := Nat.digits 10 x
  have hlen_ds : ds.length = L x := rfl
  have hlen_dig : (Nat.digits 10 x).length = L x := rfl
  have hsort_ds : ds.Pairwise (· ≥ ·) := hx.2.1
  have hsum8 : ds[p - 1]'(by omega) + ds[ds.length - p]'(by omega) ≤ 8 :=
    (hspec0.2.2.2.2.1 (by omega) (by omega)).1
  have hge5_L1p : 5 ≤ ds[ds.length - 1 - p]'(by omega) := hL1p_ge5 (by omega)
  have hge5_p1 : 5 ≤ ds[p - 1]'(by omega) := by
    rcases eq_or_lt_of_le (show p - 1 ≤ ds.length - 1 - p by omega) with heq | hlt
    · have : ds[p - 1]'(by omega) = ds[ds.length - 1 - p]'(by omega) := by congr 1
      omega
    · have := List.pairwise_iff_getElem.mp hsort_ds (p - 1) (ds.length - 1 - p) (by omega) (by omega) hlt
      omega
  have hLp_le2 : ds[ds.length - p]'(by omega) ≤ 2 := by
    have hne3 : ds[ds.length - p]'(by omega) ≠ 3 := fun h => hno3 (h ▸ List.getElem_mem _)
    omega
  have hL1p_eq5 : ds[ds.length - 1 - p]'(by omega) = 5 := by
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem h5
    have hk_le : k ≤ ds.length - 1 - p := by
      by_contra hgt
      have hle : ds[k]'hk ≤ ds[ds.length - p]'(by omega) := by
        rcases eq_or_lt_of_le (show ds.length - p ≤ k by omega) with rfl | hlt
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hsort_ds (ds.length - p) k (by omega) hk hlt
      omega
    have hle5 : ds[ds.length - 1 - p]'(by omega) ≤ ds[k]'hk := by
      rcases eq_or_lt_of_le hk_le with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hsort_ds k (ds.length - 1 - p) hk (by omega) hlt
    omega
  by_contra hlt_c1
  push_neg at hlt_c1
  have hLp_ge2 : 2 ≤ ds[ds.length - p]'(by omega) :=
    descending_ge2_of_count_one hx.2.1 hx.2.2 (ds.length - p) (by change ds.length - p < ds.length - ds.count 1; omega)
  have hp1_le6 : ds[p - 1]'(by omega) ≤ 6 := by omega
  have hp_le6 : ds[p]'(by omega) ≤ 6 := by
    have := List.pairwise_iff_getElem.mp hsort_ds (p - 1) p (by omega) (by omega) (by omega)
    omega
  have hres_p := (hspec0.2.2.2.1 p (by omega) le_rfl (by omega)).2
  simp only [ite_true, add_zero] at hres_p
  have hres_mem : (addDigits ds ds.reverse 0).1[p]'(by rw [addDigits_length _ _ 0 (by simp)]; omega) ∈
      (addDigits ds ds.reverse 0).1 := List.getElem_mem _
  have hle1 : (addDigits ds ds.reverse 0).1[p]'(by rw [addDigits_length _ _ 0 (by simp)]; omega) ≤ 1 := by
    change (addDigits ds ds.reverse 0).1[p]'(by rw [addDigits_length _ _ 0 (by simp)]; omega) =
      ds[p]'(by omega) + ds[ds.length - 1 - p]'(by omega) - 10 at hres_p
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · rw [h0] at hres_mem; exact hno0 hres_mem
  · rw [h1] at hres_mem; exact hno1 hres_mem

set_option maxHeartbeats 600000 in
private lemma gain_nonunif_mid_decomp {x : ℕ} (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hno9 : 9 ∉ Nat.digits 10 (rats (rats x)))
    (hnu : S (rats (rats x)) + 9 * L x ≠ 2 * S (rats x)) :
    ∃ q : ℕ, 1 ≤ q ∧ 2 * q + 1 ≤ L x ∧
      let es := Nat.digits 10 (rats x)
      let mid_len := L x - 2 * q - 1
      ∃ (hq : q < es.length) (hql : es.length - 1 - q < es.length)
        (hqm : q - 1 < es.length) (hqr : es.length - q < es.length),
        es[q]'hq + es[es.length - 1 - q]'hql ≤ 7 ∧
        11 ≤ es[q - 1]'hqm + es[es.length - q]'hqr ∧
        es[q]'hq + 4 ≤ es[q - 1]'hqm ∧
        (∀ d ∈ es, d ≤ es[q]'hq ∨ es[q - 1]'hqm ≤ d) ∧
        (∀ d ∈ es, 2 ≤ d) ∧
        (∃ (mid_res : List ℕ) (hml : mid_res.length = mid_len),
          (∀ (r : ℕ) (hr : r < mid_len),
            mid_res[r]'(by omega) = es[q + 1 + r]'(by change es.length = L x at hL1; omega) +
              es[es.length - 1 - (q + 1 + r)]'(by change es.length = L x at hL1; omega)) ∧
          (∀ P : ℕ → Bool, mid_res.countP P ≤ (Nat.digits 10 (rats (rats x))).countP P) ∧
          (Nat.digits 10 (rats (rats x))).count 1 + (Nat.digits 10 (rats (rats x))).count 2 ≤ 2 * q + 1) := by
  have ⟨hc0, _, hno1⟩ := aligned_flat_no_zero_no_one hx hL1 hL2
  have ⟨hdig_raw0, _⟩ := raw_digits_eq_addDigits hx
  set ds := Nat.digits 10 x
  set es := Nat.digits 10 (rats x)
  have hlen_es : es.length = L x := hL1
  have hraw0_len : L (x + Nat.ofDigits 10 ds.reverse) = L x := by
    unfold L; rw [hdig_raw0, hc0, if_pos rfl]; exact addDigits_length ds ds.reverse 0 (by simp)
  have hperm0 : es.Perm (addDigits ds ds.reverse 0).1 := by
    have hp := (@rats_digits_spec x).2.2.2.1 (hL1.trans hraw0_len.symm)
    rw [hdig_raw0, hc0, if_pos rfl] at hp; exact hp
  have hge2 : ∀ d ∈ es, 2 ≤ d := by
    intro d hd
    have hpos := hx1.2.2 d hd
    have hne1 : d ≠ 1 := fun h1 => hno1 (hperm0.mem_iff.mp (h1 ▸ hd))
    omega
  obtain ⟨q, hq1, hq2, hcc_eq, hq, hql, hqm, hqr, hsum_le7, hsum_ge11, hgap, hdic⟩ :=
    aligned_gain_nonunif_structure hx hx1 hL1 hL2 hno9 hnu
  change carryCount es es.reverse 0 = 2 * q at hcc_eq
  change q < es.length at hq
  change es.length - 1 - q < es.length at hql
  change q - 1 < es.length at hqm
  change es.length - q < es.length at hqr
  change es[q]'hq + es[es.length - 1 - q]'hql ≤ 7 at hsum_le7
  change 11 ≤ es[q - 1]'hqm + es[es.length - q]'hqr at hsum_ge11
  change es[q]'hq + 4 ≤ es[q - 1]'hqm at hgap
  have hge_idx : ∀ i j (hi : i < es.length) (hj : j < es.length), i ≤ j → es[j]'hj ≤ es[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hx1.2.1 i j hi hj hlt
  have hlt10 : ∀ d ∈ es, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hrev : ∀ (j : ℕ) (hj : j < es.length), es.reverse[j]'(by simp; omega) = es[es.length - 1 - j]'(by omega) :=
    fun j hj => by rw [List.getElem_reverse]
  have hqm_ge8 : 8 ≤ es[q - 1]'hqm := by
    have hqr_le_q := hge_idx q (es.length - q) hq hqr (by omega)
    have hge2_ql := hge2 _ (List.getElem_mem hql)
    omega
  have hpref := addDigits_full_carry_seg (es.take q) (es.reverse.take q) 0
    (by simp) (by intro h; have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega) (by omega)
    (fun d hd => hlt10 d (List.mem_of_mem_take hd))
    (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_take hd)))
    (fun j hj => by
      have hjl : j < q := by simp at hj; omega
      have h1 : (es.take q)[j]'hj = es[j]'(by omega) := List.getElem_take
      have h2 : (es.reverse.take q)[j]'(by simp; omega) = es[es.length - 1 - j]'(by omega) := by
        rw [List.getElem_take, hrev j (by omega)]
      rw [h1, h2]
      have ha := hge_idx j (q - 1) (by omega) hqm (by omega)
      have hb := hge2 _ (List.getElem_mem (show es.length - 1 - j < es.length by omega))
      omega)
  have hsp1 := addDigits_split es es.reverse 0 q (by simp) (by omega)
  have hdrop_q : es.drop q = es[q]'hq :: es.drop (q + 1) := List.drop_eq_getElem_cons hq
  have hrdrop_q : es.reverse.drop q = es.reverse[q]'(by simp; omega) :: es.reverse.drop (q + 1) :=
    List.drop_eq_getElem_cons (by simp; omega)
  have hdiv_q : (es[q]'hq + es.reverse[q]'(by simp; omega) + 1) / 10 = 0 := by
    rw [hrev q hq]; omega
  set mid_len := L x - 2 * q - 1
  have hsp2 := addDigits_split (es.drop (q + 1)) (es.reverse.drop (q + 1)) 0 mid_len
    (by simp) (by simp; omega)
  have htail_eq1 : (es.drop (q + 1)).drop mid_len = es.drop (es.length - q) := by
    rw [List.drop_drop]; congr 1; omega
  have htail_eq2 : (es.reverse.drop (q + 1)).drop mid_len = es.reverse.drop (es.length - q) := by
    rw [List.drop_drop]; congr 1; omega
  have hmid_c_le1 : (addDigits ((es.drop (q + 1)).take mid_len)
      ((es.reverse.drop (q + 1)).take mid_len) 0).2 ≤ 1 :=
    (addDigits_carry_le_one _ _ 0 (by simp)
      (fun d hd => hlt10 d (List.mem_of_mem_drop (List.mem_of_mem_take hd)))
      (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take hd))))
      (by omega)).1
  have htail := addDigits_full_carry_seg (es.drop (es.length - q)) (es.reverse.drop (es.length - q))
    (addDigits ((es.drop (q + 1)).take mid_len) ((es.reverse.drop (q + 1)).take mid_len) 0).2
    (by simp) (by intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega) hmid_c_le1
    (fun d hd => hlt10 d (List.mem_of_mem_drop hd))
    (fun d hd => hlt10 d (List.mem_reverse.mp (List.mem_of_mem_drop hd)))
    (fun j hj => by
      have hjl : es.length - q + j < es.length := by simp at hj; omega
      have h1 : (es.drop (es.length - q))[j]'hj = es[es.length - q + j]'hjl := List.getElem_drop
      have h2 : (es.reverse.drop (es.length - q))[j]'(by simp; omega) = es[q - 1 - j]'(by omega) := by
        rw [List.getElem_drop, hrev (es.length - q + j) hjl]; congr 1; omega
      rw [h1, h2]
      have ha := hge2 _ (List.getElem_mem hjl)
      have hb := hge_idx (q - 1 - j) (q - 1) (by omega) hqm (by omega)
      omega)
  have hmid_cc0 : carryCount ((es.drop (q + 1)).take mid_len)
      ((es.reverse.drop (q + 1)).take mid_len) 0 = 0 := by
    have hcc1 := hsp1.2.2
    rw [hpref.1, hpref.2.1, hdrop_q, hrdrop_q] at hcc1
    simp only [carryCount, hdiv_q, zero_add] at hcc1
    have hcc2 := hsp2.2.2
    rw [htail_eq1, htail_eq2, htail.2.1] at hcc2
    simp only [List.length_drop, List.length_take] at hcc1 hcc2
    omega
  have hmid_spec := addDigits_zero_carryCount_spec ((es.drop (q + 1)).take mid_len)
    ((es.reverse.drop (q + 1)).take mid_len) (by simp) hmid_cc0
  obtain ⟨_, hperm1, _⟩ := gain_step_raw_perm hx1 hL1 hL2
  set mid_res := (addDigits ((es.drop (q + 1)).take mid_len)
    ((es.reverse.drop (q + 1)).take mid_len) 0).1
  have hmid_res_len : mid_res.length = mid_len := by
    dsimp only [mid_res]; rw [addDigits_length _ _ 0 (by simp)]; simp; omega
  have hmid_get : ∀ (r : ℕ) (hr : r < mid_len),
      mid_res[r]'(by omega) = es[q + 1 + r]'(by omega) + es[es.length - 1 - (q + 1 + r)]'(by omega) := by
    intro r hr
    have hrl : r < ((es.drop (q + 1)).take mid_len).length := by simp; omega
    have hget := hmid_spec.2 r hrl
    rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop,
      hrev (q + 1 + r) (by omega)] at hget
    exact hget
  have hcountP_ge : ∀ P : ℕ → Bool, mid_res.countP P ≤ (Nat.digits 10 (rats (rats x))).countP P := by
    intro P
    rw [hperm1.countP_eq, List.countP_append, hsp1.1, hpref.1, hdrop_q, hrdrop_q]
    simp only [addDigits, hdiv_q, List.countP_append, List.countP_cons]
    rw [hsp2.1, List.countP_append]
    dsimp only [mid_res]; omega
  have hcnt_ge3 : mid_len + 1 ≤ (Nat.digits 10 (rats (rats x))).countP (fun d => decide (3 ≤ d)) := by
    rw [hperm1.countP_eq, List.countP_append, hsp1.1, hpref.1, hdrop_q, hrdrop_q]
    simp only [addDigits, hdiv_q, List.countP_append, List.countP_cons]
    rw [hsp2.1, List.countP_append]
    have hq_ge3 : decide (3 ≤ (es[q]'hq + es.reverse[q]'(by simp; omega) + 1) % 10) = true := by
      rw [hrev q hq]
      have ha := hge2 _ (List.getElem_mem hq)
      have hb := hge2 _ (List.getElem_mem hql)
      simp only [decide_eq_true_eq]; omega
    have hmid_ge3 : mid_len ≤ mid_res.countP (fun d => decide (3 ≤ d)) := by
      have h := list_countP_ge_of_slice mid_res (fun d => decide (3 ≤ d)) 0 mid_len (by omega) (by omega)
        (fun r hr _ hlt => by
          rw [hmid_get r (by omega)]
          have ha := hge2 _ (List.getElem_mem (show q + 1 + r < es.length by omega))
          have hb := hge2 _ (List.getElem_mem (show es.length - 1 - (q + 1 + r) < es.length by omega))
          simp only [decide_eq_true_eq]; omega)
      omega
    dsimp only [mid_res] at hmid_ge3
    rw [hq_ge3]; simp; omega
  have hc12_le : (Nat.digits 10 (rats (rats x))).count 1 + (Nat.digits 10 (rats (rats x))).count 2 ≤ 2 * q + 1 := by
    have hx2 : RatsNormal (rats (rats x)) := rats_normal_of_pos hx1.1
    have htot := list_length_eq_countP_le_add_ge (Nat.digits 10 (rats (rats x))) 2 3 rfl
    have hlen2 : (Nat.digits 10 (rats (rats x))).length = L x + 1 := hL2
    rw [list_countP_le2_eq_count1_add_count2 _ hx2.2.2] at htot
    omega
  exact ⟨q, hq1, hq2, hq, hql, hqm, hqr, hsum_le7, hsum_ge11, hgap, hdic, hge2,
    mid_res, hmid_res_len, hmid_get, hcountP_ge, hc12_le⟩

theorem no_aligned_after_G_of_c1_le_16 {x : ℕ} (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hL : 241 ≤ L x)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hno9 : 9 ∉ Nat.digits 10 (rats (rats x)))
    (hflat : S (rats x) = 2 * S x)
    (hnu : S (rats (rats x)) + 9 * L x ≠ 2 * S (rats x))
    (hc1 : (Nat.digits 10 x).count 1 ≤ 16) :
    ¬ AlignedPair (rats (rats x)) := by
  intro hnext
  set ds := Nat.digits 10 x
  set es := Nat.digits 10 (rats x)
  have hlen_ds : ds.length = L x := rfl
  have hlen_dig : (Nat.digits 10 x).length = L x := rfl
  have hlen_es : es.length = L x := hL1
  have hlen_es_dig : (Nat.digits 10 (rats x)).length = L x := hL1
  change ds.count 1 ≤ 16 at hc1
  have ⟨hc0, _, _⟩ := aligned_flat_no_zero_no_one hx hL1 hL2
  have ⟨hdig_raw0, hcc0_eq⟩ := raw_digits_eq_addDigits hx
  have hraw0_len : L (x + Nat.ofDigits 10 ds.reverse) = L x := by
    unfold L; rw [hdig_raw0, hc0, if_pos rfl]; exact addDigits_length ds ds.reverse 0 (by simp)
  have hperm0 : es.Perm (addDigits ds ds.reverse 0).1 := by
    have hp := (@rats_digits_spec x).2.2.2.1 (hL1.trans hraw0_len.symm)
    rw [hdig_raw0, hc0, if_pos rfl] at hp; exact hp
  change S (rats x) + 9 * carryCount ds ds.reverse 0 = 2 * S x at hcc0_eq
  have hcc0 : carryCount ds ds.reverse 0 = 0 := by omega
  have hspec0 := addDigits_zero_carryCount_spec ds ds.reverse (by simp) hcc0
  have hcnt4_es : L x - 32 ≤ es.countP (fun d => decide (4 ≤ d)) := by
    rw [hperm0.countP_eq]
    have hlen_r : (addDigits ds ds.reverse 0).1.length = L x := by rw [addDigits_length _ _ 0 (by simp)]
    have h := list_countP_ge_of_slice (addDigits ds ds.reverse 0).1 (fun d => decide (4 ≤ d))
      16 (L x - 16) (by omega) (by omega) (fun j hj hj1 hj2 => by
        have hjl : j < ds.length := by omega
        rw [hspec0.2 j hjl, List.getElem_reverse]
        have ha : 2 ≤ ds[j]'hjl := descending_ge2_of_count_one hx.2.1 hx.2.2 j (by change j < ds.length - ds.count 1; omega)
        have hb : 2 ≤ ds[ds.length - 1 - j]'(by omega) := descending_ge2_of_count_one hx.2.1 hx.2.2 (ds.length - 1 - j) (by change ds.length - 1 - j < ds.length - ds.count 1; omega)
        simp only [decide_eq_true_eq]; omega)
    omega
  have hes_ge4 : ∀ (j : ℕ) (hj : j < es.length), j < L x - 32 → 4 ≤ es[j]'hj := by
    intro j hj hlt
    by_contra hgt
    have hcnt3 : es.length - j ≤ es.countP (fun d => decide (d ≤ 3)) := by
      have h := list_countP_ge_of_slice es (fun d => decide (d ≤ 3)) j es.length (by omega) le_rfl
        (fun i hi hij _ => by
          have hle : es[i]'hi ≤ es[j]'hj := by
            rcases eq_or_lt_of_le hij with rfl | hlt'
            · exact le_rfl
            · exact List.pairwise_iff_getElem.mp hx1.2.1 j i hj hi hlt'
          simp only [decide_eq_true_eq]; omega)
      omega
    have htot := list_length_eq_countP_le_add_ge es 3 4 rfl
    omega
  obtain ⟨q, hq1, hq2, hq, hql, _, _, hsum_le7, _, _, _, _, mid_res, hmid_len, hmid_get, hcountP_ge, _⟩ :=
    gain_nonunif_mid_decomp hx hx1 hL1 hL2 hno9 hnu
  change es[q]'hq + es[es.length - 1 - q]'hql ≤ 7 at hsum_le7
  have hq_le31 : q ≤ 31 := by
    by_contra hgt
    have ha := hes_ge4 q hq (by omega)
    have hb := hes_ge4 (es.length - 1 - q) hql (by omega)
    omega
  have hcnt8_mid : L x - 64 ≤ mid_res.countP (fun d => decide (8 ≤ d)) := by
    have h := list_countP_ge_of_slice mid_res (fun d => decide (8 ≤ d))
      (32 - (q + 1)) (L x - 32 - (q + 1)) (by omega) (by omega)
      (fun r hr hr1 hr2 => by
        rw [hmid_get r (by omega)]
        have ha : 4 ≤ (Nat.digits 10 (rats x))[q + 1 + r]'(by omega) := hes_ge4 (q + 1 + r) (by omega) (by omega)
        have hb : 4 ≤ (Nat.digits 10 (rats x))[(Nat.digits 10 (rats x)).length - 1 - (q + 1 + r)]'(by omega) :=
          hes_ge4 (es.length - 1 - (q + 1 + r)) (by omega) (by omega)
        simp only [decide_eq_true_eq]; omega)
    omega
  have hcnt8_x2 : L x - 64 ≤ (Nat.digits 10 (rats (rats x))).count 8 := by
    have hge := hcountP_ge (fun d => decide (8 ≤ d))
    have hle : (Nat.digits 10 (rats (rats x))).countP (fun d => decide (8 ≤ d)) ≤
        (Nat.digits 10 (rats (rats x))).count 8 := by
      rw [List.count_eq_countP]
      exact List.countP_mono_left (fun d hd h8 => by
        have hlt := Nat.digits_lt_base (by norm_num) hd
        have hne9 : d ≠ 9 := fun h => hno9 (h ▸ hd)
        simp only [decide_eq_true_eq, beq_iff_eq] at h8 ⊢; omega)
    omega
  have hx2 : RatsNormal (rats (rats x)) := rats_normal_of_pos hx1.1
  exact no_aligned_of_majority_eights hx2 hnext.2.1 hnext.2.2.1 hno9 (by omega)

theorem B_next_c12_le_4p_add_1 {x : ℕ} (hx : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hno9 : 9 ∉ Nat.digits 10 x) (hno9' : 9 ∉ Nat.digits 10 (rats (rats x)))
    (hflat_nu : S (rats x) ≠ 2 * S x)
    (hgain_nu : S (rats (rats x)) + 9 * L x ≠ 2 * S (rats x))
    (p : ℕ) (hcc : carryCount (Nat.digits 10 x) (Nat.digits 10 x).reverse 0 = L x - 2 * p) :
    (Nat.digits 10 (rats (rats x))).count 1 + (Nat.digits 10 (rats (rats x))).count 2 ≤ 4 * p + 1 := by
  obtain ⟨p0, hp1, hp2, hcc0, _, _, hno6_es, _, _, _, _, _, hL1p_ge5⟩ :=
    flat_nonunif_exact_structure hx hL1 hL2 hflat_nu
  have hp_eq : p0 = p := by omega
  subst p0
  have hspec0 := flat_nonunif_addDigits_spec hx hL1 hL2 p hp1 hp2 hcc0 hL1p_ge5
  have hno7_es := (gain_nonunif_missing_6_7_and_max_ge_8 hx hx1 hL1 hL2 hno9' hgain_nu).2.1
  set ds := Nat.digits 10 x
  set es := Nat.digits 10 (rats x)
  have hlen_ds : ds.length = L x := rfl
  have hlen_es : es.length = L x := hL1
  have hds_le8 : ∀ d ∈ ds, d ≤ 8 := fun d hd => by
    have hlt := Nat.digits_lt_base (by norm_num) hd
    have hne9 : d ≠ 9 := fun h => hno9 (h ▸ hd)
    omega
  have hcnt5_es : L x - 2 * p ≤ es.countP (fun d => decide (d ≤ 5)) := by
    have hperm0 : es.Perm (addDigits ds ds.reverse 0).1 := hspec0.1
    have hlen_res0 : (addDigits ds ds.reverse 0).1.length = L x := by rw [addDigits_length _ _ 0 (by simp)]
    rw [hperm0.countP_eq]
    have h := list_countP_ge_of_slice (addDigits ds ds.reverse 0).1 (fun d => decide (d ≤ 5))
      p (L x - p) (by omega) (by omega)
      (fun j hj h1 h2 => by
        have hjl : j < ds.length := by omega
        have heq : (addDigits ds ds.reverse 0).1[j]'hj =
            (ds[j]'hjl + ds[ds.length - 1 - j]'(by omega) + if j = p then 0 else 1) - 10 :=
          (hspec0.2.2.2.1 j (by change j < L x; omega) h1 (by change j ≤ L x - 1 - p; omega)).2
        have ha := hds_le8 _ (List.getElem_mem hjl)
        have hb := hds_le8 _ (List.getElem_mem (show ds.length - 1 - j < ds.length by omega))
        have hmem_es : (addDigits ds ds.reverse 0).1[j]'hj ∈ es := hperm0.mem_iff.mpr (List.getElem_mem hj)
        have hne6 : (addDigits ds ds.reverse 0).1[j]'hj ≠ 6 := fun h => hno6_es (h ▸ hmem_es)
        have hne7 : (addDigits ds ds.reverse 0).1[j]'hj ≠ 7 := fun h => hno7_es (h ▸ hmem_es)
        simp only [decide_eq_true_eq]
        split_ifs at heq <;> omega)
    omega
  obtain ⟨q, hq1, hq2, hq, _, hqm, _, _, _, hgap, _, hge2, _, _, _, _, hc12_le⟩ :=
    gain_nonunif_mid_decomp hx hx1 hL1 hL2 hno9' hgain_nu
  have hq_le_2p : q ≤ 2 * p := by
    by_contra hgt
    have hcnt6 : q ≤ es.countP (fun d => decide (6 ≤ d)) := by
      have h := list_countP_ge_of_slice es (fun d => decide (6 ≤ d)) 0 q (by omega) (by omega)
        (fun i hi _ hlt => by
          have hle : es[q - 1]'hqm ≤ es[i]'hi := by
            rcases eq_or_lt_of_le (show i ≤ q - 1 by omega) with rfl | hlt'
            · exact le_rfl
            · exact List.pairwise_iff_getElem.mp hx1.2.1 i (q - 1) hi hqm hlt'
          have hge2_q : 2 ≤ es[q]'hq := hge2 _ (List.getElem_mem hq)
          change es[q]'hq + 4 ≤ es[q - 1]'hqm at hgap
          simp only [decide_eq_true_eq]; omega)
      omega
    have htot := list_length_eq_countP_le_add_ge es 5 6 rfl
    omega
  omega

set_option maxHeartbeats 600000 in
/-- Strengthened `no_aligned_after_B_no_five_of_small_p` to `p ≤ 14` using `B_next_c12_le_4p_add_1`. -/
theorem no_aligned_after_B_no_five_of_p_le_14 {x : ℕ}
    (hx0 : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hx2 : RatsNormal (rats (rats x)))
    (hL : 241 ≤ L x)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hno9 : 9 ∉ Nat.digits 10 x)
    (hno9' : 9 ∉ Nat.digits 10 (rats (rats x)))
    (hno5 : 5 ∉ Nat.digits 10 x)
    (hflat_nu : S (rats x) ≠ 2 * S x)
    (hgain_nu : S (rats (rats x)) + 9 * L x ≠ 2 * S (rats x))
    (p : ℕ) (hcc : carryCount (Nat.digits 10 x) (Nat.digits 10 x).reverse 0 = L x - 2 * p)
    (hp_le : p ≤ 14)
    (hno9'' : 9 ∉ Nat.digits 10 (rats (rats (rats (rats x))))) :
    ¬ AlignedPair (rats (rats x)) := by
  intro hal'
  have hL3 : L (rats (rats (rats x))) = L x + 1 := by rw [hal'.2.1, hL2]
  have hL4 : L (rats (rats (rats (rats x)))) = L x + 2 := by rw [hal'.2.2.1, hL2]
  have hx3 : RatsNormal (rats (rats (rats x))) := rats_normal_of_pos hx2.1
  have hx4 : RatsNormal (rats (rats (rats (rats x)))) := rats_normal_of_pos hx3.1
  obtain ⟨p0, _, _, hcc0, hbal⟩ :=
    B_no_five_balanceDev_lower_bound hx0 hx1 hL1 hL2 hno9 hno9' hno5 hflat_nu hgain_nu
  have hp0_eq : p0 = p := by omega
  rw [hp0_eq] at hbal
  by_cases hflat' : S (rats (rats (rats x))) = 2 * S (rats (rats x))
  · by_cases hgain' : S (rats (rats (rats (rats x)))) + 9 * L (rats (rats x)) = 2 * S (rats (rats (rats x)))
    · exact no_U_after_B_no_five_of_small_p hx0 hx1 hx4 hL1 hL2 hL3 hL4 hno9 hno9' hno5
        hflat_nu hgain_nu p hcc (by omega) ⟨hflat', hgain'⟩
    · have hbd := no_gain_nonunif_of_nonneg_balance hx2 hx3 (by omega) (by omega) hno9'' hflat' (fun hu => hgain' hu.2)
      omega
  · by_cases hgain' : S (rats (rats (rats (rats x)))) + 9 * L (rats (rats x)) = 2 * S (rats (rats (rats x)))
    · have ⟨_, hc7', _, hno8', _⟩ :=
        B_no_five_to_flat_nonunif_structure hx0 hx1 hx2 hL1 hL2 hL3 hL4 hno5 hno9' hflat_nu hgain_nu hflat'
      have hc12_ub := B_next_c12_le_4p_add_1 hx0 hx1 hL1 hL2 hno9 hno9' hflat_nu hgain_nu p hcc
      set ds' := Nat.digits 10 (rats (rats x))
      set es' := Nat.digits 10 (rats (rats (rats x)))
      have hlen_ds' : ds'.length = L x + 1 := hL2
      have hlen_dig' : (Nat.digits 10 (rats (rats x))).length = L x + 1 := hL2
      have hlen_es' : es'.length = L x + 1 := hL3
      have hds'_le7 : ∀ d ∈ ds', d ≤ 7 := fun d hd => by
        have hlt := Nat.digits_lt_base (by norm_num) hd
        have h8 : d ≠ 8 := fun h => hno8' (h ▸ hd)
        have h9 : d ≠ 9 := fun h => hno9' (h ▸ hd)
        omega
      obtain ⟨p', hp'1, hp'2, hcc', hno3', _, _, _, _, _, _, _, hL1p'⟩ :=
        flat_nonunif_exact_structure hx2 (by rw [hL2, hL3]) (by rw [hL2, hL4]) hflat'
      have hspec' := flat_nonunif_addDigits_spec hx2 (by rw [hL2, hL3]) (by rw [hL2, hL4]) p' hp'1 hp'2 hcc' hL1p'
      have hsort_ds' : ds'.Pairwise (· ≥ ·) := hx2.2.1
      have hp'_le_c12 : p' ≤ ds'.count 1 + ds'.count 2 := by
        have hsum8 : ds'[p' - 1]'(by omega) + ds'[ds'.length - p']'(by omega) ≤ 8 :=
          (hspec'.2.2.2.2.1 (by omega) (by omega)).1
        have hge5_L1p : 5 ≤ ds'[ds'.length - 1 - p']'(by omega) := hL1p' (by omega)
        have hge5_p1 : 5 ≤ ds'[p' - 1]'(by omega) := by
          rcases eq_or_lt_of_le (show p' - 1 ≤ ds'.length - 1 - p' by omega) with heq | hlt
          · have : ds'[p' - 1]'(by omega) = ds'[ds'.length - 1 - p']'(by omega) := by congr 1
            omega
          · have := List.pairwise_iff_getElem.mp hsort_ds' (p' - 1) (ds'.length - 1 - p') (by omega) (by omega) hlt
            omega
        have hLp_le2 : ds'[ds'.length - p']'(by omega) ≤ 2 := by
          have hne3 : ds'[ds'.length - p']'(by omega) ≠ 3 := fun h => hno3' (h ▸ List.getElem_mem _)
          omega
        have hcnt2 : p' ≤ ds'.countP (fun d => decide (d ≤ 2)) := by
          have h := list_countP_ge_of_slice ds' (fun d => decide (d ≤ 2)) (ds'.length - p') ds'.length (by omega) le_rfl
            (fun j hj hge _ => by
              have hle : ds'[j]'hj ≤ ds'[ds'.length - p']'(by omega) := by
                rcases eq_or_lt_of_le hge with rfl | hlt
                · exact le_rfl
                · exact List.pairwise_iff_getElem.mp hsort_ds' (ds'.length - p') j (by omega) hj hlt
              simp only [decide_eq_true_eq]; omega)
          omega
        rw [list_countP_le2_eq_count1_add_count2 ds' hx2.2.2] at hcnt2
        exact hcnt2
      have hlt10_es' : ∀ d ∈ es', d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
      have hcc_sum' : S (rats (rats (rats (rats x)))) + 9 * carryCount es' es'.reverse 0 =
          2 * S (rats (rats (rats x))) := (raw_digits_eq_addDigits hx3).2
      have hcc_full' : carryCount es' es'.reverse 0 = es'.length := by omega
      have hspec_g' := addDigits_full_carryCount_spec es' es'.reverse 0 (by simp) hlt10_es'
        (fun d hd => hlt10_es' d (List.mem_reverse.mp hd)) (by omega) hcc_full'
      have hmid_ge : 10 ≤ es'[es'.length / 2]'(by omega) + es'[es'.length - 1 - es'.length / 2]'(by omega) + 1 := by
        have h := (hspec_g'.2 (es'.length / 2) (by omega)).1
        rw [List.getElem_reverse] at h
        split_ifs at h <;> omega
      exact F_no8_c7_le1_small_p_contra_core ds' es' (addDigits ds' ds'.reverse 0).1 p'
        hx2.2.1 hx3.2.1 (by omega) (addDigits_length _ _ 0 (by simp)) hspec'.1 hp'1 (by omega)
        hds'_le7 hc7' (fun j hj h1 h2 => (hspec'.2.2.2.1 j hj h1 h2).2) hmid_ge
    · exact no_B_after_B_no_five hx0 hx1 hx2 hx3 hL1 hL2 hL3 hL4 hno5 hno9' hno9''
        hflat_nu hgain_nu hflat' hgain'

set_option maxHeartbeats 600000 in
/-- On ANY B₅ step (5 ∈ x, flat_nu, gain_nu) with c₁(x) ≤ 3, x' cannot be flat-uniform (U or G),
and x' has no aligned successor (¬ AlignedPair (rats (rats (rats (rats x))))). -/
theorem B_five_of_c1_le_3_terminates {x : ℕ}
    (hx0 : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hx2 : RatsNormal (rats (rats x)))
    (hL : 241 ≤ L x)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hno9 : 9 ∉ Nat.digits 10 x)
    (hno9' : 9 ∉ Nat.digits 10 (rats (rats x)))
    (h5 : 5 ∈ Nat.digits 10 x)
    (hflat_nu : S (rats x) ≠ 2 * S x)
    (hgain_nu : S (rats (rats x)) + 9 * L x ≠ 2 * S (rats x))
    (hc1 : (Nat.digits 10 x).count 1 ≤ 3)
    (hal' : AlignedPair (rats (rats x)))
    (hno9'' : 9 ∉ Nat.digits 10 (rats (rats (rats (rats x)))))
    (hno9''' : 9 ∉ Nat.digits 10 (rats (rats (rats (rats (rats (rats x))))))) :
    S (rats (rats (rats x))) ≠ 2 * S (rats (rats x)) ∧
    ¬ AlignedPair (rats (rats (rats (rats x)))) := by
  have hL3 : L (rats (rats (rats x))) = L x + 1 := by rw [hal'.2.1, hL2]
  have hL4 : L (rats (rats (rats (rats x)))) = L x + 2 := by rw [hal'.2.2.1, hL2]
  have hx3 : RatsNormal (rats (rats (rats x))) := rats_normal_of_pos hx2.1
  have hx4 : RatsNormal (rats (rats (rats (rats x)))) := rats_normal_of_pos hx3.1
  obtain ⟨p, hp1, hp2, hcc, _, _, hno6_es, _, _, h8_of_5, _, _, hL1p_ge5⟩ :=
    flat_nonunif_exact_structure hx0 hL1 hL2 hflat_nu
  have hp_le3 : p ≤ 3 := by
    have := flat_nonunif_has_five_p_le_c1 hx0 hL1 hL2 hflat_nu h5 p hcc
    omega
  have h8_es : 8 ∈ Nat.digits 10 (rats x) := h8_of_5 h5
  have hc12' : (Nat.digits 10 (rats (rats x))).count 1 + (Nat.digits 10 (rats (rats x))).count 2 ≤ 13 := by
    have := B_next_c12_le_4p_add_1 hx0 hx1 hL1 hL2 hno9 hno9' hflat_nu hgain_nu p hcc
    omega
  -- Show x' cannot be flat-uniform (U or G): mid_res has >= L - 4p - 1 >= 228 digits >= 6!
  have hflat_nu' : S (rats (rats (rats x))) ≠ 2 * S (rats (rats x)) := by
    intro hflat_u'
    obtain ⟨q, hq1, hq2, hq, hql, hqm, hqr, hsum_le7, hsum_ge11, hgap, hdic, hge2,
      mid_res, hmid_len, hmid_get, hcountP_ge, _⟩ :=
      gain_nonunif_mid_decomp hx0 hx1 hL1 hL2 hno9' hgain_nu
    set es := Nat.digits 10 (rats x)
    have hlen_es : es.length = L x := hL1
    have hq_le6 : q ≤ 6 := by
      -- Reuse the same countP bound: es has >= L - 2p digits <= 5
      have hspec0 := flat_nonunif_addDigits_spec hx0 hL1 hL2 p hp1 hp2 hcc hL1p_ge5
      have hno7_es := (gain_nonunif_missing_6_7_and_max_ge_8 hx0 hx1 hL1 hL2 hno9' hgain_nu).2.1
      set ds := Nat.digits 10 x
      have hlen_ds : ds.length = L x := rfl
      have hds_le8 : ∀ d ∈ ds, d ≤ 8 := fun d hd => by
        have hlt := Nat.digits_lt_base (by norm_num) hd
        have hne9 : d ≠ 9 := fun h => hno9 (h ▸ hd)
        omega
      have hcnt5_es : L x - 2 * p ≤ es.countP (fun d => decide (d ≤ 5)) := by
        have hperm0 : es.Perm (addDigits ds ds.reverse 0).1 := hspec0.1
        have hlen_res0 : (addDigits ds ds.reverse 0).1.length = L x := by rw [addDigits_length _ _ 0 (by simp)]
        rw [hperm0.countP_eq]
        have h := list_countP_ge_of_slice (addDigits ds ds.reverse 0).1 (fun d => decide (d ≤ 5))
          p (L x - p) (by omega) (by omega)
          (fun j hj h1 h2 => by
            have hjl : j < ds.length := by omega
            have heq : (addDigits ds ds.reverse 0).1[j]'hj =
                (ds[j]'hjl + ds[ds.length - 1 - j]'(by omega) + if j = p then 0 else 1) - 10 :=
              (hspec0.2.2.2.1 j (by change j < L x; omega) h1 (by change j ≤ L x - 1 - p; omega)).2
            have ha := hds_le8 _ (List.getElem_mem hjl)
            have hb := hds_le8 _ (List.getElem_mem (show ds.length - 1 - j < ds.length by omega))
            have hmem_es : (addDigits ds ds.reverse 0).1[j]'hj ∈ es := hperm0.mem_iff.mpr (List.getElem_mem hj)
            have hne6 : (addDigits ds ds.reverse 0).1[j]'hj ≠ 6 := fun h => hno6_es (h ▸ hmem_es)
            have hne7 : (addDigits ds ds.reverse 0).1[j]'hj ≠ 7 := fun h => hno7_es (h ▸ hmem_es)
            simp only [decide_eq_true_eq]
            split_ifs at heq <;> omega)
        omega
      by_contra hgt
      have hcnt6 : q ≤ es.countP (fun d => decide (6 ≤ d)) := by
        have h := list_countP_ge_of_slice es (fun d => decide (6 ≤ d)) 0 q (by omega) (by omega)
          (fun i hi _ hlt => by
            have hle : es[q - 1]'hqm ≤ es[i]'hi := by
              rcases eq_or_lt_of_le (show i ≤ q - 1 by omega) with rfl | hlt'
              · exact le_rfl
              · exact List.pairwise_iff_getElem.mp hx1.2.1 i (q - 1) hi hqm hlt'
            have hge2_q : 2 ≤ es[q]'hq := hge2 _ (List.getElem_mem hq)
            change es[q]'hq + 4 ≤ es[q - 1]'hqm at hgap
            simp only [decide_eq_true_eq]; omega)
        omega
      have htot := list_length_eq_countP_le_add_ge es 5 6 rfl
      omega
    -- 8 ∈ es gives es[q-1] ≤ 8, hence 3 ≤ es[L-q], hence every mid_res[r] ≥ 6!
    have hqm_le8 : es[q - 1]'hqm ≤ 8 := by
      have hlt10_qm : es[q - 1]'hqm < 10 := Nat.digits_lt_base (by norm_num) (List.getElem_mem hqm)
      have hq_le5 : es[q]'hq ≤ 5 := by change es[q]'hq + 4 ≤ es[q - 1]'hqm at hgap; omega
      rcases hdic 8 h8_es with h1 | h2
      · change 8 ≤ es[q]'hq at h1; omega
      · change es[q - 1]'hqm ≤ 8 at h2; exact h2
    have hqr_ge3 : 3 ≤ es[es.length - q]'hqr := by
      change 11 ≤ es[q - 1]'hqm + es[es.length - q]'hqr at hsum_ge11
      omega
    have hlen_es_dig : (Nat.digits 10 (rats x)).length = L x := hL1
    have hcnt6_mid : L x - 2 * q - 1 ≤ mid_res.countP (fun d => decide (6 ≤ d)) := by
      have h := list_countP_ge_of_slice mid_res (fun d => decide (6 ≤ d)) 0 (L x - 2 * q - 1) (by omega) (by omega)
        (fun r hr _ hlt => by
          rw [hmid_get r (by omega)]
          have ha : (Nat.digits 10 (rats x))[(Nat.digits 10 (rats x)).length - q]'hqr ≤
              (Nat.digits 10 (rats x))[q + 1 + r]'(by omega) :=
            List.pairwise_iff_getElem.mp hx1.2.1 (q + 1 + r) ((Nat.digits 10 (rats x)).length - q) (by omega) hqr (by omega)
          have hb : (Nat.digits 10 (rats x))[(Nat.digits 10 (rats x)).length - q]'hqr ≤
              (Nat.digits 10 (rats x))[(Nat.digits 10 (rats x)).length - 1 - (q + 1 + r)]'(by omega) :=
            List.pairwise_iff_getElem.mp hx1.2.1 ((Nat.digits 10 (rats x)).length - 1 - (q + 1 + r)) ((Nat.digits 10 (rats x)).length - q) (by omega) hqr (by omega)
          have hqr3 : 3 ≤ (Nat.digits 10 (rats x))[(Nat.digits 10 (rats x)).length - q]'hqr := hqr_ge3
          simp only [decide_eq_true_eq]; omega)
      omega
    have hcnt6_x2 : L x - 2 * q - 1 ≤ (Nat.digits 10 (rats (rats x))).countP (fun d => decide (6 ≤ d)) :=
      le_trans hcnt6_mid (hcountP_ge _)
    -- Contradict flat_uniform_sum_upper_bound on x': 2 * S x' ≤ 9 * L x', while S x' ≥ 6 * (L x - 13)!
    have hsum_lb : 6 * (Nat.digits 10 (rats (rats x))).countP (fun d => decide (6 ≤ d)) ≤ S (rats (rats x)) := by
      have haux : ∀ l : List ℕ, 6 * l.countP (fun d => decide (6 ≤ d)) ≤ l.sum := by
        intro l; induction l with
        | nil => simp
        | cons d tl ih =>
          simp only [List.countP_cons, List.sum_cons, decide_eq_true_eq]
          split_ifs <;> omega
      exact haux (Nat.digits 10 (rats (rats x)))
    have hsum_ub := flat_uniform_sum_upper_bound (by rw [hL2, hL3]) hflat_u'
    omega
  refine ⟨hflat_nu', ?_⟩
  -- Now x' is F or B₀ with c₁(x') + c₂(x') ≤ 13!
  by_cases hgain' : S (rats (rats (rats (rats x)))) + 9 * L (rats (rats x)) = 2 * S (rats (rats (rats x)))
  · exact no_aligned_after_F_of_small_p hx2 hx3 hx4 (rats_normal_of_pos hx4.1)
      (by omega) (by rw [hL2, hL3]) (by rw [hL2, hL4]) hflat_nu' hgain' (by omega) hno9'''
  · have hno5' : 5 ∉ Nat.digits 10 (rats (rats x)) :=
      B_no_five_after_five hx0 hx1 hL1 hL2 hno9' hflat_nu hgain_nu h5
    obtain ⟨p', hp'1, hp'2, hcc', hno3', _, _, _, _, _, _, _, hL1p'⟩ :=
      flat_nonunif_exact_structure hx2 (by rw [hL2, hL3]) (by rw [hL2, hL4]) hflat_nu'
    have hspec' := flat_nonunif_addDigits_spec hx2 (by rw [hL2, hL3]) (by rw [hL2, hL4]) p' hp'1 hp'2 hcc' hL1p'
    let ds' := Nat.digits 10 (rats (rats x))
    have hlen_ds' : ds'.length = L x + 1 := hL2
    have hlen_dig' : (Nat.digits 10 (rats (rats x))).length = L x + 1 := hL2
    have hsort_ds' : ds'.Pairwise (· ≥ ·) := hx2.2.1
    have hp'_le13 : p' ≤ 13 := by
      have hsum8 : ds'[p' - 1]'(by omega) + ds'[ds'.length - p']'(by omega) ≤ 8 :=
        (hspec'.2.2.2.2.1 (by omega) (by omega)).1
      have hge5_L1p : 5 ≤ ds'[ds'.length - 1 - p']'(by omega) := hL1p' (by omega)
      have hge5_p1 : 5 ≤ ds'[p' - 1]'(by omega) := by
        rcases eq_or_lt_of_le (show p' - 1 ≤ ds'.length - 1 - p' by omega) with heq | hlt
        · have : ds'[p' - 1]'(by omega) = ds'[ds'.length - 1 - p']'(by omega) := by congr 1
          omega
        · have := List.pairwise_iff_getElem.mp hsort_ds' (p' - 1) (ds'.length - 1 - p') (by omega) (by omega) hlt
          omega
      have hLp_le2 : ds'[ds'.length - p']'(by omega) ≤ 2 := by
        have hne3 : ds'[ds'.length - p']'(by omega) ≠ 3 := fun h => hno3' (h ▸ List.getElem_mem _)
        omega
      have hcnt2 : p' ≤ ds'.countP (fun d => decide (d ≤ 2)) := by
        have h := list_countP_ge_of_slice ds' (fun d => decide (d ≤ 2)) (ds'.length - p') ds'.length (by omega) le_rfl
          (fun j hj hge _ => by
            have hle : ds'[j]'hj ≤ ds'[ds'.length - p']'(by omega) := by
              rcases eq_or_lt_of_le hge with rfl | hlt
              · exact le_rfl
              · exact List.pairwise_iff_getElem.mp hsort_ds' (ds'.length - p') j (by omega) hj hlt
            simp only [decide_eq_true_eq]; omega)
        omega
      rw [list_countP_le2_eq_count1_add_count2 ds' hx2.2.2] at hcnt2
      change ds'.count 1 + ds'.count 2 ≤ 13 at hc12'
      omega
    exact no_aligned_after_B_no_five_of_p_le_14 hx2 hx3 hx4 (by omega) (by omega) (by omega)
      hno9' hno9'' hno5' hflat_nu' hgain' p' hcc' (by omega) hno9'''

/-- On ANY B₅ step (5 ∈ x, flat_nu, gain_nu) with L x ≥ 241, x' CANNOT be U_maj or G_maj! -/
theorem no_maj_ones_after_B_five {x : ℕ}
    (hx0 : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hx2 : RatsNormal (rats (rats x))) (hx3 : RatsNormal (rats (rats (rats x))))
    (hL : 241 ≤ L x)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hL3 : L (rats (rats (rats x))) = L x + 1) (hL4 : L (rats (rats (rats (rats x)))) = L x + 2)
    (hno9' : 9 ∉ Nat.digits 10 (rats (rats x)))
    (hno9'' : 9 ∉ Nat.digits 10 (rats (rats (rats (rats x)))))
    (hflat_nu : S (rats x) ≠ 2 * S x)
    (hgain_nu : S (rats (rats x)) + 9 * L x ≠ 2 * S (rats x))
    (hflat_u' : S (rats (rats (rats x))) = 2 * S (rats (rats x))) :
    2 * (Nat.digits 10 (rats (rats x))).count 1 ≤ L (rats (rats x)) := by
  by_contra hmaj
  push_neg at hmaj
  have hc1_ge4 : 4 ≤ (Nat.digits 10 (rats (rats x))).count 1 := by omega
  have hc2_es_ge2 : 2 ≤ (Nat.digits 10 (rats x)).count 2 := by
    have h := (gain_nonunif_c1_le_twice_c2_and_twice_c8 hx0 hx1 hL1 hL2 hno9' hgain_nu).1
    omega
  obtain ⟨p, hp1, hp2, hcc, _, _, _, hp_le7, _, _, _, _, hL1p_ge5⟩ :=
    flat_nonunif_exact_structure hx0 hL1 hL2 hflat_nu
  have hspec0 := flat_nonunif_addDigits_spec hx0 hL1 hL2 p hp1 hp2 hcc hL1p_ge5
  set ds := Nat.digits 10 x
  set es := Nat.digits 10 (rats x)
  have hlen_ds : ds.length = L x := rfl
  have hlen_dig : (Nat.digits 10 x).length = L x := rfl
  have hsort_ds : ds.Pairwise (· ≥ ·) := hx0.2.1
  have hperm0 : es.Perm (addDigits ds ds.reverse 0).1 := hspec0.1
  have hlen_res0 : (addDigits ds ds.reverse 0).1.length = L x := by rw [addDigits_length _ _ 0 (by simp)]
  -- Every outer index j < p or j >= L - p outputs >= 6 (since ds[j] >= 5 or ds[L-1-j] >= 5, and other >= 1)
  have hge5_p1 : 5 ≤ ds[p - 1]'(by omega) := by
    have hge5_L1p : 5 ≤ ds[ds.length - 1 - p]'(by omega) := hL1p_ge5 (by omega)
    rcases eq_or_lt_of_le (show p - 1 ≤ ds.length - 1 - p by omega) with heq | hlt
    · have : ds[p - 1]'(by omega) = ds[ds.length - 1 - p]'(by omega) := by congr 1
      omega
    · have := List.pairwise_iff_getElem.mp hsort_ds (p - 1) (ds.length - 1 - p) (by omega) (by omega) hlt
      omega
  have houter_ge6 : ∀ (j : ℕ) (hj : j < L x), (j < p ∨ L x - p ≤ j) →
      6 ≤ (addDigits ds ds.reverse 0).1[j]'(by omega) := by
    intro j hj hcase
    rcases hcase with hlt | hge
    · have heq := (hspec0.2.2.1 j (by change j < L x; omega) hlt).2
      have ha : ds[p - 1]'(by omega) ≤ ds[j]'(by omega) := by
        rcases eq_or_lt_of_le (show j ≤ p - 1 by omega) with rfl | hlt'
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hsort_ds j (p - 1) (by omega) (by omega) hlt'
      have hb := hx0.2.2 _ (List.getElem_mem (show ds.length - 1 - j < ds.length by omega))
      change (addDigits ds ds.reverse 0).1[j]'(by omega) = ds[j]'(by omega) + ds[ds.length - 1 - j]'(by omega) at heq
      omega
    · by_cases hjeq : j = L x - p
      · subst hjeq
        have heq := (hspec0.2.2.2.2.1 (by omega) (by omega)).2
        have ha := hx0.2.2 _ (List.getElem_mem (show ds.length - p < ds.length by omega))
        change (addDigits ds ds.reverse 0).1[ds.length - p]'(by omega) =
          ds[ds.length - p]'(by omega) + ds[p - 1]'(by omega) + 1 at heq
        have hidx : ds.length - p = L x - p := by omega
        simp only [hidx] at heq
        omega
      · have heq := (hspec0.2.2.2.2.2 j (by change j < L x; omega) (by change L x - p < j; omega)).2
        have ha := hx0.2.2 _ (List.getElem_mem (show j < ds.length by omega))
        have hb : ds[p - 1]'(by omega) ≤ ds[ds.length - 1 - j]'(by omega) := by
          rcases eq_or_lt_of_le (show ds.length - 1 - j ≤ p - 1 by omega) with heq' | hlt'
          · have : ds[ds.length - 1 - j]'(by omega) = ds[p - 1]'(by omega) := by congr 1
            omega
          · exact List.pairwise_iff_getElem.mp hsort_ds (ds.length - 1 - j) (p - 1) (by omega) (by omega) hlt'
        change (addDigits ds ds.reverse 0).1[j]'(by omega) =
          ds[j]'(by omega) + ds[ds.length - 1 - j]'(by omega) at heq
        omega
  -- Since es.count 2 ≥ 2, res0.count 2 ≥ 2, so there is j₀ with p < j₀ ≤ L - 1 - p and res0[j₀] = 2!
  have hres0_c2 : 2 ≤ (addDigits ds ds.reverse 0).1.count 2 := by rw [← hperm0.count_eq]; exact hc2_es_ge2
  have hex_j0 : ∃ (j0 : ℕ) (hj0 : j0 < L x), p < j0 ∧ j0 ≤ L x - 1 - p ∧
      (addDigits ds ds.reverse 0).1[j0]'(by omega) = 2 := by
    by_contra hall
    push_neg at hall
    have hle1 : (addDigits ds ds.reverse 0).1.count 2 ≤ 1 := by
      have hne_p : ∀ (j : ℕ) (hj : j < (addDigits ds ds.reverse 0).1.length), j ≠ p →
          (addDigits ds ds.reverse 0).1[j]'hj ≠ 2 := by
        intro j hj hne
        by_cases h1' : j < p
        · have := houter_ge6 j (by omega) (Or.inl h1'); omega
        · by_cases h2' : j ≤ L x - 1 - p
          · exact hall j (by omega) (by omega) h2'
          · have := houter_ge6 j (by omega) (Or.inr (by omega)); omega
      have htake0 : ((addDigits ds ds.reverse 0).1.take p).count 2 = 0 := by
        rw [List.count_eq_zero]; intro hmem
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
        rw [List.getElem_take] at hget
        have hi' : i < p := by simp at hi; omega
        exact hne_p i (by omega) (by omega) hget
      have hdrop0 : ((addDigits ds ds.reverse 0).1.drop (p + 1)).count 2 = 0 := by
        rw [List.count_eq_zero]; intro hmem
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
        rw [List.getElem_drop] at hget
        have hi' : p + 1 + i < (addDigits ds ds.reverse 0).1.length := by simp at hi; omega
        exact hne_p (p + 1 + i) hi' (by omega) hget
      have hsplit : (addDigits ds ds.reverse 0).1 =
          (addDigits ds ds.reverse 0).1.take p ++
          (addDigits ds ds.reverse 0).1[p]'(by omega) :: (addDigits ds ds.reverse 0).1.drop (p + 1) := by
        rw [← List.drop_eq_getElem_cons (show p < (addDigits ds ds.reverse 0).1.length by omega),
            List.take_append_drop]
      conv_lhs => rw [hsplit]
      rw [List.count_append, List.count_cons, htake0, hdrop0]
      split_ifs <;> omega
    omega
  obtain ⟨j0, hj0, hgt_p, hle_L1p, hres_j0⟩ := hex_j0
  -- At j0 > p, ds[j0] + ds[L-1-j0] = 11, and both are in {5,6,7}
  have hds_mid_le7 : ∀ (k : ℕ) (hk : k < ds.length), p ≤ k → ds[k]'hk ≤ 7 := by
    intro k hk hpk
    have h7 : ds[p - 1]'(by omega) ≤ 7 := hp_le7 (by omega)
    have := List.pairwise_iff_getElem.mp hsort_ds (p - 1) k (by omega) hk (by omega)
    omega
  have hds_mid_ge5 : ∀ (k : ℕ) (hk : k < ds.length), k ≤ ds.length - 1 - p → 5 ≤ ds[k]'hk := by
    intro k hk hkp
    have h5 : 5 ≤ ds[ds.length - 1 - p]'(by omega) := hL1p_ge5 (by omega)
    rcases eq_or_lt_of_le hkp with rfl | hlt
    · exact h5
    · have := List.pairwise_iff_getElem.mp hsort_ds k (ds.length - 1 - p) hk (by omega) hlt
      omega
  have hsum_j0 : ds[j0]'(by omega) + ds[ds.length - 1 - j0]'(by omega) = 11 := by
    have heq := (hspec0.2.2.2.1 j0 (by change j0 < L x; omega) (by omega) (by change j0 ≤ L x - 1 - p; omega)).2
    have hne : j0 ≠ p := by omega
    simp only [if_neg hne] at heq
    change (addDigits ds ds.reverse 0).1[j0]'(by omega) =
      ds[j0]'(by omega) + ds[ds.length - 1 - j0]'(by omega) + 1 - 10 at heq
    omega
  -- By symmetry, let a = min j0 (L-1-j0), b = max j0 (L-1-j0); then ds[a] = 6 and ds[b] = 5!
  have hmid_le3 : ∀ (k : ℕ) (hk : k < L x), p ≤ k → k ≤ L x - 1 - p →
      (addDigits ds ds.reverse 0).1[k]'(by omega) ≤ 3 := by
    intro k hk hk1 hk2
    have heq := (hspec0.2.2.2.1 k (by change k < L x; omega) hk1 (by change k ≤ L x - 1 - p; omega)).2
    change (addDigits ds ds.reverse 0).1[k]'(by omega) =
      (ds[k]'(by omega) + ds[ds.length - 1 - k]'(by omega) + if k = p then 0 else 1) - 10 at heq
    have hge_ds : ∀ i j (hi : i < ds.length) (hj : j < ds.length), i ≤ j → ds[j]'hj ≤ ds[i]'hi := by
      intro i j hi hj hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hsort_ds i j hi hj hlt
    have ha7 := hds_mid_le7 k (by omega) hk1
    have hb7 := hds_mid_le7 (ds.length - 1 - k) (by omega) (by omega)
    have ha5 := hds_mid_ge5 j0 (by omega) (by omega)
    have hb5 := hds_mid_ge5 (ds.length - 1 - j0) (by omega) (by omega)
    -- Case split on whether j0 ≤ L - 1 - j0
    by_cases hsym : j0 ≤ ds.length - 1 - j0
    · have hds_a : ds[j0]'(by omega) = 6 := by
        have := hge_ds j0 (ds.length - 1 - j0) (by omega) (by omega) hsym; omega
      have hds_b : ds[ds.length - 1 - j0]'(by omega) = 5 := by omega
      by_cases h1 : k ≤ j0
      · have := hge_ds (ds.length - 1 - j0) (ds.length - 1 - k) (by omega) (by omega) (by omega)
        split_ifs at heq <;> omega
      · by_cases h2 : k < ds.length - 1 - j0
        · have h1' := hge_ds j0 k (by omega) (by omega) (by omega)
          have h2' := hge_ds j0 (ds.length - 1 - k) (by omega) (by omega) (by omega)
          split_ifs at heq <;> omega
        · have := hge_ds (ds.length - 1 - j0) k (by omega) (by omega) (by omega)
          split_ifs at heq <;> omega
    · have hds_a : ds[ds.length - 1 - j0]'(by omega) = 6 := by
        have := hge_ds (ds.length - 1 - j0) j0 (by omega) (by omega) (by omega); omega
      have hds_b : ds[j0]'(by omega) = 5 := by omega
      by_cases h1 : k ≤ ds.length - 1 - j0
      · have := hge_ds j0 (ds.length - 1 - k) (by omega) (by omega) (by omega)
        split_ifs at heq <;> omega
      · by_cases h2 : k < j0
        · have h1' := hge_ds (ds.length - 1 - j0) k (by omega) (by omega) (by omega)
          have h2' := hge_ds (ds.length - 1 - j0) (ds.length - 1 - k) (by omega) (by omega) (by omega)
          split_ifs at heq <;> omega
        · have := hge_ds j0 k (by omega) (by omega) (by omega)
          split_ifs at heq <;> omega
  -- Hence 4 ∉ es and 5 ∉ es!
  have hno45 : 4 ∉ es ∧ 5 ∉ es := by
    constructor <;> intro hmem <;>
    · have hmem_r := hperm0.mem_iff.mp hmem
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem_r
      by_cases h1 : k < p
      · have := houter_ge6 k (by omega) (Or.inl h1); omega
      · by_cases h2 : k ≤ L x - 1 - p
        · have := hmid_le3 k (by omega) (by omega) h2; omega
        · have := houter_ge6 k (by omega) (Or.inr (by omega)); omega
  have hno8' : 8 ∉ Nat.digits 10 (rats (rats x)) :=
    (gain_nonunif_gt3_structure hx0 hx1 hL1 hL2 hno9' hgain_nu hc1_ge4).2 hno45.1 hno45.2
  by_cases hgain' : S (rats (rats (rats (rats x)))) + 9 * L (rats (rats x)) = 2 * S (rats (rats (rats x)))
  · have := no_U_maj_of_no_8 hx2 hx3 (by omega) (by omega) hno8' hno9' ⟨hflat_u', hgain'⟩
    omega
  · exact no_G_maj1_of_no_8 hx2 hx3 (by omega) (by omega) hflat_u' hgain' hno8' hno9' hno9'' (by omega)



private lemma count1_le_of_pair_sum10 :
    ∀ (r l₁ l₂ : List ℕ) (hr : r.length = l₁.length) (hl : l₂.length = l₁.length),
      (∀ d ∈ l₁, d ≠ 0 ∧ d ≠ 1 ∧ d ≠ 4 ∧ d ≠ 5 ∧ d ≠ 6) →
      (∀ d ∈ l₂, d ≠ 0 ∧ d ≠ 1 ∧ d ≠ 4 ∧ d ≠ 5 ∧ d ≠ 6) →
      (∀ (j : ℕ) (hj : j < l₁.length), r[j]'(hr.symm ▸ hj) = 1 → l₁[j]'hj + l₂[j]'(hl.symm ▸ hj) = 10) →
      r.count 1 ≤ l₁.count 2 + l₁.count 7 + l₂.count 2 + l₂.count 7
  | [], [], [], _, _, _, _, _ => by simp
  | a :: r, x :: l₁, y :: l₂, hr, hl, h1, h2, hp => by
    have hr' : r.length = l₁.length := by simp at hr; exact hr
    have hl' : l₂.length = l₁.length := by simp at hl; exact hl
    have ih := count1_le_of_pair_sum10 r l₁ l₂ hr' hl'
      (fun d hd => h1 d (by simp [hd])) (fun d hd => h2 d (by simp [hd]))
      (fun j hj ha => hp (j + 1) (by simp; omega) ha)
    have h0 := fun ha => hp 0 (by simp) ha
    have hx := h1 x (by simp)
    have hy := h2 y (by simp)
    simp only [List.count_cons, beq_iff_eq]
    by_cases ha : a = 1
    · have hxy : x + y = 10 := h0 ha
      have hmem : x = 2 ∨ x = 7 ∨ y = 2 ∨ y = 7 := by omega
      rcases hmem with rfl | rfl | rfl | rfl <;> (split_ifs <;> omega)
    · split_ifs <;> omega
  | [], _ :: _, _, hr, _, _, _, _ => by simp at hr
  | _ :: _, [], _, hr, _, _, _, _ => by simp at hr
  | _ :: _, _ :: _, [], _, hl, _, _, _ => by simp at hl


set_option maxHeartbeats 600000 in
private lemma F_of_c1_le_3_caseB_c1_le_16 {x : ℕ}
    (hx0 : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hx2 : RatsNormal (rats (rats x)))
    (hL : 241 ≤ L x)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hc1 : (Nat.digits 10 x).count 1 ≤ 3)
    (hflat_nu : S (rats x) ≠ 2 * S x)
    (hgain_u : S (rats (rats x)) + 9 * L x = 2 * S (rats x))
    (p : ℕ) (hp1 : 1 ≤ p) (hp2 : 2 * p + 1 ≤ L x)
    (hcc : carryCount (Nat.digits 10 x) (Nat.digits 10 x).reverse 0 = L x - 2 * p)
    (hL1p_ge5 : ∀ h : (Nat.digits 10 x).length - 1 - p < (Nat.digits 10 x).length,
      5 ≤ (Nat.digits 10 x)[(Nat.digits 10 x).length - 1 - p]'h)
    (hp_gt : (Nat.digits 10 x).count 1 < p) :
    (Nat.digits 10 (rats (rats x))).count 1 ≤ 16 := by
  set ds := Nat.digits 10 x with hds
  set es := Nat.digits 10 (rats x) with hes
  set ds' := Nat.digits 10 (rats (rats x)) with hds'
  have hspec0 := flat_nonunif_addDigits_spec hx0 hL1 hL2 p hp1 hp2 hcc hL1p_ge5
  have hres0_len : (addDigits ds ds.reverse 0).1.length = L x := by
    rw [addDigits_length _ _ 0 (by simp)]
  have hperm0 : es.Perm (addDigits ds ds.reverse 0).1 := hspec0.1
  have hs0_lt : ∀ (j : ℕ) (hj : j < ds.length), j < p →
      (addDigits ds ds.reverse 0).1[j]'(by rw [hres0_len]; exact hj) = ds[j]'hj + ds[ds.length - 1 - j]'(by omega) :=
    fun j hj h => (hspec0.2.2.1 j hj h).2
  have hs0_mid : ∀ (j : ℕ) (hj : j < ds.length), p ≤ j → j ≤ ds.length - 1 - p →
      (addDigits ds ds.reverse 0).1[j]'(by rw [hres0_len]; exact hj) =
        (ds[j]'hj + ds[ds.length - 1 - j]'(by omega) + if j = p then 0 else 1) - 10 :=
    fun j hj h1 h2 => (hspec0.2.2.2.1 j hj h1 h2).2
  have hs0_Lp_sum : ds[p - 1]'(by change p - 1 < L x; omega) + ds[ds.length - p]'(by change L x - p < L x; omega) ≤ 8 :=
    (hspec0.2.2.2.2.1 (by change p - 1 < L x; omega) (by change L x - p < L x; omega)).1
  have hs0_Lp_eq : (addDigits ds ds.reverse 0).1[ds.length - p]'(by rw [hres0_len]; change L x - p < L x; omega) =
      ds[ds.length - p]'(by change L x - p < L x; omega) + ds[p - 1]'(by change p - 1 < L x; omega) + 1 :=
    (hspec0.2.2.2.2.1 (by change p - 1 < L x; omega) (by change L x - p < L x; omega)).2
  have hs0_gt : ∀ (j : ℕ) (hj : j < ds.length), ds.length - p < j →
      (addDigits ds ds.reverse 0).1[j]'(by rw [hres0_len]; exact hj) = ds[j]'hj + ds[ds.length - 1 - j]'(by omega) :=
    fun j hj h => (hspec0.2.2.2.2.2 j hj h).2
  clear hspec0
  have hsort_ds : ds.Pairwise (· ≥ ·) := hx0.2.1
  have hlen_ds : ds.length = L x := rfl
  have hlen_es : es.length = L x := hL1
  have hlen_ds' : ds'.length = L x + 1 := hL2
  have hlt10_es : ∀ d ∈ es, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hcc_sum1 : S (rats (rats x)) + 9 * carryCount es es.reverse 0 = 2 * S (rats x) :=
    (raw_digits_eq_addDigits hx1).2
  have hcc_full : carryCount es es.reverse 0 = es.length := by omega
  have hspec1 := addDigits_full_carryCount_spec es es.reverse 0 (by simp) hlt10_es
    (fun d hd => hlt10_es d (List.mem_reverse.mp hd)) (by omega) hcc_full
  have hperm1 := (gain_step_raw_perm hx1 hL1 hL2).2.1
  have hge_ds : ∀ (i j : ℕ) (hi : i < ds.length) (hj : j < ds.length), i ≤ j → ds[j]'hj ≤ ds[i]'hi := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsort_ds i j hi hj hlt
  have hno5 : 5 ∉ ds := fun h5 => by
    have := flat_nonunif_has_five_p_le_c1 hx0 hL1 hL2 hflat_nu h5 p hcc
    rw [← hds] at this
    omega
  have hLp_ge2 : 2 ≤ ds[ds.length - p]'(by omega) := by
    by_contra hlt; push Not at hlt
    have hcnt : p ≤ ds.count 1 := by
      rw [List.count_eq_countP]
      have h := list_countP_ge_of_slice ds (fun d => d == 1) (ds.length - p) ds.length (by omega) le_rfl
        (fun j hj hge _ => by
          have hle := hge_ds (ds.length - p) j (by omega) hj hge
          have hpos := hx0.2.2 _ (List.getElem_mem hj)
          simp only [beq_iff_eq]; omega)
      omega
    omega
  have hsum8 : ds[p - 1]'(by omega) + ds[ds.length - p]'(by omega) ≤ 8 := hs0_Lp_sum
  have hp1_le6 : ds[p - 1]'(by omega) ≤ 6 := by omega
  have hL1p_ge6 : 6 ≤ ds[ds.length - 1 - p]'(by omega) := by
    have h5 := hL1p_ge5 (by omega)
    have hne5 : ds[ds.length - 1 - p]'(by omega) ≠ 5 := fun h => hno5 (h ▸ List.getElem_mem _)
    omega
  have hmid_eq6 : ∀ (j : ℕ) (hj : j < ds.length), p ≤ j → j ≤ ds.length - 1 - p → ds[j]'hj = 6 := by
    intro j hj h1 h2
    have hle := hge_ds (p - 1) j (by omega) hj (by omega)
    have hge := hge_ds j (ds.length - 1 - p) hj (by omega) h2
    omega
  have hres0_forbid : ∀ d ∈ (addDigits ds ds.reverse 0).1, d ≠ 0 ∧ d ≠ 1 ∧ d ≠ 4 ∧ d ≠ 5 ∧ d ≠ 6 := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    have hj' : j < ds.length := by omega
    by_cases h1 : j < p
    · have heq := hs0_lt j hj' h1
      have hge6 : 6 ≤ ds[j]'hj' := le_trans hL1p_ge6 (hge_ds j (ds.length - 1 - p) hj' (by omega) (by omega))
      have hpos : 1 ≤ ds[ds.length - 1 - j]'(by omega) := hx0.2.2 _ (List.getElem_mem _)
      omega
    · by_cases h2 : j ≤ ds.length - 1 - p
      · have heq := hs0_mid j hj' (by omega) h2
        have hd1 := hmid_eq6 j hj' (by omega) h2
        have hd2 := hmid_eq6 (ds.length - 1 - j) (by omega) (by omega) (by omega)
        split_ifs at heq <;> omega
      · by_cases h3 : j = ds.length - p
        · have heq := hs0_Lp_eq
          have hge6 : 6 ≤ ds[p - 1]'(by omega) := le_trans hL1p_ge6 (hge_ds (p - 1) (ds.length - 1 - p) (by omega) (by omega) (by omega))
          have hpos : 1 ≤ ds[ds.length - p]'(by omega) := hx0.2.2 _ (List.getElem_mem _)
          subst h3; omega
        · have heq := hs0_gt j hj' (by omega)
          have hge6 : 6 ≤ ds[ds.length - 1 - j]'(by omega) :=
            le_trans hL1p_ge6 (hge_ds (ds.length - 1 - j) (ds.length - 1 - p) (by omega) (by omega) (by omega))
          have hpos : 1 ≤ ds[j]'hj' := hx0.2.2 _ (List.getElem_mem _)
          omega
  have hes_forbid : ∀ d ∈ es, d ≠ 0 ∧ d ≠ 1 ∧ d ≠ 4 ∧ d ≠ 5 ∧ d ≠ 6 :=
    fun d hd => hres0_forbid d (hperm0.mem_iff.mp hd)
  have hres0_c2 : (addDigits ds ds.reverse 0).1.count 2 ≤ 1 := by
    have hne_p : ∀ (j : ℕ) (hj : j < (addDigits ds ds.reverse 0).1.length), j ≠ p →
        (addDigits ds ds.reverse 0).1[j]'hj ≠ 2 := by
      intro j hj hne
      have hj' : j < ds.length := by omega
      by_cases h1 : j < p
      · have heq := hs0_lt j hj' h1
        have hge6 := le_trans hL1p_ge6 (hge_ds j (ds.length - 1 - p) hj' (by omega) (by omega))
        have hpos := hx0.2.2 _ (List.getElem_mem (show ds.length - 1 - j < ds.length by omega))
        omega
      · by_cases h2 : j ≤ ds.length - 1 - p
        · have heq := hs0_mid j hj' (by omega) h2
          have hd1 := hmid_eq6 j hj' (by omega) h2
          have hd2 := hmid_eq6 (ds.length - 1 - j) (by omega) (by omega) (by omega)
          rw [if_neg hne] at heq; omega
        · by_cases h3 : j = ds.length - p
          · have heq := hs0_Lp_eq
            have hge6 := le_trans hL1p_ge6 (hge_ds (p - 1) (ds.length - 1 - p) (by omega) (by omega) (by omega))
            have hpos := hx0.2.2 _ (List.getElem_mem (show ds.length - p < ds.length by omega))
            subst h3; omega
          · have heq := hs0_gt j hj' (by omega)
            have hge6 := le_trans hL1p_ge6 (hge_ds (ds.length - 1 - j) (ds.length - 1 - p) (by omega) (by omega) (by omega))
            have hpos := hx0.2.2 _ (List.getElem_mem hj')
            omega
    have htake0 : ((addDigits ds ds.reverse 0).1.take p).count 2 = 0 := by
      rw [List.count_eq_zero]; intro hmem
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
      rw [List.getElem_take] at hget
      exact hne_p i (by simp at hi; omega) (by simp at hi; omega) hget
    have hdrop0 : ((addDigits ds ds.reverse 0).1.drop (p + 1)).count 2 = 0 := by
      rw [List.count_eq_zero]; intro hmem
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
      rw [List.getElem_drop] at hget
      exact hne_p (p + 1 + i) (by simp at hi; omega) (by omega) hget
    have hsplit : (addDigits ds ds.reverse 0).1 =
        (addDigits ds ds.reverse 0).1.take p ++
        (addDigits ds ds.reverse 0).1[p]'(by omega) :: (addDigits ds ds.reverse 0).1.drop (p + 1) := by
      rw [← List.drop_eq_getElem_cons (show p < (addDigits ds ds.reverse 0).1.length by omega),
          List.take_append_drop]
    conv_lhs => rw [hsplit]
    rw [List.count_append, List.count_cons, htake0, hdrop0]
    split_ifs <;> omega
  have hds_ge2_of_lt : ∀ (i : ℕ) (hi : i < ds.length), i < ds.length - 3 → 2 ≤ ds[i]'hi := by
    intro i hi hlt
    by_contra hlt2; push Not at hlt2
    have hcnt : 4 ≤ ds.count 1 := by
      rw [List.count_eq_countP]
      have h := list_countP_ge_of_slice ds (fun d => d == 1) (ds.length - 4) ds.length (by omega) le_rfl
        (fun j hj hge _ => by
          have hle := hge_ds i j hi hj (by omega)
          have hpos := hx0.2.2 _ (List.getElem_mem hj)
          simp only [beq_iff_eq]; omega)
      omega
    omega
  have hres0_c7 : (addDigits ds ds.reverse 0).1.count 7 ≤ 6 := by
    have hmid_ne7 : ∀ (j : ℕ) (hj : j < (addDigits ds ds.reverse 0).1.length),
        3 ≤ j → j < ds.length - 3 → (addDigits ds ds.reverse 0).1[j]'hj ≠ 7 := by
      intro j hj hlo hhi
      have hj' : j < ds.length := by omega
      by_cases h1 : j < p
      · have heq := hs0_lt j hj' h1
        have hge6 := le_trans hL1p_ge6 (hge_ds j (ds.length - 1 - p) hj' (by omega) (by omega))
        have hge2 := hds_ge2_of_lt (ds.length - 1 - j) (by omega) (by omega)
        omega
      · by_cases h2 : j ≤ ds.length - 1 - p
        · have heq := hs0_mid j hj' (by omega) h2
          have hd1 := hmid_eq6 j hj' (by omega) h2
          have hd2 := hmid_eq6 (ds.length - 1 - j) (by omega) (by omega) (by omega)
          split_ifs at heq <;> omega
        · by_cases h3 : j = ds.length - p
          · have heq := hs0_Lp_eq
            have hge6 := le_trans hL1p_ge6 (hge_ds (p - 1) (ds.length - 1 - p) (by omega) (by omega) (by omega))
            have hge2 := hds_ge2_of_lt (ds.length - p) (by omega) (by omega)
            subst h3; omega
          · have heq := hs0_gt j hj' (by omega)
            have hge6 := le_trans hL1p_ge6 (hge_ds (ds.length - 1 - j) (ds.length - 1 - p) (by omega) (by omega) (by omega))
            have hge2 := hds_ge2_of_lt j hj' hhi
            omega
    have hmid0 : (((addDigits ds ds.reverse 0).1.drop 3).take (ds.length - 6)).count 7 = 0 := by
      rw [List.count_eq_zero]; intro hmem
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
      rw [List.getElem_take, List.getElem_drop] at hget
      have hi' : i < ds.length - 6 := by simp at hi; omega
      exact hmid_ne7 (3 + i) (by omega) (by omega) (by omega) hget
    have hsp1 : (addDigits ds ds.reverse 0).1 =
        (addDigits ds ds.reverse 0).1.take 3 ++ (addDigits ds ds.reverse 0).1.drop 3 :=
      (List.take_append_drop 3 _).symm
    have hsp2 : (addDigits ds ds.reverse 0).1.drop 3 =
        ((addDigits ds ds.reverse 0).1.drop 3).take (ds.length - 6) ++
        ((addDigits ds ds.reverse 0).1.drop 3).drop (ds.length - 6) :=
      (List.take_append_drop (ds.length - 6) _).symm
    have hc_le_len : ∀ l : List ℕ, l.count 7 ≤ l.length := fun l => List.count_le_length
    have hlen1 : ((addDigits ds ds.reverse 0).1.take 3).length ≤ 3 := by simp
    have hlen3 : (((addDigits ds ds.reverse 0).1.drop 3).drop (ds.length - 6)).length ≤ 3 := by
      simp; omega
    conv_lhs => rw [hsp1, hsp2]
    rw [List.count_append, List.count_append, hmid0]
    have := hc_le_len ((addDigits ds ds.reverse 0).1.take 3)
    have := hc_le_len (((addDigits ds ds.reverse 0).1.drop 3).drop (ds.length - 6))
    omega
  have hes_c2 : es.count 2 ≤ 1 := by rw [hperm0.count_eq]; exact hres0_c2
  have hes_c7 : es.count 7 ≤ 6 := by rw [hperm0.count_eq]; exact hres0_c7
  have hres1_len : (addDigits es es.reverse 0).1.length = es.length :=
    addDigits_length _ _ 0 (by simp)
  have htail_le : ((addDigits es es.reverse 0).1.drop 1).count 1 ≤
      (es.drop 1).count 2 + (es.drop 1).count 7 + (es.reverse.drop 1).count 2 + (es.reverse.drop 1).count 7 :=
    count1_le_of_pair_sum10 _ _ _ (by simp [hres1_len]) (by simp)
      (fun d hd => hes_forbid d (List.mem_of_mem_drop hd))
      (fun d hd => hes_forbid d (List.mem_reverse.mp (List.mem_of_mem_drop hd)))
      (fun j hj h1 => by
        rw [List.getElem_drop] at h1
        rw [List.getElem_drop, List.getElem_drop]
        have hj' : 1 + j < es.length := by simp at hj; omega
        have heq := (hspec1.2 (1 + j) hj').2
        rw [if_neg (by omega)] at heq
        omega)
  have hdrop_le : ∀ (l : List ℕ) (d : ℕ), (l.drop 1).count d ≤ l.count d := by
    intro l d
    have := List.count_append (a := d) (l₁ := l.take 1) (l₂ := l.drop 1)
    rw [List.take_append_drop] at this; omega
  have hrev_eq : ∀ d : ℕ, es.reverse.count d = es.count d := fun d => List.count_reverse
  have hres1_le15 : (addDigits es es.reverse 0).1.count 1 ≤ 15 := by
    have hsp := List.count_append (a := 1) (l₁ := (addDigits es es.reverse 0).1.take 1)
      (l₂ := (addDigits es es.reverse 0).1.drop 1)
    rw [List.take_append_drop] at hsp
    have htake_le : ((addDigits es es.reverse 0).1.take 1).count 1 ≤ 1 :=
      le_trans List.count_le_length (by simp)
    have := hdrop_le es 2; have := hdrop_le es 7
    have := hdrop_le es.reverse 2; have := hdrop_le es.reverse 7
    have := hrev_eq 2; have := hrev_eq 7
    omega
  have hds'_c1 : ds'.count 1 = (addDigits es es.reverse 0).1.count 1 + 1 := by
    rw [hds', hperm1.count_eq, List.count_append]; simp [← hes]
  omega

/-- On a core-aligned `F` step with `c₁(x) ≤ 3`, if `x' = rats (rats x)` is also aligned
(with `9 ∉ x''`), then `c₁(x') ≤ 16`. -/
theorem F_of_c1_le_3_next_c1_le_16 {x : ℕ}
    (hx0 : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hx2 : RatsNormal (rats (rats x))) (hx3 : RatsNormal (rats (rats (rats x))))
    (hL : 241 ≤ L x)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hno9'' : 9 ∉ Nat.digits 10 (rats (rats (rats (rats x)))))
    (hc1 : (Nat.digits 10 x).count 1 ≤ 3)
    (hflat_nu : S (rats x) ≠ 2 * S x)
    (hgain_u : S (rats (rats x)) + 9 * L x = 2 * S (rats x))
    (hal' : AlignedPair (rats (rats x))) :
    (Nat.digits 10 (rats (rats x))).count 1 ≤ 16 := by
  have hL3 : L (rats (rats (rats x))) = L x + 1 := by rw [hal'.2.1, hL2]
  have hL4 : L (rats (rats (rats (rats x)))) = L x + 2 := by rw [hal'.2.2.1, hL2]
  obtain ⟨p, hp1, hp2, hcc, _, _, _, hp_le7, _, _, _, _, hL1p_ge5⟩ :=
    flat_nonunif_exact_structure hx0 hL1 hL2 hflat_nu
  by_cases hp_le : p ≤ (Nat.digits 10 x).count 1
  · exfalso
    have hspec0 := flat_nonunif_addDigits_spec hx0 hL1 hL2 p hp1 hp2 hcc hL1p_ge5
    have hlt10_es : ∀ d ∈ Nat.digits 10 (rats x), d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
    have hcc_sum1 : S (rats (rats x)) + 9 * carryCount (Nat.digits 10 (rats x)) (Nat.digits 10 (rats x)).reverse 0 = 2 * S (rats x) :=
      (raw_digits_eq_addDigits hx1).2
    have hcc_full : carryCount (Nat.digits 10 (rats x)) (Nat.digits 10 (rats x)).reverse 0 = (Nat.digits 10 (rats x)).length := by
      change carryCount (Nat.digits 10 (rats x)) (Nat.digits 10 (rats x)).reverse 0 = L (rats x); omega
    have hspec1 := addDigits_full_carryCount_spec (Nat.digits 10 (rats x)) (Nat.digits 10 (rats x)).reverse 0
      (by simp) hlt10_es (fun d hd => hlt10_es d (List.mem_reverse.mp hd)) (by omega) hcc_full
    have hperm1 := (gain_step_raw_perm hx1 hL1 hL2).2.1
    have hmaj' : L (rats (rats x)) < 2 * (Nat.digits 10 (rats (rats x))).count 1 := by
      have h := F_small_p_next_majority_ones_core (Nat.digits 10 x) (Nat.digits 10 (rats x))
        (Nat.digits 10 (rats (rats x)))
        (addDigits (Nat.digits 10 x) (Nat.digits 10 x).reverse 0).1
        (addDigits (Nat.digits 10 (rats x)) (Nat.digits 10 (rats x)).reverse 0).1 p
        hx0.2.1 hx0.2.2 hx1.2.1 hx2.2.2 hL1 (addDigits_length _ _ 0 (by simp))
        (addDigits_length _ _ 0 (by simp)) hspec0.1 hperm1 hp1 (by change 8 * p + 2 < L x; omega)
        hp_le7 (fun j hj h1 h2 => (hspec0.2.2.2.1 j hj h1 h2).2)
        (fun j hj => by have hh := (hspec1.2 j hj).2; rw [List.getElem_reverse] at hh; exact hh)
      change L x + 1 < 2 * (Nat.digits 10 (rats (rats x))).count 1 at h
      omega
    by_cases hflat' : S (rats (rats (rats x))) = 2 * S (rats (rats x))
    · by_cases hgain' : S (rats (rats (rats (rats x)))) + 9 * L (rats (rats x)) = 2 * S (rats (rats (rats x)))
      · have hnm := no_U_maj_after_gain_uniform hx0 hx1 hx2 hx3 (by omega) hL1 hL2 hL3 hL4 hgain_u ⟨hflat', hgain'⟩
        omega
      · have hnm := no_G_maj_after_gain_uniform hx0 hx1 hx2 hx3 (by omega) hL1 hL2 hL3 hL4 hno9'' hgain_u hflat' hgain'
        omega
    · obtain ⟨p', _, hp'2, _, _, _, _, _, _, _, _, _, hL1p'⟩ :=
        flat_nonunif_exact_structure hx2 (by rw [hL2, hL3]) (by rw [hL2, hL4]) hflat'
      have hlen' : (Nat.digits 10 (rats (rats x))).length = L x + 1 := hL2
      have hc1_le := descending_count1_le_of_ge5_at hx2.2.1 (by omega) (hL1p' (by omega))
      omega
  · exact F_of_c1_le_3_caseB_c1_le_16 hx0 hx1 hx2 hL hL1 hL2 hc1 hflat_nu hgain_u p hp1 hp2 hcc hL1p_ge5 (by omega)

private lemma flat_nonunif_p_le_c1_add_c2 {x : ℕ} (hx : RatsNormal x)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hflat_nu : S (rats x) ≠ 2 * S x)
    (p : ℕ) (hcc : carryCount (Nat.digits 10 x) (Nat.digits 10 x).reverse 0 = L x - 2 * p) :
    p ≤ (Nat.digits 10 x).count 1 + (Nat.digits 10 x).count 2 := by
  obtain ⟨p0, hp1, hp2, hcc0, hno3, _, _, _, _, _, _, _, hL1p⟩ :=
    flat_nonunif_exact_structure hx hL1 hL2 hflat_nu
  have hp_eq : p = p0 := by
    have : L x - 2 * p = L x - 2 * p0 := hcc.symm.trans hcc0
    omega
  subst hp_eq
  have hspec := flat_nonunif_addDigits_spec hx hL1 hL2 p hp1 hp2 hcc0 hL1p
  have hlen : (Nat.digits 10 x).length = L x := rfl
  have hsum8 : (Nat.digits 10 x)[p - 1]'(by omega) + (Nat.digits 10 x)[(Nat.digits 10 x).length - p]'(by omega) ≤ 8 :=
    (hspec.2.2.2.2.1 (by omega) (by omega)).1
  have hge5_L1p : 5 ≤ (Nat.digits 10 x)[(Nat.digits 10 x).length - 1 - p]'(by omega) := hL1p (by omega)
  have hge5_p1 : 5 ≤ (Nat.digits 10 x)[p - 1]'(by omega) := by
    rcases eq_or_lt_of_le (show p - 1 ≤ (Nat.digits 10 x).length - 1 - p by omega) with heq | hlt
    · have : (Nat.digits 10 x)[p - 1]'(by omega) = (Nat.digits 10 x)[(Nat.digits 10 x).length - 1 - p]'(by omega) := by congr 1
      omega
    · exact le_trans hge5_L1p (List.pairwise_iff_getElem.mp hx.2.1 (p - 1) ((Nat.digits 10 x).length - 1 - p) (by omega) (by omega) hlt)
  have hLp_le2 : (Nat.digits 10 x)[(Nat.digits 10 x).length - p]'(by omega) ≤ 2 := by
    have hne3 : (Nat.digits 10 x)[(Nat.digits 10 x).length - p]'(by omega) ≠ 3 := fun h => hno3 (h ▸ List.getElem_mem _)
    omega
  have hcnt2 : p ≤ (Nat.digits 10 x).countP (fun d => decide (d ≤ 2)) := by
    have h := list_countP_ge_of_slice (Nat.digits 10 x) (fun d => decide (d ≤ 2))
      ((Nat.digits 10 x).length - p) (Nat.digits 10 x).length (by omega) le_rfl
      (fun j hj hge _ => by
        have hle : (Nat.digits 10 x)[j]'hj ≤ (Nat.digits 10 x)[(Nat.digits 10 x).length - p]'(by omega) := by
          rcases eq_or_lt_of_le hge with rfl | hlt
          · exact le_rfl
          · exact List.pairwise_iff_getElem.mp hx.2.1 ((Nat.digits 10 x).length - p) j (by omega) hj hlt
        simp only [decide_eq_true_eq]; omega)
    omega
  rw [list_countP_le2_eq_count1_add_count2 (Nat.digits 10 x) hx.2.2] at hcnt2
  exact hcnt2

/-- Same as `U_U_U_to_flat_nonunif_p_le_4`, starting from any non-majority `U` state `x`
followed by `U` and then `F` or `B`: `c₁(x₂) ≤ 3 ∧ c₂(x₂) ≤ 1`. -/
theorem U_nonmaj_U_to_flat_nonunif_p_le_4 {x : ℕ}
    (hx0 : RatsNormal x) (hx1 : RatsNormal (rats x))
    (hx2 : RatsNormal (rats (rats x))) (hx3 : RatsNormal (rats (rats (rats x))))
    (hx4 : RatsNormal (rats (rats (rats (rats x)))))
    (hL : 5 ≤ L x)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hL3 : L (rats (rats (rats x))) = L x + 1) (hL4 : L (rats (rats (rats (rats x)))) = L x + 2)
    (hL5 : L (rats (rats (rats (rats (rats x))))) = L x + 2)
    (hL6 : L (rats (rats (rats (rats (rats (rats x)))))) = L x + 3)
    (hu0 : IsUniformAligned x)
    (hnonmaj0 : 2 * (Nat.digits 10 x).count 1 ≤ L x)
    (hu1 : IsUniformAligned (rats (rats x)))
    (hflat_nu2 : S (rats (rats (rats (rats (rats x))))) ≠
      2 * S (rats (rats (rats (rats x))))) :
    (Nat.digits 10 (rats (rats (rats (rats x))))).count 1 ≤ 3 ∧
    (Nat.digits 10 (rats (rats (rats (rats x))))).count 2 ≤ 1 := by
  have hnonmaj1 := no_U_maj_after_gain_uniform hx0 hx1 hx2 hx3 hL hL1 hL2 hL3 hL4 hu0.2 hu1
  have hc1_2 : (Nat.digits 10 (rats (rats (rats (rats x))))).count 1 ≤ 3 :=
    U_U_to_flat_nonunif_c1_le_3 hx0 hx1 hx2 hx3 hx4 hL hL1 hL2 hL3 hL4 hL5 hL6 hu0 hu1 hflat_nu2
  have hstrict1 : 2 * (Nat.digits 10 (rats (rats x))).count 1 < L (rats (rats x)) := by
    by_contra hge
    have heq : 2 * (Nat.digits 10 (rats (rats x))).count 1 = L (rats (rats x)) := by omega
    let ds1 := Nat.digits 10 (rats (rats x))
    let es1 := Nat.digits 10 (rats (rats (rats x)))
    let ds2 := Nat.digits 10 (rats (rats (rats (rats x))))
    obtain ⟨p2, hp2a, hp2b, hcc2, _, _, _, _, _, _, _, _, _⟩ :=
      flat_nonunif_exact_structure hx4 (by rw [hL4, hL5]) (by rw [hL4, hL6]) hflat_nu2
    have hex6 : ∃ d ∈ ds2, 6 ≤ d := by
      have ⟨_, hno0, hno1⟩ := aligned_flat_no_zero_no_one hx4 (by rw [hL4, hL5]) (by rw [hL4, hL6])
      have hcc_pos : 0 < carryCount ds2 ds2.reverse 0 := by
        change carryCount ds2 ds2.reverse 0 = L (rats (rats (rats (rats x)))) - 2 * p2 at hcc2; omega
      obtain ⟨i0, hi0, hge12⟩ := exists_pair_ge_12_of_carryCount_pos ds2 ds2.reverse (by simp) hcc_pos hno0 hno1
      rw [List.getElem_reverse] at hge12
      by_cases h : 6 ≤ ds2[i0]'hi0
      · exact ⟨ds2[i0]'hi0, List.getElem_mem hi0, h⟩
      · exact ⟨ds2[ds2.length - 1 - i0]'(by omega), List.getElem_mem _, by omega⟩
    have hlt10_es1 : ∀ d ∈ es1, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
    have hcc_sum1 : S (rats (rats (rats (rats x)))) + 9 * carryCount es1 es1.reverse 0 =
        2 * S (rats (rats (rats x))) := (raw_digits_eq_addDigits hx3).2
    have hgain1 := hu1.2
    have hlen_es1 : es1.length = L (rats (rats x)) := by
      change L (rats (rats (rats x))) = L (rats (rats x)); omega
    have hcc_full1 : carryCount es1 es1.reverse 0 = es1.length := by omega
    have hspec_g1 := addDigits_full_carryCount_spec es1 es1.reverse 0 (by simp) hlt10_es1
      (fun d hd => hlt10_es1 d (List.mem_reverse.mp hd)) (by omega) hcc_full1
    have hperm_g1 := (gain_step_raw_perm hx3 (by omega) (by omega)).2.1
    have hex8_es1 : ∃ d ∈ es1, 8 ≤ d := by
      obtain ⟨d6, hd6, hd6_ge⟩ := hex6
      have hd6_r : d6 ∈ (addDigits es1 es1.reverse 0).1 := by
        rcases List.mem_append.mp (hperm_g1.mem_iff.mp hd6) with h | h
        · exact h
        · simp at h; omega
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hd6_r
      have hjl : j < es1.length := by rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
      have hsp := (hspec_g1.2 j hjl).2
      rw [List.getElem_reverse] at hsp
      by_cases h : 8 ≤ es1[j]'hjl
      · exact ⟨es1[j]'hjl, List.getElem_mem hjl, h⟩
      · exact ⟨es1[es1.length - 1 - j]'(by omega), List.getElem_mem _, by split_ifs at hsp <;> omega⟩
    have ⟨hc0_1, _, _⟩ := aligned_flat_no_zero_no_one hx2 (by omega) (by omega)
    have ⟨hdig_raw1, hcc0_eq1⟩ := raw_digits_eq_addDigits hx2
    have hflat1 := hu1.1
    change S (rats (rats (rats x))) + 9 * carryCount ds1 ds1.reverse 0 =
      2 * S (rats (rats x)) at hcc0_eq1
    have hcc0_1 : carryCount ds1 ds1.reverse 0 = 0 := by omega
    have hspec_f1 := addDigits_zero_carryCount_spec ds1 ds1.reverse (by simp) hcc0_1
    have hraw1_len : L (rats (rats x) + Nat.ofDigits 10 ds1.reverse) = L (rats (rats x)) := by
      unfold L; rw [hdig_raw1, hc0_1, if_pos rfl]; exact addDigits_length ds1 ds1.reverse 0 (by simp)
    have hperm_f1 : es1.Perm (addDigits ds1 ds1.reverse 0).1 := by
      have hp := (@rats_digits_spec (rats (rats x))).2.2.2.1
        ((by omega : L (rats (rats (rats x))) = L (rats (rats x))).trans hraw1_len.symm)
      rw [hdig_raw1, hc0_1, if_pos rfl] at hp; exact hp
    clear hdig_raw1 hc0_1 hcc0_eq1 hraw1_len
    have hex7_ds1 : ∃ d ∈ ds1, 7 ≤ d := by
      obtain ⟨d8, hd8, hd8_ge⟩ := hex8_es1
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem (hperm_f1.mem_iff.mp hd8)
      have hjl : j < ds1.length := by rw [addDigits_length _ _ 0 (by simp)] at hj; exact hj
      have hsp := hspec_f1.2 j hjl
      rw [List.getElem_reverse] at hsp
      have hlen_ds1 : ds1.length = L (rats (rats x)) := rfl
      have heq_ds1 : 2 * ds1.count 1 = ds1.length := heq
      by_cases hj_lo : j < ds1.length - ds1.count 1
      · have h1 : ds1[ds1.length - 1 - j]'(by omega) = 1 :=
          descending_eq1_of_count_one (l := ds1) hx2.2.1 hx2.2.2 (ds1.length - 1 - j) (by omega) (by omega)
        exact ⟨ds1[j]'hjl, List.getElem_mem hjl, by omega⟩
      · have h1 : ds1[j]'hjl = 1 :=
          descending_eq1_of_count_one (l := ds1) hx2.2.1 hx2.2.2 j (by omega) hjl
        exact ⟨ds1[ds1.length - 1 - j]'(by omega), List.getElem_mem _, by omega⟩
    clear hspec_f1 hperm_f1 hspec_g1 hperm_g1 hcc_sum1 hcc_full1 hcc0_1 hcc2
    have hc1_le2 := U_nonmaj_has_ge7_c1_le_2 hx0 hx1 hL1 hL2 hu0 hnonmaj0 hex7_ds1
    omega
  exact ⟨hc1_2, U_strict_nonmaj_to_flat_nonunif_c2_le_1 hx2 hx3 hx4
    (by omega) (by omega) (by omega) (by omega) hu1 hstrict1 hflat_nu2⟩

/-! ### Orbit helpers & Theorem A / Theorem B closure of `core_aligned_two_uniform_intervals` -/

private lemma orbit_step (y i : ℕ) :
    (rats^[2 * (i + 1)]) y = rats (rats ((rats^[2 * i]) y)) := by
  rw [show 2 * (i + 1) = 2 + 2 * i by omega, Function.iterate_add_apply]
  rfl

private lemma orbit_normal {y : ℕ} (hy : RatsNormal y) :
    ∀ n, RatsNormal ((rats^[n]) y)
  | 0 => hy
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact rats_normal_of_pos (orbit_normal hy n).1

private lemma orbit_no9 {y k : ℕ} (hy : RatsNormal y)
    (hstep : ∀ i < k, AlignedPair ((rats^[2 * i]) y))
    (hno9_end : 9 ∉ Nat.digits 10 ((rats^[2 * k]) y))
    (i : ℕ) (hi : i ≤ k) :
    9 ∉ Nat.digits 10 ((rats^[2 * i]) y) := by
  rcases eq_or_lt_of_le hi with rfl | hlt
  · exact hno9_end
  · have hal := hstep i hlt
    intro h9
    have := head_add_last_le_nine_of_aligned (orbit_normal hy (2 * i)) hal.2.1 hal.2.2.1 9 h9
    omega

/-- **Theorem A**: Once an aligned stretch enters a strict-nonmajority uniform state `Ustr` at `m < k`,
let `[m, b)` be its maximal contiguous `U`-block (`m < b ≤ k`). Then `k ≤ b + 2`. -/
private lemma after_Ustr_bound {y k m b : ℕ}
    (hy : RatsNormal y)
    (hstep : ∀ i < k, AlignedPair ((rats^[2 * i]) y))
    (hno9_end : 9 ∉ Nat.digits 10 ((rats^[2 * k]) y))
    (hm : m < b) (hbk : b ≤ k)
    (hstr_m : 2 * (Nat.digits 10 ((rats^[2 * m]) y)).count 1 < L ((rats^[2 * m]) y))
    (hU_block : ∀ i, m ≤ i → i < b → IsUniformAligned ((rats^[2 * i]) y))
    (hnotU_b : b < k → ¬ IsUniformAligned ((rats^[2 * b]) y)) :
    k ≤ b + 2 := by
  by_contra hgt; push Not at hgt
  have hnotU := hnotU_b (by omega)
  have hal_bm1 := hstep (b - 1) (by omega)
  have hal_b := hstep b (by omega)
  have hal_bp1 := hstep (b + 1) (by omega)
  have hal_bp2 := hstep (b + 2) (by omega)
  have hU_bm1 := hU_block (b - 1) (by omega) (by omega)
  have hstep_bm1 : (rats^[2 * b]) y = rats (rats ((rats^[2 * (b - 1)]) y)) := by
    have := orbit_step y (b - 1); rw [show b - 1 + 1 = b by omega] at this; exact this
  have hstep_b : (rats^[2 * (b + 1)]) y = rats (rats ((rats^[2 * b]) y)) := orbit_step y b
  have hstep_bp1 : (rats^[2 * (b + 2)]) y = rats (rats ((rats^[2 * (b + 1)]) y)) := orbit_step y (b + 1)
  have hstep_bp2 : (rats^[2 * (b + 3)]) y = rats (rats ((rats^[2 * (b + 2)]) y)) := orbit_step y (b + 2)
  have hno9_b := orbit_no9 hy hstep hno9_end b (by omega)
  have hno9_bp1 := orbit_no9 hy hstep hno9_end (b + 1) (by omega)
  have hno9_bp2 := orbit_no9 hy hstep hno9_end (b + 2) (by omega)
  have hno9_bp3 := orbit_no9 hy hstep hno9_end (b + 3) (by omega)
  have hxb_n := orbit_normal hy (2 * b)
  have hxb1_n : RatsNormal (rats ((rats^[2 * b]) y)) := rats_normal_of_pos hxb_n.1
  have hxb2_n : RatsNormal (rats (rats ((rats^[2 * b]) y))) := rats_normal_of_pos hxb1_n.1
  have hxb3_n : RatsNormal (rats (rats (rats ((rats^[2 * b]) y)))) := rats_normal_of_pos hxb2_n.1
  have hnonmaj_bm1 : 2 * (Nat.digits 10 ((rats^[2 * (b - 1)]) y)).count 1 ≤ L ((rats^[2 * (b - 1)]) y) := by
    by_cases hbm : b - 1 = m
    · rw [hbm]; omega
    · have hU_bm2 := hU_block (b - 2) (by omega) (by omega)
      have hal_bm2 := hstep (b - 2) (by omega)
      have hst : (rats^[2 * (b - 1)]) y = rats (rats ((rats^[2 * (b - 2)]) y)) := by
        have := orbit_step y (b - 2); rw [show b - 2 + 1 = b - 1 by omega] at this; exact this
      have hbm2_n := orbit_normal hy (2 * (b - 2))
      have hL_bm2 := hal_bm2.1
      have hL3 : L (rats (rats (rats ((rats^[2 * (b - 2)]) y)))) = L ((rats^[2 * (b - 2)]) y) + 1 := by
        rw [← hst, hal_bm1.2.1, hst, hal_bm2.2.2.1]
      have hL4 : L (rats (rats (rats (rats ((rats^[2 * (b - 2)]) y))))) = L ((rats^[2 * (b - 2)]) y) + 2 := by
        rw [← hst, hal_bm1.2.2.1, hst, hal_bm2.2.2.1]
      rw [hst] at hU_bm1 ⊢
      exact no_U_maj_after_gain_uniform hbm2_n (rats_normal_of_pos hbm2_n.1)
        (rats_normal_of_pos (rats_normal_of_pos hbm2_n.1).1)
        (rats_normal_of_pos (rats_normal_of_pos (rats_normal_of_pos hbm2_n.1).1).1)
        (by omega) hal_bm2.2.1 hal_bm2.2.2.1 hL3 hL4 hU_bm2.2 hU_bm1
  by_cases hflat_b : S (rats ((rats^[2 * b]) y)) = 2 * S ((rats^[2 * b]) y)
  · have hgain_nu_b : S (rats (rats ((rats^[2 * b]) y))) + 9 * L ((rats^[2 * b]) y) ≠
        2 * S (rats ((rats^[2 * b]) y)) := fun hg => hnotU ⟨hflat_b, hg⟩
    have hbm1_n := orbit_normal hy (2 * (b - 1))
    have hL3 : L (rats (rats (rats ((rats^[2 * (b - 1)]) y)))) = L ((rats^[2 * (b - 1)]) y) + 1 := by
      rw [← hstep_bm1, hal_b.2.1, hstep_bm1, hal_bm1.2.2.1]
    have hL4 : L (rats (rats (rats (rats ((rats^[2 * (b - 1)]) y))))) = L ((rats^[2 * (b - 1)]) y) + 2 := by
      rw [← hstep_bm1, hal_b.2.2.1, hstep_bm1, hal_bm1.2.2.1]
    have hc1_b : (Nat.digits 10 ((rats^[2 * b]) y)).count 1 ≤ 3 := by
      rw [hstep_bm1]
      exact U_nonmaj_to_G_c1_le_3 hbm1_n (rats_normal_of_pos hbm1_n.1)
        (rats_normal_of_pos (rats_normal_of_pos hbm1_n.1).1)
        (rats_normal_of_pos (rats_normal_of_pos (rats_normal_of_pos hbm1_n.1).1).1)
        hal_bm1.2.1 hal_bm1.2.2.1 hL3 hL4
        (by rw [← hstep_bm1, ← hstep_b]; exact hno9_bp1)
        hU_bm1 (by omega)
        (by rw [← hstep_bm1]; exact hflat_b)
        (by rw [← hstep_bm1]; exact hgain_nu_b)
    exact no_aligned_after_G_of_c1_le_16 hxb_n hxb1_n hal_b.1 hal_b.2.1 hal_b.2.2.1
      (by rw [← hstep_b]; exact hno9_bp1) hflat_b hgain_nu_b (by omega) (by rw [← hstep_b]; exact hal_bp1)
  · have hc12_b : (Nat.digits 10 ((rats^[2 * b]) y)).count 1 ≤ 3 ∧
        (Nat.digits 10 ((rats^[2 * b]) y)).count 2 ≤ 1 := by
      by_cases hbm1 : b = m + 1
      · have hbm1' : b - 1 = m := by omega
        rw [hbm1'] at hstep_bm1 hal_bm1 hU_bm1 hnonmaj_bm1
        have hm_n := orbit_normal hy (2 * m)
        have hL3 : L (rats (rats (rats ((rats^[2 * m]) y)))) = L ((rats^[2 * m]) y) + 1 := by
          rw [← hstep_bm1, hal_b.2.1, hstep_bm1, hal_bm1.2.2.1]
        have hL4 : L (rats (rats (rats (rats ((rats^[2 * m]) y))))) = L ((rats^[2 * m]) y) + 2 := by
          rw [← hstep_bm1, hal_b.2.2.1, hstep_bm1, hal_bm1.2.2.1]
        rw [hstep_bm1]
        refine ⟨?_, ?_⟩
        · exact U_nonmaj_to_flat_nonunif_c1_le_3 hm_n (rats_normal_of_pos hm_n.1)
            (rats_normal_of_pos (rats_normal_of_pos hm_n.1).1)
            hal_bm1.2.1 hal_bm1.2.2.1 hL3 hL4
            hU_bm1.1 hU_bm1.2 (by omega) (by rw [← hstep_bm1]; exact hflat_b)
        · exact U_strict_nonmaj_to_flat_nonunif_c2_le_1 hm_n (rats_normal_of_pos hm_n.1)
            (rats_normal_of_pos (rats_normal_of_pos hm_n.1).1)
            hal_bm1.2.1 hal_bm1.2.2.1 hL3 hL4
            hU_bm1 hstr_m (by rw [← hstep_bm1]; exact hflat_b)
      · have hU_bm2 := hU_block (b - 2) (by omega) (by omega)
        have hal_bm2 := hstep (b - 2) (by omega)
        have hbm2_n := orbit_normal hy (2 * (b - 2))
        have hst1 : (rats^[2 * (b - 1)]) y = rats (rats ((rats^[2 * (b - 2)]) y)) := by
          have := orbit_step y (b - 2); rw [show b - 2 + 1 = b - 1 by omega] at this; exact this
        have hst2 : (rats^[2 * b]) y = rats (rats (rats (rats ((rats^[2 * (b - 2)]) y)))) := by
          rw [hstep_bm1, hst1]
        have hnonmaj_bm2 : 2 * (Nat.digits 10 ((rats^[2 * (b - 2)]) y)).count 1 ≤ L ((rats^[2 * (b - 2)]) y) := by
          by_cases hbm2 : b - 2 = m
          · rw [hbm2]; omega
          · have hU_bm3 := hU_block (b - 3) (by omega) (by omega)
            have hal_bm3 := hstep (b - 3) (by omega)
            have hbm3_n := orbit_normal hy (2 * (b - 3))
            have hL_bm3 := hal_bm3.1
            have hst0 : (rats^[2 * (b - 2)]) y = rats (rats ((rats^[2 * (b - 3)]) y)) := by
              have := orbit_step y (b - 3); rw [show b - 3 + 1 = b - 2 by omega] at this; exact this
            have hL3 : L (rats (rats (rats ((rats^[2 * (b - 3)]) y)))) = L ((rats^[2 * (b - 3)]) y) + 1 := by
              rw [← hst0, hal_bm2.2.1, hst0, hal_bm3.2.2.1]
            have hL4 : L (rats (rats (rats (rats ((rats^[2 * (b - 3)]) y))))) = L ((rats^[2 * (b - 3)]) y) + 2 := by
              rw [← hst0, hal_bm2.2.2.1, hst0, hal_bm3.2.2.1]
            rw [hst0] at hU_bm2 ⊢
            exact no_U_maj_after_gain_uniform hbm3_n (rats_normal_of_pos hbm3_n.1)
              (rats_normal_of_pos (rats_normal_of_pos hbm3_n.1).1)
              (rats_normal_of_pos (rats_normal_of_pos (rats_normal_of_pos hbm3_n.1).1).1)
              (by omega) hal_bm3.2.1 hal_bm3.2.2.1 hL3 hL4 hU_bm3.2 hU_bm2
        have hL_bm2 := hal_bm2.1
        have hL3 : L (rats (rats (rats ((rats^[2 * (b - 2)]) y)))) = L ((rats^[2 * (b - 2)]) y) + 1 := by
          rw [← hst1, hal_bm1.2.1, hst1, hal_bm2.2.2.1]
        have hL4 : L (rats (rats (rats (rats ((rats^[2 * (b - 2)]) y))))) = L ((rats^[2 * (b - 2)]) y) + 2 := by
          rw [← hst1, hal_bm1.2.2.1, hst1, hal_bm2.2.2.1]
        have hL5 : L (rats (rats (rats (rats (rats ((rats^[2 * (b - 2)]) y)))))) = L ((rats^[2 * (b - 2)]) y) + 2 := by
          rw [← hst2, hal_b.2.1, hst2, hL4]
        have hL6 : L (rats (rats (rats (rats (rats (rats ((rats^[2 * (b - 2)]) y))))))) = L ((rats^[2 * (b - 2)]) y) + 3 := by
          rw [← hst2, hal_b.2.2.1, hst2, hL4]
        rw [hst2]
        exact U_nonmaj_U_to_flat_nonunif_p_le_4 hbm2_n (rats_normal_of_pos hbm2_n.1)
          (rats_normal_of_pos (rats_normal_of_pos hbm2_n.1).1)
          (rats_normal_of_pos (rats_normal_of_pos (rats_normal_of_pos hbm2_n.1).1).1)
          (rats_normal_of_pos (rats_normal_of_pos (rats_normal_of_pos (rats_normal_of_pos hbm2_n.1).1).1).1)
          (by omega) hal_bm2.2.1 hal_bm2.2.2.1 hL3 hL4 hL5 hL6
          hU_bm2 hnonmaj_bm2 (by rw [← hst1]; exact hU_bm1) (by rw [← hst2]; exact hflat_b)
    by_cases hgain_b : S (rats (rats ((rats^[2 * b]) y))) + 9 * L ((rats^[2 * b]) y) =
        2 * S (rats ((rats^[2 * b]) y))
    · have hLb := hal_b.1
      exact no_aligned_after_F_of_small_p hxb_n hxb1_n hxb2_n hxb3_n (by omega)
        hal_b.2.1 hal_b.2.2.1 hflat_b hgain_b (by omega)
        (by rw [← hstep_b, ← hstep_bp1]; exact hno9_bp2)
        (by rw [← hstep_b]; exact hal_bp1)
    · by_cases h5_b : 5 ∈ Nat.digits 10 ((rats^[2 * b]) y)
      · exact (B_five_of_c1_le_3_terminates hxb_n hxb1_n hxb2_n hal_b.1 hal_b.2.1 hal_b.2.2.1
          hno9_b (by rw [← hstep_b]; exact hno9_bp1) h5_b hflat_b hgain_b hc12_b.1
          (by rw [← hstep_b]; exact hal_bp1)
          (by rw [← hstep_b, ← hstep_bp1]; exact hno9_bp2)
          (by rw [← hstep_b, ← hstep_bp1, ← hstep_bp2]; exact hno9_bp3)).2
          (by rw [← hstep_b, ← hstep_bp1]; exact hal_bp2)
      · obtain ⟨pb, _, _, hccb, _, _, _, _, _, _, _, _, _⟩ :=
          flat_nonunif_exact_structure hxb_n hal_b.2.1 hal_b.2.2.1 hflat_b
        have hpb_le4 : pb ≤ 4 := by
          have := flat_nonunif_p_le_c1_add_c2 hxb_n hal_b.2.1 hal_b.2.2.1 hflat_b pb hccb
          omega
        exact no_aligned_after_B_no_five_of_p_le_14 hxb_n hxb1_n hxb2_n hal_b.1 hal_b.2.1 hal_b.2.2.1
          hno9_b (by rw [← hstep_b]; exact hno9_bp1) h5_b hflat_b hgain_b pb hccb (by omega)
          (by rw [← hstep_b, ← hstep_bp1]; exact hno9_bp2)
          (by rw [← hstep_b]; exact hal_bp1)

/-- DAG rank function on a `Ustr`-free prefix of an aligned orbit. -/
noncomputable def prefixRank (y : ℕ) (i : ℕ) : ℕ :=
  let x := (rats^[2 * i]) y
  if S (rats x) = 2 * S x then
    if S (rats (rats x)) + 9 * L x = 2 * S (rats x) then
      if L x < 2 * (Nat.digits 10 x).count 1 then 6 else 3
    else
      if L x < 2 * (Nat.digits 10 x).count 1 then
        if 1 ≤ i ∧
           S (rats ((rats^[2 * (i - 1)]) y)) = 2 * S ((rats^[2 * (i - 1)]) y) ∧
           S (rats (rats ((rats^[2 * (i - 1)]) y))) + 9 * L ((rats^[2 * (i - 1)]) y) ≠
             2 * S (rats ((rats^[2 * (i - 1)]) y)) ∧
           L ((rats^[2 * (i - 1)]) y) < 2 * (Nat.digits 10 ((rats^[2 * (i - 1)]) y)).count 1
        then 5 else 7
      else 3
  else
    if S (rats (rats x)) + 9 * L x = 2 * S (rats x) then
      if (Nat.digits 10 x).count 1 ≤ 3 then 1 else 4
    else
      if 5 ∈ Nat.digits 10 x then
        if (Nat.digits 10 x).count 1 ≤ 3 then 1 else 5
      else 2

private lemma prefixRank_bounds (y i : ℕ) : 1 ≤ prefixRank y i ∧ prefixRank y i ≤ 7 := by
  unfold prefixRank; dsimp only; split_ifs <;> omega

private lemma prefixRank_eq_six_uniform {y i : ℕ} (h : prefixRank y i = 6) :
    IsUniformAligned ((rats^[2 * i]) y) := by
  unfold prefixRank at h; dsimp only at h
  split_ifs at h with h1 h2 h3
  · exact ⟨h1, h2⟩
  all_goals omega

set_option maxHeartbeats 600000 in
/-- **Theorem B (step)**: On a `Ustr`-free prefix where `i + 2 < k` (so `X i, X (i+1), X (i+2)` are aligned
and `9 ∉ X j` for all `j ≤ i + 3`), `prefixRank` strictly decreases: `prefixRank y (i + 1) < prefixRank y i`. -/
private lemma prefixRank_step {y k i : ℕ}
    (hy : RatsNormal y)
    (hstep : ∀ j < k, AlignedPair ((rats^[2 * j]) y))
    (hno9_end : 9 ∉ Nat.digits 10 ((rats^[2 * k]) y))
    (hi2 : i + 2 < k)
    (hno_Ustr_i : ¬ (IsUniformAligned ((rats^[2 * i]) y) ∧
      2 * (Nat.digits 10 ((rats^[2 * i]) y)).count 1 < L ((rats^[2 * i]) y)))
    (hno_Ustr_ip1 : ¬ (IsUniformAligned ((rats^[2 * (i + 1)]) y) ∧
      2 * (Nat.digits 10 ((rats^[2 * (i + 1)]) y)).count 1 < L ((rats^[2 * (i + 1)]) y))) :
    prefixRank y (i + 1) < prefixRank y i := by
  have hal0 := hstep i (by omega)
  have hal1 := hstep (i + 1) (by omega)
  have hal2 := hstep (i + 2) (by omega)
  have hst0 : (rats^[2 * (i + 1)]) y = rats (rats ((rats^[2 * i]) y)) := orbit_step y i
  have hst1 : (rats^[2 * (i + 2)]) y = rats (rats ((rats^[2 * (i + 1)]) y)) := orbit_step y (i + 1)
  have hst2 : (rats^[2 * (i + 3)]) y = rats (rats ((rats^[2 * (i + 2)]) y)) := orbit_step y (i + 2)
  have hx0 := orbit_normal hy (2 * i)
  have hx1 : RatsNormal (rats ((rats^[2 * i]) y)) := rats_normal_of_pos hx0.1
  have hx2 : RatsNormal (rats (rats ((rats^[2 * i]) y))) := rats_normal_of_pos hx1.1
  have hx3 : RatsNormal (rats (rats (rats ((rats^[2 * i]) y)))) := rats_normal_of_pos hx2.1
  have hno9_0 := orbit_no9 hy hstep hno9_end i (by omega)
  have hno9_1 := orbit_no9 hy hstep hno9_end (i + 1) (by omega)
  have hno9_2 := orbit_no9 hy hstep hno9_end (i + 2) (by omega)
  have hno9_3 := orbit_no9 hy hstep hno9_end (i + 3) (by omega)
  have hL0 := hal0.1
  have hL1 := hal0.2.1
  have hL2 := hal0.2.2.1
  have hL3 : L (rats (rats (rats ((rats^[2 * i]) y)))) = L ((rats^[2 * i]) y) + 1 := by
    rw [← hst0, hal1.2.1, hst0, hL2]
  have hL4 : L (rats (rats (rats (rats ((rats^[2 * i]) y))))) = L ((rats^[2 * i]) y) + 2 := by
    rw [← hst0, hal1.2.2.1, hst0, hL2]
  -- Helper: X (i + 1) cannot be G with c₁(X (i + 1)) ≤ 16 (since X (i + 2) is aligned!)
  have hnot_G_le16 : ∀ (hf : S (rats ((rats^[2 * (i + 1)]) y)) = 2 * S ((rats^[2 * (i + 1)]) y))
      (hg : S (rats (rats ((rats^[2 * (i + 1)]) y))) + 9 * L ((rats^[2 * (i + 1)]) y) ≠
        2 * S (rats ((rats^[2 * (i + 1)]) y))),
      16 < (Nat.digits 10 ((rats^[2 * (i + 1)]) y)).count 1 := by
    intro hf hg
    by_contra hle; push Not at hle
    exact no_aligned_after_G_of_c1_le_16 (orbit_normal hy (2 * (i + 1)))
      (rats_normal_of_pos (orbit_normal hy (2 * (i + 1))).1) hal1.1 hal1.2.1 hal1.2.2.1
      (by rw [← hst1]; exact hno9_2) hf hg hle (by rw [← hst1]; exact hal2)
  -- Helper: if c₁(X (i + 1)) ≤ 3, then X (i + 1) is F3, B5_3, or B0 (rank ≤ 2)!
  have hrank_le2_of_c1_le3 : (Nat.digits 10 ((rats^[2 * (i + 1)]) y)).count 1 ≤ 3 →
      prefixRank y (i + 1) ≤ 2 := by
    intro hc1'
    have hL1' := hal1.1
    unfold prefixRank; dsimp only
    by_cases hf1 : S (rats ((rats^[2 * (i + 1)]) y)) = 2 * S ((rats^[2 * (i + 1)]) y)
    · rw [if_pos hf1]
      by_cases hg1 : S (rats (rats ((rats^[2 * (i + 1)]) y))) + 9 * L ((rats^[2 * (i + 1)]) y) =
          2 * S (rats ((rats^[2 * (i + 1)]) y))
      · exfalso; exact hno_Ustr_ip1 ⟨⟨hf1, hg1⟩, by omega⟩
      · exfalso; have := hnot_G_le16 hf1 hg1; omega
    · rw [if_neg hf1]
      split_ifs <;> omega
  -- Now case-split on X i!
  unfold prefixRank
  dsimp only
  by_cases hf0 : S (rats ((rats^[2 * i]) y)) = 2 * S ((rats^[2 * i]) y)
  · rw [if_pos hf0]
    by_cases hg0 : S (rats (rats ((rats^[2 * i]) y))) + 9 * L ((rats^[2 * i]) y) =
        2 * S (rats ((rats^[2 * i]) y))
    · -- X i is U (Umaj = 6 or Uhalf = 3)
      rw [if_pos hg0]
      by_cases hmaj0 : L ((rats^[2 * i]) y) < 2 * (Nat.digits 10 ((rats^[2 * i]) y)).count 1
      · -- X i is Umaj (rank 6): X (i + 1) cannot be Umaj (6) or Gmaj (5 or 7)
        rw [if_pos hmaj0]
        by_cases hf1 : S (rats ((rats^[2 * (i + 1)]) y)) = 2 * S ((rats^[2 * (i + 1)]) y)
        · rw [if_pos hf1]
          by_cases hg1 : S (rats (rats ((rats^[2 * (i + 1)]) y))) + 9 * L ((rats^[2 * (i + 1)]) y) =
              2 * S (rats ((rats^[2 * (i + 1)]) y))
          · rw [if_pos hg1]
            have hnm := no_U_maj_after_gain_uniform hx0 hx1 hx2 hx3 (by omega) hL1 hL2 hL3 hL4 hg0
              ⟨by rw [← hst0]; exact hf1, by rw [← hst0]; exact hg1⟩
            rw [← hst0] at hnm
            rw [if_neg (by omega)]; omega
          · rw [if_neg hg1]
            have hnm := no_G_maj_after_gain_uniform hx0 hx1 hx2 hx3 (by omega) hL1 hL2 hL3 hL4
              (by rw [← hst0, ← hst1]; exact hno9_2) hg0
              (by rw [← hst0]; exact hf1) (by rw [← hst0]; exact hg1)
            rw [← hst0] at hnm
            rw [if_neg (by omega)]; omega
        · rw [if_neg hf1]; split_ifs <;> omega
      · -- X i is Uhalf (rank 3): 2 * c₁(X i) = L(X i)!
        rw [if_neg hmaj0]
        have heq0 : 2 * (Nat.digits 10 ((rats^[2 * i]) y)).count 1 = L ((rats^[2 * i]) y) := by
          have : ¬ (2 * (Nat.digits 10 ((rats^[2 * i]) y)).count 1 < L ((rats^[2 * i]) y)) :=
            fun h => hno_Ustr_i ⟨⟨hf0, hg0⟩, h⟩
          omega
        by_cases hf1 : S (rats ((rats^[2 * (i + 1)]) y)) = 2 * S ((rats^[2 * (i + 1)]) y)
        · by_cases hg1 : S (rats (rats ((rats^[2 * (i + 1)]) y))) + 9 * L ((rats^[2 * (i + 1)]) y) =
              2 * S (rats ((rats^[2 * (i + 1)]) y))
          · -- X (i + 1) is U: cannot be Umaj (no_U_maj_after_gain_uniform), cannot be Ustr (hno_Ustr_ip1),
            -- cannot be Uhalf (parity: L(X(i+1)) = L(X i) + 1 is odd!)
            exfalso
            have hnm := no_U_maj_after_gain_uniform hx0 hx1 hx2 hx3 (by omega) hL1 hL2 hL3 hL4 hg0
              ⟨by rw [← hst0]; exact hf1, by rw [← hst0]; exact hg1⟩
            rw [← hst0] at hnm
            have hne_str : ¬ (2 * (Nat.digits 10 ((rats^[2 * (i + 1)]) y)).count 1 < L ((rats^[2 * (i + 1)]) y)) :=
              fun h => hno_Ustr_ip1 ⟨⟨hf1, hg1⟩, h⟩
            have hL_eq : L ((rats^[2 * (i + 1)]) y) = L ((rats^[2 * i]) y) + 1 := by rw [hst0, hL2]
            omega
          · -- X (i + 1) is G: U_nonmaj_to_G_c1_le_3 gives c₁ ≤ 3, contradicting hnot_G_le16!
            exfalso
            have hc1' := U_nonmaj_to_G_c1_le_3 hx0 hx1 hx2 hx3 hL1 hL2 hL3 hL4
              (by rw [← hst0, ← hst1]; exact hno9_2) ⟨hf0, hg0⟩ (by omega)
              (by rw [← hst0]; exact hf1) (by rw [← hst0]; exact hg1)
            rw [← hst0] at hc1'
            have := hnot_G_le16 hf1 hg1; omega
        · -- X (i + 1) is F or B: U_nonmaj_to_flat_nonunif_c1_le_3 gives c₁ ≤ 3 ⇒ rank ≤ 2 < 3!
          have hc1' := U_nonmaj_to_flat_nonunif_c1_le_3 hx0 hx1 hx2 hL1 hL2 hL3 hL4 hf0 hg0 (by omega)
            (by rw [← hst0]; exact hf1)
          rw [← hst0] at hc1'
          have hle2 := hrank_le2_of_c1_le3 hc1'
          unfold prefixRank at hle2; dsimp only at hle2; omega
    · -- X i is G (Gmaj1 = 7, Gmaj2 = 5, or Gnm = 3)
      rw [if_neg hg0]
      by_cases hmaj0 : L ((rats^[2 * i]) y) < 2 * (Nat.digits 10 ((rats^[2 * i]) y)).count 1
      · rw [if_pos hmaj0]
        by_cases hprev : 1 ≤ i ∧
            S (rats ((rats^[2 * (i - 1)]) y)) = 2 * S ((rats^[2 * (i - 1)]) y) ∧
            S (rats (rats ((rats^[2 * (i - 1)]) y))) + 9 * L ((rats^[2 * (i - 1)]) y) ≠
              2 * S (rats ((rats^[2 * (i - 1)]) y)) ∧
            L ((rats^[2 * (i - 1)]) y) < 2 * (Nat.digits 10 ((rats^[2 * (i - 1)]) y)).count 1
        · -- X i is Gmaj2 (rank 5): X (i - 1) was Gmaj ⇒ 3,4,5 ∉ X i ⇒ if c₁(X(i+1)) ≥ 4 then 8 ∉ X(i+1) & 5 ∉ X(i+1)!
          rw [if_pos hprev]
          have hst_m1 : (rats^[2 * i]) y = rats (rats ((rats^[2 * (i - 1)]) y)) := by
            have := orbit_step y (i - 1); rw [show i - 1 + 1 = i by omega] at this; exact this
          have hal_m1 := hstep (i - 1) (by omega)
          have hxm1 := orbit_normal hy (2 * (i - 1))
          have h345 : 3 ∉ Nat.digits 10 ((rats^[2 * i]) y) ∧
              4 ∉ Nat.digits 10 ((rats^[2 * i]) y) ∧
              5 ∉ Nat.digits 10 ((rats^[2 * i]) y) := by
            rw [hst_m1]
            exact (gain_nonunif_gt3_structure hxm1 (rats_normal_of_pos hxm1.1) hal_m1.2.1 hal_m1.2.2.1
              (by rw [← hst_m1]; exact hno9_0) hprev.2.2.1 (by rw [← hst_m1]; omega)).1
          by_cases hc1_le3 : (Nat.digits 10 ((rats^[2 * (i + 1)]) y)).count 1 ≤ 3
          · have hle2 := hrank_le2_of_c1_le3 hc1_le3
            unfold prefixRank at hle2; dsimp only at hle2; omega
          · have hno8' : 8 ∉ Nat.digits 10 ((rats^[2 * (i + 1)]) y) := by
              rw [hst0]
              exact G_maj1_no_345_next_no_8 hx0 hx1 hL1 hL2 hf0 hg0 h345.1 h345.2.1
                (by rw [← hst0]; exact hno9_1) hmaj0 (by rw [← hst0]; omega)
            have hno5' : 5 ∉ Nat.digits 10 ((rats^[2 * (i + 1)]) y) := by
              rw [hst0]
              exact (gain_nonunif_gt3_structure hx0 hx1 hL1 hL2 (by rw [← hst0]; exact hno9_1)
                hg0 (by rw [← hst0]; omega)).1.2.2
            by_cases hf1 : S (rats ((rats^[2 * (i + 1)]) y)) = 2 * S ((rats^[2 * (i + 1)]) y)
            · rw [if_pos hf1]
              by_cases hg1 : S (rats (rats ((rats^[2 * (i + 1)]) y))) + 9 * L ((rats^[2 * (i + 1)]) y) =
                  2 * S (rats ((rats^[2 * (i + 1)]) y))
              · rw [if_pos hg1]
                have hnm := no_U_maj_of_no_8 (orbit_normal hy (2 * (i + 1)))
                  (rats_normal_of_pos (orbit_normal hy (2 * (i + 1))).1) hal1.2.1 hal1.2.2.1
                  hno8' hno9_1 ⟨hf1, hg1⟩
                rw [if_neg (by omega)]; omega
              · rw [if_neg hg1]
                have hnm : ¬ (L ((rats^[2 * (i + 1)]) y) < 2 * (Nat.digits 10 ((rats^[2 * (i + 1)]) y)).count 1) :=
                  fun hmaj1 => no_G_maj1_of_no_8 (orbit_normal hy (2 * (i + 1)))
                    (rats_normal_of_pos (orbit_normal hy (2 * (i + 1))).1) hal1.2.1 hal1.2.2.1
                    hf1 hg1 hno8' hno9_1 (by rw [← hst1]; exact hno9_2) hmaj1
                rw [if_neg hnm]; omega
            · rw [if_neg hf1]
              by_cases hg1 : S (rats (rats ((rats^[2 * (i + 1)]) y))) + 9 * L ((rats^[2 * (i + 1)]) y) =
                  2 * S (rats ((rats^[2 * (i + 1)]) y))
              · rw [if_pos hg1]; split_ifs <;> omega
              · rw [if_neg hg1, if_neg hno5']; omega
        · -- X i is Gmaj1 (rank 7): if X (i + 1) is Gmaj then it gets rank 5; all other states ≤ 6!
          rw [if_neg hprev]
          by_cases hf1 : S (rats ((rats^[2 * (i + 1)]) y)) = 2 * S ((rats^[2 * (i + 1)]) y)
          · rw [if_pos hf1]
            by_cases hg1 : S (rats (rats ((rats^[2 * (i + 1)]) y))) + 9 * L ((rats^[2 * (i + 1)]) y) =
                2 * S (rats ((rats^[2 * (i + 1)]) y))
            · rw [if_pos hg1]; split_ifs <;> omega
            · rw [if_neg hg1]
              by_cases hmaj1 : L ((rats^[2 * (i + 1)]) y) < 2 * (Nat.digits 10 ((rats^[2 * (i + 1)]) y)).count 1
              · rw [if_pos hmaj1]
                have hcond : 1 ≤ i + 1 ∧
                    S (rats ((rats^[2 * (i + 1 - 1)]) y)) = 2 * S ((rats^[2 * (i + 1 - 1)]) y) ∧
                    S (rats (rats ((rats^[2 * (i + 1 - 1)]) y))) + 9 * L ((rats^[2 * (i + 1 - 1)]) y) ≠
                      2 * S (rats ((rats^[2 * (i + 1 - 1)]) y)) ∧
                    L ((rats^[2 * (i + 1 - 1)]) y) < 2 * (Nat.digits 10 ((rats^[2 * (i + 1 - 1)]) y)).count 1 := by
                  simp only [Nat.add_sub_cancel]; exact ⟨by omega, hf0, hg0, hmaj0⟩
                rw [if_pos hcond]; omega
              · rw [if_neg hmaj1]; omega
          · rw [if_neg hf1]; split_ifs <;> omega
      · -- X i is Gnm (rank 3): G_c1_le_3_of_nonmajority_ones gives c₁(X(i+1)) ≤ 3 ⇒ rank ≤ 2 < 3!
        rw [if_neg hmaj0]
        have hc1' := G_c1_le_3_of_nonmajority_ones hx0 hx1 hL1 hL2
          (by rw [← hst0]; exact hno9_1) hf0 hg0 (by omega)
        rw [← hst0] at hc1'
        have hle2 := hrank_le2_of_c1_le3 hc1'
        unfold prefixRank at hle2; dsimp only at hle2; omega
  · -- X i is F or B
    rw [if_neg hf0]
    by_cases hg0 : S (rats (rats ((rats^[2 * i]) y))) + 9 * L ((rats^[2 * i]) y) =
        2 * S (rats ((rats^[2 * i]) y))
    · -- X i is F (F3 = 1 or F = 4)
      rw [if_pos hg0]
      by_cases hc1_0 : (Nat.digits 10 ((rats^[2 * i]) y)).count 1 ≤ 3
      · -- X i is F3 (rank 1): impossible!
        exfalso
        have hc1_le16 := F_of_c1_le_3_next_c1_le_16 hx0 hx1 hx2 hx3 hL0 hL1 hL2
          (by rw [← hst0, ← hst1]; exact hno9_2) hc1_0 hf0 hg0 (by rw [← hst0]; exact hal1)
        rw [← hst0] at hc1_le16
        have hL1' := hal1.1
        by_cases hf1 : S (rats ((rats^[2 * (i + 1)]) y)) = 2 * S ((rats^[2 * (i + 1)]) y)
        · by_cases hg1 : S (rats (rats ((rats^[2 * (i + 1)]) y))) + 9 * L ((rats^[2 * (i + 1)]) y) =
              2 * S (rats ((rats^[2 * (i + 1)]) y))
          · exact hno_Ustr_ip1 ⟨⟨hf1, hg1⟩, by omega⟩
          · have := hnot_G_le16 hf1 hg1; omega
        · exact no_flat_nonunif_after_F_of_c1_le_3 hx0 hx1 hx2 hx3 hL0 hL1 hL2 hL3 hL4
            hno9_0 (by rw [← hst0]; exact hno9_1) (by rw [← hst0, ← hst1]; exact hno9_2)
            hc1_0 hf0 hg0 (by rw [← hst0]; exact hf1)
      · -- X i is F (rank 4): cannot go to Umaj/Gmaj; if F/B then c₁ ≤ 3 ⇒ rank ≤ 2; Gnm/Uhalf have rank 3!
        rw [if_neg hc1_0]
        by_cases hf1 : S (rats ((rats^[2 * (i + 1)]) y)) = 2 * S ((rats^[2 * (i + 1)]) y)
        · rw [if_pos hf1]
          by_cases hg1 : S (rats (rats ((rats^[2 * (i + 1)]) y))) + 9 * L ((rats^[2 * (i + 1)]) y) =
              2 * S (rats ((rats^[2 * (i + 1)]) y))
          · rw [if_pos hg1]
            have hnm := no_U_maj_after_gain_uniform hx0 hx1 hx2 hx3 (by omega) hL1 hL2 hL3 hL4 hg0
              ⟨by rw [← hst0]; exact hf1, by rw [← hst0]; exact hg1⟩
            rw [← hst0] at hnm; rw [if_neg (by omega)]; omega
          · rw [if_neg hg1]
            have hnm := no_G_maj_after_gain_uniform hx0 hx1 hx2 hx3 (by omega) hL1 hL2 hL3 hL4
              (by rw [← hst0, ← hst1]; exact hno9_2) hg0
              (by rw [← hst0]; exact hf1) (by rw [← hst0]; exact hg1)
            rw [← hst0] at hnm; rw [if_neg (by omega)]; omega
        · have hc1' := flat_nonunif_to_flat_nonunif_c1_le_3 hx0 hx1 hx2 hL1 hL2 hL3 hL4
            (by rw [← hst0]; exact hno9_1) hf0 hg0 (by rw [← hst0]; exact hf1)
          rw [← hst0] at hc1'
          have hle2 := hrank_le2_of_c1_le3 hc1'
          unfold prefixRank at hle2; dsimp only at hle2; omega
    · -- X i is B (B5_3 = 1, B5 = 5, or B0 = 2)
      rw [if_neg hg0]
      by_cases h5_0 : 5 ∈ Nat.digits 10 ((rats^[2 * i]) y)
      · rw [if_pos h5_0]
        by_cases hc1_0 : (Nat.digits 10 ((rats^[2 * i]) y)).count 1 ≤ 3
        · -- X i is B5_3 (rank 1): B_five_of_c1_le_3_terminates kills X (i + 2)!
          exfalso
          exact (B_five_of_c1_le_3_terminates hx0 hx1 hx2 hL0 hL1 hL2 hno9_0
            (by rw [← hst0]; exact hno9_1) h5_0 hf0 hg0 hc1_0
            (by rw [← hst0]; exact hal1)
            (by rw [← hst0, ← hst1]; exact hno9_2)
            (by rw [← hst0, ← hst1, ← hst2]; exact hno9_3)).2
            (by rw [← hst0, ← hst1]; exact hal2)
        · -- X i is B5 (rank 5): cannot go to Umaj/Gmaj (no_maj_ones_after_B_five) or B5 (B_no_five_after_five)!
          rw [if_neg hc1_0]
          have hno5' : 5 ∉ Nat.digits 10 ((rats^[2 * (i + 1)]) y) := by
            rw [hst0]
            exact B_no_five_after_five hx0 hx1 hL1 hL2 (by rw [← hst0]; exact hno9_1) hf0 hg0 h5_0
          by_cases hf1 : S (rats ((rats^[2 * (i + 1)]) y)) = 2 * S ((rats^[2 * (i + 1)]) y)
          · rw [if_pos hf1]
            have hnm : 2 * (Nat.digits 10 ((rats^[2 * (i + 1)]) y)).count 1 ≤ L ((rats^[2 * (i + 1)]) y) := by
              rw [hst0]
              exact no_maj_ones_after_B_five hx0 hx1 hx2 hx3 hL0 hL1 hL2 hL3 hL4
                (by rw [← hst0]; exact hno9_1) (by rw [← hst0, ← hst1]; exact hno9_2)
                hf0 hg0 (by rw [← hst0]; exact hf1)
            by_cases hg1 : S (rats (rats ((rats^[2 * (i + 1)]) y))) + 9 * L ((rats^[2 * (i + 1)]) y) =
                2 * S (rats ((rats^[2 * (i + 1)]) y))
            · rw [if_pos hg1, if_neg (by omega)]; omega
            · rw [if_neg hg1, if_neg (by omega)]; omega
          · rw [if_neg hf1]
            by_cases hg1 : S (rats (rats ((rats^[2 * (i + 1)]) y))) + 9 * L ((rats^[2 * (i + 1)]) y) =
                2 * S (rats ((rats^[2 * (i + 1)]) y))
            · rw [if_pos hg1]; split_ifs <;> omega
            · rw [if_neg hg1, if_neg hno5']; omega
      · -- X i is B0 (rank 2): B_c1_le_3_of_no_five gives c₁ ≤ 3, no_B_after_B_no_five kills B ⇒ only F3 (rank 1)!
        rw [if_neg h5_0]
        have hc1' := B_c1_le_3_of_no_five hx0 hx1 hL1 hL2 (by rw [← hst0]; exact hno9_1) hf0 hg0 h5_0
        rw [← hst0] at hc1'
        have hL1' := hal1.1
        by_cases hf1 : S (rats ((rats^[2 * (i + 1)]) y)) = 2 * S ((rats^[2 * (i + 1)]) y)
        · by_cases hg1 : S (rats (rats ((rats^[2 * (i + 1)]) y))) + 9 * L ((rats^[2 * (i + 1)]) y) =
              2 * S (rats ((rats^[2 * (i + 1)]) y))
          · exfalso; exact hno_Ustr_ip1 ⟨⟨hf1, hg1⟩, by omega⟩
          · exfalso; have := hnot_G_le16 hf1 hg1; omega
        · rw [if_neg hf1]
          by_cases hg1 : S (rats (rats ((rats^[2 * (i + 1)]) y))) + 9 * L ((rats^[2 * (i + 1)]) y) =
              2 * S (rats ((rats^[2 * (i + 1)]) y))
          · rw [if_pos hg1, if_pos hc1']; omega
          · exfalso
            exact no_B_after_B_no_five hx0 hx1 hx2 hx3 hL1 hL2 hL3 hL4 h5_0
              (by rw [← hst0]; exact hno9_1) (by rw [← hst0, ← hst1]; exact hno9_2)
              hf0 hg0 (by rw [← hst0]; exact hf1) (by rw [← hst0]; exact hg1)

/-- **Theorem B (bound)**: On any `Ustr`-free prefix `0 .. m' - 1` where `m' < k`
(so every `i + 1 < m'` satisfies `i + 2 < k`), we have `m' ≤ 7`, and if `m' = 7` then
`IsUniformAligned ((rats^[2 * 1]) y)`. -/
private lemma Ustr_free_prefix_bound {y k m' : ℕ}
    (hy : RatsNormal y)
    (hstep : ∀ j < k, AlignedPair ((rats^[2 * j]) y))
    (hno9_end : 9 ∉ Nat.digits 10 ((rats^[2 * k]) y))
    (hm'k : m' < k)
    (hno_Ustr : ∀ j < m', ¬ (IsUniformAligned ((rats^[2 * j]) y) ∧
      2 * (Nat.digits 10 ((rats^[2 * j]) y)).count 1 < L ((rats^[2 * j]) y))) :
    m' ≤ 7 ∧ (m' = 7 → IsUniformAligned ((rats^[2 * 1]) y)) := by
  have hdec : ∀ i, i < m' → prefixRank y i + i ≤ prefixRank y 0 := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := prefixRank_step hy hstep hno9_end (by omega) (hno_Ustr j (by omega)) (hno_Ustr (j + 1) hj)
      omega
  have h0_le7 := (prefixRank_bounds y 0).2
  have hm'_le7 : m' ≤ 7 := by
    by_cases hm0 : m' = 0
    · omega
    · have h1 := hdec (m' - 1) (by omega)
      have h2 := (prefixRank_bounds y (m' - 1)).1
      omega
  refine ⟨hm'_le7, ?_⟩
  intro hm7
  have hdec1 := hdec 1 (by omega)
  have hdec6 := hdec 6 (by omega)
  have hge1 := (prefixRank_bounds y 6).1
  have hstep01 := prefixRank_step hy hstep hno9_end (by omega) (hno_Ustr 0 (by omega)) (hno_Ustr 1 (by omega))
  -- Also chain 1 → 6: prefixRank y 6 + 5 ≤ prefixRank y 1
  have hdec_from1 : ∀ d, 1 + d < m' → prefixRank y (1 + d) + d ≤ prefixRank y 1 := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := prefixRank_step hy hstep hno9_end (by omega) (hno_Ustr (1 + t) (by omega)) (hno_Ustr (1 + t + 1) (by omega))
      rw [show 1 + (t + 1) = (1 + t) + 1 by omega]; omega
  have h16 : prefixRank y 6 + 5 ≤ prefixRank y 1 := hdec_from1 5 (by omega)
  have hr1 : prefixRank y 1 = 6 := by omega
  exact prefixRank_eq_six_uniform hr1

/-- **Complete proof of `core_aligned_two_uniform_intervals`**: along any aligned stretch
`0 .. k - 1` whose endpoint `(rats^[2 * k]) y` has `9 ∉`, at most 8 indices lie outside
two contiguous uniform-carry sub-intervals. -/
lemma core_aligned_two_uniform_intervals_proved {y k : ℕ}
    (hy : RatsNormal y)
    (hstep : ∀ i < k, AlignedPair ((rats^[2 * i]) y))
    (hno9_end : 9 ∉ Nat.digits 10 ((rats^[2 * k]) y)) :
    ∃ a1 b1 a2 b2 : ℕ,
      a1 ≤ b1 ∧ b1 ≤ k ∧ a2 ≤ b2 ∧ b2 ≤ k ∧
      (∀ i, a1 ≤ i → i < b1 → IsUniformAligned ((rats^[2 * i]) y)) ∧
      (∀ i, a2 ≤ i → i < b2 → IsUniformAligned ((rats^[2 * i]) y)) ∧
      k ≤ (b1 - a1) + (b2 - a2) + 8 := by
  classical
  by_cases hex : ∃ i, i < k ∧ IsUniformAligned ((rats^[2 * i]) y) ∧
      2 * (Nat.digits 10 ((rats^[2 * i]) y)).count 1 < L ((rats^[2 * i]) y)
  · -- Let m be the FIRST Ustr index!
    let m := Nat.find hex
    have hm_spec := Nat.find_spec hex
    have hm_min : ∀ j < m, ¬ (IsUniformAligned ((rats^[2 * j]) y) ∧
        2 * (Nat.digits 10 ((rats^[2 * j]) y)).count 1 < L ((rats^[2 * j]) y)) := by
      intro j hj hcontra
      exact Nat.find_min hex hj ⟨by omega, hcontra⟩
    -- Let b be the end of the maximal contiguous U-block starting at m (m < b ≤ k).
    have hex_end : ∃ d, m < d ∧ (d = k ∨ (d < k ∧ ¬ IsUniformAligned ((rats^[2 * d]) y))) :=
      ⟨k, hm_spec.1, Or.inl rfl⟩
    let b := Nat.find hex_end
    have hb_spec := Nat.find_spec hex_end
    have hbk : b ≤ k := by rcases hb_spec.2 with h | ⟨h, _⟩ <;> omega
    have hU_block : ∀ i, m ≤ i → i < b → IsUniformAligned ((rats^[2 * i]) y) := by
      intro i him hib
      rcases eq_or_lt_of_le him with rfl | hlt
      · exact hm_spec.2.1
      · by_contra hnotU
        exact Nat.find_min hex_end hib ⟨hlt, Or.inr ⟨by omega, hnotU⟩⟩
    have hnotU_b : b < k → ¬ IsUniformAligned ((rats^[2 * b]) y) := by
      intro hlt; rcases hb_spec.2 with heq | ⟨_, hn⟩
      · omega
      · exact hn
    have hk_le : k ≤ b + 2 :=
      after_Ustr_bound hy hstep hno9_end hb_spec.1 hbk hm_spec.2.2 hU_block hnotU_b
    have ⟨hm_le7, hm_eq7⟩ := Ustr_free_prefix_bound hy hstep hno9_end hm_spec.1 hm_min
    by_cases hm7 : m = 7
    · exact ⟨1, 2, m, b, by omega, by omega, by omega, hbk,
        fun i h1 h2 => by have hi1 : i = 1 := (by omega); rw [hi1]; exact hm_eq7 hm7,
        hU_block, by omega⟩
    · exact ⟨0, 0, m, b, le_rfl, Nat.zero_le k, by omega, hbk,
        fun _ h1 h2 => by omega, hU_block, by omega⟩
  · -- No Ustr in 0 .. k - 1!
    by_cases hk0 : k = 0
    · exact ⟨0, 0, 0, 0, le_rfl, Nat.zero_le k, le_rfl, Nat.zero_le k,
        fun _ h1 h2 => by omega, fun _ h1 h2 => by omega, by omega⟩
    · have hno_Ustr : ∀ j < k - 1, ¬ (IsUniformAligned ((rats^[2 * j]) y) ∧
          2 * (Nat.digits 10 ((rats^[2 * j]) y)).count 1 < L ((rats^[2 * j]) y)) :=
        fun j hj h => hex ⟨j, by omega, h⟩
      have ⟨hk_le7, _⟩ := Ustr_free_prefix_bound hy hstep hno9_end (by omega) hno_Ustr
      exact ⟨0, 0, 0, 0, le_rfl, Nat.zero_le k, le_rfl, Nat.zero_le k,
        fun _ h1 h2 => by omega, fun _ h1 h2 => by omega, by omega⟩

/-! ### Part 3: Remaining finite-window non-uniform bound and H2 assembly -/

/-- Remaining structural lemma for H2: along any aligned stretch starting at a RATS-normal y
with L y >= 241, at most 10 indices lie outside two contiguous uniform-carry sub-intervals. -/
lemma aligned_two_uniform_intervals {y k : ℕ}
    (hy : RatsNormal y) (_hL : 241 ≤ L y)
    (hstep : ∀ i < k, AlignedPair ((rats^[2 * i]) y)) :
    ∃ a1 b1 a2 b2 : ℕ,
      a1 ≤ b1 ∧ b1 ≤ k ∧ a2 ≤ b2 ∧ b2 ≤ k ∧
      (∀ i, a1 ≤ i → i < b1 → IsUniformAligned ((rats^[2 * i]) y)) ∧
      (∀ i, a2 ≤ i → i < b2 → IsUniformAligned ((rats^[2 * i]) y)) ∧
      k ≤ (b1 - a1) + (b2 - a2) + 10 := by
  by_cases hk : k ≤ 2
  · exact ⟨0, 0, 0, 0, by omega, by omega, by omega, by omega,
      fun _ h1 h2 => by omega, fun _ h1 h2 => by omega, by omega⟩
  · let y1 := (rats^[2 * 1]) y
    have hy1 : RatsNormal y1 := orbit_normal hy 2
    have hshift : ∀ i, (rats^[2 * i]) y1 = (rats^[2 * (i + 1)]) y := by
      intro i; dsimp only [y1]
      rw [← Function.iterate_add_apply, show 2 * i + 2 * 1 = 2 * (i + 1) by omega]
    have hstep1 : ∀ i < k - 2, AlignedPair ((rats^[2 * i]) y1) := by
      intro i hi; rw [hshift]; exact hstep (i + 1) (by omega)
    have hno9_end : 9 ∉ Nat.digits 10 ((rats^[2 * (k - 2)]) y1) := by
      rw [hshift, show k - 2 + 1 = k - 1 by omega]
      have hal_last := hstep (k - 1) (by omega)
      intro h9
      have := head_add_last_le_nine_of_aligned (orbit_normal hy (2 * (k - 1)))
        hal_last.2.1 hal_last.2.2.1 9 h9
      omega
    obtain ⟨a1, b1, a2, b2, hab1, hb1, hab2, hb2, hu1, hu2, hlen⟩ :=
      core_aligned_two_uniform_intervals_proved hy1 hstep1 hno9_end
    refine ⟨a1 + 1, b1 + 1, a2 + 1, b2 + 1, by omega, by omega, by omega, by omega, ?_, ?_, by omega⟩
    · intro i hi1 hi2
      have := hu1 (i - 1) (by omega) (by omega)
      rw [hshift, show i - 1 + 1 = i by omega] at this
      exact this
    · intro i hi1 hi2
      have := hu2 (i - 1) (by omega) (by omega)
      rw [hshift, show i - 1 + 1 = i by omega] at this
      exact this

/-- Top-level assembly of H2. -/
theorem prove_H2 : H2 := by
  intro y k hypos hysort hyposd hL hstep
  have hy : RatsNormal y := ⟨hypos, hysort, hyposd⟩
  have hstep' : ∀ i < k, AlignedPair ((rats^[2 * i]) y) := by
    intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := hstep i hi
    exact ⟨h1, h2, h3, h4⟩
  exact aligned_two_uniform_intervals hy hL hstep'


end DevH2

theorem OMA.solution : OMA.R_oeis_a164338_R2_H2_R3_H2_R1.H2 := by
  unfold OMA.R_oeis_a164338_R2_H2_R3_H2_R1.H2
  exact DevH2.prove_H2
