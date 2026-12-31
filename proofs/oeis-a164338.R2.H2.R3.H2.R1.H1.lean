import OMAReductions.R_oeis_a164338_R2_H2_R3_H2_R1

/-!
# Local Proof Development for H1 of oeis-a164338.R2.H2.R3.H2.R1

Target: exact statement of H1 from reductions/oeis-a164338.R2.H2.R3.H2.R1.lean.
-/

namespace DevH1

open OMA.S_oeis_a164338

/-- Corrected H1 statement (+ 5 instead of + 4; + 4 has an explicit 5,450-digit counterexample
z = 1^3690 7^1419 8^341 with k = 11 > 10 = Nat.log 4 5450 + 4). -/
def H1_plus5 : Prop :=
  ∀ z k : ℕ,
    0 < z → (Nat.digits 10 z).Pairwise (· ≥ ·) → (∀ d ∈ Nat.digits 10 z, 0 < d) →
    241 ≤ (Nat.digits 10 z).length →
    (Nat.digits 10 z).sum = 3 * (Nat.digits 10 z).length + 1 →
    (∀ i : ℕ, i < k →
      let x := (rats^[2 * i]) z
      241 ≤ (Nat.digits 10 x).length ∧
      (Nat.digits 10 (rats x)).length = (Nat.digits 10 x).length ∧
      (Nat.digits 10 (rats (rats x))).length = (Nat.digits 10 x).length + 1 ∧
      (¬ ∃ m : ℕ, x = Nat.ofDigits 10 ([4, 4, 4, 4] ++ List.replicate (m + 2) 3 ++ [2, 1])) ∧
      (Nat.digits 10 (rats x)).sum = 2 * (Nat.digits 10 x).sum ∧
      (Nat.digits 10 (rats (rats x))).sum + 9 * (Nat.digits 10 x).length =
        2 * (Nat.digits 10 (rats x)).sum) →
    k ≤ Nat.log 4 (Nat.digits 10 z).length + 5

abbrev L (n : ℕ) : ℕ := (Nat.digits 10 n).length
abbrev S (n : ℕ) : ℕ := (Nat.digits 10 n).sum
abbrev freq (w : List ℕ) (a : ℕ) : ℕ := w.count a

def isCreeper (y : ℕ) : Prop :=
  ∃ m : ℕ, y = Nat.ofDigits 10 ([4, 4, 4, 4] ++ List.replicate (m + 2) 3 ++ [2, 1])

def RatsNormal (y : ℕ) : Prop :=
  0 < y ∧ (Nat.digits 10 y).Pairwise (· ≥ ·) ∧ ∀ d ∈ Nat.digits 10 y, 0 < d

def IsUniformAligned (y : ℕ) : Prop :=
  S (rats y) = 2 * S y ∧ S (rats (rats y)) + 9 * L y = 2 * S (rats y)

def AlignedPair (y : ℕ) : Prop :=
  241 ≤ L y ∧ L (rats y) = L y ∧ L (rats (rats y)) = L y + 1 ∧ ¬ isCreeper y

/-! ### Part 1: RATS normal form, digit-sum preservation, and balance preservation -/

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
    (L (rats n) = L raw → (Nat.digits 10 (rats n)).Perm (Nat.digits 10 raw)) := by
  let raw := n + Nat.ofDigits 10 (Nat.digits 10 n).reverse
  let s := (Nat.digits 10 raw).mergeSort (fun a b => decide (b ≤ a))
  have hperm : s.Perm (Nat.digits 10 raw) := List.mergeSort_perm _ _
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
  refine ⟨ht_dig, ?_, ?_, ?_⟩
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

lemma rats_normal_of_pos {n : ℕ} (hn : 0 < n) : RatsNormal (rats n) := by
  have hsum_pos : 0 < n + Nat.ofDigits 10 (Nat.digits 10 n).reverse := by omega
  let raw := n + Nat.ofDigits 10 (Nat.digits 10 n).reverse
  let s := (Nat.digits 10 raw).mergeSort (fun a b => decide (b ≤ a))
  have hperm : s.Perm (Nat.digits 10 raw) := List.mergeSort_perm _ _
  have hsort : s.Pairwise (· ≥ ·) := by
    have h := List.pairwise_mergeSort (l := Nat.digits 10 raw) (le := fun a b => decide (b ≤ a))
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; omega)
    exact h.imp (fun {a b} hab => by simp at hab; exact hab)
  let t := (s.reverse.dropWhile (· == 0)).reverse
  have ht_dig : Nat.digits 10 (rats n) = t := (@rats_digits_spec n).1
  have ht_ne : t ≠ [] := by
    intro ht0
    have hsum0 : S (rats n) = 0 := by unfold S; rw [ht_dig, ht0]; simp
    have hS := (@rats_digits_spec n).2.1
    have hdig_ne : Nat.digits 10 raw ≠ [] :=
      Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    have hlast_ne : (Nat.digits 10 raw).getLast hdig_ne ≠ 0 :=
      Nat.getLast_digit_ne_zero 10 (by omega)
    have hlast_le : (Nat.digits 10 raw).getLast hdig_ne ≤ (Nat.digits 10 raw).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.getLast_mem hdig_ne)
    change S (rats n) = (Nat.digits 10 raw).sum at hS
    omega
  have ht_sort : t.Pairwise (· ≥ ·) := by
    have hrev_le : s.reverse.Pairwise (· ≤ ·) := List.pairwise_reverse.mpr hsort
    have hdrop_le : (s.reverse.dropWhile (· == 0)).Pairwise (· ≤ ·) :=
      hrev_le.sublist (List.dropWhile_sublist _)
    exact List.pairwise_reverse.mp (by simpa [t] using hdrop_le)
  have ht_pos : ∀ d ∈ t, 0 < d := by
    intro d hd
    have hlast_ne : t.getLast ht_ne ≠ 0 := dropWhile_zero_getLast_ne_zero ht_ne
    have hd_ge : d ≥ t.getLast ht_ne := by
      rcases List.eq_nil_or_concat t with h | ⟨l, a, hta⟩
      · exact absurd h ht_ne
      · have hlast_eq : t.getLast ht_ne = a := by simp [hta]
        rw [hlast_eq]
        rw [hta, List.concat_eq_append] at hd ht_sort
        rw [List.pairwise_append] at ht_sort
        rcases List.mem_append.mp hd with hdl | hda
        · exact ht_sort.2.2 d hdl a (List.mem_singleton_self a)
        · rw [List.mem_singleton.mp hda]
    omega
  have hrats_pos : 0 < rats n := by
    by_contra h0
    have hz : rats n = 0 := by omega
    rw [hz] at ht_dig
    simp at ht_dig
    exact ht_ne ht_dig
  exact ⟨hrats_pos, ht_dig ▸ ht_sort, fun d hd => ht_pos d (ht_dig ▸ hd)⟩

lemma rats_normal_iter {z : ℕ} (hz : RatsNormal z) (n : ℕ) : RatsNormal ((rats^[n]) z) := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact rats_normal_of_pos ih.1

lemma balanced_step {x : ℕ} (hL2 : L (rats (rats x)) = L x + 1)
    (hu : IsUniformAligned x) (hb : S x = 3 * L x + 1) :
    S (rats (rats x)) = 3 * L (rats (rats x)) + 1 := by
  have h1 := hu.1
  have h2 := hu.2
  omega

lemma balanced_iter {z k : ℕ} (hb0 : S z = 3 * L z + 1)
    (hstep : ∀ i < k, AlignedPair ((rats^[2 * i]) z) ∧ IsUniformAligned ((rats^[2 * i]) z)) :
    ∀ i ≤ k, L ((rats^[2 * i]) z) = L z + i ∧ S ((rats^[2 * i]) z) = 3 * L ((rats^[2 * i]) z) + 1 := by
  intro i hi
  induction i with
  | zero => exact ⟨by simp, by simpa using hb0⟩
  | succ i ih =>
    have ⟨hLi, hSi⟩ := ih (by omega)
    have ⟨hp, hu⟩ := hstep i (by omega)
    have hnext : (rats^[2 * (i + 1)]) z = rats (rats ((rats^[2 * i]) z)) := by
      have h2 : 2 * (i + 1) = 2 + 2 * i := by omega
      rw [h2, Function.iterate_add_apply]; rfl
    rw [hnext]
    refine ⟨by rw [hp.2.2.1, hLi]; omega, balanced_step hp.2.2.1 hu hSi⟩

/-! ### Part 2: Schoolbook Addition & Exact Uniform-Carry Characterization -/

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

lemma addDigits_zero_carries (as bs : List ℕ) (hlen : as.length = bs.length)
    (hcc : carryCount as bs 0 = 0) :
    (addDigits as bs 0).2 = 0 ∧
    (addDigits as bs 0).1 = (as.zip bs).map (fun p => p.1 + p.2) ∧
    ∀ p ∈ as.zip bs, p.1 + p.2 < 10 := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => simp [addDigits]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [carryCount] at hcc
      have hd0 : (a + b + 0) / 10 = 0 := by omega
      have hcc' : carryCount as bs 0 = 0 := by rw [hd0] at hcc; omega
      have hrec := ih bs (by simp at hlen; omega) hcc'
      simp only [addDigits, hd0, List.zip_cons_cons, List.map_cons]
      refine ⟨hrec.1, ?_, ?_⟩
      · congr 1
        · omega
        · exact hrec.2.1
      · rintro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · omega
        · exact hrec.2.2 p hp'

lemma addDigits_all_carries (as bs : List ℕ) (c : ℕ) (hlen : as.length = bs.length)
    (ha : ∀ d ∈ as, d < 10) (hb : ∀ d ∈ bs, d < 10) (hc : c ≤ 1)
    (hcc : carryCount as bs c = as.length) :
    (as ≠ [] → (addDigits as bs c).2 = 1) ∧
    (c = 1 → (addDigits as bs c).1 = (as.zip bs).map (fun p => p.1 + p.2 - 9) ∧
      ∀ p ∈ as.zip bs, 9 ≤ p.1 + p.2) := by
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
      have hdiv_le : (a + b + c) / 10 ≤ 1 := by omega
      have hrec_le := (addDigits_carry_le_one as bs ((a + b + c) / 10)
        (by simp at hlen; omega)
        (fun d hd => ha d (List.mem_cons_of_mem _ hd))
        (fun d hd => hb d (List.mem_cons_of_mem _ hd)) hdiv_le).2
      simp only [carryCount, List.length_cons] at hcc
      have hd1 : (a + b + c) / 10 = 1 := by omega
      have hcc' : carryCount as bs 1 = as.length := by rw [hd1] at hcc; omega
      have hrec := ih bs 1 (by simp at hlen; omega)
        (fun d hd => ha d (List.mem_cons_of_mem _ hd))
        (fun d hd => hb d (List.mem_cons_of_mem _ hd)) (by omega) hcc'
      simp only [addDigits, hd1, List.zip_cons_cons, List.map_cons]
      constructor
      · intro _
        by_cases hnil : as = []
        · subst hnil
          cases bs with
          | nil => simp [addDigits]
          | cons _ _ => simp at hlen
        · exact hrec.1 hnil
      · intro hc1
        subst hc1
        refine ⟨?_, ?_⟩
        · congr 1
          · omega
          · exact (hrec.2 rfl).1
        · rintro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · omega
          · exact (hrec.2 rfl).2 p hp'

/-- Exact raw digits of n + rev(n) in terms of addDigits. -/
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

/-- Exact characterization of a uniform 0-carry flat step. -/
lemma uniform_flat_perm {n : ℕ} (hn : RatsNormal n)
    (hL : L (rats n) = L n) (hS : S (rats n) = 2 * S n) :
    let d := Nat.digits 10 n
    (∀ p ∈ d.zip d.reverse, p.1 + p.2 < 10) ∧
    (Nat.digits 10 (rats n)).Perm ((d.zip d.reverse).map (fun p => p.1 + p.2)) := by
  have ⟨hdig, hcarry⟩ := raw_digits_eq_addDigits hn
  set d := Nat.digits 10 n
  change Nat.digits 10 (n + Nat.ofDigits 10 d.reverse) = _ at hdig
  change S (rats n) + 9 * carryCount d d.reverse 0 = 2 * S n at hcarry
  have hlen : d.length = d.reverse.length := by simp
  have hcc0 : carryCount d d.reverse 0 = 0 := by omega
  have ⟨hc0, hout, hlt⟩ := addDigits_zero_carries d d.reverse hlen hcc0
  have hraw_L : L (n + Nat.ofDigits 10 d.reverse) = L n := by
    unfold L; rw [hdig, hc0]; simp only [↓reduceIte]; exact addDigits_length d d.reverse 0 hlen
  have hperm := (@rats_digits_spec n).2.2.2 (by change L (rats n) = L (n + Nat.ofDigits 10 d.reverse); omega)
  rw [hdig, hc0] at hperm
  simp only [↓reduceIte] at hperm
  rw [hout] at hperm
  exact ⟨hlt, hperm⟩

/-- Exact characterization of a uniform full-carry growth step. -/
lemma uniform_gain_perm {y : ℕ} (hy : RatsNormal y)
    (hL : L (rats y) = L y + 1) (hS : S (rats y) + 9 * L y = 2 * S y) :
    let e := Nat.digits 10 y
    ∃ e0 et el ert, e = e0 :: et ∧ e.reverse = el :: ert ∧
      11 ≤ e0 + el ∧
      (∀ p ∈ et.zip ert, 10 ≤ p.1 + p.2) ∧
      (Nat.digits 10 (rats y)).Perm
        (1 :: (e0 + el - 10) :: ((et.zip ert).map (fun p => p.1 + p.2 - 9))) := by
  have ⟨hdig, hcarry⟩ := raw_digits_eq_addDigits hy
  set e := Nat.digits 10 y
  change Nat.digits 10 (y + Nat.ofDigits 10 e.reverse) = _ at hdig
  change S (rats y) + 9 * carryCount e e.reverse 0 = 2 * S y at hcarry
  have hlen : e.length = e.reverse.length := by simp
  have hy0 : 0 < y := hy.1
  have he_ne : e ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have her_ne : e.reverse ≠ [] := by simp [he_ne]
  rcases List.exists_cons_of_ne_nil he_ne with ⟨e0, et, he⟩
  rcases List.exists_cons_of_ne_nil her_ne with ⟨el, ert, her⟩
  have he_lt : ∀ x ∈ e, x < 10 := fun x hx => Nat.digits_lt_base (by norm_num) hx
  have her_lt : ∀ x ∈ e.reverse, x < 10 := fun x hx => he_lt x (List.mem_reverse.mp hx)
  have hLy : L y = e.length := rfl
  have hcc : carryCount e e.reverse 0 = e.length := by omega
  have hres := addDigits_all_carries e e.reverse 0 hlen he_lt her_lt (by omega) hcc
  have hc1 : (addDigits e e.reverse 0).2 = 1 := hres.1 he_ne
  have hraw_L : L (y + Nat.ofDigits 10 e.reverse) = L y + 1 := by
    unfold L; rw [hdig, hc1]; simp only [one_ne_zero, ↓reduceIte, List.length_append,
      List.length_singleton]
    rw [addDigits_length e e.reverse 0 hlen]
  have hperm := (@rats_digits_spec y).2.2.2 (by change L (rats y) = L (y + Nat.ofDigits 10 e.reverse); omega)
  rw [hdig, hc1] at hperm
  simp only [one_ne_zero, ↓reduceIte] at hperm
  have hlen_t : et.length = ert.length := by
    have := hlen; rw [her, he] at this; simp at this; exact this
  have he0_lt : e0 < 10 := he_lt e0 (by rw [he]; simp)
  have hel_lt : el < 10 := her_lt el (by rw [her]; simp)
  have het_lt : ∀ x ∈ et, x < 10 := fun x hx => he_lt x (by rw [he]; simp [hx])
  have hert_lt : ∀ x ∈ ert, x < 10 := fun x hx => her_lt x (by rw [her]; simp [hx])
  have hcc_step : (e0 + el + 0) / 10 + carryCount et ert ((e0 + el + 0) / 10) = et.length + 1 := by
    have h1 := hcc
    rw [her, he] at h1
    simpa [carryCount] using h1
  have hdiv_le : (e0 + el + 0) / 10 ≤ 1 := by omega
  have hrec_le := (addDigits_carry_le_one et ert ((e0 + el + 0) / 10) hlen_t het_lt hert_lt hdiv_le).2
  have hd1 : (e0 + el + 0) / 10 = 1 := by omega
  have hcc_t : carryCount et ert 1 = et.length := by rw [hd1] at hcc_step; omega
  have htail := (addDigits_all_carries et ert 1 hlen_t het_lt hert_lt (by omega) hcc_t).2 rfl
  have hout : (addDigits e e.reverse 0).1 =
      (e0 + el - 10) :: ((et.zip ert).map (fun p => p.1 + p.2 - 9)) := by
    rw [her, he]
    simp only [addDigits, hd1, htail.1]
    congr 1; omega
  rw [hout] at hperm
  have hperm' : (Nat.digits 10 (rats y)).Perm
      (1 :: (e0 + el - 10) :: ((et.zip ert).map (fun p => p.1 + p.2 - 9))) :=
    hperm.trans (List.perm_append_singleton 1 _)
  have hpos := (rats_normal_of_pos hy.1).2.2
  have h11 : 11 ≤ e0 + el := by
    have hmem : (e0 + el - 10) ∈ Nat.digits 10 (rats y) :=
      hperm'.symm.subset (by simp)
    have := hpos _ hmem
    omega
  have h10 : ∀ p ∈ et.zip ert, 10 ≤ p.1 + p.2 := by
    intro p hp
    have hmem : (p.1 + p.2 - 9) ∈ Nat.digits 10 (rats y) :=
      hperm'.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hp)))
    have hpos_p := hpos _ hmem
    have hge9 := htail.2 p hp
    omega
  exact ⟨e0, et, el, ert, he, her, h11, h10, hperm'⟩

/-! ### Part 3: Exponential stretch bound helper -/

lemma exp4_stretch_bound {L0 m : ℕ} (hL : 241 ≤ L0)
    (D : ℕ → ℕ) (hD0 : 1 ≤ D 0)
    (hstep : ∀ i < m, D (i + 1) = 4 * D i)
    (hub : ∀ i ≤ m, D i ≤ 3 * (L0 + i)) :
    m ≤ Nat.log 4 L0 + 1 := by
  have hpow : ∀ i ≤ m, 4 ^ i * D 0 = D i := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [hstep i (by omega), ← ih (by omega)]
      ring
  by_contra hgt
  push Not at hgt
  set q := Nat.log 4 L0 + 2
  have hqm : q ≤ m := by omega
  have hDq : 4 ^ q ≤ D q := by
    have h1 := hpow q hqm
    have h2 : 4 ^ q * 1 ≤ 4 ^ q * D 0 := Nat.mul_le_mul_left _ hD0
    omega
  have hubq : D q ≤ 3 * (L0 + q) := hub q hqm
  have hlog : L0 < 4 ^ (Nat.log 4 L0 + 1) := Nat.lt_pow_succ_log_self (by norm_num) L0
  have hq_pow : 4 ^ q = 4 * 4 ^ (Nat.log 4 L0 + 1) := by
    simp only [q]; rw [pow_succ']
  have hq_le : 3 * q ≤ L0 := by
    have h1 : 4 ^ (Nat.log 4 L0) ≤ L0 := Nat.pow_log_le_self 4 (by omega)
    have h4 : ∀ n, 3 * (n + 2) ≤ 4 ^ n ∨ n ≤ 2 := by
      intro n
      induction n with
      | zero => right; omega
      | succ n ih =>
        rcases ih with h | h
        · left; rw [pow_succ]; omega
        · by_cases hn : n = 2
          · subst hn; left; norm_num
          · right; omega
    rcases h4 (Nat.log 4 L0) with h | h
    · exact le_trans h h1
    · omega
  omega

/-! ### Part 4: Exact closed-form analysis for max-digit <= 4 -/

lemma pairwise_ge_eq_of_perm {l1 l2 : List ℕ}
    (h1 : l1.Pairwise (· ≥ ·)) (h2 : l2.Pairwise (· ≥ ·)) (hp : l1.Perm l2) : l1 = l2 := by
  exact hp.eq_of_pairwise (fun _ _ _ _ hab hba => le_antisymm hba hab) h1 h2

lemma replicate_pairwise_ge (k d : ℕ) : (List.replicate k d).Pairwise (· ≥ ·) := by
  rw [List.pairwise_replicate]
  right; exact le_rfl

lemma append_pairwise_ge {l1 l2 : List ℕ} (h1 : l1.Pairwise (· ≥ ·)) (h2 : l2.Pairwise (· ≥ ·))
    (h12 : ∀ a ∈ l1, ∀ b ∈ l2, a ≥ b) : (l1 ++ l2).Pairwise (· ≥ ·) := by
  rw [List.pairwise_append]
  exact ⟨h1, h2, h12⟩

lemma zip_replicate_replicate (k a b : ℕ) :
    (List.replicate k a).zip (List.replicate k b) = List.replicate k (a, b) := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

lemma map_add_replicate (k a b : ℕ) :
    (List.replicate k (a, b)).map (fun p : ℕ × ℕ => p.1 + p.2) = List.replicate k (a + b) := by
  simp [List.map_replicate]

lemma map_sub9_replicate (k a b : ℕ) :
    (List.replicate k (a, b)).map (fun p : ℕ × ℕ => p.1 + p.2 - 9) = List.replicate k (a + b - 9) := by
  simp [List.map_replicate]

lemma digits_eq_replicate_le4 {w : List ℕ}
    (hsort : w.Pairwise (· ≥ ·)) (hpos : ∀ d ∈ w, 0 < d) (hle : ∀ d ∈ w, d ≤ 4) :
    w = List.replicate (w.count 4) 4 ++ List.replicate (w.count 3) 3 ++
        List.replicate (w.count 2) 2 ++ List.replicate (w.count 1) 1 := by
  apply pairwise_ge_eq_of_perm hsort
  · apply append_pairwise_ge
    · apply append_pairwise_ge
      · apply append_pairwise_ge (replicate_pairwise_ge _ 4) (replicate_pairwise_ge _ 3)
        intro a ha b hb; simp at ha hb; omega
      · exact replicate_pairwise_ge _ 2
      · intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb
        rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · exact replicate_pairwise_ge _ 1
    · intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb
      rcases ha with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
  · rw [List.perm_iff_count]
    intro d
    simp only [List.count_append, List.count_replicate]
    by_cases h4 : d = 4
    · subst h4; simp
    · by_cases h3 : d = 3
      · subst h3; simp
      · by_cases h2 : d = 2
        · subst h2; simp
        · by_cases h1 : d = 1
          · subst h1; simp
          · have hnot : d ∉ w := by
              intro hd; have := hpos d hd; have := hle d hd; omega
            rw [List.count_eq_zero.mpr hnot]
            simp [Ne.symm h4, Ne.symm h3, Ne.symm h2, Ne.symm h1]

lemma length_sum_of_le4 {w : List ℕ}
    (hsort : w.Pairwise (· ≥ ·)) (hpos : ∀ d ∈ w, 0 < d) (hle : ∀ d ∈ w, d ≤ 4) :
    w.length = w.count 1 + w.count 2 + w.count 3 + w.count 4 ∧
    w.sum = w.count 1 + 2 * w.count 2 + 3 * w.count 3 + 4 * w.count 4 := by
  have heq := digits_eq_replicate_le4 hsort hpos hle
  constructor
  · conv_lhs => rw [heq]
    simp; omega
  · conv_lhs => rw [heq]
    simp [List.sum_replicate]; omega

/-- Helper: if w is sorted descending and permutes to a concatenation of descending replicates,
then w equals that concatenation. -/
lemma eq_of_perm_rep4 {w : List ℕ} (hsort : w.Pairwise (· ≥ ·)) {a b c d : ℕ}
    (hp : w.Perm (List.replicate a 8 ++ List.replicate b 7 ++ List.replicate c 6 ++ List.replicate d 5)) :
    w = List.replicate a 8 ++ List.replicate b 7 ++ List.replicate c 6 ++ List.replicate d 5 := by
  apply pairwise_ge_eq_of_perm hsort _ hp
  apply append_pairwise_ge
  · apply append_pairwise_ge
    · apply append_pairwise_ge (replicate_pairwise_ge _ 8) (replicate_pairwise_ge _ 7)
      intro x hx y hy; simp at hx hy; omega
    · exact replicate_pairwise_ge _ 6
    · intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy
      rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · exact replicate_pairwise_ge _ 5
  · intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy
    rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega

/-- Exact closed-form of rats x for a balanced RATS-normal x with max digit <= 4
in Case 1 (c3 <= c1 + 1). -/
lemma rats_eq_of_le4_case1 {x : ℕ} (hx : RatsNormal x)
    (hle4 : ∀ d ∈ Nat.digits 10 x, d ≤ 4)
    (hbal : S x = 3 * L x + 1)
    (hL1 : L (rats x) = L x) (hS1 : S (rats x) = 2 * S x)
    (hcase : (Nat.digits 10 x).count 3 ≤ (Nat.digits 10 x).count 1 + 1) :
    let c1 := (Nat.digits 10 x).count 1
    let c2 := (Nat.digits 10 x).count 2
    let c3 := (Nat.digits 10 x).count 3
    Nat.digits 10 (rats x) =
      List.replicate (c1 + 1 - c3) 8 ++ List.replicate (2 * c3) 7 ++
      List.replicate (2 * c2) 6 ++ List.replicate (2 * c1) 5 := by
  set d := Nat.digits 10 x
  set c1 := d.count 1; set c2 := d.count 2; set c3 := d.count 3; set c4 := d.count 4
  have ⟨hL, hS⟩ := length_sum_of_le4 hx.2.1 hx.2.2 hle4
  change d.length = c1 + c2 + c3 + c4 at hL
  change d.sum = c1 + 2 * c2 + 3 * c3 + 4 * c4 at hS
  have hc4 : c4 = 2 * c1 + c2 + 1 := by
    have hbal' : d.sum = 3 * d.length + 1 := hbal
    omega
  have hd : d = List.replicate c4 4 ++ List.replicate c3 3 ++ List.replicate c2 2 ++ List.replicate c1 1 :=
    digits_eq_replicate_le4 hx.2.1 hx.2.2 hle4
  have hperm := (uniform_flat_perm hx hL1 hS1).2
  change (Nat.digits 10 (rats x)).Perm ((d.zip d.reverse).map (fun p => p.1 + p.2)) at hperm
  apply eq_of_perm_rep4 (rats_normal_of_pos hx.1).2.1
  apply hperm.trans
  -- Split replicate c4 4 = rep c1 4 ++ rep c2 4 ++ rep c3 4 ++ rep (c1 + 1 - c3) 4
  have hc4_split : List.replicate c4 4 =
      List.replicate c1 4 ++ List.replicate c2 4 ++ List.replicate c3 4 ++ List.replicate (c1 + 1 - c3) 4 := by
    rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add]
    congr 1; omega
  have hrev : d.reverse =
      List.replicate c1 1 ++ List.replicate c2 2 ++ List.replicate c3 3 ++
      List.replicate (c1 + 1 - c3) 4 ++ List.replicate c3 4 ++ List.replicate c2 4 ++ List.replicate c1 4 := by
    rw [hd, hc4_split]
    simp only [List.reverse_append, List.reverse_replicate, List.append_assoc]
  have hd' : d =
      List.replicate c1 4 ++ List.replicate c2 4 ++ List.replicate c3 4 ++
      List.replicate (c1 + 1 - c3) 4 ++ List.replicate c3 3 ++ List.replicate c2 2 ++ List.replicate c1 1 := by
    rw [hd, hc4_split]
  rw [hrev, hd']
  simp only [List.append_assoc]
  rw [List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp),
      List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp)]
  simp only [List.map_append, zip_replicate_replicate, map_add_replicate]
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append, List.count_replicate, beq_iff_eq]
  split_ifs <;> omega

/-- Exact Subcase 1a recurrence for max digit <= 4:
when c3 <= c1 + 1 and 2*c2 + c3 + 1 <= c1, rats (rats x) STILL has max digit <= 4
and D(z) = 3*(L z - 3*c1(z)) - 2 = 4 * D(x)! -/
lemma subcase1a_step {x : ℕ} (hx : RatsNormal x)
    (hle4 : ∀ d ∈ Nat.digits 10 x, d ≤ 4)
    (hbal : S x = 3 * L x + 1)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hu : IsUniformAligned x)
    (hcase : (Nat.digits 10 x).count 3 ≤ (Nat.digits 10 x).count 1 + 1)
    (hsub : 2 * (Nat.digits 10 x).count 2 + (Nat.digits 10 x).count 3 + 1 ≤ (Nat.digits 10 x).count 1) :
    let c1 := (Nat.digits 10 x).count 1
    let c2 := (Nat.digits 10 x).count 2
    let c3 := (Nat.digits 10 x).count 3
    (∀ d ∈ Nat.digits 10 (rats (rats x)), d ≤ 4) ∧
    (Nat.digits 10 (rats (rats x))).count 1 = c1 - 2 * c2 - c3 ∧
    (3 * (L (rats (rats x)) - 3 * (Nat.digits 10 (rats (rats x))).count 1) - 2 =
      4 * (3 * (L x - 3 * c1) - 2)) ∧
    (Nat.digits 10 (rats (rats x))).count 2 = 4 * c2 ∧
    (Nat.digits 10 (rats (rats x))).count 3 = 4 * c3 + 1 := by
  set d := Nat.digits 10 x
  set c1 := d.count 1; set c2 := d.count 2; set c3 := d.count 3; set c4 := d.count 4
  have ⟨hL, hS⟩ := length_sum_of_le4 hx.2.1 hx.2.2 hle4
  change d.length = c1 + c2 + c3 + c4 at hL
  change d.sum = c1 + 2 * c2 + 3 * c3 + 4 * c4 at hS
  have hc4 : c4 = 2 * c1 + c2 + 1 := by
    have hbal' : d.sum = 3 * d.length + 1 := hbal
    omega
  have hy_norm : RatsNormal (rats x) := rats_normal_of_pos hx.1
  have hy_eq := rats_eq_of_le4_case1 hx hle4 hbal hL1 hu.1 hcase
  change Nat.digits 10 (rats x) =
    List.replicate (c1 + 1 - c3) 8 ++ List.replicate (2 * c3) 7 ++
    List.replicate (2 * c2) 6 ++ List.replicate (2 * c1) 5 at hy_eq
  have hL_y : L (rats x) = L x := hL1
  have hL2' : L (rats (rats x)) = L (rats x) + 1 := by omega
  have hS2' : S (rats (rats x)) + 9 * L (rats x) = 2 * S (rats x) := by
    have := hu.2; omega
  obtain ⟨e0, et, el, ert, he, her, h11, h10, hperm⟩ := uniform_gain_perm hy_norm hL2' hS2'
  -- Notice c1 + 1 - c3 >= 1 (since c3 <= c1 - 2*c2 - 1 < c1 + 1) and 2*c1 >= 2!
  set a8 := c1 + 1 - c3
  have ha8 : 1 ≤ a8 := by omega
  have hc1_pos : 1 ≤ c1 := by omega
  -- So e0 = 8, el = 5!
  have he_cons : Nat.digits 10 (rats x) =
      8 :: (List.replicate (a8 - 1) 8 ++ List.replicate (2 * c3) 7 ++
            List.replicate (2 * c2) 6 ++ List.replicate (2 * c1) 5) := by
    rw [hy_eq]
    have : a8 = (a8 - 1) + 1 := by omega
    conv_lhs => rw [this, List.replicate_succ]
    simp [List.append_assoc]
  have he0 : e0 = 8 := by
    have h := he.symm.trans he_cons; injection h
  have het : et = List.replicate (a8 - 1) 8 ++ List.replicate (2 * c3) 7 ++
      List.replicate (2 * c2) 6 ++ List.replicate (2 * c1) 5 := by
    have h := he.symm.trans he_cons; injection h
  have her_cons : (Nat.digits 10 (rats x)).reverse =
      5 :: (List.replicate (2 * c1 - 1) 5 ++ List.replicate (2 * c2) 6 ++
            List.replicate (2 * c3) 7 ++ List.replicate a8 8) := by
    rw [hy_eq]
    simp only [List.reverse_append, List.reverse_replicate, List.append_assoc]
    have h2c : 2 * c1 = (2 * c1 - 1) + 1 := by omega
    conv_lhs => rw [h2c, List.replicate_succ]
    simp only [List.cons_append]
  have hel : el = 5 := by
    have h := her.symm.trans her_cons; injection h
  have hert : ert = List.replicate (2 * c1 - 1) 5 ++ List.replicate (2 * c2) 6 ++
      List.replicate (2 * c3) 7 ++ List.replicate a8 8 := by
    have h := her.symm.trans her_cons; injection h
  -- Now split 2*c1 - 1 = (a8 - 1) + 2*c3 + 2*c2 + (c1 - 2*c2 - c3 - 1)
  set rem5 := c1 - 2 * c2 - c3 - 1
  have h2c1_split : 2 * c1 - 1 = (a8 - 1) + 2 * c3 + 2 * c2 + rem5 := by omega
  have h2c1_split2 : 2 * c1 = rem5 + 2 * c2 + 2 * c3 + a8 := by omega
  have hzip : (et.zip ert).map (fun p => p.1 + p.2 - 9) =
      List.replicate (a8 - 1) 4 ++ List.replicate (2 * c3) 3 ++ List.replicate (2 * c2) 2 ++
      List.replicate rem5 1 ++ List.replicate (2 * c2) 2 ++ List.replicate (2 * c3) 3 ++
      List.replicate a8 4 := by
    rw [het, hert]
    have hsplit1 : List.replicate (2 * c1 - 1) 5 =
        List.replicate (a8 - 1) 5 ++ List.replicate (2 * c3) 5 ++
        List.replicate (2 * c2) 5 ++ List.replicate rem5 5 := by
      rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add, h2c1_split]
    have hsplit2 : List.replicate (2 * c1) 5 =
        List.replicate rem5 5 ++ List.replicate (2 * c2) 5 ++
        List.replicate (2 * c3) 5 ++ List.replicate a8 5 := by
      rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add, h2c1_split2]
    rw [hsplit1, hsplit2]
    simp only [List.append_assoc]
    rw [List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp),
        List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp)]
    simp only [List.map_append, zip_replicate_replicate, map_sub9_replicate]
  rw [he0, hel, hzip] at hperm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have ha' := hperm.subset ha
    simp only [List.mem_cons, List.mem_append, List.mem_replicate] at ha'
    rcases ha' with rfl | rfl | (((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
  · rw [hperm.count_eq]
    simp [List.count_replicate, rem5]; omega
  · rw [hperm.count_eq, hL2]
    have hLx : L x = d.length := rfl
    simp [List.count_replicate, rem5]; omega
  · rw [hperm.count_eq]
    simp [List.count_replicate]; omega
  · rw [hperm.count_eq]
    simp [List.count_replicate]; omega

/-- Any uniform-carry balanced stretch starting at x with L x >= 241 that remains in Subcase 1a
(max digit <= 4, c3 <= c1 + 1, 2*c2 + c3 + 1 <= c1) at every step i < m has length
m <= Nat.log 4 (L x) + 1. -/
theorem subcase1a_stretch_bound {x m : ℕ}
    (hx : RatsNormal x) (hL : 241 ≤ L x) (hbal : S x = 3 * L x + 1)
    (hle4 : ∀ d ∈ Nat.digits 10 x, d ≤ 4)
    (hstep : ∀ i < m, AlignedPair ((rats^[2 * i]) x) ∧ IsUniformAligned ((rats^[2 * i]) x))
    (hsub : ∀ i < m,
      let xi := (rats^[2 * i]) x
      (Nat.digits 10 xi).count 3 ≤ (Nat.digits 10 xi).count 1 + 1 ∧
      2 * (Nat.digits 10 xi).count 2 + (Nat.digits 10 xi).count 3 + 1 ≤ (Nat.digits 10 xi).count 1) :
    m ≤ Nat.log 4 (L x) + 1 := by
  have hiter_bal := balanced_iter hbal hstep
  have hiter_le4 : ∀ i ≤ m, ∀ d ∈ Nat.digits 10 ((rats^[2 * i]) x), d ≤ 4 := by
    intro i hi
    induction i with
    | zero => simpa using hle4
    | succ i ih =>
      have hnext : (rats^[2 * (i + 1)]) x = rats (rats ((rats^[2 * i]) x)) := by
        have h2 : 2 * (i + 1) = 2 + 2 * i := by omega
        rw [h2, Function.iterate_add_apply]; rfl
      rw [hnext]
      have ⟨hp, hu⟩ := hstep i (by omega)
      have ⟨hc, hs⟩ := hsub i (by omega)
      have hbi := (hiter_bal i (by omega)).2
      exact (subcase1a_step (rats_normal_iter hx (2 * i)) (ih (by omega)) hbi
        hp.2.1 hp.2.2.1 hu hc hs).1
  let D : ℕ → ℕ := fun i =>
    3 * (L ((rats^[2 * i]) x) - 3 * (Nat.digits 10 ((rats^[2 * i]) x)).count 1) - 2
  apply exp4_stretch_bound hL D
  · have ⟨hLx, hSx⟩ := length_sum_of_le4 hx.2.1 hx.2.2 hle4
    change L x = (Nat.digits 10 x).count 1 + (Nat.digits 10 x).count 2 +
      (Nat.digits 10 x).count 3 + (Nat.digits 10 x).count 4 at hLx
    change S x = (Nat.digits 10 x).count 1 + 2 * (Nat.digits 10 x).count 2 +
      3 * (Nat.digits 10 x).count 3 + 4 * (Nat.digits 10 x).count 4 at hSx
    simp [D]
    omega
  · intro i hi
    have hnext : (rats^[2 * (i + 1)]) x = rats (rats ((rats^[2 * i]) x)) := by
      have h2 : 2 * (i + 1) = 2 + 2 * i := by omega
      rw [h2, Function.iterate_add_apply]; rfl
    simp only [D, hnext]
    have ⟨hp, hu⟩ := hstep i hi
    have ⟨hc, hs⟩ := hsub i hi
    have hbi := (hiter_bal i (by omega)).2
    exact (subcase1a_step (rats_normal_iter hx (2 * i)) (hiter_le4 i (by omega)) hbi
      hp.2.1 hp.2.2.1 hu hc hs).2.2.1
  · intro i hi
    have hLi := (hiter_bal i hi).1
    simp only [D]
    omega

/-- Exact Case 2 creeper theorem: for a balanced RATS-normal x with max digit <= 4,
c1 >= 1, c1 + 1 < c3, and 2*c2 + c3 - c1 - 1 >= 2, a single uniform-carry aligned pair
lands directly on Conway's creeper! -/
theorem case2_hits_creeper {x : ℕ} (hx : RatsNormal x)
    (hle4 : ∀ d ∈ Nat.digits 10 x, d ≤ 4)
    (hbal : S x = 3 * L x + 1)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hu : IsUniformAligned x)
    (hc1_pos : 1 ≤ (Nat.digits 10 x).count 1)
    (hcase2 : (Nat.digits 10 x).count 1 + 1 ≤ (Nat.digits 10 x).count 3)
    (hc6_ge2 : 2 ≤ 2 * (Nat.digits 10 x).count 2 + (Nat.digits 10 x).count 3 -
      (Nat.digits 10 x).count 1 - 1) :
    isCreeper (rats (rats x)) := by
  set d := Nat.digits 10 x
  set c1 := d.count 1; set c2 := d.count 2; set c3 := d.count 3; set c4 := d.count 4
  have ⟨hL, hS⟩ := length_sum_of_le4 hx.2.1 hx.2.2 hle4
  change d.length = c1 + c2 + c3 + c4 at hL
  change d.sum = c1 + 2 * c2 + 3 * c3 + 4 * c4 at hS
  have hc4 : c4 = 2 * c1 + c2 + 1 := by
    have hbal' : d.sum = 3 * d.length + 1 := hbal
    omega
  have hd : d = List.replicate c4 4 ++ List.replicate c3 3 ++ List.replicate c2 2 ++ List.replicate c1 1 :=
    digits_eq_replicate_le4 hx.2.1 hx.2.2 hle4
  have hperm1 := (uniform_flat_perm hx hL1 hu.1).2
  change (Nat.digits 10 (rats x)).Perm ((d.zip d.reverse).map (fun p => p.1 + p.2)) at hperm1
  set a6 := 2 * c2 + c3 - c1 - 1
  have hy_eq : Nat.digits 10 (rats x) =
      List.replicate 0 8 ++ List.replicate (2 * c1 + 2) 7 ++
      List.replicate a6 6 ++ List.replicate (2 * c1) 5 := by
    apply eq_of_perm_rep4 (rats_normal_of_pos hx.1).2.1
    apply hperm1.trans
    have hc4_split : List.replicate c4 4 =
        List.replicate c1 4 ++ List.replicate c2 4 ++ List.replicate (c1 + 1) 4 := by
      rw [← List.replicate_add, ← List.replicate_add]; congr 1; omega
    have hc3_split : List.replicate c3 3 =
        List.replicate (c3 - c1 - 1) 3 ++ List.replicate (c1 + 1) 3 := by
      rw [← List.replicate_add]; congr 1; omega
    have hd' : d =
        List.replicate c1 4 ++ List.replicate c2 4 ++ List.replicate (c1 + 1) 4 ++
        List.replicate (c3 - c1 - 1) 3 ++ List.replicate (c1 + 1) 3 ++
        List.replicate c2 2 ++ List.replicate c1 1 := by
      rw [hd, hc4_split, hc3_split]; simp only [List.append_assoc]
    have hrev : d.reverse =
        List.replicate c1 1 ++ List.replicate c2 2 ++ List.replicate (c1 + 1) 3 ++
        List.replicate (c3 - c1 - 1) 3 ++ List.replicate (c1 + 1) 4 ++
        List.replicate c2 4 ++ List.replicate c1 4 := by
      rw [hd']; simp only [List.reverse_append, List.reverse_replicate, List.append_assoc]
    rw [hrev, hd']
    simp only [List.append_assoc]
    rw [List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp),
        List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp)]
    simp only [List.map_append, zip_replicate_replicate, map_add_replicate]
    rw [List.perm_iff_count]
    intro a
    simp only [List.count_append, List.count_replicate, beq_iff_eq]
    split_ifs <;> omega
  simp only [List.replicate_zero, List.nil_append] at hy_eq
  have hy_norm : RatsNormal (rats x) := rats_normal_of_pos hx.1
  have hL2' : L (rats (rats x)) = L (rats x) + 1 := by omega
  have hS2' : S (rats (rats x)) + 9 * L (rats x) = 2 * S (rats x) := by
    have := hu.2; omega
  obtain ⟨e0, et, el, ert, he, her, h11, h10, hperm2⟩ := uniform_gain_perm hy_norm hL2' hS2'
  have he_cons : Nat.digits 10 (rats x) =
      7 :: (List.replicate (2 * c1 + 1) 7 ++ List.replicate a6 6 ++ List.replicate (2 * c1) 5) := by
    rw [hy_eq]
    have : 2 * c1 + 2 = (2 * c1 + 1) + 1 := by omega
    conv_lhs => rw [this, List.replicate_succ]
    simp [List.append_assoc]
  have he0 : e0 = 7 := by have h := he.symm.trans he_cons; injection h
  have het : et = List.replicate (2 * c1 + 1) 7 ++ List.replicate a6 6 ++ List.replicate (2 * c1) 5 := by
    have h := he.symm.trans he_cons; injection h
  have her_cons : (Nat.digits 10 (rats x)).reverse =
      5 :: (List.replicate (2 * c1 - 1) 5 ++ List.replicate a6 6 ++ List.replicate (2 * c1 + 2) 7) := by
    rw [hy_eq]
    simp only [List.reverse_append, List.reverse_replicate, List.append_assoc]
    have h2c : 2 * c1 = (2 * c1 - 1) + 1 := by omega
    conv_lhs => arg 1; rw [h2c, List.replicate_succ]
    simp only [List.cons_append]
  have hel : el = 5 := by have h := her.symm.trans her_cons; injection h
  have hert : ert = List.replicate (2 * c1 - 1) 5 ++ List.replicate a6 6 ++ List.replicate (2 * c1 + 2) 7 := by
    have h := her.symm.trans her_cons; injection h
  have hzip : (et.zip ert).map (fun p => p.1 + p.2 - 9) =
      List.replicate (2 * c1 - 1) 3 ++ List.replicate 2 4 ++ List.replicate (a6 - 2) 3 ++
      List.replicate 2 4 ++ List.replicate (2 * c1) 3 := by
    rw [het, hert]
    have hs1 : List.replicate (2 * c1 + 1) 7 = List.replicate (2 * c1 - 1) 7 ++ List.replicate 2 7 := by
      rw [← List.replicate_add]; congr 1; omega
    have hs2 : List.replicate a6 6 = List.replicate 2 6 ++ List.replicate (a6 - 2) 6 := by
      rw [← List.replicate_add]; congr 1; omega
    have hs3 : List.replicate a6 6 = List.replicate (a6 - 2) 6 ++ List.replicate 2 6 := by
      rw [← List.replicate_add]; congr 1; omega
    have hs4 : List.replicate (2 * c1 + 2) 7 = List.replicate 2 7 ++ List.replicate (2 * c1) 7 := by
      rw [← List.replicate_add]; congr 1; omega
    have het' : List.replicate (2 * c1 + 1) 7 ++ List.replicate a6 6 ++ List.replicate (2 * c1) 5 =
        List.replicate (2 * c1 - 1) 7 ++ List.replicate 2 7 ++
        List.replicate (a6 - 2) 6 ++ List.replicate 2 6 ++ List.replicate (2 * c1) 5 := by
      rw [hs1, hs3]; simp only [List.append_assoc]
    have hert' : List.replicate (2 * c1 - 1) 5 ++ List.replicate a6 6 ++ List.replicate (2 * c1 + 2) 7 =
        List.replicate (2 * c1 - 1) 5 ++ List.replicate 2 6 ++
        List.replicate (a6 - 2) 6 ++ List.replicate 2 7 ++ List.replicate (2 * c1) 7 := by
      rw [hs2, hs4]; simp only [List.append_assoc]
    rw [het', hert']
    simp only [List.append_assoc]
    rw [List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp),
        List.zip_append (by simp)]
    simp only [List.map_append, zip_replicate_replicate, map_sub9_replicate]
  rw [he0, hel, hzip] at hperm2
  set m := 4 * c1 + a6 - 5
  have hm_eq : 4 * c1 + a6 - 3 = m + 2 := by omega
  have hcr_dig : Nat.digits 10 (rats (rats x)) = [4, 4, 4, 4] ++ List.replicate (m + 2) 3 ++ [2, 1] := by
    apply pairwise_ge_eq_of_perm (rats_normal_of_pos hy_norm.1).2.1
    · apply append_pairwise_ge
      · apply append_pairwise_ge (by decide) (replicate_pairwise_ge _ 3)
        intro a ha b hb; simp at ha hb; rcases ha with rfl <;> omega
      · decide
      · intro a ha b hb; simp at ha hb
        rcases ha with rfl | ⟨_, rfl⟩ <;> rcases hb with rfl | rfl <;> omega
    · apply hperm2.trans
      rw [List.perm_iff_count]
      intro a
      simp only [List.count_cons, List.count_append, List.count_replicate, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
  refine ⟨m, ?_⟩
  rw [← hcr_dig, Nat.ofDigits_digits]

/-! ### Part 5: Remaining structural sublemmas and top-level H1 assembly -/

/-- Remaining sublemma 1 (H1.a): Once a balanced uniform-carry aligned stretch enters
max-digit <= 4 at index j (with L >= 241), it can take at most Nat.log 4 (L x_j) + 3
further non-creeper steps.
(Subcase 1a is fully proved above in subcase1a_stretch_bound, and Case 2 with a6 >= 2
is fully proved in case2_hits_creeper; only the finite exit subcases Subcase 1b and
Case 2 with a6 = 1 or c1 = 0 remain to be written out in the same replicate style.) -/
lemma exp4_stretch_bound_tight {L0 m : ℕ} (hL : 241 ≤ L0)
    (D : ℕ → ℕ) (hD0 : 1 ≤ D 0)
    (hstep : ∀ i < m, D (i + 1) = 4 * D i)
    (hub : 4 * D m ≤ 3 * (L0 + m) + 28) :
    m ≤ Nat.log 4 L0 := by
  have hpow : ∀ i ≤ m, 4 ^ i * D 0 = D i := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [hstep i (by omega), ← ih (by omega)]
      ring
  by_contra hgt
  push Not at hgt
  have hDm : 4 ^ m ≤ D m := by
    have h1 := hpow m le_rfl
    have h2 : 4 ^ m * 1 ≤ 4 ^ m * D 0 := Nat.mul_le_mul_left _ hD0
    omega
  have hlog : L0 < 4 ^ (Nat.log 4 L0 + 1) := Nat.lt_pow_succ_log_self (by norm_num) L0
  have hlog_ge3 : 3 ≤ Nat.log 4 L0 := by
    have h64 : 4 ^ 3 ≤ L0 := by omega
    exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h64
  have hm_ge4 : 4 ≤ m := by omega
  have hpow_le : 4 ^ (Nat.log 4 L0 + 1) ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlin : ∀ n, 4 ≤ n → 3 * n + 28 ≤ 4 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h4 : n = 3
      · subst h4; norm_num
      · have ih' := ih (by omega)
        rw [pow_succ]; omega
  have hlin_m := hlin m hm_ge4
  omega

/-- Helper: descending sortedness of [4, 4, 4] ++ 3^M ++ [1]. -/
lemma shapeA_pairwise (M : ℕ) :
    ([4, 4, 4] ++ List.replicate M 3 ++ [1]).Pairwise (· ≥ ·) := by
  apply append_pairwise_ge
  · apply append_pairwise_ge (by decide) (replicate_pairwise_ge _ 3)
    intro a ha b hb; simp at ha hb; rcases ha with rfl <;> omega
  · decide
  · intro a ha b hb; simp at ha hb; rcases ha with rfl | ⟨_, rfl⟩ <;> omega

/-- Helper: descending sortedness of [5, 4] ++ 3^M ++ [1]. -/
lemma shapeB_pairwise (M : ℕ) :
    ([5, 4] ++ List.replicate M 3 ++ [1]).Pairwise (· ≥ ·) := by
  apply append_pairwise_ge
  · apply append_pairwise_ge (by decide) (replicate_pairwise_ge _ 3)
    intro a ha b hb; simp at ha hb; rcases ha with rfl | rfl <;> omega
  · decide
  · intro a ha b hb; simp at ha hb; rcases ha with (rfl | rfl) | ⟨_, rfl⟩ <;> omega

/-- Helper: descending sortedness of [5, 5] ++ 3^M ++ [2, 1]. -/
lemma shapeC_pairwise (M : ℕ) :
    ([5, 5] ++ List.replicate M 3 ++ [2, 1]).Pairwise (· ≥ ·) := by
  apply append_pairwise_ge
  · apply append_pairwise_ge (by decide) (replicate_pairwise_ge _ 3)
    intro a ha b hb; simp at ha hb; rcases ha with rfl <;> omega
  · decide
  · intro a ha b hb; simp at ha hb
    rcases ha with rfl | ⟨_, rfl⟩ <;> rcases hb with rfl | rfl <;> omega

/-- Helper: descending sortedness of [5, 4, 4] ++ 3^M ++ [2, 1]. -/
lemma shapeD_pairwise (M : ℕ) :
    ([5, 4, 4] ++ List.replicate M 3 ++ [2, 1]).Pairwise (· ≥ ·) := by
  apply append_pairwise_ge
  · apply append_pairwise_ge (by decide) (replicate_pairwise_ge _ 3)
    intro a ha b hb; simp at ha hb; rcases ha with rfl | rfl <;> omega
  · decide
  · intro a ha b hb; simp at ha hb
    rcases ha with (rfl | rfl) | ⟨_, rfl⟩ <;> rcases hb with rfl | rfl <;> omega

/-- Universal Step-2 collapse: if y = [7, 7] ++ 6^M (M >= 2) undergoes a uniform full-carry
gain step, then rats y = [4, 4, 4] ++ 3^(M-1) ++ [1] (Shape A). -/
lemma y_eq_77_6s_to_shapeA {y M : ℕ} (hy : RatsNormal y)
    (hL2 : L (rats y) = L y + 1) (hS2 : S (rats y) + 9 * L y = 2 * S y)
    (hy_eq : Nat.digits 10 y = List.replicate 2 7 ++ List.replicate M 6) (hM : 2 ≤ M) :
    Nat.digits 10 (rats y) = [4, 4, 4] ++ List.replicate (M - 1) 3 ++ [1] := by
  obtain ⟨e0, et, el, ert, he, her, h11, h10, hperm⟩ := uniform_gain_perm hy hL2 hS2
  have he_cons : Nat.digits 10 y = 7 :: (List.replicate 1 7 ++ List.replicate M 6) := by
    rw [hy_eq]; simp
  have he0 : e0 = 7 := by have h := he.symm.trans he_cons; injection h
  have het : et = List.replicate 1 7 ++ List.replicate M 6 := by
    have h := he.symm.trans he_cons; injection h
  have her_cons : (Nat.digits 10 y).reverse = 6 :: (List.replicate (M - 1) 6 ++ List.replicate 2 7) := by
    rw [hy_eq]; simp only [List.reverse_append, List.reverse_replicate]
    have hMs : M = (M - 1) + 1 := by omega
    conv_lhs => arg 1; rw [hMs, List.replicate_succ]
    simp only [List.cons_append]
  have hel : el = 6 := by have h := her.symm.trans her_cons; injection h
  have hert : ert = List.replicate (M - 1) 6 ++ List.replicate 2 7 := by
    have h := her.symm.trans her_cons; injection h
  have hzip : (et.zip ert).map (fun p => p.1 + p.2 - 9) =
      List.replicate 1 4 ++ List.replicate (M - 2) 3 ++ List.replicate 2 4 := by
    rw [het, hert]
    have hs1 : List.replicate M 6 = List.replicate (M - 2) 6 ++ List.replicate 2 6 := by
      rw [← List.replicate_add]; congr 1; omega
    have hs2 : List.replicate (M - 1) 6 = List.replicate 1 6 ++ List.replicate (M - 2) 6 := by
      rw [← List.replicate_add]; congr 1; omega
    rw [hs1, hs2]; simp only [List.append_assoc]
    rw [List.zip_append (by simp), List.zip_append (by simp)]
    simp only [List.map_append, zip_replicate_replicate, map_sub9_replicate]
  rw [he0, hel, hzip] at hperm
  apply pairwise_ge_eq_of_perm (rats_normal_of_pos hy.1).2.1 (shapeA_pairwise (M - 1))
  apply hperm.trans
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_cons, List.count_append, List.count_replicate, List.count_nil, beq_iff_eq]
  split_ifs <;> omega

/-- Shape A ([4, 4, 4] ++ 3^M ++ [1], M >= 4) hits isCreeper in 1 step. -/
lemma shapeA_hits_creeper {x M : ℕ} (hx : RatsNormal x)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1) (hu : IsUniformAligned x)
    (hx_eq : Nat.digits 10 x = [4, 4, 4] ++ List.replicate M 3 ++ [1]) (hM : 4 ≤ M) :
    isCreeper (rats (rats x)) := by
  have hle4 : ∀ d ∈ Nat.digits 10 x, d ≤ 4 := by
    intro d hd; rw [hx_eq] at hd
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at hd
    rcases hd with ((rfl | rfl | rfl) | ⟨_, rfl⟩) | rfl <;> omega
  have hbal : S x = 3 * L x + 1 := by
    unfold S L; rw [hx_eq]; simp [List.sum_replicate]; omega
  have hc1 : (Nat.digits 10 x).count 1 = 1 := by
    rw [hx_eq]; simp [List.count_replicate]
  have hc2 : (Nat.digits 10 x).count 2 = 0 := by
    rw [hx_eq]; simp [List.count_replicate]
  have hc3 : (Nat.digits 10 x).count 3 = M := by
    rw [hx_eq]; simp [List.count_replicate]
  exact case2_hits_creeper hx hle4 hbal hL1 hL2 hu (by omega) (by omega) (by omega)

/-- Shape B ([5, 4] ++ 3^M ++ [1], M >= 3) goes to Shape A in 1 step. -/
lemma shapeB_to_shapeA {x M : ℕ} (hx : RatsNormal x)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1) (hu : IsUniformAligned x)
    (hx_eq : Nat.digits 10 x = [5, 4] ++ List.replicate M 3 ++ [1]) (hM : 3 ≤ M) :
    Nat.digits 10 (rats (rats x)) = [4, 4, 4] ++ List.replicate M 3 ++ [1] := by
  have hperm1 := (uniform_flat_perm hx hL1 hu.1).2
  have hy_eq : Nat.digits 10 (rats x) = List.replicate 2 7 ++ List.replicate (M + 1) 6 := by
    apply pairwise_ge_eq_of_perm (rats_normal_of_pos hx.1).2.1
    · apply append_pairwise_ge (replicate_pairwise_ge _ 7) (replicate_pairwise_ge _ 6)
      intro a ha b hb; simp at ha hb; omega
    · apply hperm1.trans
      have hMs : List.replicate M 3 = List.replicate (M - 1) 3 ++ List.replicate 1 3 := by
        rw [← List.replicate_add]; congr 1; omega
      have hMs2 : List.replicate M 3 = List.replicate 1 3 ++ List.replicate (M - 1) 3 := by
        rw [← List.replicate_add]; congr 1; omega
      have hd' : Nat.digits 10 x =
          List.replicate 1 5 ++ List.replicate 1 4 ++ List.replicate (M - 1) 3 ++
          List.replicate 1 3 ++ List.replicate 1 1 := by
        rw [hx_eq, hMs]; simp [List.append_assoc]
      have hrev : (Nat.digits 10 x).reverse =
          List.replicate 1 1 ++ List.replicate 1 3 ++ List.replicate (M - 1) 3 ++
          List.replicate 1 4 ++ List.replicate 1 5 := by
        rw [hx_eq]; simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.append_assoc]
        rw [hMs2]; simp [List.append_assoc]
      rw [hrev, hd']; simp only [List.append_assoc]
      rw [List.zip_append (by simp), List.zip_append (by simp),
          List.zip_append (by simp), List.zip_append (by simp)]
      simp only [List.map_append, zip_replicate_replicate, map_add_replicate]
      rw [List.perm_iff_count]; intro a
      simp only [List.count_append, List.count_replicate, beq_iff_eq]
      split_ifs <;> omega
  have hy_norm := rats_normal_of_pos hx.1
  have hS2' : S (rats (rats x)) + 9 * L (rats x) = 2 * S (rats x) := by have := hu.2; omega
  have h := y_eq_77_6s_to_shapeA hy_norm (by omega) hS2' hy_eq (by omega)
  simpa using h

/-- Shape C ([5, 5] ++ 3^M ++ [2, 1], M >= 3) goes to Shape A in 1 step. -/
lemma shapeC_to_shapeA {x M : ℕ} (hx : RatsNormal x)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1) (hu : IsUniformAligned x)
    (hx_eq : Nat.digits 10 x = [5, 5] ++ List.replicate M 3 ++ [2, 1]) (hM : 3 ≤ M) :
    Nat.digits 10 (rats (rats x)) = [4, 4, 4] ++ List.replicate (M + 1) 3 ++ [1] := by
  have hperm1 := (uniform_flat_perm hx hL1 hu.1).2
  have hy_eq : Nat.digits 10 (rats x) = List.replicate 2 7 ++ List.replicate (M + 2) 6 := by
    apply pairwise_ge_eq_of_perm (rats_normal_of_pos hx.1).2.1
    · apply append_pairwise_ge (replicate_pairwise_ge _ 7) (replicate_pairwise_ge _ 6)
      intro a ha b hb; simp at ha hb; omega
    · apply hperm1.trans
      have hd' : Nat.digits 10 x =
          List.replicate 1 5 ++ List.replicate 1 5 ++ List.replicate M 3 ++
          List.replicate 1 2 ++ List.replicate 1 1 := by
        rw [hx_eq]; simp [List.append_assoc]
      have hrev : (Nat.digits 10 x).reverse =
          List.replicate 1 1 ++ List.replicate 1 2 ++ List.replicate M 3 ++
          List.replicate 1 5 ++ List.replicate 1 5 := by
        rw [hd']; simp [List.reverse_append, List.reverse_replicate, List.append_assoc]
      rw [hrev, hd']; simp only [List.append_assoc]
      rw [List.zip_append (by simp), List.zip_append (by simp),
          List.zip_append (by simp), List.zip_append (by simp)]
      simp only [List.map_append, zip_replicate_replicate, map_add_replicate]
      rw [List.perm_iff_count]; intro a
      simp only [List.count_append, List.count_replicate, beq_iff_eq]
      split_ifs <;> omega
  have hy_norm := rats_normal_of_pos hx.1
  have hS2' : S (rats (rats x)) + 9 * L (rats x) = 2 * S (rats x) := by have := hu.2; omega
  have h := y_eq_77_6s_to_shapeA hy_norm (by omega) hS2' hy_eq (by omega)
  simpa using h

/-- Shape D ([5, 4, 4] ++ 3^M ++ [2, 1], M >= 3) goes to Shape A in 1 step. -/
lemma shapeD_to_shapeA {x M : ℕ} (hx : RatsNormal x)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1) (hu : IsUniformAligned x)
    (hx_eq : Nat.digits 10 x = [5, 4, 4] ++ List.replicate M 3 ++ [2, 1]) (hM : 3 ≤ M) :
    Nat.digits 10 (rats (rats x)) = [4, 4, 4] ++ List.replicate (M + 2) 3 ++ [1] := by
  have hperm1 := (uniform_flat_perm hx hL1 hu.1).2
  have hy_eq : Nat.digits 10 (rats x) = List.replicate 2 7 ++ List.replicate (M + 3) 6 := by
    apply pairwise_ge_eq_of_perm (rats_normal_of_pos hx.1).2.1
    · apply append_pairwise_ge (replicate_pairwise_ge _ 7) (replicate_pairwise_ge _ 6)
      intro a ha b hb; simp at ha hb; omega
    · apply hperm1.trans
      have hMs : List.replicate M 3 = List.replicate (M - 1) 3 ++ List.replicate 1 3 := by
        rw [← List.replicate_add]; congr 1; omega
      have hMs2 : List.replicate M 3 = List.replicate 1 3 ++ List.replicate (M - 1) 3 := by
        rw [← List.replicate_add]; congr 1; omega
      have hd' : Nat.digits 10 x =
          List.replicate 1 5 ++ List.replicate 1 4 ++ List.replicate 1 4 ++
          List.replicate (M - 1) 3 ++ List.replicate 1 3 ++
          List.replicate 1 2 ++ List.replicate 1 1 := by
        rw [hx_eq, hMs]; simp [List.append_assoc]
      have hrev : (Nat.digits 10 x).reverse =
          List.replicate 1 1 ++ List.replicate 1 2 ++ List.replicate 1 3 ++
          List.replicate (M - 1) 3 ++ List.replicate 1 4 ++
          List.replicate 1 4 ++ List.replicate 1 5 := by
        rw [hx_eq]; simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.append_assoc]
        rw [hMs2]; simp [List.append_assoc]
      rw [hrev, hd']; simp only [List.append_assoc]
      rw [List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp),
          List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp)]
      simp only [List.map_append, zip_replicate_replicate, map_add_replicate]
      rw [List.perm_iff_count]; intro a
      simp only [List.count_append, List.count_replicate, beq_iff_eq]
      split_ifs <;> omega
  have hy_norm := rats_normal_of_pos hx.1
  have hS2' : S (rats (rats x)) + 9 * L (rats x) = 2 * S (rats x) := by have := hu.2; omega
  have h := y_eq_77_6s_to_shapeA hy_norm (by omega) hS2' hy_eq (by omega)
  simpa using h

/-- Subcase 1b (c3 < c1, c1 <= 2*c2 + c3): in 1 step, lands in max_dig <= 4 with c1' = 1, c3' >= 2. -/
lemma subcase1b_lt_to_case2 {x : ℕ} (hx : RatsNormal x)
    (hle4 : ∀ d ∈ Nat.digits 10 x, d ≤ 4) (hbal : S x = 3 * L x + 1)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1) (hu : IsUniformAligned x)
    (hc1_pos : 1 ≤ (Nat.digits 10 x).count 1)
    (hlt : (Nat.digits 10 x).count 3 < (Nat.digits 10 x).count 1)
    (hsub : (Nat.digits 10 x).count 1 ≤ 2 * (Nat.digits 10 x).count 2 + (Nat.digits 10 x).count 3) :
    (∀ d ∈ Nat.digits 10 (rats (rats x)), d ≤ 4) ∧
    (Nat.digits 10 (rats (rats x))).count 1 = 1 ∧
    2 ≤ (Nat.digits 10 (rats (rats x))).count 3 := by
  set d := Nat.digits 10 x
  set c1 := d.count 1; set c2 := d.count 2; set c3 := d.count 3
  have hy_eq := rats_eq_of_le4_case1 hx hle4 hbal hL1 hu.1 (by change c3 ≤ c1 + 1; omega)
  change Nat.digits 10 (rats x) =
    List.replicate (c1 + 1 - c3) 8 ++ List.replicate (2 * c3) 7 ++
    List.replicate (2 * c2) 6 ++ List.replicate (2 * c1) 5 at hy_eq
  set a8 := c1 + 1 - c3
  have hy_norm := rats_normal_of_pos hx.1
  have hS2' : S (rats (rats x)) + 9 * L (rats x) = 2 * S (rats x) := by have := hu.2; omega
  obtain ⟨e0, et, el, ert, he, her, h11, h10, hperm⟩ := uniform_gain_perm hy_norm (by omega) hS2'
  have he_cons : Nat.digits 10 (rats x) =
      8 :: (List.replicate (a8 - 1) 8 ++ List.replicate (2 * c3) 7 ++
            List.replicate (2 * c2) 6 ++ List.replicate (2 * c1) 5) := by
    rw [hy_eq]; have : a8 = (a8 - 1) + 1 := by omega
    conv_lhs => arg 1; arg 1; arg 1; rw [this, List.replicate_succ]
    simp only [List.cons_append, List.append_assoc]
  have he0 : e0 = 8 := by have h := he.symm.trans he_cons; injection h
  have het : et = List.replicate (a8 - 1) 8 ++ List.replicate (2 * c3) 7 ++
      List.replicate (2 * c2) 6 ++ List.replicate (2 * c1) 5 := by
    have h := he.symm.trans he_cons; injection h
  have her_cons : (Nat.digits 10 (rats x)).reverse =
      5 :: (List.replicate (2 * c1 - 1) 5 ++ List.replicate (2 * c2) 6 ++
            List.replicate (2 * c3) 7 ++ List.replicate a8 8) := by
    rw [hy_eq]; simp only [List.reverse_append, List.reverse_replicate, List.append_assoc]
    have h2c : 2 * c1 = (2 * c1 - 1) + 1 := by omega
    conv_lhs => arg 1; rw [h2c, List.replicate_succ]
    simp only [List.cons_append]
  have hel : el = 5 := by have h := her.symm.trans her_cons; injection h
  have hert : ert = List.replicate (2 * c1 - 1) 5 ++ List.replicate (2 * c2) 6 ++
      List.replicate (2 * c3) 7 ++ List.replicate a8 8 := by
    have h := her.symm.trans her_cons; injection h
  set q := c1 - 1 - c3
  have hzip : (et.zip ert).map (fun p => p.1 + p.2 - 9) =
      List.replicate (a8 - 1) 4 ++ List.replicate (2 * c3) 3 ++ List.replicate q 2 ++
      List.replicate (2 * c2 - q) 3 ++ List.replicate q 2 ++ List.replicate (2 * c3) 3 ++
      List.replicate a8 4 := by
    rw [het, hert]
    have hs1 : List.replicate (2 * c1 - 1) 5 =
        List.replicate (a8 - 1) 5 ++ List.replicate (2 * c3) 5 ++ List.replicate q 5 := by
      rw [← List.replicate_add, ← List.replicate_add]; congr 1; omega
    have hs2 : List.replicate (2 * c2) 6 = List.replicate q 6 ++ List.replicate (2 * c2 - q) 6 := by
      rw [← List.replicate_add]; congr 1; omega
    have hs3 : List.replicate (2 * c2) 6 = List.replicate (2 * c2 - q) 6 ++ List.replicate q 6 := by
      rw [← List.replicate_add]; congr 1; omega
    have hs4 : List.replicate (2 * c1) 5 =
        List.replicate q 5 ++ List.replicate (2 * c3) 5 ++ List.replicate a8 5 := by
      rw [← List.replicate_add, ← List.replicate_add]; congr 1; omega
    have het' : List.replicate (a8 - 1) 8 ++ List.replicate (2 * c3) 7 ++
        List.replicate (2 * c2) 6 ++ List.replicate (2 * c1) 5 =
        List.replicate (a8 - 1) 8 ++ List.replicate (2 * c3) 7 ++
        List.replicate q 6 ++ List.replicate (2 * c2 - q) 6 ++
        List.replicate q 5 ++ List.replicate (2 * c3) 5 ++ List.replicate a8 5 := by
      rw [hs2, hs4]; simp only [List.append_assoc]
    have hert' : List.replicate (2 * c1 - 1) 5 ++ List.replicate (2 * c2) 6 ++
        List.replicate (2 * c3) 7 ++ List.replicate a8 8 =
        List.replicate (a8 - 1) 5 ++ List.replicate (2 * c3) 5 ++
        List.replicate q 5 ++ List.replicate (2 * c2 - q) 6 ++
        List.replicate q 6 ++ List.replicate (2 * c3) 7 ++ List.replicate a8 8 := by
      rw [hs1, hs3]; simp only [List.append_assoc]
    rw [het', hert']; simp only [List.append_assoc]
    rw [List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp),
        List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp)]
    simp only [List.map_append, zip_replicate_replicate, map_sub9_replicate]
  rw [he0, hel, hzip] at hperm
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have ha' := hperm.subset ha
    simp only [List.mem_cons, List.mem_append, List.mem_replicate] at ha'
    rcases ha' with rfl | rfl | (((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
  · rw [hperm.count_eq]; simp [List.count_replicate]
  · rw [hperm.count_eq]; simp [List.count_replicate]; omega

/-- Subcase 1b (c3 = c1, c2 >= 1): lands in Shape A in 1 step. -/
lemma subcase1b_eq_pos_to_shapeA {x : ℕ} (hx : RatsNormal x)
    (hle4 : ∀ d ∈ Nat.digits 10 x, d ≤ 4) (hbal : S x = 3 * L x + 1)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1) (hu : IsUniformAligned x)
    (hc1_pos : 1 ≤ (Nat.digits 10 x).count 1)
    (heq : (Nat.digits 10 x).count 3 = (Nat.digits 10 x).count 1)
    (hc2_pos : 1 ≤ (Nat.digits 10 x).count 2) :
    Nat.digits 10 (rats (rats x)) =
      [4, 4, 4] ++ List.replicate (4 * (Nat.digits 10 x).count 1 + 2 * (Nat.digits 10 x).count 2 - 2) 3 ++ [1] := by
  set d := Nat.digits 10 x
  set c1 := d.count 1; set c2 := d.count 2; set c3 := d.count 3
  have hy_eq := rats_eq_of_le4_case1 hx hle4 hbal hL1 hu.1 (by change c3 ≤ c1 + 1; omega)
  change Nat.digits 10 (rats x) =
    List.replicate (c1 + 1 - c3) 8 ++ List.replicate (2 * c3) 7 ++
    List.replicate (2 * c2) 6 ++ List.replicate (2 * c1) 5 at hy_eq
  have hy_eq' : Nat.digits 10 (rats x) =
      List.replicate 1 8 ++ List.replicate (2 * c1) 7 ++
      List.replicate (2 * c2) 6 ++ List.replicate (2 * c1) 5 := by
    rw [hy_eq, heq]; have : c1 + 1 - c1 = 1 := by omega
    rw [this]
  have hy_norm := rats_normal_of_pos hx.1
  have hS2' : S (rats (rats x)) + 9 * L (rats x) = 2 * S (rats x) := by have := hu.2; omega
  obtain ⟨e0, et, el, ert, he, her, h11, h10, hperm⟩ := uniform_gain_perm hy_norm (by omega) hS2'
  have he_cons : Nat.digits 10 (rats x) =
      8 :: (List.replicate (2 * c1) 7 ++ List.replicate (2 * c2) 6 ++ List.replicate (2 * c1) 5) := by
    rw [hy_eq']; simp [List.append_assoc]
  have he0 : e0 = 8 := by have h := he.symm.trans he_cons; injection h
  have het : et = List.replicate (2 * c1) 7 ++ List.replicate (2 * c2) 6 ++ List.replicate (2 * c1) 5 := by
    have h := he.symm.trans he_cons; injection h
  have her_cons : (Nat.digits 10 (rats x)).reverse =
      5 :: (List.replicate (2 * c1 - 1) 5 ++ List.replicate (2 * c2) 6 ++
            List.replicate (2 * c1) 7 ++ List.replicate 1 8) := by
    rw [hy_eq']; simp only [List.reverse_append, List.reverse_replicate, List.append_assoc]
    have h2c : 2 * c1 = (2 * c1 - 1) + 1 := by omega
    conv_lhs => arg 1; rw [h2c, List.replicate_succ]
    simp only [List.cons_append]
  have hel : el = 5 := by have h := her.symm.trans her_cons; injection h
  have hert : ert = List.replicate (2 * c1 - 1) 5 ++ List.replicate (2 * c2) 6 ++
      List.replicate (2 * c1) 7 ++ List.replicate 1 8 := by
    have h := her.symm.trans her_cons; injection h
  have hzip : (et.zip ert).map (fun p => p.1 + p.2 - 9) =
      List.replicate (2 * c1 - 1) 3 ++ List.replicate 1 4 ++ List.replicate (2 * c2 - 1) 3 ++
      List.replicate 1 4 ++ List.replicate (2 * c1 - 1) 3 ++ List.replicate 1 4 := by
    rw [het, hert]
    have hs1 : List.replicate (2 * c1) 7 = List.replicate (2 * c1 - 1) 7 ++ List.replicate 1 7 := by
      rw [← List.replicate_add]; congr 1; omega
    have hs2 : List.replicate (2 * c2) 6 = List.replicate (2 * c2 - 1) 6 ++ List.replicate 1 6 := by
      rw [← List.replicate_add]; congr 1; omega
    have hs3 : List.replicate (2 * c2) 6 = List.replicate 1 6 ++ List.replicate (2 * c2 - 1) 6 := by
      rw [← List.replicate_add]; congr 1; omega
    have hs4 : List.replicate (2 * c1) 5 = List.replicate (2 * c1 - 1) 5 ++ List.replicate 1 5 := by
      rw [← List.replicate_add]; congr 1; omega
    have hs5 : List.replicate (2 * c1) 7 = List.replicate 1 7 ++ List.replicate (2 * c1 - 1) 7 := by
      rw [← List.replicate_add]; congr 1; omega
    have het' : List.replicate (2 * c1) 7 ++ List.replicate (2 * c2) 6 ++ List.replicate (2 * c1) 5 =
        List.replicate (2 * c1 - 1) 7 ++ List.replicate 1 7 ++
        List.replicate (2 * c2 - 1) 6 ++ List.replicate 1 6 ++
        List.replicate (2 * c1 - 1) 5 ++ List.replicate 1 5 := by
      rw [hs1, hs2, hs4]; simp only [List.append_assoc]
    have hert' : List.replicate (2 * c1 - 1) 5 ++ List.replicate (2 * c2) 6 ++
        List.replicate (2 * c1) 7 ++ List.replicate 1 8 =
        List.replicate (2 * c1 - 1) 5 ++ List.replicate 1 6 ++
        List.replicate (2 * c2 - 1) 6 ++ List.replicate 1 7 ++
        List.replicate (2 * c1 - 1) 7 ++ List.replicate 1 8 := by
      rw [hs3, hs5]; simp only [List.append_assoc]
    rw [het', hert']; simp only [List.append_assoc]
    rw [List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp),
        List.zip_append (by simp), List.zip_append (by simp)]
    simp only [List.map_append, zip_replicate_replicate, map_sub9_replicate]
  rw [he0, hel, hzip] at hperm
  apply pairwise_ge_eq_of_perm (rats_normal_of_pos hy_norm.1).2.1 (shapeA_pairwise _)
  apply hperm.trans
  rw [List.perm_iff_count]; intro a
  simp only [List.count_cons, List.count_append, List.count_replicate, List.count_nil, beq_iff_eq]
  split_ifs <;> omega

/-- Subcase 1b (c3 = c1, c2 = 0): lands in Shape B in 1 step. -/
lemma subcase1b_eq_zero_to_shapeB {x : ℕ} (hx : RatsNormal x)
    (hle4 : ∀ d ∈ Nat.digits 10 x, d ≤ 4) (hbal : S x = 3 * L x + 1)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1) (hu : IsUniformAligned x)
    (hc1_pos : 1 ≤ (Nat.digits 10 x).count 1)
    (heq : (Nat.digits 10 x).count 3 = (Nat.digits 10 x).count 1)
    (hc2_zero : (Nat.digits 10 x).count 2 = 0) :
    Nat.digits 10 (rats (rats x)) =
      [5, 4] ++ List.replicate (4 * (Nat.digits 10 x).count 1 - 1) 3 ++ [1] := by
  set d := Nat.digits 10 x
  set c1 := d.count 1; set c2 := d.count 2; set c3 := d.count 3
  have hy_eq := rats_eq_of_le4_case1 hx hle4 hbal hL1 hu.1 (by change c3 ≤ c1 + 1; omega)
  change Nat.digits 10 (rats x) =
    List.replicate (c1 + 1 - c3) 8 ++ List.replicate (2 * c3) 7 ++
    List.replicate (2 * c2) 6 ++ List.replicate (2 * c1) 5 at hy_eq
  have hy_eq' : Nat.digits 10 (rats x) =
      List.replicate 1 8 ++ List.replicate (2 * c1) 7 ++ List.replicate (2 * c1) 5 := by
    rw [hy_eq, heq, hc2_zero]; have : c1 + 1 - c1 = 1 := by omega
    rw [this]; simp
  have hy_norm := rats_normal_of_pos hx.1
  have hS2' : S (rats (rats x)) + 9 * L (rats x) = 2 * S (rats x) := by have := hu.2; omega
  obtain ⟨e0, et, el, ert, he, her, h11, h10, hperm⟩ := uniform_gain_perm hy_norm (by omega) hS2'
  have he_cons : Nat.digits 10 (rats x) =
      8 :: (List.replicate (2 * c1) 7 ++ List.replicate (2 * c1) 5) := by
    rw [hy_eq']; simp [List.append_assoc]
  have he0 : e0 = 8 := by have h := he.symm.trans he_cons; injection h
  have het : et = List.replicate (2 * c1) 7 ++ List.replicate (2 * c1) 5 := by
    have h := he.symm.trans he_cons; injection h
  have her_cons : (Nat.digits 10 (rats x)).reverse =
      5 :: (List.replicate (2 * c1 - 1) 5 ++ List.replicate (2 * c1) 7 ++ List.replicate 1 8) := by
    rw [hy_eq']; simp only [List.reverse_append, List.reverse_replicate, List.append_assoc]
    have h2c : 2 * c1 = (2 * c1 - 1) + 1 := by omega
    conv_lhs => arg 1; rw [h2c, List.replicate_succ]
    simp only [List.cons_append]
  have hel : el = 5 := by have h := her.symm.trans her_cons; injection h
  have hert : ert = List.replicate (2 * c1 - 1) 5 ++ List.replicate (2 * c1) 7 ++ List.replicate 1 8 := by
    have h := her.symm.trans her_cons; injection h
  have hzip : (et.zip ert).map (fun p => p.1 + p.2 - 9) =
      List.replicate (2 * c1 - 1) 3 ++ List.replicate 1 5 ++
      List.replicate (2 * c1 - 1) 3 ++ List.replicate 1 4 := by
    rw [het, hert]
    have hs1 : List.replicate (2 * c1) 7 = List.replicate (2 * c1 - 1) 7 ++ List.replicate 1 7 := by
      rw [← List.replicate_add]; congr 1; omega
    have hs2 : List.replicate (2 * c1) 5 = List.replicate (2 * c1 - 1) 5 ++ List.replicate 1 5 := by
      rw [← List.replicate_add]; congr 1; omega
    have hs3 : List.replicate (2 * c1) 7 = List.replicate 1 7 ++ List.replicate (2 * c1 - 1) 7 := by
      rw [← List.replicate_add]; congr 1; omega
    have het' : List.replicate (2 * c1) 7 ++ List.replicate (2 * c1) 5 =
        List.replicate (2 * c1 - 1) 7 ++ List.replicate 1 7 ++
        List.replicate (2 * c1 - 1) 5 ++ List.replicate 1 5 := by
      rw [hs1, hs2]; simp only [List.append_assoc]
    have hert' : List.replicate (2 * c1 - 1) 5 ++ List.replicate (2 * c1) 7 ++ List.replicate 1 8 =
        List.replicate (2 * c1 - 1) 5 ++ List.replicate 1 7 ++
        List.replicate (2 * c1 - 1) 7 ++ List.replicate 1 8 := by
      rw [hs3]; simp only [List.append_assoc]
    rw [het', hert']; simp only [List.append_assoc]
    rw [List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp)]
    simp only [List.map_append, zip_replicate_replicate, map_sub9_replicate]
  rw [he0, hel, hzip] at hperm
  apply pairwise_ge_eq_of_perm (rats_normal_of_pos hy_norm.1).2.1 (shapeB_pairwise _)
  apply hperm.trans
  rw [List.perm_iff_count]; intro a
  simp only [List.count_cons, List.count_append, List.count_replicate, List.count_nil, beq_iff_eq]
  split_ifs <;> omega

/-- Subcase 1b (c3 = c1 + 1, c2 = 0): lands in Shape C in 1 step. -/
lemma subcase1b_succ_zero_to_shapeC {x : ℕ} (hx : RatsNormal x)
    (hle4 : ∀ d ∈ Nat.digits 10 x, d ≤ 4) (hbal : S x = 3 * L x + 1)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1) (hu : IsUniformAligned x)
    (hc1_pos : 1 ≤ (Nat.digits 10 x).count 1)
    (heq : (Nat.digits 10 x).count 3 = (Nat.digits 10 x).count 1 + 1)
    (hc2_zero : (Nat.digits 10 x).count 2 = 0) :
    Nat.digits 10 (rats (rats x)) =
      [5, 5] ++ List.replicate (4 * (Nat.digits 10 x).count 1 - 1) 3 ++ [2, 1] := by
  set d := Nat.digits 10 x
  set c1 := d.count 1; set c2 := d.count 2; set c3 := d.count 3
  have hy_eq := rats_eq_of_le4_case1 hx hle4 hbal hL1 hu.1 (by change c3 ≤ c1 + 1; omega)
  change Nat.digits 10 (rats x) =
    List.replicate (c1 + 1 - c3) 8 ++ List.replicate (2 * c3) 7 ++
    List.replicate (2 * c2) 6 ++ List.replicate (2 * c1) 5 at hy_eq
  have hy_eq' : Nat.digits 10 (rats x) =
      List.replicate (2 * c1 + 2) 7 ++ List.replicate (2 * c1) 5 := by
    rw [hy_eq, heq, hc2_zero]
    have h0 : c1 + 1 - (c1 + 1) = 0 := by omega
    have h2 : 2 * (c1 + 1) = 2 * c1 + 2 := by omega
    rw [h0, h2]; simp
  have hy_norm := rats_normal_of_pos hx.1
  have hS2' : S (rats (rats x)) + 9 * L (rats x) = 2 * S (rats x) := by have := hu.2; omega
  obtain ⟨e0, et, el, ert, he, her, h11, h10, hperm⟩ := uniform_gain_perm hy_norm (by omega) hS2'
  have he_cons : Nat.digits 10 (rats x) =
      7 :: (List.replicate (2 * c1 + 1) 7 ++ List.replicate (2 * c1) 5) := by
    rw [hy_eq']; have : 2 * c1 + 2 = (2 * c1 + 1) + 1 := by omega
    conv_lhs => rw [this, List.replicate_succ]; simp [List.append_assoc]
  have he0 : e0 = 7 := by have h := he.symm.trans he_cons; injection h
  have het : et = List.replicate (2 * c1 + 1) 7 ++ List.replicate (2 * c1) 5 := by
    have h := he.symm.trans he_cons; injection h
  have her_cons : (Nat.digits 10 (rats x)).reverse =
      5 :: (List.replicate (2 * c1 - 1) 5 ++ List.replicate (2 * c1 + 2) 7) := by
    rw [hy_eq']; simp only [List.reverse_append, List.reverse_replicate, List.append_assoc]
    have h2c : 2 * c1 = (2 * c1 - 1) + 1 := by omega
    conv_lhs => arg 1; rw [h2c, List.replicate_succ]
    simp only [List.cons_append]
  have hel : el = 5 := by have h := her.symm.trans her_cons; injection h
  have hert : ert = List.replicate (2 * c1 - 1) 5 ++ List.replicate (2 * c1 + 2) 7 := by
    have h := her.symm.trans her_cons; injection h
  have hzip : (et.zip ert).map (fun p => p.1 + p.2 - 9) =
      List.replicate (2 * c1 - 1) 3 ++ List.replicate 2 5 ++ List.replicate (2 * c1) 3 := by
    rw [het, hert]
    have hs1 : List.replicate (2 * c1 + 1) 7 = List.replicate (2 * c1 - 1) 7 ++ List.replicate 2 7 := by
      rw [← List.replicate_add]; congr 1; omega
    have hs2 : List.replicate (2 * c1 + 2) 7 = List.replicate 2 7 ++ List.replicate (2 * c1) 7 := by
      rw [← List.replicate_add]; congr 1; omega
    rw [hs1, hs2]; simp only [List.append_assoc]
    rw [List.zip_append (by simp), List.zip_append (by simp)]
    simp only [List.map_append, zip_replicate_replicate, map_sub9_replicate]
  rw [he0, hel, hzip] at hperm
  apply pairwise_ge_eq_of_perm (rats_normal_of_pos hy_norm.1).2.1 (shapeC_pairwise _)
  apply hperm.trans
  rw [List.perm_iff_count]; intro a
  simp only [List.count_cons, List.count_append, List.count_replicate, List.count_nil, beq_iff_eq]
  split_ifs <;> omega

/-- Case 2 with a6 = 1 (c3 = c1 + 2, c2 = 0): lands in Shape D in 1 step. -/
lemma case2_a6_eq1_to_shapeD {x : ℕ} (hx : RatsNormal x)
    (hle4 : ∀ d ∈ Nat.digits 10 x, d ≤ 4) (hbal : S x = 3 * L x + 1)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1) (hu : IsUniformAligned x)
    (hc1_pos : 1 ≤ (Nat.digits 10 x).count 1)
    (heq : (Nat.digits 10 x).count 3 = (Nat.digits 10 x).count 1 + 2)
    (hc2_zero : (Nat.digits 10 x).count 2 = 0) :
    Nat.digits 10 (rats (rats x)) =
      [5, 4, 4] ++ List.replicate (4 * (Nat.digits 10 x).count 1 - 1) 3 ++ [2, 1] := by
  set d := Nat.digits 10 x
  set c1 := d.count 1; set c2 := d.count 2; set c3 := d.count 3; set c4 := d.count 4
  have ⟨hL, hS⟩ := length_sum_of_le4 hx.2.1 hx.2.2 hle4
  change d.length = c1 + c2 + c3 + c4 at hL
  change d.sum = c1 + 2 * c2 + 3 * c3 + 4 * c4 at hS
  have hc4 : c4 = 2 * c1 + 1 := by have hbal' : d.sum = 3 * d.length + 1 := hbal; omega
  have hd : d = List.replicate c4 4 ++ List.replicate c3 3 ++ List.replicate c2 2 ++ List.replicate c1 1 :=
    digits_eq_replicate_le4 hx.2.1 hx.2.2 hle4
  have hperm1 := (uniform_flat_perm hx hL1 hu.1).2
  change (Nat.digits 10 (rats x)).Perm ((d.zip d.reverse).map (fun p => p.1 + p.2)) at hperm1
  have hy_eq : Nat.digits 10 (rats x) =
      List.replicate (2 * c1 + 2) 7 ++ List.replicate 1 6 ++ List.replicate (2 * c1) 5 := by
    have h4eq : Nat.digits 10 (rats x) =
        List.replicate 0 8 ++ List.replicate (2 * c1 + 2) 7 ++
        List.replicate 1 6 ++ List.replicate (2 * c1) 5 := by
      apply eq_of_perm_rep4 (rats_normal_of_pos hx.1).2.1
      apply hperm1.trans
      have hc4_split : List.replicate c4 4 = List.replicate c1 4 ++ List.replicate (c1 + 1) 4 := by
        rw [← List.replicate_add]; congr 1; omega
      have hc3_split : List.replicate c3 3 = List.replicate 1 3 ++ List.replicate (c1 + 1) 3 := by
        rw [← List.replicate_add]; congr 1; omega
      have hd' : d = List.replicate c1 4 ++ List.replicate (c1 + 1) 4 ++
          List.replicate 1 3 ++ List.replicate (c1 + 1) 3 ++ List.replicate c1 1 := by
        rw [hd, hc4_split, hc3_split, hc2_zero]
        simp only [List.replicate_zero, List.append_nil, List.append_assoc]
      have hrev : d.reverse = List.replicate c1 1 ++ List.replicate (c1 + 1) 3 ++
          List.replicate 1 3 ++ List.replicate (c1 + 1) 4 ++ List.replicate c1 4 := by
        rw [hd']
        simp only [List.reverse_append, List.reverse_replicate, List.append_assoc]
      rw [hrev, hd']; simp only [List.append_assoc]
      rw [List.zip_append (by simp), List.zip_append (by simp),
          List.zip_append (by simp), List.zip_append (by simp)]
      simp only [List.map_append, zip_replicate_replicate, map_add_replicate]
      rw [List.perm_iff_count]; intro a
      simp only [List.count_append, List.count_replicate, beq_iff_eq]
      split_ifs <;> omega
    simpa using h4eq
  have hy_norm := rats_normal_of_pos hx.1
  have hS2' : S (rats (rats x)) + 9 * L (rats x) = 2 * S (rats x) := by have := hu.2; omega
  obtain ⟨e0, et, el, ert, he, her, h11, h10, hperm⟩ := uniform_gain_perm hy_norm (by omega) hS2'
  have he_cons : Nat.digits 10 (rats x) =
      7 :: (List.replicate (2 * c1 + 1) 7 ++ List.replicate 1 6 ++ List.replicate (2 * c1) 5) := by
    rw [hy_eq]; have : 2 * c1 + 2 = (2 * c1 + 1) + 1 := by omega
    conv_lhs => arg 1; arg 1; rw [this, List.replicate_succ]
    simp only [List.cons_append, List.append_assoc]
  have he0 : e0 = 7 := by have h := he.symm.trans he_cons; injection h
  have het : et = List.replicate (2 * c1 + 1) 7 ++ List.replicate 1 6 ++ List.replicate (2 * c1) 5 := by
    have h := he.symm.trans he_cons; injection h
  have her_cons : (Nat.digits 10 (rats x)).reverse =
      5 :: (List.replicate (2 * c1 - 1) 5 ++ List.replicate 1 6 ++ List.replicate (2 * c1 + 2) 7) := by
    rw [hy_eq]; simp only [List.reverse_append, List.reverse_replicate, List.append_assoc]
    have h2c : 2 * c1 = (2 * c1 - 1) + 1 := by omega
    conv_lhs => arg 1; rw [h2c, List.replicate_succ]
    simp only [List.cons_append]
  have hel : el = 5 := by have h := her.symm.trans her_cons; injection h
  have hert : ert = List.replicate (2 * c1 - 1) 5 ++ List.replicate 1 6 ++ List.replicate (2 * c1 + 2) 7 := by
    have h := her.symm.trans her_cons; injection h
  have hzip : (et.zip ert).map (fun p => p.1 + p.2 - 9) =
      List.replicate (2 * c1 - 1) 3 ++ List.replicate 1 4 ++ List.replicate 1 5 ++
      List.replicate 1 4 ++ List.replicate (2 * c1) 3 := by
    rw [het, hert]
    have hs1 : List.replicate (2 * c1 + 1) 7 =
        List.replicate (2 * c1 - 1) 7 ++ List.replicate 1 7 ++ List.replicate 1 7 := by
      rw [← List.replicate_add, ← List.replicate_add]; congr 1; omega
    have hs2 : List.replicate (2 * c1 + 2) 7 =
        List.replicate 1 7 ++ List.replicate 1 7 ++ List.replicate (2 * c1) 7 := by
      rw [← List.replicate_add, ← List.replicate_add]; congr 1; omega
    rw [hs1, hs2]; simp only [List.append_assoc]
    rw [List.zip_append (by simp), List.zip_append (by simp),
        List.zip_append (by simp), List.zip_append (by simp)]
    simp only [List.map_append, zip_replicate_replicate, map_sub9_replicate]
  rw [he0, hel, hzip] at hperm
  apply pairwise_ge_eq_of_perm (rats_normal_of_pos hy_norm.1).2.1 (shapeD_pairwise _)
  apply hperm.trans
  rw [List.perm_iff_count]; intro a
  simp only [List.count_cons, List.count_append, List.count_replicate, List.count_nil, beq_iff_eq]
  split_ifs <;> omega

/-- Case c1 = 0, c3 >= 1: lands in Shape A in 1 step. -/
lemma c1_zero_ge1_to_shapeA {x : ℕ} (hx : RatsNormal x) (hL : 241 ≤ L x)
    (hle4 : ∀ d ∈ Nat.digits 10 x, d ≤ 4) (hbal : S x = 3 * L x + 1)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1) (hu : IsUniformAligned x)
    (hc1_zero : (Nat.digits 10 x).count 1 = 0) (hc3_pos : 1 ≤ (Nat.digits 10 x).count 3) :
    Nat.digits 10 (rats (rats x)) =
      [4, 4, 4] ++ List.replicate (L x - 3) 3 ++ [1] := by
  set d := Nat.digits 10 x
  set c1 := d.count 1; set c2 := d.count 2; set c3 := d.count 3; set c4 := d.count 4
  have ⟨hLd, hSd⟩ := length_sum_of_le4 hx.2.1 hx.2.2 hle4
  change d.length = c1 + c2 + c3 + c4 at hLd
  change d.sum = c1 + 2 * c2 + 3 * c3 + 4 * c4 at hSd
  have hc4 : c4 = c2 + 1 := by have hbal' : d.sum = 3 * d.length + 1 := hbal; omega
  have hLval : L x = 2 * c2 + c3 + 1 := by change d.length = _; omega
  have hd : d = List.replicate c4 4 ++ List.replicate c3 3 ++ List.replicate c2 2 ++ List.replicate c1 1 :=
    digits_eq_replicate_le4 hx.2.1 hx.2.2 hle4
  have hperm1 := (uniform_flat_perm hx hL1 hu.1).2
  change (Nat.digits 10 (rats x)).Perm ((d.zip d.reverse).map (fun p => p.1 + p.2)) at hperm1
  have hy_eq : Nat.digits 10 (rats x) = List.replicate 2 7 ++ List.replicate (L x - 2) 6 := by
    apply pairwise_ge_eq_of_perm (rats_normal_of_pos hx.1).2.1
    · apply append_pairwise_ge (replicate_pairwise_ge _ 7) (replicate_pairwise_ge _ 6)
      intro a ha b hb; simp at ha hb; omega
    · apply hperm1.trans
      have hc4s : List.replicate c4 4 = List.replicate c2 4 ++ List.replicate 1 4 := by
        rw [← List.replicate_add, hc4]
      have hc3s : List.replicate c3 3 = List.replicate (c3 - 1) 3 ++ List.replicate 1 3 := by
        rw [← List.replicate_add]; congr 1; omega
      have hc3s2 : List.replicate c3 3 = List.replicate 1 3 ++ List.replicate (c3 - 1) 3 := by
        rw [← List.replicate_add]; congr 1; omega
      have hd' : d = List.replicate c2 4 ++ List.replicate 1 4 ++
          List.replicate (c3 - 1) 3 ++ List.replicate 1 3 ++ List.replicate c2 2 := by
        rw [hd, hc4s, hc3s, hc1_zero]
        simp only [List.replicate_zero, List.append_nil, List.append_assoc]
      have hrev : d.reverse = List.replicate c2 2 ++ List.replicate 1 3 ++
          List.replicate (c3 - 1) 3 ++ List.replicate 1 4 ++ List.replicate c2 4 := by
        rw [hd']
        simp only [List.reverse_append, List.reverse_replicate, List.append_assoc]
      rw [hrev, hd']; simp only [List.append_assoc]
      rw [List.zip_append (by simp), List.zip_append (by simp),
          List.zip_append (by simp), List.zip_append (by simp)]
      simp only [List.map_append, zip_replicate_replicate, map_add_replicate]
      rw [List.perm_iff_count]; intro a
      simp only [List.count_append, List.count_replicate, beq_iff_eq]
      split_ifs <;> omega
  have hy_norm := rats_normal_of_pos hx.1
  have hS2' : S (rats (rats x)) + 9 * L (rats x) = 2 * S (rats x) := by have := hu.2; omega
  have h := y_eq_77_6s_to_shapeA hy_norm (by omega) hS2' hy_eq (by omega)
  have hsub : L x - 2 - 1 = L x - 3 := by omega
  rw [hsub] at h; exact h

/-- Case c1 = 0, c3 = 0: lands in Shape B in 1 step. -/
lemma c1_zero_eq0_to_shapeB {x : ℕ} (hx : RatsNormal x) (hL : 241 ≤ L x)
    (hle4 : ∀ d ∈ Nat.digits 10 x, d ≤ 4) (hbal : S x = 3 * L x + 1)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1) (hu : IsUniformAligned x)
    (hc1_zero : (Nat.digits 10 x).count 1 = 0) (hc3_zero : (Nat.digits 10 x).count 3 = 0) :
    Nat.digits 10 (rats (rats x)) =
      [5, 4] ++ List.replicate (L x - 2) 3 ++ [1] := by
  set d := Nat.digits 10 x
  set c1 := d.count 1; set c2 := d.count 2; set c3 := d.count 3; set c4 := d.count 4
  have ⟨hLd, hSd⟩ := length_sum_of_le4 hx.2.1 hx.2.2 hle4
  change d.length = c1 + c2 + c3 + c4 at hLd
  change d.sum = c1 + 2 * c2 + 3 * c3 + 4 * c4 at hSd
  have hc4 : c4 = c2 + 1 := by have hbal' : d.sum = 3 * d.length + 1 := hbal; omega
  have hLval : L x = 2 * c2 + 1 := by change d.length = _; omega
  have hd : d = List.replicate c4 4 ++ List.replicate c3 3 ++ List.replicate c2 2 ++ List.replicate c1 1 :=
    digits_eq_replicate_le4 hx.2.1 hx.2.2 hle4
  have hperm1 := (uniform_flat_perm hx hL1 hu.1).2
  change (Nat.digits 10 (rats x)).Perm ((d.zip d.reverse).map (fun p => p.1 + p.2)) at hperm1
  have hy_eq : Nat.digits 10 (rats x) = List.replicate 1 8 ++ List.replicate (2 * c2) 6 := by
    apply pairwise_ge_eq_of_perm (rats_normal_of_pos hx.1).2.1
    · apply append_pairwise_ge (replicate_pairwise_ge _ 8) (replicate_pairwise_ge _ 6)
      intro a ha b hb; simp at ha hb; omega
    · apply hperm1.trans
      have hc4s : List.replicate c4 4 = List.replicate c2 4 ++ List.replicate 1 4 := by
        rw [← List.replicate_add, hc4]
      have hd' : d = List.replicate c2 4 ++ List.replicate 1 4 ++ List.replicate c2 2 := by
        rw [hd, hc4s, hc3_zero, hc1_zero]
        simp only [List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc]
      have hrev : d.reverse = List.replicate c2 2 ++ List.replicate 1 4 ++ List.replicate c2 4 := by
        rw [hd']
        simp only [List.reverse_append, List.reverse_replicate, List.append_assoc]
      rw [hrev, hd']; simp only [List.append_assoc]
      rw [List.zip_append (by simp), List.zip_append (by simp)]
      simp only [List.map_append, zip_replicate_replicate, map_add_replicate]
      rw [List.perm_iff_count]; intro a
      simp only [List.count_append, List.count_replicate, beq_iff_eq]
      split_ifs <;> omega
  have hy_norm := rats_normal_of_pos hx.1
  have hS2' : S (rats (rats x)) + 9 * L (rats x) = 2 * S (rats x) := by have := hu.2; omega
  obtain ⟨e0, et, el, ert, he, her, h11, h10, hperm⟩ := uniform_gain_perm hy_norm (by omega) hS2'
  have he_cons : Nat.digits 10 (rats x) = 8 :: List.replicate (2 * c2) 6 := by
    rw [hy_eq]; simp
  have he0 : e0 = 8 := by have h := he.symm.trans he_cons; injection h
  have het : et = List.replicate (2 * c2) 6 := by
    have h := he.symm.trans he_cons; injection h
  have her_cons : (Nat.digits 10 (rats x)).reverse =
      6 :: (List.replicate (2 * c2 - 1) 6 ++ List.replicate 1 8) := by
    rw [hy_eq]; simp only [List.reverse_append, List.reverse_replicate]
    have h2c : 2 * c2 = (2 * c2 - 1) + 1 := by omega
    conv_lhs => arg 1; rw [h2c, List.replicate_succ]
    simp only [List.cons_append]
  have hel : el = 6 := by have h := her.symm.trans her_cons; injection h
  have hert : ert = List.replicate (2 * c2 - 1) 6 ++ List.replicate 1 8 := by
    have h := her.symm.trans her_cons; injection h
  have hzip : (et.zip ert).map (fun p => p.1 + p.2 - 9) =
      List.replicate (2 * c2 - 1) 3 ++ List.replicate 1 5 := by
    rw [het, hert]
    have hs1 : List.replicate (2 * c2) 6 = List.replicate (2 * c2 - 1) 6 ++ List.replicate 1 6 := by
      rw [← List.replicate_add]; congr 1; omega
    rw [hs1, List.zip_append (by simp)]
    simp only [List.map_append, zip_replicate_replicate, map_sub9_replicate]
  rw [he0, hel, hzip] at hperm
  apply pairwise_ge_eq_of_perm (rats_normal_of_pos hy_norm.1).2.1 (shapeB_pairwise _)
  apply hperm.trans
  rw [List.perm_iff_count]; intro a
  simp only [List.count_cons, List.count_append, List.count_replicate, List.count_nil, beq_iff_eq]
  split_ifs <;> omega

/-- Helper: step relation (rats^[2 * (i + 1)]) x = rats (rats ((rats^[2 * i]) x)). -/
lemma rats_iter_two_succ (x i : ℕ) :
    (rats^[2 * (i + 1)]) x = rats (rats ((rats^[2 * i]) x)) := by
  have h2 : 2 * (i + 1) = 2 + 2 * i := by omega
  rw [h2, Function.iterate_add_apply]; rfl

/-- Sublemma 1 (H1.a): Once a balanced uniform-carry aligned stretch enters
max-digit <= 4 (with L >= 241), it can take at most Nat.log 4 (L x) + 3
further non-creeper steps. -/
lemma h1_from_max_le_4 {x k : ℕ}
    (hx : RatsNormal x) (hL : 241 ≤ L x) (hbal : S x = 3 * L x + 1)
    (hle4 : ∀ d ∈ Nat.digits 10 x, d ≤ 4)
    (hstep : ∀ i < k, AlignedPair ((rats^[2 * i]) x) ∧ IsUniformAligned ((rats^[2 * i]) x)) :
    k ≤ Nat.log 4 (L x) + 3 := by
  let P : ℕ → Prop := fun i =>
    let xi := (rats^[2 * i]) x
    (Nat.digits 10 xi).count 3 ≤ (Nat.digits 10 xi).count 1 + 1 ∧
    2 * (Nat.digits 10 xi).count 2 + (Nat.digits 10 xi).count 3 + 1 ≤ (Nat.digits 10 xi).count 1
  by_cases hall : ∀ i < k, P i
  · have hm := subcase1a_stretch_bound hx hL hbal hle4 hstep hall
    omega
  · push Not at hall
    -- Find the least index m < k where ¬ P m
    classical
    let m := Nat.find hall
    have hm_spec : m < k ∧ ¬ P m := Nat.find_spec hall
    have hm_lt : m < k := hm_spec.1
    have hnotPm : ¬ P m := hm_spec.2
    have hsub : ∀ i < m, P i := by
      intro i hi
      by_contra hni
      exact Nat.find_min hall hi ⟨by omega, hni⟩
    have hm_le : m ≤ Nat.log 4 (L x) + 1 :=
      subcase1a_stretch_bound hx hL hbal hle4 (fun i hi => hstep i (by omega)) hsub
    have hiter_bal := balanced_iter hbal hstep
    have hiter_le4 : ∀ i ≤ m, ∀ d ∈ Nat.digits 10 ((rats^[2 * i]) x), d ≤ 4 := by
      intro i hi
      induction i with
      | zero => simpa using hle4
      | succ i ih =>
        rw [rats_iter_two_succ]
        have ⟨hp, hu⟩ := hstep i (by omega)
        have ⟨hc, hs⟩ := hsub i (by omega)
        have hbi := (hiter_bal i (by omega)).2
        exact (subcase1a_step (rats_normal_iter hx (2 * i)) (ih (by omega)) hbi
          hp.2.1 hp.2.2.1 hu hc hs).1
    -- Tight bound helper: if 4 * D m <= 3 * (L x + m) + 28, then m <= Nat.log 4 (L x)
    have hm_tight :
        (4 * (3 * (L ((rats^[2 * m]) x) - 3 * (Nat.digits 10 ((rats^[2 * m]) x)).count 1) - 2) ≤
          3 * (L x + m) + 28) → m ≤ Nat.log 4 (L x) := by
      intro hub
      let D : ℕ → ℕ := fun i =>
        3 * (L ((rats^[2 * i]) x) - 3 * (Nat.digits 10 ((rats^[2 * i]) x)).count 1) - 2
      apply exp4_stretch_bound_tight hL D
      · have ⟨hLx, hSx⟩ := length_sum_of_le4 hx.2.1 hx.2.2 hle4
        change L x = (Nat.digits 10 x).count 1 + (Nat.digits 10 x).count 2 +
          (Nat.digits 10 x).count 3 + (Nat.digits 10 x).count 4 at hLx
        change S x = (Nat.digits 10 x).count 1 + 2 * (Nat.digits 10 x).count 2 +
          3 * (Nat.digits 10 x).count 3 + 4 * (Nat.digits 10 x).count 4 at hSx
        simp [D]; omega
      · intro i hi
        simp only [D, rats_iter_two_succ]
        have ⟨hp, hu⟩ := hstep i (by omega)
        have ⟨hc, hs⟩ := hsub i hi
        have hbi := (hiter_bal i (by omega)).2
        exact (subcase1a_step (rats_normal_iter hx (2 * i)) (hiter_le4 i (by omega)) hbi
          hp.2.1 hp.2.2.1 hu hc hs).2.2.1
      · exact hub
    set xm := (rats^[2 * m]) x
    have hxm_norm : RatsNormal xm := rats_normal_iter hx (2 * m)
    have hxm_le4 : ∀ d ∈ Nat.digits 10 xm, d ≤ 4 := hiter_le4 m le_rfl
    have ⟨hxm_L, hxm_bal⟩ := hiter_bal m (le_of_lt hm_lt)
    change L xm = L x + m at hxm_L
    change S xm = 3 * L xm + 1 at hxm_bal
    have hxm_L241 : 241 ≤ L xm := by omega
    have ⟨hpm, hum⟩ := hstep m hm_lt
    -- Helper: if isCreeper at m + 1, then k <= m + 1
    have hstop1 : isCreeper (rats (rats xm)) → k ≤ m + 1 := by
      intro hcr; by_contra hgt
      have ⟨hp1, _⟩ := hstep (m + 1) (by omega)
      rw [rats_iter_two_succ] at hp1
      exact hp1.2.2.2 hcr
    -- Helper: if xm -> Shape A (with M >= 4), then k <= m + 2
    have hstop2_A : ∀ M, 4 ≤ M →
        Nat.digits 10 (rats (rats xm)) = [4, 4, 4] ++ List.replicate M 3 ++ [1] →
        k ≤ m + 2 := by
      intro M hM hA; by_contra hgt
      have ⟨hp1, hu1⟩ := hstep (m + 1) (by omega)
      rw [rats_iter_two_succ] at hp1 hu1
      have hcr := shapeA_hits_creeper (rats_normal_iter hxm_norm 2) hp1.2.1 hp1.2.2.1 hu1 hA hM
      have ⟨hp2, _⟩ := hstep (m + 2) (by omega)
      rw [rats_iter_two_succ, rats_iter_two_succ] at hp2
      exact hp2.2.2.2 hcr
    -- Helper: if xm -> Shape B (M >= 4), C (M >= 3), or D (M >= 3), then k <= m + 3
    have hstop3_B : ∀ M, 4 ≤ M →
        Nat.digits 10 (rats (rats xm)) = [5, 4] ++ List.replicate M 3 ++ [1] →
        k ≤ m + 3 := by
      intro M hM hB; by_contra hgt
      have ⟨hp1, hu1⟩ := hstep (m + 1) (by omega)
      rw [rats_iter_two_succ] at hp1 hu1
      have hA := shapeB_to_shapeA (rats_normal_iter hxm_norm 2) hp1.2.1 hp1.2.2.1 hu1 hB (by omega)
      have ⟨hp2, hu2⟩ := hstep (m + 2) (by omega)
      rw [rats_iter_two_succ, rats_iter_two_succ] at hp2 hu2
      have hcr := shapeA_hits_creeper (rats_normal_iter hxm_norm 4) hp2.2.1 hp2.2.2.1 hu2 hA hM
      have ⟨hp3, _⟩ := hstep (m + 3) (by omega)
      rw [rats_iter_two_succ, rats_iter_two_succ, rats_iter_two_succ] at hp3
      exact hp3.2.2.2 hcr
    have hstop3_C : ∀ M, 3 ≤ M →
        Nat.digits 10 (rats (rats xm)) = [5, 5] ++ List.replicate M 3 ++ [2, 1] →
        k ≤ m + 3 := by
      intro M hM hC; by_contra hgt
      have ⟨hp1, hu1⟩ := hstep (m + 1) (by omega)
      rw [rats_iter_two_succ] at hp1 hu1
      have hA := shapeC_to_shapeA (rats_normal_iter hxm_norm 2) hp1.2.1 hp1.2.2.1 hu1 hC hM
      have ⟨hp2, hu2⟩ := hstep (m + 2) (by omega)
      rw [rats_iter_two_succ, rats_iter_two_succ] at hp2 hu2
      have hcr := shapeA_hits_creeper (rats_normal_iter hxm_norm 4) hp2.2.1 hp2.2.2.1 hu2 hA (by omega)
      have ⟨hp3, _⟩ := hstep (m + 3) (by omega)
      rw [rats_iter_two_succ, rats_iter_two_succ, rats_iter_two_succ] at hp3
      exact hp3.2.2.2 hcr
    have hstop3_D : ∀ M, 3 ≤ M →
        Nat.digits 10 (rats (rats xm)) = [5, 4, 4] ++ List.replicate M 3 ++ [2, 1] →
        k ≤ m + 3 := by
      intro M hM hD; by_contra hgt
      have ⟨hp1, hu1⟩ := hstep (m + 1) (by omega)
      rw [rats_iter_two_succ] at hp1 hu1
      have hA := shapeD_to_shapeA (rats_normal_iter hxm_norm 2) hp1.2.1 hp1.2.2.1 hu1 hD hM
      have ⟨hp2, hu2⟩ := hstep (m + 2) (by omega)
      rw [rats_iter_two_succ, rats_iter_two_succ] at hp2 hu2
      have hcr := shapeA_hits_creeper (rats_normal_iter hxm_norm 4) hp2.2.1 hp2.2.2.1 hu2 hA (by omega)
      have ⟨hp3, _⟩ := hstep (m + 3) (by omega)
      rw [rats_iter_two_succ, rats_iter_two_succ, rats_iter_two_succ] at hp3
      exact hp3.2.2.2 hcr
    set c1 := (Nat.digits 10 xm).count 1
    set c2 := (Nat.digits 10 xm).count 2
    set c3 := (Nat.digits 10 xm).count 3
    set c4 := (Nat.digits 10 xm).count 4
    have ⟨hLm, hSm⟩ := length_sum_of_le4 hxm_norm.2.1 hxm_norm.2.2 hxm_le4
    change L xm = c1 + c2 + c3 + c4 at hLm
    change S xm = c1 + 2 * c2 + 3 * c3 + 4 * c4 at hSm
    have hc4m : c4 = 2 * c1 + c2 + 1 := by omega
    have hLxm_eq : L xm = 3 * c1 + 2 * c2 + c3 + 1 := by omega
    by_cases hc1_zero : c1 = 0
    · -- c1 = 0 can only occur at m = 0!
      have hm0 : m = 0 := by
        by_contra hne
        have hmpos : 0 < m := Nat.pos_of_ne_zero hne
        have hprev := subcase1a_step (rats_normal_iter hx (2 * (m - 1)))
          (hiter_le4 (m - 1) (by omega)) (hiter_bal (m - 1) (by omega)).2
          (hstep (m - 1) (by omega)).1.2.1 (hstep (m - 1) (by omega)).1.2.2.1
          (hstep (m - 1) (by omega)).2 (hsub (m - 1) (by omega)).1 (hsub (m - 1) (by omega)).2
        have heq_xm : rats (rats ((rats^[2 * (m - 1)]) x)) = xm := by
          have : m = (m - 1) + 1 := by omega
          conv_rhs => simp only [xm]; rw [this, rats_iter_two_succ]
        rw [heq_xm] at hprev
        have hs := (hsub (m - 1) (by omega)).2
        omega
      by_cases hc3_zero : c3 = 0
      · have hB := c1_zero_eq0_to_shapeB hxm_norm hxm_L241 hxm_le4 hxm_bal hpm.2.1 hpm.2.2.1 hum hc1_zero hc3_zero
        have hk3 := hstop3_B (L xm - 2) (by omega) hB
        omega
      · have hA := c1_zero_ge1_to_shapeA hxm_norm hxm_L241 hxm_le4 hxm_bal hpm.2.1 hpm.2.2.1 hum hc1_zero (by omega)
        have hk2 := hstop2_A (L xm - 3) (by omega) hA
        omega
    · have hc1_pos : 1 ≤ c1 := by omega
      by_cases hlt : c3 < c1
      · have hsub1b : c1 ≤ 2 * c2 + c3 := by
          change ¬ (c3 ≤ c1 + 1 ∧ 2 * c2 + c3 + 1 ≤ c1) at hnotPm; omega
        have ⟨hle4', hc1', hc3'⟩ := subcase1b_lt_to_case2 hxm_norm hxm_le4 hxm_bal
          hpm.2.1 hpm.2.2.1 hum hc1_pos hlt hsub1b
        have hk2 : k ≤ m + 2 := by
          by_contra hgt
          have ⟨hp1, hu1⟩ := hstep (m + 1) (by omega)
          rw [rats_iter_two_succ] at hp1 hu1
          have ⟨hL1', hbal1'⟩ := hiter_bal (m + 1) (by omega)
          rw [rats_iter_two_succ] at hL1' hbal1'
          have hnorm2 : RatsNormal (rats (rats xm)) := rats_normal_iter hxm_norm 2
          have ⟨hL_eq, hS_eq⟩ := length_sum_of_le4 hnorm2.2.1 hnorm2.2.2 hle4'
          have hL_rr : 242 ≤ L (rats (rats xm)) := by
            have h1 := hpm.2.2.1
            change L (rats (rats xm)) = L xm + 1 at h1
            omega
          have hcr := case2_hits_creeper hnorm2 hle4' hbal1'
            hp1.2.1 hp1.2.2.1 hu1 (by omega) (by omega) (by
              change L (rats (rats xm)) = _ at hL_eq
              change S (rats (rats xm)) = _ at hS_eq
              change S (rats (rats xm)) = 3 * L (rats (rats xm)) + 1 at hbal1'
              omega)
          have ⟨hp2, _⟩ := hstep (m + 2) (by omega)
          rw [rats_iter_two_succ, rats_iter_two_succ] at hp2
          exact hp2.2.2.2 hcr
        omega
      · by_cases heq1 : c3 = c1
        · by_cases hc2_zero : c2 = 0
          · have hB := subcase1b_eq_zero_to_shapeB hxm_norm hxm_le4 hxm_bal
              hpm.2.1 hpm.2.2.1 hum hc1_pos heq1 hc2_zero
            have hk3 := hstop3_B (4 * c1 - 1) (by omega) hB
            have hmt := hm_tight (by change 4 * (3 * (L xm - 3 * c1) - 2) ≤ 3 * (L x + m) + 28; omega)
            omega
          · have hA := subcase1b_eq_pos_to_shapeA hxm_norm hxm_le4 hxm_bal
              hpm.2.1 hpm.2.2.1 hum hc1_pos heq1 (by omega)
            have hk2 := hstop2_A (4 * c1 + 2 * c2 - 2) (by omega) hA
            omega
        · by_cases heq2 : c3 = c1 + 1
          · by_cases hc2_zero : c2 = 0
            · have hC := subcase1b_succ_zero_to_shapeC hxm_norm hxm_le4 hxm_bal
                hpm.2.1 hpm.2.2.1 hum hc1_pos heq2 hc2_zero
              have hk3 := hstop3_C (4 * c1 - 1) (by omega) hC
              have hmt := hm_tight (by change 4 * (3 * (L xm - 3 * c1) - 2) ≤ 3 * (L x + m) + 28; omega)
              omega
            · have hcr := case2_hits_creeper hxm_norm hxm_le4 hxm_bal
                hpm.2.1 hpm.2.2.1 hum hc1_pos (by omega) (by omega)
              have hk1 := hstop1 hcr
              omega
          · -- c1 + 1 < c3
            by_cases ha6 : 2 ≤ 2 * c2 + c3 - c1 - 1
            · have hcr := case2_hits_creeper hxm_norm hxm_le4 hxm_bal
                hpm.2.1 hpm.2.2.1 hum hc1_pos (by omega) ha6
              have hk1 := hstop1 hcr
              omega
            · have hc2_zero : c2 = 0 := by omega
              have heq3 : c3 = c1 + 2 := by omega
              have hD := case2_a6_eq1_to_shapeD hxm_norm hxm_le4 hxm_bal
                hpm.2.1 hpm.2.2.1 hum hc1_pos heq3 hc2_zero
              have hk3 := hstop3_D (4 * c1 - 1) (by omega) hD
              have hmt := hm_tight (by change 4 * (3 * (L xm - 3 * c1) - 2) ≤ 3 * (L x + m) + 28; omega)
              omega

/-! ### Part 5b: Exact closed-form analysis for max-digit <= 5 -/

lemma digits_eq_replicate_le5 {w : List ℕ}
    (hsort : w.Pairwise (· ≥ ·)) (hpos : ∀ d ∈ w, 0 < d) (hle : ∀ d ∈ w, d ≤ 5) :
    w = List.replicate (w.count 5) 5 ++ List.replicate (w.count 4) 4 ++
        List.replicate (w.count 3) 3 ++ List.replicate (w.count 2) 2 ++
        List.replicate (w.count 1) 1 := by
  apply pairwise_ge_eq_of_perm hsort
  · apply append_pairwise_ge
    · apply append_pairwise_ge
      · apply append_pairwise_ge
        · apply append_pairwise_ge (replicate_pairwise_ge _ 5) (replicate_pairwise_ge _ 4)
          intro a ha b hb; simp at ha hb; omega
        · exact replicate_pairwise_ge _ 3
        · intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb
          rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
      · exact replicate_pairwise_ge _ 2
      · intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb
        rcases ha with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
    · exact replicate_pairwise_ge _ 1
    · intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb
      rcases ha with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
  · rw [List.perm_iff_count]
    intro d
    simp only [List.count_append, List.count_replicate]
    by_cases h5 : d = 5
    · subst h5; simp
    · by_cases h4 : d = 4
      · subst h4; simp
      · by_cases h3 : d = 3
        · subst h3; simp
        · by_cases h2 : d = 2
          · subst h2; simp
          · by_cases h1 : d = 1
            · subst h1; simp
            · have hnot : d ∉ w := by
                intro hd; have := hpos d hd; have := hle d hd; omega
              rw [List.count_eq_zero.mpr hnot]
              simp [Ne.symm h5, Ne.symm h4, Ne.symm h3, Ne.symm h2, Ne.symm h1]

lemma length_sum_of_le5 {w : List ℕ}
    (hsort : w.Pairwise (· ≥ ·)) (hpos : ∀ d ∈ w, 0 < d) (hle : ∀ d ∈ w, d ≤ 5) :
    w.length = w.count 1 + w.count 2 + w.count 3 + w.count 4 + w.count 5 ∧
    w.sum = w.count 1 + 2 * w.count 2 + 3 * w.count 3 + 4 * w.count 4 + 5 * w.count 5 := by
  have heq := digits_eq_replicate_le5 hsort hpos hle
  constructor
  · conv_lhs => rw [heq]
    simp; omega
  · conv_lhs => rw [heq]
    simp [List.sum_replicate]; omega

lemma eq_of_perm_rep7654 {w : List ℕ} (hsort : w.Pairwise (· ≥ ·)) {a b c d : ℕ}
    (hp : w.Perm (List.replicate a 7 ++ List.replicate b 6 ++ List.replicate c 5 ++ List.replicate d 4)) :
    w = List.replicate a 7 ++ List.replicate b 6 ++ List.replicate c 5 ++ List.replicate d 4 := by
  apply pairwise_ge_eq_of_perm hsort _ hp
  apply append_pairwise_ge
  · apply append_pairwise_ge
    · apply append_pairwise_ge (replicate_pairwise_ge _ 7) (replicate_pairwise_ge _ 6)
      intro x hx y hy; simp at hx hy; omega
    · exact replicate_pairwise_ge _ 5
    · intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy
      rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · exact replicate_pairwise_ge _ 4
  · intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy
    rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega

lemma carryCount_zero_of_le4 (as bs : List ℕ) (hlen : as.length = bs.length)
    (ha : ∀ a ∈ as, a ≤ 4) (hb : ∀ b ∈ bs, b ≤ 4) :
    carryCount as bs 0 = 0 := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [carryCount] at hlen ⊢
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have ha' := ha a (by simp)
      have hb' := hb b (by simp)
      have hdiv : (a + b + 0) / 10 = 0 := by omega
      simp only [carryCount, hdiv, Nat.zero_add]
      exact ih bs (by simp at hlen; omega) (fun x hx => ha x (by simp [hx])) (fun x hx => hb x (by simp [hx]))

lemma dropWhile_zero_of_pos {l : List ℕ} (hpos : ∀ a ∈ l, 0 < a) :
    l.dropWhile (· == 0) = l := by
  cases l with
  | nil => simp
  | cons a t =>
    have ha : a ≠ 0 := by have := hpos a (by simp); omega
    have hne : (a == 0) = false := beq_false_of_ne ha
    simp [hne]

/-- Exact x4 construction: for any balanced RATS-normal x with max_dig <= 5 and c5 <= c1,
replacing 5^{c5} with 4^{c5} and 1^{c5} with 2^{c5} gives a max_dig <= 4 RATS-normal x4
with the EXACT same length, digit sum, rats image, and c1(x4) = c1(x) - c5(x). -/
lemma exists_le4_same_rats {x : ℕ}
    (hx : RatsNormal x) (hL : 241 ≤ L x) (hbal : S x = 3 * L x + 1)
    (hle5 : ∀ d ∈ Nat.digits 10 x, d ≤ 5)
    (hc5_le : (Nat.digits 10 x).count 5 ≤ (Nat.digits 10 x).count 1)
    (hL1 : L (rats x) = L x) (hS1 : S (rats x) = 2 * S x) :
    ∃ x4 : ℕ, RatsNormal x4 ∧ L x4 = L x ∧ S x4 = S x ∧
      (∀ d ∈ Nat.digits 10 x4, d ≤ 4) ∧
      (Nat.digits 10 x4).count 1 = (Nat.digits 10 x).count 1 - (Nat.digits 10 x).count 5 ∧
      (Nat.digits 10 x4).count 2 = (Nat.digits 10 x).count 2 + (Nat.digits 10 x).count 5 ∧
      (Nat.digits 10 x4).count 3 = (Nat.digits 10 x).count 3 ∧
      rats x4 = rats x := by
  set d := Nat.digits 10 x
  set c1 := d.count 1; set c2 := d.count 2; set c3 := d.count 3
  set c4 := d.count 4; set c5 := d.count 5
  have ⟨hLd, hSd⟩ := length_sum_of_le5 hx.2.1 hx.2.2 hle5
  change d.length = c1 + c2 + c3 + c4 + c5 at hLd
  change d.sum = c1 + 2 * c2 + 3 * c3 + 4 * c4 + 5 * c5 at hSd
  have hc4_eq : 2 * c5 + c4 = 2 * c1 + c2 + 1 := by
    have hbal' : d.sum = 3 * d.length + 1 := hbal; omega
  have hc4_ge : c1 - c5 ≤ c4 := by omega
  let w4 : List ℕ :=
    List.replicate (c4 + c5) 4 ++ List.replicate c3 3 ++
    List.replicate (c2 + c5) 2 ++ List.replicate (c1 - c5) 1
  have hw4_sort : w4.Pairwise (· ≥ ·) := by
    apply append_pairwise_ge
    · apply append_pairwise_ge
      · apply append_pairwise_ge (replicate_pairwise_ge _ 4) (replicate_pairwise_ge _ 3)
        intro a ha b hb; simp at ha hb; omega
      · exact replicate_pairwise_ge _ 2
      · intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb
        rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · exact replicate_pairwise_ge _ 1
    · intro a ha b hb; simp only [List.mem_append, List.mem_replicate] at ha hb
      rcases ha with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
  have hw4_pos : ∀ a ∈ w4, 0 < a := by
    intro a ha; simp only [w4, List.mem_append, List.mem_replicate] at ha
    rcases ha with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
  have hw4_le4 : ∀ a ∈ w4, a ≤ 4 := by
    intro a ha; simp only [w4, List.mem_append, List.mem_replicate] at ha
    rcases ha with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
  have hw4_lt10 : ∀ a ∈ w4, a < 10 := fun a ha => by have := hw4_le4 a ha; omega
  let x4 := Nat.ofDigits 10 w4
  have hx4_dig : Nat.digits 10 x4 = w4 := by
    apply Nat.digits_ofDigits 10 (by norm_num) w4 hw4_lt10
    intro hne; have := hw4_pos _ (List.getLast_mem hne); omega
  have hx4_L : L x4 = L x := by
    unfold L; rw [hx4_dig]; change w4.length = d.length
    simp only [w4, List.length_append, List.length_replicate]; omega
  have hx4_S : S x4 = S x := by
    unfold S; rw [hx4_dig]; change w4.sum = d.sum
    simp only [w4, List.sum_append, List.sum_replicate, smul_eq_mul]; omega
  have hx4_pos : 0 < x4 := by
    by_contra h0; have hx40 : x4 = 0 := by omega
    have : L x4 = 0 := by unfold L; rw [hx40]; simp
    omega
  have hx4_norm : RatsNormal x4 := ⟨hx4_pos, by rw [hx4_dig]; exact hw4_sort, by rw [hx4_dig]; exact hw4_pos⟩
  have hperm_x := (uniform_flat_perm hx hL1 hS1).2
  change (Nat.digits 10 (rats x)).Perm ((d.zip d.reverse).map (fun p => p.1 + p.2)) at hperm_x
  have hperm_x4 : (Nat.digits 10 (rats x4)).Perm ((w4.zip w4.reverse).map (fun p => p.1 + p.2)) := by
    have ⟨hdig4, _⟩ := raw_digits_eq_addDigits hx4_norm
    rw [hx4_dig] at hdig4
    have hlen4 : w4.length = w4.reverse.length := by simp
    have hcc0 : carryCount w4 w4.reverse 0 = 0 :=
      carryCount_zero_of_le4 w4 w4.reverse hlen4 hw4_le4 (fun b hb => hw4_le4 b (List.mem_reverse.mp hb))
    have ⟨hc0, hout, _⟩ := addDigits_zero_carries w4 w4.reverse hlen4 hcc0
    rw [hc0] at hdig4; simp only [↓reduceIte, hout] at hdig4
    have hspec := @rats_digits_spec x4
    set raw4 := x4 + Nat.ofDigits 10 (Nat.digits 10 x4).reverse
    set s4 := (Nat.digits 10 raw4).mergeSort (fun a b => decide (b ≤ a))
    have hraw4_dig : Nat.digits 10 raw4 = (w4.zip w4.reverse).map (fun p => p.1 + p.2) := by
      simpa [raw4, hx4_dig] using hdig4
    have hs4_perm : s4.Perm ((w4.zip w4.reverse).map (fun p => p.1 + p.2)) := by
      rw [← hraw4_dig]; exact List.mergeSort_perm _ _
    have hs4_pos : ∀ a ∈ s4.reverse, 0 < a := by
      intro a ha
      have ha' := hs4_perm.subset (List.mem_reverse.mp ha)
      simp only [List.mem_map] at ha'
      obtain ⟨p, hp, rfl⟩ := ha'
      have hp1 := hw4_pos p.1 (List.of_mem_zip hp).1
      omega
    have hdig_r4 : Nat.digits 10 (rats x4) = s4 := by
      have h1 := hspec.1
      change Nat.digits 10 (rats x4) = (s4.reverse.dropWhile (· == 0)).reverse at h1
      rw [h1, dropWhile_zero_of_pos hs4_pos, List.reverse_reverse]
    rw [hdig_r4]; exact hs4_perm
  have hmid_perm : ((w4.zip w4.reverse).map (fun p => p.1 + p.2)).Perm
      ((d.zip d.reverse).map (fun p => p.1 + p.2)) := by
    let mid := List.replicate (c4 - (c1 - c5)) 4 ++ List.replicate c3 3 ++ List.replicate c2 2
    have hd_eq : d = List.replicate c5 5 ++ List.replicate (c1 - c5) 4 ++ mid ++
        List.replicate (c1 - c5) 1 ++ List.replicate c5 1 := by
      have hd0 := digits_eq_replicate_le5 hx.2.1 hx.2.2 hle5
      change d = List.replicate c5 5 ++ List.replicate c4 4 ++ List.replicate c3 3 ++
        List.replicate c2 2 ++ List.replicate c1 1 at hd0
      have hs4 : List.replicate c4 4 = List.replicate (c1 - c5) 4 ++ List.replicate (c4 - (c1 - c5)) 4 := by
        rw [← List.replicate_add]; congr 1; omega
      have hs1 : List.replicate c1 1 = List.replicate (c1 - c5) 1 ++ List.replicate c5 1 := by
        rw [← List.replicate_add]; congr 1; omega
      rw [hd0, hs4, hs1]; simp only [mid, List.append_assoc]
    have hd_rev : d.reverse = List.replicate c5 1 ++ List.replicate (c1 - c5) 1 ++ mid.reverse ++
        List.replicate (c1 - c5) 4 ++ List.replicate c5 5 := by
      rw [hd_eq]; simp only [List.reverse_append, List.reverse_replicate, List.append_assoc]
    have hw4_eq : w4 = List.replicate (c1 - c5) 4 ++ List.replicate c5 4 ++ mid ++
        List.replicate c5 2 ++ List.replicate (c1 - c5) 1 := by
      have hs4 : List.replicate (c4 + c5) 4 =
          List.replicate (c1 - c5) 4 ++ List.replicate c5 4 ++ List.replicate (c4 - (c1 - c5)) 4 := by
        rw [← List.replicate_add, ← List.replicate_add]; congr 1; omega
      have hs2 : List.replicate (c2 + c5) 2 = List.replicate c2 2 ++ List.replicate c5 2 := by
        rw [← List.replicate_add]
      simp only [w4, mid]; rw [hs4, hs2]; simp only [List.append_assoc]
    have hw4_rev : w4.reverse = List.replicate (c1 - c5) 1 ++ List.replicate c5 2 ++ mid.reverse ++
        List.replicate c5 4 ++ List.replicate (c1 - c5) 4 := by
      rw [hw4_eq]; simp only [List.reverse_append, List.reverse_replicate, List.append_assoc]
    rw [hw4_rev, hw4_eq, hd_rev, hd_eq]
    simp only [List.append_assoc]
    rw [List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp)]
    rw [List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp)]
    simp only [List.map_append, zip_replicate_replicate, map_add_replicate]
    rw [List.perm_iff_count]; intro a
    simp only [List.count_append, List.count_replicate, beq_iff_eq]
    split_ifs <;> omega
  have hrats_eq : rats x4 = rats x := by
    have hdig_eq : Nat.digits 10 (rats x4) = Nat.digits 10 (rats x) :=
      pairwise_ge_eq_of_perm (rats_normal_of_pos hx4_norm.1).2.1 (rats_normal_of_pos hx.1).2.1
        (hperm_x4.trans (hmid_perm.trans hperm_x.symm))
    rw [← Nat.ofDigits_digits 10 (rats x4), ← Nat.ofDigits_digits 10 (rats x), hdig_eq]
  have hc1_4 : (Nat.digits 10 x4).count 1 = c1 - c5 := by
    rw [hx4_dig]; simp [w4, List.count_replicate]
  have hc2_4 : (Nat.digits 10 x4).count 2 = c2 + c5 := by
    rw [hx4_dig]; simp [w4, List.count_replicate]
  have hc3_4 : (Nat.digits 10 x4).count 3 = c3 := by
    rw [hx4_dig]; simp [w4, List.count_replicate]
  exact ⟨x4, hx4_norm, hx4_L, hx4_S, by rw [hx4_dig]; exact hw4_le4, hc1_4, hc2_4, hc3_4, hrats_eq⟩

/-- Any balanced max_dig <= 4 state with L >= 241 and c1 <= 2 hits creeper in <= 3 steps. -/
lemma max_le_4_c1_le_2_bound {x k : ℕ}
    (hx : RatsNormal x) (hL : 241 ≤ L x) (hbal : S x = 3 * L x + 1)
    (hle4 : ∀ d ∈ Nat.digits 10 x, d ≤ 4)
    (hc1_le2 : (Nat.digits 10 x).count 1 ≤ 2)
    (hstep : ∀ i < k, AlignedPair ((rats^[2 * i]) x) ∧ IsUniformAligned ((rats^[2 * i]) x)) :
    k ≤ 3 ∧ (1 ≤ (Nat.digits 10 x).count 1 → k ≤ 2) := by
  suffices h : (1 ≤ (Nat.digits 10 x).count 1 → k ≤ 2) ∧ ((Nat.digits 10 x).count 1 = 0 → k ≤ 3) by
    exact ⟨by by_cases h0 : (Nat.digits 10 x).count 1 = 0 <;> [exact h.2 h0; exact le_trans (h.1 (by omega)) (by omega)], h.1⟩
  constructor
  · intro hc1_pos
    by_contra hgt; push Not at hgt
    set c1 := (Nat.digits 10 x).count 1; set c2 := (Nat.digits 10 x).count 2
    set c3 := (Nat.digits 10 x).count 3; set c4 := (Nat.digits 10 x).count 4
    have ⟨hLx, hSx⟩ := length_sum_of_le4 hx.2.1 hx.2.2 hle4
    change L x = c1 + c2 + c3 + c4 at hLx; change S x = c1 + 2 * c2 + 3 * c3 + 4 * c4 at hSx
    have hc4_eq : c4 = 2 * c1 + c2 + 1 := by omega
    have hL_eq : L x = 3 * c1 + 2 * c2 + c3 + 1 := by omega
    have ⟨hp0, hu0⟩ := hstep 0 (by omega)
    simp only [Nat.mul_zero, Function.iterate_zero_apply] at hp0 hu0
    have ⟨hp1, hu1⟩ := hstep 1 (by omega)
    have h1eq : (rats^[2 * 1]) x = rats (rats x) := rfl; rw [h1eq] at hp1 hu1
    have ⟨hp2, _⟩ := hstep 2 (by omega)
    have h2eq : (rats^[2 * 2]) x = rats (rats (rats (rats x))) := rfl; rw [h2eq] at hp2
    by_cases hcase2 : c1 + 1 ≤ c3
    · exact hp1.2.2.2 (case2_hits_creeper hx hle4 hbal hp0.2.1 hp0.2.2.1 hu0 hc1_pos hcase2 (by omega))
    · by_cases heq : c3 = c1
      · have hA := subcase1b_eq_pos_to_shapeA hx hle4 hbal hp0.2.1 hp0.2.2.1 hu0 hc1_pos heq (by omega)
        exact hp2.2.2.2 (shapeA_hits_creeper (rats_normal_iter hx 2) hp1.2.1 hp1.2.2.1 hu1 hA (by omega))
      · have hlt : c3 < c1 := by omega
        have ⟨hle4', hc1', hc3'⟩ := subcase1b_lt_to_case2 hx hle4 hbal hp0.2.1 hp0.2.2.1 hu0 hc1_pos hlt (by omega)
        have hbal1 := (balanced_iter hbal hstep 1 (by omega)).2; rw [h1eq] at hbal1
        have hnorm2 : RatsNormal (rats (rats x)) := rats_normal_iter hx 2
        have ⟨hL1, hS1⟩ := length_sum_of_le4 hnorm2.2.1 hnorm2.2.2 hle4'
        have hL_rr : 242 ≤ L (rats (rats x)) := by have := hp0.2.2.1; omega
        exact hp2.2.2.2 (case2_hits_creeper hnorm2 hle4' hbal1 hp1.2.1 hp1.2.2.1 hu1 (by omega) (by omega) (by
          change L (rats (rats x)) = _ at hL1; change S (rats (rats x)) = _ at hS1
          change S (rats (rats x)) = 3 * L (rats (rats x)) + 1 at hbal1; omega))
  · intro hc1_zero
    by_contra hgt; push Not at hgt
    set c1 := (Nat.digits 10 x).count 1; set c2 := (Nat.digits 10 x).count 2
    set c3 := (Nat.digits 10 x).count 3; set c4 := (Nat.digits 10 x).count 4
    have ⟨hp0, hu0⟩ := hstep 0 (by omega)
    simp only [Nat.mul_zero, Function.iterate_zero_apply] at hp0 hu0
    have ⟨hp1, hu1⟩ := hstep 1 (by omega)
    have h1eq : (rats^[2 * 1]) x = rats (rats x) := rfl; rw [h1eq] at hp1 hu1
    have ⟨hp2, hu2⟩ := hstep 2 (by omega)
    have h2eq : (rats^[2 * 2]) x = rats (rats (rats (rats x))) := rfl; rw [h2eq] at hp2 hu2
    have ⟨hp3, _⟩ := hstep 3 (by omega)
    have h3eq : (rats^[2 * 3]) x = rats (rats (rats (rats (rats (rats x))))) := rfl; rw [h3eq] at hp3
    by_cases hc3_zero : c3 = 0
    · have hB := c1_zero_eq0_to_shapeB hx hL hle4 hbal hp0.2.1 hp0.2.2.1 hu0 hc1_zero hc3_zero
      have hA := shapeB_to_shapeA (rats_normal_iter hx 2) hp1.2.1 hp1.2.2.1 hu1 hB (by omega)
      exact hp3.2.2.2 (shapeA_hits_creeper (rats_normal_iter hx 4) hp2.2.1 hp2.2.2.1 hu2 hA (by omega))
    · have hA := c1_zero_ge1_to_shapeA hx hL hle4 hbal hp0.2.1 hp0.2.2.1 hu0 hc1_zero (by omega)
      exact hp2.2.2.2 (shapeA_hits_creeper (rats_normal_iter hx 2) hp1.2.1 hp1.2.2.1 hu1 hA (by omega))

/-- Exact reduction of max_dig <= 5 with c5 <= c1 to max_dig <= 4 (gives k <= log4 L + 3,
and k <= 3 whenever c1 <= 2). -/
lemma h1_from_max_le5_le_c1 {x k : ℕ}
    (hx : RatsNormal x) (hL : 241 ≤ L x) (hbal : S x = 3 * L x + 1)
    (hle5 : ∀ d ∈ Nat.digits 10 x, d ≤ 5)
    (hc5_le : (Nat.digits 10 x).count 5 ≤ (Nat.digits 10 x).count 1)
    (hstep : ∀ i < k, AlignedPair ((rats^[2 * i]) x) ∧ IsUniformAligned ((rats^[2 * i]) x)) :
    k ≤ Nat.log 4 (L x) + 3 ∧ ((Nat.digits 10 x).count 1 ≤ 2 → k ≤ 3) := by
  by_cases hk0 : k = 0
  · exact ⟨by omega, fun _ => by omega⟩
  have ⟨hp0, hu0⟩ := hstep 0 (by omega)
  simp only [Nat.mul_zero, Function.iterate_zero_apply] at hp0 hu0
  obtain ⟨x4, hx4_norm, hx4_L, hx4_S, hx4_le4, hx4_c1, _, _, hrats_eq⟩ :=
    exists_le4_same_rats hx hL hbal hle5 hc5_le hp0.2.1 hu0.1
  have hiter_eq : ∀ i, 1 ≤ i → (rats^[2 * i]) x4 = (rats^[2 * i]) x := by
    intro i hi
    have h2 : 2 * i = (2 * i - 1) + 1 := by omega
    rw [h2, Function.iterate_succ_apply, Function.iterate_succ_apply, hrats_eq]
  by_cases hcr4 : isCreeper x4
  · obtain ⟨m, hm⟩ := hcr4
    have hm_dig : Nat.digits 10 x4 = [4, 4, 4, 4] ++ List.replicate (m + 2) 3 ++ [2, 1] := by
      rw [hm]
      apply Nat.digits_ofDigits 10 (by norm_num)
      · intro a ha; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_replicate] at ha
        rcases ha with ((rfl | rfl | rfl | rfl) | ⟨_, rfl⟩) | (rfl | rfl) <;> omega
      · intro _; simp
    have hL4 : L x4 = m + 8 := by unfold L; rw [hm_dig]; simp
    have hcr_rr : isCreeper (rats (rats x4)) := by
      have hbal4 : S x4 = 3 * L x4 + 1 := by omega
      have hL14 : L (rats x4) = L x4 := by rw [hrats_eq, hx4_L]; exact hp0.2.1
      have hL24 : L (rats (rats x4)) = L x4 + 1 := by rw [hrats_eq, hx4_L]; exact hp0.2.2.1
      have hu4 : IsUniformAligned x4 := ⟨by rw [hrats_eq, hx4_S]; exact hu0.1,
        by rw [hrats_eq, hx4_L]; exact hu0.2⟩
      have hc1_4 : (Nat.digits 10 x4).count 1 = 1 := by rw [hm_dig]; simp [List.count_replicate]
      have hc2_4 : (Nat.digits 10 x4).count 2 = 1 := by rw [hm_dig]; simp [List.count_replicate]
      have hc3_4 : (Nat.digits 10 x4).count 3 = m + 2 := by rw [hm_dig]; simp
      exact case2_hits_creeper hx4_norm hx4_le4 hbal4 hL14 hL24 hu4 (by omega) (by omega) (by omega)
    rw [hrats_eq] at hcr_rr
    have hk1 : k ≤ 1 := by
      by_contra hgt
      have ⟨hp1, _⟩ := hstep 1 (by omega)
      have h2 : (rats^[2 * 1]) x = rats (rats x) := rfl
      rw [h2] at hp1
      exact hp1.2.2.2 hcr_rr
    exact ⟨by omega, fun _ => by omega⟩
  · have hstep4 : ∀ i < k, AlignedPair ((rats^[2 * i]) x4) ∧ IsUniformAligned ((rats^[2 * i]) x4) := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        simp only [Nat.mul_zero, Function.iterate_zero_apply]
        exact ⟨⟨by omega, by rw [hrats_eq, hx4_L]; exact hp0.2.1,
                by rw [hrats_eq, hx4_L]; exact hp0.2.2.1, hcr4⟩,
               ⟨by rw [hrats_eq, hx4_S]; exact hu0.1,
                by rw [hrats_eq, hx4_L]; exact hu0.2⟩⟩
      · rw [hiter_eq i (by omega)]
        exact hstep i hi
    refine ⟨?_, ?_⟩
    · have hres := h1_from_max_le_4 hx4_norm (by omega) (by omega) hx4_le4 hstep4
      rw [hx4_L] at hres; exact hres
    · intro hc1_le2
      exact (max_le_4_c1_le_2_bound hx4_norm (by omega) (by omega) hx4_le4 (by omega) hstep4).1

/-- Step-2 analysis for y = 7^{a7} ++ 6^{a6} ++ 5^{a5} ++ 4^{a4} with a7 >= 2 and a4 + a5 + 2 <= a7.
Proves z = rats y has max_dig <= 5, 1 <= c1(z) <= 2, and c5(z) = 2 * a7 - L y. -/
lemma y_eq_7654_step {y a7 a6 a5 a4 : ℕ} (hy : RatsNormal y)
    (hL2 : L (rats y) = L y + 1) (hS2 : S (rats y) + 9 * L y = 2 * S y)
    (hy_eq : Nat.digits 10 y = List.replicate a7 7 ++ List.replicate a6 6 ++
      List.replicate a5 5 ++ List.replicate a4 4)
    (ha7 : 2 ≤ a7) (hsmall : a4 + a5 + 2 ≤ a7) (hpos_rest : 1 ≤ a6 + a5 + a4) :
    (∀ d ∈ Nat.digits 10 (rats y), d ≤ 5) ∧
    1 ≤ (Nat.digits 10 (rats y)).count 1 ∧
    (Nat.digits 10 (rats y)).count 1 ≤ 2 ∧
    (Nat.digits 10 (rats y)).count 5 = 2 * a7 - L y ∧
    (1 ≤ a4 → (Nat.digits 10 (rats y)).count 1 = 2) ∧
    (2 * a7 ≤ L y → L y - 2 * a7 ≤ (Nat.digits 10 (rats y)).count 3) := by
  have hLy : L y = a7 + a6 + a5 + a4 := by unfold L; rw [hy_eq]; simp; omega
  obtain ⟨e0, et, el, ert, he, her, h11, h10, hperm⟩ := uniform_gain_perm hy hL2 hS2
  have he_cons : Nat.digits 10 y =
      7 :: (List.replicate (a7 - 1) 7 ++ List.replicate a6 6 ++ List.replicate a5 5 ++ List.replicate a4 4) := by
    rw [hy_eq]; have : a7 = (a7 - 1) + 1 := by omega
    conv_lhs => arg 1; arg 1; arg 1; rw [this, List.replicate_succ]
    simp only [List.cons_append, List.append_assoc]
  have he0 : e0 = 7 := by have h := he.symm.trans he_cons; injection h
  have het : et = List.replicate (a7 - 1) 7 ++ List.replicate a6 6 ++
      List.replicate a5 5 ++ List.replicate a4 4 := by
    have h := he.symm.trans he_cons; injection h
  have hert_decomp : ∃ b4 b5 b6,
      (el = 4 ∨ el = 5 ∨ el = 6) ∧
      b4 + b5 + b6 = a4 + a5 + a6 - 1 ∧
      b4 + b5 ≤ a4 + a5 ∧
      ert = List.replicate b4 4 ++ List.replicate b5 5 ++ List.replicate b6 6 ++ List.replicate a7 7 := by
    have hrev : (Nat.digits 10 y).reverse =
        List.replicate a4 4 ++ List.replicate a5 5 ++ List.replicate a6 6 ++ List.replicate a7 7 := by
      rw [hy_eq]; simp only [List.reverse_append, List.reverse_replicate, List.append_assoc]
    by_cases ha4 : 1 ≤ a4
    · have hcons : (Nat.digits 10 y).reverse =
          4 :: (List.replicate (a4 - 1) 4 ++ List.replicate a5 5 ++ List.replicate a6 6 ++ List.replicate a7 7) := by
        rw [hrev]; have : a4 = (a4 - 1) + 1 := by omega
        conv_lhs => arg 1; rw [this, List.replicate_succ]
        simp only [List.cons_append, List.append_assoc]
      have hel : el = 4 := by have h := her.symm.trans hcons; injection h
      have hert' : ert = List.replicate (a4 - 1) 4 ++ List.replicate a5 5 ++
          List.replicate a6 6 ++ List.replicate a7 7 := by
        have h := her.symm.trans hcons; injection h
      exact ⟨a4 - 1, a5, a6, Or.inl hel, by omega, by omega, hert'⟩
    · have ha40 : a4 = 0 := by omega
      by_cases ha5 : 1 ≤ a5
      · have hcons : (Nat.digits 10 y).reverse =
            5 :: (List.replicate 0 4 ++ List.replicate (a5 - 1) 5 ++ List.replicate a6 6 ++ List.replicate a7 7) := by
          rw [hrev, ha40]; have : a5 = (a5 - 1) + 1 := by omega
          simp only [List.replicate_zero, List.nil_append]
          conv_lhs => arg 1; rw [this, List.replicate_succ]
          simp only [List.cons_append, List.append_assoc]
        have hel : el = 5 := by have h := her.symm.trans hcons; injection h
        have hert' : ert = List.replicate 0 4 ++ List.replicate (a5 - 1) 5 ++
            List.replicate a6 6 ++ List.replicate a7 7 := by
          have h := her.symm.trans hcons; injection h
        exact ⟨0, a5 - 1, a6, Or.inr (Or.inl hel), by omega, by omega, hert'⟩
      · have ha50 : a5 = 0 := by omega
        have ha6 : 1 ≤ a6 := by omega
        have hcons : (Nat.digits 10 y).reverse =
            6 :: (List.replicate 0 4 ++ List.replicate 0 5 ++ List.replicate (a6 - 1) 6 ++ List.replicate a7 7) := by
          rw [hrev, ha40, ha50]; have : a6 = (a6 - 1) + 1 := by omega
          simp only [List.replicate_zero, List.nil_append]
          conv_lhs => arg 1; rw [this, List.replicate_succ]
          simp only [List.cons_append, List.append_assoc]
        have hel : el = 6 := by have h := her.symm.trans hcons; injection h
        have hert' : ert = List.replicate 0 4 ++ List.replicate 0 5 ++
            List.replicate (a6 - 1) 6 ++ List.replicate a7 7 := by
          have h := her.symm.trans hcons; injection h
        exact ⟨0, 0, a6 - 1, Or.inr (Or.inr hel), by omega, by omega, hert'⟩
  obtain ⟨b4, b5, b6, hel_cases, hb_sum, hb45, hert⟩ := hert_decomp
  by_cases hov : L y < 2 * a7
  · set ov := 2 * a7 - L y
    have hzip : (et.zip ert).map (fun p => p.1 + p.2 - 9) =
        List.replicate b4 2 ++ List.replicate b5 3 ++ List.replicate b6 4 ++
        List.replicate ov 5 ++
        List.replicate a6 4 ++ List.replicate a5 3 ++ List.replicate a4 2 := by
      rw [het, hert]
      have hs1 : List.replicate (a7 - 1) 7 =
          List.replicate b4 7 ++ List.replicate b5 7 ++ List.replicate b6 7 ++ List.replicate ov 7 := by
        rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add]; congr 1; omega
      have hs2 : List.replicate a7 7 =
          List.replicate ov 7 ++ List.replicate a6 7 ++ List.replicate a5 7 ++ List.replicate a4 7 := by
        rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add]; congr 1; omega
      rw [hs1, hs2]; simp only [List.append_assoc]
      rw [List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp),
          List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp)]
      simp only [List.map_append, zip_replicate_replicate, map_sub9_replicate]
    rw [he0, hzip] at hperm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d hd
      have hd' := hperm.subset hd
      simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hd'
      rcases hd' with rfl | rfl | (((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩
      all_goals rcases hel_cases with rfl | rfl | rfl <;> omega
    · rw [hperm.count_eq]
      simp only [List.count_cons, List.count_append, List.count_replicate, beq_iff_eq]
      split_ifs <;> omega
    · rw [hperm.count_eq]
      rcases hel_cases with rfl | rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, List.count_replicate, beq_iff_eq]; split_ifs <;> omega)
    · rw [hperm.count_eq]
      rcases hel_cases with rfl | rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, List.count_replicate, beq_iff_eq]; simp [ov])
    · intro ha4_pos
      have hel4 : el = 4 := by
        have hrep : List.replicate a4 4 = 4 :: List.replicate (a4 - 1) 4 := by
          cases a4 with | zero => omega | succ n => rfl
        have h4rev : (Nat.digits 10 y).reverse =
            4 :: (List.replicate (a4 - 1) 4 ++ List.replicate a5 5 ++ List.replicate a6 6 ++ List.replicate a7 7) := by
          rw [hy_eq]; simp only [List.reverse_append, List.reverse_replicate]; rw [hrep]; simp only [List.cons_append, List.append_assoc]
        have h := her.symm.trans h4rev; injection h
      rw [hperm.count_eq, hel4]
      simp only [List.count_cons, List.count_append, List.count_replicate, beq_iff_eq]; simp
    · intro hle; omega
  · set mid6 := L y - 2 * a7
    set qL := a7 - 1 - b4 - b5
    set qR := a7 - a5 - a4
    have hzip : (et.zip ert).map (fun p => p.1 + p.2 - 9) =
        List.replicate b4 2 ++ List.replicate b5 3 ++ List.replicate qL 4 ++
        List.replicate mid6 3 ++
        List.replicate qR 4 ++ List.replicate a5 3 ++ List.replicate a4 2 := by
      rw [het, hert]
      have hs1 : List.replicate (a7 - 1) 7 =
          List.replicate b4 7 ++ List.replicate b5 7 ++ List.replicate qL 7 := by
        rw [← List.replicate_add, ← List.replicate_add]; congr 1; omega
      have hs2 : List.replicate a6 6 = List.replicate mid6 6 ++ List.replicate qR 6 := by
        rw [← List.replicate_add]; congr 1; omega
      have hs3 : List.replicate b6 6 = List.replicate qL 6 ++ List.replicate mid6 6 := by
        rw [← List.replicate_add]; congr 1; omega
      have hs4 : List.replicate a7 7 =
          List.replicate qR 7 ++ List.replicate a5 7 ++ List.replicate a4 7 := by
        rw [← List.replicate_add, ← List.replicate_add]; congr 1; omega
      rw [hs1, hs2, hs3, hs4]; simp only [List.append_assoc]
      rw [List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp),
          List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp)]
      simp only [List.map_append, zip_replicate_replicate, map_sub9_replicate]
    rw [he0, hzip] at hperm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d hd
      have hd' := hperm.subset hd
      simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hd'
      rcases hd' with rfl | rfl | (((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩
      all_goals rcases hel_cases with rfl | rfl | rfl <;> omega
    · rw [hperm.count_eq]
      simp only [List.count_cons, List.count_append, List.count_replicate, beq_iff_eq]
      split_ifs <;> omega
    · rw [hperm.count_eq]
      rcases hel_cases with rfl | rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, List.count_replicate, beq_iff_eq]; split_ifs <;> omega)
    · rw [hperm.count_eq]
      have h0 : 2 * a7 - L y = 0 := by omega
      rw [h0]
      rcases hel_cases with rfl | rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, List.count_replicate, beq_iff_eq]; simp)
    · intro ha4_pos
      have hel4 : el = 4 := by
        have hrep : List.replicate a4 4 = 4 :: List.replicate (a4 - 1) 4 := by
          cases a4 with | zero => omega | succ n => rfl
        have h4rev : (Nat.digits 10 y).reverse =
            4 :: (List.replicate (a4 - 1) 4 ++ List.replicate a5 5 ++ List.replicate a6 6 ++ List.replicate a7 7) := by
          rw [hy_eq]; simp only [List.reverse_append, List.reverse_replicate]; rw [hrep]; simp only [List.cons_append, List.append_assoc]
        have h := her.symm.trans h4rev; injection h
      rw [hperm.count_eq, hel4]
      simp only [List.count_cons, List.count_append, List.count_replicate, beq_iff_eq]; simp
    · intro _
      rw [hperm.count_eq]
      rcases hel_cases with rfl | rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, List.count_replicate, beq_iff_eq]; simp [mid6]; omega)

/-- Exact step lemma for balanced max_dig <= 5 with c5 > c1:
proves rats (rats x) stays in max_dig <= 5, has 1 <= c1' <= 2, and c5' = 4*(c5 - c1) - L x. -/
lemma max_eq5_gt_step {x : ℕ} (hx : RatsNormal x) (hL : 241 ≤ L x)
    (hbal : S x = 3 * L x + 1) (hle5 : ∀ d ∈ Nat.digits 10 x, d ≤ 5)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1) (hu : IsUniformAligned x)
    (hc5_gt : (Nat.digits 10 x).count 1 < (Nat.digits 10 x).count 5) :
    (∀ d ∈ Nat.digits 10 (rats (rats x)), d ≤ 5) ∧
    1 ≤ (Nat.digits 10 (rats (rats x))).count 1 ∧
    (Nat.digits 10 (rats (rats x))).count 1 ≤ 2 ∧
    (Nat.digits 10 (rats (rats x))).count 5 =
      4 * ((Nat.digits 10 x).count 5 - (Nat.digits 10 x).count 1) - L x ∧
    (1 ≤ (Nat.digits 10 x).count 1 ∧ L x < 4 * ((Nat.digits 10 x).count 5 - (Nat.digits 10 x).count 1) →
      (Nat.digits 10 (rats (rats x))).count 1 = 2) ∧
    (4 * ((Nat.digits 10 x).count 5 - (Nat.digits 10 x).count 1) ≤ L x →
      L x - 4 * ((Nat.digits 10 x).count 5 - (Nat.digits 10 x).count 1) ≤
        (Nat.digits 10 (rats (rats x))).count 3) := by
  set d := Nat.digits 10 x
  set c1 := d.count 1; set c2 := d.count 2; set c3 := d.count 3
  set c4 := d.count 4; set c5 := d.count 5
  have ⟨hLd, hSd⟩ := length_sum_of_le5 hx.2.1 hx.2.2 hle5
  change d.length = c1 + c2 + c3 + c4 + c5 at hLd
  change d.sum = c1 + 2 * c2 + 3 * c3 + 4 * c4 + 5 * c5 at hSd
  have hc2_eq : c2 = 2 * c5 + c4 - 2 * c1 - 1 := by
    have hbal' : d.sum = 3 * d.length + 1 := hbal; omega
  set rem2 := c5 - c1 - 1
  have hperm1 := (uniform_flat_perm hx hL1 hu.1).2
  change (Nat.digits 10 (rats x)).Perm ((d.zip d.reverse).map (fun p => p.1 + p.2)) at hperm1
  have hd : d = List.replicate c5 5 ++ List.replicate c4 4 ++ List.replicate c3 3 ++
      List.replicate c2 2 ++ List.replicate c1 1 :=
    digits_eq_replicate_le5 hx.2.1 hx.2.2 hle5
  have hy_norm := rats_normal_of_pos hx.1
  have hS2' : S (rats (rats x)) + 9 * L (rats x) = 2 * S (rats x) := by have := hu.2; omega
  have hSy : S (rats x) = 6 * L x + 2 := by have := hu.1; omega
  by_cases hrem : rem2 ≤ c3
  · set a7 := 2 * (c5 - c1)
    set a6 := 2 * c1 + 2 * c4 + (c3 - rem2)
    set a5 := 2 * rem2
    have hy_eq : Nat.digits 10 (rats x) =
        List.replicate a7 7 ++ List.replicate a6 6 ++ List.replicate a5 5 ++ List.replicate 0 4 := by
      apply eq_of_perm_rep7654 hy_norm.2.1
      apply hperm1.trans
      have hs5 : List.replicate c5 5 = List.replicate c1 5 ++ List.replicate (c5 - c1) 5 := by
        rw [← List.replicate_add]; congr 1; omega
      have hs3 : List.replicate c3 3 = List.replicate rem2 3 ++ List.replicate (c3 - rem2) 3 := by
        rw [← List.replicate_add]; congr 1; omega
      have hs3r : List.replicate c3 3 = List.replicate (c3 - rem2) 3 ++ List.replicate rem2 3 := by
        rw [← List.replicate_add]; congr 1; omega
      have hs2 : List.replicate c2 2 =
          List.replicate rem2 2 ++ List.replicate c4 2 ++ List.replicate (c5 - c1) 2 := by
        rw [← List.replicate_add, ← List.replicate_add]; congr 1; omega
      have hd' : d = List.replicate c1 5 ++ List.replicate (c5 - c1) 5 ++ List.replicate c4 4 ++
          List.replicate rem2 3 ++ List.replicate (c3 - rem2) 3 ++
          List.replicate rem2 2 ++ List.replicate c4 2 ++ List.replicate (c5 - c1) 2 ++
          List.replicate c1 1 := by
        rw [hd, hs5, hs3, hs2]; simp only [List.append_assoc]
      have hrev : d.reverse = List.replicate c1 1 ++ List.replicate (c5 - c1) 2 ++ List.replicate c4 2 ++
          List.replicate rem2 2 ++ List.replicate (c3 - rem2) 3 ++ List.replicate rem2 3 ++
          List.replicate c4 4 ++ List.replicate (c5 - c1) 5 ++ List.replicate c1 5 := by
        rw [hd']
        simp only [List.reverse_append, List.reverse_replicate, List.append_assoc]
      rw [hrev, hd']; simp only [List.append_assoc]
      rw [List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp),
          List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp),
          List.zip_append (by simp), List.zip_append (by simp)]
      simp only [List.map_append, zip_replicate_replicate, map_add_replicate]
      rw [List.perm_iff_count]; intro a
      simp only [List.count_append, List.count_replicate, beq_iff_eq]
      split_ifs <;> omega
    have hpos_rest : 1 ≤ a6 + a5 + 0 := by
      have hLy : L (rats x) = a7 + a6 + a5 + 0 := by unfold L; rw [hy_eq]; simp; omega
      have hSy' : S (rats x) = 7 * a7 + 6 * a6 + 5 * a5 := by
        unfold S; rw [hy_eq]; simp [List.sum_replicate]; omega
      omega
    have hres := y_eq_7654_step hy_norm (by omega) hS2' hy_eq (by omega) (by omega) hpos_rest
    rw [hL1] at hres
    have ha7_eq : 2 * a7 = 4 * (c5 - c1) := by omega
    rw [ha7_eq] at hres
    exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, fun ⟨hc1p, hlt⟩ => by
      change 1 ≤ c1 at hc1p; change L x < 4 * (c5 - c1) at hlt
      have hLx : L x = d.length := rfl; omega, hres.2.2.2.2.2⟩
  · set a7 := 2 * (c5 - c1)
    set a6 := 2 * c1 + 2 * c4
    set a5 := 2 * c3
    set a4 := rem2 - c3
    have hy_eq : Nat.digits 10 (rats x) =
        List.replicate a7 7 ++ List.replicate a6 6 ++ List.replicate a5 5 ++ List.replicate a4 4 := by
      apply eq_of_perm_rep7654 hy_norm.2.1
      apply hperm1.trans
      have hs5 : List.replicate c5 5 = List.replicate c1 5 ++ List.replicate (c5 - c1) 5 := by
        rw [← List.replicate_add]; congr 1; omega
      have hs2 : List.replicate c2 2 =
          List.replicate a4 2 ++ List.replicate c3 2 ++ List.replicate c4 2 ++ List.replicate (c5 - c1) 2 := by
        rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add]; congr 1; omega
      have hs2r : List.replicate c2 2 =
          List.replicate c3 2 ++ List.replicate a4 2 ++ List.replicate c4 2 ++ List.replicate (c5 - c1) 2 := by
        rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add]; congr 1; omega
      have hd' : d = List.replicate c1 5 ++ List.replicate (c5 - c1) 5 ++ List.replicate c4 4 ++
          List.replicate c3 3 ++ List.replicate a4 2 ++ List.replicate c3 2 ++
          List.replicate c4 2 ++ List.replicate (c5 - c1) 2 ++ List.replicate c1 1 := by
        rw [hd, hs5, hs2]; simp only [List.append_assoc]
      have hrev : d.reverse = List.replicate c1 1 ++ List.replicate (c5 - c1) 2 ++ List.replicate c4 2 ++
          List.replicate c3 2 ++ List.replicate a4 2 ++ List.replicate c3 3 ++
          List.replicate c4 4 ++ List.replicate (c5 - c1) 5 ++ List.replicate c1 5 := by
        rw [hd']
        simp only [List.reverse_append, List.reverse_replicate, List.append_assoc]
      rw [hrev, hd']; simp only [List.append_assoc]
      rw [List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp),
          List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp),
          List.zip_append (by simp), List.zip_append (by simp)]
      simp only [List.map_append, zip_replicate_replicate, map_add_replicate]
      rw [List.perm_iff_count]; intro a
      simp only [List.count_append, List.count_replicate, beq_iff_eq]
      split_ifs <;> omega
    have hpos_rest : 1 ≤ a6 + a5 + a4 := by omega
    have hres := y_eq_7654_step hy_norm (by omega) hS2' hy_eq (by omega) (by omega) hpos_rest
    rw [hL1] at hres
    have ha7_eq : 2 * a7 = 4 * (c5 - c1) := by omega
    rw [ha7_eq] at hres
    exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1,
      fun ⟨hc1p, hlt⟩ => hres.2.2.2.2.1 (by omega), hres.2.2.2.2.2⟩

/-- Exponential growth bound for D(0) >= 5, D(i+1) >= 4 * D(i), D(i) <= L0 + i + 2 (L0 >= 241):
forces r + 1 <= Nat.log 4 L0. -/
lemma exp4_ge5_bound {L0 r : ℕ} (hL : 241 ≤ L0)
    (D : ℕ → ℕ) (hD0 : 5 ≤ D 0)
    (hstep : ∀ i < r, 4 * D i ≤ D (i + 1))
    (hub : ∀ i ≤ r, D i ≤ L0 + i + 2) :
    r + 1 ≤ Nat.log 4 L0 := by
  have hpow : ∀ i ≤ r, 5 * 4 ^ i ≤ D i := by
    intro i hi
    induction i with
    | zero => simpa using hD0
    | succ i ih =>
      have h1 := ih (by omega)
      have h2 := hstep i (by omega)
      rw [pow_succ]; omega
  by_contra hgt
  push Not at hgt
  set q := Nat.log 4 L0
  have hqr : q ≤ r := by omega
  have hDq : 5 * 4 ^ q ≤ D q := hpow q hqr
  have hubq : D q ≤ L0 + q + 2 := hub q hqr
  have hlog : L0 < 4 ^ (q + 1) := Nat.lt_pow_succ_log_self (by norm_num) L0
  have hq_ge3 : 3 ≤ q := by
    have h64 : 4 ^ 3 ≤ L0 := by omega
    exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h64
  have hlin : ∀ n, 3 ≤ n → n + 2 < 4 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h3 : n = 2
      · subst h3; norm_num
      · have := ih (by omega); rw [pow_succ]; omega
  have hlin_q := hlin q hq_ge3
  rw [pow_succ] at hlog
  omega

/-- Complete H1 bound for max_dig <= 5 (zero sorry): k <= Nat.log 4 (L x) + 4. -/
lemma h1_from_max_le_5 {x k : ℕ}
    (hx : RatsNormal x) (hL : 241 ≤ L x) (hbal : S x = 3 * L x + 1)
    (hle5 : ∀ d ∈ Nat.digits 10 x, d ≤ 5)
    (hstep : ∀ i < k, AlignedPair ((rats^[2 * i]) x) ∧ IsUniformAligned ((rats^[2 * i]) x)) :
    k ≤ Nat.log 4 (L x) + 4 := by
  by_cases hc5_le : (Nat.digits 10 x).count 5 ≤ (Nat.digits 10 x).count 1
  · have := (h1_from_max_le5_le_c1 hx hL hbal hle5 hc5_le hstep).1
    omega
  · let Q : ℕ → Prop := fun i =>
      (Nat.digits 10 ((rats^[2 * i]) x)).count 1 < (Nat.digits 10 ((rats^[2 * i]) x)).count 5
    have hiter_bal := balanced_iter hbal hstep
    have hQ_bound : ∀ m ≤ k, (∀ i < m, Q i) →
        (∀ i ≤ m, ∀ d ∈ Nat.digits 10 ((rats^[2 * i]) x), d ≤ 5) ∧
        (∀ i, 1 ≤ i → i ≤ m →
          1 ≤ (Nat.digits 10 ((rats^[2 * i]) x)).count 1 ∧
          (Nat.digits 10 ((rats^[2 * i]) x)).count 1 ≤ 2) ∧
        m ≤ Nat.log 4 (L x) + 2 ∧
        (1 ≤ (Nat.digits 10 ((rats^[2 * m]) x)).count 5 → m ≤ Nat.log 4 (L x) + 1) := by
      intro m hm hQ
      have hle5_i : ∀ i ≤ m, ∀ d ∈ Nat.digits 10 ((rats^[2 * i]) x), d ≤ 5 := by
        intro i hi
        induction i with
        | zero => simpa using hle5
        | succ i ih =>
          rw [rats_iter_two_succ]
          have ⟨hp, hu⟩ := hstep i (by omega)
          have ⟨hLi, hbi⟩ := hiter_bal i (by omega)
          exact (max_eq5_gt_step (rats_normal_iter hx (2 * i)) (by omega) hbi
            (ih (by omega)) hp.2.1 hp.2.2.1 hu (hQ i (by omega))).1
      have hc1_i : ∀ i, 1 ≤ i → i ≤ m →
          1 ≤ (Nat.digits 10 ((rats^[2 * i]) x)).count 1 ∧
          (Nat.digits 10 ((rats^[2 * i]) x)).count 1 ≤ 2 := by
        intro i hi1 him
        have hpred : i = (i - 1) + 1 := by omega
        rw [hpred, rats_iter_two_succ]
        have ⟨hp, hu⟩ := hstep (i - 1) (by omega)
        have ⟨hLi, hbi⟩ := hiter_bal (i - 1) (by omega)
        have hres := max_eq5_gt_step (rats_normal_iter hx (2 * (i - 1))) (by omega) hbi
          (hle5_i (i - 1) (by omega)) hp.2.1 hp.2.2.1 hu (hQ (i - 1) (by omega))
        exact ⟨hres.2.1, hres.2.2.1⟩
      have hstep_D : ∀ i, 1 ≤ i → i < m →
          1 ≤ (Nat.digits 10 ((rats^[2 * (i + 1)]) x)).count 5 →
          5 ≤ L ((rats^[2 * (i + 1)]) x) - 3 * (Nat.digits 10 ((rats^[2 * (i + 1)]) x)).count 5 ∧
          4 * (L ((rats^[2 * i]) x) - 3 * (Nat.digits 10 ((rats^[2 * i]) x)).count 5) ≤
            L ((rats^[2 * (i + 1)]) x) - 3 * (Nat.digits 10 ((rats^[2 * (i + 1)]) x)).count 5 := by
        intro i hi1 him hc5_pos
        have ⟨hp, hu⟩ := hstep i (by omega)
        have ⟨hLi, hbi⟩ := hiter_bal i (by omega)
        have ⟨hL1, _⟩ := hiter_bal (i + 1) (by omega)
        have hres := max_eq5_gt_step (rats_normal_iter hx (2 * i)) (by omega) hbi
          (hle5_i i (by omega)) hp.2.1 hp.2.2.1 hu (hQ i him)
        have hc5_next := hres.2.2.2.1
        rw [← rats_iter_two_succ] at hc5_next
        have ⟨hc1_lo, _⟩ := hc1_i i hi1 (by omega)
        have ⟨hL_eq, hS_eq⟩ := length_sum_of_le5 (rats_normal_iter hx (2 * i)).2.1
          (rats_normal_iter hx (2 * i)).2.2 (hle5_i i (by omega))
        change L ((rats^[2 * i]) x) = _ at hL_eq
        change S ((rats^[2 * i]) x) = _ at hS_eq
        have hQi : (Nat.digits 10 ((rats^[2 * i]) x)).count 1 <
            (Nat.digits 10 ((rats^[2 * i]) x)).count 5 := hQ i him
        have hlb : 3 * (Nat.digits 10 ((rats^[2 * i]) x)).count 5 ≤
            L ((rats^[2 * i]) x) + (Nat.digits 10 ((rats^[2 * i]) x)).count 1 + 1 := by omega
        omega
      let D : ℕ → ℕ := fun j =>
        L ((rats^[2 * (j + 2)]) x) - 3 * (Nat.digits 10 ((rats^[2 * (j + 2)]) x)).count 5
      have hlog3 : 3 ≤ Nat.log 4 (L x) := by
        have h64 : 4 ^ 3 ≤ L x := by omega
        exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h64
      refine ⟨hle5_i, hc1_i, ?_, ?_⟩
      · by_cases hm3 : m ≤ 3
        · omega
        · have hc5_lt : ∀ i, i + 1 < m → 1 ≤ (Nat.digits 10 ((rats^[2 * (i + 1)]) x)).count 5 := by
            intro i hi
            have hq := hQ (i + 1) hi; change _ < _ at hq; omega
          have hr := exp4_ge5_bound (r := m - 3) hL D
            (hstep_D 1 le_rfl (by omega) (hc5_lt 1 (by omega))).1
            (fun j hj => (hstep_D (j + 2) (by omega) (by omega) (hc5_lt (j + 2) (by omega))).2)
            (fun j hj => by have ⟨hLj, _⟩ := hiter_bal (j + 2) (by omega); simp only [D]; omega)
          omega
      · intro hc5m_pos
        by_cases hm2 : m ≤ 2
        · omega
        · have hc5_le : ∀ i, i + 1 ≤ m → 1 ≤ (Nat.digits 10 ((rats^[2 * (i + 1)]) x)).count 5 := by
            intro i hi
            by_cases heq : i + 1 = m
            · rw [heq]; exact hc5m_pos
            · have hq := hQ (i + 1) (by omega); change _ < _ at hq; omega
          have hr := exp4_ge5_bound (r := m - 2) hL D
            (hstep_D 1 le_rfl (by omega) (hc5_le 1 (by omega))).1
            (fun j hj => (hstep_D (j + 2) (by omega) (by omega) (hc5_le (j + 2) (by omega))).2)
            (fun j hj => by have ⟨hLj, _⟩ := hiter_bal (j + 2) (by omega); simp only [D]; omega)
          omega
    by_cases hall : ∀ i < k, Q i
    · have ⟨_, _, hk_le, _⟩ := hQ_bound k le_rfl hall
      omega
    · push Not at hall
      classical
      let m := Nat.find hall
      have hm_spec : m < k ∧ ¬ Q m := Nat.find_spec hall
      have hm_lt : m < k := hm_spec.1
      have hnotQm : ¬ Q m := hm_spec.2
      have hQ_lt : ∀ i < m, Q i := by
        intro i hi; by_contra hni; exact Nat.find_min hall hi ⟨by omega, hni⟩
      have ⟨hle5_m, hc1_m, hm_le2, hm_le1⟩ := hQ_bound m (le_of_lt hm_lt) hQ_lt
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0] at hnotQm
        exact hnotQm (by simp only [Q, Nat.mul_zero, Function.iterate_zero_apply]; omega)
      have ⟨hc1_lo, hc1_hi⟩ := hc1_m m hm_pos le_rfl
      set xm := (rats^[2 * m]) x
      have hxm_norm : RatsNormal xm := rats_normal_iter hx (2 * m)
      have hxm_le5 : ∀ d ∈ Nat.digits 10 xm, d ≤ 5 := hle5_m m le_rfl
      have ⟨hxm_L, hxm_bal⟩ := hiter_bal m (le_of_lt hm_lt)
      change L xm = L x + m at hxm_L
      change S xm = 3 * L xm + 1 at hxm_bal
      have hc5m_le : (Nat.digits 10 xm).count 5 ≤ (Nat.digits 10 xm).count 1 := by
        change ¬ ((Nat.digits 10 xm).count 1 < (Nat.digits 10 xm).count 5) at hnotQm; omega
      have hstep_m : ∀ j < k - m, AlignedPair ((rats^[2 * j]) xm) ∧ IsUniformAligned ((rats^[2 * j]) xm) := by
        intro j hj
        have hadd : (rats^[2 * j]) xm = (rats^[2 * (m + j)]) x := by
          simp only [xm]; rw [← Function.iterate_add_apply]; congr 1; omega
        rw [hadd]; exact hstep (m + j) (by omega)
      by_cases hc5m_zero : (Nat.digits 10 xm).count 5 = 0
      · have hxm_le4 : ∀ d ∈ Nat.digits 10 xm, d ≤ 4 := by
          intro d hd
          have hd5 := hxm_le5 d hd
          by_contra hgt4
          have hd_eq5 : d = 5 := by omega
          subst hd_eq5
          have hpos5 : 0 < (Nat.digits 10 xm).count 5 := List.count_pos_iff.mpr hd
          omega
        have hk_rem : k - m ≤ 2 :=
          (max_le_4_c1_le_2_bound hxm_norm (by omega) hxm_bal hxm_le4 hc1_hi hstep_m).2 hc1_lo
        omega
      · have hm_tight1 : m ≤ Nat.log 4 (L x) + 1 := hm_le1 (by omega)
        have hk_rem : k - m ≤ 3 :=
          (h1_from_max_le5_le_c1 hxm_norm (by omega) hxm_bal hxm_le5 hc5m_le hstep_m).2 hc1_hi
        omega

/-- Structural lemma for max_dig >= 6: no RATS-normal number with a uniform 0-carry
flat step can contain digit 9 (since 9 + d >= 10 for any positive digit d). -/
lemma no_nine_of_uniform_flat {x : ℕ} (hx : RatsNormal x)
    (hL1 : L (rats x) = L x) (hS1 : S (rats x) = 2 * S x) :
    ∀ d ∈ Nat.digits 10 x, d ≤ 8 := by
  have hlt := (uniform_flat_perm hx hL1 hS1).1
  intro d hd
  have hlen : (Nat.digits 10 x).length = (Nat.digits 10 x).reverse.length := by simp
  obtain ⟨i, hi, hdi⟩ := List.mem_iff_getElem.mp hd
  have hmem : ((Nat.digits 10 x)[i], (Nat.digits 10 x).reverse[i]'(by omega)) ∈
      (Nat.digits 10 x).zip (Nat.digits 10 x).reverse := by
    rw [List.mem_iff_getElem]
    refine ⟨i, by simp [hi], by simp⟩
  have hsum_lt := hlt _ hmem
  have hpos_r : 0 < (Nat.digits 10 x).reverse[i]'(by omega) := by
    apply hx.2.2
    exact List.mem_reverse.mp (List.getElem_mem _)
  omega

/-- If a descending list of positive digits satisfies 2 * count 1 <= length,
then every mirrored pair sums to at least 3 (so 2 ∉ rats x in a 0-carry step). -/
lemma pair_sum_ge_three_of_two_c1_le_L {d : List ℕ}
    (hsort : d.Pairwise (· ≥ ·)) (hpos : ∀ a ∈ d, 0 < a)
    (hc1 : 2 * d.count 1 ≤ d.length) :
    ∀ p ∈ d.zip d.reverse, 3 ≤ p.1 + p.2 := by
  intro p hp
  rw [List.mem_iff_getElem] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  have hi_len : i < d.length := by simp at hi; exact hi
  simp only [List.getElem_zip, List.getElem_reverse]
  have hpa : 0 < d[i] := hpos _ (List.getElem_mem hi_len)
  have hpb : 0 < d[d.length - 1 - i]'(by omega) := hpos _ (List.getElem_mem _)
  by_contra hlt
  have ha1 : d[i] = 1 := by omega
  have hb1 : d[d.length - 1 - i]'(by omega) = 1 := by omega
  -- In a descending list of positive digits, d[k] = 1 implies all elements at index >= k equal 1,
  -- hence d.count 1 >= d.length - k!
  have hcount_ge : ∀ k (hk : k < d.length), d[k] = 1 → d.length - k ≤ d.count 1 := by
    intro k hk hdk
    have hdrop : ∀ a ∈ d.drop k, a = 1 := by
      intro a ha
      rw [List.mem_iff_getElem] at ha
      obtain ⟨t, ht, rfl⟩ := ha
      rw [List.getElem_drop]
      have hkt : k + t < d.length := by simp at ht; omega
      have hpos_kt : 0 < d[k + t] := hpos _ (List.getElem_mem hkt)
      by_cases ht0 : t = 0
      · subst ht0; simpa using hdk
      · have hle : d[k] ≥ d[k + t] :=
          List.pairwise_iff_getElem.mp hsort k (k + t) hk hkt (by omega)
        omega
    have hsub : (d.drop k).count 1 ≤ d.count 1 := (List.drop_sublist k d).count_le 1
    have hall : (d.drop k).count 1 = (d.drop k).length := by
      rw [List.count_eq_length]
      intro a ha; simp [hdrop a ha]
    rw [hall, List.length_drop] at hsub
    exact hsub
  have h1 := hcount_ge i hi_len ha1
  have h2 := hcount_ge (d.length - 1 - i) (by omega) hb1
  omega

/-- Generic mirrored-pair lower bound on a descending list y:
if y[u] >= A, y[v] >= B with u + v = y.length - 1, and every element of y is >= m,
then every pair (et[i], ert[i]) in y.tail.zip y.reverse.tail has sum >= min (A + m) (2 * B). -/
lemma mirrored_sum_ge_of_witness {y : List ℕ} (hsort : y.Pairwise (· ≥ ·))
    {m A B u v : ℕ} (hm : ∀ a ∈ y, m ≤ a)
    (hu : u < y.length) (hv : v < y.length) (huv : u + v = y.length - 1)
    (hA : A ≤ y[u]) (hB : B ≤ y[v]) :
    ∀ p ∈ y.tail.zip y.reverse.tail, min (A + m) (2 * B) ≤ p.1 + p.2 := by
  intro p hp
  rw [List.mem_iff_getElem] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  have hi_len : i < y.length - 1 := by simp at hi; omega
  have h1 : y.tail[i]'(by simp; omega) = y[i + 1]'(by omega) := by simp
  have h2 : y.reverse.tail[i]'(by simp; omega) = y[y.length - 2 - i]'(by omega) := by
    rw [List.getElem_tail, List.getElem_reverse]
    congr 1; omega
  simp only [List.getElem_zip, h1, h2]
  have hle_of_idx : ∀ a b (ha : a < y.length) (hb : b < y.length), a ≤ b → y[b] ≤ y[a] := by
    intro a b ha hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsort a b ha hb hlt
  have hma : m ≤ y[i + 1]'(by omega) := hm _ (List.getElem_mem _)
  have hmb : m ≤ y[y.length - 2 - i]'(by omega) := hm _ (List.getElem_mem _)
  by_cases hc1 : i + 1 ≤ u
  · have := hle_of_idx (i + 1) u (by omega) hu hc1
    omega
  · by_cases hc2 : y.length - 2 - i ≤ u
    · have := hle_of_idx (y.length - 2 - i) u (by omega) hu hc2
      omega
    · have hv1 : i + 1 ≤ v := by omega
      have hv2 : y.length - 2 - i ≤ v := by omega
      have := hle_of_idx (i + 1) v (by omega) hv hv1
      have := hle_of_idx (y.length - 2 - i) v (by omega) hv hv2
      omega

/-- Key max_dig >= 6 obstruction (1): if y is RATS-normal with all digits >= 2, S y = 6 * L y + 2,
L y >= 3, and 8 ∈ rats y (under a uniform full-carry gain step), then c1(rats y) <= 2. -/
lemma eight_next_implies_c1_le_2 {y : ℕ} (hy : RatsNormal y) (hL : 3 ≤ L y)
    (hSy : S y = 6 * L y + 2) (hge2 : ∀ d ∈ Nat.digits 10 y, 2 ≤ d)
    (hL2 : L (rats y) = L y + 1) (hS2 : S (rats y) + 9 * L y = 2 * S y)
    (h8 : 8 ∈ Nat.digits 10 (rats y)) :
    (Nat.digits 10 (rats y)).count 1 ≤ 2 := by
  obtain ⟨e0, et, el, ert, he, her, h11, h10, hperm⟩ := uniform_gain_perm hy hL2 hS2
  have h8' := hperm.subset h8
  simp only [List.mem_cons, List.mem_map] at h8'
  have hne_end : e0 + el - 10 ≠ 8 := by
    intro h18
    have he0_lt : e0 < 10 := Nat.digits_lt_base (by norm_num) (by rw [he]; simp)
    have hel_lt : el < 10 := Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp (by rw [her]; simp))
    have hel_eq9 : el = 9 := by omega
    have hall9 : ∀ d ∈ Nat.digits 10 y, 9 ≤ d := by
      intro d hd
      have hrev_sort : (Nat.digits 10 y).reverse.Pairwise (· ≤ ·) :=
        List.pairwise_reverse.mpr (by simpa [ge_iff_le] using hy.2.1)
      rw [her] at hrev_sort
      have hd' : d ∈ el :: ert := by rw [← her]; exact List.mem_reverse.mpr hd
      rcases List.mem_cons.mp hd' with rfl | hmem
      · omega
      · have := (List.pairwise_cons.mp hrev_sort).1 d hmem; omega
    have hsum_ge : 9 * L y ≤ S y := by
      have h1 : ∀ l : List ℕ, (∀ d ∈ l, 9 ≤ d) → 9 * l.length ≤ l.sum := by
        intro l hl; induction l with
        | nil => simp
        | cons a t ih =>
          have ha := hl a (by simp)
          have ht := ih (fun x hx => hl x (by simp [hx]))
          simp; omega
      exact h1 (Nat.digits 10 y) hall9
    omega
  have hex : ∃ p ∈ et.zip ert, p.1 + p.2 - 9 = 8 := by
    rcases h8' with h | h | ⟨p, hp, hpeq⟩
    · omega
    · exact absurd h.symm hne_end
    · exact ⟨p, hp, hpeq⟩
  obtain ⟨p, hp, hpeq⟩ := hex
  have het_eq : et = (Nat.digits 10 y).tail := by rw [he]; rfl
  have hert_eq : ert = (Nat.digits 10 y).reverse.tail := by rw [her]; rfl
  rw [het_eq, hert_eq] at hp
  rw [List.mem_iff_getElem] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  have hj_len : j < (Nat.digits 10 y).length - 1 := by simp at hj; omega
  have h1 : (Nat.digits 10 y).tail[j]'(by simp; omega) = (Nat.digits 10 y)[j + 1]'(by omega) := by simp
  have h2 : (Nat.digits 10 y).reverse.tail[j]'(by simp; omega) =
      (Nat.digits 10 y)[(Nat.digits 10 y).length - 2 - j]'(by omega) := by
    rw [List.getElem_tail, List.getElem_reverse]; congr 1; omega
  simp only [List.getElem_zip, h1, h2] at hpeq
  have ha_lt : (Nat.digits 10 y)[j + 1]'(by omega) < 10 :=
    Nat.digits_lt_base (by norm_num) (List.getElem_mem _)
  have hb_lt : (Nat.digits 10 y)[(Nat.digits 10 y).length - 2 - j]'(by omega) < 10 :=
    Nat.digits_lt_base (by norm_num) (List.getElem_mem _)
  have hall11 : ∀ q ∈ et.zip ert, 11 ≤ q.1 + q.2 := by
    rw [het_eq, hert_eq]
    by_cases h9a : (Nat.digits 10 y)[j + 1]'(by omega) = 9
    · have := mirrored_sum_ge_of_witness hy.2.1 hge2 (A := 9) (B := 8) (u := j + 1)
        (v := (Nat.digits 10 y).length - 2 - j) (by omega) (by omega) (by omega) (by omega) (by omega)
      intro q hq; have := this q hq; omega
    · have := mirrored_sum_ge_of_witness hy.2.1 hge2 (A := 9) (B := 8) (u := (Nat.digits 10 y).length - 2 - j)
        (v := j + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      intro q hq; have := this q hq; omega
  rw [hperm.count_eq]
  have hmap0 : ((et.zip ert).map (fun p => p.1 + p.2 - 9)).count 1 = 0 := by
    rw [List.count_eq_zero]
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨q, hq, hq1⟩ := hmem
    have := hall11 q hq
    omega
  simp only [List.count_cons, hmap0]
  split_ifs <;> omega

/-- Key max_dig >= 6 obstruction (2): if y is RATS-normal with all digits >= 3 (which holds
whenever 2 * c1(x) <= L x), S y = 6 * L y + 2, L y >= 3, and max_dig(rats y) >= 6,
then c1(rats y) <= 2. -/
lemma ge6_next_implies_c1_le_2_of_no_2 {y : ℕ} (hy : RatsNormal y) (hL : 3 ≤ L y)
    (hSy : S y = 6 * L y + 2) (hge3 : ∀ d ∈ Nat.digits 10 y, 3 ≤ d)
    (hL2 : L (rats y) = L y + 1) (hS2 : S (rats y) + 9 * L y = 2 * S y)
    (hge6 : ∃ d ∈ Nat.digits 10 (rats y), 6 ≤ d) :
    (Nat.digits 10 (rats y)).count 1 ≤ 2 := by
  obtain ⟨e0, et, el, ert, he, her, h11, h10, hperm⟩ := uniform_gain_perm hy hL2 hS2
  obtain ⟨d0, hd0, hd0_ge6⟩ := hge6
  have hd0' := hperm.subset hd0
  simp only [List.mem_cons, List.mem_map] at hd0'
  have hlt_end : e0 + el - 10 < 6 := by
    by_contra hge
    have he0_lt : e0 < 10 := Nat.digits_lt_base (by norm_num) (by rw [he]; simp)
    have hel_ge7 : 7 ≤ el := by omega
    have hall7 : ∀ d ∈ Nat.digits 10 y, 7 ≤ d := by
      intro d hd
      have hrev_sort : (Nat.digits 10 y).reverse.Pairwise (· ≤ ·) :=
        List.pairwise_reverse.mpr (by simpa [ge_iff_le] using hy.2.1)
      rw [her] at hrev_sort
      have hd' : d ∈ el :: ert := by rw [← her]; exact List.mem_reverse.mpr hd
      rcases List.mem_cons.mp hd' with rfl | hmem
      · omega
      · have := (List.pairwise_cons.mp hrev_sort).1 d hmem; omega
    have hsum_ge : 7 * L y ≤ S y := by
      have h1 : ∀ l : List ℕ, (∀ d ∈ l, 7 ≤ d) → 7 * l.length ≤ l.sum := by
        intro l hl; induction l with
        | nil => simp
        | cons a t ih =>
          have ha := hl a (by simp)
          have ht := ih (fun x hx => hl x (by simp [hx]))
          simp; omega
      exact h1 (Nat.digits 10 y) hall7
    omega
  have hex : ∃ p ∈ et.zip ert, 15 ≤ p.1 + p.2 := by
    rcases hd0' with rfl | rfl | ⟨p, hp, hpeq⟩
    · omega
    · omega
    · exact ⟨p, hp, by omega⟩
  obtain ⟨p, hp, hpeq⟩ := hex
  have het_eq : et = (Nat.digits 10 y).tail := by rw [he]; rfl
  have hert_eq : ert = (Nat.digits 10 y).reverse.tail := by rw [her]; rfl
  rw [het_eq, hert_eq] at hp
  rw [List.mem_iff_getElem] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  have hj_len : j < (Nat.digits 10 y).length - 1 := by simp at hj; omega
  have h1 : (Nat.digits 10 y).tail[j]'(by simp; omega) = (Nat.digits 10 y)[j + 1]'(by omega) := by simp
  have h2 : (Nat.digits 10 y).reverse.tail[j]'(by simp; omega) =
      (Nat.digits 10 y)[(Nat.digits 10 y).length - 2 - j]'(by omega) := by
    rw [List.getElem_tail, List.getElem_reverse]; congr 1; omega
  simp only [List.getElem_zip, h1, h2] at hpeq
  have ha_lt : (Nat.digits 10 y)[j + 1]'(by omega) < 10 :=
    Nat.digits_lt_base (by norm_num) (List.getElem_mem _)
  have hb_lt : (Nat.digits 10 y)[(Nat.digits 10 y).length - 2 - j]'(by omega) < 10 :=
    Nat.digits_lt_base (by norm_num) (List.getElem_mem _)
  have hall11 : ∀ q ∈ et.zip ert, 11 ≤ q.1 + q.2 := by
    rw [het_eq, hert_eq]
    by_cases h9a : 9 ≤ (Nat.digits 10 y)[j + 1]'(by omega)
    · have := mirrored_sum_ge_of_witness hy.2.1 hge3 (A := 9) (B := 6) (u := j + 1)
        (v := (Nat.digits 10 y).length - 2 - j) (by omega) (by omega) (by omega) h9a (by omega)
      intro q hq; have := this q hq; omega
    · by_cases h9b : 9 ≤ (Nat.digits 10 y)[(Nat.digits 10 y).length - 2 - j]'(by omega)
      · have := mirrored_sum_ge_of_witness hy.2.1 hge3 (A := 9) (B := 6)
          (u := (Nat.digits 10 y).length - 2 - j) (v := j + 1) (by omega) (by omega) (by omega) h9b (by omega)
        intro q hq; have := this q hq; omega
      · by_cases h8a : 8 ≤ (Nat.digits 10 y)[j + 1]'(by omega)
        · have := mirrored_sum_ge_of_witness hy.2.1 hge3 (A := 8) (B := 7) (u := j + 1)
            (v := (Nat.digits 10 y).length - 2 - j) (by omega) (by omega) (by omega) h8a (by omega)
          intro q hq; have := this q hq; omega
        · have := mirrored_sum_ge_of_witness hy.2.1 hge3 (A := 8) (B := 7)
            (u := (Nat.digits 10 y).length - 2 - j) (v := j + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          intro q hq; have := this q hq; omega
  rw [hperm.count_eq]
  have hmap0 : ((et.zip ert).map (fun p => p.1 + p.2 - 9)).count 1 = 0 := by
    rw [List.count_eq_zero]
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨q, hq, hq1⟩ := hmem
    have := hall11 q hq
    omega
  simp only [List.count_cons, hmap0]
  split_ifs <;> omega

/-- Shifted exponential growth bound: for L0 >= 241 and r <= 4,
4 ^ m <= 3 * (L0 + r + m) - 2 forces m <= Nat.log 4 L0 + 1. -/
lemma exp4_shifted_bound {L0 r m : ℕ} (hL : 241 ≤ L0) (hr : r ≤ 4)
    (hpow : 4 ^ m ≤ 3 * (L0 + r + m) - 2) :
    m ≤ Nat.log 4 L0 + 1 := by
  by_contra hgt; push Not at hgt
  set q := Nat.log 4 L0
  have hq_ge3 : 3 ≤ q :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega : 4 ^ 3 ≤ L0)
  have hlog : L0 < 4 ^ (q + 1) := Nat.lt_pow_succ_log_self (by norm_num) L0
  have hstrict : ∀ n, q + 2 ≤ n → 3 * (L0 + 4 + n) - 2 < 4 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hbase : n = q + 1
      · subst hbase
        have h1 : 4 ^ (q + 2) = 4 * 4 ^ (q + 1) := by rw [pow_succ]; ring
        have hlin : ∀ t, 3 ≤ t → 3 * t + 20 < 4 ^ (t + 1) := by
          intro t ht
          induction t with
          | zero => omega
          | succ t iht =>
            by_cases h3 : t = 2
            · subst h3; norm_num
            · have := iht (by omega); rw [pow_succ]; omega
        have hq4 : 3 * q + 20 < 4 ^ (q + 1) := hlin q hq_ge3
        omega
      · have ih' := ih (by omega)
        have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [pow_succ]; ring
        omega
  have := hstrict m (by omega)
  omega

/-- Shifted ge5 exponential growth bound: for L0 >= 241 and r <= 4,
5 * 4 ^ m <= L0 + r + m + 30 forces m + 1 <= Nat.log 4 L0. -/
lemma exp4_ge5_shifted_bound {L0 r m : ℕ} (hL : 241 ≤ L0) (hr : r ≤ 4)
    (hpow : 5 * 4 ^ m ≤ L0 + r + m + 30) :
    m + 1 ≤ Nat.log 4 L0 := by
  by_contra hgt; push Not at hgt
  set q := Nat.log 4 L0
  have hq_ge3 : 3 ≤ q :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega : 4 ^ 3 ≤ L0)
  have hlog : L0 < 4 ^ (q + 1) := Nat.lt_pow_succ_log_self (by norm_num) L0
  have hstrict : ∀ n, q ≤ n → L0 + 4 + n + 30 < 5 * 4 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hbase : n + 1 = q
      · rw [hbase]
        have hlin : ∀ t, 3 ≤ t → t + 34 < 4 ^ t := by
          intro t ht
          induction t with
          | zero => omega
          | succ t iht =>
            by_cases h3 : t = 2
            · subst h3; norm_num
            · have := iht (by omega); rw [pow_succ]; omega
        have hlin_q := hlin q hq_ge3
        rw [pow_succ] at hlog
        omega
      · have ih' := ih (by omega)
        rw [pow_succ]
        omega
  have := hstrict m (by omega)
  omega

/-- Shifted ge17 exponential growth bound: for L0 >= 241, r <= 4, 1 <= m,
17 * 4 ^ (m - 1) <= L0 + r + m + 8 forces m + 1 <= Nat.log 4 L0. -/
lemma exp4_ge17_shifted_bound {L0 r m : ℕ} (hL : 241 ≤ L0) (hr : r ≤ 4) (hm : 1 ≤ m)
    (hpow : 17 * 4 ^ (m - 1) ≤ L0 + r + m + 8) :
    m + 1 ≤ Nat.log 4 L0 := by
  by_contra hgt; push Not at hgt
  set q := Nat.log 4 L0
  have hq_ge3 : 3 ≤ q :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega : 4 ^ 3 ≤ L0)
  have hlog : L0 < 4 ^ (q + 1) := Nat.lt_pow_succ_log_self (by norm_num) L0
  have hstrict : ∀ n, q ≤ n → L0 + 4 + n + 8 < 17 * 4 ^ (n - 1) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hbase : n + 1 = q
      · rw [hbase]
        have hlin : ∀ t, 3 ≤ t → 16 * (t + 12) < 4 ^ (t + 1) := by
          intro t ht
          induction t with
          | zero => omega
          | succ t iht =>
            by_cases h3 : t = 2
            · subst h3; norm_num
            · have := iht (by omega); rw [pow_succ]; omega
        have hlin_q := hlin q hq_ge3
        have hpow_eq : 4 ^ (q + 1) = 16 * 4 ^ (q - 1) := by
          have : q + 1 = (q - 1) + 2 := by omega
          rw [this, pow_add]; ring
        omega
      · have ih' := ih (by omega)
        have hstep : 4 ^ n = 4 * 4 ^ (n - 1) := by
          have : n = (n - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        simp only [Nat.add_sub_cancel]
        omega
  have := hstrict m (by omega)
  omega

/-- Every uniform full-carry gain step produces at least one digit 1 and a pair of
consecutive positive digits a, a + 1 (namely e0 + el - 10 and el + e0 - 9). -/
lemma rats_gain_has_one_and_consec {y : ℕ} (hy : RatsNormal y) (hL : 2 ≤ L y)
    (hL2 : L (rats y) = L y + 1) (hS2 : S (rats y) + 9 * L y = 2 * S y) :
    1 ≤ (Nat.digits 10 (rats y)).count 1 ∧
    ∃ a, 1 ≤ a ∧ a ∈ Nat.digits 10 (rats y) ∧ a + 1 ∈ Nat.digits 10 (rats y) ∧
      (a = 1 → 2 ≤ (Nat.digits 10 (rats y)).count 1) := by
  obtain ⟨e0, et, el, ert, he, her, h11, h10, hperm⟩ := uniform_gain_perm hy hL2 hS2
  have hnorm : RatsNormal (rats y) := rats_normal_of_pos hy.1
  have h1_mem : 1 ∈ Nat.digits 10 (rats y) := hperm.symm.subset (by simp)
  have ha_mem : e0 + el - 10 ∈ Nat.digits 10 (rats y) := hperm.symm.subset (by simp)
  have ha_pos : 1 ≤ e0 + el - 10 := hnorm.2.2 _ ha_mem
  have hLy : 2 ≤ (Nat.digits 10 y).length := hL
  have het_len : et.length = (Nat.digits 10 y).length - 1 := by
    have : (Nat.digits 10 y).length = et.length + 1 := by rw [he]; simp
    omega
  have hert_len : ert.length = (Nat.digits 10 y).length - 1 := by
    have : (Nat.digits 10 y).reverse.length = ert.length + 1 := by rw [her]; simp
    rw [List.length_reverse] at this; omega
  set n := (Nat.digits 10 y).length
  have het_last : et[n - 2]'(by omega) = el := by
    have h1 : (Nat.digits 10 y)[n - 1]'(by omega) = et[n - 2]'(by omega) := by
      have : n - 1 = (n - 2) + 1 := by omega
      simp only [this, he, List.getElem_cons_succ]
    have h2 : (Nat.digits 10 y).reverse[0]'(by simp; omega) = el := by
      simp [her]
    rw [List.getElem_reverse] at h2
    have hidx : (Nat.digits 10 y).length - 1 - 0 = n - 1 := by omega
    simp only [hidx] at h2
    rw [← h1, h2]
  have hert_last : ert[n - 2]'(by omega) = e0 := by
    have h1 : (Nat.digits 10 y).reverse[n - 1]'(by simp; omega) = ert[n - 2]'(by omega) := by
      have : n - 1 = (n - 2) + 1 := by omega
      simp only [this, her, List.getElem_cons_succ]
    have h2 : (Nat.digits 10 y)[0]'(by omega) = e0 := by simp [he]
    rw [List.getElem_reverse] at h1
    have hidx : (Nat.digits 10 y).length - 1 - (n - 1) = 0 := by omega
    simp only [hidx] at h1
    rw [← h1, h2]
  have hpair_mem : (el, e0) ∈ et.zip ert := by
    rw [List.mem_iff_getElem]
    refine ⟨n - 2, by simp [het_len, hert_len]; omega, ?_⟩
    simp [List.getElem_zip, het_last, hert_last]
  have ha1_mem : (e0 + el - 10) + 1 ∈ Nat.digits 10 (rats y) := by
    apply hperm.symm.subset
    simp only [List.mem_cons, List.mem_map]
    right; right
    refine ⟨(el, e0), hpair_mem, by omega⟩
  have ha_eq1 : e0 + el - 10 = 1 → 2 ≤ (Nat.digits 10 (rats y)).count 1 := by
    intro h1eq
    rw [hperm.count_eq, h1eq]
    simp [List.count_cons]
  exact ⟨List.count_pos_iff.mpr h1_mem, e0 + el - 10, ha_pos, ha_mem, ha1_mem, ha_eq1⟩

/-- Corollary: if rats y has max digit <= 4 under a uniform gain step, then c2 + c3 >= 1. -/
lemma rats_gain_c2_add_c3_pos_of_le4 {y : ℕ} (hy : RatsNormal y) (hL : 2 ≤ L y)
    (hL2 : L (rats y) = L y + 1) (hS2 : S (rats y) + 9 * L y = 2 * S y)
    (hle4 : ∀ d ∈ Nat.digits 10 (rats y), d ≤ 4) :
    1 ≤ (Nat.digits 10 (rats y)).count 2 + (Nat.digits 10 (rats y)).count 3 := by
  obtain ⟨_, a, ha_pos, ha_mem, ha1_mem, _⟩ := rats_gain_has_one_and_consec hy hL hL2 hS2
  have ha1_le4 := hle4 _ ha1_mem
  by_cases ha1 : a = 1
  · subst ha1
    have : 0 < (Nat.digits 10 (rats y)).count 2 := List.count_pos_iff.mpr ha1_mem
    omega
  · by_cases ha2 : a = 2
    · subst ha2
      have : 0 < (Nat.digits 10 (rats y)).count 2 := List.count_pos_iff.mpr ha_mem
      omega
    · have ha3 : a = 3 := by omega
      subst ha3
      have : 0 < (Nat.digits 10 (rats y)).count 3 := List.count_pos_iff.mpr ha_mem
      omega

/-- If a RATS-normal x with a uniform aligned step satisfies 2 * c1(x) > L x, then 8 ∈ x. -/
lemma two_c1_gt_L_implies_eight_mem {x : ℕ} (hx : RatsNormal x) (hL : 3 ≤ L x)
    (hL1 : L (rats x) = L x) (hL2 : L (rats (rats x)) = L x + 1)
    (hu : IsUniformAligned x)
    (hc1 : L x < 2 * (Nat.digits 10 x).count 1) :
    8 ∈ Nat.digits 10 x := by
  set d := Nat.digits 10 x with hd_def
  set c1 := d.count 1
  have hlen : d.length = L x := rfl
  have hsort : d.Pairwise (· ≥ ·) := hx.2.1
  have hpos : ∀ a ∈ d, 0 < a := hx.2.2
  have htail1 : ∀ i (hi : i < d.length), d.length - c1 ≤ i → d[i] = 1 := by
    intro i hi hge
    by_contra hne
    have hpos_i := hpos _ (List.getElem_mem hi)
    have hge2 : 2 ≤ d[i] := by omega
    have htake : (d.take (i + 1)).count 1 = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨t, ht, hdt⟩ := hmem
      rw [List.getElem_take] at hdt
      have ht_le : t ≤ i := by simp at ht; omega
      have hge_t : d[i] ≤ d[t]'(by omega) := by
        rcases eq_or_lt_of_le ht_le with rfl | hlt
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hsort t i (by omega) hi hlt
      omega
    have hsplit : d = d.take (i + 1) ++ d.drop (i + 1) := (List.take_append_drop (i + 1) d).symm
    have hcnt : d.count 1 = (d.take (i + 1)).count 1 + (d.drop (i + 1)).count 1 := by
      conv_lhs => rw [hsplit]
      exact List.count_append
    have hle_drop : (d.drop (i + 1)).count 1 ≤ (d.drop (i + 1)).length := List.count_le_length
    rw [List.length_drop] at hle_drop
    omega
  have ⟨hlt1, hperm1⟩ := uniform_flat_perm hx hL1 hu.1
  have h2_mem : 2 ∈ Nat.digits 10 (rats x) := by
    apply hperm1.symm.subset
    rw [List.mem_map]
    refine ⟨(1, 1), ?_, by norm_num⟩
    rw [List.mem_iff_getElem]
    refine ⟨d.length - c1, by simp [← hd_def]; omega, ?_⟩
    simp only [List.getElem_zip, List.getElem_reverse, ← hd_def]
    have h1 := htail1 (d.length - c1) (by omega) le_rfl
    have h2 := htail1 (d.length - 1 - (d.length - c1)) (by omega) (by omega)
    exact Prod.ext h1 h2
  have hy_norm : RatsNormal (rats x) := rats_normal_of_pos hx.1
  have hL2' : L (rats (rats x)) = L (rats x) + 1 := by rw [hL1]; exact hL2
  have hS2' : S (rats (rats x)) + 9 * L (rats x) = 2 * S (rats x) := by rw [hL1]; exact hu.2
  obtain ⟨e0, et, el, ert, he, her, _, _, hperm2⟩ := uniform_gain_perm hy_norm hL2' hS2'
  have hnorm2 : RatsNormal (rats (rats x)) := rats_normal_of_pos hy_norm.1
  have ha_pos : 1 ≤ e0 + el - 10 := hnorm2.2.2 _ (hperm2.symm.subset (by simp))
  have hel_le2 : el ≤ 2 := by
    have hrev_sort : (Nat.digits 10 (rats x)).reverse.Pairwise (· ≤ ·) :=
      List.pairwise_reverse.mpr (by simpa [ge_iff_le] using hy_norm.2.1)
    rw [her] at hrev_sort
    have h2rev : 2 ∈ el :: ert := by rw [← her]; exact List.mem_reverse.mpr h2_mem
    rcases List.mem_cons.mp h2rev with rfl | h2t
    · exact le_rfl
    · exact (List.pairwise_cons.mp hrev_sort).1 2 h2t
  have he0_lt : e0 < 10 := Nat.digits_lt_base (by norm_num) (by rw [he]; simp)
  have he0_eq9 : e0 = 9 := by omega
  have h9_mem : 9 ∈ Nat.digits 10 (rats x) := by rw [he, he0_eq9]; simp
  have h9_map := hperm1.subset h9_mem
  rw [List.mem_map] at h9_map
  obtain ⟨p, hp, hp9⟩ := h9_map
  rw [List.mem_iff_getElem] at hp
  obtain ⟨j, hj, hp_eq⟩ := hp
  have hj_len : j < d.length := by simp [← hd_def] at hj; exact hj
  simp only [List.getElem_zip, List.getElem_reverse, ← hd_def] at hp_eq
  have hsum9 : d[j] + d[d.length - 1 - j]'(by omega) = 9 := by rw [← hp_eq] at hp9; exact hp9
  by_cases hj1 : d.length - c1 ≤ j
  · have := htail1 j hj_len hj1
    have h8 : d[d.length - 1 - j]'(by omega) = 8 := by omega
    rw [← h8]; exact List.getElem_mem _
  · have hj2 : d.length - c1 ≤ d.length - 1 - j := by omega
    have := htail1 (d.length - 1 - j) (by omega) hj2
    have h8 : d[j] = 8 := by omega
    rw [← h8]; exact List.getElem_mem _

/-- For any two consecutive uniform aligned steps x -> rats x -> x1 -> rats x1 -> x2,
we always have 2 * c1(x1) <= L x1 (so 2 * c1 > L can only happen at i = 0!). -/
lemma two_c1_le_L_of_succ {x : ℕ} (hx : RatsNormal x) (hL : 241 ≤ L x)
    (hbal : S x = 3 * L x + 1)
    (hp0 : AlignedPair x) (hu0 : IsUniformAligned x)
    (hp1 : AlignedPair (rats (rats x))) (hu1 : IsUniformAligned (rats (rats x))) :
    2 * (Nat.digits 10 (rats (rats x))).count 1 ≤ L (rats (rats x)) := by
  by_contra hgt; push Not at hgt
  have hx1_norm : RatsNormal (rats (rats x)) := rats_normal_iter hx 2
  have h8 : 8 ∈ Nat.digits 10 (rats (rats x)) :=
    two_c1_gt_L_implies_eight_mem hx1_norm (by have := hp0.2.2.1; omega)
      hp1.2.1 hp1.2.2.1 hu1 hgt
  have hy_norm : RatsNormal (rats x) := rats_normal_of_pos hx.1
  have hSy : S (rats x) = 6 * L (rats x) + 2 := by
    have := hu0.1; have := hp0.2.1; omega
  have hge2 : ∀ d ∈ Nat.digits 10 (rats x), 2 ≤ d := by
    have hperm := (uniform_flat_perm hx hp0.2.1 hu0.1).2
    intro d hd
    have hd' := hperm.subset hd
    rw [List.mem_map] at hd'
    obtain ⟨p, hp, rfl⟩ := hd'
    have h1 := hx.2.2 p.1 (List.of_mem_zip hp).1
    have h2 := hx.2.2 p.2 (List.mem_reverse.mp (List.of_mem_zip hp).2)
    omega
  have hc1_le2 := eight_next_implies_c1_le_2 hy_norm (by have := hp0.2.1; omega)
    hSy hge2 (by rw [hp0.2.1]; exact hp0.2.2.1) (by rw [hp0.2.1]; exact hu0.2) h8
  have := hp0.2.2.1
  omega

/-- Exact length and digit-sum decomposition for lists with digits in {1..8}. -/
lemma length_sum_of_le8 {w : List ℕ}
    (hpos : ∀ a ∈ w, 0 < a) (hle8 : ∀ a ∈ w, a ≤ 8) :
    w.length = w.count 1 + w.count 2 + w.count 3 + w.count 4 +
      w.count 5 + w.count 6 + w.count 7 + w.count 8 ∧
    w.sum = w.count 1 + 2 * w.count 2 + 3 * w.count 3 + 4 * w.count 4 +
      5 * w.count 5 + 6 * w.count 6 + 7 * w.count 7 + 8 * w.count 8 := by
  induction w with
  | nil => simp
  | cons a t ih =>
    have ha_pos := hpos a (by simp)
    have ha_le8 := hle8 a (by simp)
    have ⟨hL, hS⟩ := ih (fun x hx => hpos x (by simp [hx])) (fun x hx => hle8 x (by simp [hx]))
    simp only [List.length_cons, List.sum_cons, List.count_cons, beq_iff_eq]
    interval_cases a <;> simp <;> omega

/-- In any list of digits in {3..9} with sum = 6 * length + 2, count 9 <= count 3 + count 4 + count 5. -/
lemma nine_count_le_le5_of_ge3 {w : List ℕ}
    (hge3 : ∀ a ∈ w, 3 ≤ a) (hle9 : ∀ a ∈ w, a ≤ 9)
    (hsum : w.sum = 6 * w.length + 2) :
    w.count 9 ≤ w.count 3 + w.count 4 + w.count 5 := by
  have hineq : ∀ l : List ℕ, (∀ a ∈ l, 3 ≤ a) → (∀ a ∈ l, a ≤ 9) →
      6 * l.length + 3 * l.count 9 ≤ l.sum + 3 * (l.count 3 + l.count 4 + l.count 5) := by
    intro l h3 h9
    induction l with
    | nil => simp
    | cons a t ih =>
      have h1 := h3 a (by simp)
      have h2 := h9 a (by simp)
      have hih := ih (fun x hx => h3 x (by simp [hx])) (fun x hx => h9 x (by simp [hx]))
      interval_cases a <;> simp [List.count_cons] <;> omega
  have := hineq w hge3 hle9
  omega

/-- Index bound for a descending list: if w[i] >= B, then i < w.countP (B ≤ ·). -/
lemma idx_lt_countP_ge_of_pairwise {w : List ℕ} (hsort : w.Pairwise (· ≥ ·))
    {B i : ℕ} (hi : i < w.length) (hB : B ≤ w[i]) :
    i < w.countP (fun a => decide (B ≤ a)) := by
  have htake : (w.take (i + 1)).countP (fun a => decide (B ≤ a)) = i + 1 := by
    have hall : (w.take (i + 1)).countP (fun a => decide (B ≤ a)) = (w.take (i + 1)).length := by
      rw [List.countP_eq_length]
      intro a ha
      rw [List.mem_iff_getElem] at ha
      obtain ⟨t, ht, rfl⟩ := ha
      rw [List.getElem_take]
      have ht_le : t ≤ i := by simp at ht; omega
      have hge : w[i] ≤ w[t]'(by omega) := by
        rcases eq_or_lt_of_le ht_le with rfl | hlt
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hsort t i (by omega) hi hlt
      simp; omega
    rw [hall, List.length_take]; omega
  have hle : (w.take (i + 1)).countP (fun a => decide (B ≤ a)) ≤
      w.countP (fun a => decide (B ≤ a)) :=
    (List.take_sublist (i + 1) w).countP_le
  omega

/-- If y is RATS-normal with all digits >= 3, S y = 6 * L y + 2, and max_dig(rats y) >= 6
under a uniform gain step, then N8(y) + N7(y) > L y (since 9 can never pair with >= 6!). -/
lemma max_ge6_implies_N8_add_N7_gt_L {y : ℕ} (hy : RatsNormal y) (hL : 3 ≤ L y)
    (hSy : S y = 6 * L y + 2) (hge3 : ∀ d ∈ Nat.digits 10 y, 3 ≤ d)
    (hL2 : L (rats y) = L y + 1) (hS2 : S (rats y) + 9 * L y = 2 * S y)
    (hge6 : ∃ d ∈ Nat.digits 10 (rats y), 6 ≤ d) :
    L y < (Nat.digits 10 y).countP (fun a => decide (8 ≤ a)) +
          (Nat.digits 10 y).countP (fun a => decide (7 ≤ a)) := by
  obtain ⟨e0, et, el, ert, he, her, h11, h10, hperm⟩ := uniform_gain_perm hy hL2 hS2
  obtain ⟨d0, hd0, hd0_ge6⟩ := hge6
  have hd0' := hperm.subset hd0
  simp only [List.mem_cons, List.mem_map] at hd0'
  have hlt_end : e0 + el - 10 < 6 := by
    by_contra hge
    have he0_lt : e0 < 10 := Nat.digits_lt_base (by norm_num) (by rw [he]; simp)
    have hel_ge7 : 7 ≤ el := by omega
    have hall7 : ∀ d ∈ Nat.digits 10 y, 7 ≤ d := by
      intro d hd
      have hrev_sort : (Nat.digits 10 y).reverse.Pairwise (· ≤ ·) :=
        List.pairwise_reverse.mpr (by simpa [ge_iff_le] using hy.2.1)
      rw [her] at hrev_sort
      have hd_rev : d ∈ el :: ert := by rw [← her]; exact List.mem_reverse.mpr hd
      rcases List.mem_cons.mp hd_rev with rfl | hdt
      · exact hel_ge7
      · exact le_trans hel_ge7 ((List.pairwise_cons.mp hrev_sort).1 d hdt)
    have hsum7 : 7 * (Nat.digits 10 y).length ≤ (Nat.digits 10 y).sum := by
      have : ∀ l : List ℕ, (∀ a ∈ l, 7 ≤ a) → 7 * l.length ≤ l.sum := by
        intro l hl; induction l with
        | nil => simp
        | cons a t ih =>
          have := hl a (by simp)
          have := ih (fun x hx => hl x (by simp [hx]))
          simp; omega
      exact this _ hall7
    change 7 * L y ≤ S y at hsum7; omega
  have hpair : ∃ p ∈ et.zip ert, 15 ≤ p.1 + p.2 := by
    rcases hd0' with rfl | rfl | ⟨p, hp, rfl⟩
    · omega
    · omega
    · exact ⟨p, hp, by omega⟩
  obtain ⟨p, hp, hp15⟩ := hpair
  rw [List.mem_iff_getElem] at hp
  obtain ⟨j, hj, hp_eq⟩ := hp
  set w := Nat.digits 10 y with hw_def
  have hsort : w.Pairwise (· ≥ ·) := hy.2.1
  have het_eq : et = w.tail := by rw [he]; rfl
  have hert_eq : ert = w.reverse.tail := by rw [her]; rfl
  have hj_len : j < w.length - 1 := by
    simp [het_eq, hert_eq] at hj; exact hj
  have h1 : et[j]'(by simp [het_eq]; omega) = w[j + 1]'(by omega) := by
    simp [het_eq]
  have h2 : ert[j]'(by simp [hert_eq]; omega) = w[w.length - 2 - j]'(by omega) := by
    simp only [hert_eq, List.getElem_tail, List.getElem_reverse]
    congr 1; omega
  have hsum15 : 15 ≤ w[j + 1]'(by omega) + w[w.length - 2 - j]'(by omega) := by
    simp only [List.getElem_zip, h1, h2] at hp_eq
    rw [← hp_eq] at hp15; exact hp15
  have hle9 : ∀ a ∈ w, a ≤ 9 := fun a ha => by
    have := Nat.digits_lt_base (by norm_num) ha; omega
  have h9_le := nine_count_le_le5_of_ge3 hge3 hle9 hSy
  have hN9_add_N6 : w.countP (fun a => decide (9 ≤ a)) +
      w.countP (fun a => decide (6 ≤ a)) ≤ w.length := by
    have hsplit : ∀ l : List ℕ, (∀ a ∈ l, 3 ≤ a) → (∀ a ∈ l, a ≤ 9) →
        l.countP (fun a => decide (9 ≤ a)) = l.count 9 ∧
        l.countP (fun a => decide (6 ≤ a)) + (l.count 3 + l.count 4 + l.count 5) = l.length := by
      intro l h3 h9; induction l with
      | nil => simp
      | cons a t ih =>
        have ha3 := h3 a (by simp); have ha9 := h9 a (by simp)
        have ⟨r1, r2⟩ := ih (fun x hx => h3 x (by simp [hx])) (fun x hx => h9 x (by simp [hx]))
        interval_cases a <;> simp [List.countP_cons, List.count_cons] <;> omega
    have ⟨h9eq, h6eq⟩ := hsplit w hge3 hle9
    omega
  set u := j + 1
  set v := w.length - 2 - j
  have hsum15_uv : 15 ≤ w[u]'(by omega) + w[v]'(by omega) := hsum15
  have hu : u < w.length := by omega
  have hv : v < w.length := by omega
  have huv : u + v = w.length - 1 := by omega
  have hwu_le9 : w[u] ≤ 9 := hle9 _ (List.getElem_mem hu)
  have hwv_le9 : w[v] ≤ 9 := hle9 _ (List.getElem_mem hv)
  have hno9a : ¬ (9 ≤ w[u] ∧ 6 ≤ w[v]) := by
    rintro ⟨h9u, h6v⟩
    have := idx_lt_countP_ge_of_pairwise hsort hu h9u
    have := idx_lt_countP_ge_of_pairwise hsort hv h6v
    omega
  have hno9b : ¬ (9 ≤ w[v] ∧ 6 ≤ w[u]) := by
    rintro ⟨h9v, h6u⟩
    have := idx_lt_countP_ge_of_pairwise hsort hv h9v
    have := idx_lt_countP_ge_of_pairwise hsort hu h6u
    omega
  change w.length < w.countP (fun a => decide (8 ≤ a)) + w.countP (fun a => decide (7 ≤ a))
  by_cases h8u : 8 ≤ w[u]
  · have h7v : 7 ≤ w[v] := by omega
    have := idx_lt_countP_ge_of_pairwise hsort hu h8u
    have := idx_lt_countP_ge_of_pairwise hsort hv h7v
    omega
  · have h8v : 8 ≤ w[v] := by omega
    have h7u : 7 ≤ w[u] := by omega
    have := idx_lt_countP_ge_of_pairwise hsort hv h8v
    have := idx_lt_countP_ge_of_pairwise hsort hu h7u
    omega

/-- Generic index-counting upper bound on mirrored pair sums in d.zip d.reverse. -/
lemma countP_zip_sum_le_card {d : List ℕ} {P : ℕ → Bool} {S : Finset ℕ}
    (hcover : ∀ i (hi : i < d.length), P (d[i] + d[d.length - 1 - i]'(by omega)) = true → i ∈ S) :
    ((d.zip d.reverse).map (fun p => p.1 + p.2)).countP P ≤ S.card := by
  let f : ℕ → Bool := fun i =>
    if h : i < d.length then P (d[i] + d[d.length - 1 - i]'(by omega)) else false
  have hmap : (d.zip d.reverse).map (fun p => P (p.1 + p.2)) = (List.range d.length).map f := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      have hi : i < d.length := by simp at hi2; exact hi2
      simp [f, hi, List.getElem_zip, List.getElem_reverse]
  have hcnt1 : ((d.zip d.reverse).map (fun p => p.1 + p.2)).countP P =
      (List.range d.length).countP f := by
    have h1 : ∀ (l : List ℕ) (g : ℕ → Bool), l.countP g = (l.map g).count true := by
      intro l g; induction l with
      | nil => simp
      | cons a t ih => cases hg : g a <;> simp [hg, ih]
    rw [List.countP_map, h1 (List.range d.length) f]
    have h2 : (d.zip d.reverse).countP (P ∘ fun p => p.1 + p.2) =
        ((d.zip d.reverse).map (fun p => P (p.1 + p.2))).count true := by
      induction (d.zip d.reverse) with
      | nil => simp
      | cons a t ih => cases hP : P (a.1 + a.2) <;> simp [hP, ih]
    rw [h2, hmap]
  have hrange : ∀ n (g : ℕ → Bool),
      (List.range n).countP g = ((Finset.range n).filter (fun i => g i = true)).card := by
    intro n g
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.countP_append, List.countP_singleton, ih,
          Finset.range_add_one, Finset.filter_insert]
      by_cases hg : g n = true
      · simp [hg, Finset.card_insert_of_notMem]
      · simp [hg]
  rw [hcnt1, hrange]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  have hhi : i < d.length := hi.1
  have hfi : P (d[i] + d[d.length - 1 - i]'(by omega)) = true := by
    simpa [f, hhi] using hi.2
  exact hcover i hhi hfi

/-- Generic symmetric union bound for predicates on mirrored pairs:
if P(a + b) implies Q(a) ∨ Q(b), then countP P on (d.zip d.reverse).map (+) is <= 2 * countP Q d. -/
lemma countP_zip_sum_le_two_mul {d : List ℕ} {P Q : ℕ → Bool}
    (himp : ∀ a b, P (a + b) = true → Q a = true ∨ Q b = true) :
    ((d.zip d.reverse).map (fun p => p.1 + p.2)).countP P ≤ 2 * d.countP Q := by
  let S := (Finset.range d.length).filter (fun i =>
    if h : i < d.length then Q d[i] = true else False)
  let S' := (Finset.range d.length).filter (fun i =>
    if h : i < d.length then Q (d[d.length - 1 - i]'(by omega)) = true else False)
  have hS_eq : S.card = d.countP Q := by
    have hrange : ∀ l : List ℕ,
        ((Finset.range l.length).filter (fun i =>
          if h : i < l.length then Q l[i] = true else False)).card = l.countP Q := by
      intro l
      induction l using List.reverseRecOn with
      | nil => simp
      | append_singleton xs a ih =>
        have hlen : (xs ++ [a]).length = xs.length + 1 := by simp
        have hr : Finset.range (xs ++ [a]).length = insert xs.length (Finset.range xs.length) := by
          rw [hlen, Finset.range_add_one]
        rw [hr, Finset.filter_insert, List.countP_append, List.countP_singleton]
        have hsub : (Finset.range xs.length).filter (fun i =>
            if h : i < (xs ++ [a]).length then Q (xs ++ [a])[i] = true else False) =
            (Finset.range xs.length).filter (fun i =>
            if h : i < xs.length then Q xs[i] = true else False) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range]
          constructor <;> rintro ⟨hi, h⟩ <;> refine ⟨hi, ?_⟩
          · have h1 : i < (xs ++ [a]).length := by omega
            simp only [h1, ↓reduceDIte, List.getElem_append_left hi] at h
            simp [hi, h]
          · simp only [hi, ↓reduceDIte] at h
            have h1 : i < (xs ++ [a]).length := by omega
            simp only [h1, ↓reduceDIte, List.getElem_append_left hi, h]
        have hidx : xs.length < (xs ++ [a]).length := by omega
        have hget : (xs ++ [a])[xs.length]'hidx = a := by simp
        by_cases ha : Q a = true
        · have hcond : (if h : xs.length < (xs ++ [a]).length then Q (xs ++ [a])[xs.length] = true else False) := by
            simp [hidx, hget, ha]
          rw [if_pos hcond, Finset.card_insert_of_notMem (by simp), hsub, ih]; simp [ha]
        · have hcond : ¬ (if h : xs.length < (xs ++ [a]).length then Q (xs ++ [a])[xs.length] = true else False) := by
            simp [hidx, hget, ha]
          rw [if_neg hcond, hsub, ih]; simp [ha]
    exact hrange d
  have hS'_eq : S'.card = S.card := by
    apply Finset.card_bij (fun i _ => d.length - 1 - i)
    · intro i hi
      simp only [S', S, Finset.mem_filter, Finset.mem_range] at hi ⊢
      refine ⟨by omega, ?_⟩
      have h1 : i < d.length := hi.1
      have h2 : d.length - 1 - i < d.length := by omega
      simpa [h1, h2] using hi.2
    · intro i1 hi1 i2 hi2 heq
      simp only [S', Finset.mem_filter, Finset.mem_range] at hi1 hi2
      omega
    · intro j hj
      simp only [S, S', Finset.mem_filter, Finset.mem_range] at hj ⊢
      refine ⟨d.length - 1 - j, ⟨by omega, ?_⟩, by omega⟩
      have h1 : j < d.length := hj.1
      have h2 : d.length - 1 - j < d.length := by omega
      have h3 : d.length - 1 - (d.length - 1 - j) = j := by omega
      simpa [h1, h2, h3] using hj.2
  refine le_trans (countP_zip_sum_le_card (S := S ∪ S') ?_) ?_
  · intro i hi hP
    rcases himp _ _ hP with ha | hb
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, by simp [hi, ha]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, by simp [hi, hb]⟩)
  · have := Finset.card_union_le S S'
    omega

/-- Upper bound on N8(rats x) + N7(rats x) for any balanced RATS-normal x under a uniform flat step:
N8(y) + N7(y) <= L x + c1(x) + 1 - (c3 + c5 + c7 + 2*c8). -/
lemma N8_add_N7_le_of_balanced {x : ℕ} (hx : RatsNormal x) (hbal : S x = 3 * L x + 1)
    (hL1 : L (rats x) = L x) (hS1 : S (rats x) = 2 * S x) :
    let d := Nat.digits 10 x
    (Nat.digits 10 (rats x)).countP (fun a => decide (8 ≤ a)) +
    (Nat.digits 10 (rats x)).countP (fun a => decide (7 ≤ a)) +
    (d.count 3 + d.count 5 + d.count 7 + 2 * d.count 8) ≤ L x + d.count 1 + 1 := by
  set d := Nat.digits 10 x with hd_def
  have hsort : d.Pairwise (· ≥ ·) := hx.2.1
  have hle8 : ∀ a ∈ d, a ≤ 8 := no_nine_of_uniform_flat hx hL1 hS1
  have ⟨hL, hS⟩ := length_sum_of_le8 hx.2.2 hle8
  change L x = _ at hL; change S x = _ at hS
  set c1 := d.count 1; set c2 := d.count 2; set c3 := d.count 3; set c4 := d.count 4
  set c5 := d.count 5; set c6 := d.count 6; set c7 := d.count 7; set c8 := d.count 8
  set H := c4 + c5 + c6 + c7 + c8
  set M := c6 + c7 + c8
  set K := c5 + c6 + c7 + c8
  have hbal_eq : c4 + 2 * c5 + 3 * c6 + 4 * c7 + 5 * c8 = 2 * c1 + c2 + 1 := by omega
  have h2HM : 2 * H + 2 * M + (c3 + c5 + c7 + 2 * c8) = L x + c1 + 1 := by omega
  have hK_le : K ≤ c1 + c2 := by omega
  have hcountP_d : ∀ l : List ℕ, (∀ a ∈ l, 0 < a) → (∀ a ∈ l, a ≤ 8) →
      l.countP (fun a => decide (4 ≤ a)) = l.count 4 + l.count 5 + l.count 6 + l.count 7 + l.count 8 ∧
      l.countP (fun a => decide (5 ≤ a)) = l.count 5 + l.count 6 + l.count 7 + l.count 8 ∧
      l.countP (fun a => decide (6 ≤ a)) = l.count 6 + l.count 7 + l.count 8 ∧
      l.countP (fun a => decide (3 ≤ a)) + l.count 1 + l.count 2 = l.length := by
    intro l hp h8; induction l with
    | nil => simp
    | cons a t ih =>
      have ha1 := hp a (by simp); have ha8 := h8 a (by simp)
      have ⟨r1, r2, r3, r4⟩ := ih (fun z hz => hp z (by simp [hz])) (fun z hz => h8 z (by simp [hz]))
      interval_cases a <;> simp [List.countP_cons, List.count_cons] <;> omega
  have ⟨hH_eq, hK_eq, hM_eq, h3_eq⟩ := hcountP_d d hx.2.2 hle8
  have hperm := (uniform_flat_perm hx hL1 hS1).2
  have hN8_le : (Nat.digits 10 (rats x)).countP (fun a => decide (8 ≤ a)) ≤ (2 * H - L x) + 2 * M := by
    rw [hperm.countP_eq, ← hd_def]
    let S1 := Finset.range M
    let S2 := Finset.Ico (d.length - M) d.length
    let S3 := Finset.Ico (d.length - H) H
    have hcard : (S1 ∪ S2 ∪ S3).card ≤ (2 * H - L x) + 2 * M := by
      have h1 : (S1 ∪ S2 ∪ S3).card ≤ S1.card + S2.card + S3.card :=
        le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      have hs1 : S1.card = M := Finset.card_range M
      have hs2 : S2.card ≤ M := by simp [S2]; omega
      have hs3 : S3.card = 2 * H - L x := by simp [S3]; change H - (L x - H) = _; omega
      omega
    refine le_trans (countP_zip_sum_le_card (S := S1 ∪ S2 ∪ S3) ?_) hcard
    intro i hi h8sum
    simp only [decide_eq_true_eq] at h8sum
    by_cases h6a : 6 ≤ d[i]
    · have := idx_lt_countP_ge_of_pairwise hsort hi h6a
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)))
    · by_cases h6b : 6 ≤ d[d.length - 1 - i]'(by omega)
      · have := idx_lt_countP_ge_of_pairwise hsort (by omega : d.length - 1 - i < d.length) h6b
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, hi⟩))
      · have hno5a : d[i] ≠ 5 := by
          intro h5
          have hi_lt := idx_lt_countP_ge_of_pairwise hsort hi (by omega : 5 ≤ d[i])
          have hle2 : d[d.length - 1 - i]'(by omega) ≤ 2 := by
            by_contra hgt2
            have := idx_lt_countP_ge_of_pairwise hsort (by omega : d.length - 1 - i < d.length)
              (by omega : 3 ≤ d[d.length - 1 - i]'(by omega))
            omega
          omega
        have hno5b : d[d.length - 1 - i]'(by omega) ≠ 5 := by
          intro h5
          have hj_lt := idx_lt_countP_ge_of_pairwise hsort (by omega : d.length - 1 - i < d.length)
            (by omega : 5 ≤ d[d.length - 1 - i]'(by omega))
          have hle2 : d[i] ≤ 2 := by
            by_contra hgt2
            have := idx_lt_countP_ge_of_pairwise hsort hi (by omega : 3 ≤ d[i])
            omega
          omega
        have h4a : 4 ≤ d[i] := by omega
        have h4b : 4 ≤ d[d.length - 1 - i]'(by omega) := by omega
        have ha_lt := idx_lt_countP_ge_of_pairwise hsort hi h4a
        have hb_lt := idx_lt_countP_ge_of_pairwise hsort (by omega : d.length - 1 - i < d.length) h4b
        exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  have hN7_le1 : (Nat.digits 10 (rats x)).countP (fun a => decide (7 ≤ a)) ≤ 2 * H := by
    rw [hperm.countP_eq, ← hd_def]
    let T1 := Finset.range H
    let T2 := Finset.Ico (d.length - H) d.length
    have hcard : (T1 ∪ T2).card ≤ 2 * H := by
      have h1 := Finset.card_union_le T1 T2
      have ht1 : T1.card = H := Finset.card_range H
      have ht2 : T2.card ≤ H := by simp [T2]; omega
      omega
    refine le_trans (countP_zip_sum_le_card (S := T1 ∪ T2) ?_) hcard
    intro i hi h7sum
    simp only [decide_eq_true_eq] at h7sum
    by_cases h4a : 4 ≤ d[i]
    · have := idx_lt_countP_ge_of_pairwise hsort hi h4a
      exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    · have h4b : 4 ≤ d[d.length - 1 - i]'(by omega) := by omega
      have := idx_lt_countP_ge_of_pairwise hsort (by omega : d.length - 1 - i < d.length) h4b
      exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, hi⟩)
  have hN7_le2 : (Nat.digits 10 (rats x)).countP (fun a => decide (7 ≤ a)) ≤ L x := by
    have := List.countP_le_length (p := fun a => decide (7 ≤ a)) (l := Nat.digits 10 (rats x))
    change _ ≤ L (rats x) at this; omega
  omega

/-- Parity obstruction theorem: if x is balanced with L x >= 241, c1(x) <= 2,
x -> x1 -> x2 are two uniform aligned steps, and max_dig(x1) >= 6, then:
(1) c1(x1) <= 2, (2) max_dig(x2) <= 5, (3) c3(x2) >= 44 and c5(x2) <= 33. -/
lemma parity_obstruction_of_c1_le_2 {x : ℕ} (hx : RatsNormal x) (hL : 241 ≤ L x)
    (hbal : S x = 3 * L x + 1)
    (hc1 : (Nat.digits 10 x).count 1 ≤ 2)
    (hp0 : AlignedPair x) (hu0 : IsUniformAligned x)
    (hp1 : AlignedPair (rats (rats x))) (hu1 : IsUniformAligned (rats (rats x)))
    (hge6_1 : ∃ d ∈ Nat.digits 10 (rats (rats x)), 6 ≤ d) :
    let x1 := rats (rats x)
    let x2 := rats (rats x1)
    (Nat.digits 10 x1).count 1 ≤ 2 ∧
    (∀ d ∈ Nat.digits 10 x2, d ≤ 5) ∧
    44 ≤ (Nat.digits 10 x2).count 3 ∧
    (Nat.digits 10 x2).count 5 ≤ 33 := by
  set y0 := rats x
  set x1 := rats y0
  set y1 := rats x1
  set x2 := rats y1
  have hy0_norm : RatsNormal y0 := rats_normal_of_pos hx.1
  have hx1_norm : RatsNormal x1 := rats_normal_iter hx 2
  have hy1_norm : RatsNormal y1 := rats_normal_of_pos hx1_norm.1
  have hLy0 : L y0 = L x := hp0.2.1
  have hLx1 : L x1 = L x + 1 := hp0.2.2.1
  have hLy1 : L y1 = L x1 := hp1.2.1
  have hLx2 : L x2 = L x1 + 1 := hp1.2.2.1
  have hSy0 : S y0 = 6 * L y0 + 2 := by have := hu0.1; change S y0 = 2 * S x at this; omega
  have hge3_y0 : ∀ d ∈ Nat.digits 10 y0, 3 ≤ d := by
    have hperm := (uniform_flat_perm hx hp0.2.1 hu0.1).2
    have hpair := pair_sum_ge_three_of_two_c1_le_L hx.2.1 hx.2.2 (by change 2 * _ ≤ L x; omega)
    intro d hd
    have hd' := hperm.subset hd
    rw [List.mem_map] at hd'
    obtain ⟨p, hp, rfl⟩ := hd'
    exact hpair p hp
  have hL2_0 : L x1 = L y0 + 1 := by omega
  have hS2_0 : S x1 + 9 * L y0 = 2 * S y0 := by have := hu0.2; change S x1 + 9 * L x = 2 * S y0 at this; omega
  have hc1_x1 : (Nat.digits 10 x1).count 1 ≤ 2 :=
    ge6_next_implies_c1_le_2_of_no_2 hy0_norm (by omega)
      hSy0 hge3_y0 hL2_0 hS2_0 hge6_1
  have hgt_L := max_ge6_implies_N8_add_N7_gt_L hy0_norm (by omega)
    hSy0 hge3_y0 hL2_0 hS2_0 hge6_1
  have hle_L := N8_add_N7_le_of_balanced hx hbal hp0.2.1 hu0.1
  change (Nat.digits 10 y0).countP (fun a => decide (8 ≤ a)) +
    (Nat.digits 10 y0).countP (fun a => decide (7 ≤ a)) + _ ≤ _ at hle_L
  have hodd_x_counts : (Nat.digits 10 x).count 3 + (Nat.digits 10 x).count 5 +
      (Nat.digits 10 x).count 7 + 2 * (Nat.digits 10 x).count 8 ≤ (Nat.digits 10 x).count 1 := by
    omega
  have hle8_x := no_nine_of_uniform_flat hx hp0.2.1 hu0.1
  have hodd_x : (Nat.digits 10 x).countP (fun a => decide (a % 2 = 1)) ≤ 4 := by
    have hsplit : ∀ l : List ℕ, (∀ a ∈ l, 0 < a) → (∀ a ∈ l, a ≤ 8) →
        l.countP (fun a => decide (a % 2 = 1)) =
          l.count 1 + l.count 3 + l.count 5 + l.count 7 := by
      intro l hp h8; induction l with
      | nil => simp
      | cons a t ih =>
        have ha1 := hp a (by simp); have ha8 := h8 a (by simp)
        have hih := ih (fun z hz => hp z (by simp [hz])) (fun z hz => h8 z (by simp [hz]))
        interval_cases a <;> simp [List.countP_cons, List.count_cons] <;> omega
    rw [hsplit _ hx.2.2 hle8_x]; omega
  have hodd_y0 : (Nat.digits 10 y0).countP (fun a => decide (a % 2 = 1)) ≤ 8 := by
    have hperm := (uniform_flat_perm hx hp0.2.1 hu0.1).2
    rw [hperm.countP_eq]
    have := countP_zip_sum_le_two_mul (d := Nat.digits 10 x)
      (P := fun a => decide (a % 2 = 1)) (Q := fun a => decide (a % 2 = 1))
      (fun a b h => by simp at h ⊢; omega)
    omega
  have heven_x1 : (Nat.digits 10 x1).countP (fun a => decide (a % 2 = 0)) ≤ 18 := by
    obtain ⟨e0, et, el, ert, he, her, _, h11, hperm2⟩ := uniform_gain_perm hy0_norm hL2_0 hS2_0
    rw [hperm2.countP_eq]
    simp only [List.countP_cons]
    have hmap_even : ((et.zip ert).map (fun p => p.1 + p.2 - 9)).countP (fun a => decide (a % 2 = 0)) ≤
        ((Nat.digits 10 y0).zip (Nat.digits 10 y0).reverse).countP (fun p => decide ((p.1 + p.2) % 2 = 1)) := by
      have hsub : ((et.zip ert).map (fun p => p.1 + p.2 - 9)).countP (fun a => decide (a % 2 = 0)) =
          (et.zip ert).countP (fun p => decide ((p.1 + p.2) % 2 = 1)) := by
        rw [List.countP_map]
        apply List.countP_congr
        rintro ⟨a, b⟩ hp
        have hp9 : 10 ≤ a + b := h11 (a, b) hp
        dsimp only [Function.comp_apply]
        by_cases h : (a + b) % 2 = 1
        · have h0 : (a + b - 9) % 2 = 0 := by omega
          simp [h, h0]
        · have h0 : (a + b - 9) % 2 ≠ 0 := by omega
          simp [h, h0]
      rw [hsub]
      have hzip_eq : (Nat.digits 10 y0).zip (Nat.digits 10 y0).reverse = (e0, el) :: et.zip ert := by
        rw [her, he]; rfl
      rw [hzip_eq, List.countP_cons]
      omega
    have hodd_zip := countP_zip_sum_le_two_mul (d := Nat.digits 10 y0)
      (P := fun a => decide (a % 2 = 1)) (Q := fun a => decide (a % 2 = 1))
      (fun a b h => by simp at h ⊢; omega)
    rw [List.countP_map] at hodd_zip
    change ((Nat.digits 10 y0).zip (Nat.digits 10 y0).reverse).countP (fun p => decide ((p.1 + p.2) % 2 = 1)) ≤ _ at hodd_zip
    have h1 : decide (1 % 2 = 0) = false := rfl
    have h2 : (if decide ((e0 + el - 10) % 2 = 0) then 1 else 0) ≤ 1 := by split_ifs <;> omega
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    omega
  have hbal1 : S x1 = 3 * L x1 + 1 := balanced_step hp0.2.2.1 hu0 hbal
  have hL_x1 : 242 ≤ L x1 := by omega
  have hle8_x1 := no_nine_of_uniform_flat hx1_norm hp1.2.1 hu1.1
  have ⟨hLx1_eq, hSx1_eq⟩ := length_sum_of_le8 hx1_norm.2.2 hle8_x1
  change L x1 = _ at hLx1_eq; change S x1 = _ at hSx1_eq
  have heven_split : ∀ l : List ℕ, (∀ a ∈ l, 0 < a) → (∀ a ∈ l, a ≤ 8) →
      l.countP (fun a => decide (a % 2 = 0)) =
        l.count 2 + l.count 4 + l.count 6 + l.count 8 := by
    intro l hp h8; induction l with
    | nil => simp
    | cons a t ih =>
      have ha1 := hp a (by simp); have ha8 := h8 a (by simp)
      have hih := ih (fun z hz => hp z (by simp [hz])) (fun z hz => h8 z (by simp [hz]))
      interval_cases a <;> simp [List.countP_cons, List.count_cons] <;> omega
  rw [heven_split _ hx1_norm.2.2 hle8_x1] at heven_x1
  set d1 := Nat.digits 10 x1 with hd1_def
  have hsort1 : d1.Pairwise (· ≥ ·) := hx1_norm.2.1
  set c1_1 := d1.count 1; set c2_1 := d1.count 2; set c3_1 := d1.count 3; set c4_1 := d1.count 4
  set c5_1 := d1.count 5; set c6_1 := d1.count 6; set c7_1 := d1.count 7; set c8_1 := d1.count 8
  have hbal1_eq : c4_1 + 2 * c5_1 + 3 * c6_1 + 4 * c7_1 + 5 * c8_1 = 2 * c1_1 + c2_1 + 1 := by omega
  have hH1_le : c4_1 + c5_1 + c6_1 + c7_1 + c8_1 ≤ 23 := by omega
  have hM1_le : c6_1 + c7_1 + c8_1 ≤ 7 := by omega
  have hB1_le : c1_1 + c2_1 ≤ 20 := by omega
  have hnot3_1 : d1.length - c3_1 ≤ 43 := by change L x1 - c3_1 ≤ 43; omega
  have hSy1 : S y1 = 6 * L y1 + 2 := by have := hu1.1; change S y1 = 2 * S x1 at this; omega
  have hge3_y1 : ∀ d ∈ Nat.digits 10 y1, 3 ≤ d := by
    have hperm := (uniform_flat_perm hx1_norm hp1.2.1 hu1.1).2
    have hpair := pair_sum_ge_three_of_two_c1_le_L hx1_norm.2.1 hx1_norm.2.2 (by
      change 2 * c1_1 ≤ L x1
      have : c1_1 ≤ 2 := hc1_x1
      omega)
    intro d hd
    have hd' := hperm.subset hd
    rw [List.mem_map] at hd'
    obtain ⟨p, hp, rfl⟩ := hd'
    exact hpair p hp
  have hL2_1 : L x2 = L y1 + 1 := by omega
  have hS2_1 : S x2 + 9 * L y1 = 2 * S y1 := by have := hu1.2; change S x2 + 9 * L x1 = 2 * S y1 at this; omega
  have hle5_x2 : ∀ d ∈ Nat.digits 10 x2, d ≤ 5 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨d, hd, hgt5⟩ := hnot
    have hgt := max_ge6_implies_N8_add_N7_gt_L hy1_norm (by omega)
      hSy1 hge3_y1 hL2_1 hS2_1 ⟨d, hd, by omega⟩
    have hle := N8_add_N7_le_of_balanced hx1_norm hbal1 hp1.2.1 hu1.1
    change (Nat.digits 10 y1).countP (fun a => decide (8 ≤ a)) +
      (Nat.digits 10 y1).countP (fun a => decide (7 ≤ a)) +
      (c3_1 + c5_1 + c7_1 + 2 * c8_1) ≤ L x1 + c1_1 + 1 at hle
    have hc1_1_le : c1_1 ≤ 2 := hc1_x1
    have hd1_len : d1.length = L x1 := rfl
    omega
  have hperm_y1 := (uniform_flat_perm hx1_norm hp1.2.1 hu1.1).2
  have hnot6_y1 : (Nat.digits 10 y1).countP (fun a => decide (a ≠ 6)) ≤ 86 := by
    rw [hperm_y1.countP_eq, ← hd1_def]
    have hne3_eq : d1.countP (fun a => decide (a ≠ 3)) + d1.count 3 = d1.length := by
      have : ∀ l : List ℕ, l.countP (fun a => decide (a ≠ 3)) + l.count 3 = l.length := by
        intro l; induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.countP_cons, List.count_cons, List.length_cons]
          by_cases h3 : a = 3
          · subst h3
            have hd : decide (3 ≠ 3) = false := rfl
            have hb : (3 == 3) = true := rfl
            rw [hd, hb]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · have hd : decide (a ≠ 3) = true := decide_eq_true h3
            have hb : (a == 3) = false := beq_false_of_ne h3
            rw [hd, hb]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      exact this d1
    have := countP_zip_sum_le_two_mul (d := d1)
      (P := fun a => decide (a ≠ 6)) (Q := fun a => decide (a ≠ 3))
      (fun a b h => by simp at h ⊢; omega)
    omega
  have hc3_x2 : 44 ≤ (Nat.digits 10 x2).count 3 := by
    obtain ⟨e0, et, el, ert, he, her, _, h11, hperm2⟩ := uniform_gain_perm hy1_norm hL2_1 hS2_1
    rw [hperm2.count_eq]
    have hnot3 : ((et.zip ert).map (fun p => p.1 + p.2 - 9)).countP (fun a => decide (a ≠ 3)) ≤ 2 * 86 := by
      have hsub : ((et.zip ert).map (fun p => p.1 + p.2 - 9)).countP (fun a => decide (a ≠ 3)) ≤
          ((Nat.digits 10 y1).zip (Nat.digits 10 y1).reverse).countP (fun p => decide (p.1 + p.2 ≠ 12)) := by
        rw [List.countP_map]
        have h1 : (et.zip ert).countP ((fun a => decide (a ≠ 3)) ∘ fun p => p.1 + p.2 - 9) =
            (et.zip ert).countP (fun p => decide (p.1 + p.2 ≠ 12)) := by
          apply List.countP_congr; rintro ⟨a, b⟩ hp
          have hp9 : 10 ≤ a + b := h11 (a, b) hp
          dsimp only [Function.comp_apply]
          by_cases h : a + b = 12
          · have h0 : a + b - 9 = 3 := by omega
            simp [h, h0]
          · have h0 : a + b - 9 ≠ 3 := by omega
            simp [h, h0]
        rw [h1]
        have hzip_eq : (Nat.digits 10 y1).zip (Nat.digits 10 y1).reverse = (e0, el) :: et.zip ert := by
          rw [her, he]; rfl
        rw [hzip_eq, List.countP_cons]; omega
      have hle2 := countP_zip_sum_le_two_mul (d := Nat.digits 10 y1)
        (P := fun a => decide (a ≠ 12)) (Q := fun a => decide (a ≠ 6))
        (fun a b h => by simp at h ⊢; omega)
      rw [List.countP_map] at hle2
      change ((Nat.digits 10 y1).zip (Nat.digits 10 y1).reverse).countP (fun p => decide (p.1 + p.2 ≠ 12)) ≤ _ at hle2
      exact le_trans hsub (le_trans hle2 (by omega))
    have hsplit3 : ∀ l : List ℕ, l.countP (fun a => decide (a ≠ 3)) + l.count 3 = l.length := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.countP_cons, List.count_cons, List.length_cons]
        by_cases h3 : a = 3
        · subst h3
          have hd : decide (3 ≠ 3) = false := rfl
          have hb : (3 == 3) = true := rfl
          rw [hd, hb]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · have hd : decide (a ≠ 3) = true := decide_eq_true h3
          have hb : (a == 3) = false := beq_false_of_ne h3
          rw [hd, hb]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    have hlen_zip : ((et.zip ert).map (fun p => p.1 + p.2 - 9)).length = L y1 - 1 := by
      have het : et.length = L y1 - 1 := by
        have : (Nat.digits 10 y1).length = et.length + 1 := by rw [he]; simp
        unfold L; omega
      have hert : ert.length = L y1 - 1 := by
        have : (Nat.digits 10 y1).reverse.length = ert.length + 1 := by rw [her]; simp
        rw [List.length_reverse] at this; unfold L; omega
      simp [het, hert]
    have h3s := hsplit3 ((et.zip ert).map (fun p => p.1 + p.2 - 9))
    simp only [List.count_cons]
    have hLy1 : 242 ≤ L y1 := by omega
    omega
  have hc5_x2 : (Nat.digits 10 x2).count 5 ≤ 33 := by
    have hN7_y1 : (Nat.digits 10 y1).countP (fun a => decide (7 ≤ a)) ≤ 46 := by
      rw [hperm_y1.countP_eq, ← hd1_def]
      have hcount4 : d1.countP (fun a => decide (4 ≤ a)) = c4_1 + c5_1 + c6_1 + c7_1 + c8_1 := by
        have : ∀ l : List ℕ, (∀ a ∈ l, 0 < a) → (∀ a ∈ l, a ≤ 8) →
            l.countP (fun a => decide (4 ≤ a)) = l.count 4 + l.count 5 + l.count 6 + l.count 7 + l.count 8 := by
          intro l hp h8; induction l with
          | nil => simp
          | cons a t ih =>
            have ha1 := hp a (by simp); have ha8 := h8 a (by simp)
            have hih := ih (fun z hz => hp z (by simp [hz])) (fun z hz => h8 z (by simp [hz]))
            interval_cases a <;> simp [List.countP_cons, List.count_cons] <;> omega
        exact this d1 hx1_norm.2.2 hle8_x1
      have := countP_zip_sum_le_two_mul (d := d1)
        (P := fun a => decide (7 ≤ a)) (Q := fun a => decide (4 ≤ a))
        (fun a b h => by simp at h ⊢; omega)
      omega
    have hN8_y1 : (Nat.digits 10 y1).countP (fun a => decide (8 ≤ a)) ≤ 14 := by
      rw [hperm_y1.countP_eq, ← hd1_def]
      have hcountP_d1 : ∀ l : List ℕ, (∀ a ∈ l, 0 < a) → (∀ a ∈ l, a ≤ 8) →
          l.countP (fun a => decide (4 ≤ a)) = l.count 4 + l.count 5 + l.count 6 + l.count 7 + l.count 8 ∧
          l.countP (fun a => decide (5 ≤ a)) = l.count 5 + l.count 6 + l.count 7 + l.count 8 ∧
          l.countP (fun a => decide (6 ≤ a)) = l.count 6 + l.count 7 + l.count 8 ∧
          l.countP (fun a => decide (3 ≤ a)) + l.count 1 + l.count 2 = l.length := by
        intro l hp h8; induction l with
        | nil => simp
        | cons a t ih =>
          have ha1 := hp a (by simp); have ha8 := h8 a (by simp)
          have ⟨r1, r2, r3, r4⟩ := ih (fun z hz => hp z (by simp [hz])) (fun z hz => h8 z (by simp [hz]))
          interval_cases a <;> simp [List.countP_cons, List.count_cons] <;> omega
      have ⟨h4_1, h5_1, h6_1, h3_1⟩ := hcountP_d1 d1 hx1_norm.2.2 hle8_x1
      let S1 := Finset.range 7
      let S2 := Finset.Ico (d1.length - 7) d1.length
      refine le_trans (countP_zip_sum_le_card (S := S1 ∪ S2) ?_) ?_
      · intro i hi h8
        simp only [decide_eq_true_eq] at h8
        by_cases h6a : 6 ≤ d1[i]
        · have := idx_lt_countP_ge_of_pairwise hsort1 hi h6a
          exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
        · by_cases h6b : 6 ≤ d1[d1.length - 1 - i]'(by omega)
          · have := idx_lt_countP_ge_of_pairwise hsort1 (by omega : d1.length - 1 - i < d1.length) h6b
            exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, hi⟩)
          · exfalso
            have hK_le : c5_1 + c6_1 + c7_1 + c8_1 ≤ c1_1 + c2_1 := by omega
            have hno5a : d1[i] ≠ 5 := by
              intro h5
              have hi_lt := idx_lt_countP_ge_of_pairwise hsort1 hi (by omega : 5 ≤ d1[i])
              have hle2 : d1[d1.length - 1 - i]'(by omega) ≤ 2 := by
                by_contra hgt2
                have := idx_lt_countP_ge_of_pairwise hsort1 (by omega : d1.length - 1 - i < d1.length)
                  (by omega : 3 ≤ d1[d1.length - 1 - i]'(by omega))
                change d1.length = _ at hLx1_eq
                omega
              omega
            have hno5b : d1[d1.length - 1 - i]'(by omega) ≠ 5 := by
              intro h5
              have hj_lt := idx_lt_countP_ge_of_pairwise hsort1 (by omega : d1.length - 1 - i < d1.length)
                (by omega : 5 ≤ d1[d1.length - 1 - i]'(by omega))
              have hle2 : d1[i] ≤ 2 := by
                by_contra hgt2
                have := idx_lt_countP_ge_of_pairwise hsort1 hi (by omega : 3 ≤ d1[i])
                change d1.length = _ at hLx1_eq
                omega
              omega
            have h4a := idx_lt_countP_ge_of_pairwise hsort1 hi (by omega : 4 ≤ d1[i])
            have h4b := idx_lt_countP_ge_of_pairwise hsort1 (by omega : d1.length - 1 - i < d1.length)
              (by omega : 4 ≤ d1[d1.length - 1 - i]'(by omega))
            change d1.length = _ at hLx1_eq
            omega
      · have := Finset.card_union_le S1 S2; simp [S1, S2] at this ⊢; omega
    obtain ⟨e0, et, el, ert, he, her, _, h11, hperm2⟩ := uniform_gain_perm hy1_norm hL2_1 hS2_1
    rw [hperm2.count_eq]
    simp only [List.count_cons]
    have hmap5 : ((et.zip ert).map (fun p => p.1 + p.2 - 9)).count 5 ≤ 28 := by
      have hsub : ((et.zip ert).map (fun p => p.1 + p.2 - 9)).count 5 ≤
          ((Nat.digits 10 y1).zip (Nat.digits 10 y1).reverse).countP (fun p => decide (14 ≤ p.1 + p.2)) := by
        rw [List.count_eq_countP, List.countP_map]
        have h1 : (et.zip ert).countP ((· == 5) ∘ fun p => p.1 + p.2 - 9) ≤
            (et.zip ert).countP (fun p => decide (14 ≤ p.1 + p.2)) := by
          apply List.countP_mono_left
          intro p hp h5
          simp only [Function.comp_apply, beq_iff_eq, decide_eq_true_eq] at h5 ⊢; omega
        refine le_trans h1 ?_
        have hzip_eq : (Nat.digits 10 y1).zip (Nat.digits 10 y1).reverse = (e0, el) :: et.zip ert := by
          rw [her, he]; rfl
        rw [hzip_eq, List.countP_cons]; omega
      refine le_trans hsub ?_
      set w := Nat.digits 10 y1 with hw_def
      have hsortw : w.Pairwise (· ≥ ·) := hy1_norm.2.1
      let W1 := Finset.range 14
      let W2 := Finset.Ico (w.length - 14) w.length
      have hle_card := countP_zip_sum_le_card (d := w) (P := fun a => decide (14 ≤ a)) (S := W1 ∪ W2) (by
        intro i hi h14
        simp only [decide_eq_true_eq] at h14
        by_cases h8a : 8 ≤ w[i]
        · have := idx_lt_countP_ge_of_pairwise hsortw hi h8a
          exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
        · by_cases h8b : 8 ≤ w[w.length - 1 - i]'(by omega)
          · have := idx_lt_countP_ge_of_pairwise hsortw (by omega : w.length - 1 - i < w.length) h8b
            exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, hi⟩)
          · exfalso
            have h7a := idx_lt_countP_ge_of_pairwise hsortw hi (by omega : 7 ≤ w[i])
            have h7b := idx_lt_countP_ge_of_pairwise hsortw (by omega : w.length - 1 - i < w.length)
              (by omega : 7 ≤ w[w.length - 1 - i]'(by omega))
            have hLy1 : 242 ≤ w.length := by change 242 ≤ L y1; omega
            omega)
      rw [List.countP_map] at hle_card
      change ((Nat.digits 10 y1).zip (Nat.digits 10 y1).reverse).countP (fun p => decide (14 ≤ p.1 + p.2)) ≤ (W1 ∪ W2).card at hle_card
      have hLy1_w : 242 ≤ w.length := by change 242 ≤ L y1; omega
      have hcard : (W1 ∪ W2).card ≤ 28 := by
        have h1 := Finset.card_union_le W1 W2
        have hW1 : W1.card = 14 := Finset.card_range 14
        have hW2 : W2.card = 14 := by simp only [W2, Nat.card_Ico]; omega
        omega
      exact le_trans hle_card hcard
    split_ifs <;> omega
  exact ⟨hc1_x1, hle5_x2, hc3_x2, hc5_x2⟩

/-- Shifted tight max_dig <= 4 bound for any x with L x = L0 + r (r <= 4, 241 <= L0)
and 1 <= c2(x) + c3(x) (so D_0 = 6*c2 + 3*c3 + 1 >= 4):
(1) k <= Nat.log 4 L0 + 2 always;
(2) 64 <= 6*c2 + 3*c3 + 1 -> k <= Nat.log 4 L0;
(3) (c2 = 0 ∨ 13 <= 6*c2 + 3*c3 + 1 ∨ (c2 = 1 ∧ 1 <= c3)) -> k <= Nat.log 4 L0 + 1. -/
lemma h1_max_le_4_from_D_ge_4 {x L0 r k : ℕ}
    (hx : RatsNormal x) (hL0 : 241 ≤ L0) (hr : r ≤ 4) (hLx : L x = L0 + r)
    (hbal : S x = 3 * L x + 1) (hle4 : ∀ d ∈ Nat.digits 10 x, d ≤ 4)
    (hD4 : 1 ≤ (Nat.digits 10 x).count 2 + (Nat.digits 10 x).count 3)
    (hstep : ∀ i < k, AlignedPair ((rats^[2 * i]) x) ∧ IsUniformAligned ((rats^[2 * i]) x)) :
    k ≤ Nat.log 4 L0 + 2 ∧
    (64 ≤ 6 * (Nat.digits 10 x).count 2 + 3 * (Nat.digits 10 x).count 3 + 1 → k ≤ Nat.log 4 L0) ∧
    ((13 ≤ 6 * (Nat.digits 10 x).count 2 + 3 * (Nat.digits 10 x).count 3 + 1 ∨
      ((Nat.digits 10 x).count 2 = 1 ∧ 1 ≤ (Nat.digits 10 x).count 3)) →
      k ≤ Nat.log 4 L0 + 1) := by
  have hq3 : 3 ≤ Nat.log 4 L0 :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega : 4 ^ 3 ≤ L0)
  let P : ℕ → Prop := fun i =>
    let xi := (rats^[2 * i]) x
    (Nat.digits 10 xi).count 3 ≤ (Nat.digits 10 xi).count 1 + 1 ∧
    2 * (Nat.digits 10 xi).count 2 + (Nat.digits 10 xi).count 3 + 1 ≤ (Nat.digits 10 xi).count 1
  have hiter_bal := balanced_iter hbal hstep
  have hD_init : 3 * (L x - 3 * (Nat.digits 10 x).count 1) - 2 =
      6 * (Nat.digits 10 x).count 2 + 3 * (Nat.digits 10 x).count 3 + 1 := by
    have ⟨hL, hS⟩ := length_sum_of_le4 hx.2.1 hx.2.2 hle4
    change L x = _ at hL; change S x = _ at hS; omega
  -- Helper: along any prefix m <= k satisfying P, we get exact powers of 4 for D_i, c2_i, c3_i!
  have hprefix : ∀ m ≤ k, (∀ i < m, P i) →
      (∀ i ≤ m, ∀ d ∈ Nat.digits 10 ((rats^[2 * i]) x), d ≤ 4) ∧
      (∀ i ≤ m, 3 * (L ((rats^[2 * i]) x) - 3 * (Nat.digits 10 ((rats^[2 * i]) x)).count 1) - 2 =
        4 ^ i * (6 * (Nat.digits 10 x).count 2 + 3 * (Nat.digits 10 x).count 3 + 1)) ∧
      (∀ i ≤ m, (Nat.digits 10 ((rats^[2 * i]) x)).count 2 = 4 ^ i * (Nat.digits 10 x).count 2) ∧
      (∀ i ≤ m, 4 ^ i * (Nat.digits 10 x).count 3 ≤ (Nat.digits 10 ((rats^[2 * i]) x)).count 3) ∧
      (1 ≤ m → 1 ≤ (Nat.digits 10 ((rats^[2 * m]) x)).count 1) := by
    intro m hm hP
    have hle4_i : ∀ i ≤ m, ∀ d ∈ Nat.digits 10 ((rats^[2 * i]) x), d ≤ 4 := by
      intro i hi; induction i with
      | zero => simpa using hle4
      | succ i ih =>
        rw [rats_iter_two_succ]
        have ⟨hp, hu⟩ := hstep i (by omega)
        have hbi := (hiter_bal i (by omega)).2
        exact (subcase1a_step (rats_normal_iter hx (2 * i)) (ih (by omega)) hbi
          hp.2.1 hp.2.2.1 hu (hP i (by omega)).1 (hP i (by omega)).2).1
    have hD_i : ∀ i ≤ m, 3 * (L ((rats^[2 * i]) x) - 3 * (Nat.digits 10 ((rats^[2 * i]) x)).count 1) - 2 =
        4 ^ i * (6 * (Nat.digits 10 x).count 2 + 3 * (Nat.digits 10 x).count 3 + 1) := by
      intro i hi; induction i with
      | zero => simpa using hD_init
      | succ i ih =>
        rw [rats_iter_two_succ]
        have ⟨hp, hu⟩ := hstep i (by omega)
        have hbi := (hiter_bal i (by omega)).2
        have hst := (subcase1a_step (rats_normal_iter hx (2 * i)) (hle4_i i (by omega)) hbi
          hp.2.1 hp.2.2.1 hu (hP i (by omega)).1 (hP i (by omega)).2).2.2.1
        rw [hst, ih (by omega), pow_succ]; ring
    have hc2_i : ∀ i ≤ m, (Nat.digits 10 ((rats^[2 * i]) x)).count 2 = 4 ^ i * (Nat.digits 10 x).count 2 := by
      intro i hi; induction i with
      | zero => simp
      | succ i ih =>
        rw [rats_iter_two_succ]
        have ⟨hp, hu⟩ := hstep i (by omega)
        have hbi := (hiter_bal i (by omega)).2
        have hst := (subcase1a_step (rats_normal_iter hx (2 * i)) (hle4_i i (by omega)) hbi
          hp.2.1 hp.2.2.1 hu (hP i (by omega)).1 (hP i (by omega)).2).2.2.2.1
        rw [hst, ih (by omega), pow_succ]; ring
    have hc3_i : ∀ i ≤ m, 4 ^ i * (Nat.digits 10 x).count 3 ≤ (Nat.digits 10 ((rats^[2 * i]) x)).count 3 := by
      intro i hi; induction i with
      | zero => simp
      | succ i ih =>
        rw [rats_iter_two_succ]
        have ⟨hp, hu⟩ := hstep i (by omega)
        have hbi := (hiter_bal i (by omega)).2
        have hst := (subcase1a_step (rats_normal_iter hx (2 * i)) (hle4_i i (by omega)) hbi
          hp.2.1 hp.2.2.1 hu (hP i (by omega)).1 (hP i (by omega)).2).2.2.2.2
        have := ih (by omega); rw [pow_succ]; nlinarith
    have hc1_pos : 1 ≤ m → 1 ≤ (Nat.digits 10 ((rats^[2 * m]) x)).count 1 := by
      intro hm1
      have hpred : m = (m - 1) + 1 := by omega
      rw [hpred, rats_iter_two_succ]
      have ⟨hp, hu⟩ := hstep (m - 1) (by omega)
      have hbi := (hiter_bal (m - 1) (by omega)).2
      have hst := (subcase1a_step (rats_normal_iter hx (2 * (m - 1))) (hle4_i (m - 1) (by omega)) hbi
        hp.2.1 hp.2.2.1 hu (hP (m - 1) (by omega)).1 (hP (m - 1) (by omega)).2).2.1
      have hsub := (hP (m - 1) (by omega)).2
      change 2 * _ + _ + 1 ≤ _ at hsub
      omega
    exact ⟨hle4_i, hD_i, hc2_i, hc3_i, hc1_pos⟩
  -- Helper: bound on m from D_m <= 3 * (L0 + r + m) - 2
  have hm_bounds : ∀ m ≤ k, (∀ i < m, P i) →
      m ≤ Nat.log 4 L0 ∧
      (64 ≤ 6 * (Nat.digits 10 x).count 2 + 3 * (Nat.digits 10 x).count 3 + 1 → m + 2 ≤ Nat.log 4 L0) ∧
      (13 ≤ 6 * (Nat.digits 10 x).count 2 + 3 * (Nat.digits 10 x).count 3 + 1 → m + 1 ≤ Nat.log 4 L0) := by
    intro m hm hP
    have ⟨_, hD_i, _, _, _⟩ := hprefix m hm hP
    have hDm := hD_i m le_rfl
    have hLm : L ((rats^[2 * m]) x) = L0 + r + m := by
      have := (hiter_bal m hm).1; omega
    have hub : 4 ^ m * (6 * (Nat.digits 10 x).count 2 + 3 * (Nat.digits 10 x).count 3 + 1) ≤
        3 * (L0 + r + m) - 2 := by omega
    have hD0_ge4 : 4 ≤ 6 * (Nat.digits 10 x).count 2 + 3 * (Nat.digits 10 x).count 3 + 1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · have h4 : 4 ^ (m + 1) ≤ 3 * (L0 + r + (m + 1)) - 2 := by
        have h1 : 4 ^ (m + 1) = 4 ^ m * 4 := by rw [pow_succ]
        have h2 : 4 ^ m * 4 ≤ 4 ^ m * (6 * (Nat.digits 10 x).count 2 + 3 * (Nat.digits 10 x).count 3 + 1) :=
          Nat.mul_le_mul_left _ hD0_ge4
        omega
      have := exp4_shifted_bound hL0 hr h4; omega
    · intro h64
      have h4 : 4 ^ (m + 3) ≤ 3 * (L0 + r + (m + 3)) - 2 := by
        have h1 : 4 ^ (m + 3) = 4 ^ m * 64 := by rw [pow_add]; ring
        have h2 : 4 ^ m * 64 ≤ 4 ^ m * (6 * (Nat.digits 10 x).count 2 + 3 * (Nat.digits 10 x).count 3 + 1) :=
          Nat.mul_le_mul_left _ h64
        omega
      have := exp4_shifted_bound hL0 hr h4; omega
    · intro h13
      by_contra hgt; push Not at hgt
      set q := Nat.log 4 L0
      have hmq : q ≤ m := by omega
      have hlog : L0 < 4 ^ (q + 1) := Nat.lt_pow_succ_log_self (by norm_num) L0
      have hm_le : m ≤ q := by
        have h4 : 4 ^ (m + 1) ≤ 3 * (L0 + r + (m + 1)) - 2 := by
          have h1 : 4 ^ (m + 1) = 4 ^ m * 4 := by rw [pow_succ]
          have h2 : 4 ^ m * 4 ≤ 4 ^ m * (6 * (Nat.digits 10 x).count 2 + 3 * (Nat.digits 10 x).count 3 + 1) :=
            Nat.mul_le_mul_left _ hD0_ge4
          omega
        have := exp4_shifted_bound hL0 hr h4; omega
      have hmeq : m = q := by omega
      rw [hmeq] at hub
      have h13q : 13 * 4 ^ q ≤ 3 * (L0 + r + q) - 2 := by
        have h2 : 4 ^ q * 13 ≤ 4 ^ q * (6 * (Nat.digits 10 x).count 2 + 3 * (Nat.digits 10 x).count 3 + 1) :=
          Nat.mul_le_mul_left _ h13
        omega
      have hlin : ∀ t, 3 ≤ t → 3 * t + 12 < 4 ^ t := by
        intro t ht; induction t with
        | zero => omega
        | succ t ih =>
          by_cases h3 : t = 2
          · subst h3; norm_num
          · have := ih (by omega); rw [pow_succ]; omega
      have hlin_q := hlin q hq3
      rw [pow_succ] at hlog
      omega
  by_cases hall : ∀ i < k, P i
  · have ⟨hk1, hk2, hk3⟩ := hm_bounds k le_rfl hall
    exact ⟨by omega, fun h => by have := hk2 h; omega, fun _ => by omega⟩
  · push Not at hall
    classical
    let m := Nat.find hall
    have hm_lt : m < k := (Nat.find_spec hall).1
    have hnotPm : ¬ P m := (Nat.find_spec hall).2
    have hP_lt : ∀ i < m, P i := fun i hi => by
      by_contra hni; exact Nat.find_min hall hi ⟨by omega, hni⟩
    have ⟨hle4_i, hD_i, hc2_i, hc3_i, hc1_pos⟩ := hprefix m (le_of_lt hm_lt) hP_lt
    have ⟨hm_le, hm_64, hm_13⟩ := hm_bounds m (le_of_lt hm_lt) hP_lt
    set xm := (rats^[2 * m]) x
    have hxm_norm : RatsNormal xm := rats_normal_iter hx (2 * m)
    have hxm_le4 : ∀ d ∈ Nat.digits 10 xm, d ≤ 4 := hle4_i m le_rfl
    have ⟨hxm_L, hxm_bal⟩ := hiter_bal m (le_of_lt hm_lt)
    change L xm = L x + m at hxm_L; change S xm = 3 * L xm + 1 at hxm_bal
    have hstep_m : ∀ j < k - m, AlignedPair ((rats^[2 * j]) xm) ∧ IsUniformAligned ((rats^[2 * j]) xm) := by
      intro j hj
      have hadd : (rats^[2 * j]) xm = (rats^[2 * (m + j)]) x := by
        simp only [xm]; rw [← Function.iterate_add_apply]; congr 1; omega
      rw [hadd]; exact hstep (m + j) (by omega)
    -- Stopping helpers at xm
    have hstop1 : isCreeper (rats (rats xm)) → k ≤ m + 1 := by
      intro hcr; by_contra hgt
      have ⟨hp1, _⟩ := hstep (m + 1) (by omega)
      rw [rats_iter_two_succ] at hp1; exact hp1.2.2.2 hcr
    have hstop2_A : ∀ M, 4 ≤ M →
        Nat.digits 10 (rats (rats xm)) = [4, 4, 4] ++ List.replicate M 3 ++ [1] →
        k ≤ m + 2 := by
      intro M hM hA; by_contra hgt
      have ⟨hp1, hu1⟩ := hstep (m + 1) (by omega); rw [rats_iter_two_succ] at hp1 hu1
      have hcr := shapeA_hits_creeper (rats_normal_iter hxm_norm 2) hp1.2.1 hp1.2.2.1 hu1 hA hM
      have ⟨hp2, _⟩ := hstep (m + 2) (by omega); rw [rats_iter_two_succ, rats_iter_two_succ] at hp2
      exact hp2.2.2.2 hcr
    have hstop3_B : ∀ M, 4 ≤ M →
        Nat.digits 10 (rats (rats xm)) = [5, 4] ++ List.replicate M 3 ++ [1] →
        k ≤ m + 3 := by
      intro M hM hB; by_contra hgt
      have ⟨hp1, hu1⟩ := hstep (m + 1) (by omega); rw [rats_iter_two_succ] at hp1 hu1
      have hA := shapeB_to_shapeA (rats_normal_iter hxm_norm 2) hp1.2.1 hp1.2.2.1 hu1 hB (by omega)
      have ⟨hp2, hu2⟩ := hstep (m + 2) (by omega); rw [rats_iter_two_succ, rats_iter_two_succ] at hp2 hu2
      have hcr := shapeA_hits_creeper (rats_normal_iter hxm_norm 4) hp2.2.1 hp2.2.2.1 hu2 hA hM
      have ⟨hp3, _⟩ := hstep (m + 3) (by omega); rw [rats_iter_two_succ, rats_iter_two_succ, rats_iter_two_succ] at hp3
      exact hp3.2.2.2 hcr
    have hstop3_C : ∀ M, 3 ≤ M →
        Nat.digits 10 (rats (rats xm)) = [5, 5] ++ List.replicate M 3 ++ [2, 1] →
        k ≤ m + 3 := by
      intro M hM hC; by_contra hgt
      have ⟨hp1, hu1⟩ := hstep (m + 1) (by omega); rw [rats_iter_two_succ] at hp1 hu1
      have hA := shapeC_to_shapeA (rats_normal_iter hxm_norm 2) hp1.2.1 hp1.2.2.1 hu1 hC hM
      have ⟨hp2, hu2⟩ := hstep (m + 2) (by omega); rw [rats_iter_two_succ, rats_iter_two_succ] at hp2 hu2
      have hcr := shapeA_hits_creeper (rats_normal_iter hxm_norm 4) hp2.2.1 hp2.2.2.1 hu2 hA (by omega)
      have ⟨hp3, _⟩ := hstep (m + 3) (by omega); rw [rats_iter_two_succ, rats_iter_two_succ, rats_iter_two_succ] at hp3
      exact hp3.2.2.2 hcr
    have hstop3_D : ∀ M, 3 ≤ M →
        Nat.digits 10 (rats (rats xm)) = [5, 4, 4] ++ List.replicate M 3 ++ [2, 1] →
        k ≤ m + 3 := by
      intro M hM hD; by_contra hgt
      have ⟨hp1, hu1⟩ := hstep (m + 1) (by omega); rw [rats_iter_two_succ] at hp1 hu1
      have hA := shapeD_to_shapeA (rats_normal_iter hxm_norm 2) hp1.2.1 hp1.2.2.1 hu1 hD hM
      have ⟨hp2, hu2⟩ := hstep (m + 2) (by omega); rw [rats_iter_two_succ, rats_iter_two_succ] at hp2 hu2
      have hcr := shapeA_hits_creeper (rats_normal_iter hxm_norm 4) hp2.2.1 hp2.2.2.1 hu2 hA (by omega)
      have ⟨hp3, _⟩ := hstep (m + 3) (by omega); rw [rats_iter_two_succ, rats_iter_two_succ, rats_iter_two_succ] at hp3
      exact hp3.2.2.2 hcr
    have ⟨hpm, hum⟩ := hstep m (by omega)
    have ⟨hL1, hS1⟩ := length_sum_of_le4 hxm_norm.2.1 hxm_norm.2.2 hxm_le4
    change L xm = _ at hL1; change S xm = _ at hS1
    set c1 := (Nat.digits 10 xm).count 1; set c2 := (Nat.digits 10 xm).count 2
    set c3 := (Nat.digits 10 xm).count 3
    by_cases hc1z : c1 = 0
    · have hm0 : m = 0 := by by_contra hne; have := hc1_pos (by omega); omega
      have hxm_L241 : 241 ≤ L xm := by omega
      have hk3 : k ≤ 3 := by
        by_cases hc3z : c3 = 0
        · have := hstop3_B (L xm - 2) (by omega)
            (c1_zero_eq0_to_shapeB hxm_norm hxm_L241 hxm_le4 hxm_bal hpm.2.1 hpm.2.2.1 hum hc1z hc3z)
          omega
        · have := hstop2_A (L xm - 3) (by omega)
            (c1_zero_ge1_to_shapeA hxm_norm hxm_L241 hxm_le4 hxm_bal hpm.2.1 hpm.2.2.1 hum hc1z (by omega))
          omega
      exact ⟨by omega, fun _ => by omega, fun _ => by omega⟩
    -- Core dichotomy at xm (now 1 ≤ c1): either k ≤ m + 2, OR (c2 = 0 ∧ c3 ∈ {c1, c1+1, c1+2} ∧ k ≤ m + 3)
    have hxm_stop : k ≤ m + 2 ∨ (c2 = 0 ∧ (c3 = c1 ∨ c3 = c1 + 1 ∨ c3 = c1 + 2) ∧ k ≤ m + 3) := by
      have hc1p : 1 ≤ c1 := by omega
      by_cases hlt : c3 < c1
      · left
        have hsub1b : c1 ≤ 2 * c2 + c3 := by
          change ¬ (c3 ≤ c1 + 1 ∧ 2 * c2 + c3 + 1 ≤ c1) at hnotPm; omega
        have ⟨hle4', hc1', hc3'⟩ := subcase1b_lt_to_case2 hxm_norm hxm_le4 hxm_bal hpm.2.1 hpm.2.2.1 hum hc1p hlt hsub1b
        by_contra hgt
        have ⟨hp1, hu1⟩ := hstep (m + 1) (by omega); rw [rats_iter_two_succ] at hp1 hu1
        have ⟨_, hbal1'⟩ := hiter_bal (m + 1) (by omega); rw [rats_iter_two_succ] at hbal1'
        have hnorm2 : RatsNormal (rats (rats xm)) := rats_normal_iter hxm_norm 2
        have ⟨hL2, hS2⟩ := length_sum_of_le4 hnorm2.2.1 hnorm2.2.2 hle4'
        have hL_rr : 242 ≤ L (rats (rats xm)) := by
          have h1 := hpm.2.2.1; change L (rats (rats xm)) = L xm + 1 at h1; omega
        have hcr := case2_hits_creeper hnorm2 hle4' hbal1' hp1.2.1 hp1.2.2.1 hu1 (by omega) (by omega) (by
          change L (rats (rats xm)) = _ at hL2; change S (rats (rats xm)) = _ at hS2
          change S (rats (rats xm)) = 3 * L (rats (rats xm)) + 1 at hbal1'; omega)
        have ⟨hp2, _⟩ := hstep (m + 2) (by omega); rw [rats_iter_two_succ, rats_iter_two_succ] at hp2
        exact hp2.2.2.2 hcr
      · by_cases heq1 : c3 = c1
        · by_cases hc2z : c2 = 0
          · right; exact ⟨hc2z, Or.inl heq1, hstop3_B (4 * c1 - 1) (by omega)
              (subcase1b_eq_zero_to_shapeB hxm_norm hxm_le4 hxm_bal hpm.2.1 hpm.2.2.1 hum hc1p heq1 hc2z)⟩
          · left; exact hstop2_A (4 * c1 + 2 * c2 - 2) (by omega)
              (subcase1b_eq_pos_to_shapeA hxm_norm hxm_le4 hxm_bal hpm.2.1 hpm.2.2.1 hum hc1p heq1 (by omega))
        · by_cases heq2 : c3 = c1 + 1
          · by_cases hc2z : c2 = 0
            · right; exact ⟨hc2z, Or.inr (Or.inl heq2), hstop3_C (4 * c1 - 1) (by omega)
                (subcase1b_succ_zero_to_shapeC hxm_norm hxm_le4 hxm_bal hpm.2.1 hpm.2.2.1 hum hc1p heq2 hc2z)⟩
            · left; have := hstop1 (case2_hits_creeper hxm_norm hxm_le4 hxm_bal hpm.2.1 hpm.2.2.1 hum hc1p (by omega) (by omega)); omega
          · by_cases ha6 : 2 ≤ 2 * c2 + c3 - c1 - 1
            · left; have := hstop1 (case2_hits_creeper hxm_norm hxm_le4 hxm_bal hpm.2.1 hpm.2.2.1 hum hc1p (by omega) ha6); omega
            · right; have hc2z : c2 = 0 := by omega
              have heq3 : c3 = c1 + 2 := by omega
              exact ⟨hc2z, Or.inr (Or.inr heq3), hstop3_D (4 * c1 - 1) (by omega)
                (case2_a6_eq1_to_shapeD hxm_norm hxm_le4 hxm_bal hpm.2.1 hpm.2.2.1 hum hc1p heq3 hc2z)⟩
    have hcase2_stop1 : 1 ≤ c1 → 2 ≤ 2 * c2 + c3 - c1 - 1 → c1 + 1 ≤ c3 → k ≤ m + 1 := fun hc1p ha6 hge =>
      hstop1 (case2_hits_creeper hxm_norm hxm_le4 hxm_bal hpm.2.1 hpm.2.2.1 hum hc1p hge ha6)
    have htight_m : ∀ D0, D0 ≤ 6 * (Nat.digits 10 x).count 2 + 3 * (Nat.digits 10 x).count 3 + 1 →
        c2 = 0 → (c3 = c1 ∨ c3 = c1 + 1 ∨ c3 = c1 + 2) →
        4 * D0 * 4 ^ m ≤ 3 * (L0 + r + m) + 28 := by
      intro D0 hD0 hc2z hc3_cases
      have hDm := hD_i m le_rfl
      change 3 * (L xm - 3 * c1) - 2 = _ at hDm
      have h1 : 4 * (3 * (L xm - 3 * c1) - 2) ≤ 3 * (L x + m) + 28 := by omega
      have h2 : 4 ^ m * D0 ≤ 4 ^ m * (6 * (Nat.digits 10 x).count 2 + 3 * (Nat.digits 10 x).count 3 + 1) :=
        Nat.mul_le_mul_left _ hD0
      have h3 : 4 * D0 * 4 ^ m = 4 * (4 ^ m * D0) := by ring
      omega
    have hpow_tight : ∀ t, 4 ^ t ≤ 3 * (L0 + r + t) + 28 → t ≤ Nat.log 4 L0 + 1 := by
      intro t ht
      by_contra hgt; push Not at hgt
      have hq : Nat.log 4 L0 + 2 ≤ t := by omega
      have hpow_ge : 4 ^ (Nat.log 4 L0 + 2) ≤ 4 ^ t := Nat.pow_le_pow_right (by norm_num) hq
      have hlt : L0 < 4 ^ (Nat.log 4 L0 + 1) := Nat.lt_pow_succ_log_self (by norm_num) L0
      have hq2 : 4 * (L0 + 1) ≤ 4 ^ (Nat.log 4 L0 + 2) := by rw [pow_succ]; omega
      have hlin2 : ∀ n, 4 ≤ n → 16 * n ≤ 4 ^ n := by
        intro n hn; induction n with
        | zero => omega
        | succ n ih =>
          by_cases hn4 : n < 4
          · have hn3 : n = 3 := by omega
            subst hn3; norm_num
          · have := ih (by omega); rw [pow_succ]; omega
      have h16t : 16 * t ≤ 4 ^ t := hlin2 t (by omega)
      omega
    have hk_main : k ≤ Nat.log 4 L0 + 2 := by
      rcases hxm_stop with hle2 | ⟨hc2z, hc3c, hle3⟩
      · omega
      · have ht := htight_m 4 (by omega) hc2z hc3c
        have h4m2 : 4 ^ (m + 2) ≤ 3 * (L0 + r + (m + 2)) + 28 := by
          have : 4 ^ (m + 2) = 4 * 4 * 4 ^ m := by rw [pow_add]; ring
          omega
        have := hpow_tight (m + 2) h4m2; omega
    refine ⟨hk_main, ?_, ?_⟩
    · intro h64
      rcases hxm_stop with hle2 | ⟨hc2z, hc3c, hle3⟩
      · have := hm_64 h64; omega
      · have ht := htight_m 64 h64 hc2z hc3c
        have h4m4 : 4 ^ (m + 4) ≤ 3 * (L0 + r + (m + 4)) + 28 := by
          have : 4 ^ (m + 4) = 4 * 64 * 4 ^ m := by rw [pow_add]; ring
          omega
        have := hpow_tight (m + 4) h4m4; omega
    · rintro (h13 | ⟨hc2_one, hc3_pos⟩)
      · rcases hxm_stop with hle2 | ⟨hc2z, hc3c, hle3⟩
        · have := hm_13 h13; omega
        · have ht := htight_m 13 h13 hc2z hc3c
          have hm2_le : m + 2 ≤ Nat.log 4 L0 := by
            by_contra hgt; push Not at hgt
            have hlog : L0 < 4 ^ (Nat.log 4 L0 + 1) := Nat.lt_pow_succ_log_self (by norm_num) L0
            have hpow_ge : 4 ^ (Nat.log 4 L0 + 1) ≤ 4 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h16 : 4 ^ (m + 2) = 16 * 4 ^ m := by rw [pow_add]; ring
            have hlin : ∀ n, 2 ≤ n → 3 * n + 40 < 4 * 4 ^ n := by
              intro n hn; induction n with
              | zero => omega
              | succ n ih =>
                by_cases h2 : n = 1
                · subst h2; norm_num
                · have := ih (by omega); rw [pow_succ]; omega
            by_cases hm2 : 2 ≤ m
            · have := hlin m hm2; omega
            · omega
          omega
      · rcases hxm_stop with hle2 | ⟨hc2z, hc3c, hle3⟩
        · by_cases hlt_m : m + 1 ≤ Nat.log 4 L0
          · omega
          · have hmeq : m = Nat.log 4 L0 := by omega
            have hDm := hD_i m le_rfl
            have hc3m := hc3_i m le_rfl
            have hc2m : c2 = 4 ^ m := by change (Nat.digits 10 xm).count 2 = _; rw [hc2_i m le_rfl, hc2_one]; simp
            have hlog : L0 < 4 ^ (Nat.log 4 L0 + 1) := Nat.lt_pow_succ_log_self (by norm_num) L0
            rw [pow_succ, ← hmeq] at hlog
            have hlin : ∀ t, 3 ≤ t → 6 * t + 30 < 4 ^ t := by
              intro t ht; induction t with
              | zero => omega
              | succ t ih =>
                by_cases h3 : t = 2
                · subst h3; norm_num
                · have := ih (by omega); rw [pow_succ]; omega
            have hlin_m := hlin m (by omega)
            change 3 * (L xm - 3 * c1) - 2 = _ at hDm
            change 4 ^ m * (Nat.digits 10 x).count 3 ≤ c3 at hc3m
            have h10 : 10 * 4 ^ m ≤ 3 * (L xm - 3 * c1) - 2 := by
              have h2 : 4 ^ m * 10 ≤ 4 ^ m * (6 * (Nat.digits 10 x).count 2 + 3 * (Nat.digits 10 x).count 3 + 1) :=
                Nat.mul_le_mul_left _ (by omega)
              omega
            have hc3_ge : 4 ^ m ≤ c3 := by
              have h2 : 4 ^ m * 1 ≤ 4 ^ m * (Nat.digits 10 x).count 3 := Nat.mul_le_mul_left _ hc3_pos
              omega
            have hc1p := hc1_pos (by omega)
            have hcase2 : c1 + 1 ≤ c3 := by omega
            have ha6 : 2 ≤ 2 * c2 + c3 - c1 - 1 := by omega
            have := hcase2_stop1 hc1p ha6 hcase2
            omega
        · have hc2m : c2 = 4 ^ m := by change (Nat.digits 10 xm).count 2 = _; rw [hc2_i m le_rfl, hc2_one]; simp
          have : 0 < 4 ^ m := Nat.pos_of_ne_zero (by positivity)
          omega

/-- Shifted max_dig <= 5 bound from any state x = rats y produced by a uniform gain step,
at shift r <= 4 (L x = L0 + r, 241 <= L0):
(1) k <= Nat.log 4 L0 + 2 always;
(2) if 44 <= c3(x) and c5(x) <= 33, then k <= Nat.log 4 L0. -/
lemma h1_max_le_5_from_succ {x y L0 r k : ℕ}
    (hx : RatsNormal x) (hy : RatsNormal y) (hLy : 2 ≤ L y)
    (hxy : x = rats y) (hLy1 : L x = L y + 1) (hSy1 : S x + 9 * L y = 2 * S y)
    (hL0 : 241 ≤ L0) (hr : r ≤ 4) (hLx : L x = L0 + r)
    (hbal : S x = 3 * L x + 1) (hle5 : ∀ d ∈ Nat.digits 10 x, d ≤ 5)
    (hstep : ∀ i < k, AlignedPair ((rats^[2 * i]) x) ∧ IsUniformAligned ((rats^[2 * i]) x)) :
    k ≤ Nat.log 4 L0 + 2 ∧
    (44 ≤ (Nat.digits 10 x).count 3 ∧ (Nat.digits 10 x).count 5 ≤ 33 → k ≤ Nat.log 4 L0) := by
  have hq3 : 3 ≤ Nat.log 4 L0 :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega : 4 ^ 3 ≤ L0)
  by_cases hc5_le : (Nat.digits 10 x).count 5 ≤ (Nat.digits 10 x).count 1
  · by_cases hk0 : k = 0
    · exact ⟨by omega, fun _ => by omega⟩
    have ⟨hp0, hu0⟩ := hstep 0 (by omega)
    simp only [Nat.mul_zero, Function.iterate_zero_apply] at hp0 hu0
    obtain ⟨x4, hx4_norm, hx4_L, hx4_S, hx4_le4, _, hx4_c2, hx4_c3, hrats_eq⟩ :=
      exists_le4_same_rats hx (by omega) hbal hle5 hc5_le hp0.2.1 hu0.1
    have hiter_eq : ∀ i, 1 ≤ i → (rats^[2 * i]) x4 = (rats^[2 * i]) x := by
      intro i hi
      have h2 : 2 * i = (2 * i - 1) + 1 := by omega
      rw [h2, Function.iterate_succ_apply, Function.iterate_succ_apply, hrats_eq]
    by_cases hcr4 : isCreeper x4
    · obtain ⟨m, hm⟩ := hcr4
      have hm_dig : Nat.digits 10 x4 = [4, 4, 4, 4] ++ List.replicate (m + 2) 3 ++ [2, 1] := by
        rw [hm]; apply Nat.digits_ofDigits 10 (by norm_num)
        · intro d hd; simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
            List.mem_replicate, or_false] at hd
          rcases hd with ((rfl | rfl | rfl | rfl) | ⟨_, rfl⟩) | (rfl | rfl) <;> omega
        · intro hne; simp
      have hL4 : L x4 = m + 8 := by unfold L; rw [hm_dig]; simp
      have hcr_rr : isCreeper (rats (rats x4)) := by
        have hbal4 : S x4 = 3 * L x4 + 1 := by omega
        have hL14 : L (rats x4) = L x4 := by rw [hrats_eq, hx4_L]; exact hp0.2.1
        have hL24 : L (rats (rats x4)) = L x4 + 1 := by rw [hrats_eq, hx4_L]; exact hp0.2.2.1
        have hu4 : IsUniformAligned x4 := ⟨by rw [hrats_eq, hx4_S]; exact hu0.1,
          by rw [hrats_eq, hx4_L]; exact hu0.2⟩
        have hc1_4 : (Nat.digits 10 x4).count 1 = 1 := by rw [hm_dig]; simp [List.count_replicate]
        have hc2_4 : (Nat.digits 10 x4).count 2 = 1 := by rw [hm_dig]; simp [List.count_replicate]
        have hc3_4 : (Nat.digits 10 x4).count 3 = m + 2 := by rw [hm_dig]; simp
        exact case2_hits_creeper hx4_norm hx4_le4 hbal4 hL14 hL24 hu4 (by omega) (by omega) (by omega)
      have hk1 : k ≤ 1 := by
        by_contra hgt
        have ⟨hp1, _⟩ := hstep 1 (by omega)
        rw [← hiter_eq 1 le_rfl] at hp1
        exact hp1.2.2.2 hcr_rr
      exact ⟨by omega, fun _ => by omega⟩
    · have hstep4 : ∀ i < k, AlignedPair ((rats^[2 * i]) x4) ∧ IsUniformAligned ((rats^[2 * i]) x4) := by
        intro i hi
        by_cases hi0 : i = 0
        · subst hi0
          simp only [Nat.mul_zero, Function.iterate_zero_apply]
          exact ⟨⟨by omega, by rw [hrats_eq, hx4_L]; exact hp0.2.1,
                  by rw [hrats_eq, hx4_L]; exact hp0.2.2.1, hcr4⟩,
                 ⟨by rw [hrats_eq, hx4_S]; exact hu0.1,
                  by rw [hrats_eq, hx4_L]; exact hu0.2⟩⟩
        · rw [hiter_eq i (by omega)]; exact hstep i hi
      have hD4 : 1 ≤ (Nat.digits 10 x4).count 2 + (Nat.digits 10 x4).count 3 := by
        by_cases hc5z : (Nat.digits 10 x).count 5 = 0
        · have hle4_x : ∀ d ∈ Nat.digits 10 x, d ≤ 4 := by
            intro d hd; have := hle5 d hd; by_contra hgt; have : d = 5 := by omega
            subst this; have := List.count_pos_iff.mpr hd; omega
          have hpos := rats_gain_c2_add_c3_pos_of_le4 hy hLy (by rw [← hxy]; exact hLy1)
            (by rw [← hxy]; exact hSy1) (by rw [← hxy]; exact hle4_x)
          rw [← hxy] at hpos; omega
        · omega
      have hres := h1_max_le_4_from_D_ge_4 hx4_norm hL0 hr (by omega) (by omega) hx4_le4 hD4 hstep4
      exact ⟨hres.1, fun ⟨hc3_44, _⟩ => hres.2.1 (by omega)⟩
  · -- c1(x) < c5(x)
    have hc5_gt : (Nat.digits 10 x).count 1 < (Nat.digits 10 x).count 5 := by omega
    have hiter_bal := balanced_iter hbal hstep
    have hpart2 : 44 ≤ (Nat.digits 10 x).count 3 ∧ (Nat.digits 10 x).count 5 ≤ 33 → k ≤ Nat.log 4 L0 := by
      rintro ⟨_, hc5_33⟩
      by_cases hk1 : k ≤ 1
      · omega
      have ⟨hp0, hu0⟩ := hstep 0 (by omega)
      simp only [Nat.mul_zero, Function.iterate_zero_apply] at hp0 hu0
      have h1 := max_eq5_gt_step hx (by omega) hbal hle5 hp0.2.1 hp0.2.2.1 hu0 hc5_gt
      have hc5_next : (Nat.digits 10 (rats (rats x))).count 5 = 0 := by
        have := h1.2.2.2.1; omega
      have hle4_1 : ∀ d ∈ Nat.digits 10 (rats (rats x)), d ≤ 4 := by
        intro d hd; have := h1.1 d hd; by_contra hgt; have : d = 5 := by omega
        subst this; have := List.count_pos_iff.mpr hd; omega
      have hstep1 : ∀ j < k - 1, AlignedPair ((rats^[2 * j]) (rats (rats x))) ∧
          IsUniformAligned ((rats^[2 * j]) (rats (rats x))) := by
        intro j hj
        have hadd : (rats^[2 * j]) (rats (rats x)) = (rats^[2 * (1 + j)]) x := by
          rw [show 2 * (1 + j) = 2 * j + 2 by omega, Function.iterate_add_apply]; rfl
        rw [hadd]; exact hstep (1 + j) (by omega)
      have hbal1 : S (rats (rats x)) = 3 * L (rats (rats x)) + 1 := balanced_step hp0.2.2.1 hu0 hbal
      have hk_rem : k - 1 ≤ 2 :=
        (max_le_4_c1_le_2_bound (rats_normal_iter hx 2) (by change 241 ≤ L (rats (rats x)); have h := hp0.2.2.1; change L (rats (rats x)) = L x + 1 at h; omega)
          hbal1 hle4_1 h1.2.2.1 hstep1).2 h1.2.1
      omega
    refine ⟨?_, hpart2⟩
    -- Part (1): D(x_1) >= 9 via rats_gain_has_one_and_consec, giving 13 * 4^i <= 3*(L0+r+i) + 25
    obtain ⟨hc1_x_pos, a, ha_pos, ha_mem, ha1_mem, ha_eq1⟩ :=
      rats_gain_has_one_and_consec hy hLy (by rw [← hxy]; exact hLy1) (by rw [← hxy]; exact hSy1)
    rw [← hxy] at hc1_x_pos ha_mem ha1_mem ha_eq1
    have hD1_ge9_of_pos : ∀ (h0 : 0 < k),
        1 ≤ (Nat.digits 10 (rats (rats x))).count 5 →
        9 ≤ L (rats (rats x)) - 3 * (Nat.digits 10 (rats (rats x))).count 5 ∧
        (Nat.digits 10 (rats (rats x))).count 1 = 2 := by
      intro h0 hc5_1_pos
      have ⟨hp0, hu0⟩ := hstep 0 h0
      simp only [Nat.mul_zero, Function.iterate_zero_apply] at hp0 hu0
      have h1 := max_eq5_gt_step hx (by omega) hbal hle5 hp0.2.1 hp0.2.2.1 hu0 hc5_gt
      have hLx1 : L (rats (rats x)) = L x + 1 := hp0.2.2.1
      have ⟨hLx_eq, hSx_eq⟩ := length_sum_of_le5 hx.2.1 hx.2.2 hle5
      change L x = _ at hLx_eq; change S x = _ at hSx_eq
      have hbound_x : 3 * ((Nat.digits 10 x).count 5 - (Nat.digits 10 x).count 1) ≤ L x - 2 := by
        have ha1_le5 : a + 1 ≤ 5 := hle5 (a + 1) ha1_mem
        have ha4 : a ≤ 4 := by omega
        interval_cases a
        · have := ha_eq1 rfl; omega
        · have : 0 < (Nat.digits 10 x).count 3 := List.count_pos_iff.mpr ha1_mem; omega
        · have : 0 < (Nat.digits 10 x).count 3 := List.count_pos_iff.mpr ha_mem; omega
        · have : 0 < (Nat.digits 10 x).count 4 := List.count_pos_iff.mpr ha_mem; omega
      have h1_c5 := h1.2.2.2.1
      have hc1_1 : (Nat.digits 10 (rats (rats x))).count 1 = 2 := h1.2.2.2.2.1 ⟨hc1_x_pos, by omega⟩
      exact ⟨by omega, hc1_1⟩
    let Q : ℕ → Prop := fun i =>
      (Nat.digits 10 ((rats^[2 * i]) x)).count 1 < (Nat.digits 10 ((rats^[2 * i]) x)).count 5
    have hQ_bound : ∀ m ≤ k, (∀ i < m, Q i) →
        (∀ i ≤ m, ∀ d ∈ Nat.digits 10 ((rats^[2 * i]) x), d ≤ 5) ∧
        (∀ i, 1 ≤ i → i ≤ m →
          1 ≤ (Nat.digits 10 ((rats^[2 * i]) x)).count 1 ∧
          (Nat.digits 10 ((rats^[2 * i]) x)).count 1 ≤ 2) ∧
        (∀ i, 1 ≤ i → i ≤ m → 1 ≤ (Nat.digits 10 ((rats^[2 * i]) x)).count 5 →
          i + 1 ≤ Nat.log 4 L0) := by
      intro m hm hQ
      have hle5_i : ∀ i ≤ m, ∀ d ∈ Nat.digits 10 ((rats^[2 * i]) x), d ≤ 5 := by
        intro i hi; induction i with
        | zero => simpa using hle5
        | succ i ih =>
          rw [rats_iter_two_succ]
          have ⟨hp, hu⟩ := hstep i (by omega)
          have ⟨hLi, hbi⟩ := hiter_bal i (by omega)
          exact (max_eq5_gt_step (rats_normal_iter hx (2 * i)) (by omega) hbi
            (ih (by omega)) hp.2.1 hp.2.2.1 hu (hQ i (by omega))).1
      have hc1_i : ∀ i, 1 ≤ i → i ≤ m →
          1 ≤ (Nat.digits 10 ((rats^[2 * i]) x)).count 1 ∧
          (Nat.digits 10 ((rats^[2 * i]) x)).count 1 ≤ 2 := by
        intro i hi1 him
        have hpred : i = (i - 1) + 1 := by omega
        rw [hpred, rats_iter_two_succ]
        have ⟨hp, hu⟩ := hstep (i - 1) (by omega)
        have ⟨hLi, hbi⟩ := hiter_bal (i - 1) (by omega)
        have hres := max_eq5_gt_step (rats_normal_iter hx (2 * (i - 1))) (by omega) hbi
          (hle5_i (i - 1) (by omega)) hp.2.1 hp.2.2.1 hu (hQ (i - 1) (by omega))
        exact ⟨hres.2.1, hres.2.2.1⟩
      have hD_grow : ∀ i, 1 ≤ i → i ≤ m → 1 ≤ (Nat.digits 10 ((rats^[2 * i]) x)).count 5 →
          13 * 4 ^ i ≤ 3 * (L ((rats^[2 * i]) x) - 3 * (Nat.digits 10 ((rats^[2 * i]) x)).count 5) + 25 ∧
          (Nat.digits 10 ((rats^[2 * i]) x)).count 1 = 2 := by
        intro i hi1 him hc5p
        induction i with
        | zero => omega
        | succ t ih =>
          by_cases ht0 : t = 0
          · subst ht0
            have h1eq : (rats^[2 * 1]) x = rats (rats x) := rfl
            rw [h1eq] at hc5p ⊢
            have ⟨h9, hc2⟩ := hD1_ge9_of_pos (by omega) hc5p
            exact ⟨by omega, hc2⟩
          · have ht_pos : 1 ≤ t := by omega
            have hQt : Q t := hQ t (by omega)
            have hc5t_pos : 1 ≤ (Nat.digits 10 ((rats^[2 * t]) x)).count 5 := by
              change (Nat.digits 10 ((rats^[2 * t]) x)).count 1 < _ at hQt; omega
            have ⟨hDt, hc1t⟩ := ih ht_pos (by omega) hc5t_pos
            have ⟨hp, hu⟩ := hstep t (by omega)
            have ⟨hLt, hbt⟩ := hiter_bal t (by omega)
            have ⟨hLt1, _⟩ := hiter_bal (t + 1) (by omega)
            have hres := max_eq5_gt_step (rats_normal_iter hx (2 * t)) (by omega) hbt
              (hle5_i t (by omega)) hp.2.1 hp.2.2.1 hu hQt
            have hc5_next := hres.2.2.2.1
            rw [← rats_iter_two_succ] at hc5_next
            have hc1_next : (Nat.digits 10 ((rats^[2 * (t + 1)]) x)).count 1 = 2 := by
              rw [rats_iter_two_succ]
              exact hres.2.2.2.2.1 ⟨by omega, by omega⟩
            have hpow : 13 * 4 ^ (t + 1) = 4 * (13 * 4 ^ t) := by rw [pow_succ]; ring
            have ⟨hL_eq, hS_eq⟩ := length_sum_of_le5 (rats_normal_iter hx (2 * t)).2.1
              (rats_normal_iter hx (2 * t)).2.2 (hle5_i t (by omega))
            change L ((rats^[2 * t]) x) = _ at hL_eq; change S ((rats^[2 * t]) x) = _ at hS_eq
            have hlb : 3 * (Nat.digits 10 ((rats^[2 * t]) x)).count 5 ≤ L ((rats^[2 * t]) x) + 3 := by omega
            have h4t : 4 ≤ 4 ^ t := Nat.le_self_pow (by omega) 4
            have hD_step : L ((rats^[2 * (t + 1)]) x) - 3 * (Nat.digits 10 ((rats^[2 * (t + 1)]) x)).count 5 =
                4 * (L ((rats^[2 * t]) x) - 3 * (Nat.digits 10 ((rats^[2 * t]) x)).count 5) + 25 := by omega
            exact ⟨by omega, hc1_next⟩
      refine ⟨hle5_i, hc1_i, ?_⟩
      intro i hi1 him hc5p
      have ⟨hDi, _⟩ := hD_grow i hi1 him hc5p
      have ⟨hLi, _⟩ := hiter_bal i (by omega)
      have h13 : 13 * 4 ^ i ≤ 3 * (L0 + r + i) + 25 := by omega
      by_contra hgt; push Not at hgt
      set q := Nat.log 4 L0
      have hlog : L0 < 4 ^ (q + 1) := Nat.lt_pow_succ_log_self (by norm_num) L0
      have hpow_ge : 4 ^ q ≤ 4 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hq4 : 4 ^ (q + 1) = 4 * 4 ^ q := by rw [pow_succ]; ring
      have hlin : ∀ n, 3 ≤ n → 3 * n + 37 < 4 ^ n := by
        intro n hn; induction n with
        | zero => omega
        | succ n ih =>
          by_cases h3 : n = 2
          · subst h3; norm_num
          · have := ih (by omega); rw [pow_succ]; omega
      have hlin_i := hlin i (by omega)
      omega
    by_cases hall : ∀ i < k, Q i
    · by_cases hk1 : k ≤ 1
      · omega
      have ⟨_, _, hbound⟩ := hQ_bound k le_rfl hall
      have hQlast := hall (k - 1) (by omega)
      change (Nat.digits 10 ((rats^[2 * (k - 1)]) x)).count 1 < _ at hQlast
      have := hbound (k - 1) (by omega) (by omega) (by omega)
      omega
    · push Not at hall
      classical
      let m := Nat.find hall
      have hm_lt : m < k := (Nat.find_spec hall).1
      have hnotQm : ¬ Q m := (Nat.find_spec hall).2
      have hQ_lt : ∀ i < m, Q i := fun i hi => by
        by_contra hni; exact Nat.find_min hall hi ⟨by omega, hni⟩
      have ⟨hle5_m, hc1_m, hbound_m⟩ := hQ_bound m (le_of_lt hm_lt) hQ_lt
      have hm_pos : 1 ≤ m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0] at hnotQm
        exact hnotQm (by simp only [Q, Nat.mul_zero, Function.iterate_zero_apply]; omega)
      have ⟨hc1_lo, hc1_hi⟩ := hc1_m m hm_pos le_rfl
      set xm := (rats^[2 * m]) x
      have hxm_norm : RatsNormal xm := rats_normal_iter hx (2 * m)
      have hxm_le5 : ∀ d ∈ Nat.digits 10 xm, d ≤ 5 := hle5_m m le_rfl
      have ⟨hxm_L, hxm_bal⟩ := hiter_bal m (le_of_lt hm_lt)
      change L xm = L x + m at hxm_L; change S xm = 3 * L xm + 1 at hxm_bal
      have hc5m_le : (Nat.digits 10 xm).count 5 ≤ (Nat.digits 10 xm).count 1 := by
        change ¬ ((Nat.digits 10 xm).count 1 < (Nat.digits 10 xm).count 5) at hnotQm; omega
      have hstep_m : ∀ j < k - m, AlignedPair ((rats^[2 * j]) xm) ∧ IsUniformAligned ((rats^[2 * j]) xm) := by
        intro j hj
        have hadd : (rats^[2 * j]) xm = (rats^[2 * (m + j)]) x := by
          simp only [xm]; rw [← Function.iterate_add_apply]; congr 1; omega
        rw [hadd]; exact hstep (m + j) (by omega)
      by_cases hc5m_zero : (Nat.digits 10 xm).count 5 = 0
      · have hxm_le4 : ∀ d ∈ Nat.digits 10 xm, d ≤ 4 := by
          intro d hd; have := hxm_le5 d hd; by_contra hgt; have : d = 5 := by omega
          subst this; have := List.count_pos_iff.mpr hd; omega
        have hk_rem : k - m ≤ 2 :=
          (max_le_4_c1_le_2_bound hxm_norm (by omega) hxm_bal hxm_le4 hc1_hi hstep_m).2 hc1_lo
        by_cases hm1 : m = 1
        · omega
        · have hQp := hQ_lt (m - 1) (by omega)
          change (Nat.digits 10 ((rats^[2 * (m - 1)]) x)).count 1 < _ at hQp
          have := hbound_m (m - 1) (by omega) (by omega) (by omega)
          omega
      · have hm_le : m + 1 ≤ Nat.log 4 L0 := hbound_m m hm_pos le_rfl (by change 1 ≤ (Nat.digits 10 xm).count 5; omega)
        have hk_rem : k - m ≤ 3 :=
          (h1_from_max_le5_le_c1 hxm_norm (by omega) hxm_bal hxm_le5 hc5m_le hstep_m).2 hc1_hi
        omega

/-- Complete proof of H1_plus5 for max_dig >= 6: k <= Nat.log 4 (L z) + 5. -/
lemma h1_plus5_from_max_ge_6 {z k : ℕ}
    (hz : RatsNormal z) (hL : 241 ≤ L z) (hbal : S z = 3 * L z + 1)
    (_hge6 : ∃ d ∈ Nat.digits 10 z, 6 ≤ d)
    (hstep : ∀ i < k, AlignedPair ((rats^[2 * i]) z) ∧ IsUniformAligned ((rats^[2 * i]) z)) :
    k ≤ Nat.log 4 (L z) + 5 := by
  have hq3 : 3 ≤ Nat.log 4 (L z) :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega : 4 ^ 3 ≤ L z)
  by_cases hk4 : k ≤ 4
  · omega
  have hiter_bal := balanced_iter hbal hstep
  have hshift : ∀ r, r < k →
      ∀ j < k - r, AlignedPair ((rats^[2 * j]) ((rats^[2 * r]) z)) ∧
        IsUniformAligned ((rats^[2 * j]) ((rats^[2 * r]) z)) := by
    intro r hr j hj
    rw [← Function.iterate_add_apply, show 2 * j + 2 * r = 2 * (r + j) by omega]
    exact hstep (r + j) (by omega)
  have hsucc_bound : ∀ r, 1 ≤ r → r ≤ 4 → r < k →
      (∀ d ∈ Nat.digits 10 ((rats^[2 * r]) z), d ≤ 5) →
      k - r ≤ Nat.log 4 (L z) + 2 ∧
      (44 ≤ (Nat.digits 10 ((rats^[2 * r]) z)).count 3 ∧
       (Nat.digits 10 ((rats^[2 * r]) z)).count 5 ≤ 33 → k - r ≤ Nat.log 4 (L z)) := by
    intro r hr1 hr4 hrk hle5_r
    have hpred : r = (r - 1) + 1 := by omega
    set xp := (rats^[2 * (r - 1)]) z
    set yp := rats xp
    set xr := (rats^[2 * r]) z
    have hxr_eq : xr = rats yp := by
      simp only [xr, yp, xp]; conv_lhs => rw [hpred, rats_iter_two_succ]
    have hxp_norm : RatsNormal xp := rats_normal_iter hz (2 * (r - 1))
    have hyp_norm : RatsNormal yp := rats_normal_of_pos hxp_norm.1
    have hxr_norm : RatsNormal xr := rats_normal_iter hz (2 * r)
    have ⟨hpp, hup⟩ := hstep (r - 1) (by omega)
    have ⟨hLp, _⟩ := hiter_bal (r - 1) (by omega)
    change L xp = L z + (r - 1) at hLp
    have ⟨hLr, hbr⟩ := hiter_bal r (by omega)
    have hLyp : L yp = L xp := hpp.2.1
    have hLxr : L xr = L yp + 1 := by
      have := hpp.2.2.1; change L (rats yp) = L xp + 1 at this; rw [hxr_eq]; omega
    have hSxr : S xr + 9 * L yp = 2 * S yp := by
      have := hup.2; change S (rats yp) + 9 * L xp = 2 * S yp at this; rw [hxr_eq]; omega
    exact h1_max_le_5_from_succ hxr_norm hyp_norm (by omega) hxr_eq hLxr hSxr hL hr4 hLr hbr hle5_r (hshift r hrk)
  by_cases hle5_1 : ∀ d ∈ Nat.digits 10 ((rats^[2 * 1]) z), d ≤ 5
  · have := (hsucc_bound 1 le_rfl (by omega) (by omega) hle5_1).1; omega
  push Not at hle5_1; obtain ⟨d1, hd1, hgt1⟩ := hle5_1
  by_cases hle5_2 : ∀ d ∈ Nat.digits 10 ((rats^[2 * 2]) z), d ≤ 5
  · have := (hsucc_bound 2 (by omega) (by omega) (by omega) hle5_2).1; omega
  push Not at hle5_2; obtain ⟨d2, hd2, hgt2⟩ := hle5_2
  by_cases hle5_3 : ∀ d ∈ Nat.digits 10 ((rats^[2 * 3]) z), d ≤ 5
  · have := (hsucc_bound 3 (by omega) (by omega) (by omega) hle5_3).1; omega
  push Not at hle5_3; obtain ⟨d3, hd3, hgt3⟩ := hle5_3
  have ⟨hp0, hu0⟩ := hstep 0 (by omega)
  simp only [Nat.mul_zero, Function.iterate_zero_apply] at hp0 hu0
  have ⟨hp1, hu1⟩ := hstep 1 (by omega)
  have h1eq : (rats^[2 * 1]) z = rats (rats z) := rfl
  rw [h1eq] at hp1 hu1
  have h2c1_x1 : 2 * (Nat.digits 10 (rats (rats z))).count 1 ≤ L (rats (rats z)) :=
    two_c1_le_L_of_succ hz hL hbal hp0 hu0 hp1 hu1
  set x1 := rats (rats z)
  set y1 := rats x1
  set x2 := rats y1
  have hx1_norm : RatsNormal x1 := rats_normal_iter hz 2
  have hy1_norm : RatsNormal y1 := rats_normal_of_pos hx1_norm.1
  have hx2_norm : RatsNormal x2 := rats_normal_iter hz 4
  have h2eq : (rats^[2 * 2]) z = x2 := rfl
  have h3eq : (rats^[2 * 3]) z = rats (rats x2) := rfl
  have h4eq : (rats^[2 * 4]) z = rats (rats (rats (rats x2))) := rfl
  have ⟨hLx1, hbal1⟩ := hiter_bal 1 (by omega)
  change L x1 = L z + 1 at hLx1
  change S x1 = 3 * L x1 + 1 at hbal1
  have ⟨hLx2, hbal2⟩ := hiter_bal 2 (by omega)
  rw [h2eq] at hLx2 hbal2
  have hLy1 : L y1 = L x1 := hp1.2.1
  have hSy1 : S y1 = 6 * L y1 + 2 := by have := hu1.1; change S y1 = 2 * S x1 at this; omega
  have hge3_y1 : ∀ d ∈ Nat.digits 10 y1, 3 ≤ d := by
    have hperm := (uniform_flat_perm hx1_norm hp1.2.1 hu1.1).2
    have hpair := pair_sum_ge_three_of_two_c1_le_L hx1_norm.2.1 hx1_norm.2.2 h2c1_x1
    intro d hd; have hd' := hperm.subset hd; rw [List.mem_map] at hd'
    obtain ⟨p, hp, rfl⟩ := hd'; exact hpair p hp
  have hLx2_y1 : L x2 = L y1 + 1 := by have := hp1.2.2.1; change L x2 = L x1 + 1 at this; omega
  have hSx2_y1 : S x2 + 9 * L y1 = 2 * S y1 := by have := hu1.2; change S x2 + 9 * L x1 = 2 * S y1 at this; omega
  have hc1_x2 : (Nat.digits 10 x2).count 1 ≤ 2 :=
    ge6_next_implies_c1_le_2_of_no_2 hy1_norm (by omega) hSy1 hge3_y1 hLx2_y1 hSx2_y1
      ⟨d2, hd2, by omega⟩
  have ⟨hp2, hu2⟩ := hstep 2 (by omega); rw [h2eq] at hp2 hu2
  have ⟨hp3, hu3⟩ := hstep 3 (by omega); rw [h3eq] at hp3 hu3
  have ⟨_, hle5_4, hc3_4, hc5_4⟩ :=
    parity_obstruction_of_c1_le_2 hx2_norm (by omega) hbal2 hc1_x2 hp2 hu2 hp3 hu3
      ⟨d3, hd3, by omega⟩
  rw [← h4eq] at hle5_4 hc3_4 hc5_4
  have hres4 := (hsucc_bound 4 (by omega) le_rfl (by omega) hle5_4).2 ⟨hc3_4, hc5_4⟩
  omega

/-- Top-level zero-sorry proof of H1_plus5 (k <= Nat.log 4 (L z) + 5). -/
theorem prove_H1_plus5 : H1_plus5 := by
  intro z k hzpos hzsort hzposd hL hbal hstep
  have hz : RatsNormal z := ⟨hzpos, hzsort, hzposd⟩
  have hstep' : ∀ i < k, AlignedPair ((rats^[2 * i]) z) ∧ IsUniformAligned ((rats^[2 * i]) z) := by
    intro i hi
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hstep i hi
    exact ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6⟩⟩
  by_cases hle5 : ∀ d ∈ Nat.digits 10 z, d ≤ 5
  · have := h1_from_max_le_5 hz hL hbal hle5 hstep'
    change k ≤ Nat.log 4 (Nat.digits 10 z).length + 4 at this
    omega
  · push Not at hle5
    obtain ⟨d, hd, hgt5⟩ := hle5
    exact h1_plus5_from_max_ge_6 hz hL hbal ⟨d, hd, by omega⟩ hstep'

end DevH1

theorem OMA.solution : OMA.R_oeis_a164338_R2_H2_R3_H2_R1.H1 := by
  unfold OMA.R_oeis_a164338_R2_H2_R3_H2_R1.H1
  exact DevH1.prove_H1_plus5
