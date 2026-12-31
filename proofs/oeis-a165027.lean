import OMAStatements.S_oeis_a165027

namespace Proof_S_oeis_a165027

open OMA.S_oeis_a165027
open Finset PowerSeries

/- The three families are from Kay and Downes-Ward, arXiv:2408.12257, Section 3.
   The subtraction can be verified uniformly by using the six cut positions
   from the ascending and descending digit lists. -/

/-- The sorted base-4 digit list in least-significant-first order. -/
private def word (a b c d : ℕ) : List ℕ :=
  List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 2 ++ List.replicate d 3

@[simp] private lemma length_word (a b c d : ℕ) : (word a b c d).length = a+b+c+d := by
  simp [word, Nat.add_assoc]

private lemma word_bound (a b c d k : ℕ) (hk : k ∈ word a b c d) : k < 4 := by
  simp [word,List.mem_replicate] at hk
  omega

private lemma word_sorted (a b c d : ℕ) : (word a b c d).Pairwise (· ≤ ·) := by
  simp [word,List.pairwise_append,List.pairwise_replicate,List.mem_replicate]
  grind

private lemma sort_eq_word (l : List ℕ) (hb : ∀ k ∈ l, k < 4) :
    l.insertionSort (· ≤ ·) = word (l.count 0) (l.count 1) (l.count 2) (l.count 3) := by
  apply List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _) (word_sorted ..)
  apply (List.perm_insertionSort _ _).trans
  apply List.perm_iff_count.mpr
  intro k
  by_cases hk : k < 4
  · interval_cases k <;> simp [word, List.count_replicate]
  · have hn : k ∉ l := fun h => hk (hb k h)
    have hw : k ∉ word (l.count 0) (l.count 1) (l.count 2) (l.count 3) :=
      fun h => hk (word_bound _ _ _ _ _ h)
    exact (List.count_eq_zero.mpr hn).trans (List.count_eq_zero.mpr hw).symm

private def val (l : List ℕ) : ℤ := Nat.ofDigits (4 : ℤ) l

private lemma val_cast (l : List ℕ) : val l = ((Nat.ofDigits (4 : ℕ) l : ℕ) : ℤ) := by
  simpa only [val, Nat.cast_ofNat] using (Nat.coe_ofDigits ℤ 4 l).symm

@[simp] private lemma val_cons (x : ℕ) (l : List ℕ) : val (x :: l) = x + 4 * val l := rfl

@[simp] private lemma val_append (l r : List ℕ) :
    val (l ++ r) = val l + 4 ^ l.length * val r := by
  simp only [val_cast,Nat.ofDigits_append]
  push_cast
  rfl

private lemma val_replicate (n x : ℕ) :
    3 * val (List.replicate n x) = x * (4 ^ n - 1) := by
  induction n with
  | zero => simp [val, Nat.ofDigits]
  | succ n ih =>
    rw [List.replicate_succ, val_cons, pow_succ]
    linear_combination 4 * ih

private lemma val_word (a b c d : ℕ) :
    3 * val (word a b c d) =
      3 * 4 ^ (a+b+c+d) - 4 ^ a - 4 ^ (a+b) - 4 ^ (a+b+c) := by
  simp only [word, val_append, List.length_append, List.length_replicate, pow_add]
  linear_combination val_replicate a 0 + 4 ^ a * val_replicate b 1 +
    4 ^ a * 4 ^ b * val_replicate c 2 + 4 ^ a * 4 ^ b * 4 ^ c * val_replicate d 3

private lemma val_word_rev (a b c d : ℕ) :
    3 * val (word a b c d).reverse = 4 ^ d + 4 ^ (d+c) + 4 ^ (d+c+b) - 3 := by
  simp only [word, List.reverse_append, List.reverse_replicate, val_append,
    List.length_replicate, pow_add]
  linear_combination val_replicate d 3 + 4 ^ d * val_replicate c 2 +
    4 ^ d * 4 ^ c * val_replicate b 1 + 4 ^ d * 4 ^ c * 4 ^ b * val_replicate a 0

/-- Take the smaller member of each pair `(i, n - i)` and arrange the three results
    in increasing order. Here `a`, `b`, and `c` are the cuts of the ascending list. -/
private def cuts (n a b c : ℕ) : ℕ × ℕ × ℕ :=
  if 2*c ≤ n then (a,b,c)
  else if 2*b ≤ n then
    if n-c ≤ a then (n-c,a,b)
    else if n-c ≤ b then (a,n-c,b)
    else (a,b,n-c)
  else if 2*a ≤ n then
    if a ≤ n-c then (a,n-c,n-b)
    else if a ≤ n-b then (n-c,a,n-b)
    else (n-c,n-b,a)
  else (n-c,n-b,n-a)

private def pairedPowers (n a b c : ℕ) : ℤ :=
  4 ^ a + 4 ^ b + 4 ^ c + 4 ^ (n-a) + 4 ^ (n-b) + 4 ^ (n-c)

private lemma cuts_spec (n a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hcn : c ≤ n) :
    let (s,t,u) := cuts n a b c
    s ≤ t ∧ t ≤ u ∧ 2*u ≤ n ∧ pairedPowers n s t u = pairedPowers n a b c := by
  have h₁ : n - (n-a) = a := by omega
  have h₂ : n - (n-b) = b := by omega
  have h₃ : n - (n-c) = c := by omega
  unfold cuts
  split_ifs <;> dsimp <;>
    refine ⟨by omega, by omega, by omega, ?_⟩ <;>
    simp only [pairedPowers, h₁,h₂,h₃] <;> ring

private def changeHead (f : ℕ → ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: l => f x :: l

@[simp] private lemma length_changeHead (f : ℕ → ℕ) (l : List ℕ) :
    (changeHead f l).length = l.length := by cases l <;> rfl

private lemma val_bump (l : List ℕ) (h : l ≠ []) :
    val (changeHead (·+1) l) = val l + 1 := by
  cases l <;> simp_all [changeHead, add_right_comm]

private lemma val_drop (l : List ℕ) (h : l ≠ []) (hpos : 0 < l.headD 0) :
    val (changeHead (·-1) l) = val l - 1 := by
  cases l <;> simp_all [changeHead]
  omega

/-- The cuts `s ≤ t ≤ u` describe the column differences. The first block
    has a borrow out and the second block starts where that borrow is cleared.
    The two head changes account for the start and end of the borrow. -/
private def output (n s t u : ℕ) : List ℕ :=
  changeHead (·+1) (word s (t-s) (u-t) (n-2*u)) ++
    changeHead (·-1) (word 0 (u-t) (t-s) s)

private lemma head_replicate_append (k d : ℕ) (l : List ℕ) :
    ((List.replicate k d) ++ l).headD 0 = if k = 0 then l.headD 0 else d := by
  cases k <;> simp [List.replicate_succ]

private lemma head_word (a b c d : ℕ) :
    (word a b c d).headD 0 =
      if a ≠ 0 then 0 else if b ≠ 0 then 1 else if c ≠ 0 then 2 else if d ≠ 0 then 3 else 0 := by
  simp only [word,List.append_assoc,head_replicate_append,ite_not]
  cases d <;> simp [List.replicate_succ]

private lemma output_length (n s t u : ℕ) (hst : s ≤ t) (htu : t ≤ u) (hun : 2*u ≤ n) :
    (output n s t u).length = n := by
  simp only [output, List.length_append, length_changeHead, length_word]
  omega

private lemma output_val (n s t u : ℕ) (hst : s ≤ t) (htu : t ≤ u)
    (hun : 2*u ≤ n) (hu : 0 < u) :
    3 * val (output n s t u) = 3 * 4 ^ n + 3 - pairedPowers n s t u := by
  let l := word s (t-s) (u-t) (n-2*u)
  let r := word 0 (u-t) (t-s) s
  have hl : l.length = n-u := by simp [l]; omega
  have hr : r.length = u := by simp [r]; omega
  have hlne : l ≠ [] := by intro h; simp [h] at hl; omega
  have hrne : r ≠ [] := by intro h; simp [h] at hr; omega
  have hrpos : 0 < r.headD 0 := by
    dsimp [r]
    rw [head_word]
    split_ifs <;> omega
  have e₁ : 3 * val l = 3 * 4 ^ (n-u) - 4 ^ s - 4 ^ t - 4 ^ u := by
    simpa only [show s+(t-s) = t by omega, show t+(u-t) = u by omega,
      show u+(n-2*u) = n-u by omega] using val_word s (t-s) (u-t) (n-2*u)
  have e₂ : 3 * val r = 3 * 4 ^ u - 1 - 4 ^ (u-t) - 4 ^ (u-s) := by
    simpa only [zero_add, show (u-t)+(t-s) = u-s by omega, show u-s+s = u by omega,
      pow_zero] using val_word 0 (u-t) (t-s) s
  change 3 * val (changeHead (·+1) l ++ changeHead (·-1) r) = _
  rw [val_append, length_changeHead, hl, val_bump l hlne, val_drop r hrne hrpos]
  unfold pairedPowers
  -- Rewrite only the three powers involving the upper part of the word.
  have p (k : ℕ) (hk : k ≤ u) :
      (4 : ℤ) ^ (n-u) * 4 ^ (u-k) = 4 ^ (n-k) := by
    rw [← pow_add, show n-u+(u-k)=n-k by omega]
  have p₀ : (4 : ℤ) ^ (n-u) * 4 ^ u = 4 ^ n := by rw [← pow_add, show n-u+u=n by omega]
  linear_combination e₁ + 4 ^ (n-u) * e₂ + 3 * p₀ - p t htu - p s (by omega)


private lemma lower_head (n s t u : ℕ) (htu : t ≤ u) (hu : 0 < u) :
    (word s (t-s) (u-t) (n-2*u)).headD 0 =
      if s ≠ 0 then 0 else if t ≠ 0 then 1 else 2 := by
  rw [head_word]
  split_ifs <;> omega

private lemma upper_head (s t u : ℕ) (hst : s ≤ t) (htu : t ≤ u) (hu : 0 < u) :
    (word 0 (u-t) (t-s) s).headD 0 =
      if t < u then 1 else if s < t then 2 else 3 := by
  rw [head_word]
  split_ifs <;> omega

private lemma bound_changeHead (l : List ℕ) (f : ℕ → ℕ)
    (hl : ∀ k ∈ l, k < 4) (hf : f (l.headD 0) < 4) :
    ∀ k ∈ changeHead f l, k < 4 := by
  cases l <;> simp_all [changeHead]

private lemma output_bound (n s t u : ℕ) (hst : s ≤ t) (htu : t ≤ u) (hu : 0 < u) :
    ∀ k ∈ output n s t u, k < 4 := by
  intro k hk
  simp only [output, List.mem_append] at hk
  rcases hk with hk | hk
  · refine bound_changeHead _ _ (fun j hj => word_bound _ _ _ _ j hj) ?_ k hk
    rw [lower_head n s t u htu hu]
    split_ifs <;> decide
  · refine bound_changeHead _ _ (fun j hj => word_bound _ _ _ _ j hj) ?_ k hk
    rw [upper_head s t u hst htu hu]
    split_ifs <;> decide

private def hit (i k : ℕ) : ℤ := if i = k then 1 else 0

private lemma count_changeHead (l : List ℕ) (f : ℕ → ℕ) (k : ℕ) (hl : l ≠ []) :
    (List.count k (changeHead f l) : ℤ) =
      (l.count k : ℤ) + hit (f (l.headD 0)) k - hit (l.headD 0) k := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    simp only [changeHead, List.count_cons, List.headD_cons, hit, beq_iff_eq]
    split <;> split <;> simp <;> omega

private def sameCounts (a b c d : ℕ) (l : List ℕ) : Prop :=
  (l.count 0 : ℤ) = a ∧ (l.count 1 : ℤ) = b ∧ (l.count 2 : ℤ) = c ∧ (l.count 3 : ℤ) = d

/-- The unadjusted counts plus the two corrections from borrowing. -/
private def compatible (a b c d n s t u : ℕ) : Prop :=
  let l := if s ≠ 0 then 0 else if t ≠ 0 then 1 else 2
  let r := if t < u then 1 else if s < t then 2 else 3
  let change := fun k => hit (l+1) k - hit l k + hit (r-1) k - hit r k
  (a : ℤ) = s + change 0 ∧
  (b : ℤ) = (u : ℤ)-s + change 1 ∧
  (c : ℤ) = (u : ℤ)-s + change 2 ∧
  (d : ℤ) = s + (n - 2*u : ℕ) + change 3

private lemma matches_iff (a b c d n s t u : ℕ) (hst : s ≤ t) (htu : t ≤ u)
    (hu : 0 < u) :
    sameCounts a b c d (output n s t u) ↔ compatible a b c d n s t u := by
  let l := word s (t-s) (u-t) (n-2*u)
  let r := word 0 (u-t) (t-s) s
  have hlne : l ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [l] at this
    omega
  have hrne : r ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [r] at this
    omega
  have e₁ := lower_head n s t u htu hu
  have e₂ := upper_head s t u hst htu hu
  change l.headD 0 = _ at e₁
  change r.headD 0 = _ at e₂
  change sameCounts a b c d (changeHead (·+1) l ++ changeHead (·-1) r) ↔ _
  unfold sameCounts compatible
  simp only [List.count_append, Nat.cast_add, count_changeHead l _ _ hlne,
    count_changeHead r _ _ hrne, e₁, e₂]
  dsimp only [l,r]
  simp only [word, List.count_append, List.count_replicate, Nat.reduceBEq,
    Bool.false_eq_true, if_true, if_false, Nat.cast_zero, add_zero, zero_add,
    Nat.cast_sub htu, Nat.cast_sub hst]
  omega

private abbrev classified (a b c d : ℕ) : Prop :=
  b = c ∧ ((0 < a ∧ a ≤ d ∧ d < a+b) ∨ (a = 0 ∧ 0 < b ∧ b = d))


set_option maxHeartbeats 4000000 in
private lemma classify_cuts (a b c d : ℕ) :
    let n := a+b+c+d
    let (s,t,u) := cuts n a (a+b) (a+b+c)
    ((0 < u ∧ compatible a b c d n s t u) ↔ classified a b c d) ∧
      (classified a b c d → 0 < t) := by
  dsimp only
  unfold cuts
  split_ifs <;> dsimp only <;> constructor
  all_goals try (unfold classified; omega)
  all_goals
    unfold compatible classified
    dsimp only
    split_ifs <;> norm_num [hit] <;> omega

private def encode (a b c d : ℕ) : ℕ :=
  Nat.ofDigits 4 (word a b c d) - Nat.ofDigits 4 (word a b c d).reverse

private lemma difference (a b c d : ℕ) :
    3 * (val (word a b c d) - val (word a b c d).reverse) =
      3 * 4 ^ (a+b+c+d) + 3 - pairedPowers (a+b+c+d) a (a+b) (a+b+c) := by
  unfold pairedPowers
  rw [show a+b+c+d-a = d+c+b by omega, show a+b+c+d-(a+b)=d+c by omega,
    show a+b+c+d-(a+b+c)=d by omega]
  linear_combination val_word a b c d - val_word_rev a b c d

private lemma cuts_data (a b c d s t u : ℕ)
    (h : cuts (a+b+c+d) a (a+b) (a+b+c) = (s,t,u)) :
    s ≤ t ∧ t ≤ u ∧ 2*u ≤ a+b+c+d ∧
      pairedPowers (a+b+c+d) s t u = pairedPowers (a+b+c+d) a (a+b) (a+b+c) := by
  have e := cuts_spec (a+b+c+d) a (a+b) (a+b+c) (by omega) (by omega) (by omega)
  rw [h] at e
  exact e

private lemma encode_output (a b c d s t u : ℕ)
    (h : cuts (a+b+c+d) a (a+b) (a+b+c) = (s,t,u)) (hu : 0 < u) :
    encode a b c d = Nat.ofDigits 4 (output (a+b+c+d) s t u) := by
  obtain ⟨hst,htu,hun,hp⟩ := cuts_data a b c d s t u h
  have e := output_val (a+b+c+d) s t u hst htu hun hu
  rw [hp] at e
  have f := difference a b c d
  simp only [val_cast] at e f
  unfold encode
  omega

private lemma encode_zero (a b c d s t u : ℕ)
    (h : cuts (a+b+c+d) a (a+b) (a+b+c) = (s,t,u)) (hu : u = 0) :
    encode a b c d = 0 := by
  obtain ⟨hst,htu,_,hp⟩ := cuts_data a b c d s t u h
  have f := difference a b c d
  rw [← hp, show s=0 by omega, show t=0 by omega, hu] at f
  simp only [pairedPowers, Nat.sub_zero, pow_zero, val_cast] at f
  unfold encode
  omega

private lemma changed_last (l : List ℕ) (hl : ∀ k ∈ l, 0 < k)
    (he : ∃ k ∈ l, 2 ≤ k) (hn : changeHead (·-1) l ≠ []) :
    (changeHead (·-1) l).getLast hn ≠ 0 := by
  cases l with
  | nil => exact False.elim (hn rfl)
  | cons x xs =>
    cases xs with
    | nil =>
      simp [changeHead] at he ⊢
      omega
    | cons y ys =>
      simp only [changeHead, List.getLast_cons_cons]
      exact Nat.ne_of_gt (hl _ (List.mem_cons_of_mem _ (List.getLast_mem _)))

private lemma output_last (n s t u : ℕ) (htu : t ≤ u) (ht : 0 < t)
    (hn : output n s t u ≠ []) : (output n s t u).getLast hn ≠ 0 := by
  let r := word 0 (u-t) (t-s) s
  have hr : changeHead (·-1) r ≠ [] := by
    intro hh
    have e := congrArg List.length hh
    simp [r] at e
    omega
  unfold output at hn ⊢
  rw [List.getLast_append_of_ne_nil hn hr]
  apply changed_last r _ _ hr
  · intro k hk
    simp only [r,word,List.replicate_zero,List.nil_append,List.mem_append,List.mem_replicate] at hk
    omega
  · by_cases hs : s = 0
    · exact ⟨2, by simp [r,word,hs,Nat.ne_of_gt ht], by decide⟩
    · exact ⟨3, by simp [r,word,hs], by decide⟩

private lemma counts_sort {l : List ℕ} (hb : ∀ k ∈ l, k < 4) {a b c d : ℕ}
    (h : sameCounts a b c d l) : l.insertionSort (· ≤ ·) = word a b c d := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h
  rw [sort_eq_word l hb, show l.count 0 = a by omega, show l.count 1 = b by omega,
    show l.count 2 = c by omega, show l.count 3 = d by omega]

private lemma encoded_fixed (a b c d : ℕ) (hc : classified a b c d) :
    let m := encode a b c d
    m ≠ 0 ∧ sameCounts a b c d (Nat.digits 4 m) ∧
      (Nat.digits 4 m).length = a+b+c+d ∧ kaprekar m = m := by
  generalize h : cuts (a+b+c+d) a (a+b) (a+b+c) = k
  rcases k with ⟨s,t,u⟩
  have hclass := classify_cuts a b c d
  dsimp only at hclass
  rw [h] at hclass
  obtain ⟨hu,hco⟩ := hclass.1.mpr hc
  have ht := hclass.2 hc
  obtain ⟨hst,htu,hun,_⟩ := cuts_data a b c d s t u h
  have hb := output_bound (a+b+c+d) s t u hst htu hu
  have he := encode_output a b c d s t u h hu
  have hd : Nat.digits 4 (encode a b c d) = output (a+b+c+d) s t u := by
    rw [he, Nat.digits_ofDigits 4 (by decide) _ hb (output_last _ _ _ _ htu ht)]
  have hl := output_length (a+b+c+d) s t u hst htu hun
  have hm : encode a b c d ≠ 0 := by
    intro hz
    simp [hz, ← hd] at hl
    have : 0 < a+b+c+d := by unfold classified at hc; omega
    omega
  have hmch := (matches_iff a b c d (a+b+c+d) s t u hst htu hu).mpr hco
  have hs := counts_sort hb hmch
  refine ⟨hm, ?_, ?_, ?_⟩
  · simpa only [hd] using hmch
  · simpa only [hd] using hl
  · unfold kaprekar
    rw [hd, hs]
    rfl

private lemma fixed_encoded (m : ℕ) (hm : m ≠ 0) (hf : kaprekar m = m) :
    let l := Nat.digits 4 m
    let a := l.count 0
    let b := l.count 1
    let c := l.count 2
    let d := l.count 3
    classified a b c d ∧ encode a b c d = m ∧ l.length = a+b+c+d := by
  let l := Nat.digits 4 m
  let a := l.count 0
  let b := l.count 1
  let c := l.count 2
  let d := l.count 3
  have hb : ∀ k ∈ l, k < 4 := fun k hk => Nat.digits_lt_base (by decide) hk
  have hs : l.insertionSort (· ≤ ·) = word a b c d := sort_eq_word l hb
  have hl : l.length = a+b+c+d := by
    simpa using congrArg List.length hs
  have he : encode a b c d = m := by
    unfold kaprekar at hf
    change Nat.ofDigits 4 (l.insertionSort (· ≤ ·)) -
      Nat.ofDigits 4 (l.insertionSort (· ≤ ·)).reverse = m at hf
    rw [hs] at hf
    exact hf
  generalize h : cuts (a+b+c+d) a (a+b) (a+b+c) = k
  rcases k with ⟨s,t,u⟩
  have hu : 0 < u := by
    by_contra hn
    exact hm (he.symm.trans (encode_zero a b c d s t u h (by omega)))
  obtain ⟨hst,htu,hun,_⟩ := cuts_data a b c d s t u h
  have hclass := classify_cuts a b c d
  dsimp only at hclass
  rw [h] at hclass
  refine ⟨hclass.1.mp ⟨hu, ?_⟩, he, hl⟩
  apply (matches_iff a b c d (a+b+c+d) s t u hst htu hu).mp
  have heo := encode_output a b c d s t u h hu
  have e : l = output (a+b+c+d) s t u := by
    apply Nat.ofDigits_inj_of_len_eq (by decide)
      (hl.trans (output_length _ _ _ _ hst htu hun).symm) hb (output_bound _ _ _ _ hst htu hu)
    change Nat.ofDigits 4 (Nat.digits 4 m) = _
    rw [Nat.ofDigits_digits, ← he, heo]
  rw [← e]
  exact ⟨rfl,rfl,rfl,rfl⟩

-- The counts of ones and twos agree. It suffices to count triples
-- (number of zeros, number of ones, number of threes), with the
-- all-zero triple reserved for the single-digit number 0.
private abbrev Triple := ℕ × ℕ × ℕ
private def params (n : ℕ) : Finset Triple :=
  (range (n+1) ×ˢ range (n+1) ×ˢ range (n+1)).filter fun p =>
    (n=1 ∧ p.1+p.2.1+p.2.2=0) ∨
    (p.1+2*p.2.1+p.2.2=n ∧ classified p.1 p.2.1 p.2.1 p.2.2)

private lemma mem_params (n a b d : ℕ) : (a,b,d) ∈ params n ↔
    (n=1 ∧ a+b+d=0) ∨ (a+2*b+d=n ∧ classified a b b d) := by
  simp only [params,mem_filter,mem_product,mem_range]
  omega

private lemma countParams (n : ℕ) : a n = (params n).card := by
  have spec (x y z : ℕ) (h : (x,y,z) ∈ params n) :
      let m := encode x y y z
      numDigits m = n ∧ kaprekar m = m ∧ sameCounts x y y z (Nat.digits 4 m) := by
    rcases (mem_params ..).mp h with ⟨rfl,q⟩|⟨rfl,k⟩
    · obtain ⟨rfl,rfl,rfl⟩ : x=0 ∧ y=0 ∧ z=0 := by omega
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨f,c,l,e⟩ := encoded_fixed _ _ _ _ k
    exact ⟨by rw [numDigits,if_neg f,l];omega,e,c⟩
  symm
  rw [a]
  apply card_bij (fun p _ => encode p.1 p.2.1 p.2.1 p.2.2)
  · rintro ⟨x,y,z⟩ h
    obtain ⟨d,e,_⟩ := spec x y z h
    refine mem_filter.mpr ⟨mem_range.mpr ?_,d,e⟩
    by_cases u : encode x y y z = 0
    · simp [u,pow_pos]
    exact (Nat.digits_length_le_iff (by decide) _).mp (le_of_eq ((if_neg u).symm.trans d))
  · rintro ⟨x,y,z⟩ h ⟨p,q,r⟩ k e
    have c := (spec x y z h).2.2
    have b := (spec p q r k).2.2
    change encode x y y z = encode p q q r at e
    rw [e] at c
    unfold sameCounts at c b
    exact Prod.ext (by dsimp;omega) (Prod.ext (by dsimp;omega) (by dsimp;omega))
  intro m h
  obtain ⟨_,d,e⟩ := mem_filter.mp h
  by_cases u : m=0
  · subst m
    exact ⟨(0,0,0),(mem_params ..).mpr (Or.inl ⟨d.symm,rfl⟩),rfl⟩
  rw [numDigits,if_neg u] at d
  obtain ⟨⟨b,c⟩,f,l⟩ := fixed_encoded m u e
  rw [← b] at f l
  exact ⟨(_,_,_),(mem_params ..).mpr (Or.inr ⟨by omega,rfl,c⟩),f⟩

-- Adding one 1, one 2 and one 3 gives all parameters of size n+3
-- except those with equally many zeros and threes.
private lemma shift (n : ℕ) (h : 2 ≤ n) :
    a (n+3) = a n + if n%2 = 1 then (n+1)/2 else 0 := by
  rw [countParams,countParams]
  let old (p : Triple) := p.1 < p.2.2
  let dec : DecidablePred old := fun _ => by unfold old; infer_instance
  rw [← card_filter_add_card_filter_not old]
  congr 1
  · symm
    apply card_bij (fun p _ => (p.1,p.2.1+1,p.2.2+1))
    · rintro ⟨x,y,z⟩ e
      simp only [mem_filter,old,mem_params,classified,true_and] at e ⊢
      omega
    · rintro ⟨x,y,z⟩ _ ⟨x',y',z'⟩ _ e
      simpa using e
    rintro ⟨x,y,z⟩ u
    simp only [mem_filter,old,mem_params,classified,true_and] at u
    refine ⟨(x,y-1,z-1),?_,?_⟩ <;> simp only [mem_params,classified,true_and,Prod.mk.injEq] <;> omega
  rw [← card_range (if n%2=1 then (n+1)/2 else 0)]
  symm
  apply card_bij (fun i _ => (i+1,(n+1)/2-i,i+1))
  · intro i hi
    simp only [mem_range,mem_filter,old,mem_params,classified,true_and] at hi ⊢
    split at hi <;> omega
  · exact fun _ _ _ _ e => Nat.succ.inj (congrArg Prod.fst e)
  rintro ⟨x,y,z⟩ u
  simp only [mem_filter,old,mem_params,classified,true_and] at u
  refine ⟨x-1,?_,?_⟩
  · rw [mem_range]
    split <;> omega
  simp only [Prod.mk.injEq]
  omega

private lemma recA (n : ℕ) (hn : 8 < n) : (a n : ℤ) =
    2*a (n-2) + a (n-3) - a (n-4) - 2*a (n-5) + a (n-7) := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+7 := ⟨n-7,by omega⟩
  have e := shift k (by omega)
  have f := shift (k+2) (by omega)
  have g := shift (k+4) (by omega)
  rw [show k+7-2=k+5 by omega,show k+7-3=k+4 by omega,show k+7-4=k+3 by omega,
    show k+7-5=k+2 by omega,show k+7-7=k by omega]
  simp only [Nat.add_assoc,Nat.reduceAdd] at f g
  split_ifs at * <;> omega

end Proof_S_oeis_a165027

open Proof_S_oeis_a165027 OMA.S_oeis_a165027 PowerSeries in
set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a165027.main := by
  refine ⟨recA,?_⟩
  have t := recA
  have h : a 0=0 ∧ a 1=1 ∧ a 2=0 ∧ a 3=1 ∧ a 4=1 ∧ a 5=0 ∧ a 6=3 ∧ a 7=1 ∧ a 8=3 := by
    simp only [countParams]
    decide +kernel
  generalize a = f at h t ⊢
  ring_nf
  ext n
  by_cases hn : n ≤ 8
  · interval_cases n <;>
      simp [h,coeff_X,coeff_X_pow,coeff_mul_X_pow',-eq_intCast,← map_ofNat C]
  simp (disch := omega) [coeff_X,coeff_X_pow,coeff_mul_X_pow',if_neg,if_pos,-eq_intCast,← map_ofNat C]
  linear_combination -(t n (by omega))
