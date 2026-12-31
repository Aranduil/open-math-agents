import OMAStatements.S_oeis_a209862

/-! Rank reversal for binary tree codes, as for the companion entry A209861: the leading ones of a
code record the Hamming weight, and at fixed weight the remaining blocks compare in reverse input
order. So complementing the bits of a row reverses the ranks, i.e. A209861 commutes with A054429.
A209861 is a bijection of the natural numbers, hence its inverse A209862 commutes with A054429
too. -/

namespace RowReflection862
open OMA.S_oeis_a209862

-- Peel off the first zero after the initial run of ones. This makes the
-- remaining block map directly order reversing on words of equal length.
def rest : List Bool → List Bool
  | [] => []
  | true :: s => false :: rest s
  | false :: s => true :: false :: rest s

theorem fold_code (w s : List Bool) :
    w.foldl putBit s ++ [false] =
      List.replicate (w.count true) true ++ s ++ false :: rest w := by
  induction w generalizing s with
  | nil => simp [rest]
  | cons b w ih =>
    cases b <;> simp [List.foldl, ih, putBit, rest, List.replicate_succ', List.append_assoc]

theorem rest_order (u v : List Bool) (h : u.length = v.length) :
    rest u < rest v ↔ v < u := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons b u ih =>
    cases v with
    | nil => simp at h
    | cons c v =>
      have he := ih v (by simpa using h)
      cases b <;> cases c <;> simp [rest,List.cons_lt_cons_iff,he]

theorem prefix_order (i j : ℕ) (s t : List Bool) :
    List.replicate i true ++ false :: s < List.replicate j true ++ false :: t ↔
      i < j ∨ i = j ∧ s < t := by
  induction i generalizing j with
  | zero => cases j <;> simp [List.replicate_succ, List.cons_lt_cons_iff]
  | succ i ih =>
    cases j with
    | zero => simp [List.replicate_succ, List.cons_lt_cons_iff]
    | succ j => simpa [List.replicate_succ, List.cons_lt_cons_iff] using ih j

theorem tree_order (u v : List Bool) (h : u.length = v.length) :
    treeCode u < treeCode v ↔
      u.count true < v.count true ∨ u.count true = v.count true ∧ v < u := by
  simp [treeCode,fold_code,List.cons_lt_cons_iff,prefix_order,rest_order u v h]

theorem neg_count (w : List Bool) :
    (w.map Bool.not).count true + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp_all <;> omega

theorem neg_order (u v : List Bool) (h : u.length = v.length) :
    u.map Bool.not < v.map Bool.not ↔ v < u := by
  induction u generalizing v with
  | nil => have : v = [] := List.length_eq_zero_iff.mp h.symm; subst v; simp
  | cons b u ih =>
    cases v with
    | nil => simp at h
    | cons c v =>
      have he := ih v (by simpa using h)
      cases b <;> cases c <;> simp_all [List.cons_lt_cons_iff]

theorem reverse_codes (u v : List Bool) (h : u.length = v.length) :
    treeCode (u.map Bool.not) < treeCode (v.map Bool.not) ↔ treeCode v < treeCode u := by
  rw [tree_order (u.map Bool.not) (v.map Bool.not) (by simpa using h),
    tree_order v u h.symm, neg_order v u h.symm]
  have hu := neg_count u
  have hv := neg_count v
  exact or_congr (by omega) (and_congr (by omega) Iff.rfl)

def code {k : ℕ} (f : Fin k → Bool) := treeCode (List.ofFn f)

theorem code_injective {k : ℕ} : Function.Injective (@code k) := by
  intro f g h
  apply List.ofFn_injective
  have len : (List.ofFn f).length = (List.ofFn g).length := by simp
  have a := tree_order _ _ len
  have b := tree_order _ _ len.symm
  unfold code at h
  rw [h] at a b
  simp only [lt_self_iff_false,false_iff,not_or] at a b
  have w := le_antisymm (le_of_not_gt b.1) (le_of_not_gt a.1)
  exact le_antisymm (le_of_not_gt fun h => a.2 ⟨w,h⟩) (le_of_not_gt fun h => b.2 ⟨w.symm,h⟩)

def flip {k : ℕ} : (Fin k → Bool) ≃ (Fin k → Bool) where
  toFun f i := !(f i)
  invFun f i := !(f i)
  left_inv f := by funext i; simp
  right_inv f := by funext i; simp

theorem flip_order {k : ℕ} (f g : Fin k → Bool) :
    code (flip f) < code (flip g) ↔ code g < code f := by
  simpa [code, List.map_ofFn, flip, Function.comp_def] using
    reverse_codes (List.ofFn f) (List.ofFn g) (by simp)

theorem rank_sum {k : ℕ} (f : Fin k → Bool) :
    rowRank f + rowRank (flip f) + 1 = 2 ^ k := by
  classical
  let s := Finset.univ.filter (fun g : Fin k → Bool => code g < code f)
  have he : Finset.univ.filter (fun g : Fin k → Bool => ¬ code f < code g) = insert f s := by
    ext g
    simp [s,le_iff_eq_or_lt,code_injective.eq_iff]
  have hc : (Finset.univ.filter (fun g : Fin k → Bool => code f < code g)).card = rowRank (flip f) :=
    Finset.card_equiv flip fun i => by
      change _ ↔ flip i ∈ Finset.univ.filter (fun g : Fin k → Bool => code g < code (flip f))
      simp [flip_order]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun g : Fin k → Bool => code f < code g)
  rw [hc,he,Finset.card_insert_of_notMem (by simp [s])] at h
  change s.card + rowRank (flip f) + 1 = 2 ^ k
  simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at h
  omega

/-! Ranks are distinct, so `rowRank` is a bijection of a row onto `0, ..., 2^k - 1`. -/

theorem rank_lt_of_lt {k : ℕ} {f g : Fin k → Bool} (h : code f < code g) :
    rowRank f < rowRank g := by
  unfold rowRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨f, ?_, ?_⟩
    · simpa [code] using h
    · simp
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact lt_trans hu h

theorem rank_injective {k : ℕ} : Function.Injective (@rowRank k) := by
  intro f g h
  rcases lt_trichotomy (code f) (code g) with hlt | heq | hgt
  · exact absurd h (rank_lt_of_lt hlt).ne
  · exact code_injective heq
  · exact absurd h (rank_lt_of_lt hgt).ne'

theorem rank_lt {k : ℕ} (f : Fin k → Bool) : rowRank f < 2 ^ k := by
  have h := rank_sum f
  omega

theorem bits_injective {k x y : ℕ} (hx : x < 2 ^ k) (hy : y < 2 ^ k)
    (h : bits k x = bits k y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · exact congrFun h ⟨i, hi⟩
  · have hk : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

theorem bits_reflect {k x : ℕ} (hx : x < 2 ^ k) :
    bits k (2 ^ k - 1 - x) = flip (bits k x) := by
  funext i
  have he : 2 ^ k - 1 - x = 2 ^ k - (x + 1) := by omega
  rw [he]
  simpa [bits, flip, i.isLt] using Nat.testBit_two_pow_sub_succ hx i.val

theorem row_surj {k y : ℕ} (hy : y < 2 ^ k) : ∃ x, x < 2 ^ k ∧ rowRank (bits k x) = y := by
  let g : Fin (2 ^ k) → Fin (2 ^ k) := fun x => ⟨rowRank (bits k x.val), rank_lt _⟩
  have hg : Function.Injective g := by
    intro x x' h
    have h1 : rowRank (bits k x.val) = rowRank (bits k x'.val) := congrArg Fin.val h
    exact Fin.ext (bits_injective x.isLt x'.isLt (rank_injective h1))
  obtain ⟨x, hx⟩ := Finite.injective_iff_surjective.mp hg ⟨y, hy⟩
  exact ⟨x.val, x.isLt, congrArg Fin.val hx⟩

/-! Rows of the natural numbers. -/

theorem log_row {k x : ℕ} (hx : x < 2 ^ k) : Nat.log 2 (2 ^ k + x) = k := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · omega
  · rw [pow_succ]
    omega

theorem row_decomp {n : ℕ} (hn : n ≠ 0) : ∃ k x, x < 2 ^ k ∧ n = 2 ^ k + x := by
  refine ⟨Nat.log 2 n, n - 2 ^ Nat.log 2 n, ?_, ?_⟩
  · have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    rw [Nat.pow_succ] at h1
    omega
  · have h2 := Nat.pow_log_le_self 2 hn
    omega

theorem a209861_row {k x : ℕ} (hx : x < 2 ^ k) :
    a209861 (2 ^ k + x) = 2 ^ k + rowRank (bits k x) := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  unfold a209861
  rw [if_neg (by omega), log_row hx, Nat.add_sub_cancel_left]

theorem a054429_row {k x : ℕ} (hx : x < 2 ^ k) :
    a054429 (2 ^ k + x) = 2 ^ k + (2 ^ k - 1 - x) := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  unfold a054429
  rw [if_neg (by omega), log_row hx]
  omega

theorem comm (m : ℕ) : a209861 (a054429 m) = a054429 (a209861 m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [a209861, a054429]
  obtain ⟨k, x, hx, rfl⟩ := row_decomp (by omega : m ≠ 0)
  have hx' : 2 ^ k - 1 - x < 2 ^ k := by omega
  have hr := rank_lt (bits k x)
  rw [a054429_row hx, a209861_row hx', a209861_row hx, a054429_row hr, bits_reflect hx]
  have hs := rank_sum (bits k x)
  omega

theorem surj (n : ℕ) : ∃ m, a209861 m = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by simp [a209861]⟩
  obtain ⟨k, y, hy, rfl⟩ := row_decomp (by omega : n ≠ 0)
  obtain ⟨x, hx, hxy⟩ := row_surj hy
  exact ⟨2 ^ k + x, by rw [a209861_row hx, hxy]⟩

theorem a209861_zero : a209861 0 = 0 := by
  simp [a209861]

theorem inj {m m' : ℕ} (h : a209861 m = a209861 m') : m = m' := by
  rcases Nat.eq_zero_or_pos m with rfl | hm <;> rcases Nat.eq_zero_or_pos m' with rfl | hm'
  · rfl
  · obtain ⟨k, x, hx, rfl⟩ := row_decomp (by omega : m' ≠ 0)
    rw [a209861_row hx, a209861_zero] at h
    have := Nat.two_pow_pos k
    omega
  · obtain ⟨k, x, hx, rfl⟩ := row_decomp (by omega : m ≠ 0)
    rw [a209861_row hx, a209861_zero] at h
    have := Nat.two_pow_pos k
    omega
  · obtain ⟨k, x, hx, rfl⟩ := row_decomp (by omega : m ≠ 0)
    obtain ⟨k', x', hx', rfl⟩ := row_decomp (by omega : m' ≠ 0)
    rw [a209861_row hx, a209861_row hx'] at h
    have hk : k = k' := by
      have h1 := log_row (rank_lt (bits k x))
      have h2 := log_row (rank_lt (bits k' x'))
      rw [h] at h1
      omega
    subst hk
    have hr : rowRank (bits k x) = rowRank (bits k x') := by omega
    rw [bits_injective hx hx' (rank_injective hr)]

theorem a_eq {m n : ℕ} (h : a209861 m = n) : a n = m := by
  have hs : {m' : ℕ | a209861 m' = n} = {m} := by
    ext m'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h' => inj (h'.trans h.symm), fun h' => h' ▸ h⟩
  unfold a
  rw [hs, csInf_singleton]

end RowReflection862

open OMA.S_oeis_a209862 in
theorem OMA.solution : type_of% @OMA.S_oeis_a209862.main := by
  intro n
  obtain ⟨m, rfl⟩ := RowReflection862.surj n
  have h1 : a (a209861 m) = m := RowReflection862.a_eq rfl
  have h2 : a (a209861 (a054429 m)) = a054429 m := RowReflection862.a_eq rfl
  rw [← RowReflection862.comm m, h2, h1]
