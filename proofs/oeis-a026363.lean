import OMAStatements.S_oeis_a026363

/-!
A026362 is read off the fixed point x of the morphism 1 -> 101, 0 -> 11 (starting with 1),
as noted in OEIS A026363 and A026364: the c-th one of x (0-based position F c) and the c-th
zero of x (position G c) both carry the value c + 1, and G c = 2 * F c + c + 1, because the
c-th zero is the middle letter of the image of the c-th one. Running the defining rule of
A026362 against this description shows s(k) = T(k - 1), so A026363(n) = F (n - 1) + 1.

For the bound, give each zero weight 1 + sqrt(3) and each one weight -1, as in the proof for
A026364. Substitution multiplies the weight of a full word by 1 - sqrt(3), and the weight of
the prefix in front of any one stays in the interval (-(1 + sqrt 3), 2 + sqrt 3), which gives
-1 < n * (1 + sqrt 3) / 2 - a(n) < (1 + sqrt 3) / 2.
-/

namespace A026363Proof

open OMA.S_oeis_a026363

private def image (b : Bool) : List Bool :=
  if b then [true, false, true] else [true, true]

private def morphStep (w : List Bool) : List Bool := w.flatMap image

private def word (m : ℕ) : List Bool := (morphStep^[m]) [true]

private def fixedPoint (k : ℕ) : Bool := (word (k + 1)).getD k true

private theorem step_cons (b : Bool) (w : List Bool) :
    morphStep (b :: w) = image b ++ morphStep w := rfl

private theorem step_append (u v : List Bool) :
    morphStep (u ++ v) = morphStep u ++ morphStep v := by
  simp [morphStep, List.flatMap_append]

noncomputable def r := Real.sqrt 3

lemma bounds : 5/3 < r ∧ r < 7/4 ∧ r^2 = 3 := by
  have e : r^2=3 := Real.sq_sqrt (by norm_num)
  have u : 0 ≤ r := Real.sqrt_nonneg _
  exact ⟨by nlinarith,by nlinarith,e⟩

-- z is the weight of the prefix immediately before b.
def ok (b : Bool) (z : ℝ) : Prop :=
  if b then -(1+r) < z ∧ z < 2+r else -(2+r) < z ∧ z < 1

def scan (z : ℝ) : List Bool → Prop
  | [] => True
  | b::w => ok b z ∧ scan (if b then z-1 else z+(1+r)) w

lemma scale (w : List Bool) (z : ℝ) (h : scan z w) : scan ((1-r)*z) (morphStep w) := by
  obtain ⟨lo,hi,sq⟩ := bounds
  have neg : 1-r < 0 := by linarith
  induction w generalizing z with
  | nil => trivial
  | cons b w ih =>
    obtain ⟨p,q⟩ := h
    have u := ih _ q
    cases b <;> simp [ok] at p u
    · have l := mul_lt_mul_of_neg_left p.1 neg
      have g := mul_lt_mul_of_neg_left p.2 neg
      rw [show (1-r)*(z+(1+r)) = (1-r)*z - 1 - 1 by nlinarith] at u
      change scan _ (true::true::morphStep w)
      simp [scan,ok,u]
      constructor <;> constructor <;> nlinarith
    · have l := mul_lt_mul_of_neg_left p.1 neg
      have g := mul_lt_mul_of_neg_left p.2 neg
      rw [show (1-r)*(z-1) = (1-r)*z - 1 + (1+r) - 1 by ring] at u
      change scan _ (true :: false :: true :: morphStep w)
      simp [scan,ok,u]
      repeat' apply And.intro
      all_goals nlinarith

lemma read (w : List Bool) (z : ℝ) (h : scan z w) (k : ℕ) (hk : k<w.length) :
    ok (w.getD k true) (z + ((w.take k).count false : ℝ)*(2+r)-k) := by
  induction w generalizing z k with
  | nil => simp at hk
  | cons b w ih =>
    obtain ⟨p,q⟩ := h
    cases k with
    | zero => simpa using p
    | succ k =>
      have u := ih _ q k (by simp at hk; omega)
      cases b <;> simp [List.getD_eq_getElem?_getD] at u ⊢ <;> convert u using 1 <;> ring

private theorem word_succ (m : ℕ) : word (m + 1) = morphStep (word m) :=
  Function.iterate_succ_apply' _ _ _

private theorem step_prefix {u v : List Bool} (h : u <+: v) :
    morphStep u <+: morphStep v := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨morphStep w, (step_append _ _).symm⟩

private theorem word_prefix_succ (m : ℕ) : word m <+: word (m + 1) := by
  induction m with
  | zero => exact ⟨[false, true], rfl⟩
  | succ m ih =>
      rw [word_succ (m + 1), word_succ m]
      exact step_prefix (by simpa only [word_succ m] using ih)

private theorem word_prefix {m n : ℕ} (h : m ≤ n) : word m <+: word n := by
  induction h with
  | refl => exact ⟨[], List.append_nil _⟩
  | step _ ih => exact ih.trans (word_prefix_succ _)

private theorem morph_length (u : List Bool) :
    (morphStep u).length = 2 * u.length + u.count true := by
  induction u with
  | nil => simp [morphStep]
  | cons b u ih =>
      rw [step_cons, List.length_append, ih]
      cases b <;> simp [image] <;> omega

private theorem word_length (m : ℕ) : m + 1 ≤ (word m).length := by
  induction m with
  | zero => decide
  | succ m ih =>
      rw [word_succ,morph_length]
      omega

private theorem getD_prefix {u v : List Bool} (hp : u <+: v) {k : ℕ}
    (hk : k < u.length) : u.getD k true = v.getD k true := by
  simpa only [List.getElem_eq_getD true] using hp.getElem hk

private theorem word_agrees (m k : ℕ) (hk : k < (word m).length) :
    (word m).getD k true = fixedPoint k := by
  change (word m).getD k true = (word (k + 1)).getD k true
  rcases le_total m (k + 1) with h | h
  · exact getD_prefix (word_prefix h) hk
  · exact (getD_prefix (word_prefix h) (by have := word_length (k + 1); omega)).symm

lemma scanned (n : ℕ) : scan 0 (word n) := by
  induction n with
  | zero =>
    change scan 0 [true]
    obtain ⟨l,_,_⟩ := bounds
    norm_num [scan,ok] <;> constructor <;> linarith
  | succ n ih => rw [word_succ]; simpa using scale _ _ ih

private abbrev zeroAt (k : ℕ) : Prop := fixedPoint k = false

private abbrev oneAt (k : ℕ) : Prop := fixedPoint k = true

private theorem count_take (m k : ℕ) (b : Bool) (hk : k ≤ (word m).length) :
    ((word m).take k).count b = Nat.count (fun i => fixedPoint i = b) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hlt : k < (word m).length := by omega
      have hget : (word m)[k] = fixedPoint k :=
        (List.getElem_eq_getD true).trans (word_agrees m k hlt)
      rw [List.take_succ_eq_append_getElem hlt, List.count_append, ih (by omega),
        hget, Nat.count_succ]
      by_cases h : fixedPoint k = b
      · simp [h]
      · simp [h]

private theorem count_split (k : ℕ) : Nat.count zeroAt k + Nat.count oneAt k = k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.count_succ, Nat.count_succ]
      by_cases h : fixedPoint k = true <;> simp [zeroAt, oneAt, h] <;> omega


lemma mark (k : ℕ) : ok (fixedPoint k) ((Nat.count zeroAt k:ℝ)*(2+r)-k) := by
  have e : k < (word (k+1)).length := by have := word_length (k+1); omega
  have v := read _ _ (scanned _) k e
  rw [count_take _ _ _ e.le,zero_add] at v
  exact v

lemma abundant (b : Bool) : (Set.ofPred (fun i => fixedPoint i = b)).Infinite := by
  classical
  intro h
  let k := 4*h.toFinset.card+6
  have c : (Nat.count (fun i => fixedPoint i = b) k : ℝ) ≤ h.toFinset.card := by
    exact_mod_cast Nat.count_le_card h k
  have p := mark k
  have v : (Nat.count zeroAt k:ℝ)+(Nat.count oneAt k:ℝ)=k := by exact_mod_cast count_split k
  have t := Nat.cast_nonneg (α:=ℝ) (Nat.count zeroAt k)
  obtain ⟨lo,hi,_⟩ := bounds
  unfold ok at p
  unfold zeroAt oneAt at *
  cases b <;> split at p <;> dsimp [k] at * <;> push_cast at * <;> nlinarith

private theorem morph_count_false (u : List Bool) :
    (morphStep u).count false = u.count true := by
  induction u with
  | nil => simp [morphStep]
  | cons b u ih =>
      rw [step_cons, List.count_append, ih]
      cases b <;> simp [image] <;> omega

/-- Position of the `c`-th one (0-based count and position). -/
private noncomputable def F (c : ℕ) : ℕ := Nat.nth oneAt c

/-- Position of the `c`-th zero (0-based count and position). -/
private noncomputable def G (c : ℕ) : ℕ := Nat.nth zeroAt c

private theorem F_mem (c : ℕ) : fixedPoint (F c) = true :=
  Nat.nth_mem_of_infinite (abundant true) c

private theorem G_mem (c : ℕ) : fixedPoint (G c) = false :=
  Nat.nth_mem_of_infinite (abundant false) c

private theorem F_count (c : ℕ) : Nat.count oneAt (F c) = c :=
  Nat.count_nth_of_infinite (abundant true) c

private theorem G_count (c : ℕ) : Nat.count zeroAt (G c) = c :=
  Nat.count_nth_of_infinite (abundant false) c

private theorem F_strictMono : StrictMono F := Nat.nth_strictMono (abundant true)

/-- The `c`-th zero is the middle letter of the image of the `c`-th one. -/
private theorem G_eq (c : ℕ) : G c = 2 * F c + c + 1 := by
  set j := F c with hj
  have hlen : j < (word (j + 1)).length := by
    have := word_length (j + 1)
    omega
  set rest := (word (j + 1)).drop (j + 1) with hrest
  set u := (word (j + 1)).take j with hu
  have hget : (word (j + 1))[j] = true :=
    (List.getElem_eq_getD true).trans ((word_agrees _ j hlen).trans (F_mem c))
  have hsplit : word (j + 1) = u ++ true :: rest := by
    have h := (List.take_append_drop j (word (j + 1))).symm
    rwa [List.drop_eq_getElem_cons hlen, hget] at h
  have hu_len : u.length = j := by
    rw [hu, List.length_take]
    omega
  have hu_cnt : u.count true = c := by
    rw [hu, count_take _ _ _ hlen.le]
    exact F_count c
  let v := morphStep u ++ [true]
  have w : word (j+2) = v ++ false :: true :: morphStep rest := by
    rw [word_succ,hsplit,step_append,step_cons]
    simp [v,image]
  have e : v.length < (word (j+2)).length := by simp [w]
  have z : zeroAt v.length := by
    unfold zeroAt
    rw [← word_agrees _ _ e,w]
    simp
  have h := count_take _ _ false e.le
  rw [w,List.take_left] at h
  have cnt : Nat.count zeroAt v.length = c := by
    rw [← show v.count false = Nat.count zeroAt _ from h]
    simp [v,morph_count_false,hu_cnt]
  have id : G c = v.length := by
    unfold G
    rw [← cnt]
    exact Nat.nth_count z
  simp [id,v,morph_length,hu_cnt,hu_len]

private theorem F_lt_G (c : ℕ) : F c < G c := by
  rw [G_eq]
  omega

/-- The value carried by position `k`: one more than the number of earlier equal letters. -/
private noncomputable def T (k : ℕ) : ℕ :=
  (if fixedPoint k = true then Nat.count oneAt k else Nat.count zeroAt k) + 1

private theorem T_F (c : ℕ) : T (F c) = c + 1 := by
  unfold T
  rw [if_pos (F_mem c), F_count]

private theorem T_G (c : ℕ) : T (G c) = c + 1 := by
  unfold T
  rw [if_neg (by rw [G_mem c]; decide), G_count]

private theorem T_cases (k : ℕ) :
    ∃ c, T k = c + 1 ∧ ((k = F c ∧ fixedPoint k = true) ∨ (k = G c ∧ fixedPoint k = false)) := by
  cases h : fixedPoint k
  · refine ⟨Nat.count zeroAt k, ?_, Or.inr ⟨(Nat.nth_count (p := zeroAt) h).symm, rfl⟩⟩
    unfold T
    rw [if_neg (by rw [h]; decide)]
  · refine ⟨Nat.count oneAt k, ?_, Or.inl ⟨(Nat.nth_count (p := oneAt) h).symm, rfl⟩⟩
    unfold T
    rw [if_pos h]

private theorem T_eq_iff (k c : ℕ) : T k = c + 1 ↔ k = F c ∨ k = G c := by
  constructor
  · intro h
    obtain ⟨d, hd, hk⟩ := T_cases k
    have hcd : d = c := by omega
    subst hcd
    rcases hk with ⟨hk, _⟩ | ⟨hk, _⟩
    · exact Or.inl hk
    · exact Or.inr hk
  · rintro (h | h)
    · rw [h, T_F]
    · rw [h, T_G]

private noncomputable def L (n : ℕ) : List ℕ := (List.range n).map T

private theorem L_succ (n : ℕ) : L (n + 1) = L n ++ [T n] := by
  simp [L, List.range_succ]

private theorem L_length (n : ℕ) : (L n).length = n := by
  simp [L]

private theorem L_getD {n i : ℕ} (hi : i < n) : (L n).getD i 0 = T i := by
  simp [L, List.getD_eq_getElem?_getD, hi]

private theorem count_L (n c : ℕ) :
    (L n).count (c + 1) = (if F c < n then 1 else 0) + (if G c < n then 1 else 0) := by
  induction n with
  | zero => simp [L]
  | succ n ih =>
      rw [L_succ, List.count_append, ih]
      have hFG := F_lt_G c
      simp only [List.count_singleton, beq_iff_eq, T_eq_iff]
      split_ifs <;> omega

/-- The only way the first branch of the rule can fire at index `n + 1`. -/
private theorem cond_imp {n m : ℕ}
    (h : 1 ≤ m ∧ m ≤ (L n).length ∧ (L n).count ((L n).getD (m - 1) 0) = 1 ∧
      (L n).length + 1 = (L n).getD (m - 1) 0 + 2 * m - 1) :
    ∃ c, m - 1 = F c ∧ n = G c ∧ T (m - 1) = c + 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [L_length] at h2 h4
  rw [L_getD (by omega)] at h3 h4
  obtain ⟨c, hc, hk⟩ := T_cases (m - 1)
  rw [hc, count_L] at h3
  rw [hc] at h4
  have hFG := F_lt_G c
  rcases hk with ⟨hk, _⟩ | ⟨hk, _⟩
  · refine ⟨c, hk, ?_, hc⟩
    rw [G_eq, ← hk]
    omega
  · exfalso
    split_ifs at h3 <;> omega

private theorem nextTerm_L (n : ℕ) : nextTerm (L n) = T n := by
  classical
  unfold nextTerm
  split
  · rename_i h
    obtain ⟨c,h1,h2,h3⟩ := cond_imp (Nat.find_spec h)
    have := F_lt_G c
    rw [L_getD (by omega),h3,h2,T_G]
  rename_i hno
  obtain ⟨c, hc, hk⟩ := T_cases n
  have hFG := F_lt_G c
  rcases hk with ⟨hk, _⟩ | ⟨hk, _⟩
  · have hnot : c + 1 ∉ L n := by
      rw [← List.count_eq_zero, count_L]
      split_ifs <;> omega
    have hex : ∃ x, 0 < x ∧ x ∉ L n := ⟨c + 1, by omega, hnot⟩
    rw [dif_pos hex, hc]
    rw [Nat.find_eq_iff]
    refine ⟨⟨by omega, hnot⟩, ?_⟩
    rintro x hx ⟨hx0, hxn⟩
    apply hxn
    obtain ⟨d, rfl⟩ : ∃ d, x = d + 1 := ⟨x - 1, by omega⟩
    rw [← List.count_pos_iff, count_L]
    have hlt : F d < F c := F_strictMono (by omega)
    split_ifs <;> omega
  · exfalso
    apply hno
    refine ⟨F c + 1, by omega, ?_, ?_, ?_⟩
    · rw [L_length]
      omega
    · rw [Nat.add_sub_cancel, L_getD (by omega), T_F, count_L]
      split_ifs <;> omega
    · rw [Nat.add_sub_cancel, L_getD (by omega), T_F, L_length, hk, G_eq]
      omega

private theorem terms_eq (n : ℕ) : terms n = L n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [terms, ih, nextTerm_L, L_succ]

private theorem s_eq {k : ℕ} (hk : 1 ≤ k) : s k = T (k - 1) := by
  unfold s
  rw [terms_eq, L_getD (by omega)]

private theorem a_eq {n : ℕ} (hn : 1 ≤ n) : a n = F (n - 1) + 1 := by
  have hmem : F (n - 1) + 1 ∈ {k : ℕ | 1 ≤ k ∧ s k = n} := by
    refine ⟨by omega, ?_⟩
    rw [s_eq (by omega), Nat.add_sub_cancel, T_F]
    omega
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  rintro k ⟨hk1, hk2⟩
  rw [s_eq hk1] at hk2
  have h := (T_eq_iff (k - 1) (n - 1)).1 (by omega)
  have hFG := F_lt_G (n - 1)
  rcases h with h | h <;> omega

end A026363Proof

open A026363Proof OMA.S_oeis_a026363 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026363.main := by
  intro n hn
  let k := F (n - 1)
  have hkt : fixedPoint k = true := F_mem (n - 1)
  have hko : Nat.count oneAt k = n - 1 := F_count (n - 1)
  have hsplit_cnt := count_split k

  have hb := mark k
  simp only [ok,hkt,if_true] at hb
  have hz : (Nat.count zeroAt k : ℝ) + (n : ℝ) - 1 = (k : ℝ) := by
    have h : Nat.count zeroAt k + n = k + 1 := by omega
    have e : (Nat.count zeroAt k:ℝ) + n = k + 1 := by exact_mod_cast h
    linarith
  rw [a_eq hn]
  push_cast
  have hr1 := bounds.1
  have hr2 := bounds.2.2
  change -1 < (n : ℝ) * ((1 + r) / 2) - ((k : ℝ) + 1) ∧
    (n : ℝ) * ((1 + r) / 2) - ((k : ℝ) + 1) < 2
  set z : ℝ := (Nat.count zeroAt k : ℝ)
  set D : ℝ := (n : ℝ) * ((1 + r) / 2) - ((k : ℝ) + 1) with hD
  have hkey : (1 + r) * D = 1 - (z * (2 + r) - k) := by
    rw [hD]
    linear_combination ((n : ℝ) / 2) * hr2 + (2 + r) * hz
  constructor
  · nlinarith [hb.1, hb.2]
  · nlinarith [hb.1, hb.2]
