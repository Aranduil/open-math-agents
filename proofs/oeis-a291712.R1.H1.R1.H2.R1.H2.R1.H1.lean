import OMAReductions.R_oeis_a291712_R1_H1_R1_H2_R1_H2_R1

-- Credit: @BAIPIAOKER
/-!
# A sharp reversal bound for the greedy walk A291712

For each of the first 3697 directed edges, its reverse appears by
edge 12364. This is best possible since (83,42) is among the former
and (42,83) is absent before the last allowed edge.

Adapted from my proof of oeis-a291712.R1.H1.R1.H2.R1.H1, in turn
based on the representation and invariants of @ordinarybob in
oeis-a291712.R1.H1.R1.H1. The candidate selection uses the carry
calculation from oeis-a131394.R2.H1.R1.H2.R1.H1. A separate check
verifies legality and minimality at each step.

We now maintain a transposed edge set alongside the original.
A single bitwise intersection tests all reversal obligations, and
the intermediate state certifies that a smaller bound cannot work.
The kernel generates all terms from the empty walk.
-/

namespace PairReversal

open OMA.S_oeis_a291712

structure State where
  len : ℕ
  last : ℕ
  pairs : ℕ
  evenMask : ℕ
  oddMask : ℕ
  back : ℕ
  deriving DecidableEq

def clearBit (x v : ℕ) : ℕ :=
  if x.testBit v then x ^^^ (1 <<< v) else x

def okFast (st : State) (m : ℕ) : Bool :=
  (1 ≤ m) &&
  !(st.pairs.testBit (158 * st.last + m)) &&
  !(if st.len % 2 == 0 then st.evenMask.testBit m else st.oddMask.testBit m)

def stepState (st : State) (v : ℕ) : State :=
  let pairs' := if st.len == 0 then st.pairs else st.pairs ||| (1 <<< (158 * st.last + v))
  let back' := if st.len == 0 then st.back else st.back ||| (1 <<< (158 * v + st.last))
  if st.len % 2 == 0 then
    ⟨st.len + 1, v, pairs', st.evenMask ||| (1 <<< v), clearBit st.oddMask v, back'⟩
  else
    ⟨st.len + 1, v, pairs', clearBit st.evenMask v, st.oddMask ||| (1 <<< v), back'⟩

lemma testBit_one_shiftLeft (m k : ℕ) : (1 <<< m).testBit k = decide (k = m) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hm : k = m
  · subst hm; simp
  · by_cases hle : m ≤ k
    · have hpos : 1 ≤ k - m := by omega
      have htb : (1 : ℕ).testBit (k - m) = false := by
        apply Nat.testBit_lt_two_pow
        calc 1 < 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k - m) := Nat.pow_le_pow_right (by norm_num) hpos
      simp [hm, hle, htb]
    · simp [hm, hle]

lemma testBit_setBit (x v k : ℕ) :
    (x ||| (1 <<< v)).testBit k = (x.testBit k || decide (k = v)) := by
  rw [Nat.testBit_lor, testBit_one_shiftLeft]

lemma testBit_clearBit (x v k : ℕ) :
    (clearBit x v).testBit k = (x.testBit k && decide (k ≠ v)) := by
  unfold clearBit
  by_cases hkv : k = v
  · subst hkv
    split_ifs with h
    · rw [Nat.testBit_xor, testBit_one_shiftLeft, h]; simp
    · simp [h]
  · split_ifs with h
    · rw [Nat.testBit_xor, testBit_one_shiftLeft]; simp [hkv]
    · simp [hkv]

def Inv (l : List ℕ) (st : State) : Prop :=
  st.len = l.length ∧
  st.last = l.getLastD 0 ∧
  (∀ x < 158, ∀ y < 158, st.pairs.testBit (158 * x + y) = true ↔
    ∃ i, i + 1 < l.length ∧ l.getD i 0 = x ∧ l.getD (i + 1) 0 = y) ∧
  (∀ m < 158, st.evenMask.testBit m = true ↔
    ∃ i, i < l.length ∧ l.getD i 0 = m ∧
      (∀ j, i < j → j < l.length → l.getD j 0 ≠ m) ∧ i % 2 = 0) ∧
  (∀ m < 158, st.oddMask.testBit m = true ↔
    ∃ i, i < l.length ∧ l.getD i 0 = m ∧
      (∀ j, i < j → j < l.length → l.getD j 0 ≠ m) ∧ i % 2 = 1) ∧
  (∀ i < l.length, l.getD i 0 < 158)

lemma inv_nil : Inv [] ⟨0, 0, 0, 0, 0, 0⟩ := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro x _ y _; simp
  · intro m _; simp
  · intro m _; simp
  · intro i hi; simp at hi

lemma getLastD_eq_getD : ∀ {l : List ℕ}, 0 < l.length →
    l.getLastD 0 = l.getD (l.length - 1) 0
  | [], hl => by simp at hl
  | [a], _ => rfl
  | _ :: b :: t, _ => by
    have ih := getLastD_eq_getD (l := b :: t) (by simp)
    simpa [List.getLastD, List.getD] using ih

lemma inv_last_lt {l : List ℕ} {st : State} (hinv : Inv l st) : st.last < 158 := by
  obtain ⟨_, hlast, _, _, _, hbd⟩ := hinv
  rw [hlast]
  by_cases hl : 0 < l.length
  · rw [getLastD_eq_getD hl]
    exact hbd (l.length - 1) (by omega)
  · have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp

lemma okFast_iff_Ok {l : List ℕ} {st : State} (hinv : Inv l st) {m : ℕ} (hm : m < 158) :
    okFast st m = true ↔ Ok l m := by
  have hlast_lt : st.last < 158 := inv_last_lt hinv
  obtain ⟨hlen, hlast, hpairs, heven, hodd, _⟩ := hinv
  unfold okFast Ok
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hm1, hnp⟩, hpar⟩
    refine ⟨hm1, ?_, ?_⟩
    · intro i hi heq
      have hx : l.getD i 0 = st.last := by
        have := congrArg Prod.fst heq; rw [hlast]; exact this
      have hy : l.getD (i + 1) 0 = m := congrArg Prod.snd heq
      have htrue : st.pairs.testBit (158 * st.last + m) = true :=
        (hpairs st.last hlast_lt m hm).mpr ⟨i, hi, hx, hy⟩
      rw [hnp] at htrue
      exact Bool.false_ne_true htrue
    · intro i hi him hlast_occ hmod
      by_cases h0 : st.len % 2 = 0
      · have h0b : (st.len % 2 == 0) = true := by simpa using h0
        rw [if_pos h0b] at hpar
        have hi0 : i % 2 = 0 := by omega
        have htrue : st.evenMask.testBit m = true :=
          (heven m hm).mpr ⟨i, hi, him, hlast_occ, hi0⟩
        rw [hpar] at htrue
        exact Bool.false_ne_true htrue
      · have h0b : (st.len % 2 == 0) = false := by simp [h0]
        rw [h0b, if_neg Bool.false_ne_true] at hpar
        have hi1 : i % 2 = 1 := by omega
        have htrue : st.oddMask.testBit m = true :=
          (hodd m hm).mpr ⟨i, hi, him, hlast_occ, hi1⟩
        rw [hpar] at htrue
        exact Bool.false_ne_true htrue
  · rintro ⟨hm1, hnp, hpar⟩
    refine ⟨⟨hm1, ?_⟩, ?_⟩
    · cases hb : st.pairs.testBit (158 * st.last + m)
      · rfl
      · exfalso
        obtain ⟨i, hi, hx, hy⟩ := (hpairs st.last hlast_lt m hm).mp hb
        exact hnp i hi (Prod.ext (by rw [hx, hlast]) hy)
    · split_ifs with h0
      · have h0' : st.len % 2 = 0 := by simpa using h0
        cases hb : st.evenMask.testBit m
        · rfl
        · exfalso
          obtain ⟨i, hi, him, hlast_occ, hi0⟩ := (heven m hm).mp hb
          exact hpar i hi him hlast_occ (by omega)
      · have h0' : st.len % 2 ≠ 0 := by simpa using h0
        cases hb : st.oddMask.testBit m
        · rfl
        · exfalso
          obtain ⟨i, hi, him, hlast_occ, hi1⟩ := (hodd m hm).mp hb
          exact hpar i hi him hlast_occ (by omega)

lemma getD_append_left {l : List ℕ} {v i : ℕ} (hi : i < l.length) :
    (l ++ [v]).getD i 0 = l.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi]
  exact List.getElem_append_left hi

lemma getD_append_self (l : List ℕ) (v : ℕ) :
    (l ++ [v]).getD l.length 0 = v := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

lemma inv_step {l : List ℕ} {st : State} {v : ℕ} (hinv : Inv l st) (hv : v < 158) :
    Inv (l ++ [v]) (stepState st v) := by
  have hlast_lt : st.last < 158 := inv_last_lt hinv
  obtain ⟨hlen, hlast, hpairs, heven, hodd, hbd⟩ := hinv
  have hlen_app : (l ++ [v]).length = l.length + 1 := by simp
  have hlast_app : (l ++ [v]).getLastD 0 = v := by simp
  have hbd_app : ∀ i < (l ++ [v]).length, (l ++ [v]).getD i 0 < 158 := by
    intro i hi
    rw [hlen_app] at hi
    by_cases hilt : i < l.length
    · rw [getD_append_left hilt]; exact hbd i hilt
    · have rfl_i : i = l.length := by omega
      subst rfl_i; rw [getD_append_self]; exact hv
  have hpairs_app : ∀ x < 158, ∀ y < 158,
      (if st.len == 0 then st.pairs else st.pairs ||| (1 <<< (158 * st.last + v))).testBit (158 * x + y) = true ↔
      ∃ i, i + 1 < (l ++ [v]).length ∧ (l ++ [v]).getD i 0 = x ∧ (l ++ [v]).getD (i + 1) 0 = y := by
    intro x hx y hy
    by_cases h0 : st.len = 0
    · have hl0 : l.length = 0 := by omega
      have h0b : (st.len == 0) = true := by simpa using h0
      rw [if_pos h0b, hpairs x hx y hy]
      simp [hlen_app, hl0]
    · have h0b : (st.len == 0) = false := by simp [h0]
      rw [h0b, if_neg Bool.false_ne_true, testBit_setBit, Bool.or_eq_true, decide_eq_true_eq,
        hpairs x hx y hy]
      constructor
      · rintro (⟨i, hi, hix, hiy⟩ | heq)
        · refine ⟨i, by rw [hlen_app]; omega, ?_, ?_⟩
          · rw [getD_append_left (by omega)]; exact hix
          · rw [getD_append_left hi]; exact hiy
        · have hxy : x = st.last ∧ y = v := by omega
          refine ⟨l.length - 1, by rw [hlen_app]; omega, ?_, ?_⟩
          · rw [getD_append_left (by omega), ← getLastD_eq_getD (by omega), ← hlast, hxy.1]
          · rw [show l.length - 1 + 1 = l.length by omega, getD_append_self, hxy.2]
      · rintro ⟨i, hi, hix, hiy⟩
        rw [hlen_app] at hi
        by_cases hilt : i + 1 < l.length
        · left
          rw [getD_append_left (by omega)] at hix
          rw [getD_append_left hilt] at hiy
          exact ⟨i, hilt, hix, hiy⟩
        · right
          have hi_eq : i = l.length - 1 := by omega
          have hi1_eq : i + 1 = l.length := by omega
          rw [hi_eq, getD_append_left (by omega), ← getLastD_eq_getD (by omega), ← hlast] at hix
          rw [hi1_eq, getD_append_self] at hiy
          omega
  -- Helper for last-occurrence equivalence in l ++ [v]
  have hlast_occ_iff : ∀ m < 158, ∀ r : ℕ,
      (∃ i, i < (l ++ [v]).length ∧ (l ++ [v]).getD i 0 = m ∧
        (∀ j, i < j → j < (l ++ [v]).length → (l ++ [v]).getD j 0 ≠ m) ∧ i % 2 = r) ↔
      (if m = v then l.length % 2 = r
       else ∃ i, i < l.length ∧ l.getD i 0 = m ∧
         (∀ j, i < j → j < l.length → l.getD j 0 ≠ m) ∧ i % 2 = r) := by
    intro m _ r
    by_cases hmv : m = v
    · rw [if_pos hmv]
      constructor
      · rintro ⟨i, hi, him, hno, hmod⟩
        rw [hlen_app] at hi
        by_cases hilt : i < l.length
        · exfalso
          have := hno l.length hilt (by rw [hlen_app]; omega)
          rw [getD_append_self] at this
          exact this hmv.symm
        · have rfl_i : i = l.length := by omega
          subst rfl_i; exact hmod
      · intro hmod
        refine ⟨l.length, by rw [hlen_app]; omega, ?_, ?_, hmod⟩
        · rw [getD_append_self]; exact hmv.symm
        · intro j hj1 hj2; rw [hlen_app] at hj2; omega
    · rw [if_neg hmv]
      constructor
      · rintro ⟨i, hi, him, hno, hmod⟩
        rw [hlen_app] at hi
        have hilt : i < l.length := by
          by_contra hge
          have rfl_i : i = l.length := by omega
          subst rfl_i; rw [getD_append_self] at him
          exact hmv him.symm
        rw [getD_append_left hilt] at him
        refine ⟨i, hilt, him, fun j hj1 hj2 => ?_, hmod⟩
        have := hno j hj1 (by rw [hlen_app]; omega)
        rwa [getD_append_left hj2] at this
      · rintro ⟨i, hi, him, hno, hmod⟩
        refine ⟨i, by rw [hlen_app]; omega, ?_, ?_, hmod⟩
        · rw [getD_append_left hi]; exact him
        · intro j hj1 hj2
          rw [hlen_app] at hj2
          by_cases hjlt : j < l.length
          · rw [getD_append_left hjlt]; exact hno j hj1 hjlt
          · have rfl_j : j = l.length := by omega
            subst rfl_j; rw [getD_append_self]; exact Ne.symm hmv
  unfold stepState
  dsimp only
  by_cases hpar : st.len % 2 = 0
  · have hparb : (st.len % 2 == 0) = true := by simpa using hpar
    rw [if_pos hparb]
    have hpar0 : l.length % 2 = 0 := by omega
    refine ⟨by dsimp; omega, by dsimp; exact hlast_app.symm, by dsimp; exact hpairs_app, ?_, ?_, hbd_app⟩
    · intro m hm
      dsimp only
      rw [hlast_occ_iff m hm 0, testBit_setBit, Bool.or_eq_true, decide_eq_true_eq, heven m hm]
      by_cases hmv : m = v
      · simp [hmv, hpar0]
      · simp [hmv]
    · intro m hm
      dsimp only
      rw [hlast_occ_iff m hm 1, testBit_clearBit, Bool.and_eq_true, decide_eq_true_eq, hodd m hm]
      by_cases hmv : m = v
      · simp [hmv, hpar0]
      · simp [hmv]
  · have hparb : (st.len % 2 == 0) = false := by simp [hpar]
    rw [hparb, if_neg Bool.false_ne_true]
    have hpar1 : l.length % 2 = 1 := by omega
    refine ⟨by dsimp; omega, by dsimp; exact hlast_app.symm, by dsimp; exact hpairs_app, ?_, ?_, hbd_app⟩
    · intro m hm
      dsimp only
      rw [hlast_occ_iff m hm 0, testBit_clearBit, Bool.and_eq_true, decide_eq_true_eq, heven m hm]
      by_cases hmv : m = v
      · simp [hmv, hpar1]
      · simp [hmv]
    · intro m hm
      dsimp only
      rw [hlast_occ_iff m hm 1, testBit_setBit, Bool.or_eq_true, decide_eq_true_eq, hodd m hm]
      by_cases hmv : m = v
      · simp [hmv, hpar1]
      · simp [hmv]

lemma tab_length : ∀ N, (tab N).length = N
  | 0 => rfl
  | N + 1 => by simp [tab, tab_length N]

lemma tab_getD_of_le {k N i : ℕ} (hk : k ≤ N) (hi : i < k) :
    (tab k).getD i 0 = (tab N).getD i 0 := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hke : k = N + 1
    · subst hke; rfl
    · have hkN : k ≤ N := by omega
      rw [ih hkN]
      have hlen : i < (tab N).length := by rw [tab_length]; omega
      exact (getD_append_left hlen).symm

def blocked (s : State) : ℕ :=
  ((s.pairs >>> (158 * s.last)) |||
    (if s.len % 2 == 0 then s.evenMask else s.oddMask)) ||| (1 <<< 0)

/-- If the first free bit is j then b = 2^j. For D = 255 the binomial
expansion gives b^8 = (1+D)^j ≡ 1+j*D modulo D^2. We only use this
to propose a label. The check below establishes minimality. -/
def candidate (x : ℕ) : ℕ :=
  let b := ((x ^^^ (x + 1)) >>> 1) + 1
  ((b % 65025)^8 % 65025) / 255

def valid (s : State) (v : ℕ) : Bool :=
  (v < 158) && okFast s v && (blocked s &&& (2^v - 1) == 2^v - 1)

def walk : ℕ → State → Option State
  | 0, s => some s
  | n + 1, s =>
    let v := candidate (blocked s)
    if valid s v then walk n (stepState s v) else none

def initial : State := ⟨0, 0, 0, 0, 0, 0⟩

def reversed (s t : State) : Bool :=
  (s.back &&& t.pairs) == s.back

def check : Bool :=
  match walk 3698 initial with
  | none => false
  | some s =>
    match walk 8666 s with
    | none => false
    | some t =>
      match walk 1 t with
      | none => false
      | some u =>
        reversed s u && s.pairs.testBit (158 * 83 + 42) &&
          !(t.pairs.testBit (158 * 42 + 83))

private theorem checked : check = true := by decide +kernel

lemma least {s : State} {l : List ℕ} {v : ℕ} (inv : Inv l s)
    (hv : valid s v = true) : v < 158 ∧ sInf {m : ℕ | Ok l m} = v := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  obtain ⟨⟨bound, ok⟩, full⟩ := hv
  have good := (okFast_iff_Ok inv bound).mp ok
  refine ⟨bound, le_antisymm (Nat.sInf_le good) (le_csInf ⟨v, good⟩ ?_)⟩
  intro m hm
  by_contra! less
  have test := (okFast_iff_Ok inv (less.trans bound)).mpr hm
  simp only [okFast, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at test
  obtain ⟨⟨pos, fresh⟩, parity⟩ := test
  have bit := congrArg (fun mask => Nat.testBit mask m) full
  have mz : m ≠ 0 := by omega
  have hpar :
      (if s.len % 2 == 0 then s.evenMask else s.oddMask).testBit m = false := by
    split <;> split_ifs at parity <;> assumption
  simp only [blocked, Nat.testBit_and, Nat.testBit_two_pow_sub_one, less, decide_true,
    Bool.and_true, Nat.testBit_lor, Nat.testBit_shiftRight, fresh, hpar,
    testBit_one_shiftLeft, mz, decide_false, Bool.false_or] at bit
  contradiction

/-- The auxiliary bit matrix reverses the two coordinates. -/
def Mirror (s : State) : Prop :=
  ∀ x < 158, ∀ y < 158,
    s.back.testBit (158 * y + x) = s.pairs.testBit (158 * x + y)

lemma mirror_step {s : State} {v : ℕ} (prev : Mirror s)
    (hl : s.last < 158) (hv : v < 158) : Mirror (stepState s v) := by
  intro x hx y hy
  have eq : (158 * y + x = 158 * v + s.last) ↔
      (158 * x + y = 158 * s.last + v) := by omega
  have h : (if s.len == 0 then s.back else s.back ||| (1 <<< (158 * v + s.last))).testBit
          (158 * y + x) =
      (if s.len == 0 then s.pairs else s.pairs ||| (1 <<< (158 * s.last + v))).testBit
          (158 * x + y) := by
    by_cases hz : s.len = 0
    · simp [hz, prev x hx y hy]
    · simp only [hz, beq_iff_eq, if_false, testBit_setBit, prev x hx y hy, eq]
  unfold stepState
  dsimp only
  split <;> exact h

lemma walk_sound (n : ℕ) {k : ℕ} {s t : State}
    (inv : Inv (tab k) s) (mir : Mirror s) (hw : walk n s = some t) :
    Inv (tab (k+n)) t ∧ Mirror t := by
  induction n generalizing k s with
  | zero =>
    simp only [walk, Option.some.injEq] at hw
    subst t
    exact ⟨inv, mir⟩
  | succ n ih =>
    let v := candidate (blocked s)
    change (if valid s v then walk n (stepState s v) else none) = some t at hw
    split at hw
    · rename_i hv
      obtain ⟨small, eq⟩ := least inv hv
      have ht : tab (k+1) = tab k ++ [v] := by simp [tab, eq]
      have hi : Inv (tab (k+1)) (stepState s v) := ht.symm ▸ inv_step inv small
      rw [show k + (n + 1) = k + 1 + n by omega]
      exact ih hi (mirror_step mir (inv_last_lt inv) small) hw
    · contradiction

lemma symbol {n N : ℕ} (hn : 1 ≤ n) (hN : n ≤ N) :
    a n = (tab N).getD (n-1) 0 :=
  tab_getD_of_le hN (by omega)

lemma after {i N : ℕ} (hi : i < N) :
    a (i+1) = (tab N).getD i 0 :=
  tab_getD_of_le (show i+1 ≤ N from hi) (Nat.lt_succ_self i)

lemma has_reverse {s t : State} {m n : ℕ}
    (hs : Inv (tab m) s) (ht : Inv (tab n) t) (mir : Mirror s)
    (rev : reversed s t = true)
    {i : ℕ} (lo : 1 ≤ i) (hi : i < m) :
    ∃ j, 1 ≤ j ∧ j < n ∧ a j = a (i+1) ∧ a (j+1) = a i := by
  have h₀ := symbol lo hi.le
  have h₁ := after hi
  have len := tab_length m
  have x : a i < 158 := by rw [h₀]; exact hs.2.2.2.2.2 (i-1) (by omega)
  have y : a (i+1) < 158 := by rw [h₁]; exact hs.2.2.2.2.2 i (by omega)
  have seen : s.pairs.testBit (158 * a i + a (i+1)) = true := by
    apply (hs.2.2.1 _ x _ y).mpr
    exact ⟨i-1, by omega, h₀.symm, by rw [Nat.sub_add_cancel lo]; exact h₁.symm⟩
  have mask : s.back &&& t.pairs = s.back := by
    simpa only [reversed, beq_iff_eq] using rev
  have back := congrArg (fun z : ℕ => z.testBit (158 * a (i+1) + a i)) mask
  simp only [Nat.testBit_and, mir _ x _ y, seen, Bool.true_and] at back
  obtain ⟨r, hr, left, right⟩ := (ht.2.2.1 _ y _ x).mp back
  rw [tab_length] at hr
  refine ⟨r+1, Nat.succ_pos _, hr, ?_, ?_⟩
  · exact (after (show r < n by omega)).trans left
  · exact (after hr).trans right

/-- Convert the kernel computation to facts about three prefixes of the greedy walk. -/
theorem prefixes :
    ∃ s t u : State, Inv (tab 3698) s ∧ Mirror s ∧ Inv (tab 12364) t ∧
      Inv (tab 12365) u ∧ reversed s u = true ∧
      s.pairs.testBit (158 * 83 + 42) = true ∧
      t.pairs.testBit (158 * 42 + 83) = false := by
  have h := checked
  unfold check at h
  cases h₀ : walk 3698 initial with
  | none => simp [h₀] at h
  | some s =>
    rw [h₀] at h
    dsimp only at h
    cases h₁ : walk 8666 s with
    | none => simp [h₁] at h
    | some t =>
      rw [h₁] at h
      dsimp only at h
      cases h₂ : walk 1 t with
      | none => simp [h₂] at h
      | some u =>
        rw [h₂] at h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        have base : Mirror initial := by
          intro x _ y _
          simp [initial]
        obtain ⟨hs, ms⟩ := walk_sound 3698 (k := 0) inv_nil base h₀
        obtain ⟨ht, mt⟩ := walk_sound 8666 hs ms h₁
        obtain ⟨hu, _⟩ := walk_sound 1 ht mt h₂
        exact ⟨s, t, u, hs, ms, ht, hu, h.1.1, h.1.2, h.2⟩

/-- Simultaneous reversal in either direction, with a bound on the index. -/
theorem both_directions {i : ℕ} (lo : 1 ≤ i) (hi : i ≤ 3697) :
    ∃ j, 1 ≤ j ∧ j ≤ 12364 ∧ a j = a (i+1) ∧ a (j+1) = a i := by
  obtain ⟨s, _, u, hs, ms, _, hu, hrev, _⟩ := prefixes
  obtain ⟨j, hj, hj', h₀, h₁⟩ := has_reverse hs hu ms hrev lo (by omega)
  exact ⟨j, hj, by omega, h₀, h₁⟩

/-- Edge (83,42) requires the full bound. The prefix ending at term 12364
still lacks (42,83), since an edge needs both of its endpoints. -/
theorem sharp :
    ∃ i, 1 ≤ i ∧ i ≤ 3697 ∧
      ∀ j, 1 ≤ j → a j = a (i+1) → a (j+1) = a i → 12364 ≤ j := by
  obtain ⟨s, t, _, hs, _, ht, _, _, front, missing⟩ := prefixes
  obtain ⟨r, hr, hx, hy⟩ := (hs.2.2.1 83 (by decide) 42 (by decide)).mp front
  rw [tab_length] at hr
  have e₁ : a (r+1) = 83 := (after (show r < 3698 by omega)).trans hx
  have e₂ : a (r+1+1) = 42 := (after hr).trans hy
  refine ⟨r+1, by omega, by omega, ?_⟩
  intro j hj hj₁ hj₂
  by_contra! lt
  have hit : t.pairs.testBit (158 * 42 + 83) = true := by
    apply (ht.2.2.1 42 (by decide) 83 (by decide)).mpr
    refine ⟨j-1, by rw [tab_length]; omega, ?_, ?_⟩
    · exact (symbol hj lt.le).symm.trans (hj₁.trans e₂)
    · rw [Nat.sub_add_cancel hj]
      exact (after lt).symm.trans (hj₂.trans e₁)
  rw [missing] at hit
  exact (by decide : false ≠ true) hit

/-- The least common bound for all the first 3697 reversal witnesses. -/
theorem least_bound :
    IsLeast {B : ℕ | ∀ i, 1 ≤ i → i ≤ 3697 →
      ∃ j, 1 ≤ j ∧ j ≤ B ∧ a j = a (i+1) ∧ a (j+1) = a i} 12364 := by
  refine ⟨fun _ lo hi => both_directions lo hi, ?_⟩
  intro B hB
  obtain ⟨i, lo, hi, obstruction⟩ := sharp
  obtain ⟨j, hj, upper, left, right⟩ := hB i lo hi
  exact (obstruction j hj left right).trans upper

end PairReversal

theorem OMA.solution : OMA.R_oeis_a291712_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro i lo hi _
  obtain ⟨j, hj, _, h₀, h₁⟩ := PairReversal.least_bound.1 i (by omega) (by omega)
  exact ⟨j, hj, h₀, h₁⟩
