import OMAStatements.S_oeis_a322467
import Mathlib

/-!
# A322467 via lengths and gaps in the copy intervals

A term of width d at digit s prescribes copies at s+d+m−1 through s+2d+m−2, where
m is its value. This is the end-relative convention in https://oeis.org/A322467.
The previous reduction proved existence of a minimum using a closedness argument
and left surjectivity. Here a finite feasibility condition replaces global lookahead.
The spacer idea is from @vavo's desk notes. The formulation with a temporary digit
stream and the proof by extending one prefix at a time provide a constructive
description of which choices survive. A long word absorbs every obligation, then
puts its own copy strictly beyond its end. No leading zero may be forced at the
next boundary. These two observations allow minimization over feasible prefixes.

An interval with no earlier copies allows a missing word and its copy to be
installed at a boundary, so the minimum must take a value at most that word.
The two remaining estimates concern the largest width and the gaps between copies,
without requiring gap alignment with any term or any prescribed value. With
w the digit length of N, a gap of length 4w loses at most 3w waiting for the
next boundary. Eventually w covers a fixed m plus twice its width. Injectivity
excludes indefinitely late choices at most m.

Both estimates are open. A finite replay through N=180000 had maximum width 11
and an unforced interval of length 60 in the last 60000 steps. This only tests
the scale of the estimates.
-/

namespace OMA.R_oeis_a322467_R2
open OMA.S_oeis_a322467

theorem start_succ (a : ℕ → ℕ) (n : ℕ) :
    startOf a (n+1) = startOf a n + (digits (a n)).length := by
  simp [startOf, Finset.sum_range_succ]

theorem start_eq {a b : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, a i = b i) {k : ℕ} (hk : k ≤ n) :
    startOf a k = startOf b k := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)]

theorem width {m : ℕ} (hm : 0 < m) : 0 < (digits m).length := by
  simp only [digits, List.length_reverse]
  exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hm.ne')

theorem small (m : ℕ) (j : Fin (digits m).length) : (digits m).get j < 10 := by
  apply Nat.digits_lt_base (by decide : 1 < 10)
  have := List.get_mem (digits m) j
  simpa only [digits, List.mem_reverse] using this

theorem leading {m : ℕ} (hm : 0 < m) :
    (digits m).get ⟨0,width hm⟩ ≠ 0 := by
  have h := Nat.getLast_digit_ne_zero 10 hm.ne'
  rw [List.getLast_eq_getElem] at h
  simp only [digits, List.get_eq_getElem, List.getElem_reverse, Nat.sub_zero]
  exact h

theorem long_word (u : ℕ → ℕ) (hu : ∀ t, u t < 10) (s L : ℕ) (hL : 2 ≤ L)
    (hz : u s ≠ 0) :
    ∃ z : ℕ, 1 < z ∧ (digits z).length = L ∧
      ∀ j : Fin (digits z).length, u (s + j.val) = (digits z).get j := by
  let w := List.ofFn (fun j : Fin L => u (s + j.val))
  let z := Nat.ofDigits 10 w.reverse
  have hw : w.length = L := List.length_ofFn
  have h : digits z = w := by
    have hh : ∀ d ∈ w.reverse, d < 10 := by
      intro d hd
      rw [List.mem_reverse] at hd
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
      exact hu _
    have ht : ∀ h : w.reverse ≠ [], w.reverse.getLast h ≠ 0 := by
      intro h
      rw [List.getLast_reverse, List.head_eq_getElem]
      simp only [w, List.getElem_ofFn, Nat.add_zero]
      exact hz
    unfold digits z
    rw [Nat.digits_ofDigits 10 (by decide) _ hh ht, List.reverse_reverse]
  have hl := congrArg List.length h |>.trans hw
  refine ⟨z, ?_, hl, ?_⟩
  · by_contra! hle
    interval_cases z <;> norm_num [digits] at hl <;> omega
  · intro j
    rw [List.get_eq_getElem]
    simp only [h, w, List.getElem_ofFn]

theorem step (P : (ℕ → ℕ) → ℕ → Prop) (hp : P = fun (a : ℕ → ℕ) (n : ℕ) =>
    (∀ i < n, 0 < a i) ∧ (∀ i < n, ∀ j < n, a i = a j → i = j) ∧
    ∃ u : ℕ → ℕ, (∀ t, u t < 10) ∧ u (startOf a n) ≠ 0 ∧
      ∀ i < n, ∀ j : Fin (digits (a i)).length,
        u (startOf a i + j.val) = (digits (a i)).get j ∧
        u (startOf a (i+1) + a i - 1 + j.val) = (digits (a i)).get j)
    (a : ℕ → ℕ) (n : ℕ) (ha : P a n) :
    ∃ b : ℕ → ℕ, (∀ i < n, b i = a i) ∧ P b (n+1) := by
  rw [hp] at ha ⊢
  obtain ⟨pos,inj,u,hu,hz,ok⟩ := ha
  let s := startOf a n
  let L := (Finset.range n).sup (fun i => startOf a (i+1) + a i + (digits (a i)).length) + 2
  have big (i : ℕ) (hi : i < n) :
      startOf a (i+1) + a i + (digits (a i)).length < L := by
    have := Finset.le_sup (f := fun i => startOf a (i+1) + a i + (digits (a i)).length)
      (Finset.mem_range.mpr hi)
    unfold L
    omega
  obtain ⟨z,hz1,hl,hd⟩ := long_word u hu s L (by unfold L; omega) hz
  let b := Function.update a n z
  have old : ∀ i < n, b i = a i := fun i hi => Function.update_of_ne hi.ne _ _
  have bn : b n = z := Function.update_self _ _ _
  have fresh (i : ℕ) (hi : i < n) : a i ≠ z := by
    have t := big i hi
    intro e
    rw [e, hl] at t
    omega
  have e : startOf b (n+1) = s+L := by
    rw [start_succ, start_eq old le_rfl, bn, hl]
  let v := fun t => if t < s+L then u t else if t < s+L+z-1 then 1 else u (s+(t-(s+L+z-1)))
  refine ⟨b,old,?_,?_,v,?_,?_,?_⟩
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · rw [old i hi]; exact pos _ hi
    · omega
  · intro i hi j hj hij
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl <;>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl
    · exact inj i hi j hj (by rw [← old i hi, ← old j hj, hij])
    · exact (fresh i hi (by rw [← old i hi,hij,bn])).elim
    · exact (fresh j hj (by rw [← old j hj,← hij,bn])).elim
    · rfl
  · intro t
    dsimp [v]
    split_ifs <;> first | exact hu _ | decide
  · rw [e]
    simp [v, show s + L < s + L + z - 1 by omega]
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · rw [old i hi, start_eq old hi.le, start_eq old hi]
      intro j
      have := big i hi
      have := start_succ a i
      have := j.isLt
      simpa only [v, if_pos (show startOf a i + j.val < s+L by omega),
        if_pos (show startOf a (i+1) + a i - 1 + j.val < s+L by omega)] using ok i hi j
    · rw [bn, e, start_eq old le_rfl]
      intro j
      have := j.isLt
      change v (s + j.val) = _ ∧ _
      constructor
      · simpa only [v, if_pos (show s + j.val < s+L by omega)] using hd j
      · simp only [v, if_neg (show ¬ s+L+z-1+j.val < s+L by omega),
          if_neg (show ¬ s+L+z-1+j.val < s+L+z-1 by omega), Nat.add_sub_cancel_left]
        exact hd j

theorem equiv (P : (ℕ → ℕ) → ℕ → Prop) (hp : P = fun (a : ℕ → ℕ) (n : ℕ) =>
    (∀ i < n, 0 < a i) ∧ (∀ i < n, ∀ j < n, a i = a j → i = j) ∧
    ∃ u : ℕ → ℕ, (∀ t, u t < 10) ∧ u (startOf a n) ≠ 0 ∧
      ∀ i < n, ∀ j : Fin (digits (a i)).length,
        u (startOf a i + j.val) = (digits (a i)).get j ∧
        u (startOf a (i+1) + a i - 1 + j.val) = (digits (a i)).get j)
    (a : ℕ → ℕ) : Allowed a ↔ ∀ n, P a n := by
  have sm (pos : ∀ i, 0 < a i) : StrictMono (startOf a) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [start_succ]
    exact Nat.lt_add_of_pos_right (width (pos n))
  rw [hp]
  constructor
  · rintro ⟨inj,pos,copy⟩ n
    have unique (k d e : ℕ) (h : DigitAt a k d) (h' : DigitAt a k e) : d = e := by
      obtain ⟨i,j,hi,rfl⟩ := h
      obtain ⟨l,r,hl,rfl⟩ := h'
      have hi' := j.isLt
      have hl' := r.isLt
      rcases lt_trichotomy i l with h|rfl|h
      · have hb := (sm pos).monotone (show i+1 ≤ l from h)
        rw [start_succ] at hb
        omega
      · have : j = r := Fin.ext (by omega)
        rw [this]
      · have hb := (sm pos).monotone (show l+1 ≤ i from h)
        rw [start_succ] at hb
        omega
    classical
    let u : ℕ → ℕ := fun k => if h : ∃ d, DigitAt a k d then h.choose else 1
    have eq (k d : ℕ) (h : DigitAt a k d) : u k = d := by
      have ex : ∃ d, DigitAt a k d := ⟨d,h⟩
      exact (dif_pos ex).trans (unique k _ d ex.choose_spec h)
    refine ⟨fun i _ => pos i, fun _ _ _ _ h => inj h, u, ?_, ?_, ?_⟩
    · intro t
      dsimp [u]
      split
      · rename_i h
        obtain ⟨i,j,_,hj⟩ := h.choose_spec
        rw [← hj]
        exact small _ _
      · decide
    · have h := leading (pos n)
      rw [eq _ _ (show DigitAt a (startOf a n) ((digits (a n)).get ⟨0,width (pos n)⟩)
          from ⟨n,_,rfl,rfl⟩)]
      exact h
    · intro i _ j
      exact ⟨eq _ _ ⟨i,j,rfl,rfl⟩,eq _ _ (copy i j)⟩
  · intro h
    have pos : ∀ i, 0 < a i := fun i => (h (i+1)).1 i (by omega)
    refine ⟨fun {i j} hij => (h (i+j+1)).2.1 i (by omega) j (by omega) hij, pos, ?_⟩
    intro i j
    let k := startOf a (i+1) + a i - 1 + j.val
    have hs := sm pos
    have ex : ∃ l, k < startOf a (l+1) :=
      ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (hs.id_le _)⟩
    let l := Nat.find ex
    have hlo : startOf a l ≤ k := by
      rcases e : l with _|r
      · simp [startOf]
      · exact le_of_not_gt (Nat.find_min ex (show r < l by omega))
    have hhi : k < startOf a (l+1) := Nat.find_spec ex
    rw [start_succ] at hhi
    let t : Fin (digits (a l)).length := ⟨k-startOf a l, by omega⟩
    have ht : startOf a l + t.val = k := Nat.add_sub_of_le hlo
    obtain ⟨u,_,_,ok⟩ := (h (i+l+1)).2.2
    exact ⟨l,t,ht,(ok l (by omega) t).1.symm.trans
      ((congrArg u ht).trans (ok i (by omega) j).2)⟩

theorem build (P : (ℕ → ℕ) → ℕ → Prop) (hp : P = fun (a : ℕ → ℕ) (n : ℕ) =>
    (∀ i < n, 0 < a i) ∧ (∀ i < n, ∀ j < n, a i = a j → i = j) ∧
    ∃ u : ℕ → ℕ, (∀ t, u t < 10) ∧ u (startOf a n) ≠ 0 ∧
      ∀ i < n, ∀ j : Fin (digits (a i)).length,
        u (startOf a i + j.val) = (digits (a i)).get j ∧
        u (startOf a (i+1) + a i - 1 + j.val) = (digits (a i)).get j) :
    ∃ a : ℕ → ℕ, Allowed a ∧ (∀ b, Allowed b → a = b ∨ Earlier a b) ∧
      ∀ n b, (∀ i < n, b i = a i) → P b (n+1) → a n ≤ b n := by
  classical
  let W := fun n => {a : ℕ → ℕ // P a n}
  have next (n : ℕ) (x : W n) :
      ∃ y : W (n+1), (∀ i < n, y.val i = x.val i) ∧
        ∀ b, (∀ i < n, b i = x.val i) → P b (n+1) → y.val n ≤ b n := by
    let Q := fun k => ∃ b, (∀ i < n, b i = x.val i) ∧ P b (n+1) ∧ b n = k
    obtain ⟨b,hb,hb'⟩ := step P hp x.val n x.property
    have ex : ∃ k, Q k := ⟨_,b,hb,hb',rfl⟩
    obtain ⟨c,hc,hc',e⟩ := Nat.find_spec ex
    exact ⟨⟨c,hc'⟩,hc,fun d hd hd' => e.le.trans (Nat.find_min' ex ⟨d,hd,hd',rfl⟩)⟩
  have zero : P (fun _ => 1) 0 := by
    rw [hp]
    exact ⟨by simp, by simp, fun _ => 1, fun _ => (by decide : 1 < 10), (by decide : (1 : ℕ) ≠ 0), by simp⟩
  let f : ∀ n, W n := Nat.rec (motive := W) ⟨_,zero⟩ (fun n x => (next n x).choose)
  let a := fun i => (f (i+1)).val i
  have stable (n i : ℕ) (hi : i < n) : (f n).val i = a i := by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · exact ((next n (f n)).choose_spec.1 i hi).trans (ih hi)
      · rfl
  have low (n : ℕ) (b : ℕ → ℕ) (e : ∀ i < n, b i = a i) (h : P b (n+1)) :
      a n ≤ b n :=
    (next n (f n)).choose_spec.2 b (fun i hi => (e i hi).trans (stable n i hi).symm) h
  refine ⟨a,(equiv P hp a).mpr ?_,?_,low⟩
  · intro n
    have h := (congrFun (congrFun hp (f n).val) n).mp (f n).property
    apply (congrFun (congrFun hp a) n).mpr
    obtain ⟨pos,inj,u,hu,hz,ok⟩ := h
    refine ⟨?_,?_,u,hu,?_,?_⟩
    · intro i hi
      rw [← stable n i hi]
      exact pos i hi
    · intro i hi j hj e
      exact inj i hi j hj (by rw [stable n i hi,stable n j hj,e])
    · rwa [start_eq (stable n) le_rfl] at hz
    · intro i hi
      have hh := ok i hi
      rw [start_eq (stable n) hi.le, start_eq (stable n) hi, stable n i hi] at hh
      exact hh
  · intro b hb
    by_cases h : a = b
    · exact Or.inl h
    right
    have ex : ∃ i, a i ≠ b i := not_forall.mp (mt funext h)
    let i := Nat.find ex
    have e : ∀ j < i, a j = b j := fun j hj => not_not.mp (Nat.find_min ex hj)
    exact ⟨i,e,lt_of_le_of_ne (low i b (fun j hj => (e j hj).symm)
      ((equiv P hp b).mp hb _)) (Nat.find_spec ex)⟩

theorem insert_word (P : (ℕ → ℕ) → ℕ → Prop) (hp : P = fun (a : ℕ → ℕ) (n : ℕ) =>
    (∀ i < n, 0 < a i) ∧ (∀ i < n, ∀ j < n, a i = a j → i = j) ∧
    ∃ u : ℕ → ℕ, (∀ t, u t < 10) ∧ u (startOf a n) ≠ 0 ∧
      ∀ i < n, ∀ j : Fin (digits (a i)).length,
        u (startOf a i + j.val) = (digits (a i)).get j ∧
        u (startOf a (i+1) + a i - 1 + j.val) = (digits (a i)).get j)
    (a : ℕ → ℕ) (ha : Allowed a)
    (low : ∀ n b, (∀ i < n, b i = a i) → P b (n+1) → a n ≤ b n)
    (m n : ℕ) (hm : 0 < m) (missing : ∀ i, a i ≠ m)
    (gap : ∀ i < n, ∀ j : Fin (digits (a i)).length,
      let t := startOf a (i+1) + a i - 1 + j.val
      t < startOf a n ∨ startOf a n + m + 2 * (digits m).length ≤ t) :
    a n ≤ m := by
  let b := Function.update a n m
  have old : ∀ i < n, b i = a i := fun i hi => Function.update_of_ne hi.ne _ _
  have bn : b n = m := Function.update_self _ _ _
  rw [← bn]
  apply low n b old
  have h := (equiv P hp a).mp ha n
  rw [hp] at h ⊢
  obtain ⟨pos,inj,u,hu,_,ok⟩ := h
  let s := startOf a n
  let d := (digits m).length
  let t := s+d+m-1
  let v : ℕ → ℕ := fun k =>
    if k < s ∨ s+m+2*d ≤ k then u k
    else if h : k-s < d then (digits m)[k-s]
    else if h : k-t < d ∧ t ≤ k then (digits m)[k-t]'h.1
    else 1
  have keep (k : ℕ) (hk : k < s ∨ s+m+2*d ≤ k) : v k = u k := if_pos hk
  have bound : s+d ≤ t := by unfold t; omega
  have right (j : Fin (digits m).length) : v (t + j.val) = (digits m).get j := by
    have hj : j.val < d := j.isLt
    have ht : t + j.val < s+m+2*d := by unfold t; omega
    dsimp [v]
    rw [if_neg (by omega),dif_neg (by omega),dif_pos (by omega)]
    simp
  have e : startOf b (n+1) = s+d := by
    rw [start_succ, start_eq old le_rfl, bn]
  refine ⟨?_,?_,v,?_,?_,?_⟩
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · rw [old i hi]; exact pos _ hi
    · omega
  · intro i hi j hj hij
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl <;>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl
    · exact inj i hi j hj (by rw [← old i hi, ← old j hj, hij])
    · exact (missing i (by rw [← old i hi,hij,bn])).elim
    · exact (missing j (by rw [← old j hj,← hij,bn])).elim
    · rfl
  · intro k
    dsimp [v]
    split_ifs with h1 h2 h3
    · exact hu _
    · exact small m ⟨_,h2⟩
    · exact small m ⟨_,h3.1⟩
    · decide
  · rw [e]
    by_cases et : t = s+d
    · have h0 := right ⟨0,width hm⟩
      rw [et] at h0
      exact h0.trans_ne (leading hm)
    · dsimp [v]
      rw [if_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
      decide
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · rw [old i hi, start_eq old hi.le, start_eq old hi]
      intro j
      have hmono : Monotone (startOf a) := monotone_nat_of_le_succ (by
        intro k; rw [start_succ]; omega)
      have hs : startOf a (i+1) ≤ s := hmono hi
      rw [start_succ] at hs
      have := j.isLt
      rw [keep _ (Or.inl (by omega)),keep _ (gap i hi j)]
      exact ok i hi j
    · rw [bn,e,start_eq old le_rfl]
      intro j
      refine ⟨?_,right j⟩
      have hj : j.val < d := j.isLt
      change v (s + j.val) = _
      dsimp [v]
      rw [if_neg (by omega),dif_pos (by omega)]
      simp

/-- Eventual upper bound on the longest term through the first N terms. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, Allowed a → (∀ b, Allowed b → a = b ∨ Earlier a b) →
    ∃ B : ℕ, ∀ N ≥ B, ∀ i < N, (digits (a i)).length ≤ 3 * (digits N).length

/-- Long gaps in the union of intervals occupied by the first N duplicate blocks.
The gap need not begin at a term boundary. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, Allowed a → (∀ b, Allowed b → a = b ∨ Earlier a b) →
    ∀ B : ℕ, ∃ N k : ℕ, B ≤ N ∧ B ≤ k ∧ k < startOf a N ∧
      ∀ i < N, ∀ j : Fin (digits (a i)).length,
        let t := startOf a (i+1) + a i - 1 + j.val
        t < k ∨ k + 4 * (digits N).length ≤ t

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a322467.main := by
  intro growth holes
  let P := fun (a : ℕ → ℕ) (n : ℕ) =>
      (∀ i < n, 0 < a i) ∧ (∀ i < n, ∀ j < n, a i = a j → i = j) ∧
      ∃ u : ℕ → ℕ, (∀ t, u t < 10) ∧ u (startOf a n) ≠ 0 ∧
        ∀ i < n, ∀ j : Fin (digits (a i)).length,
          u (startOf a i + j.val) = (digits (a i)).get j ∧
          u (startOf a (i+1) + a i - 1 + j.val) = (digits (a i)).get j
  obtain ⟨a,ha,hl,low⟩ := build P rfl
  refine ⟨a,ha,hl,?_⟩
  intro m hm
  by_contra! h
  obtain ⟨B,hB⟩ := growth a ha hl
  have sm : StrictMono (startOf a) := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [start_succ]
    exact Nat.lt_add_of_pos_right (width (ha.2.1 i))
  have late : ∃ J, ∀ i ≥ J, m < a i := by
    have hf : {i | a i ≤ m}.Finite := (Set.finite_Iic m).preimage ha.1.injOn
    obtain ⟨r,hr⟩ := hf.bddAbove
    refine ⟨r+1, fun i hi => Classical.byContradiction fun he => ?_⟩
    have : i ≤ r := hr (show i ∈ {i | a i ≤ m} from le_of_not_gt he)
    omega
  obtain ⟨J,hJ⟩ := late
  let D := m + 2 * (digits m).length
  obtain ⟨N,k,hN,hk,hkN,hole⟩ := holes a ha hl (B + startOf a J + 10^D)
  have size : D < (digits N).length := by
    have hw : N < 10 ^ (digits N).length := by
      simpa only [digits, List.length_reverse] using
        (Nat.lt_base_pow_length_digits (m := N) (b := 10) (by decide))
    by_contra! hle
    have := Nat.pow_le_pow_right (by decide : 0 < 10) hle
    omega
  have ex : ∃ n, k < startOf a n := ⟨N,hkN⟩
  let n := Nat.find ex
  have ns : k < startOf a n := Nat.find_spec ex
  have nn : n ≤ N := Nat.find_min' ex hkN
  have large : J ≤ n := by
    have hJ' : startOf a J ≤ k :=
      le_trans (Nat.le_add_left _ B) (le_trans (Nat.le_add_right _ (10^D)) hk)
    exact (sm.le_iff_le).mp (hJ'.trans ns.le)
  have ne : n ≠ 0 := by
    intro e
    rw [e] at ns
    simp [startOf] at ns
  have bound : startOf a n ≤ k + 3 * (digits N).length := by
    have hpre : startOf a (n-1) ≤ k := le_of_not_gt (Nat.find_min ex (show n-1 < n by omega))
    have prev : n-1 < n := Nat.sub_lt (Nat.pos_of_ne_zero ne) (by decide)
    have hh := hB N ((Nat.le_add_right B (startOf a J)).trans ((Nat.le_add_right _ (10^D)).trans hN)) (n-1) (lt_of_lt_of_le prev nn)
    have hs := start_succ a (n-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hs
    omega
  apply (not_le_of_gt (hJ n large))
  apply insert_word P rfl a ha low m n hm h
  intro i hi j
  have hh := hole i (lt_of_lt_of_le hi nn) j
  dsimp only at hh ⊢
  unfold D at size
  omega

end OMA.R_oeis_a322467_R2

