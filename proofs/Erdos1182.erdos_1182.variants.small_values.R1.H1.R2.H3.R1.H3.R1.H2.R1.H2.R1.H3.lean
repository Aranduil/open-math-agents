import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H3
open SimpleGraph Finset

private def edgeBit (p i j : ℕ) : Bool :=
  i != j && p.testBit (max i j * (max i j - 1) / 2 + min i j)

private def nbrMask (k p u : ℕ) : ℕ :=
  (List.range k).foldr (fun v acc => if edgeBit p u v then acc ||| (1 <<< v) else acc) 0

private def adjsOf (k p : ℕ) : List ℕ :=
  (List.range k).map (nbrMask k p)

private def popcount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i + 1, m => popcount i m + (if m.testBit i then 1 else 0)

private def buildERows (allK s : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | u, a :: rest =>
      (if s.testBit u then ((a &&& (allK ^^^ s)) <<< 1) ||| 1 else a <<< 1) ::
      buildERows allK s (u + 1) rest

private def buildE (adjs : List ℕ) (allK s : ℕ) : List ℕ :=
  (s <<< 1) :: buildERows allK s 0 adjs

private def Ordered (k p s : ℕ) : Prop :=
  ∀ i j, i < j → j < k → (adjsOf k p).getD i 0 = (adjsOf k p).getD j 0 →
    s.testBit j = true → s.testBit i = true

private lemma edgeBit_symm (p i j : ℕ) : edgeBit p i j = edgeBit p j i := by
  by_cases h : i = j
  · subst h; rfl
  · have h1 : (i != j) = true := bne_iff_ne.mpr h
    have h2 : (j != i) = true := bne_iff_ne.mpr (Ne.symm h)
    simp [edgeBit, max_comm i j, min_comm i j, h1, h2]

private lemma testBit_one_shiftLeft (u v : ℕ) : (1 <<< u).testBit v = decide (u = v) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private lemma testBit_allK (k v : ℕ) : ((1 <<< k) - 1).testBit v = decide (v < k) := by
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.testBit_two_pow_sub_one k v

private lemma testBit_foldr_cond_or {l : List ℕ} {P : ℕ → Bool} {f : ℕ → ℕ} {v : ℕ} :
    (l.foldr (fun x acc => if P x then acc ||| f x else acc) 0).testBit v = true ↔
      ∃ x ∈ l, P x = true ∧ (f x).testBit v = true := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, List.mem_cons]
    cases hP : P a
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨x, hx, hpx, hfx⟩; exact ⟨x, Or.inr hx, hpx, hfx⟩
      · rintro ⟨x, rfl | hx, hpx, hfx⟩
        · simp [hP] at hpx
        · exact ⟨x, hx, hpx, hfx⟩
    · simp only [↓reduceIte, Nat.testBit_or, Bool.or_eq_true, ih]
      constructor
      · rintro (⟨x, hx, hpx, hfx⟩ | h)
        · exact ⟨x, Or.inr hx, hpx, hfx⟩
        · exact ⟨a, Or.inl rfl, hP, h⟩
      · rintro ⟨x, rfl | hx, hpx, hfx⟩
        · exact Or.inr hfx
        · exact Or.inl ⟨x, hx, hpx, hfx⟩

private lemma testBit_foldr_ite_or {l : List ℕ} {P : ℕ → Prop} [DecidablePred P] {f : ℕ → ℕ} {v : ℕ} :
    (l.foldr (fun x acc => if P x then acc ||| f x else acc) 0).testBit v = true ↔
      ∃ x ∈ l, P x ∧ (f x).testBit v = true := by
  have h := testBit_foldr_cond_or (l := l) (P := fun x => decide (P x)) (f := f) (v := v)
  simpa only [decide_eq_true_eq] using h

private lemma testBit_nbrMask (k p u v : ℕ) :
    (nbrMask k p u).testBit v = true ↔ v < k ∧ edgeBit p u v = true := by
  unfold nbrMask
  rw [testBit_foldr_cond_or]
  constructor
  · rintro ⟨x, hx, he, hbit⟩
    rw [testBit_one_shiftLeft, decide_eq_true_eq] at hbit
    subst hbit
    exact ⟨List.mem_range.mp hx, he⟩
  · rintro ⟨hv, he⟩
    exact ⟨v, List.mem_range.mpr hv, he, by rw [testBit_one_shiftLeft, decide_eq_true_eq]⟩

private lemma getD_adjsOf {k p u : ℕ} (hu : u < k) :
    (adjsOf k p).getD u 0 = nbrMask k p u := by
  unfold adjsOf
  simp [List.getD_eq_getElem?_getD, hu]

private lemma popcount_eq_card (k m : ℕ) :
    popcount k m = ((Finset.range k).filter (fun i => m.testBit i = true)).card := by
  induction k with
  | zero => simp [popcount]
  | succ k ih =>
    simp only [popcount, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : m.testBit k = true
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp)]
    · rw [if_neg h, if_neg h, add_zero]

private lemma buildERows_eq_map (allK s : ℕ) (l : List ℕ) (u : ℕ) :
    buildERows allK s u l =
      (List.range l.length).map (fun i =>
        let a := l.getD i 0
        if s.testBit (u + i) then ((a &&& (allK ^^^ s)) <<< 1) ||| 1 else a <<< 1) := by
  induction l generalizing u with
  | nil => rfl
  | cons a rest ih =>
    simp only [buildERows, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.getD_cons_zero, Nat.add_zero, List.map_map]
    congr 1
    rw [ih (u + 1)]
    apply List.map_congr_left
    intro i _
    simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1 i]

private lemma getD_buildERows {k p s i' : ℕ} (hi' : i' < k) :
    (buildERows ((1 <<< k) - 1) s 0 (adjsOf k p)).getD i' 0 =
      if s.testBit i' then ((nbrMask k p i' &&& (((1 <<< k) - 1) ^^^ s)) <<< 1) ||| 1
      else nbrMask k p i' <<< 1 := by
  rw [buildERows_eq_map]
  have hlen : (adjsOf k p).length = k := by simp [adjsOf]
  rw [hlen, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simp [hi']), List.getElem_range]
  simp only [Option.map_some, Option.getD_some, Nat.zero_add, getD_adjsOf hi']

private lemma getD_buildE_succ {k p s i' : ℕ} (hi' : i' < k) :
    (buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (i' + 1) 0 =
      if s.testBit i' then ((nbrMask k p i' &&& (((1 <<< k) - 1) ^^^ s)) <<< 1) ||| 1
      else nbrMask k p i' <<< 1 := by
  unfold buildE
  rw [List.getD_cons_succ, getD_buildERows hi']

private lemma testBit_buildE {k p s i j : ℕ} (hi : i < k + 1) (hj : j < k + 1) :
    ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD i 0).testBit j = true ↔
      if i = 0 then j ≠ 0 ∧ s.testBit (j - 1) = true
      else if j = 0 then s.testBit (i - 1) = true
      else edgeBit p (i - 1) (j - 1) = true ∧ ¬ (s.testBit (i - 1) = true ∧ s.testBit (j - 1) = true) := by
  cases i with
  | zero =>
    unfold buildE
    simp only [List.getD_cons_zero, ↓reduceIte]
    cases j with
    | zero => simp
    | succ j' => simp [Nat.testBit_shiftLeft]
  | succ i' =>
    have hi' : i' < k := by omega
    rw [getD_buildE_succ hi']
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    cases j with
    | zero =>
      simp only [↓reduceIte]
      cases hsi : s.testBit i' <;> simp
    | succ j' =>
      have hj' : j' < k := by omega
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h1j : (1 : ℕ).testBit (j' + 1) = false := by
        simpa [show 0 ≠ j' + 1 by omega] using testBit_one_shiftLeft 0 (j' + 1)
      have hge1 : 1 ≤ j' + 1 := by omega
      cases hsi : s.testBit i'
      · simp only [Bool.false_eq_true, false_and, not_false_eq_true, and_true, ↓reduceIte,
          Nat.testBit_shiftLeft, hge1, decide_true, Bool.true_and, Nat.add_sub_cancel,
          testBit_nbrMask, hj', true_and]
      · simp only [true_and, ↓reduceIte, Nat.testBit_or, h1j, Bool.or_false,
          Nat.testBit_shiftLeft, hge1, decide_true, Bool.true_and, Nat.add_sub_cancel,
          Nat.testBit_and, Nat.testBit_xor, testBit_allK, hj', decide_true, Bool.and_eq_true,
          testBit_nbrMask, true_and, Bool.true_bne, Bool.not_eq_true']
        cases s.testBit j' <;> simp

private lemma testBit_buildE_symm {k p s i j : ℕ} (hi : i < k + 1) (hj : j < k + 1) :
    ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD i 0).testBit j =
    ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD j 0).testBit i := by
  apply Bool.eq_iff_iff.mpr
  rw [testBit_buildE hi hj, testBit_buildE hj hi]
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j = 0 <;> simp [hj0]
  · by_cases hj0 : j = 0
    · subst hj0; simp [hi0]
    · simp [hi0, hj0, edgeBit_symm, and_comm]

private lemma must_spec {k p r s : ℕ}
    (hdeg : ∀ u < k, r ≤ popcount (k + 1) ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (u + 1) 0)) :
    let must := (List.range k).foldr (fun u acc =>
      if popcount k ((adjsOf k p).getD u 0) < r then acc ||| (1 <<< u) else acc) 0
    (∀ u ≥ k, must.testBit u = false) ∧
    (∀ u < k, must.testBit u = true → s.testBit u = true) := by
  intro must
  have hmust_bit (u : ℕ) : must.testBit u = true ↔ u < k ∧ popcount k ((adjsOf k p).getD u 0) < r := by
    unfold must
    rw [testBit_foldr_ite_or]
    constructor
    · rintro ⟨x, hx, hlt, hb⟩
      rw [testBit_one_shiftLeft, decide_eq_true_eq] at hb
      subst hb
      exact ⟨List.mem_range.mp hx, hlt⟩
    · rintro ⟨hu, hlt⟩
      exact ⟨u, List.mem_range.mpr hu, hlt, by rw [testBit_one_shiftLeft, decide_eq_true_eq]⟩
  refine ⟨fun u hu => Bool.eq_false_iff.mpr fun h => by have := (hmust_bit u).mp h; omega, ?_⟩
  intro u hu hm
  have hlt := ((hmust_bit u).mp hm).2
  by_contra hns
  have hsf : s.testBit u = false := Bool.eq_false_iff.mpr hns
  have hdeg_u := hdeg u hu
  have heq : popcount (k + 1) ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (u + 1) 0) =
      popcount k ((adjsOf k p).getD u 0) := by
    rw [popcount_eq_card, popcount_eq_card]
    refine Finset.card_bij (fun j _ => j - 1) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      have htb := (testBit_buildE (by omega : u + 1 < k + 1) hj.1).mp hj.2
      cases j with
      | zero => simp [hsf] at htb
      | succ j' =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hsf, Bool.false_eq_true,
          false_and, not_false_eq_true, and_true] at htb
        refine ⟨by omega, ?_⟩
        rw [getD_adjsOf hu, testBit_nbrMask]
        exact ⟨by omega, htb⟩
    · intro j1 hj1 j2 hj2 heq
      simp only [Finset.mem_filter, Finset.mem_range] at hj1 hj2
      have h1 := (testBit_buildE (by omega : u + 1 < k + 1) hj1.1).mp hj1.2
      have h2 := (testBit_buildE (by omega : u + 1 < k + 1) hj2.1).mp hj2.2
      cases j1 with
      | zero => simp [hsf] at h1
      | succ a =>
        cases j2 with
        | zero => simp [hsf] at h2
        | succ b => simp at heq; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨j + 1, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [testBit_buildE (by omega : u + 1 < k + 1) (by omega : j + 1 < k + 1)]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hsf, Bool.false_eq_true,
        false_and, not_false_eq_true, and_true]
      rw [getD_adjsOf hu, testBit_nbrMask] at hj
      exact hj.2.2
  omega

private def tb (m n : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m n) 2) 1

private lemma tb_eq (m n : ℕ) : tb m n = m.testBit n := by
  have e : tb m n = Nat.beq (m >>> n % 2) 1 := rfl
  rw [e, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ n) with h | h <;> rw [h] <;> rfl

private noncomputable def lorB (f : ℕ → ℕ) (N : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun n ih => Nat.lor (f n) ih) N

private noncomputable def allB (f : ℕ → Bool) (N : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun n ih => and (f n) ih) N

private noncomputable def lorL (f : ℕ → ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.lor (f a) ih) l

private noncomputable def fc (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (f 0) (fun m _ => f (Nat.succ m)) n

private lemma fc_eq (n : ℕ) (f : ℕ → ℕ) : fc n f = f n := by cases n <;> rfl

private lemma lorB_spec {f : ℕ → ℕ} {N s : ℕ} :
    (lorB f N).testBit s = true ↔ ∃ n < N, (f n).testBit s = true := by
  induction N with
  | zero => simp [lorB]
  | succ n ih =>
    have e : lorB f (n + 1) = f n ||| lorB f n := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨a, b, c⟩)
      · exact ⟨n, by omega, h⟩
      · exact ⟨a, by omega, c⟩
    · rintro ⟨a, b, c⟩
      by_cases h : a = n
      · exact Or.inl (h ▸ c)
      · exact Or.inr ⟨a, by omega, c⟩

private lemma allB_spec {f : ℕ → Bool} {N : ℕ} (h : allB f N = true) : ∀ n < N, f n = true := by
  induction N with
  | zero => intro n hn; omega
  | succ n ih =>
    have e : allB f (n + 1) = (f n && allB f n) := rfl
    rw [e, Bool.and_eq_true] at h
    intro a ha
    by_cases h' : a = n
    · exact h' ▸ h.1
    · exact ih h.2 a (by omega)

private lemma lorL_spec {f : ℕ → ℕ} {l : List ℕ} {s : ℕ} (h : (lorL f l).testBit s = true) :
    ∃ a ∈ l, (f a).testBit s = true := by
  induction l with
  | nil => simp [lorL] at h
  | cons a l ih =>
    have e : lorL f (a :: l) = f a ||| lorL f l := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨a, by simp, h⟩
    · obtain ⟨b, hb, hh⟩ := ih h
      exact ⟨b, by simp [hb], hh⟩

private def full (k : ℕ) : ℕ := Nat.sub (Nat.pow 2 (Nat.pow 2 k)) 1

private lemma full_bit (k s : ℕ) : (full k).testBit s = decide (s < 2 ^ k) := by
  have e : full k = 2 ^ (2 ^ k) - 1 := rfl
  rw [e, Nat.testBit_two_pow_sub_one]

private noncomputable def fX (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun k ih u =>
    cond (Nat.beq u k) (Nat.shiftLeft (full k) (Nat.pow 2 k))
      (Nat.lor (ih u) (Nat.shiftLeft (ih u) (Nat.pow 2 k)))) k

private noncomputable def fY (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun k ih u =>
    cond (Nat.beq u k) (full k)
      (Nat.lor (ih u) (Nat.shiftLeft (ih u) (Nat.pow 2 k)))) k

private noncomputable def fC (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun t => Nat.rec (motive := fun _ => ℕ) 1 (fun _ _ => 0) t)
    (fun k ih t => Nat.rec (motive := fun _ => ℕ) (full (Nat.succ k))
      (fun a _ => Nat.lor (ih (Nat.succ a)) (Nat.shiftLeft (ih a) (Nat.pow 2 k))) t) k

private lemma shl_bit {x k s : ℕ} (h : (x <<< (2 ^ k)).testBit s = true) :
    ∃ d, s = 2 ^ k + d ∧ x.testBit d = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨s - 2 ^ k, by omega, h.2⟩

private lemma lt_of_bit {d k u : ℕ} (hd : d < 2 ^ k) (h : d.testBit u = true) : u < k := by
  by_contra hh
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hd (Nat.pow_le_pow_right (by omega) (not_lt.mp hh)))
  rw [this] at h
  exact Bool.noConfusion h

private lemma fX_spec (k : ℕ) : ∀ u s, (fX k u).testBit s = true → s < 2 ^ k ∧ s.testBit u = true := by
  induction k with
  | zero =>
    intro u s h
    have e : fX 0 u = 0 := rfl
    simp [e] at h
  | succ k ih =>
    intro u s h
    have e : fX (k + 1) u = cond (Nat.beq u k) (full k <<< (2 ^ k)) (fX k u ||| fX k u <<< (2 ^ k)) := rfl
    have p2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    rw [e] at h
    cases hb : Nat.beq u k with
    | true =>
      have hu := Nat.eq_of_beq_eq_true hb
      subst hu
      rw [hb] at h
      obtain ⟨d, rfl, hd⟩ := shl_bit h
      rw [full_bit, decide_eq_true_eq] at hd
      refine ⟨by omega, ?_⟩
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hd]
      rfl
    | false =>
      rw [hb] at h
      change (fX k u ||| fX k u <<< (2 ^ k)).testBit s = true at h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨a, b⟩ := ih u s h
        exact ⟨by omega, b⟩
      · obtain ⟨d, rfl, hd⟩ := shl_bit h
        obtain ⟨a, b⟩ := ih u d hd
        refine ⟨by omega, ?_⟩
        rw [Nat.testBit_two_pow_add_gt (lt_of_bit a b)]
        exact b

private lemma fY_spec (k : ℕ) : ∀ u s, (fY k u).testBit s = true → s < 2 ^ k ∧ s.testBit u = false := by
  induction k with
  | zero =>
    intro u s h
    have e : fY 0 u = 0 := rfl
    simp [e] at h
  | succ k ih =>
    intro u s h
    have e : fY (k + 1) u = cond (Nat.beq u k) (full k) (fY k u ||| fY k u <<< (2 ^ k)) := rfl
    have p2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    rw [e] at h
    cases hb : Nat.beq u k with
    | true =>
      have hu := Nat.eq_of_beq_eq_true hb
      subst hu
      rw [hb] at h
      change (full u).testBit s = true at h
      rw [full_bit, decide_eq_true_eq] at h
      exact ⟨by omega, Nat.testBit_lt_two_pow h⟩
    | false =>
      have hu := Nat.ne_of_beq_eq_false hb
      rw [hb] at h
      change (fY k u ||| fY k u <<< (2 ^ k)).testBit s = true at h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨a, b⟩ := ih u s h
        exact ⟨by omega, b⟩
      · obtain ⟨d, rfl, hd⟩ := shl_bit h
        obtain ⟨a, b⟩ := ih u d hd
        have lt : 2 ^ k + d < 2 ^ (k + 1) := by omega
        refine ⟨lt, ?_⟩
        by_cases hh : u < k
        · rw [Nat.testBit_two_pow_add_gt hh]
          exact b
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le lt (Nat.pow_le_pow_right (by omega) (by omega)))

private lemma popcount_congr {k a b : ℕ} (h : ∀ i < k, a.testBit i = b.testBit i) :
    popcount k a = popcount k b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [popcount]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

private lemma fC_spec (k : ℕ) : ∀ t s, (fC k t).testBit s = true → s < 2 ^ k ∧ t ≤ popcount k s := by
  induction k with
  | zero =>
    intro t s h
    cases t with
    | zero =>
      have e : fC 0 0 = full 0 := rfl
      rw [e, full_bit, decide_eq_true_eq] at h
      exact ⟨h, by omega⟩
    | succ t =>
      have e : fC 0 (t + 1) = 0 := rfl
      simp [e] at h
  | succ k ih =>
    intro t s h
    have p2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    cases t with
    | zero =>
      have e : fC (k + 1) 0 = full (k + 1) := rfl
      rw [e, full_bit, decide_eq_true_eq] at h
      exact ⟨h, by omega⟩
    | succ t =>
      have e : fC (k + 1) (t + 1) = fC k (t + 1) ||| fC k t <<< (2 ^ k) := rfl
      rw [e, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨a, b⟩ := ih _ _ h
        refine ⟨by omega, ?_⟩
        simp only [popcount]
        omega
      · obtain ⟨d, rfl, hd⟩ := shl_bit h
        obtain ⟨a, b⟩ := ih _ _ hd
        refine ⟨by omega, ?_⟩
        have e1 : popcount k (2 ^ k + d) = popcount k d :=
          popcount_congr (fun i hi => Nat.testBit_two_pow_add_gt hi d)
        have e2 : (2 ^ k + d).testBit k = true := by
          rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow a]
          rfl
        simp only [popcount, e1, e2, if_true]
        omega

private noncomputable def cubN (k a b N : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (full k) (fun u ih =>
    cond (tb a u) (Nat.land (fX k u) (cond (tb b u) (Nat.land (fY k u) ih) ih))
      (cond (tb b u) (Nat.land (fY k u) ih) ih)) N

private lemma cubN_spec {k a b N s : ℕ} (h : (cubN k a b N).testBit s = true) :
    ∀ u < N, (a.testBit u = true → s.testBit u = true) ∧ (b.testBit u = true → s.testBit u = false) := by
  induction N with
  | zero => intro u hu; omega
  | succ n ih =>
    let I := cond (tb b n) (fY k n &&& cubN k a b n) (cubN k a b n)
    have e : cubN k a b (n + 1) = cond (tb a n) (fX k n &&& I) I := rfl
    rw [e] at h
    have h1 : I.testBit s = true ∧ (a.testBit n = true → s.testBit n = true) := by
      rw [← tb_eq a n]
      cases ha : tb a n with
      | true =>
        rw [ha] at h
        change (fX k n &&& I).testBit s = true at h
        rw [Nat.testBit_and, Bool.and_eq_true] at h
        exact ⟨h.2, fun _ => (fX_spec k n s h.1).2⟩
      | false =>
        rw [ha] at h
        exact ⟨h, fun hh => Bool.noConfusion hh⟩
    have h2 : (cubN k a b n).testBit s = true ∧ (b.testBit n = true → s.testBit n = false) := by
      have h3 := h1.1
      rw [← tb_eq b n]
      cases hb : tb b n with
      | true =>
        simp only [I, hb, cond_true] at h3
        rw [Nat.testBit_and, Bool.and_eq_true] at h3
        exact ⟨h3.2, fun _ => (fY_spec k n s h3.1).2⟩
      | false =>
        simp only [I, hb, cond_false] at h3
        exact ⟨h3, fun hh => Bool.noConfusion hh⟩
    intro u hu
    by_cases hh : u = n
    · subst hh
      exact ⟨h1.2, h2.2⟩
    · exact ih h2.1 u (by omega)

private def ebr (p i j : ℕ) : Bool :=
  cond (Nat.beq i j) false (cond (Nat.ble i j)
    (tb p (Nat.add (Nat.div (Nat.mul j (Nat.sub j 1)) 2) i))
    (tb p (Nat.add (Nat.div (Nat.mul i (Nat.sub i 1)) 2) j)))

private lemma ebr_eq (p i j : ℕ) : ebr p i j = edgeBit p i j := by
  unfold ebr
  cases hb : Nat.beq i j with
  | true =>
    have := Nat.eq_of_beq_eq_true hb
    simp [edgeBit, this]
  | false =>
    have ne := Nat.ne_of_beq_eq_false hb
    have ne' : (i != j) = true := by simpa using ne
    cases hl : Nat.ble i j with
    | true =>
      have le := Nat.le_of_ble_eq_true hl
      change tb p (j * (j - 1) / 2 + i) = _
      rw [tb_eq, edgeBit, ne', Nat.max_eq_right le, Nat.min_eq_left le, Bool.true_and]
    | false =>
      have le : j ≤ i := by
        by_contra hh
        have := Nat.ble_eq_true_of_le (show i ≤ j by omega)
        rw [hl] at this
        exact Bool.noConfusion this
      change tb p (i * (i - 1) / 2 + j) = _
      rw [tb_eq, edgeBit, ne', Nat.max_eq_left le, Nat.min_eq_right le, Bool.true_and]

private noncomputable def mat (k p : ℕ) : ℕ :=
  lorB (fun n => cond (ebr p (Nat.div n 32) (Nat.mod n 32)) (Nat.shiftLeft 1 n) 0) (Nat.mul 32 k)

private lemma mat_bit {k p i j : ℕ} (hi : i < k) (hj : j < 32) :
    (mat k p).testBit (32 * i + j) = edgeBit p i j := by
  have d1 : (32 * i + j) / 32 = i := by omega
  have d2 : (32 * i + j) % 32 = j := by omega
  apply Bool.eq_iff_iff.mpr
  unfold mat
  rw [lorB_spec]
  constructor
  · rintro ⟨n, _, h⟩
    change (cond (ebr p (n / 32) (n % 32)) (1 <<< n) 0).testBit (32 * i + j) = true at h
    cases hc : ebr p (n / 32) (n % 32) with
    | true =>
      rw [hc] at h
      change (1 <<< n).testBit (32 * i + j) = true at h
      rw [testBit_one_shiftLeft, decide_eq_true_eq] at h
      subst h
      rw [d1, d2, ebr_eq] at hc
      exact hc
    | false =>
      rw [hc] at h
      simp at h
  · intro h
    refine ⟨32 * i + j, show _ < 32 * k by omega, ?_⟩
    change (cond (ebr p ((32 * i + j) / 32) ((32 * i + j) % 32)) (1 <<< (32 * i + j)) 0).testBit _ = true
    rw [d1, d2, ebr_eq, h]
    change (1 <<< (32 * i + j)).testBit (32 * i + j) = true
    rw [testBit_one_shiftLeft]
    simp

private def rr (m v : ℕ) : ℕ := Nat.mod (Nat.shiftRight m (Nat.mul 32 v)) 4294967296

private lemma rr_bit {k p i j : ℕ} (hi : i < k) (hj : j < 32) :
    (rr (mat k p) i).testBit j = edgeBit p i j := by
  have e : rr (mat k p) i = (mat k p >>> (32 * i)) % 2 ^ 32 := rfl
  rw [e, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, mat_bit hi hj]
  simp [hj]

private noncomputable def pcr (w k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i ih => Nat.add ih (Nat.mod (Nat.shiftRight w i) 2)) k

private lemma pcr_eq (w k : ℕ) : pcr w k = popcount k w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : pcr w (k + 1) = pcr w k + (w >>> k) % 2 := rfl
    rw [e, ih, popcount, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ k) with h | h <;> simp [h]

private def nib (w i : ℕ) : ℕ := Nat.mod (Nat.shiftRight w (Nat.mul 5 i)) 32

private noncomputable def pDeg (k m v : ℕ) : ℕ :=
  fc (Nat.succ (pcr (rr m v) k)) (fun t => Nat.land (fY k v) (fC k t))

private noncomputable def pDom (k m v : ℕ) : ℕ :=
  fc (Nat.lor (rr m v) (Nat.shiftLeft 1 v)) (fun b => cubN k 0 b k)

private noncomputable def pTwin (k m v : ℕ) : ℕ :=
  cond (and (Nat.ble (Nat.succ (Nat.succ v)) k) (Nat.beq (rr m v) (rr m (Nat.succ v))))
    (Nat.land (fX k (Nat.succ v)) (fY k v)) 0

private noncomputable def pMax (k m i j : ℕ) : ℕ :=
  cond (or (Nat.beq i j) (tb m (Nat.add (Nat.mul 32 i) j))) 0
    (Nat.land (fY k j) (fc (Nat.land (rr m i) (rr m j)) (fun a => cubN k a 0 k)))

private def con (m x y : ℕ) : ℕ :=
  cond (Nat.beq x 0) (Nat.shiftLeft 1 (Nat.add 31 y)) (cond (Nat.beq y 0) (Nat.shiftLeft 1 (Nat.add 31 x))
    (cond (tb m (Nat.add (Nat.mul 32 (Nat.sub x 1)) (Nat.sub y 1)))
      (Nat.lor (Nat.shiftLeft 1 (Nat.sub x 1)) (Nat.shiftLeft 1 (Nat.sub y 1))) 0))

private noncomputable def okF (k w N : ℕ) : Bool :=
  allB (fun i => and (Nat.ble (nib w i) k) (allB (fun j => not (Nat.beq (nib w i) (nib w j))) i)) N

private noncomputable def pEmb (q k m w : ℕ) : ℕ :=
  cond (okF k w 10)
    (fc (lorB (fun i => lorB (fun j => cond (tb q (Nat.add (Nat.mul j 10) i)) 0 (con m (nib w i) (nib w j))) i) 10)
      (fun c => fc (Nat.shiftRight c 32) (fun b => cubN k c b k))) 0

private def bq (a b : Bool) : Bool := cond a b (not b)

private lemma bq_eq {a b : Bool} (h : bq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

private def ex (m s i j : ℕ) : Bool :=
  cond (Nat.beq j 0) (tb s (Nat.sub i 1))
    (and (tb m (Nat.add (Nat.mul 32 (Nat.sub i 1)) (Nat.sub j 1)))
      (not (and (tb s (Nat.sub i 1)) (tb s (Nat.sub j 1)))))

private noncomputable def pIso (k m : ℕ) (A : List (List ℕ)) (t : ℕ) : ℕ :=
  fc (Nat.mod t 262144) (fun s => fc (Nat.mod (Nat.div t 262144) 4096) (fun x =>
    fc (Nat.div (Nat.div t 262144) 4096) (fun w => fc ((A.getD (Nat.div x 64) []).getD (Nat.mod x 64) 0) (fun b =>
      cond (and (Nat.ble (Nat.succ (Nat.mod x 64)) (A.getD (Nat.div x 64) []).length) (and (okF k w (Nat.succ k))
        (allB (fun i => allB (fun j => bq (ex m s i j) (ebr b (nib w i) (nib w j))) i) (Nat.succ k))))
        (Nat.shiftLeft 1 s) 0))))

private noncomputable def big (q k p : ℕ) (A : List (List ℕ)) (es is : List ℕ) : Bool :=
  Nat.beq (fc (mat k p) (fun m =>
    Nat.lor (fC k (Nat.succ (Nat.div (Nat.succ k) 2)))
      (Nat.lor (lorB (fun v => Nat.lor (pDeg k m v) (Nat.lor (pDom k m v) (Nat.lor (pTwin k m v)
          (Nat.land (fX k v) (lorB (fun j => pMax k m v j) k))))) k)
        (Nat.lor (lorL (pEmb q k m) es) (lorL (pIso k m A) is))))) (full k)

private def Fits (n q k p s : ℕ) (A : List ℕ) : Prop :=
  (∃ f : Fin n ↪ Fin (k + 1), ∀ i j : Fin n, i ≠ j →
      q.testBit ((min i j).val * n + (max i j).val) = false →
      ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (f i).val 0).testBit (f j).val = false) ∨
    (∃ b ∈ A, ∃ f : Fin (k + 1) ≃ Fin (k + 1), ∀ i j : Fin (k + 1),
      ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD i.val 0).testBit j.val = edgeBit b (f i).val (f j).val)

private def validE (n q k p : ℕ) (A : List ℕ) : Prop :=
  ∀ s : ℕ, Ordered k p s → (∀ i ≥ k, s.testBit i = false) →
    popcount k s < n → 2 * popcount k s ≤ k + 1 →
    (∀ j < k, s.testBit j = false → ∃ i < k, s.testBit i = true ∧ edgeBit p i j = true) →
    (∀ u < k, popcount k s ≤ popcount (k + 1) ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (u + 1) 0)) →
    (∀ a < k + 1, ∀ b < k + 1, a ≠ b →
      ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD a 0).testBit b = true ∨
      ∃ c < k + 1, ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD a 0).testBit c = true ∧
        ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD b 0).testBit c = true) →
    Fits n q k p s A

private lemma cond_bit {c : Bool} {x s : ℕ} (h : (cond c x 0).testBit s = true) :
    c = true ∧ x.testBit s = true := by
  cases c
  · simp at h
  · exact ⟨rfl, h⟩

private lemma okF_spec {k w N : ℕ} (h : okF k w N = true) :
    ∃ f : Fin N ↪ Fin (k + 1), ∀ i, (f i).val = nib w i.val := by
  have hh := allB_spec h
  have le (i : Fin N) : nib w i.val < k + 1 := by
    have := hh i.val i.isLt
    rw [Bool.and_eq_true] at this
    exact Nat.lt_succ_of_le (Nat.le_of_ble_eq_true this.1)
  have ne (i j : ℕ) (hi : i < N) (hj : j < i) : nib w i ≠ nib w j := by
    have := hh i hi
    rw [Bool.and_eq_true] at this
    have := allB_spec this.2 j hj
    intro e
    rw [e] at this
    simp at this
  refine ⟨⟨fun i => ⟨nib w i.val, le i⟩, ?_⟩, fun _ => rfl⟩
  intro i j e
  have e' : nib w i.val = nib w j.val := congrArg Fin.val e
  rcases lt_trichotomy i.val j.val with h1 | h1 | h1
  · exact (ne _ _ j.isLt h1 e'.symm).elim
  · exact Fin.ext h1
  · exact (ne _ _ i.isLt h1 e').elim

private lemma one_shl_self (v : ℕ) : (1 <<< v).testBit v = true := by
  rw [testBit_one_shiftLeft]; simp

private lemma ex_eq {k p s i j : ℕ} (hk : k ≤ 18) (hi : i < k + 1) (hj : j < i) :
    ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD i 0).testBit j = ex (mat k p) s i j := by
  apply Bool.eq_iff_iff.mpr
  rw [testBit_buildE hi (by omega : j < k + 1), if_neg (by omega : i ≠ 0)]
  unfold ex
  cases hb : Nat.beq j 0 with
  | true =>
    have := Nat.eq_of_beq_eq_true hb
    rw [if_pos this, cond_true, tb_eq]
    exact Iff.rfl
  | false =>
    have := Nat.ne_of_beq_eq_false hb
    rw [if_neg this, cond_false, tb_eq, tb_eq, tb_eq]
    change _ ↔ ((mat k p).testBit (32 * (i - 1) + (j - 1)) && !(s.testBit (i - 1) && s.testBit (j - 1))) = true
    rw [mat_bit (by omega) (by omega)]
    cases edgeBit p (i - 1) (j - 1) <;> cases s.testBit (i - 1) <;> cases s.testBit (j - 1) <;> simp

private lemma emb_sound {q k p s w : ℕ} (A : List ℕ) (hk : k ≤ 18)
    (h : (pEmb q k (mat k p) w).testBit s = true) : Fits 10 q k p s A := by
  obtain ⟨h1, h2⟩ := cond_bit h
  rw [fc_eq, fc_eq] at h2
  have cube := cubN_spec h2
  obtain ⟨f, hf⟩ := okF_spec h1
  left
  refine ⟨f, ?_⟩
  have key (i j : Fin 10) (lt : j.val < i.val) (hq : q.testBit (j.val * 10 + i.val) = false) :
      ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (f i).val 0).testBit (f j).val = false := by
    have use (u : ℕ) (hu : (con (mat k p) (nib w i.val) (nib w j.val)).testBit u = true) :
        (lorB (fun i => lorB (fun j => cond (tb q (Nat.add (Nat.mul j 10) i)) 0
          (con (mat k p) (nib w i) (nib w j))) i) 10).testBit u = true := by
      refine lorB_spec.mpr ⟨i.val, i.isLt, lorB_spec.mpr ⟨j.val, lt, ?_⟩⟩
      have e : tb q (Nat.add (Nat.mul j.val 10) i.val) = false := (tb_eq _ _).trans hq
      rw [e]
      exact hu
    have out (u : ℕ) (hu : u < k)
        (h : (con (mat k p) (nib w i.val) (nib w j.val)).testBit (32 + u) = true) : s.testBit u = false := by
      refine (cube u hu).2 ?_
      change (_ >>> 32).testBit u = true
      rw [Nat.testBit_shiftRight]
      exact use _ h
    have inn (u : ℕ) (hu : u < k)
        (h : (con (mat k p) (nib w i.val) (nib w j.val)).testBit u = true) : s.testBit u = true :=
      (cube u hu).1 (use _ h)
    have ne : nib w i.val ≠ nib w j.val := by
      rw [← hf i, ← hf j]
      intro e
      have := f.injective (Fin.ext e)
      rw [this] at lt
      omega
    have xi : nib w i.val < k + 1 := hf i ▸ (f i).isLt
    have xj : nib w j.val < k + 1 := hf j ▸ (f j).isLt
    rw [hf i, hf j]
    generalize nib w i.val = x at *
    generalize nib w j.val = y at *
    apply Bool.eq_false_iff.mpr
    intro bad
    rw [testBit_buildE xi xj] at bad
    by_cases hx : x = 0
    · subst hx
      rw [if_pos rfl] at bad
      have := out (y - 1) (by omega) (by
        change (1 <<< (31 + y)).testBit (32 + (y - 1)) = true
        rw [show 32 + (y - 1) = 31 + y by omega]
        exact one_shl_self _)
      rw [this] at bad
      exact Bool.noConfusion bad.2
    · have bx : Nat.beq x 0 = false := by
        cases x
        · exact (hx rfl).elim
        · rfl
      rw [if_neg hx] at bad
      by_cases hy : y = 0
      · subst hy
        rw [if_pos rfl] at bad
        have := out (x - 1) (by omega) (by
          unfold con
          rw [bx]
          change (1 <<< (31 + x)).testBit (32 + (x - 1)) = true
          rw [show 32 + (x - 1) = 31 + x by omega]
          exact one_shl_self _)
        rw [this] at bad
        exact Bool.noConfusion bad
      · have yx : Nat.beq y 0 = false := by
          cases y
          · exact (hy rfl).elim
          · rfl
        rw [if_neg hy] at bad
        have e : tb (mat k p) (Nat.add (Nat.mul 32 (Nat.sub x 1)) (Nat.sub y 1)) = true := by
          rw [tb_eq]
          change (mat k p).testBit (32 * (x - 1) + (y - 1)) = true
          rw [mat_bit (by omega) (by omega)]
          exact bad.1
        have c : con (mat k p) x y = 1 <<< (x - 1) ||| 1 <<< (y - 1) := by
          unfold con
          rw [bx, yx, e]
          rfl
        refine bad.2 ⟨inn (x - 1) (by omega) ?_, inn (y - 1) (by omega) ?_⟩
        · rw [c, Nat.testBit_or, one_shl_self, Bool.true_or]
        · rw [c, Nat.testBit_or, one_shl_self, Bool.or_true]
  intro i j ne hq
  rcases lt_or_gt_of_ne ne with lt | lt
  · rw [min_eq_left lt.le, max_eq_right lt.le] at hq
    rw [testBit_buildE_symm (f i).isLt (f j).isLt]
    exact key j i lt hq
  · rw [min_eq_right lt.le, max_eq_left lt.le] at hq
    exact key i j lt hq

private lemma iso_sound {q k p s t : ℕ} {A : List (List ℕ)} (hk : k ≤ 18)
    (h : (pIso k (mat k p) A t).testBit s = true) : Fits 10 q k p s A.flatten := by
  unfold pIso at h
  rw [fc_eq, fc_eq, fc_eq, fc_eq] at h
  obtain ⟨h1, h2⟩ := cond_bit h
  change (1 <<< (Nat.mod t 262144)).testBit s = true at h2
  rw [testBit_one_shiftLeft, decide_eq_true_eq] at h2
  rw [h2, Bool.and_eq_true, Bool.and_eq_true] at h1
  obtain ⟨hx, hf, hb⟩ := h1
  generalize Nat.mod (Nat.div t 262144) 4096 = x at *
  generalize Nat.div (Nat.div t 262144) 4096 = w at *
  have hB : A.getD (Nat.div x 64) [] ∈ A ∨ A.getD (Nat.div x 64) [] = [] := by
    by_cases h : Nat.div x 64 < A.length
    · left
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
      exact List.getElem_mem h
    · right
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp h), Option.getD_none]
  generalize A.getD (Nat.div x 64) [] = B at *
  generalize Nat.mod x 64 = y at *
  have hx' : y < B.length := Nat.le_of_ble_eq_true hx
  have hBA : B ∈ A := by
    rcases hB with h | h
    · exact h
    · subst h
      exact absurd hx' (Nat.not_lt_zero _)
  obtain ⟨f, ff⟩ := okF_spec hf
  right
  refine ⟨B.getD y 0, ?_, Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective), ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx', Option.getD_some]
    exact List.mem_flatten.mpr ⟨B, hBA, List.getElem_mem hx'⟩
  · have key (i j : Fin (k + 1)) (lt : j.val < i.val) :
        ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD i.val 0).testBit j.val =
          edgeBit (B.getD y 0) (f i).val (f j).val := by
      rw [ex_eq hk i.isLt lt, ff i, ff j, ← ebr_eq]
      exact bq_eq (allB_spec (allB_spec hb i.val i.isLt) j.val lt)
    intro i j
    change _ = edgeBit (B.getD y 0) (f i).val (f j).val
    rcases lt_trichotomy i.val j.val with lt | e | lt
    · rw [testBit_buildE_symm i.isLt j.isLt, edgeBit_symm]
      exact key j i lt
    · have := Fin.ext e
      subst this
      have r : edgeBit (B.getD y 0) (f i).val (f i).val = false := by simp [edgeBit]
      rw [r]
      apply Bool.eq_false_iff.mpr
      intro bad
      rw [testBit_buildE i.isLt i.isLt] at bad
      by_cases hi : i.val = 0
      · simp [hi] at bad
      · simp [hi, edgeBit] at bad
    · exact key i j lt

private lemma big_sound {q k p : ℕ} {A : List (List ℕ)} {es is : List ℕ} (hk : k ≤ 18)
    (h : big q k p A es is = true) : validE 10 q k p A.flatten := by
  intro s ordered hge hn h2 hdom hdeg hmax
  have hs : s < 2 ^ k := Nat.lt_pow_two_of_testBit s hge
  have hU := Nat.eq_of_beq_eq_true h
  rw [fc_eq] at hU
  have hbit := congrArg (fun x => x.testBit s) hU
  rw [show (full k).testBit s = true by rw [full_bit]; simpa using hs] at hbit
  have orb {a b : ℕ} (h : (Nat.lor a b).testBit s = true) : a.testBit s = true ∨ b.testBit s = true := by
    have h' : (a ||| b).testBit s = true := h
    rwa [Nat.testBit_or, Bool.or_eq_true] at h'
  have andb {a b : ℕ} (h : (Nat.land a b).testBit s = true) : a.testBit s = true ∧ b.testBit s = true := by
    have h' : (a &&& b).testBit s = true := h
    rwa [Nat.testBit_and, Bool.and_eq_true] at h'
  rcases orb hbit with h | h
  · have := (fC_spec _ _ _ h).2
    change (k + 1) / 2 + 1 ≤ _ at this
    omega
  rcases orb h with h | h
  · exfalso
    obtain ⟨v, hv, h⟩ := lorB_spec.mp h
    rcases orb h with h | h
    · -- degree of an old vertex outside the neighbourhood
      unfold pDeg at h
      rw [fc_eq] at h
      obtain ⟨a, b⟩ := andb h
      have out := (fY_spec _ _ _ a).2
      have big := (fC_spec _ _ _ b).2
      rw [pcr_eq] at big
      have e : popcount k ((adjsOf k p).getD v 0) = popcount k (rr (mat k p) v) := by
        apply popcount_congr
        intro i hi
        rw [rr_bit hv (by omega), getD_adjsOf hv]
        apply Bool.eq_iff_iff.mpr
        rw [testBit_nbrMask]
        exact ⟨And.right, fun h => ⟨hi, h⟩⟩
      have := (must_spec hdeg).2 v hv (by
        rw [testBit_foldr_ite_or]
        exact ⟨v, List.mem_range.mpr hv, by rw [e]; exact big, one_shl_self v⟩)
      rw [out] at this
      exact Bool.noConfusion this
    rcases orb h with h | h
    · -- the neighbourhood dominates
      unfold pDom at h
      rw [fc_eq] at h
      have cube := cubN_spec h
      have e (u : ℕ) (hu : u < k) (hh : (rr (mat k p) v ||| 1 <<< v).testBit u = true) :
          s.testBit u = false := (cube u hu).2 hh
      obtain ⟨i, hi, si, adj⟩ := hdom v hv (e v hv (by rw [Nat.testBit_or, one_shl_self, Bool.or_true]))
      have := e i hi (by rw [Nat.testBit_or, rr_bit hv (by omega), edgeBit_symm, adj, Bool.true_or])
      rw [si] at this
      exact Bool.noConfusion this
    rcases orb h with h | h
    · -- twins are used in order
      obtain ⟨c, h⟩ := cond_bit h
      rw [Bool.and_eq_true] at c
      have hv' : v + 1 < k := Nat.le_of_ble_eq_true c.1
      have eq := Nat.eq_of_beq_eq_true c.2
      obtain ⟨a, b⟩ := andb h
      have := ordered v (v + 1) (by omega) hv' (by
        rw [getD_adjsOf hv, getD_adjsOf hv']
        apply Nat.eq_of_testBit_eq
        intro i
        apply Bool.eq_iff_iff.mpr
        rw [testBit_nbrMask, testBit_nbrMask]
        refine and_congr_right fun hi => ?_
        have h3 := congrArg (fun x => x.testBit i) eq
        change (rr (mat k p) v).testBit i = (rr (mat k p) (v + 1)).testBit i at h3
        rw [rr_bit hv (by omega), rr_bit hv' (by omega)] at h3
        rw [h3]) (fX_spec _ _ _ a).2
      rw [(fY_spec _ _ _ b).2] at this
      exact Bool.noConfusion this
    · -- the extension is maximal
      obtain ⟨a, h⟩ := andb h
      have sv := (fX_spec _ _ _ a).2
      obtain ⟨j, hj, h⟩ := lorB_spec.mp h
      unfold pMax at h
      cases hc : or (Nat.beq v j) (tb (mat k p) (Nat.add (Nat.mul 32 v) j)) with
      | true =>
        rw [hc] at h
        simp at h
      | false =>
        rw [hc] at h
        rw [Bool.or_eq_false_iff] at hc
        have ne := Nat.ne_of_beq_eq_false hc.1
        have no : edgeBit p v j = false := by
          rw [← mat_bit hv (show j < 32 by omega), ← tb_eq]
          exact hc.2
        obtain ⟨b, h⟩ := andb h
        have sj := (fY_spec _ _ _ b).2
        rw [fc_eq] at h
        have cube := cubN_spec h
        rcases hmax (v + 1) (by omega) (j + 1) (by omega) (by omega) with h | ⟨c, hc, h1, h2⟩
        · rw [testBit_buildE (by omega) (by omega)] at h
          simp [no] at h
        · rw [testBit_buildE (by omega) hc] at h1 h2
          cases c with
          | zero => simp [sj] at h2
          | succ c =>
            simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1 h2
            refine h1.2 ⟨sv, (cube c (by omega)).1 ?_⟩
            change (rr (mat k p) v &&& rr (mat k p) j).testBit c = true
            rw [Nat.testBit_and, rr_bit hv (by omega), rr_bit hj (by omega), h1.1, h2.1]
            rfl
  · rcases orb h with h | h
    · obtain ⟨w, _, h⟩ := lorL_spec h
      exact emb_sound A.flatten hk h
    · obtain ⟨w, _, h⟩ := lorL_spec h
      exact iso_sound hk h

private def OK (k : ℕ) (A l : List ℕ) : Prop := ∀ p ∈ l, validE 10 618970019714747783169716278 k p A

private lemma ok_nil (k : ℕ) (A : List ℕ) : OK k A [] := by intro p hp; simp at hp

private lemma ok_cons {k p : ℕ} {A : List (List ℕ)} {l : List ℕ} (es is : List ℕ) (hk : k ≤ 18)
    (h : big 618970019714747783169716278 k p A es is = true) (g : OK k A.flatten l) : OK k A.flatten (p :: l) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact big_sound hk h
  · exact g a ha

private noncomputable def bat (k : ℕ) (A : List (List ℕ)) (d : List (ℕ × List ℕ × List ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => and (big 618970019714747783169716278 k x.1 A x.2.1 x.2.2) ih) d

private lemma bat_ok {k : ℕ} {A : List (List ℕ)} (hk : k ≤ 18) (d : List (ℕ × List ℕ × List ℕ))
    (h : bat k A d = true) : OK k A.flatten (d.map (fun x => x.1)) := by
  induction d with
  | nil => exact ok_nil k A.flatten
  | cons x d ih =>
    have e : bat k A (x :: d) = (big 618970019714747783169716278 k x.1 A x.2.1 x.2.2 && bat k A d) := rfl
    rw [e, Bool.and_eq_true] at h
    exact ok_cons x.2.1 x.2.2 hk h.1 (ih h.2)

private lemma ok_append {k : ℕ} {A l m : List ℕ} (h : OK k A l) (g : OK k A m) :
    OK k A (l ++ m) := by
  intro p hp
  rcases List.mem_append.mp hp with a | a
  · exact h p a
  · exact g p a

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L16 : List (List ℕ) := [
[0x1fe07f83fc3fc7f9feffff0000000,0x93c1800107c87d0ffc0001f3effc00,0x40fffc000001fc3f8fe7f7ffe00000,0x9f8180000fc0fc1f87e3f3f7ff8000,0xc3c0700207ff800003e1f1f3effc00,0x8f81c0000fc0fc1f87e3f3f7ff8000,0x503f9f0100107ff00001f1f3effc00,0xf8001e000fc0fc1f87e3f3f7ff8000,0xc1e0e00403cc0187e1ef0f01e7bfc0,0xc01ee004e001c1f87e00f0f1e7bfc0,0x4fc180fa003c007003e1f1f3effc00,0x9f0180001fc1fc3f8fe7f7ffe00000,0xc1e0e004c0003d87e1ef0f01e7bfc0,0xf00001f80fdf03e007e3f3f7ff8000,0x4fc180fa003800f003e1f1f3effc00,0x87c0e007380c000f83e1f1f3effc00,0xf80000f807cf81f07c01f1f3effc00,0x503f9f01003001f003e1f1f3effc00,0x8ce1c001e0063cc781e0f70e07bfc0,0x461f6784003c000781ef0f01e7bfc0,0xa1c1180107d07ff00001f1f3effc00,0xa0e1300203e03cc031f8f70e07bfc0,0x83c1300207fe003003e1f1f3effc00,0xa1c1180207d07e706001f1f3effc00,0x901f80013c0dc17841e008f007bfc0,0xc380f0040e001c1f87e3f3f7ff8000,0x9e008707380c000f83e1f1f3effc00,0xbc010381e0063cc781e0f70e07bfc0,0xc1c0780407fc007003e1f1f3effc00,0xf8001e00f000fc1f87e3f3f7ff8000,0x8ce1c0007c063cc7b1f8f00007bfc0,0x93c1300407e7830003e1f1f3effc00,0xc780e0070000fc1f87e3f3f7ff8000,0x3f80c1fe0fc0000007e3f3f7ff8000,0x8f01c0001fc1fc3f8fe7f7ffe00000,0xfc0000f807c07cf03c1e01f3effc00,0x461f878100203f8001ef0f01e7bfc0,0x9271820121ca1d43e70408781c1df8,0x91e1880103c83d07de100f01e7bfc0,0x1fc070fb87f87c00000001f3effc00,0x98e09c07e001c00781e0f0f1e7bfc0,0x3fe0ff87fc7fcffbffff000000000,0xb0710e018e181f03b81c0070e39df8,0x607ffe000000001f87e3f3f7ff8000,0xcc000f821c39c0c001e0f0f1e7bfc0,0x9261820122ca2d45e60404be022f06,0x183e60fbf83f80000001f1f3effc00,0x4cf1883a2031810c10f07e03039df8,0x49f1903a4033001c40f38c00e39df8,0x4b0f83c2803600038f19860c039df8,0x3e0198033c003c0781ef0f01e7bfc0,0x4cf1883a2031810c20e8798c039df8,0xf8001e0031c31d9c670070771c1df8,0x43f1a03a8027001c471c0070e39df8,0xf800183831c31d9c670c0c071c1df8,0x49f190384033009c40f38c00e39df8,0x47e18079002e02387000f0f1e7bfc0,0x5199911844133311a21c00c47830de,0x8f00407b83e7c0000e0700f1e7bfc0,0x9e00803f01c3001c070c7c771c1df8,0x9e00860730001c1c070c7c771c1df8,0x9e00807cf000c0781e00f0f1e7bfc0,0xbc0100381e0780f003e1f1f3e39c00,0x8f00407d83e600380e0700f1e7bfc0],
[0x9e00063f01cf001c070070771c1df8,0xc38081c20e201f003f1f8070e39df8,0xc01eb8053020c386006f0f01e7bfc0,0xc0e03c038039c0c001e0f0f1e7bfc0,0xc700838500203fc00e00f0f1e7bfc0,0xe30043809c083d07fe0000f1e7bfc0,0xe60041c10e101e03980c7c771c1df8,0xe600078130103fe00600f0f1e7bfc0,0xe30043809c103d07ce1800f1e7bfc0,0x92c1840106c86d0dec004980eddc20,0x9e01007c3c3c00781e00f0f1e7bfc0,0x63c18f038038000f83e1f1f3effc00,0x92c184010788550f6c080980cf5409,0x3f01607ce001c0380e00f0f1e7bfc0,0x9219840118c94d31c388093c06701e,0x9219820128ca8d51e1840b080e30de,0x9219840118c94d29e388083c06701e,0x90f08c0666098203fc018070e39df8,0x5247926024148f26121904c471c31e,0x19e0e07cf000c1806000f0f1e7bfc0,0x4ce0b07a03e1c0c0301800f1e7bfc0,0x92c1840105c86d0dec0849806ddc20,0x920784011509e12a60680e03019cf8,0xc0f05c068007e203fc018070e39df8,0xc1e07807000fc0078660f0f1e7b300,0x92c1842106c86d0dec0849806ddc20,0x92c184090788790f6c081980cf5409,0x92c1848103c83d07ec0908c067cf00,0x9219848118c98d31e1890e0066431e,0x9261820103c83d07e60408c8663fc0,0x81f03804ce1303e007007070e39df8,0x3f0133866001c03801e0f0f1e7bfc0,0x7e019e000e00e06398e070771c1df8,0x98e1007ce031c1c07000f0f1e7bfc0,0x9261860103c83d27ee0808c0603fc0,0x9219848118c98d29e388083c06701e,0x9219848118c98d29e3880e0066701e,0xa19938003c20cfe00183333061b31e,0xa19938003c20cde601e3333061b300,0x830f7000783e00038f078183039df8,0x39e1607c3c0c01806000f0f1e7bfc0,0x88790e060c1332e0407f00c0618cde,0x9071820121ca1d43c704067f0001f8,0xb8190e060c080c81c67c00c679b31e,0x9071820121ca9d43c704067b0001f8,0x88f11c06181661cc40e60070e39df8,0x9251820121ca1d43e5040879181fc0,0x9251820121ca3d43e5040878181fc0,0x9271820121ca9d43e70408781c01f8,0x9271820121c89d43e704087c0c01f8,0x660138020c10c660814c28d6160b05,0x660338020c10c260016c28c6160f06,0x9071880111c91d23c7100984fc01f8,0x660338020c10c260016c28c6360b06,0x91e1880123c83d87ee08080007bfc0,0x90e1880103c93d07ce100b09e03fc0,0x91e1880103ca3d07de100f0007bfc0,0x88f11c0019d7e3f000e18070e001f8,0x84f0e0071808608390f07e03039df8,0x8730e007c002602384e47274fc01f8,0xa199380230d0cf861803333618331e,0xa199380230f0c1861863333618331e,0xa199380230e0cf801983333618331e,0x84f0e0063808608390e87f80039df8],
[0x980e9c0760001c3c4c01878f039df8,0x98708e073000e103e00f8070e39df8,0x9c3087071808608390e87f80039df8,0x9c3087071808608390f07e03039df8,0x81f0b804f000e39c18007070e39df8,0x90f09c0478206103f3060070e39df8,0x980e1c0760081c3c4c01878f039df8,0xc270700411f8009c10e4747f001df8,0x98709804ce0301e078007070e39df8,0xb00f3000661e03c00f07860c039df8,0xa19938040f100fe60603333679801e,0x98718600c1cc1d83e0ec0c071c1df8,0x99809805f020c0078600f0f1e7bfc0,0xb8190e010f08cc99a07cc00679801e,0xb8190e010f08cd98600cc03679801e,0xb8190e010f08cc99c07c00c679801e,0xa4c1001a4614633000698e006c50e6,0x9261800923092946660014ce00b685,0x83e0e0067008c007a1f0f001e7bfc0,0xc8704e0481e7021c40fc0380e39df8,0x701fc079c01c03801e0f0f01e7bfc0,0xb2190381c31a0e218607043f800cde,0x830f700019f81cc00f07878f0001f8,0x830f700019de1ccc0f07860c0001f8,0xa19938040f100f861803333679801e,0x421f178100183ef800100001e7bfc0,0x49e1807a8030c0e061803031e7bfc0,0xc78020390e131f9c000070771c1df8,0xcf00430201e7800c0f078070e39df8,0xc780203c0e101f9c180070771c1df8,0x6c01301a18018cc1b210c6098833c0,0x4c07700418260009b210c60989bf00,0x4b19831a843600064c00363a66701e,0x4b61807a90360018418030f8663fc0,0x4f8181e200f301800663c3c79e001e,0x7e01f80003c03c079e0f0f01e7bfc0,0x261f1f8303f3c18060000001e7bfc0,0x4b1983188436010e4c00363a66701e,0x4b61807890360138418030f8663fc0,0x48798c1890303138700033ce060cde,0x807e6600f1cf1d83e0e383871c0000,0x43e180790024c2604610f001e7bfc0,0x4be188788030c1e041803001e7bfc0,0xa40700c258158301830e08330dd026,0xa4c100324614633000c91e00cc45a9,0xa40700c258151301830c48330ddc20,0xa419001a54158306026d08c067fc00,0x9261801123093146660024ce00968d,0x92618011230931466600245e01168d,0xa419001a54154306006d08c067fc00,0xa4c1003a4614633000e98e00ec61f8,0xa4c1003a4614633000e98e00ec50f8,0xa461021a431433180868cb0878331e,0xa461021a43143318086ccf0060331e,0x660138020c108e60018438c47603c0,0x9261801123093142e600245e01328d,0x92318101218919436302045b1045a9,0x9261801123092546660024ce0132c6,0x920781012609614a60620548701cf8,0x9261801123092546660024cc2132c6,0x92618011230925466600249e0132c6,0x660138220c10b262006488351183c0,0x49f1043a4032603040fe0180039df8,0x920781012509614c60624548700cf8],
[0x660338020c10c26000a468845492a1,0x9261801123093546660024dc2132c4,0x92318109218919436302146b10e1a9,0x9219818120c90d41e183053b90301e,0x6601380a0c10c661808c48a61412ac,0x660338020c10c26100ac48a61492e4,0x660130220c10e264006c80f29190c0,0x92618011214931466600345e01328c,0x9261801923093146660034ce01b2c6,0x9261801923093146660034ce01968c,0xa071180121d11f9c0008747f001df8,0x9261801923093146660034de213284,0x19f1163c4e330103a0f38c00001df8,0x526196010214c36000c36c62340629,0x3ce130787c063cc7b018000007bfc0,0x526196010214c36000a36c66148271,0x8331300211f860c008e27474fc01f8,0x8361300203f8c0c001e4c0f981bfc0,0x80f1300241f9800c20e87e03039df8,0x83c1300205fe003002e0f171ebbe00,0x523193010094633010a98e004514ec,0xa00f3002462260302f0f8870039df8,0xa131180211d11e4c60047274fc01f8,0x523193010094633010a98e0045d0e4,0xa00f3002462600302f1e0073039df8,0xa131180211d11e4c60047278f061f8,0x523193010094633010298e0045d0e6,0x8c31030221f9800c20e87f80039df8,0xa431030241d41f0c0c08798c039df8,0x523193010094633010a98e0041d0ec,0x8c610602433b001801f0c031e7bfc0,0xa131180211d09e4c60047274fc01f8,0x80f10c0281e7800c73060070e39df8,0xa00f0c030628603040f8078f039df8,0xa071060241d41e1c181f8000e39df8,0xa071180211d11e1c6008747f001df8,0xa4610e0203d03f183810c031e7bfc0,0xa0e11c0203d83f38300000f1e7bfc0,0x8c610e0203fb009801f0c031e7bfc0,0xa0710e0281d41e9c181f8000e39df8,0x5231930100d4633010898e006554ac,0x5231930100d4633010898e0065d0e6,0x5261960100d4c3600183ccc61180de,0x526196010114c36000633c32941238,0x523193010114633010298e004514ec,0x526196010314c36000637c76140218,0x526196010114c36000637c76140238,0x526196010314c36000627c76140318,0x54c1ac0001899ac30f1986082005a9,0x526196000314c36000e33c36160318,0x54c1ac000509e2cc0c7836088010f8,0x5461a60040c8ce61a79cc00618001e,0x523193010114673090498e008c5833,0x5419a180500e32d809e73038603300,0x523193010154633010499e108c5831,0x5461a60040c8cce1a79cc00618001e,0x54c1ac0001c99ec38f19860c0001f8,0x5461a60040c4cee1879cc00618001e,0xd0c0803d060e02cc0ce7867ce001f8,0xc00e81c6301c021c00e3f3f7ff8000,0x29875819332c3078660c0c0000331e,0x5427a0e018098e363078c60a00401e,0x5661ae0000c8ce61878cc0c618001e,0x523193010114633000498e00c4d873],
[0x523193010114633000698c10cc5c38,0x44f18a3a2022e30028e87b88001df8,0x526996210214c36000633c3614021e,0x526396090214c36000c36c66140229,0xc430630441f1810c10e87f80039df8,0xc460660403f301182190c031e7bfc0,0xc430630441f1810c30180780e39df8,0xc430630441f1810c10f07e03039df8,0x523193010114633010498c2084d873,0xc460660403f301182180f331e7b300,0xc430630441f1810c20f0780f039df8,0xc430630441e3810c10e87f80039df8,0xc130e004118c01a344a98314dc01a9,0xc460660403e701182190c031e7bfc0,0xc160e004130c01a641eb0331f9b300,0xc430630441e3810c10f07e03039df8,0xc130e004118c01a304a91384dc01a9,0xc130e00410cc01a184e943847a00f8,0xc430630441f2010c20e8798c039df8,0xc130e004118c05a344c98384dc05a9,0xc4606604433301182190c031e7bfc0,0xc130e004118c05a344c98384d881a9,0xc130e004118c05a344c98384bc01a9,0xc106e004160c11ac470832369380f8,0xb18120660c080c81c67c00c679b31e,0xb18120660c080d80466cc0f679b300,0x5461a60000c8ce61a61c003294121e,0x523193010110673010499c308c5832,0x523193010114673090498c208c5833,0x523193010110673090498c308c5832,0xd0c08c0500c833062a0130f3e7fc00,0xc118608410cc41a1c468c2c47640de,0xc130600c118c05a344c98384dc05a9,0xb061086780020c21a797083e060cde,0x523193010154633010491c208c5829,0x5461a60001c8de63a61c0076140238,0x523193010154633010499c308c5c30,0xc070660441f3009c20ff8000e39df8,0xc00e6c0498360103cc01878f039df8,0xc070660441f3009c40f38c00e39df8,0xd060980503030e61e60cccc618331e,0x4c47866240380011939c01c469f01e,0xb06108618c1a0e21a184c43f800cde,0xb06108618c1a0e602184cc07818cde,0xb06108618c1a0e21a194083e060cde,0xbc0108618c02cc399064373980331e,0x522393010114633010498c20ac5c38,0xbc0108618c02cc78106c0f0181b31e,0xbc010261e0068c89846134c389f01e,0x4c47866240384011999c01c469f01e,0xd0188c0504c983283180363a66701e,0xd0068c051808322e700136cb81cc1e,0x523393090114633010498c208c5833,0x523393090114633010498c20ac5831,0xd0188e0500c8c318381030c679b31e,0xb3010038f811e33030e18183039df8,0xd0188e0500c8c3981980303679b31e,0xb60101c1f0031e6000e070771c1df8,0xd30080e518080f09b186063a66701e,0x4c0f86c248380003971c0180f381f8,0x8138e00414cc01a1c469c2c476401e,0x4c0f83c2603800039316018c039df8,0x523193010114633010492e2084d073,0xd0c080e504ce03c00d8136cb81cc1e],
[0xb18120607c08cd98660cc03061b31e,0xd0068385500833260678033e60331e,0xd018838510ce03a0078033cf800cde,0x4c478662443840119990cc0469f01e,0x4c47866244384011999c00c469f01e,0xd218860500c8c31819903c0679b31e,0x8f01003a781e1f0c0c060183039df8,0x523193010114623090493e308c5032,0xa067406130f30198018cfcf6183300,0x4c4704e2403840119990cc0469f01e,0xd30080e518080e31c398063a66701e,0x523193010114673090492e208c5033,0x4c278662403840119990cc0469f01e,0xd0188e0500c8c2985810c03679b31e,0x4c8781e240390041879304cf800cde,0x4c4f05c2403880039b118c00f381f8,0x4d0f07c2403a00038f160980039df8,0xc700438403e9c2c041e000f1e7bfc0,0xc0f0e00421cc00a3d0e78b88001df8,0x80f0e00411cc0183d0e78b88001df8,0x523193010154663090493e208c5030,0xc218e204a0c0c059d067073980331e,0xc0b0e10489c600c3c0f805871381f8,0xc070c60131cc1e03e00f8f80001df8,0xc260660403e7011821f0f001e7bfc0,0xc130630441e3810c10e87f80039df8,0x523393090114633010492e208c5033,0x523393090114633010492e20ac5031,0x45e18079002a02386000f8f007bfc0,0x4e31843a1838808c10e4767f0001f8,0xc0f0e00481c600a3c8f8038f001df8,0x43f1083a8027001c670c0000e39df8,0x4b61807a8028c2c0418430f8663fc0,0xc270e00481c700e3c0fc00071c1df8,0x81f12038f00f1e63e0038380001df8,0xbc0104399805e07c23098870039df8,0xbc0104399805e0f023180073039df8,0xbc010139e007609c0b038074f381f8,0x8f01403878261f000f078183039df8,0x8f014038781e1f0c0c060183039df8,0x66013802181112418308817a81f018,0x4c71843a1038808c10e4767f0001f8,0x4b19831a842e02064c00363a66701e,0x4b0783c2812e0201cc01878a819cf8,0x4b19831a842e02064c00363a0670de,0x4b61807a902e0218418030f8663fc0,0x4b19831a842e02064066063a0670de,0x4bc180f2806e0230430061e2af5409,0x4bc1807a842e0230418030f267cf00,0x49e1807ac02b021841803cc061bfc0,0x49e1807a402b0218419030c1e7bfc0,0x4b19831a042832c04c01363a66701e,0x4b61807a1028c2c0418430f8663fc0,0x48798c1a1028c206700433ce060cde,0x4b19831a042e02064c01363a66701e,0x4b61807a102e0218418430f8663fc0,0x4bc180da012e0230430071b2eddc20,0x48798c1a1028c206700433c9980cde,0x4b19831a842e02064266063a66701e,0x4b61807a902e0218498030f981bfc0,0x4bc180da812e023040e181b2eddc20,0x48798c1a9028c206487803c9980cde,0x4999911a44270206447c00c47830de,0x4e71013a1038808c10e4747f0001f8],
[0x49b1903a4827020c40fc0180f01df8,0x87c120c6181663c000e18070e39df8,0x83e120660c1332e0407f00c0618cde,0x8f8101c6300ce38007007070e39df8,0x49e1905a41270218417c0301662f06,0x580f83c0e036003c4c018070e39df8,0x4879941a5024c206507300c799801e,0x4999911a04270206447c01c47830de,0x9f0180c078019c3c0ce67070e001f8,0xa38120660c080d80660cc03679b31e,0x4999911a44270206447900c469f01e,0xa1c108c780001c43af0f8870039df8,0x4bc1903a0626623003ff8070e39c00,0xa0e1086780020c21a787c43f800cde,0x49e1905a412702184178430163ade0,0x4879941a5024c206507400c9980cde,0x4b19831a842872c04266063a66701e,0x4999911a44270206461c00c47830de,0xa70120c618001d03c0e6067cec61f8,0x49e18862802b021861803031e7bfc0,0x4879941a1024c206581304c7818cde,0x660138020c108e60018458a4b503c0,0x4b19829a802e020e4066063a66701e,0x48790a1a8029c206487803cf800cde,0x499991184427020e447c00c47830de,0x45e1907a4027021841f00301e7bfc0,0x4a39829a802832c04066063a66701e,0x660138020c10ca61018458a494070d,0x41f1843a4025820c30ff8000039df8,0x499991184427020e447900c469f01e,0x178701fdc0230e1801e3c3c79e0000,0x13f1233ce021e203f0078070e001f8,0x3ce1307e60003c07b018070e07bfc0,0x4bc1903a0626623040f98070effc00,0xc8301f0099d7e1fc40e00070e001f8,0xc380c0380fd8e31c38fc73871c0000,0xc40ec3011e1661cc40e6067ce001f8,0x43e1087a802f021861803001e7bfc0,0x8170e00421cc00a3d0e78b88001df8,0x81f0183b31f31d9c670c0c00001df8,0x810ee004360c009c5b0278741381f8,0x5219918100d533381008fb3801b300,0x41f1883b0031810c13087f80039df8,0x810ee004360c819c5b0078741381f8,0x8270c60071d81e839f1f8000001df8,0xc4708e0441f0015c3b107200f381f8,0xc4388e0448f041663992310469f01e,0x522790e110148f16100c3cc210401e,0x81b0e10429cc0183d0e38d801381f8,0x241f219a9331c081b19b0408603300,0x4971813a4024626040f38c00f381f8,0x41f1943a4025820c50f60980039df8,0x4971913a4024625040f18c00f381f8,0x5231121901106f3010098c308c5c20,0x49f1843a4025824c40fe0180039df8,0x81f0e00431cc00a3d0e78b80001df8,0x501f8f01843800a801e630f3e67000,0x501f8781c038009801e33c01e7b300,0x5247926124324126247904c47830de,0xc130e004c00119a344a98314dc01a9,0xc160e004c00131a641eb0331f9b300,0xc130e004c0010c83c46943847a00f8,0xc118e004c0010c89c461c2c67e001e,0x50799e0100f00de00783c3c679801e],
[0x50c78c61843840c60c60f63a667000,0xc130e004c04119a344a98384dc01a9,0x50f18c19813810c18f01b78a819c20,0x501f8d81903900d801e330f8663300,0xc118e004c4010da1c668c2c67e001e,0xc106e004c10161aa470832371190f8,0xc106e004c101618a470832371380f8,0xc106e004c10161aa470832369180f8,0xc106e004c10161aa468832371180f8,0x50c78c61043040c60c61f63a667000,0xc1186084c0014da1c469c2c476401e,0x508f93c12032011c20f80788e01df8,0xa00f06038234201818f07c06141fc0,0xc430870700041c7c6c087980039df8,0xd18081c4c0101e13e00d8b80f381f8,0xd0309c0418101f038c06067cec61f8,0xc046e084700831663992310469f01e,0xc106e0044c08303e660434cf800cde,0xc118e004c4018d91ce08c4cc6030de,0xc4c0e00420c4608b9369be008ddc20,0xc00ee0044e0b005c63027c00f381f8,0xc1068385032c02418e0b3f0181b31e,0xc4068e050c203301b81300c79e0cde,0xc04680e5c02302118382f1f5efc000,0xc160e044c0011d83c8ea8708e41fc0,0xc046e08470083166780231c47830de,0xc106e2044c08311e660c04c7818cde,0xc046e08470083166780131c469f01e,0x8780e007300c001e0663c3379e001e,0xc00e6404580a613c6c00798c039df8,0xc10ee0045808607c6c087980039df8,0x86c0e007180c100d9301b980eddc20,0xc430e00c380418b31cce69802c45a9,0x8618e005070c00299c063d0066701e,0xc418e08438040cb19c6d39c006701e,0x866062070c0d00079180f8c8663fc0,0x86c06027180c100d9301b980eddc20,0xd0309c0498101b3033006668ac45a9,0xd0309c0498101b3022206668ac45a9,0xd0c09064e0100fc00b8136cb81cc1e,0xd0189184e0100fc00e0433ce060cde,0xd300918483100f062e0430f8663fc0,0x82e0e0071c0c00079184f8c8603fc0,0xd0309c0498100f3022807638ec50f8,0xd0069c04981063223061878a819cf8,0xd0189c0498100f283180363a0670de,0xd0309c0498101b20b3006668ac45a9,0xd300918483110f06360430f8663fc0,0xd0069184831503260678033e60331e,0xd01896048c1403981980303679b31e,0xd0069064e011438801e600f3e7fc00,0xd0189184e01103a0078033cf818cde,0xd0c0901ce01053820c618638ec50f8,0xd300918483110f20360030f8663fc0,0x8238e006130c00518c69363988701e,0x8270e006160c005388ea747b1001f8,0xd0189384e0100fc0078033ce060cde,0x82e0e0068c060027c1f400f9e03fc0,0xd0189e048c100f18198033c679801e,0xd0189384e0100fc00e0033ce060cde,0xd0188e048c100f18381030c679b31e,0xd0c090e4e0100f880d8036cb81cc1e,0xd0189384e0100fa0078033ce060cde,0xd300938483100f20360030f8663fc0],
[0xd0c0103ce01053c00c618638ec50f8,0xa4c10419461463319091883c0c50e6,0xd300138483110f06360030f8663fc0,0xa431070141941b3c10305e030315a9,0xa407046158158307921508c067cf00,0xa0991c0108d04ee64004c23269f01e,0xa00f1c011610e2c3c00275871381f8,0xa219118110d20e9e4010c83e060cde,0xd0181e048c140f801980330679b31e,0xd300938493100f062e0030f9e03fc0,0xd30090e484d18301a386063a66701e,0xd0189e04cc100f18380030c679b31e,0x8a6046057020c30001f0f001e7bfc0,0x88605805c020c0601800f0f1e7bfc0,0xc3003303063e003000e18070e39df8,0x94618019430730e65e00f33061b300,0x4b31431c80060dcc4c6046088c50f8,0x4999598400cf0067e660c0c6183300,0x4b074364800633c00b81360a01cc1e,0x481f4f04800633062a01303267fc00,0x9419860140c4cc39c78c3cc600001e,0x4b31431c81060fc00c6186088c50f8,0x9419860140c4ccb98f8c38c600001e,0x48674664c003c318380030c061b31e,0x46474665040c3380046c090469f01e,0x4b074364840633c00b80360a01cc1e,0x481f4f04840633062a00303267fc00,0x411f59851000f2261068f4fe000cc0,0x4999598400cf0261e600c0c618331e,0x48d94c1c8406330e3066060a01cc1e,0x44274665000c3380046c090469f01e,0x40e75865000cc2381068343980331e,0x4a29431c80060fc00c6186088c50f8,0x48b94c1c8006330e3066060a01cc1e,0x4999598400cf02666600c0c6180cde,0x48cd4cc4804782333301e060ac4409,0x481f4f0484063207aa063032667000,0x48374f0481060e0da8878182819c20,0x28665078b3cb327821930c30003300,0x48674664c003c099b980f00061b300,0x4b19419c9000f0a60e78330e00001e,0x48c74c6484003c29a39e0032667000,0x4bc1407c840630a803e63032667000,0x4b074364840630898b86360a00401e,0x9099840150c5cc99c78c38c600001e,0x1e61e6000fc0fc0781ecfcf6180000,0x486746604007c219b990f00061b300,0x48374a2480060e0dbc078182819c20,0x48e70a648006c3383180303860331e,0x4aa140fc800632f001e63032667000,0x4a2742e4800632c18d86360a00401e,0x4a8743e48006c2c18784f0c9800cc0,0x119e9998f0e3319807e0c0c6180000,0xe000078003fc0019866cccc061b300,0x80f1300241b9800c20c85e030315a9,0x8319308210f830c80862343476431e,0x80f1300241b9800c20a86e030315a9,0x80c7300246380c302289483c0c50f8,0x80c7300246398003a3094e006c50f8,0x5a31131c21300d301c098e300c50f8,0x80c7300245380c302309483c0c50f8,0x80c7300245398001a3094e006c50f8,0x5a071364203031281c1805c261cc1e,0x5a19178400f301180660ff31863300],
[0x80f1300a41b9800c20c86e030315a9,0x8079320240f8c02620683b09818cde,0x80c7302246398003a3098e00ec50f8,0x8079320240f8c02620683b09980cde,0x5a071364243031301c1805c061cc1e,0x5a31131c21300d301c1804730c50f8,0x5a0711e43030c10611980700660cde,0x5a071364243031281c083dc001cc1e,0x5a0713c42131810c13180540619cf8,0x5a31131c21300d301c1846330c50f8,0x5a0711e01031c10611883bc8060cde,0x83c13002073e00300380f1c1ee3cc0,0x83c1300205be003002c0d151cb3601,0x83c1300205be003002c0d151caba01,0x5a31131c21300d221c1806330c50f8,0x5a0702e42031810613893ec001cc1e,0x5a071364243031281c1805c061cc1e,0x83c1300205be003002a0e161caba09,0x83c1300205be003002a0e161aaba01,0x508711e42030c106198c3fc0000cde,0x5a0711e03031c106119c03c0660cde,0x5ac1107c24303101d01508c067fc00,0x5a0711e43030c10650140b01818cde,0x5a31131c21300d305011483c0c50f8,0x5ac1107c04303101d01508c267fc00,0x5ac1107c24303101d00509c067fc00,0x5a0d13c42071810c50306e030315a9,0x5a19178400f301184070cc31863fc0,0x83c1300205be003082c0d151cb3a01,0x5a0711e43030c02650043f01800cde,0x83c1300204fe003202e0b17169ae20,0x5a0711e01031c10650143b09800cde,0x5a0712a42031810c50903e03019cf8,0x52a1107c20303101927900fc07fc00,0x5a0712e420303130521039cc01cc1e,0xe180606083cc3161f8030036183fc0,0x83c13002057e003002c0d161cb3601,0xe180606083c40d61b87300c6183fc0,0x528703e42030c106198c3bc0000cde,0x5a0f12a42031810c50103e03019cf8,0x5a2712e42031810650103e0381cc1e,0x528713e42030c10658103b01800cde,0x522712e420303130521038cc01cc1e,0xe060186023c3305f9f8b3f00018000,0x83313002117e001c08c26464bc01a9,0x83c1302204fe00320260b13169ae26,0x5a8703e42031c106118c3bc0000cde,0x83073002153e00118b0385469180f8,0x83313002117e001c08c25464dc01a9,0x83c1302204fe00320260b17169ae20,0x83c1300a05be003082c0e151cb3a09,0x83073002153e00118b0345471180f8,0x83073002153e00118a8385869180f8,0x468d64c4087c002304c98384dc01a9,0x468764c4093c0021846983847c00e6,0x468d64c4007c002304c98384dc05a9,0x468764c4013c0021846983847c10e6,0x468d64c4087c002304c98384d881a9,0x468764c4093c0021846983847a00e6,0x468d64c4087c002304c98314dc01a9,0x468764c4093c0021846983447c00e6,0x8f0100c209b860c008c26464bc01a9,0x468d64c4007c002304c91384dc05a9,0x468d64c4087c002304c91384d881a9],
[0x83c1001a85260c304c7801828c50f8,0x4699658400fc002601eb0331f9b300,0x8f0100c2097860c008c26454dc01a9,0x468764c4093c002184e943847a00f8,0x8f01001a0d380cc00b0345471180f8,0x878021e233f331980060f0f6180cc0,0x8f0100c2097860c008a26464dc01a9,0x81e0181cf000cf981860c0c186331e,0x9e0081e33c030c0781ef0f01860cc0,0xe18009e083cc3167f9830036180cc0,0x518798610c130f86000333379e001e,0x518798610c330186006333379e001e,0x430fb0c2182600038ce6778f0001f8,0x446726624023c101a670cc0061b31e,0x446726644003c0f8267cc00061b31e,0x446726644003c0f8660cc03061b31e,0x830730020e380cc00a8385471190f8,0x8f0100e208f830c00a62353476401e,0x5187986100330186066333379e001e,0x830730020d380cc00a8385471180f8,0x740726604c10f09e207cc00679801e,0x740726604c10f09e600cc03679801e,0x8f0100e208f830c80a62343476401e,0x8660601f0c0c0c460988c4ce01b31e,0x8331300a09b860c088c26464dc05a9,0x8319308208f830c80862343476431e,0x468720e4083c00298468c3c676001e,0x4b314318810e0fc00c6186088c50f8,0x4bc14078840e33c001e6003207f0c0,0x1e06827f0c0c00460988c4ce003fc0,0x4b074360840e33c00b80360a01cc1e,0x4b314318810e0fc008e186088c50f8,0x4b0741e0900ec3c00e0030c8060cde,0x481f4f00840e33062a00303267fc00,0x48374f00810e0f01a88181828ddc20,0x48674c60900ec3182800303866331e,0x4b314318810e0f820c6186088c50f8,0x4c71ce0001c0fc1fb8fc73871c0000,0x442764e4083c00218468c3c47e001e,0x44a760e4083c00218468c3c676001e,0x422764e4083c00218469c2c47e001e,0x6c01301a34030c87a3920c019070c0,0x6c01301a34030c87a1920d019070c0,0x48674660c00fc318380030c061b31e,0x198f87c0c1cc1d9c670c0c00001df8,0x8d81c0018c04f099a1903c079e001e,0x119e9999f033019801e0c0c6183300,0x8c31c001e007189288c261863c01a9,0x8cc1c08183043c47a0683e0207f0c0,0x8cc1c0098604784f20c86e002f5409,0x8c19c08180c58c71ac0e08c206431e,0x8c61c0006c073087b990f00079b300,0x8c61c001e00730878980f30679b300,0x4a0f89c030031ce39f1f8000001df8,0x8c07c001e007609a0a838034f180f8,0x8cc1c02180c46c4da2898e008ddc20,0x8c60c20193043c47a0683b0801bfc0,0x8c31c0006607149338d260041c05a9,0x8c07c00060c5509c3b1340049180f8,0x8cc1c02180c46cc1a31804430ddc20,0x8cc1c02180c46cc1a31846030ddc20,0x8c60c20193043cc620780708603fc0,0x8c07c001e003509c0b0340747180f8,0x8c07c001e007509c0a8380347190f8],
[0x8c07c001e005509c0a838034f180f8,0x8c39c00198054cf0207800c266701e,0x8c31c001e047189308c261871881a9,0x8c31c021e0070c91886231871c10e6,0x8c07c021e007609c0b0380347190e6,0x8c31c009e007189308c261871881a9,0x8c31c009e007189308c261863c01a9,0x8c31c009e007189308c261171c05a9,0x8c31c009e007189308c251871c01a9,0x8c31c021e0070c91886271871a00f8,0x8c31c009e007189308a261871c05a9,0x8c19c08063070c91b87330061e001e,0x902d8041380d817042c089610aba09,0x90278041380d8170426089310a2e26,0x8c07c02060c7609c329380041380f8,0x902d8041380d817042c089602aba09,0x8c19c08063070c91927231041e001e,0x8c07c02060c7609c3a9340041180f8,0x8c18c081e4070c91886230c59640de,0x8c18c081e4070c91886230c596431e,0x8c07046258383041aa0e08f207f0c0,0x8439c001e0070c918a6231c596401e,0x90278041380d11704260893189bf00,0x902d8041380c857042c089612aba01,0x90278041380d917040e0893189af00,0x90278041380d11624260893109bf00,0x8c18c08067070c91ba72300416401e,0x8c29c00066070c91b87230441c10f8,0x8c29c00066070c91b87230449c00f8,0x8c29c00066071c91b87230041c10f8,0x83c1700007de60cc00e07070effc00,0x90278041380d116242e0893109be00,0x8c39c001e0034c91886231c596401e,0x8439c001e0074c918a6230c596401e,0x90398019380d8170438039c06e3cc0,0xf3003ff98007c0f80e0767ce00000,0x90278021380d8170426049308bae20,0x8c19058240f8c02628683bc8180cde,0x80f11c0301a7810c73060060a315a9,0x80c71c0306278101f06601828c50e6,0x80c71c0306260d307c0071828c50f8,0x80d91c0300e631307c01c03201c0de,0x801f1c0318263101f061c60a07f0c0,0x901782012c0c9158416408b8982de0,0x80f11c0301a7810c62260060a315a9,0x8307106318263109c1f8060a07cf00,0x8619218220ecc2064808343e060cde,0x900f82012a0ca15440e40878181fc0,0xb0610e008f103f861e003031e78cc0,0xb30100e0e0d18f09b186060a06701e,0x80c71c0305260d307c0071828c50f8,0x83c1101a05260d3048f801828c50f8,0xb0190380e3050fc00f84330e000cde,0x80c71c0205260d30688031828c50f8,0xb0600e004f103f063e103001e78cc0,0x83c1101b05241d304c7801828c50f8,0x930380811308b526702105c5514085,0x9980901f0c003101a07300c79e0cde,0x9818811fc00300118262f1f5efc000,0x81e1380203cf0f981860c0c1863fc0,0x8c6048678004f041a184cc07818cde,0x8c6048678004f041a194083e060cde,0x8cc048c78003e043a3098870039df8,0x9860841ccc01318649883c07818cde],
[0x9e0081c33e031c0380ef8f80001df8,0x83c1106204e471304b98003261cc1e,0x83c07006181e00038ce18070ec61f8,0x8cc044c78003e003a3098870039df8,0x878061c7300ce003e00070771c1df8,0xb18130000cd8c29801f0c031e7b300,0xb019300018d80e09bc1500f3e67000,0xbc0000f9e60780f000e07070effc00,0xf80018180f00f1e07803c3c679801e,0x8079820060de32a60667330e00001e,0xe060660380ec0006218f0031e7bfc0,0x8781a0000cc33e618180f0f6183300,0x8079820180c63ca7b194c30e000cc0,0x801f808198078ca9b07130c3867000,0xb0612200631832263074330e000cde,0xb0192080781e02880c65303266701e,0xb019208060de02880c65360a06701e,0xb061026180c60ca1b61700c980331e,0xe18018620cf0c1e001e33331e7b300,0xb0190099980780a83191c03261cc1e,0x8319138300e5c10647980038660cde,0xb06116000f103f061e1033c1e78cc0,0xbc0100e078018c29b191c03266701e,0x8531230221eb820c60007870039df8,0xb019118063050fc00f84330e000cde,0xb301118063013f062e043038603fc0,0xb301106078014f302381303266701e,0xb0191c001b014f302381363a60401e,0xb0c11c001b007f062a0130f3e1cc00,0xf800198023c331c1d800c4c601bfc0,0x8cc1440581e3808c23098870039df8,0x8cc1440581e3808c23180073039df8,0xb18138003c00ee180163b271638120,0xb18138003300be0e0462f3c47800c0,0xb019380033024e60046e393008701e,0xbe0106040cc0300781ef0f01e7b300,0x998180608cccc107e18c003679b300,0xb0c12c009e007f0c00e071f3e39c00,0xb0310701861c0e418c0e0f808190e6,0xb0c10461981c0e418388cec201c0de,0xb0190581831c0e418e0b0bc8060cde,0xb06138001f023e261068fcc6018cc0,0x9861980023c331c1d800c4c601bfc0,0xb0c10419981c524c00683e308c50f8,0xb0310701861c16430c0e0f802315a9,0xb18118183c10f219f803c3c186001e,0xb007046180cd42700388c8f207fc00,0xb30110e060d18f09b186060a06701e,0xb0190581830d02418e0b0bc8018cde,0x98618060e0cb00479983c7c6018cc0,0xb06126004f0c3286406f0031e78cc0,0x98601864cc30318048083c07818cde,0x998180608cc40d07a1fc030679b300,0xb301138063013f062e003038603fc0,0xb019138003d50f21879803cf800cc0,0xb0891c0018d06f01bc0181b2ec5020,0xb0391c001b118f303181363a60401e,0x8f0180c019e01cf00ce671f3ec6000,0x807878070c0c30478868343e060cc0,0x98618060e0cb01c1d800c4c601bfc0,0xb0612e000f043e86407f0001e78cc0,0xb039380033038e60046e393008701e,0x98601867030cc0418868343998331e,0xa331700078019c0f8ce67070ec6000],
[0xb071380036031e6004ec7a701001f8,0xb0310701861c1ac00c0e0510c315a9,0x9e0180602cc3c0599e08fcc001b300,0xb0310701861c0ec00c0c4540619cf8,0xb0310701861c1ac0082e0780c315a9,0xbc000f0666001c03b3198070effc00,0xbc01058183043c47a8683b08063fc0,0xb0c10461981c0ec00388c5c261cc1e,0xb007070180dc62c20c0c46330c50f8,0xb0190701831c0ec80c0d06c061c0de,0xb0310701861c1ac08c0c1780c315a9,0xbc01070183043c47a2683e0207cf00,0xb06106198c1c3207980c3f31863300,0xb007070180cc52c0088e06330c50f8,0x998009e70c073101a073c006180cde,0xb019058183090ec00e0b07c8600cde,0xb0190581931c0ee0060b03c0618cde,0xbc0104199805507c23098830819cf8,0xbc01046198054071a06838c20670de,0xbc0107018604544f20c86e002f5409,0xb0c10439981c524c00683e300c50f8,0xbc01046180c54c71aa0e08c206701e,0xb0190701871c0ec80c0e06c061c0de,0xbc01058183053047a8083b0801bfc0,0xbc01070180c45c4da2898e008ddc20,0xb019078183190e61860b0fc0000cde,0x8f0040c78006603000e0760c039df8,0x98c014c4b830618050007870039df8,0xb0190581931d02e0060b03c0618cde,0x9e0180383e03e07c1f03f3f0e38000,0xb0390701831c0e418c0d0ec001cc1e,0xe18038620cf0c1e000633331e7b300,0xe30070c019e180038ce671f3ec6000,0xb0290701861c0e418c0c4f80019cf8,0xb0990581831c0e41860c0bc0180cde,0xe0600e6380e40c66399f000061bfc0,0xe0600e6380ec0066398f003061bfc0,0xb0810581831c0e418e0b0bc8060cde,0xb0390701831c0e418a0e0ec201cc1e,0xf8000e608cc4cd07a1fc000679b300,0xf8000e608cccc107e18c003679b300,0xf80003e0e0c90c4789e3c7ce000cc0,0xb0a10461981c0e418389cec001cc1e,0xb0c104e198184ec00188c5c061cc1e,0xbc0106198c04f01fa180fc379e0000,0xbc0104e180c58c69aa0e08c006701e,0xa0390701831c0e498c0d0ec001cc1e,0xbc0104e180c54c71ac0e08c006701e,0xe0c01cc301e81ccc73060070effc00,0x8780e067300c001986633331e7b300,0x8780e063f00c0c1986630301e7b300,0x6066619b83243060381f0031e7b300,0x81e138000f10f3981800f0f1e78cc0,0xa0990581931c0e61860b0fc0000cde,0xbc0104e180c54c71aa0e08c006701e,0xbc010701860478cc20d81600cf5409,0xbc01070186046ccc207846006dd026,0xbc0104199805e0f0231840330190e6,0xbc01058183043cc628780308663fc0,0xe180386203d03f801803333679b300,0xbc0101c1e007189308c251871881a9,0xbc0101c1e007189308c251863c01a9,0xbc0101c1e007189308c251863881a9,0xb00704e180dd42c80188c0fc07fc00],
[0xbc0104e180c54c69ac0e08c006701e,0xbc0101c1e0070c91886271471a00f8,0xbc01070183043cc62279060067cf00,0xbc0101c1e007189308c251171881a9,0xbc010161e0070c918863310598031e,0xbc0101c1e0070c91886271469a00f8,0xbc01046198014cf0207801c266701e,0xbc010701860454cc20d81600cf5409,0xbc0101c1e007189308a261863c01a9,0xbc010119e007609c0a8380747190f8,0xbc010161e0070c918a0231c59640de,0x8299118310e5c10647980038600cde,0x8227106314247101c1f8060a07fc00,0xb0230701861c1ac00c0e0780c315a9,0xc1301b00c1ca1dbc5f000800039df8,0x8219160340e7010659830300618cde,0xbc0101c1e007189308a261171c05a9,0xbc0101c1e007189308a261163c01a9,0xb00f070180dc62c00c0c46330c50f8,0xb0290701861c0ec00c0c4780619cf8,0x8299118210e5c1064f980038600cde,0xcc00c0c078019c338ce671f3ec6000,0xbc0101c1e0070c9188e271469c00f8,0x87c180c301e81ccc73000070effc00,0x81f1980301e21db05c018980039df8,0xb0610e018c182e85981c0301662f06,0xb0390701831c0ec00c0d05c061cc1e,0x938180608cc4cd07a1fc000679b300,0xb821070183043c47a0693d0007fc00,0xbc01078183013cc620780700603fc0,0xbc0104e180c14cc1ac1801cc06701e,0xbc010439980550f023184033019cf8,0xbc0101c1e007189288a261863c01a9,0x91c180c0c1ca1c0f93e78f80039c00,0x90e18060e0c90c4789e3c7ce000cc0,0xbc01078183013cc608780700603fc0,0x90718600c1c89c6394ed8b801001f8,0xbc0104e198054cf0227900c066701e,0x970180c019c81c0fc3e6067cec6000,0x870180c301e81ccc73060070effc00,0x3c300cf867c61cc38ce6760c0c6000,0x93c030c1e626630000e07070effc00,0x84f06c037829800c43180070e39df8,0xbc010119e003509c0b0380747190f8,0xcf00c0c618001c038ce671f3ec6000,0xbc010161e0034091886231c59640de,0xbc0101c1e003149308c261171c05a9,0xbc0101c1e002149308c261171881a9,0xbc0101c1e006149308c251871881a9,0xc4c00cc007c87cfc4f180070e39c00,0xbc0101c1e0021c91886271471a00f8,0xa881058183043c67a06c3f00003fc0,0xbc030701860478cc20d80600cf5409,0xbc09070186046ccc20780600eddc20,0xb809070180c46cc1a31846030ddc20,0xb821070183043cc62079060067f0c0,0xb8030701860478cc20d81600cf5409,0xb821046180c58cc1ac1900cc06431e,0xa0670e030c383061b80f30f1863300,0xb0a10461981c0ec00389c6c061cc1e,0xb081058183043cc6287c0300663fc0,0xb009070186046ccc20f846006ddc20,0xa0230701861c1ac08c0e0780c315a9,0xac81058193043c67a0683f00003fc0],
[0x83077000781e0c0d8f054182819c20,0x8319700060de30360c65060a0040de,0x83c170001e1f80c303c15182231409,0x81e158000f0fc2618780f0f1860cc0,0xbc010119e003509c0a8380747190f8,0xb0c11c0606101903700601e2af5409,0xb0c11c0606101903602601e2af5409,0xb0071c061810610a7000378a819cf8,0xa0390701831c0ec80c0d06c061cc1e,0x8319700060d470360c65360a00401e,0xa0990581831c0ee0060c03c0780cde,0xb0191c0600d181286200c63a66701e,0x8307700078141c0d8f054182819c20,0xb0191c0618100d09e200c63a66701e,0xb8070e010cc8f198418c30f79e0000,0x83c1700018d510cc03617030ec5020,0xb0990581931c0ec0060b07c8600cde,0x8c6146018317c099807030c1e7b300,0xa0990581931c0ee0060b03c0618cde,0xb0611c0603100d21e80300f8663fc0,0xa00f070181dc62c20c0e06330c50f8,0x878160183c330c1e0783f3f1860000,0xb0c11c0600d0610a608601b2eddc20,0xa0990581931c0ee0060b03c0780cde,0x831970007814700f8c653032667000,0x8a21406060e633000c65360a06701e,0xb061160603140d01d81300c1e7bfc0,0xb0191c0600d141307001c63a66701e,0xb0610e018c182e859098430163ade0,0xb0310e0186181e83941a0180f3e1f8,0x8239700060fe000e0c65360a06701e,0xb0610e018c182e86181c0301662f06,0xb301106604d181304398063a66701e,0xb019118610d601c04e00c3ce060cde,0xb0c11c0601d0610c608601b2eddc20,0x8f014038781e0f0c0c044182819cf8,0x8c1943806318f301b014030e060cde,0xb30110e600d181304398063a66701e,0x8f0143806315c3018184c038603fc0,0x8f0140e060d473300061360a06701e,0xb30110e618100d09c398063a66701e,0x8a6146004f27c30001f0f001e78cc0,0x8a21406060de33300061360a06701e,0xb181181e0c103007e063c3c7ff8000,0xb30110e600d141304198063a66701e,0x8a094018781e0f0c0c044182819cf8,0x8239700060de30360c65360a00401e,0x820f7000781e0c0d8f054182819c20,0x8289700018df80cc03617030ec5020,0x8a614601831bc099807030c1e7b300,0x80f970006318f039b074330e00001e,0x83e170000f1bc0e181f030c1860cc0,0x82397000781e300f8c653032667000,0x8a614601831bc09980703c01e7b300,0x80f970006311f039b074330e00001e,0x786079bf00c3c1f87e30301860000,0xb0391c0618100d01e200c63a66701e,0x89e158010f1fc2618000f0f1860cc0,0xb0891c0606100d01e08601b2eddc20,0x83e170004f17c0e181f0f001860cc0,0x5a31131c21046d3198e98e000c5020,0xbc010139e007509c0b0380347180f8,0xbc0101e1e0074091886230c59600de,0xbc010139e006509c0b0380347380f8],
[0xbc0101e1e0064091886230c59e00de,0x5a19178400c731781e60f330003300,0xa281118603100d21ce1800f9e03fc0,0xa221106600d181284398063a66701e,0xbc010139e002509c0b0380747380f8,0xa221106618100d09c398063a66701e,0xbc010139e007509c0b0340347180f8,0xa0e11c0603100d21e80300f9e03fc0,0xa0391c0600d181286200c63a66701e,0xa0391c0618100d09e200c63a66701e,0xbc0101e1e0024c91886331c59e001e,0xbc010139e007509c0a8380347180f8,0x5a31131c21046d239c698e000c5020,0xb281118613100d01ce1800f9e03fc0,0xb0e11c0613100d01e80300f9e03fc0,0xb0391c0604d181306200c63a66701e,0xb0a11c0607100d01e20600f3e7fc00,0xe300211888e13111c99804c39830de,0xbc010139e007509a0a8380347180f8,0xe0602418a0e43141e183043998331e,0xe0602418a0e43141e1830c0199b31e,0x533183c001e01c300fe7f67ce00000,0xe0602418a0e13141e1870f0181b31e,0xb0190981931a0ee0061300c7818cde,0xb0310b01a6181ec00c160180e39df8,0xe0602418a0e50141e8030b3806331e,0xbc210161e0070c91886230c618031e,0x430f730406181c0fb018078f039c00,0x418f58c5080c1e13980c0a031c01f8,0xbc0301c1e007189308c261171c05a9,0xbc210161e0070c918862310598031e,0xe0602418b0243141e1830b3187b300,0xe300211884e13111c99804c389f01e,0xe060241890e43141c983073980331e,0xe060241890e43141e8030b3806331e,0x8919c00198054c71a26838c206701e,0xb8210161e0070c91886330c596031e,0xb80901c1e0070c91886271871a00f8,0xb80301c1e007189308c251871881a9,0xb8210161e0070c91886330c598031e,0xb80901c1e0070c91886271869c00f8,0xb80301c1e007189308c251863c01a9,0xb8210161e0070c91886330c616031e,0xb80901c1e0070c91886271869a00f8,0xb80901c1e0070c91886271471a00f8,0xe600203831e0e0639f0f8f80001df8,0xb40901c1e0070c9188e231869c00f8,0xb40301c1e007189308a261863c01a9,0xb4210161e0070c918a6230c616031e,0xe0c02038a1e26103d3060e700c61f8,0xb4210161e0070c918a6231c596401e,0xb4090119e007609c0a8380747190f8,0xe0c02038a1e60103f00606730c61f8,0xb40901c1e0070c9188e231471c10f8,0xe300203889e0e103c71805871381f8,0xb40901c1e0070c9188e231469c00f8,0xb00901c1e0070c9188e271471c00f8,0xb0210161e0070c918a6331c796001e,0x88b1c001e0029ca384e4738b1001f8,0xb0190b8183090ec18e1300cf800cde,0xb0310f01860a1e839c160183039df8,0xe0c024c0c6201d4c40e6087c039df8,0xe0c024c0c6221d8c40ee0870039df8,0xe0c02c00c6221d8c40ee0073039df8],
[0x4c0f0f000619e33c30180070e39df8,0x267186030e001d83e0ec0c071c1df8,0x88e1c041e0061ca381e4728e041fc0,0x44672664400b0ce1a670c00618331e,0x44672664400b0ce1c67000c618331e,0x700f2cc0981661cc40e0060c039df8,0x740726604c1332e0407300c6180cde,0x88f1c001e0029ca380e6738b0001f8,0x700f19c1300ce380070c0c00e39df8,0x700f0bc12005e07c0cee78700001f8,0x710709e11004f03e1667343980001e,0x430fb0c218061ccc3c1e0000039df8,0x40cf2cc480061dc3c0e6060c0c61f8,0x4167c8611018c2381064373980331e,0x4c0fc8c03819827023098870039df8,0x4c0fc8c03819827023180073039df8,0xc380c1c181d81f03b81c03871c1df8,0x4c0fc2c0481e02900b038074f381f8,0x518798610c130e1e600f0f01860cde,0x518798610c33001e606f0f01860cde,0xb0510e018c181e83911c0300e79fc0,0xb0490e018c182e85909c030163ade0,0xb0410e0186181e83941c0180f3e1f8,0xb1010b0186181e839c160803039df8,0xb0710e0186181e83941c0380f381f8,0x1f80f804ce03001c07007070e39df8,0x30f1c30066001c038fe7f67ce00000,0x4b07436484103dc1cc00c6cb81c0c0,0x44f11c3e001661cc40e0060c039df8,0x4bc1407c8411b1f04060c0f381c0c0,0x481f4d849010cd07f00300f8663300,0xc2c0700407b800b003c91980cf5409,0xc38070040f3800e0078333379e001e,0x9981098403f301182610fc01e7bfc0,0x83e1007f80063cc7be1f000007bfc0,0x47319038180781f04ce00070ec61f8,0x6f0170001c21c0c001e0f0f1e7bfc0,0xc288700406f800b0036949806ddc20,0x4b0741e49010cda1c98303cf80001e,0x48c74c6484160d29c398060a06701e,0x4999598400dc3067866c3c36183300,0x48674660c0170d19c18c030618331e,0x481f4d809011cd07f00300f8663300,0x6c21301a30030c87a1920d019070c0,0x84e02c0183ee0238000000f1e7bfc0,0x48674660c0170d81c18c030618331e,0x9f01003e181e000c0f078070e39df8,0xc070700421f8006c20ea7b801381f8,0x31e1c18133080e80467c00c061b31e,0x31e1c18133080e80466cc0f061b300,0x48670a6480160d39c998030e00331e,0x3c61918343020c419804cf0181b31e,0x31e1c18133080c862670cc0061b31e,0x48b9489c80178136407800c381cc1e,0x31e1c18170080e80467c00c061b31e,0x33c1c300e6081d0c4ce00070ec61f8,0x33c1c301e0081f000ce18070ec61f8,0x33c1c300e6081e0c40e60070ec61f8,0x7380f1c181c01c03b81c03871c1df8,0x31e1898133080c86660cc03061b31e,0x31e1c80133080e06207cc30061b31e,0x5431a30020c86c71b31e00708c5020,0x8586618383ec306038030031863fc0,0x81667800e3cb30479983070001b300],
[0x5419238020c13c59b1970038003300,0x81666060e3cb31c1d803070001b300,0x41f08638c1cce1e3f8e00000001df8,0x5431a30020c26e71a31e00708c5020,0x5499a38020c83c59b19b0438003300,0xa407046258158301918e08f207f0c0,0xa419058240d40f0616083bc8078cc0,0x270f803ae010620ff00601830ffc00,0xa4c1041a461463301071883c0c50e6,0xa407046258158301838e08f207f0c0,0xa4c1041a461463301071884c0c50e6,0xa431070241941b0c1c105e030315a9,0xa4c1041a461463301071483c0c50e6,0x5499a38020c23e59a19b0438003300,0xa4070702461463019c114e00ec50f8,0xa419058240d40f060e140b09818cde,0x3f813e060e001c0380e073871c1df8,0xa4c1041a461463221071883c0c50e6,0x270f903a78106303bc0181830ffc00,0xa219118220da0f860e04083e060cde,0xa0470862b01702918392f105fe00c0,0xa43107024194170c1c106e030315a9,0xa43107024190170c1c106c130315a9,0xa407046258154301919508c267fc00,0xa419058240d5030616140b09818cde,0xa4310702419417089c106e030315a9,0xa4070702461453039c118e00ec50f8,0xa419070240d04f0e1c103d0181cc1e,0xa4070702461053039c118c406c50f8,0xa431070240d01f0a1c103c43019cf8,0xa419058240d10f2616103c01980cde,0x4499258000c23c39a99b0038003300,0x4499258000c33c79a99b0030003300,0x858609e383e43c783e130001860cc0,0x8c0e4cc01fe07c300f07867ce00000,0x960626620fd03e600603c3c6798000,0xb00f0cc19801e03c03e1f67ce00000,0xe10603e0c30931c7c9e3070e000cc0,0xa4c1041a4514633010f1483c0c50f8,0x960626620fd0fe606003c3c6798000,0xe070183831c31c7f9fef8f80000000,0xa407046254154301919608c267fc00,0xa41905825015030616103b09818cde,0xa407046214114301919609c067fc00,0x92618201218a19436604046e049671,0xa4c1041a051053301071887c0c50f8,0xa4070702051053019c118c406c50f8,0x921982012c0ac1586184070981b0de,0x92618209230a3146660414ce01168d,0x920d82012c0ac148e0c40708c49631,0x920782012c0ac14a60e40708661e18,0x92618201218a15436604045e041a71,0x9261820120c81d41e604047c840f18,0x920d82012c08c55860c40718a41a31,0x920782012c08d15860640748e40e38,0x920782012c0ad15a60e40708640e38,0x9c0e0cc01fe07c300f07867ce00000,0x920d8201244ac15860c41708c41631,0x92078201250ac14a60640708641e38,0x920782212c0ac15a60e40708640e38,0x92618201230a3146660034ce01968c,0xf00e0cc19801e03c03e1f67ce00000,0x92618201230a3142e60024ce01968c,0x92618201230a25466600249e0132c6],
[0x92618201230a1545660404ce01168d,0x9261820123083545660404de213285,0x9261820123083545660404dc2132c4,0x92618201230a3545462404de013285,0x9261820123083505e60404de213284,0x92618201230a3545c62404de013284,0x92618201214a3145660404ce01b0cc,0x92618201214a3145660414ce0130cc,0x9219828120c88d49e384063d80401e,0x92618209230a3145660414ce0132c6,0x92618209230a3145660414ce01168d,0x92618209230a3145e60404ce0132c6,0x92618209230a3146660034ce01168c,0x9219820104c88d41c585073f80001e,0x92318201218899136304066f0085a9,0x92618019230931464e0034fe603300,0x920782212608e14a4464078c6010f8,0x9219828120c88d49c784073d80001e,0x9261801923093126660034fe603300,0x9219828120c88d11c384053d80401e,0x9231820921889912e304066f0001a9,0x9219828120c88d19e184073f80001e,0x9239820124c88d41c585063d80401e,0x9219820104c88d11e585053f80001e,0x9239820124c88d11e184063d88401e,0x9239820124c88d11e185063d80401e,0x92618201228a3146660424ce00968d,0x92078201050ae11a44640788e000f8,0x9219820104ca8d09c584063b80401e,0x9261820122883546660424de203285,0x92318201098a19136304066f0085a9,0x9261820120ca3146660434ce00168c,0x92318209218a9952c704066b0001a9,0x92078221260ae14a446407886010f8,0x9219828120ca8d09c584063b80401e,0x9261820102ca3106e60424de203284,0x9039820124c8cd11e584053d80001e,0x92618209228a3146660424ce00168d,0x92318209098a19436306066f0005a9,0x92618209228a3146660424de203285,0x920782010d0a611a6064078ce000f8,0x92618211230a3146660424ce00b2c6,0x92618019130a3126660034fe603300,0xa423070241941b089c106e030315a9,0x9219828108ca0d11c384053d80401e,0x920d82090a0ac11460c41709c01b41,0x920782210a0ac11460644709601ee0,0x92198019140b812861803633e67000,0x9239820124ca8d51c584063988401e,0x92618209228a3146642424ce0032c6,0x9239820124ca8d51c585063980401e,0x920782210a0ac11440e40749600ee0,0x92618209228a3144e60424ce0032c6,0x92618209228a3142e60424ce0030cc,0x9219828108ca0d49e386063d80401e,0x92618209228a3144e62424ce003286,0x92618209228a3146e42424ce0032c4,0x9039820108ca4d11c384073d80001e,0x9219828108ca0d49c386073d80001e,0x90638201228a3146660424de203285,0x90638201228a3546660424de003285,0xa429070240d40f0a1c103c43019cf8,0x920782412c08d15461640748e00ee0,0x92318301218a19534704166b0005a9],
[0x92618219230a31664e0034f6603300,0x92318201218a154363040c141361a9,0x92078201260a514c60640c441c1cf8,0x9219828120ca0d49e3840c0411f01e,0x92618201218a154366008c15071b41,0x92618201218a150766040c15071b89,0x92618201218a150766040c15071b41,0x92618201218a1506e6040c15071b81,0x9261822120ca0d05e6044c05858fc0,0x92078201250aa14a60640c80781ee0,0x920d82092c0aa15860c41c80d81789,0x920d82092c0aa15860c41c80b81b89,0x9039830120ca4d51c784073980001e,0x9239830124ca0d51c585063980401e,0x9039830124ca0d51c585073980001e,0x92618201230a294666040c2426b2c4,0x92618201230a294666040c2226b685,0x92618201230a2946e6240c2606b285,0x9261820123082d4666040c242632c6,0x920d82012c0aa15460c40c80b89b89,0x9261820123082d4666040c2426b2c4,0x9261820123082d4666040c2226b684,0x920d82012c0a255460c40c90d81781,0x92618201230a0d4666040c3606168c,0x92618201230a0d42e6240c2606328c,0x92618201230a2d46c6240c36063284,0x92618201234a294666041c26063685,0x92618201034a294666041c242632c4,0x92618201214a294666041c3606328c,0x92618201214a2942e6040c2606328d,0x92618201214a2942e6040c3606328c,0x9059820104ca8d09c584063b80401e,0x92078201250aa15460644cc0781ec0,0x92618209230a294666041c2606168d,0x92078201050a810a60640e00ec60f8,0x92618209230a294666041c22263685,0x920782010d0aa11660640c80fa0ec0,0x92078201250aa14660640cc0781ec0,0x92078201250a315460640cc0781ec0,0x920d82092c0aa15460c41c80d81789,0x920d82092c0aa15460c41c80b81b89,0x92618209230a2946e6240c26063285,0x92618209230a2946c6240c36063284,0x920d82092c0aa114e0c40c80b81b81,0x920782212c0aa15660640cc0780fc0,0x92078201290aa15841644cc0780fc0,0x92078201250aa15841644cc0781ec0,0x92078201250aa14a41640c80781ee0,0x9219828120ca8149e3840e0181cc1e,0x920f82012d0aa15460640c807a0ee0,0x920f82012d0aa15460644c80780ee0,0x900f82012d0aa15460644cc0780ec0,0x920f8201250a315460640c80781ec0,0x92078201290aa15461644c40780fc0,0x920782212c0aa15a41e40cc0780ec0,0x31e121e630080c81d87300c1860cde,0x31e121e630080d805863c0f1860cc0,0x92078201250aa14661640c40781ec0,0x3c61c8618c020c60106c0f0181b31e,0x92618201038a154366048c15031b89,0x920d82012a0a455860c48c80d81789,0x92078201250ae15c44644e406c00f8,0x92618201034a1942e6048c15031b81,0x92618209038a194366048c15031789],
[0x9261822102ca0d41e4848c05818fc0,0x9419848158058ca9c1f900cc667000,0x9261822102ca0d03e6048c05818fc0,0x92618209038a1942e6048c15031b89,0x9261822102ca0d43e6848c05018ee0,0x9261822102ca0d43e4848c05018fc0,0x9261822102ca0d03e6848c05818ec0,0x920782010b0ac11a60648c80fa0ec0,0x9231822120ca8d13c7040e028180f8,0x920d82092a0ac15860c48c80d81789,0x920782212a0ac15860648c807812e6,0x920d82092a0ac15860c48c80b81b89,0x920782212a0ac15860648c80980ee6,0x920d82092a0ac15860c48c80b81789,0x920d80092a0ac15860c48c80b89b89,0x920d82092a0ac15860c41c80d81789,0x9219828120ca8d59c7840f0181801e,0x920d82092a0ac15860c41c80b81b89,0x920782010b0ac11660640c41780fc0,0xfc10c3998219fc000e071830c61f8,0x920d82090a0ac11460c41c01b81b81,0x920d82012a0ac15460c40c80b89b89,0x9239820124ca8d51c5850e0181c01e,0x9261824120ca0d41e6048c05838fc0,0x920d82092a0ac148e0c48c80d81789,0x920d82012a0a455460c40c80d81789,0x920782012a0a515460640cc0781ec0,0x92618241218a194366041c15031789,0x92618211230a314666042c2604b2c6,0x920782212a0ac15a60e48c80780ee0,0x92618211230a314666042c2424b2c6,0x92618211230a314666042c2226b685,0x920782212a0ac14a60e48c80781ee0,0xfc10c3b98219cc000e071830c61f8,0xfc10c3b98079ccc00e070000c61f8,0x92618211230a314666041c2606168d,0x92618211230a314666003c2604b2c6,0x92618211230a314666041c2226168d,0x92618211230a314666003c2426b2c4,0x92318301218a195367041c130305a9,0x92618211230a314666003c2226b684,0x92618211230a314666001c2226b685,0x920782212a0ac11a60e48c80f80ee0,0x92618211230a314666003c2026b6c4,0x920d82412c0ac15461c41c10d81789,0x9261824120ca0d4266048c45018ee6,0x920782412c0a515461640c40781ee0,0x9039830124ca0d51e5850d0181c01e,0x92618211230a3142e6042c2606168d,0x92618211230a3102e6042c2226168d,0x92618211230a3104e6042c2424b2c6,0x92618211230a3144e6242c2604b286,0x33c10c3c98001d03ccf801830c61f8,0x92618211230a3106e6242c2626b285,0x92618211230a3106e4242c2426b2c4,0x92618211230a154666042c2606168d,0x92318301218a191367041c170305a9,0x92078301260a511c64640c446c10f8,0x92618211230a1542e6042c2606168d,0x92318301218a195347041e030305a9,0x9231830120ca0d51c7044e028190f8,0x92618211230a2544e6242c26063286,0x92618211230a1542e6242c2606328d,0x92618211230a0540e6242c2606328e],
[0x92318301218a155347040e030305a9,0x92618211230a2544e6242c2604b286,0x92618211230a1542c6242c3606328c,0xb00f0e018e18e31c00e073f7ff8000,0x71e1c78e3c1fc3f8fe7070e000000,0x6180f800ce001c7c1f0c7c70001df8,0x40cfc30006061cc38fe7f78f000000,0x92618211214a3142e6042c2606328d,0x92618211214a3142e6042c2606168d,0x92618211024a3104e6042c26263286,0xfe18661cc2c0e780180c0c0618cde,0x92618211014a3102e6042c2626328d,0x2078e067c0000c781e03f3f1e78000,0x92618211024a3104e6042c242632c6,0x92618211214a3142e6042c3606168c,0x460e9e070000e1ec57000200f381f8,0x9039830124ca0d51c5850f0181801e,0x92618019230a314666003c2604b2c6,0x83f1c00186061cc3bc1e0000039df8,0xc18e78040e0f007c1f007070001df8,0x92078201250ac14a60640a88059ee0,0xffc30186061cc38ce6778f000000,0x3f8198033000e01c07007070e39df8,0x4671063b0033e183e0ec0c00001df8,0x437142398031e0c030f47008001df8,0x580ee03cc00301e0780383871c1df8,0x92318201218a154363040a181c19a9,0x92618019230a314666003c2226b684,0x920d82012c08855860c08a88271b41,0x920d82012c0a455460c40a88071789,0x920782012c0a5154606408c8079ec0,0x920d82012c0ac55460a40a88071b89,0x92618209230a29466604185818328d,0x92618019230a314664242c2604b2c6,0x920d8201244ac15860c09a88071781,0x92078201250ac154606408c8079ec0,0x92078201250ac154606448c8059ec0,0x920782212c0ac1586060cac8058fc0,0x920782212c0ac15840e08ac8058fc0,0x920782212c0ac15260608ac8058fc0,0x92318201218899436304086c08e1a9,0x920782012608e14c6064094c039cf8,0x9219820120c88d49e384083c0e701e,0x920782212c0ac15460644ac8058fc0,0x92318201218895436304086c2c61a9,0x920782212c0ac15a40e08ac8058ec0,0x920b82012c0ac15860c08a88271b89,0x920b82012c0ac15860c09a88271b81,0x920782012608d14c6064094c038cf8,0x920f82010d0ac15860608a88858ee0,0x920b82012c4ac15860c09a88071b81,0x92318201214899436304186c0c61a9,0x9261820123082d46660408985832c6,0x21f0a1c501cc039c180c7c70001df8,0x9261820123082d466604089858b286,0x9261820123082d46622408c8783684,0x9261820123082d46e22408c8583684,0x920f82010d0ac1586060ca88858ec0,0x230e4c3a19e1800c0fe7f78f000000,0x241e4b1958d5830602150803e67000,0x920782212c0ac15461644948059ee0,0x92618201230a2d46660408b81832c6,0x92618201230a2d46642408a81832c6,0x9219828120c88d49e384083c06701e],
[0x92078201250aa158606448c8059ec0,0x9239820120c8cd41e384083c0e301e,0x92618201234a2946660418a8183685,0x9261820923082946e62408c8583285,0x9223820123082946622408c8583685,0x920782212c0aa15860644ac8058fc0,0x92618209230a2946e62408a8183285,0x92618201230a29466444085818b28d,0x926182012188394365040859189b89,0x92618201218a394765040858189b89,0x92618009230a2946644408c818b28d,0x926182012148394365041869181b41,0x92618209230a2942e44408c818328d,0x92618209230a2946e46408c81832c4,0x926182092188394365041859181b89,0x9261820921883942e5040869181b89,0x9261822120c82d43e5840839180fc0,0x92638201234a2946644418c8183285,0x9229820120c83d41e5040839981ec0,0x9269820121c82d41e5044839180ee0,0x9229820121c83d41e5040839181ec0,0x9419848158058cb1c1f50801e670c0,0x920782212608e11a6464094c0180f8,0x92618209218a3946e5040858181b81,0x94c1848143043c87ca70c90c667000,0x92618201228a31466604285818b28d,0x9249820120ca2d45e5044838980fc0,0x9419848158058ca9c1f50801e67000,0x920d82012a0a455860c48a88031789,0x9261820122883546660428c8383685,0x9219820128cac15861843a380633c0,0x92078201230ac14a60648a88039ec0,0x920782212a0ac15860648a88818ee6,0xc80c46028a331880e10c6306141789,0xc80c46028a331880e10c5306141b89,0x9261820122ca3144e60428c818b286,0x92618209228a3146660428c8383685,0x9269820121ca2d45e5044838180ee0,0x92618209228a31466604285818328d,0x92618209228a31466604285818168d,0x920782212a0ac15840e48ac8018fc0,0x92618009228a31466604285818b28d,0x920782212a0ac14a606488c8019ec0,0x920782212a0ac15a60e48a88018ee0,0x920d82092a0ac158e0a48a88031b89,0x920782212a0ac15260e48a88018fc0,0x920780212a0ac15a60e48a88038ee0,0x920782212a0ac15a40e48ac8018ec0,0x920b82012a0ac15860c48a88231b89,0x920b82012a0ac15860c49a88231b81,0x92618009228a3146660018d818b285,0x92618209228a3142e60428c818168d,0x92618209228a3106e60428c8383685,0x92618209228a3144e62428c8183286,0x94e1840153043c87c670c80661b300,0x920782012a0ac15460640948079ec0,0xc80c460a8a331880610c6306141789,0x9219820108cac111e1840b086633c0,0x9306a30663084f083186060a06701e,0x920782210a0ac11460644a49018fc0,0x92198019380b817061803d006670de,0x92618019230a314666003c0067bfc0,0x920782412c0ac15860648a88818ee6,0x920782412c0ac15860648ac8038fc0],
[0x920780c1380b817060614c43019cf8,0x92198019380b817061810d006670de,0x9219830120ca0d41e185090c0670de,0x92c18031260a614c6c005910cf5409,0x92c18031260a614c68206980cf5409,0x920d82412c0ac15860a48a88231b89,0x920780212a0ac15460604b48038ee0,0x920782412c0ac15860848a88818ee6,0x92198019380b816861803d006670de,0x920782412c0ac15840e48ac8038fc0,0x92c18031260a6148e8206980cf5409,0x9219830120ca0d41e1860a0a064f1e,0x920d82412c0ac108e0c48a88231789,0x9219830120ca0d41e1860b080e0cde,0xc80e46028a330c80610c3346960ec0,0x920d82412c0ac148e0a48a88031789,0x9231830120ca0d41e2860a088c1cf8,0x9219830120ca0d41c3860b080e0cde,0x92078301260a614a60660a4803e0f8,0x9219830120ca0d4861860b080e0cde,0x920782412c0ac11a60e48a88818ee0,0x92618211230a3146660428a8383685,0x920d82412c0ac118e0a48a88231b89,0x92618211230a3146660428a838168d,0x920782412c0ac10a60e48a88819ee0,0x920d82412c0a455860a48a88031789,0x9219830120ca0d09e3860a0a064c1e,0x92078301260a614a40e60a4803e0f8,0x9261801923093146660038c8783fc0,0x92318301218a154363060a180c19a9,0x92078301260a514c60660a4803e0f8,0x901ea28663080f083186063a667000,0x92618211230a3146622428a8383685,0x920782412c08d11a60e48a88818ee0,0x92318301218a154362260a080c19a9,0x92618211230a3146622428a838168d,0x92078301260a514c40e60a4803e0f8,0x92078301260a514a60660a4803e0f8,0x92618211230a3106e60428a8383685,0x92618211230a3102e60428a838168d,0x92618211230a3142e22428a818168d,0x92c18019260a514c688039806ddc20,0x92c18031260a454c68206980cf5409,0x92618211230a3144e62428a818b286,0x92c18019230871466a0038c267fc00,0x92c180192608514c68803980eddc20,0x9261801923093146680038c8783fc0,0x958180614c04cc99d87300c79e001e,0x92618211230a3106e22428a8383685,0x92318301214a194363061a180c19a9,0x92618019230931266e0038c8603fc0,0x9261821123083546660428a8383685,0x92c180192308710e6a0038c267fc00,0x92618211230a2546642428a81832c6,0x92618241218a194365040859189b89,0x9261821123082546642428a83832c6,0x9261821123083546622428a8383685,0x9261821123083546602428a83836c4,0x92078301250a614a60660a4803e0f8,0x9261821123083506e60428a8383685,0x92618211230a3546e22428a8183685,0x92618241218a194365041859181b89,0x9261824120ca0d41e5044849180ee6,0x92618241218a194365041859181789],
[0x92618241218a1942e5040869181789,0x92618241218a1942e5040869189b89,0x92618211230a2544e62428a818b286,0x920d82492c0ac158e0a48a88031b81,0x920d82092c0ac158e0a48a88031b89,0x92618211034a3106e60428a8383685,0x920780612c0ac15a60e48a88038ec0,0x92198019140b812861803e0266701e,0x9231832120ca0d43e2860a080c0cf8,0x920782612c0ac15a40e48ac8018ec0,0x9219818120ca0d49e3860a080e0c1e,0x9219838120ca0d49c3860b08060c1e,0x9231832120ca0d43c2860a480c0cf8,0x92618219230a3146642428a83832c6,0x9249824121ca0d41e5044839180fc0,0x9219830120ca0d51e585083a06431e,0x92c18029260a614c68206980cf5409,0x92618219230a3104e62428a8383286,0x9239830124ca0d51e585083806401e,0x920f8301250a615c646449880190f8,0x9229830121ca0d51e70448380c10f8,0x9239830124ca0d51e58108380e401e,0x9261824120ca0d45e5044848180ee6,0x9261824120c81d45e5040838981ee0,0xc980405a85330c80610c3302941ee0,0x9261824101ca0d45e5044838981ee0,0x92618219230a31666e0038c0603fc0,0x92618201230a31666e0038c061bfc0,0x92198099380b816863803e0066701e,0x92618219230a31606e0038c0663fc0,0x92c18099230a314e6a0038c067fc00,0x92c18039260a614a688039806ddc20,0x92618219230a3166680038c0783fc0,0x92618219230a31266e0038c8603fc0,0x92198099380b812863803e0266701e,0x92c18099230a310e6a0038c267fc00,0x9231812120ca0d53e68408381c00f8,0x9119880104c90d09d19003cc0e0c1e,0x92318301218a15136704086c0c05a9,0x92518201218a394365040858189b89,0x92818019230a3146680038c8783fc0,0x2466487943d533381010c80e01b300,0x910788011509611c507002769180f8,0x92e18019230b31466e0038c061bfc0,0x92a18019230a71466a0038c067fc00,0x92898019260a514c688039806ddc20,0x92818019230b3146680038c0783fc0,0x92a18019230871466a0038c267fc00,0x920f8241290ac15461644b08018fc0,0x920f8241250ac15461644b08019ee0,0x920f82412d0ac15461604b08038ee0,0x92518201214a394365041868181b89,0x9239830104ca0d11e585083e06001e,0xc8604e028333c001c19c3301863fc0,0x901788011c0ac13841700479602de0,0xc860460282f2a082407c4300659ee0,0x9186a186f0003e18618333379e0000,0xc860460283b2a080c0bc0300c71b89,0xc806446298303c884a18c03267fc00,0xc860460a83328880413c0311853286,0xc818458290f1f080407b04c9800cde,0xc8064162b0303c885610c231ff8000,0xc860462282f2a08040fc0340658ee0,0xd0c00c1907e54e06700630c3867000],
[0x21f04638f1cc1d9c7f000000001df8,0xcc008c0204e04c3004e4b279622300,0x90f18c0111c81d43d7140388001df8,0xc380918183e43f6026100001e7bfc0,0xc700838103e03fc00e00f0f1e7bfc0,0x9e000787300cc00781e0f0f1e7bfc0,0xc98008728c331884e1045302341781,0xc980085a8c330c0661007346960ec0,0xc980085a8c330c86618c33061412c6,0x80f8841c2cd032478e0bffc0018000,0xc980085a85330c84610c3302941ee0,0xc980085a89330c84610c3246160fc0,0xd30010e118e63f083186360a0670c0,0xc980085a8d321c84610c3346160ec0,0xc8180d8280f0f0c0501700c8660cde,0xc8300f0281b1e0c0d0360180c315a9,0xc8060c6298303cc85210c03c07cf00,0xc8c00c1a86378003c31831828ddc20,0xc980087a8c333081e06cc30611b3c0,0xc8c00c1a83378009c19830c207cf00,0xc8c00c1a86378003c31071828ddc20,0xc8060362e0303c286206c0f3e1cc00,0xc8180d8280f0f0a0481b00c9818cde,0xc8600c1a8336c021c81830c8063fc0,0xc8060c6294303cc05210c13c07fc00,0xc8c00c1a86378003c29831828ddc20,0xc8060962a4303c905610c131ff8000,0xd18018610cef0e18618303079e001e,0xc8180d8290e1f0c0581304c0600cde,0xc8060962b4207c905610c131f78000,0xc8060ce294303cc05210c03c07fc00,0xc8c00c3a86378003c31871830ffc00,0xc818039ae030f021e80333cf80001e,0xc8600e1a8333c081e00c30c1863fc0,0xc988085a8c330c86610c3306140ec6,0xc988085a8c330c82610c3306140ee6,0xc988085a8c330c86610c3306140f06,0x9286a0666c0902064e1830c9803fc0,0xc8180f8290e1f0c0581300c0600cde,0xc988085a8c330c86610c33061412c6,0xc8980d8280f0f0e0501300c0780cde,0xc8380c1a98363009cc18360a06701e,0xc8e00c1a8336c021c19830c8063fc0,0xc8880c1a86378003c31831828ddc20,0xca60061a8333c081c18c3c01863fc0,0xc8980d8280f0f0a0407b00c9980cde,0xc0980d8280f0f0e0581300c0780cde,0xca00061a8333c081c19c3301863fc0,0xc8a00c1a83378009c19130c387fc00,0x6609304208d06e4a040d0a8073c020,0x640730821310f2d8081a00f99180c0,0x6c21301a1300bcd1b41401c99800c0,0x2219384209d04e4c048d4a0075c000,0x8f8001fe71d8e31c00e073871c0000,0x81f0983cce30006398ec0c00001df8,0x84ce2cc661d1e13c40f8060c0001f8,0x838e31c7f000fc1f80e073871c0000,0xc058e004c40301a84262c0f7878c00,0xa1f0183cce30006398ec0c00001df8,0xc40663044631810193098e308c50e6,0xc058e004c04309e05220a1c58ecc04,0xc058e00cc00309e05200a1558e480d,0xc43063044171810c10c86f802315a9,0xc40663044631810193118e006c50e6],
[0xc4606604433301182070cf01860cde,0xc4c0601c46300d301311883c0c50e6,0xc406630446318101b09186336c5026,0xc430630441b1810c10d05e030315a9,0xc4066064583031019c1508c267cf00,0xc430630441b1810c10b06e030315a9,0xc46066044333011801f0cc31863fc0,0xc418618410f0c106180437c1e00cc0,0xc4c0601c46300d301291483c0c50f8,0xc04ce004c20305e053026154cf6009,0xc43063044171810c10d06e030315a9,0xc406606454303109b21600fc667000,0xc4c0601c45300d301291883c0c50f8,0xc4066064543031019a1508c067fc00,0xc046e004c30301a253023134ede100,0x8478c21e0cc832c0478433f9f80000,0xc4066064543031099a1608c067fc00,0xc418638450f0c106301433c9e00cc0,0xc40620e454303109b01600fc667000,0xc058e00cc08301e04242c1c54e404d,0xc0b0c01d810603c00b638547100c26,0xc430630441a3810c10a86f800315a9,0x804ee004c30301e2530231346de100,0xc43063044171810c20d0680f0315a9,0xc406630445318101a311480c6c50f8,0xc460660403f3011801e0ff31863300,0xc40663044623810193118e006c50e6,0xc430630441a3810c10d05e030315a9,0xc430630441a3810c10b06e030315a9,0xc430630441a3810c10b06c130315a9,0xc40663044623810192914e006c50f8,0xc428630440f1110c10703e03019cf8,0xc460660443230d1801f0cc31863fc0,0xc4c0601c4632013022894e006c50f8,0xc406630446320101a289483c0c50f8,0xc4c0601c46221d301291483c0c50f8,0xc41861846030c106300c04c0780cde,0xc4c0601c05220d301291887c0c50f8,0xc4066064542231019a1508c067fc00,0xc41861845022c10618140b01818cde,0xc43063044172010c20c8698c0315a9,0xc406630445320101a309483c0c50f8,0xc460660440f3011820703f0186331e,0xc418618410e2c12618703f01800cde,0xc4066064142231099a1609c067fc00,0xc418638450e2c10610743b09800cde,0xc04ce00cc20301a452025165cb4209,0xc428630440e3810c10f03c43019cf8,0xc038630440f141062071380d81cc1e,0xc058e014c04301e05202a1c4ae408d,0xc058e014c04301e05200a1c5ae4845,0xc058e014c04301a0d202a1c5ae4085,0x6609384208d06e4a040d0b0173a020,0xc41886070004c047f80330f619b300,0xc430860700041c5a788233807180f8,0xc406860700047059ba03c23196001e,0xc40c860700446053780382631881a9,0xc406860701046051f80382329c10f8,0xc406860701046051f80382729c00f8,0xc4308c0701018dcc706606088c50f8,0xc406868700043059ba03c23196001e,0xc4c080e704060d3641f806cb81cc00,0xc41886070084c166780300c231168d,0xc41886070084c166780310d6313285],
[0xc40686070204c161f80140b2941ee0,0x980606600fcd0d985600c8c0780000,0xc41886070084c566782300c611328d,0x8426860704043051f802c23396401e,0xc41886070084c466f80310c6113285,0x804ee044c30301e2528231346de000,0xc418860700c4c166780300c601968c,0xc418860700c4c166780300c231168c,0xc406858700053079e60cc83000331e,0xc40c86070244c163780300e2341781,0xc418860f0084c166780110d6113685,0xc418860f0084c166782300c611328d,0xc418860f0084c166782300c611328e,0xc40686270204c161f80140b6141ee0,0xc418860f0084c066f80310d6113285,0xc40686270204c161f8014076141ee0,0xc430841f0105804de06e09808ddc20,0xc406846704058047e18e083207f0c0,0xc4c0846704040c7661883e0201c0de,0xc406846704058107f185013267fc00,0xc40686270204c063f80140b6141ee0,0xc40c860f0244c163780300e6141b41,0xc40c860f0244c163780300e6141781,0xc40e86070204c161f80300b2941ee0,0xc01666044c330085c610bc06122f06,0xc046606470303091d81230c5e9c300,0xc046606470303091d81230c5f803c0,0xc01666044c330085c6107c06122de0,0xc046606470303091d81130c5e9c300,0xc01666044c330085c490bc06122de0,0xc00e6604c2330087e10c7306141fc0,0xc40c81c70807010f630a0262bf0409,0xc046606470303091d21231c5fe00c0,0xc430811f0807010de0ea0382fd9020,0xc406816708070107e38a023397c0c0,0xc40c81c70807010ae30a0263da8009,0xc40c81c70807010ae30a0262bf0409,0xc40c81c70807000ae30a1263da8009,0xc430811f0807010be0ea0382fd9020,0xc406816708064107e18b0231ff8000,0xc046606470304091d81230c5e9c300,0xc406816708024107e18b0331ff8000,0xc40681c70802110de30a42737b8020,0xc406816708064107a38b0231ff8000,0xc016660449330085c6107c06122de0,0xc40681670806400fe18b0231ff8000,0xc430811f0806100be06a43837b8020,0xc430811f0807110be0ea03837d9020,0xc406816704070107e18a023397c0c0,0xc00e60c468306093d4107183ff8000,0xc00e6304603180c3d01076030c61f8,0xc40681e708070107e38a0231f780c0,0xc40681e708070107e38a02339780c0,0x6611384208d04e4c040d0b00f59120,0xc40681e708070107a38b0231f780c0,0xc430813f0807010da0ea43837b8020,0xc10663845330c0c1c194330980331e,0xc10663845330c0c1c19c030181b31e,0xc04660e464303091d81130c5efc000,0xd030980428101e11980c3a329c10f8,0xc430813f0807000ba0ea43837d8020,0x8878d01f0304c0e0207cc00679801e,0xc40601e708034107e18b0331f78000,0xc40601e708024107e18b0331ff8000],
[0xc00e66044c330085c6107c06122de0,0xc40601e708064107a38b0231ff8000,0xd180816444100e11e005cac271c01e,0xd0269804281032161a0dcbc071801e,0x880e580326209c200c0b8788e001f8,0xb0e10c198c1832861818370181b31e,0xc098e0042c0c0099d600fcc079b300,0xc818478480e3c101b870c301860cde,0xc818478480e3c101d87003c1860cde,0xc160e004118c048748ca8708c41789,0xc160e004118c048748ca8708a41b89,0xc118e0041c0c09984a28c4ce01168d,0xc118e0041c0c0988ce08c4ce01168d,0xc160e00c118c008748ca8708c41789,0xc818478480e70101b870c301860cde,0xc8184784c023c1807803c031860cde,0xc160e02410cc0085c86a8708661fc0,0xc160e00c118c008748ca8708a41b41,0xc106e0241c0c21984e08343d020ee6,0xc10ce00c1c0c21984e08646d009789,0xc10ce00c1c0c21984e08546d009b89,0xc160600c118c048748ca8708c41789,0xc160600c118c048748ca8708a41b89,0xc160e02411cc0085c86ac708640fc0,0xc160e004138c058309ca8708c09b41,0xc160e02412cc0181896a8708621ee0,0xc118e00c1c0c09984e08c4ce01168d,0xc160e00c138c018309ca8708a01b41,0xc118e00c1c0c09984e08c4ce00b28d,0xc160e02412cc0181896a8748e00ee0,0xc00e4f048627810c4cf80070ec61f8,0xc118e00c1c0c09984e08c4cc2132c6,0xc118e00c1c0c09984e0854ce01168d,0xc106e0041e0c109c0f0a343a8010f8,0xc160e00412cc1085c86a8708621ee0,0xc118e00c184c09984e08c4ce0132c6,0xc160e02412cc0085c86a8708621ee0,0xc106e0841b0c00960d8a353b80401e,0xc106e0841f0c00960d8a353b80001e,0xc160e00c138c008748ca8708a01b41,0xc160e02413cc0085c86a8748e00ec0,0xc106e1041608118c4b08347a901cf8,0xc106e104130841864b88353b904c1e,0xc11ae0041c0c0998ce28c4ce013285,0xc126e0041b0c409e0d8a343988001e,0xc118e0141c0c01984e0854cc40b28d,0x8237070181d98e71a3098e008c5020,0xc160e04410cc1181c86a87086412e6,0xc118e0141c4c01984e0854cc40328d,0xc0b0803ce030802dcb023577701020,0xc08680e4e0308027c861c4f5f040c0,0xc10c6104160c818c4a28645b1019a9,0xc130610410cc8083c86945887260f8,0xc0b0803ce030802dcb007577701020,0xc0b0803ce030802bcb023577701020,0xc0b0803ce030802bcb0075b7701020,0xc08680e4c4308027c862c4f7f80000,0xc08680e4e430800fc862c4f5f80000,0xc128e10410cc0181c8e985487060f8,0xc10661841308c1864988353b900c1e,0x811f380610c2f2460e0bc7c8000cc0,0xc0b0811ce030002bcb0075b7701020,0xc128610410cc8181c8e985487060f8,0xc126e104130c418e49883439980c1e],
[0xc0b0811ce130002bcb0235b7701020,0xc2c0846480f040766c08c83201c0de,0x821f05819018ce59a188cb0807b300,0xc04e8c04963080a3c8f8038b1001f8,0xc2068584a3110079e0670cc000331e,0x2078619c30f00180600cccc618001e,0x80d9f00060c18c29b191c60a00401e,0x80d9301e6018320e0c05063a60401e,0x80373c0618180e0383014638ec5020,0x8361c0198318c2383014003866331e,0xb0310c19981e0282006076088c50f8,0x8d81c0604cd8c298007030c79e001e,0xb0073180731b02e00190c036180cde,0xb0c13c0007c6308e0d85c03261cc00,0x98070784c3300d98660c0c0061b31e,0xe0181e1b30330181e060c0c6183fc0,0xc146e004160c109c0f0a343a8010f8,0xc146e004130840960d8a353b80401e,0xc168e04412cc008388eac708600ec0,0xc168e04412cc1183c86a8708620ee0,0xc02e8c049a3040c3c1f8068a03de00,0xc166e004130c409e0d8a343988001e,0x830ee004b80460fc5c118000039df8,0xc40e88c70803010de30a0232fd9020,0xc4988c1f0001c1c66863030e00331e,0xc40e88c70803110de28a02337d9020,0xc40e88c70803110be30a02337d9020,0x829f058190d9ce59a188cb08003300,0x9303810112896525702205471010a6,0x930181091608692cf0220547511025,0x930181111609612d70421547309025,0x930181111609612d7042155710102d,0x9303810116086d2c70220547511424,0x9305810116096924f0420547101465,0x9303810112c9612c70022547501464,0x930181111608652d70420547309025,0x930581011249692c70421547101065,0x930180191309312670003603883cc0,0x930581091609692cf0620547101026,0x930180191309310e70003603883cc0,0x9301812110c90d05f08205016461e0,0x9301810913093125f0220525904b44,0x930381111608652d70420547109025,0x930381111649612d70421547101025,0x930381111649612d70421547101026,0x930181811309312670030537900c1e,0x930181091309292670021535b04b04,0x9301812110c82d21f00241857441e0,0x9207820123087146606405ca103cc0,0x9301810913093125f0620505904b44,0x920782012608514c60640588906c26,0x9601828123023c47e26a04ca11f000,0x9301812112c90d23f08285057042e0,0x9301810912893124f0022535904306,0x9621820023d232460a6a34fa107000,0x9301810912893124f0222525904306,0x93038101128931267002352590c344,0x93018111130931257042051590470d,0x9303810112c9312670023525904344,0x93018111130931257042151590430d,0x9309810111c92d25f10245047042e0,0x9301814110c90d25f1020500e252e0,0x9301814110c90d25f1024504f242e0,0x930181191309312570421515b04304],
[0x9301806110c90d23f10205447452c0,0x92078221260a614a60e40588706c20,0x930381111309352570620505904344,0x9309814110c91d21f08285857041e0,0x931181011181352371021514d04381,0x930381111249312570421505904306,0x9301806110c90d27f10205447052c0,0x9309814111c90d25f10245047042e0,0x9309814111c90d25f10245047043c0,0x930181091609612cd0604567101832,0x930381011609652c50604567101832,0x930381011649612c50405567101831,0x930181091609612970405557101838,0x930181091608692c70005547719024,0x9301810916096129f0604547101832,0x930381011609652970604547101832,0x930381011649612970405547101831,0x930181211609612a70803537100c38,0xc4188e044c300161b993003618331e,0x9303810116096125704045471098a3,0x9303810116096525706045471018a2,0x9303810112496125704045471018e2,0x9303810116496125704055471018a1,0x930381011649612570405547101ca0,0x960182212c02cc59a0eac708040318,0xc4060b84433101582674c80860331e,0xc58088c441b0816c32305200d099a9,0x930181111609612c70006557511429,0xc58088c440f0814a3b103240720cf8,0xc4868984433101582670c80878331e,0xc58088c440f0812a3b103240f00cf8,0xc580886440f0810e39903302780c1e,0xc580881c46308103b87182429260f8,0x930181111609612d70405547309025,0xc580881c46309161b87142031260f8,0xc580886440f0c16639910200780cde,0x930181111609612970404547309033,0x9301811116096124d0404567101471,0x930381111649612c70007547511420,0x960182202cd2c258016ac738040306,0x9305810116096924f0404547101465,0xc580886440e0c16633913200780c1e,0xc580881c46209161b0f142031260f8,0x930381111609652c50604567101032,0x9305810916096924f0404547101065,0x930381111608652d70404547109025,0x930181111609612a70022567309033,0x930181111609610af0022567309031,0x930181111609610af0222567109031,0x930181091608692a70821597511025,0x930181091608692a60a20587719024,0x930181091608692af082058671102c,0x930181091608690af0820587719024,0x930181091609292af08204a73010a5,0x930381111649612a70023567101032,0x9303810116086d2a60c20587519022,0x930381011648692a70820587511425,0x930381011648692a70821587511025,0x930381011649292a708214a71010a5,0x9303810116486d2a60c20587511022,0xc580883c46308161b87142029260f8,0x930181111609612a70822527309033,0x930181111609612a60a22527309031,0x930181091489612a70822596501033],
[0x930181111449612a70823537101038,0x930181090489610b70821517111038,0x930181111609612a60c20497511461,0x930181091489612af0a22586501038,0x930181111609612a60c21517511029,0xc58080e440f0810e39903302780c1e,0x930381011489652a70822527101033,0xc58008e440e0c16633913200780c1e,0x930181111609610b70820517511429,0x930181111609610b70820497511461,0x9303810114c9612a70822527101438,0x9303810114c9612a70823527101038,0x930181091609612af0a22527101031,0x930181111609610b70821517511029,0x930380111608652a708205871088a6,0x930181111609612b60a20527309031,0x930381111608652a70822527109033,0x930381110649612a70822527109033,0x930181111609612b70c20497101471,0x930381111649612b70821586501033,0x930381111449612b70821586501038,0x930181111609612b60c21517501029,0xc5a0886440f0816639903200704f1e,0x860782222c12c384086b0748840e1e,0x930381111608650b70820587519022,0x930381111649610b70821587511023,0x930581011609292a708015871014ad,0x910381111609612b70821537101038,0x930581011608692a70820497111465,0x930581011449292a708215871010ad,0x930581091609292a708215873090a5,0x930381111449612b70c21587101038,0x9305010916092d2a708205871010e6,0x930581011248692a70820587111465,0x930581011448692a7082158711102d,0x930581011248692a70821587111065,0x930581011249692a70420587101465,0x930581011249692a70421587101065,0x930581091609692af042058710102d,0x930581091608692a70821497111065,0x930381011649292a708215871010a5,0x930781011649292a708215871010a6,0x930781011449292a708215871010ac,0x930581011449692a70c21587101829,0x9305010916086d2af0a20587111024,0x930581011689612a70822497101465,0x930581011689602af080358710142c,0x930581011688652a70822587309025,0x930781011649692a70421587101026,0x930581011289652a702205871018a3,0x930581011489612a70822497101471,0x930581011688652a70a22587109025,0x930781011648692a70801587111424,0x930581011689692a70820497101465,0x930581011689252a70802587101863,0x9305810114c9602af082358710102c,0x930581011489252a70822587101073,0x930581011488652a70a22587109031,0x930581091689612a70822587309025,0x930581091689612a70822587309023,0x930581091689612a70822497101065,0x930581091489612af0a20587101831,0x930581091689612a70822497101063,0x930581091689612a7082241710106d],
[0x9305810114c9602af0823587101038,0x930580091489612a70822587100473,0x930581011449692a7082158710102d,0x930581091689612a70822597301023,0x930581011249692a70821587101065,0x930581091489612a70822497101073,0x930581091689602af082358710102c,0x930581091489612af0a22587101031,0x930581091689692a70821597301025,0x9305010916892d2a70820587101066,0x9307810116c9612a70803587101822,0x9307810114c9612a70823587101032,0x9305010916886d2a70a20587109024,0x9307810114c9652a70822587101032,0x9301814110c84d25f1024436fa0220,0xc506886458304107b075000387fc00,0xc98048c6400ae113c4f00c00f381f8,0xc8c05c068007e00f83e78070e39c00,0x881f1c0600d0f11e700033ce078cc0,0xc81849861008f141c87004cf800cde,0xc98049c6400ae103c4f00c00f381f8,0x9309814111c84d25f1024436780300,0xc4168e044c302162387300c6140ec6,0xc9304b064009e103c0f8018c039df8,0xc94048c6400ae113c0f00c00f381f8,0xc4168e044c302162387300c6140f06,0xc4168e044c302162387300c61412c6,0x8506886478304107a1f5000387fc00,0x881f118600d70166461030c679b300,0x881f1c0600d1c11e700433ce060cc0,0x881f118600d501c64604333e663300,0x8b07106600d501d8418430c9983fc0,0x8bc1101e141631c6406600320670de,0x88c71c0604d1b136700136cb80401e,0x8b07106610d6c1d8418430c8063fc0,0x9301810913087125e22204c7980886,0x881f1c061010f11e680033cf818cc0,0x8b07106610d6c1d8480030c8063fc0,0x881f118440d331e66600300679b300,0x8b0710645010cd39c998030e00331e,0x881f118440d331e66000330679b300,0x8879061e031cc199986cccc618001e,0x881f138600d631a64e00333e603300,0x88c710e600d541f0418030f3e67000,0x881f138600d501c64600333e663300,0x881f198600d4316646003c0679b300,0x930181111609512c70022567309033,0x930181111609512cf0222567101033,0x9309810103c84d21e20284377c1100,0x930181111608552c70022567309031,0x9621820023c0f2460a68f6ce000c00,0x9621820007d0f2460868f6ce000c00,0x930181191609512cf0222567101032,0x932180191308f126660034c5f98000,0x9301811113087125624214c7b88005,0x8a1f118600d3318646003c0679b300,0x9309814110c05d21e202c4b67a0200,0x9309814110c85d21e28284b6781220,0x962182012300f047c468c6ce0180c0,0x9309814101c84d21e202c4b67a0200,0x260644790bd273180808c6cc0800c0,0x8a1f118600d4316646103c0679b300,0x931181011388592362028456d80609,0x883f130604d631c64c01363a667000],
[0x9319810111c86d21e30244367c0100,0x931181091388592362028456d80209,0x8a1f118440d3318646003c0679b300,0x9311802112c84d23e2828436781220,0x932180191308f116720034c5f98000,0x931181011188790af1020466dc0409,0x930381011348710e720214a5980885,0x9321810107083d07f06304c5998000,0xc08644610b10bf900a08f5ce0000c0,0x260640f90bd0b3900a08c5ce018000,0x931181011388590b72028454d80609,0x932180191708b116740134c1f1c000,0x9309814101c84d0df30244347e0000,0x932182010708b116740500f9818cc0,0x931181010380550b72021464dc0009,0x931181091388590b72028454d80209,0x9319810111c06d09f20284347c1100,0x9319810112c85d09f28284347a0200,0x9601830126026c4dc469478c039020,0x9601830126026c1de069478c039020,0x9601830126026c0bc4698788819020,0x960182412c02cc55c0ea8748818220,0x9609830120c05c1de308363c8c0020,0x9621830123007c17e268c6ce018000,0x9421830123023c47c668c7ce018000,0x9609830120c05c4dc708363c8c0020,0x960182412c02cc55e1694708039220,0x9601830126026c1de469458c039020,0xc80e470640118d0c231638406c50f8,0x960582012c02a85e618b070802848d,0x960582012c02a85e61891708068485,0x9621830127023c17e468c4cc01c0c0,0x90668e023cd03d065e103301863300,0x960582012442a85e618b070806048d,0xc10649804f04fe26266f0c01818000,0x961182012140b85b66086469180609,0x960582092c02a85ee1ab0708060085,0x8618e007030c00680c6d0631e670c0,0x9611822120c0ac5be6883439180220,0x960782012c42a85e618b070806008e,0x8660e0051c0c006601ecc0f661b300,0x9619820121c0ac59e6083439181300,0x8660e0050ccc00478988f4ce01b300,0x964182812b023c47e068c5ca01cc00,0x964182812b023c47e06904c801cf00,0x964102812300fc47e468c5ce018000,0x964182092e02784ae0c98588031809,0x964182212e026c4be0694588019c20,0x966182012700bc47e468c4cc0180c0,0x8660e0051c0c0066106ccc3600331e,0x8660e0070c0c00461868cc3606168c,0x8660e0070c0c04461848cc2426b2c4,0x8660e0050c4c00469848dc36063284,0x8660600f0c0c04461848cc2606b685,0x8cc0c01e18d8008603980501e670c0,0x8780e007c003101c036341770d8c20,0x8630e0050e0c1051980a3c029190f8,0x8668e0070c0c204398883c05058ee0,0x8c60c2060cc430c021f8370981b300,0x8630e0250e0c0051980a3c029190f8,0x8238e0050b0c00119809360589c01e,0x8238e0050b0c00519a093c0191c01e,0x8618e1070b0c0009980a350391c01e,0x8238e0050b0c00519a093e0181c01e],
[0x8238e0050b0c00599a0b3e0181801e,0x8618e1060f0c00419a0b3d0191801e,0xc67438180c53cc1a99c0301803300,0x8620e007c403001601e2c0f78f8c00,0xc8064e0640130d18419c00f2941ec0,0x8780e006c203041303c26154cf6009,0xc80c4e0640131518c51c00e6141b89,0x86a0e006c403001603e2c0f7878c00,0x8258e0070b0c0009980a350391c01e,0xc80c4e0640531918451c00e6049781,0xc8064e0641130d18451c00b2941ee0,0x8780e004c303001383623134ede100,0x8780e00ec203001303c26154cf6009,0xc81849864001f061c87b04c1800cde,0xc8064e0601130d18451c0072941ee0,0xc8304b064051e04340de01830315a9,0xc8184b064411b041c07e00c381c0de,0xc8304b064051e04340de01822315a9,0xc8064b0641118c4c429e0030ec50f8,0xc8064e0641130d18451440b2941ee0,0xc8064e0641130d18459c00b6160fc0,0xc8064e0641130d18419c00b2941ec0,0xc80c4e0e40031518453c00e6141b81,0xc8c048e640017041c278c60c01cc1e,0x8708e006c2030013836231356bc020,0xc8064e2641130d18459c00b6140fc0,0xf07b08060c13c1f8982c4c7980000,0xc8184b865010f041c87b00c9800cde,0xc8c048e64411b041c278c60a01cc1e,0xc80a4e0640131918451c10e6141b89,0xc80a4e0640131918451810e6149b81,0xc980481e41128d1c43103c031c10e6,0xc98048c64052e11340d18c00b305a9,0x906696023cc43e0678033301863300,0x9301810907093126700314b7980886,0xc8304b064053814340d601830315a9,0xc8064b064113814c43160030ec50f8,0x880e4e0641130d18451c00b6940ee0,0x880a4e0640531918451c00e6341b89,0x880e4e0641130d18451c00b2941ee0,0xc98048c64052e11340b18c00d305a9,0xc81843864012c141c87304c9800cde,0xc980481e01128d1c42903c431c10f8,0x889849865010f041c07b00c9980cde,0xc8184b865012c141c87300c9800cde,0xc8224b064013814340d601830315a9,0x9301810907093126f02304a7980885,0xc8284b0640138141c0744183019cf8,0xc8a0486640127149c070c60c01cc1e,0xc98048e64412b111c270cc0271c01e,0x880e4e0641130d18451440b6940ee0,0xc80c4e0642131918461c0062341789,0xc80c4e064213191846141062341789,0x9303810107093526702304a7980885,0xc80c4e0642131918423c0062341789,0xc98048c64042e11344d18c00d305a9,0xc98048c64042e11344d18c00d281a9,0x9303810107493126700304a7888c84,0xc98048c64042e11344d18c00b305a9,0x9303810107493126700114a7980c84,0x89a048664412b111c070cc0071c31e,0xc98048660402b111c470cd0071c31e,0xc98048c64052e01340d38c00d281a9,0xc98048c64042e11344b18c00d301a9],
[0xc980481e01028d1c46903c431c00f8,0xc8604e064093c10641941300a5168d,0xc8604e064093c10640bc0300a5168d,0xc8604e064093c006c1941301a53685,0xc980483e41028d1c46903c031c00f8,0xc8604e0640938506c19c03018532c4,0xc90848c64002e111c4714c007380f8,0xc8604e0640928506c19c030185b2c4,0xc8604e0640924506c19c030185b684,0xc80c4e0e42131918423c0066141789,0xc806462642130d18469c0076140ee0,0xc8a048664002b019c471cc0271801e,0xc8a048664012b019c073cc0271801e,0xc8604e0640d3c106419c030185b2c6,0xc8064b0641038d4c529608300c50f8,0xc8604e0640d3c106419c0300a5168c,0xc8604e0640d3c106419c0300a1b28c,0xc8604e0600d3c106419c0310a5328c,0xc8604e060053c106419c0310a5328d,0xc80c4e0e42031518463c0066141b89,0xc8604e064053c10641941300a5328d,0xc8604e0640d3c10640bc030181b28c,0xc8604e0640d3c10640bc0300a5328c,0xc8c048e640037141d270ce0001cc1e,0xc8604e064053c10640bc0300a5328d,0xc8604e0600d3c10640bc031185328c,0xc8604e060053c10640bc031185328d,0xc80c48c64810556058111063d36009,0xc80648e644023d705a10c83007fc00,0xc81849866010f121c87304ce60001e,0xc80c48c648105560d8118063d36009,0xc89849864002f141d07308c8180cde,0xc8604e0e4093c10641bc0301853685,0xc8a048664003b141d071ce0201cc1e,0xc818498640d0f160581300c7878cc0,0xc80648c649106d605811403373e020,0xc80648c649106d6048918032f1e020,0xc80a4e0642131918461c0062341789,0xc8384e0648133101c07500c2704c1e,0xc98048364213191842306c16141631,0xc80e4e0642130d1846144036940ee0,0xc80a4e064213191846141066341b89,0xc8604e0e4083850641bc03018532c4,0xc980481e42130c1a46107c06960e18,0xc980486644133111c470cc047833c0,0xc980481e42130d1a46903c46140e38,0xc98048364211151846105c06341a31,0xc80648e664103d304a10c03d81cc00,0xc8604e0e4053c10641bc0301853685,0xc888481e60118d0c431036036c5026,0xc8424e064093c106419c030185b2c6,0xc80c48c608105560d8118263d36009,0xc980481e42021d1a46903c06160e18,0xc98048364253191846106c02341631,0xc830483e48005d60589031837c1c20,0xc8284b066011e101c074418c6010f8,0xc806486608007d685a10c231f1f000,0xc980481e01130d1846903c46140e38,0xc980481e03130d1842903c46141e18,0xc8a048666011b109c070c603e1cc00,0xc80c48c60850796058118262b36009,0xc818498600d0f160581300f7878cc0,0xc80648e64c103d604a10c033f1b000,0xc8424e064093c10641941301a532c4],
[0xc80a48c64810796058111063d36009,0xc80648660c103d6058110231f9b300,0xc8424e064093c006c19c13018532c4,0xc80c48c60850796058111262b36009,0xc80648c609106d6058114232f3e020,0xc80c48c60850796048318262b36009,0xc80c4e0642121518c6188066149b81,0xc80648660c103d604a10c333f1b000,0xc8424e0640938506c19c03018532c4,0xc828481e48105d62581031837c1c20,0xc8064e0648130d0c429a00729260f8,0xc8304e0648136102c0da0180d099a9,0xc8304e0648136002c0da1180d099a9,0x88624e064053c106419c0301a53285,0xc8064e0648130d0a429a00731260f8,0xc80640e608007d605a10c331f1b000,0x88624e0640d3c106419c0301a5b284,0xc8064e0649130d0c431a00329260f8,0xc8184e064c133101c07a00c2180cde,0xc8604e064093c10641982300a5168d,0xc806462603130d18469c00f6140ec0,0xc80648e60c103d604a10c233f1b000,0xc8604e064093c1064138231185b286,0xc8604e064093c10640b8231181b28c,0xc8604e064093c1064038231181b28e,0xc8604e064093c004c198330185b2c6,0xc80a48c60810796058111263d36009,0xc988481e42130d1846103c46140f1e,0xc8604e064093c104c138231185b286,0xc8604e06409285064198221185b2c6,0xc88248364213191846105c06341a31,0xc80e4e0602130d18461440b6940ee0,0xc8604e064082c5064138231185b286,0xc808481e42130d1846107c06960e18,0xc8604e0640938504c19823018532c6,0xc8604e0640930506c19823018536c4,0xc8604e0640928506c198230185b2c4,0xc828481e08106d62581033837c1c20,0xc8604e0640928504c198230185b2c6,0xc8604e0640924506c198230185b684,0xc8604e0640920506c198230185b6c4,0xc8604e0640938406c19833018532c4,0xc908481e42130c1a46107c06160e18,0xc8604e0640934406c1983301853684,0xc90248364212151846106c06149a71,0xc8604e0640924406c198330185b684,0xc8604e0640838506c1b823018532c4,0xc8604e0640828506c1b8230185b2c4,0xc80c48c64810556058121063d36009,0xc80c48c648105560d8120063d36009,0xc8184e0648133101c61c01c0780cde,0xc8064e0648130d0c449c00729260f8,0xc8224e064813610340da0180b099a9,0xc8184e0604133101c41c01c2704c1e,0xc8604e0640d3c1064198230021b28e,0xc830481e48105c62581241837c0c20,0xc80648c649106d6048920032f1e020,0xc8604e0640d3c106407c030181b31e,0xc80648660c103d604a120133f1b000,0xc8060e2648130d0a449c00331060f8,0xc8c0481e20118d0a50903e030c50f8,0xc806486620103d285210c93c07fc00,0xc8c0486620117109d010ce0261cc1e,0xc8c0486620017109d210ce0061cc1e],
[0xc81849862001f121d8130cc0600cde,0xc8180e8648137109c41c00c0704c1e,0xc8180e8648037109c61c00c0700c1e,0xc818468604133101c41c01c0704c1e,0xc8224e0648136103441c0180d099a9,0xc80c4e0602131918451c00e2341789,0xc80c4e0602121518451c00e6149b41,0xc8604e0e4093c10641b82301853685,0xc80648e64c103d6052120031f9b000,0xc80648e64c103d604a120033f1b000,0xc826486648103d6058130031f9b300,0xc8284e0648136101c4184180720cf8,0xc828481e48106d62581201837c1c20,0xc8180b862001f121d81308c0600cde,0xc80c4e0602121518c51c00e6149b81,0xc80c4e0602031518c53c00e6141b81,0xc8064e0602031d1a459c00f6140ec0,0xc80c4e0602531918451c00e6049781,0xc80c4e0602531918451c00e2341781,0xc80c4e0602531918451c00e2249781,0xc8224e0648136102c0da0180d099a9,0x906792026c103e06680330f8663300,0x88384e064c133101c41500c2700c1e,0xc8424e064093c1064198230125b2c6,0xc80e48c608106d60541142337d9020,0xc8384b062011b101d01508c261cc1e,0xc8284e0648136003c07a4180720cf8,0xc80c4e0602531918451410e2341781,0xc8064e0603130d18451040b2861ec0,0xc80c4e0602531918413c00e2341781,0xc8184e0600d33118447c00f611b3c0,0xc80c4e0e02031518453c00e6141b81,0x889845865010f101d07308c8180cde,0x7180279883d0ce81c19c0301863300,0x4f00f0c207c61c3000e0778f039c00,0xc8064e2603130d18459c00b6140fc0,0x889845863010f101a073cc01980cde,0xc80a4e0602131918451c00e6149b41,0xc80a4e0602131918451c00e6049781,0x26c194011e101f839001898c039df8,0x26c1940318101d839301898c039df8,0xc80a4e0602131918451810e6149b81,0x9301811107093106f02304a7988085,0x383181c301cb015038107380f381f8,0x38c1870301c8614023107e03039df8,0x3981850301c8611c23107a00f381f8,0x3981844301c8c11426107880e79fc0,0xc80e4e0602130d18451040b6960ec0,0xc80e4e0602130d1a451c00b6940ee0,0x880a4e0602531918451c00e6149b41,0x880a4e0602531918451c00e6049781,0x880a4e0602531918451c00e2341781,0x3861898320c831202198340e060cde,0x3b019c0313008c11c20234ca11c31e,0x3861918343010c41c808373980331e,0x3861918343030041c8083f0181b31e,0x76001fc031c3e21c78007070001df8,0x3861898210c93106680830cf800cde,0x38c1870386040c81909e01406c50f8,0x38c1870386041883103e0110cc45a9,0x38c1870383040c81b21d00c06670de,0x38c1970301c4604c50118870039df8,0x3819846398040c09b018c50267fc00,0x38c1970301c460c050118073039df8],
[0x38c1870386040c03909e01406c50f8,0x5f00f30019c61c0c00e0778f0001f8,0x3861858383050081b81f00c061b31e,0xc98049664002b009c471cc0271c01e,0x2781a600c8e03109e180010469f01e,0x3807841b9104508c301836030ddc20,0x880e4e0603130d18451440b6940ec0,0x880e4e0603130d18451040b6960ec0,0x3819846304c540b03019c03c01cc1e,0x3819846314044c81b019c60067fc00,0xc98049c64042e10344d11c00d305a9,0x3819846294044c81b218c60067fc00,0x3807841a9104508c309836030ddc20,0x2661a18090e131c1e180040f800cde,0x3861858290050c81b81b00c066331e,0x38c1870285041c81b09e01806c50f8,0x38e189833008310621983407818cde,0x3861858213050c81b81f00c060331e,0x3819846204c540b03219c03c01cc1e,0x3819846214044c81b219c60067fc00,0x38c1870207044c81b21d00c066701e,0x3b01d00047008c264998023269f01e,0x3981c80032c8c003a170bc06122de0,0x38c1828383040c89b01e00c266701e,0x3981c80021c8c005a170bc06122de0,0x3981c80024c83011a4713c018e701e,0x5e0067c031ff000380e38380001df8,0x2c61c2004f020f182184c43f800cde,0x2c61c2004f020f182184cc07818cde,0x2c61c201c3020f181064373980331e,0x2c61c201c3020f1810643b3806331e,0x3861c8001cc93041b078370980331e,0x3861c8001cc93041a878330980331e,0x73000cf91e007d03c0f9860c039c00,0x23e1c80133080c78467c00c061b31e,0x3981c82032c8c005a170bc06122de0,0xc98849c64002e101c4714c007190f8,0xc90849c64002e101c4714c007380f8,0x29c1c40181c4633023098870039df8,0xc830491e48106d60541031829d9026,0xc806496648103d605411c031f7c0c0,0x91869862f0d0cc1e7983030618001e,0xc80c49c64810796054111062bf0409,0xc806496648103d485610c131ff8000,0xc8184c1e00d631304a18360a0670de,0xc8184d866010f101d01700c8660cde,0x3839c8800bcb0011a47230c5efc000,0x38e1ca002cc83041b074330980331e,0xc8064f0660118d0c509600730c50f8,0xc8184f066011b101d21601c061c0de,0xc980485e42130d1845103c029412e6,0xc8064c6660103d285210c13c07fc00,0xc98048764213191845105c06341b89,0xc980485e42130d1845104c06940ee6,0xc98048764213191845105c02341789,0xc8c04c6660017109d210c60061cc1e,0xc8c04c1e60011d0a509036030c50f8,0xc8184d866001c121d81300c0660cde,0xc8184d866001f121d81304c0600cde,0xc8064c6660007d285210c13c07fc00,0xc8064f0661118d0c509600330c50f8,0xc8184f066411b101d21600c061c0de,0xc980485e42130c1a45107c06940ee0,0xc980487642131818c5105c06341b89],
[0xcb00419e00c5c126498330f9e03300,0xc860461e00c70186618c3301863fc0,0xc8060ce644023d705a10c03007fc00,0xc8a00c664003b141d071c60201cc1e,0x27619c020f100ec1ce00c0c8060cde,0xc980485e42121d1245103c06160fc0,0xc980485e42101d1a45103c06960ec0,0x2467901a0f1602a1c604c3c998001e,0xc980485e42121c1245107c06160fc0,0xc980485e42001d1a45903c06960ec0,0xc8184f866001c101d81300c0660cde,0xc8440e0e4013c506c19c0301853285,0xc98048764253191845106c06141781,0xc8464e064013c106419c030185b2c6,0xcb00407e04d631304c00f63a664300,0xc98048764253191845106c06141741,0x520d930024141b3012188500a2d631,0x520d930024141b3012188510a35631,0x5207930024140f3012188540e1de38,0x520d930024141b3012189500c2da71,0xc8180f866001f121d81300c0600cde,0xc8060ce660007d285210c03c07fc00,0xc8c00ce660017109d210c60061cc1e,0xc80648e648103d605411c031f7c0c0,0xc818419e10d0f1c0700433c998001e,0xc98048760253191845106c16141741,0xc818419e1010f1c0680333cf81801e,0xc8184d865010f101c81b00c9818cde,0x27619c021c100ec1ce00c0c8060cde,0x5207930024141f3212188500e1ce38,0x520d93002454173012189500c35a31,0x5207930025141f321218850061ce38,0xc8384f066011b101d01500c261cc1e,0x521993002414333012182511a57485,0x52199300241433301218211125f086,0x521993002414333012182111a5f484,0x258790187c143287d8130001863fc0,0x52199300241433301218350185f0c6,0x521993002454373012182501857485,0x521993002454373092182501857085,0x521993002454363092183501857084,0x520b9300241417301218250185708d,0x5419a60048083e61e00b01c19e0cc0,0x5219930024142b3012182511a67485,0x5219930020d4333002780533867c00,0x5207930025140f22031805c161fc00,0x5207930025101f30031805c161fc00,0x5207930025141f320318058161ec20,0x5207930025141f220318058161fc00,0x930181091508692cf0224547510025,0x520b930024141b3003381581c37801,0x520f932024140f300318058161ed20,0x5219930024542f3012183501867086,0x5219930024542f2092182501867484,0x5219930004542f3092182501a67084,0x520b930024142b301238350186708c,0x521b930824142b3012182501a67085,0x521b930824142b3012382501867085,0x521b830824142b3012383501867084,0xc9000b864010f121c87b00c9800cde,0xc980087e42111d1a45103c06940ec0,0x5219930020d4333010780533867c00,0xc8604e1e00c70106618c3301863fc0,0x882649664c103d605410c031f78300],
[0xc980087e42111c1a45107c06940ec0,0x5219930020d4723810790431863cc0,0xc8600e1e00c7c186618c3001863fc0,0xc8464e064013c1064198330187b3c0,0x5219930004d4733810780433863c00,0xca20407e00d631304c00f63a664300,0xc90248764213191845105c06149b41,0x520f932026140f241298058061ec20,0x5219930024942b301218250182f04d,0x5219930024942b3012182511a67405,0x5219930024942b301238250182f00d,0x5219930024942b3012382511867405,0x520f932026102f301298058061ec20,0x520f922026102f301298058061fc00,0x520f932026142f341298050061cc20,0x930181410589192771030456d80609,0xca60461e00d3c10641903c01863fc0,0xc898419e00d0f1c0700433c998001e,0xca80419e00d6c026418730f9e03300,0xca00461e00d3c086419c3301863fc0,0x5213930024942b3012383501867006,0x520b930024942b301238350186700c,0x8988485e41130d1845103c06140ee6,0x5207930006142f341298054161dc20,0x521b930824942b3012382501867005,0x521b930824942b3010382501867045,0x521b830824942b3012383501867004,0xca80419e00d5c126418330f9e03300,0xca00461e00d70186418c3301863fc0,0x520d930026143a3412388500c2d809,0x5207930026142e341298854061dc20,0x520f932026142f241298050061ec20,0xca80419e00d5c026418730f9e03300,0x8898419e10d0f1c0700333c998001e,0x9309814104c91d25f1030436781120,0x88444e064093c106413c031185b286,0x88444e064093c10640bc031181b28c,0x884648c648106d6048918072f1e020,0x520f932026102f341298058061cc20,0x500f932026102f34129805c061cc00,0x89304b0660115101c074418c019cf8,0x884c48c64810556058111063d36009,0x9311810106c81d21f08184367a2020,0x88444e0640d3c106419c030181968c,0x8870481e48105d62581031837c1c20,0x88444e0640d3c106419c0300a5168c,0x88444e0640d3c10640bc030181b28c,0x520f932026142e341298850061cc20,0x520f132026043e341298850061cc00,0x8846486648107c685811c031f1f000,0x884c48c64850796058118062b36009,0x884648c649106d6048918032f1e020,0x884c48c64850796048318062b36009,0x89304b062051e10340d6098c0315a9,0x89304b062051e10340b6098c0315a9,0x8906486624103d304a10c93187fc00,0x891849863010f101c8130cc6018cde,0x89064a2621118d0c4316083c0c50f8,0x884640e648103d605210c131f9b000,0x884c488e4810556058118063d36009,0x930181111509612970024567308033,0x884648e64c103d605210c031f9b000,0x884648e64c103d604a10c033f1b000,0x884648e64c103d604210c033f9b000],
[0x8868481e48106c62581071837c0c20,0x890648e624103d304a10c83187fc00,0x89184b863010f101c81308c6018cde,0x881e498640d0f160581300c7878cc0,0x89384b066411b101c07500cc01cc1e,0x89064b0660118d0c4298007c0c50f8,0x930181111509612d50424567308023,0x89384b062411b101c07508cc01cc1e,0x899849863010f101c07408c6180cde,0x89304b0660115101c078418c019cf8,0x89304b0660115103c078018c019cf8,0x89064b0661118d0c4298003c0c50f8,0x8906486624103d304a18013187fc00,0x890648e664103d304a18003187fc00,0x538190600c170306061300c79180de,0x538190300c17030306130056d48271,0x526196000314c3600190c41631328d,0x807896047c103366261300c0618cde,0x8c180d806f38c0c630740008018cde,0x8f0003619b2633300061063a0040de,0x526196000314c3600150c41631328d,0x526196000314c3408150cc0611b2c6,0x526196000314c3600190c83611b2c6,0x52619600031487600150cc0611b2c6,0x52619600031487600190c82611b2c6,0x8318301983fe000f8c05063a667000,0x836030198cfe0039818400f8663300,0x82a09064471183363018003261cc1e,0x52619600031487608150cc061132c6,0x8c0603601bf07031bc1500f3e04000,0x87806063c3330c18060333379e001e,0x8c180d805f38c0c630743008000cde,0x8f000361172633300061363a60401e,0x538190300c16230706130056d70609,0x8318301944f830c18c05060a06701e,0x83c0301941f980c1830141828ddc20,0x522396000314c3600150dc06113685,0x522396000314c3600170dc06113684,0x521996000c1433600473083187b3c0,0x5419ac0014083ec1cc1100c387fc00,0x5701a180130d0e19c98303cf80001e,0x5231930021146330109844132554a5,0x8c1803998ce1f301b01403cf80001e,0x81e03818f0fcc0619800c0c1863fc0,0x8c600e183cf7001981f0f301863300,0x530990180c16230586934036778200,0x5231930021146330109844326c5c38,0x5231930021146330109840326cd832,0x5231930021146330109840326cdc30,0x5231930021146330103840324cd832,0x52319300211463301098403325d4a4,0x528990180c14330586134036f58200,0x83c03039e1f980c3830181830ffc00,0x520796000d101f60051308c0678ec0,0x5231930020546330103844224c5873,0x52319300211427301098422305d0e6,0x5661ae000308ce61c18c003618331e,0x5231930021544730909844224c5838,0x538990380c16230586930036758220,0x5231930021546330909842230550ad,0x8c600e1970e7c3018190c001863fc0,0x5231930021546730909842230550a5,0x5231930021146330105844132554a5,0x520b96000c141b6005131880c71b89],
[0x523193002154633010b842334dd024,0x523193002194633010d0681c0c45a9,0x5219918020d4331810703c0619b31e,0x5231930021546330107842330dd024,0x5219918020d433181074380e06331e,0x5231930021142721109846024c5873,0x5231930021142721909846024c5872,0x5207906038140f061a16090181cf1e,0x52319300215467109058460305d0a4,0x5231920821146330105846030554ad,0x523193002194473010d0680c0c45a9,0x523193002190473010d0681c0c45a9,0x52c1906020d543061071380387fc00,0x5223930821146330105846030550ad,0x52319300211463211098442344d863,0x5223930821146330107846030550ac,0x5233830821146330107856030550a4,0x5231930021142b31109844132c54a5,0x89801819f0fc00618600c0c1863fc0,0x538190c00996830c00d26182bf0409,0x523393082114632110b846024c5831,0x5231930021142721109844234c5863,0x5231930021142b20909846032c54a5,0x5219918020d633580870340818331e,0x5231930000d46330007846136d5026,0x52a1906020d78346027130c207fc00,0x5299938020d633580870330800331e,0x522790e038160f460a1600c201cc1e,0x523393082114632110b844234c5821,0x538190180d169303831380337d8020,0x8606e00611cc00540e8ac748640ec0,0x5219918020d43f19981c030187b300,0x5207930025140f221311884c019cf8,0x5231930021d4632090d842230d5428,0x241f219a9331c0c0700300f981b300,0x5231930021d4673090d842230d5020,0x523193002154673090d842230d5021,0x5231930020d4673090d842230d5022,0x523193002054673090d842230d5023,0x5231930021d4473090d842230d5028,0x5213930021142b3110b856030c50e4,0x5231930021d4671090d842230dd020,0x8c18c01c23c540702a6e38c2067000,0xc1f846180c54c71aa0e08c2067000,0x5219918030d533381070380600331e,0x5207906034144f0e1c16080181cc1e,0x52c1906024d5430e1070380187fc00,0x5233930821142b3110b846030c50a5,0x5219918030d1333810703c0600331e,0x52c1906024d1430e1070390187fc00,0x52319300219463211098460304d873,0x523193002194632110b8421304d871,0x5231920821946b3110b846030c5429,0x5233930821946b3110b846030c5021,0x5233930821946b31103846030c5023,0x5231930021942721109856030c5871,0x5469a6204208ce61e10c033614021e,0x5231930021944b311098460304d073,0x5231930021944b31109816030c5073,0x5231930021944b3110b8421304d071,0x5231930021944b3110b840130cd431,0x860ce046118c00580e0a8518c41789,0x8606e04610cc004a0e0a8548641ee0,0x5231930020d46e31909856030c5024],
[0x8606e02618cc004c0f0b47886200f8,0x2467261a8d331084610c0336140226,0xc67878180c43c67a98ccb00003300,0x5213930021944b3110b856030c5071,0x521393002194632110b856030c5871,0x52319210211463211098460344d863,0x84e0c01c2cc5304629e8fb08003300,0x821ee00610cc005a0e8ac708640ec0,0x820ee04611cc00580e8ac708640ec0,0x4e7858180c53c47a988cb08003300,0x5299938020d43f199818030181b300,0x85c0e0061e0c004383e1f873039c00,0x9301908113013c27b27234cc087000,0x9181882108c88d05d91049847831c0,0x9189880108c88d05d91049847831c0,0x918188810b08b1165811083799801e,0x9189884109c88d15d910490469c300,0x918188410988991358108904b8a389,0x9301812104c96109f0024547118038,0x91a188010b08f1165a10093591801e,0x9191880108c8ad03d91009447812e0,0x9191880101c8ad11d91049047812e0,0x920780612c0ac1586060cbc07f8000,0x9189884109c88d11d91049047822e0,0x90638801230a2d264c50070e00b286,0x90618841218a19234e10870d009789,0x90618841218a19234e10851d001789,0x90618841218a19234a30870d001789,0x90e18801130a3107c674033e603300,0x9069880103ca0d21ce10874d800ec0,0x9069880103ca0d21ce10c70d800ec0,0x9049884120ca0d21ce10864d800fc0,0x9069884101ca0d21ce10c70d800ec0,0x901d88012c0aa13848d00458c41789,0x90178801250aa13848700478641ee0,0x901788012a0a513848f004b8601ee0,0x904788010e0a512c4872043c6210f8,0x9039890104ca0d31cd9104cf80001e,0x20a6487943d23270420e3d00067000,0x20e6427943d23258480b3f00003300,0x930180611c09c1387000c6378600de,0x930180191c08d138700032c6e38218,0x9301908113018c27b27834cc087000,0xf30f3019e007c0f80e0767ce00000,0x930180291c09c138f0206686c30231,0xb30003661b100f083186363a0040de,0x930980191c09d13870803686618238,0x920980191c09d13860803686e18238,0xb0600c6663010f002e04f038603fc0,0x8c61c02182c60ca1b014428c840fc0,0xb30000fe03d183083186363a667000,0x8ce1c00193073087b010330661b300,0xb0600e6633040f003e10f00061bfc0,0xb018039e0cd50320079833cf80001e,0x930181211609612c7002455751042d,0x918188090a88711652102c058d404d,0xb260066633100f001e10fc0061bfc0,0xb0e00c6663100f002e04f038603fc0,0x6199998200d00fe00180f0f679b300,0x6199998200f001e001e0f0f679b300,0x6619e18020c3018649830707818cde,0x7819998020c301c1d800c4c601bfc0,0x1999878083c43d19a67c000061b300,0x1999878083cc3119e60c003061b300],
[0x1e6181e0e0cb00479980c4c6018cc0,0x1e19e18023c13c41886b3738003300,0x1e19e18023c33041980b3f0001b300,0x1f81e0383e03e01c0703f3f0e38000,0x30f1f30066001c0383e1f67ce00000,0x19990f8083c43d19a67c000061b300,0x19990f8083cc3119e60c003061b300,0xf31730007e07cc000e0767cec6000,0x8a60c0644f010cc189f8f40e000cc0,0x8c07c041980780aa3191403265de00,0xb8600e6703070101a07f000061bfc0,0x840fc001980790ac3191803261ed00,0x17311f0007c87c33cce00070ec6000,0x13990f8083c43d19a67c000061b300,0x181e6618f0cacd884600c2c19e0000,0x8417c001980690ac3111403263ec20,0x8187c021b018a29800703c46140ee6,0x9089884108c8d111c9900c04f822c0,0x8187c021b018a29800f03446940ee0,0x840fc041980780aa3191003265de00,0x181e6680f0ca8d804401c2c19640c0,0x81e1c8018c183207980c3c31863fc0,0x8361c201e01832078e0330f981b300,0x81e1c0098c183285181c030185b2c6,0x81e1c0098c183285181c0301a53685,0x8187c00180c8e08a149c02331a00f8,0x81a3c0018c183685181c0301853685,0x80f9c001931e02a1860333cf80001e,0x81e1c0118c183286181c0300a5168d,0x81e1c0118c183286083c0301a53685,0x81e1c0118c183286183c0111853685,0x81e1c0118c183286083c0311a53285,0x786661b0ce0fd80618303079e0000,0x81e1c0118c183286083c0111a53685,0x81e1c0118c183286981c1301853685,0x8199c10183180e818a1c01c2704c1e,0x8199c081b0088e818591ca0271c01e,0x81b1c10186181a82981c1380d019a9,0x81e1c0118c083686183c0301853685,0x81e1c0118c083686183c03018536c4,0x81e1c0118c083686183c0111853685,0x81e1c0118c083686083c0311a53285,0x8199c10183084e818a1c03c2700c1e,0x81e1c0198c183286181c030181968c,0x841dc0099807a0a831110052c35a09,0x81e1c0198c183286181c0300a5168c,0x81b9c00183088c89961d02c071801e,0x81e1c0098c183286181c0311a53285,0x81e1c0098c183286181c0111a53685,0x81e1c0198c183286181c0311a5b284,0x81e1c0098c183286183c0111853685,0x81e0c0098c583286181c0311a53285,0x81b9c0018308cc89961c02c071801e,0x3666c1913e83c38461400c9803300,0x81c3c0118c183286981c13018532c4,0x81c3c0118c182686181c03018532c6,0x81e1c0118c183284981c022185b2c6,0x8037c101861b02e000f031437c1c20,0x801fc10180db02e00391c231f1f0c0,0x81e3c0118c583284981c0301853286,0x80d9c40183180e818a1608ca01cf1e,0x81b1c101b0180e8182918a00f1d0f8,0x8037c101861b02c2007073837a0c20,0x8037c10180db02c20311423373e020],
[0x8079c40183180e818e1708ce060cde,0x8361c201e0183207860330f999b300,0x8037c10180db02a203114232f1e020,0x8037c10180db028203114232f3e020,0x81e1c0118c082686183c02318532c6,0x8199c18183180e81981c03c2780c1e,0x81e1c0118c583286181c0220a5328d,0x81e1c0118c583286181c023185b286,0x8037c101861912e000703142fc1c20,0x8199c101b0084e818390ca0271f01e,0x81e1c0198c183286181c0220a5168c,0x80c7c4019808528c00f03e00ec50f8,0x81e1c0418c181a83111c0280a71789,0x8187c101b008528c00f03a431a0cf8,0x81b1c101b0581a8303118a10d361a9,0x81e1c0418c181a82911c1280c71b41,0x83c1c08198183207a21830c387f0c0,0x8199c181b0180e818390cb0079b01e,0x8037c121861b02e0007033837a0c26,0x81e1c0418c081683113c0290c71b41,0x81e1c0418c081683113c0290c69b81,0x80c7c40181d8528c0c1608388c50f8,0x8079c019831b02e0061300f7878cc0,0x81e1c0418c581a83111c0290a71b81,0x81e1c0418d180e81911c02c0858ec6,0x81e1c0418c581a83111c0290a69b81,0x81c3c0118c183686181c02318532c4,0x81c3c0118c182686181c02318532c6,0x81e1c019b01832860673083187b300,0x8139c101b0084e818390cb0079b01e,0x81e1c0198c183286181c0331e7b300,0x80d9c48183180e818a1609cc01cc1e,0x81e1c0418c581a82911c0280c69b81,0x81e1c0498c181a83111c0280a71781,0x81e1c0498c181a83111c0290a71b81,0x81e1c0618c180e81911c02c0858ec6,0x81e1c0218c180e81911c4280659ee0,0x81e3c0118c083686183c0231853284,0x81c3c0118c083686183c02318532c4,0x8139c101b0180e898591ca0079801e,0x8c19c0801b0780a1ae1530c3e00c00,0x80b9c40183180e898c1508cc01cc1e,0x80f9c40183180ea1861708ce000cde,0x80c6c401a0d8628a0c14483c0c50f8,0x80b9c40198180e898191ce0381cc1e,0x808fc4019818528c00703e00ec50f8,0x802bc101819b02e003118263d2e009,0x8c18c0801f0780a1be1530c1e00c00,0x8139c101b0184e898590ca0079801e,0x81e3c0118c583686181c0231853284,0x81b9c101b0084c898790ca0071801e,0x80c6c401b818528c00703e00ec50f8,0x80c6c401a0d8528c0c1608388c50f8,0x8149c0418c180e81919c02c0678fc0,0x81c9c0418c180e83911c4280658fc0,0x8169c0418c180c83919c0280678ec0,0x8117c001b018a28a00707c06141ee0,0x81c9c0418c081e81919c02c0658fc0,0x81c9c0418c181e83911c0280658fc0,0x8159c001b0084e918392cc0271c01e,0x8077c0018e1912d000703182fd9020,0x8159c081b0180e918392cc0271c01e,0x8117c001b118a28a00703c06141ee0,0x81174021b018b29800703c06160fc0],
[0x81174021b018329800703c02941ec0,0x80d8c481a3180e818a1609cc01cc1e,0x8147c001b118e28a00703c031c10f8,0x811fc001b0188e980190cc0611b3c0,0x2e66c1b03e93c184e1800c9803300,0x81474021b018d29c00703c029c00f8,0x802fc10180db02e20311423371e020,0x803fc10180db02e80191c231f1f000,0x803fc10180db02c80191c231f9b000,0x802fc10180db02c20311423373e020,0x80f8c401a3180ea1861708ce000cde,0x803ec401a0d942b00190c83387fc00,0x802fc101861b12e0007031437c1c20,0x80f8c401a3090e818e1308ce000cde,0x1e6698303e83c6058130c31863300,0x803fc10180cb42e00390c231f1f000,0x803ec401a4d982a80190c83187fc00,0x80f8c401b3190e8186130cc6000cde,0x803fc10184db02e00190c233f1f000,0x803fc10184db02a80190c233f1f000,0x7e607b60ee0c184604c3c9998000,0x9301818113093122d04305a790084d,0x9301818113093106d04305a7908845,0x9321811917093136740134c1e1c000,0x187861e3f03f00018063c3c679801e,0x7ec61d30cc3386060333379e0000,0x6661f84f000cd87e1e00001e7b300,0xc78c1e44c180e81981c00c679801e,0x8c0fc04018c780aa2d158033605020,0x3306fc055000c03801e4f0c9803fc0,0x9321811917093116740134c1f1c000,0x9301818913093106d06305a7908804,0x934180191609e12c74004543618c26,0x934180191308f126740034c3e98c00,0x934180191308f126660034c3e98c00,0xf600d985cd8f23e006430c980001e,0x8c15c0081b0788a81c3500d3804085,0xf06331914de328e0001060a06701e,0xc1e331914de328e0001063a667000,0x3c6031994cc30c818190cc079e001e,0x8f00c06062c18c298c65760a845200,0x8f01c06060c18c298ce5b64b006100,0x821e07807c18ce99999cc00061b300,0xb0c104185e1a628a0c7638088010f8,0x209ef0651300c038307433cf800cc0,0xb031070046ca1e818a978843019c20,0xb019070047ca4e818b96c80181cc00,0xb019058013cb0e818f93cc01800cc0,0x934180991309b12e760034c1e18c00,0x934180a110c98d23f48184336c6020,0x934180811309b12e760034c1e18cc0,0xb119038043c90e818f93cc06000cc0,0x934180291609e128f4206583c31809,0x934180991309b10e760034c1e98c00,0xb019078043da0ea18797c801800cc0,0xb00704e058db82a801f1f800667000,0xb0c104e058da0e898d95c80c00401e,0xb019078043cb0e818f93cc01800cc0,0xb019078043d30ea18797c801800cc0,0xb6010161c0c14e1198050a0396401e,0xb301106160c14f018c05060a06701e,0x9c00830798020c41a2898e308c50f8,0x9c00830798020c03a3098e308c50f8,0x81871801360a8fe0046143809010f8],
[0x9c08830798020c41a3098e308c50f8,0x81e11801330acfe00660c0f001b300,0xe0301b0301a219b05c0189802315a9,0xe0301b0301a219a0dc0189802315a9,0xe0301b03016219b05c0189802315a9,0xe0061863142381865181383207fc00,0xe018198310220d985604c8c8018cde,0xe30000db182910c1f06181828ddc20,0xe0301b0301a205b05c018980c315a9,0xe0301b0301a205b05c018910c315a9,0xe00618e3142381865180383207fc00,0xf80006c0c188986314ad8b801081a9,0xe0181b8310220d985600c8c8018cde,0xe0180b8310e20d985604c8c8000cde,0xe0221b0301a219b05c0189802315a9,0xe0a0186300e20d8651860e0201cf1e,0xe0301b0301a205b058218980c315a9,0xe0060661c428800f85eccac271c000,0xec00036060e440318c6536cb80401e,0xec00036060e04cf03c1500c381cc1e,0xec0000d8782110cc33114030eddc20,0xe0180d8180e10fc0078700f8660cc0,0xe0180d8110e80c3e479400f9e00cc0,0xe080198300e20db85600c8c8060cde,0xe0381b0300e20da85c00c8c201cc1e,0xe0c00c19072830a87c0130c381cc1e,0xe00606e1c428800f85eccac071c000,0xe098198300e20da05600c8c8180cde,0x98618060f00a0de05063033187b300,0xe0c0181b05221181d0660c430c50f8,0xe30030c018e01c3c0c64778a8010f8,0xe30030181e2050318f054638e010f8,0x98078220c608e18c468c0a00f180f8,0xe00e06c3c028800d876d4b80719020,0x98078620c608e18a468c0a007180f8,0x980d8180f00a25e0512060d6149b81,0x98298600c0c89d81c46c0a431c00f8,0x98198300e0ca41c1d200c1cc07f0c0,0xe0180b8300e90c1e4f9800f9e00cc0,0x980780a0f00a81e2540032331c10f8,0xec0000d860e6000d8f05478a819c20,0xe0602e0003e40f06067330c1e7b300,0x980780a0f00a21e0518030f6141ec0,0x9839860044c0cd81c46d0a0196001e,0xe0c018c30622618350c60e002315a9,0xe0c018c30622618350c41e002315a9,0xec0002e060e04cf03c1500c381cc1e,0xe0c018c306226182d0c60e002315a9,0xe0180b8310e80c1e479400f9e00cc0,0xe18019830c20cd8641ec0c31863300,0xe0600e1983340007987c3301863fc0,0xe00602e3442e0007c1e506cb81cc00,0xe060186310223181d0670b08060cde,0xe018189b00e20da85c00c8c207fc00,0xe0180b8110e80c3e479400f9e00cc0,0xe0602e0043e00e8606733001e7b300,0xe0602e0043e40f0606733001e7b300,0xe0600e19432433019e1f0001860cde,0xec000398532130c1b074330e00331e,0x98078120f00a20e2510070b6140fc0,0xe0600c61833100c63074330e060cde,0xec000cc060e01ccc0f054608819cf8,0x98078120f00a21e2518030b6140fc0,0x980780a0f00a21e2518030b6141ec0],
[0x980781a0f00a2162518030f6140ec0,0x980781a0f00a20e2118070b6140ec0,0xe0380c1b182980c67181360a01cc1e,0xe0180f01443800f00c65303266701e,0xec000360472600360c65363a60401e,0x980b8180f00a25e0510060e6149b81,0xe0e0301863260027b194c038603fc0,0xe98018180f203219e003c3c679801e,0xec000c601f21c0c63074330e000cde,0xec00031807e07031bc1500f3e67000,0xe0601863c0280c6611ec083619b300,0xe018181bc020c06186650a0396001e,0xe18030604f24c3061e130c00618cde,0xe018069b00e08ce85401f2f1964000,0xe18030194c24c3018190cc01e7bfc0,0xe0301e03c028846314c062531c01a9,0xe018189bc0288029946c0a0396401e,0xe018189bc0288009946c0a039e001e,0x81e1c00180d832861e1c0301860cde,0x8f01c00018c1b02e0d85c63a60401e,0x980b8180f04a25e0510060e6141b81,0xe0c018c30622058350c60e030315a9,0xb061060180d80e819e130c0186331e,0xe0c018c30622058350c41e030315a9,0xe0602a01832133c0006433cf800cde,0xe018181b00e241b05a00c9c067fc00,0x8c064cc01ee06c300f054638e01020,0xe0c018c30462058350c60e030315a9,0xe30013331829800f40c181e2ac4409,0xe060186313230181d0640b01980cde,0xe018189b00e241b05a00c8c067fc00,0xe0601c1b602d0007c060c0c981bfc0,0xe0601a6303230181d8030b01818cde,0xe060126303230181d8630f01800cde,0xe0181f03602c4031ca00303266701e,0xe0181c1b602c4031c266060a06701e,0xe0e0007983380027b07433cf800cc0,0xe060107b032900c1c87803ce060cc0,0xd8060660f0033c1e0783f3f6180000,0xe0601e0303243161f8030031863fc0,0xe300131b1829100dc0e181b2ec5020,0x83e0107b0ceccc667980000061b300,0x83e010794ce8cce65990000061b300,0xe600266230f3001e0663c3c618001e,0xe060127b032830a1c87803cf800cc0,0x81e048794ce4cf00199cc00061b300,0x8f80419833f30c060180f0f6183300,0x83e040794ce4cf00199cc00061b300,0xe018119b502e001e4784033e66001e,0xe0181c03182940c66380360a01cc1e,0xe380119b0c28c007e060c0c1e7b300,0xe0381c1b602e0031c266060a06701e,0xe3001181132830b87604303860331e,0xe0601c01132830b8760430c9800cde,0xe0e0107b032830c1c87803ce060cc0,0xe0e0107b032830a1c87803cf800cc0,0xe0381c1b602e0029c266060a06701e,0x1e0606783cc3cc781e0cccc0003300,0xe0061701052260239c61b9b08c5020,0xe0381c1b182980c67181060a01cc1e,0xe300506018c84c89f066060a06701e,0xe0e01c1b032830d8760400c8060cde,0xe180181b0c20cde07863030186331e,0xe0185c0018c9402e4d80363a60401e],
[0xe0881c1b062860f07c004182819cf8,0xe098119b602e001e4784033878001e,0xe0065c001508600dc366078a819c20,0xe3001383032930d86e00303860331e,0xe018119b60290019c87803c998001e,0xe0381c1b1829808e7181060a01cc1e,0xb18308c031889a83171d82101001a9,0xe0605e0043cc0c19e660c001e7b300,0xe0385c0018c980364d81363a60401e,0xc186c1850c0f03e001e33331863300,0x8c19c00180c780a83c1500c381cc1e,0xc0381c03182940c67180360a01cc1e,0x8c06436183f830098c0506fbe04000,0x80c65c0078ce0c0dc2e601828c5020,0xf00205c0c18899e054218380d281a9,0xe018119b602d0019c660c3cf81801e,0x8c19c30180c60c89b011060a06701e,0x80c65c0078cc1c0dc36601828c5020,0xb019038600de02a00787c33e60001e,0x80c65c0078cc1c0dc2e601828c5020,0x83c0501878c91c2a4f1801828010f8,0x8780e004cc000c1e0780c0c679801e,0xe0c01c3301a818f0700601822c45a9,0xe30010db062860c1c0f806088ddc20,0xe0c01c3301a818f0602601822c45a9,0x83e1c00070d83286187c3001863fc0,0xe0061cc3062850c1f00036088ddc20,0x1e0660783cc3cc781e0cccc0003300,0x80c65c0078cc1c0bc36601828c5020,0x8c184d811f38c02630140038600cde,0x80c65c0051ce0c0dc36601828c5020,0x80f05c00550e600dc3660030e19c20,0x80f05c00544e600f43c60060a31409,0xe30010db062850c1c0f806088ddc20,0x83187019473e000e0c05003267fc00,0x80d85c00570f8031ca60c03260401e,0x80c65c0051cf803c4a8031828010f8,0x80c65c0051ce0c0dc2e601828c5020,0x8780607bf0330c1806033331863300,0x831851805f0ec0a1f064c008000cde,0xe0181c1b04e80cc67001c60a07fc00,0xe180386203f031e018633336183300,0x83e07019bc38c0e0019000c1860cde,0xe0601619432830e1d8700301863fc0,0x81e05818fc0ccc1e07e0c0c1e78000,0x80f870191f3830383014033e60001e,0xb031270006ca0e41e0054f80819c20,0xe0601e03032c3061f8030031863fc0,0x9039890110ca4d31c79004cd88001e,0xc260161b00ec0c7858030c0186331e,0xc0e01c1b00e90cd8680300c980331e,0x93c03039e1e61f00030181830ffc00,0xcf00c03e060180300f07867ce001f8,0xc4c00c3807c87cf3ccf801830c6000,0xbc0102318c06a0b831141068a41789,0x918588010948a996780111258e400d,0xbc01038183023ca61074033e01b300,0xbc01026184c0cca1941403cb90001e,0xbc0102398c02b03a31140078640ec0,0xbc0002398d02b0b831140078640ec0,0xbc0002398d06b0ba31140038640ec0,0xb80302318c06a0b831141068c41789,0xb80302318c06a0b831141068a41b89,0xb0610e018c183286181c030185b2c6],
[0xb0610e018c183286083c0301a53685,0xb0610e018c083686083c0301a53685,0xb0610e018c083686183c0111853685,0xb0610e018c083686083c0311a53285,0xb0610e018c583282981c030185328d,0xbc0102618cc0cca9b01402cb90001e,0xb0610e098c081686183c030185328d,0xbc0103198606503c141402386210f8,0xb0610e018c083686183c02318532c4,0xb0610e018c583282981c022185328d,0xbc0002e184c60c31941402cb80401e,0xb0610e018c581686181c022185328d,0xb807078103cc306650070b3001b300,0xbc00039993033087b0103706603300,0xb0610e018c083686107c031185b284,0x930181211609612a708214a73088a6,0xb0310e0186181683141c0110d361a9,0xb0310e0186181683141c0110d345a9,0xb0610e018c583284905c030185b286,0x930181211609652af0a204a71008a5,0x9319818112c91d29f2828434701200,0x930180291609612a708204b7100ce4,0x4630543a21e3e20063060e00039df8,0x4cc030f807c7e33c30180070e39c00,0xb0070e0181d8628a141c00331c1cf8,0xb0070e0181d8628a141c00331a0cf8,0xbc21031987063087b010360a667000,0xb0070e0181d8528a141c00331c1cf8,0xb0610e098c181686105c030185328d,0x930381211609652a70a204a71008a5,0xbc00038193063087b010370661b300,0x930381211449612a708214a71008ad,0x930381210649612a708214a71088a5,0x930381211649652a708204a71008a5,0xb807078103c5314650070b3001b300,0xb0070e2180d8528c141c00331c1cf8,0xb0190e8183184281941c00c071f0de,0xb0290e0186180e81941c0180f1d0f8,0xb18108c1b0181a8304311a00d2e1a9,0xb0290e0186180e81949c018073e0f8,0xb0610e018c1832861078211185b684,0xb1810819b018528c04103a431a0cf8,0xa0290e0186180e83941c418071d0f8,0x5806e6243100e180440d8b407180f8,0xbc00036188c28ca9b01502cb80401e,0xb0610e01885832861058230185b2c6,0xb301118160d03d07c61400c999b300,0xb0610e018c5832849058230185b286,0xb0610e010c5832869058330185b284,0x78066260c30a318050070b0801bfc0,0xbc0803c188c28ca1b014038a8010f8,0xb1810839b018528c04103a031a0cf8,0xb0190e018318c291981830c611b3c0,0xb0070e0181d8528618188036141ec0,0xa881058103cc316660033f0061b300,0xb0070e2180d8529418188036141ee0,0xb809070106cc614c60063e006c5026,0xb0610e018c583281981c030185328e,0xbc1103a182c21ca1b014034d000ee0,0x5818847c20cc0089d0650e0207fc00,0x81e13800330acfe00660c0f001b300,0x818f3800360a8fe0046143801010f8,0x80b9380030cab3e00581323210401e,0xb0611c010cd13107f00300f999b300],
[0xb0230e018c183285103c030185b684,0xb0430e018c183285083c0301a532c4,0xb0190b01830a0e899c15080381cc1e,0xb1810819b108b29201703886140fc0,0xb1810839b008328a01703886141ec0,0xb1800839b108a29801703886141ee0,0xb1800839b108a29a01703886140ee0,0xb1030831b008a29801d05886149b81,0xb0830831b008a29801b06886341b81,0xb0610e018c083e86107c033187b300,0xb06106198c0c3207b80c3331863300,0xb0310b01860a1a831036098c0315a9,0xb007086180cb42b01210c93187fc00,0xb0070e2180c8d28a141c02331c00f8,0xb0180b81930a0ea196130809800cde,0xb0290b01860a0e819c144803019cf8,0xb00708e180cb42b01210c83187fc00,0xb0190b81830b0281981308c6018cde,0xb0c10839980a528c10903e006c50f8,0xb0190381830b0e8198130cc6000cde,0x41b9416440f8406021f2cd00704c00,0xb007086188d942d00190c133f7c000,0x823930181b1e33078c05063a604000,0xb00708e188d942d00190c033f7c000,0x8077380036045f8c046c4a00719020,0x805f380030c47f8185850a03964000,0xb0070861a4d942c80190c03c07fc00,0x805f380034cc3f81838d0a01964000,0x805f380034c47f81858d0a01964000,0xb00b08c1899b02d002318063df0409,0x811f38000f0f3386180302361180c0,0x930581211608692a70820497110465,0x930581211608692a7080151711042d,0x930581211608692a70801497110465,0x930581211248692a70820587110465,0x930581211248692a70801587110465,0x41788b84c0020cb9d664c8c800001e,0xb0070861a0da42b00190c90c07f0c0,0xb00b0e018398c294103c0066149b81,0x41b9017cc0304d86458d0a0071c000,0xb0c10861b81a02c00390c50261cc1e,0xb0070b01a0da02c20c1440330c50f8,0xb0c10861b80a42c00390c50061cc1e,0xb0190381a31a02c00e1304c8600cde,0xb0190e018718c298181c00c47830de,0xb0070e0182d8a294109c0036160ec6,0xb00d0e018398a294103c0066149b41,0xb0390b01a31a02c00c1500c261cc1e,0x930381811309350e722204a5980885,0x930381810349310e720234a5988084,0xa0390b01a31a02c80c1500c061cc1e,0xb00708e188da82d80191c031ff8000,0x930381811349350e720204a5980885,0xb0070e0103d8a296181c4036140fc0,0xb00708e188cac2d00390c031ff8000,0xb00708e188dac2d80190c031ff8000,0xa02708618cda82d80190c031ff8000,0xb00708e1a0da42a80190c83c07fc00,0xb0190b81a31b02a0061308c0618cde,0xb0070e2182d8a296181c4036140fc0,0xb00608e104da82e80191c231f7c000,0xb007096180ca82a80591c033f7c000,0xa06716034c283061d87300f1863300,0xb0300f01a6181ac00c160110c315a9],
[0xb0c00c61b8180ec00390c50261cc1e,0x9219860148c84d71d990090008701e,0x81e0e0040f0c018641ef0c31860cc0,0xb0c00c19b81852c0007034430c50f8,0xb0060f01a1d862c20c1600330c50f8,0xb0510e018c181a83111c0110c71789,0xb0180781a3090ec00e1304c0600cde,0xb0410e0186181a82941c0180d2e1a9,0xb0410e0186181a82941c0180b361a9,0xb0410e0183180e89941500c271f01e,0x83c180c161c81c4fcf180180039c00,0xb0410e0186181683141c0110d361a9,0xb0180f81b3190ee0061300c0600cde,0xb0410e0183084e81961c01c079b01e,0xb0220f01a6181ac00c160180c315a9,0x931181810389150b72028464dc0449,0xb0410e0181d8628a141c00331a0cf8,0xb0410e0105180e83941c418071e0f8,0xb0410e0184581683141c0180d361a9,0xa0661e034c303061d80330f1863300,0xb0410c2180d8628a141c00331a0cf8,0x9311818003c90d0bf28284347e0000,0xb0410e2180d8528c141c00331c1cf8,0xa0220f01a6181ac08c160180c315a9,0x8706618303e83ca0700300c999b300,0xb0430e0186181a83141c0180b361a9,0xb0430e0186181a8314141180b361a9,0x9319818101c92d09f30244347a2000,0xa0380f01a3180ec80c1500c061cc1e,0xb0610e0183180e81961c01c079b01e,0xa0430e0186181a82941c0180d2e1a9,0xa0430e0186181a82941c0180b361a9,0xb0470e018c183286107c030187b3c0,0xa0490e0180d8628a141440329c0cf8,0xb1010b0183180e899c15080381cc1e,0xb0510e018c181a83113c0280c69781,0xb0510e018c180e81919c0280679fc0,0xb0510e018c181a82911c0280a71b41,0xa0430e0184581a82941c0180d361a9,0xa0490e0105180e83941c418071e0f8,0xb0510e018c181683111c0290c71b41,0xb180098073083e86167f003001b300,0xb1310b0186181a829016098c0315a9,0x9261801963093147c670040e01b300,0xb0510e018c581683111c0280c71b89,0x63061c61132830b876043008003fc0,0xb0590e018c180e8191144280e58fc0,0x8171880031c91c93eb0a08001001f8,0xb0190e018c180e81919c4280659fc0,0x90f18c0111c89d43d71403880001f8,0x81708a0031c81c93eb0a08001001f8,0xc2187084343800861c063631e670c0,0xc20c70442a38008312270708c41789,0xb26116010cd03d07d8130c31863300,0xb10708e180d942b01010c83387fc00,0xc20670040d380091930c4c447c00f8,0xc218700424f8008e046c060589c01e,0xc260700423380098118c3c3606168c,0xb1c100e198184e819010cd0181cc1e,0xc260700c21780098118c2c2606328d,0xc250700420f8209800ec0446858ee0,0x409f416464388009b394c238780000,0xc250702401f82098106c0c06858ee0,0xa1a1086198180e899011ce0181cc1e],
[0xa1390b0183180e89901508cc01cc1e,0x98190b04243030b01a15c80061cc1e,0x98c1082ca031808310d668030c45a9,0xc20670442a38008196054948059ee0,0xc20c70442a38008312270b08071789,0x9819081c94303089b210f60c667000,0xc20670442a38008192870948059ee0,0x9861081c1330c0a1b81730c1e03300,0x9981005c4c3301182610bc0163ade0,0x9981005c4c33011826107c0163ade0,0x9981005c4c3301182610cc01662f06,0x980708a4a0300d305091883c0c50f8,0x98190a84a0303109d21608c067fc00,0x98c108a480f1108c30178033619c20,0x9861021ca030c12658103f01800cde,0x98190a84a03070b01c16c80261cc1e,0x98190284a03070b01c16c90061cc1e,0x98190a84a02070b01a16c80061cc1e,0x98c1089ca02140819276380186701e,0xb18110190f08cc99d87000c79e001e,0x88e1081ca030c0a19077380980331e,0x9861021c8331c081b01334c9e03300,0x83c1103d060782c3cc180183039df8,0x86c1043d060d8233d000787c0c61f8,0x98190a8480f070b01c16c80261cc1e,0x81e1081d0307c361a613c001860cde,0x986106044330c106299c0307818cde,0x98c1043c4631814c23107e00039df8,0x9831013c7030615038107380f381f8,0x8c6142044338c0419064373980331e,0x8f0140c401de60c380e0760c0ffc00,0x83e1600480d3c099a19cc00061b31e,0x2166847fc00100598e68f4f8003300,0x80f9380420d0f2478808f4fe000cc0,0xa18101c7c0001c7c1f0c7c70001df8,0x81e148050327c101b873c001860cde,0x83e1206440d3c319a01cc00061b31e,0x83e12064c013c319a00cc03061b31e,0x1f8107c7c0031c1c07007070001df8,0x83193006180e33c00b81360a01cc1e,0xf0000fc007de03c00f078070e39c00,0xb18110194c10f298407c00c679801e,0x43180f199807b0ae3071300200401e,0x8319300404ce330e3066060a01cc1e,0x98078181f03c007801833331e7b300,0x83191086180e33c00b80360a01cc1e,0x83071026180e0fc008e186088c50f8,0x40d8c31860c6308e0de5f60a004000,0x73000f6018d8320e3c15003260401e,0x70c0037860d8320e0c6536cb804000,0x73000d9813d8c238307430c9803300,0x807912066009f3182980333e60001e,0x8f0140c019e61c300ce6778f0001f8,0x8f01c00019c61c3c0ce6778f0001f8,0xb18118010f08cd987800c0379e001e,0xb18118010f10f09e600cc03679801e,0xb18108398e18e29c181c0000e39df8,0x5818987c0cf001e078030301e7b300,0x606661e3c03c00601803c3c679801e,0x80f930066008f3182984333e60001e,0xbc0102386e06e0bc30f47008001df8,0x9e0180383e33001c070c7c70001df8,0x80f930065008f3183184333e60001e,0x7878199f03c007981e30301863300],
[0x80f930045008f3383180333e60001e,0x8781203e0e0f026060038380e39df8,0x818e19c0fe0fe1e3f8e00000001df8,0xf80603d0e23018000038380e39df8,0x9f01003a1e381c000f07867ce001f8,0x9f01003e18181c0c0f07867ce001f8,0x8e0700e608cc338005850a03f7c000,0x8e31011e060c0f8004644a02fd9020,0x91d1888103ca1d0bda108e0003de00,0x83e1c0004f1832879e1c3001860cc0,0xa861101e03020e60600cc8f619b300,0xc04eb80330031d83870d8b801001f8,0xc0865c8484260021a662c0c59e001e,0xc01e56048c230c8679803336183300,0x6e01181a0700bc519a6d0a01964000,0xc530430441e3828c50f60800039df8,0x609921e220d283880808fec2098c00,0x60b9216220d20f88080ac4fa104c00,0x6057209a301303880504ba73124120,0x83e1c0184f183286167f0031878000,0x6057209a3013038404857a32944220,0x218e87c7c000006398ef8f80001df8,0x218f07c7000c006398ef8f80001df8,0x600f07c3c00f006398e38380001df8,0x2618e41f0c0101864988343e003fc0,0x2780e03f060081e0540072731c01f8,0x101e58623c2f020006633331e7b300,0x830f03c580061f0fbc1e0183039c00,0x10f0431be0380c020f054638e010f8,0x2630e03f1802018c50060e03039df8,0xa330403e01d9830c30180070effc00,0x2618859f0c01004789eb3738003300,0x21b0983fc000806394ed8b801001f8,0x21e0983fc000201b85ef0a80e78200,0x43c130380601fc3fbf1f8070e00000,0x10c64363e03070000c6536cb80401e,0x10c6701a633070003c15003266701e,0xc278161f0007c107a1f30001860cc0,0x13064b838331c000307430c9803fc0,0x4c0f423c6021e3003014038f001df8,0x580f063cc003e1e078038380001df8,0x198ee03f0e030180600f8f80001df8,0x283610d89e0981c1f000478a819c20,0x121e70627c37000006733001e7b300,0x7e6198f0fc0c661983c3c6180000,0x28c6131886c861f0608001b2ec5020,0x260e383b09f0818c180c0a031c01f8,0x238f70387e38e0e0381c0000001df8,0x209e48e390f840103192c436780000,0x260e313b09f0818c180c0a031c01f8,0x281e10f898c941c66200063a667000,0xfe433a78381c0c3f1f8070e00000,0x7e981f0300c0a1d064c8c6180000,0xcc00411a68380c0c28938032fd9020,0xcc004162683830099a1231c1f7c000,0xcc00416254387001b41230c3f7c000,0xc300405b11260d084278028a85de20,0xc300405b19241d084278028a85ce20,0xc300407b11260d084278028a85de00,0xc302407318261908c2d8028a06da01,0xc30240731826150842d8128a075a09,0xc300406b10a631084398261a066845,0xc108405b18260d08437802cb03cd00,0xc108405b18221d08437806cb01cd00],
[0xc300405b1a242d0840f8064b01cd20,0x9a000660cf373118066c303618001e,0x8c8045825339c001b180f338603300,0xd840061886f28d0c231c00729c1020,0xd81004388cf30d18249c00b6160300,0xd840069883f28d06239d0231964000,0xd908031886f18d0c2316087c0c5020,0x9816918711040d18261c0082f59220,0xcc1042224c390c40260b4c41180e1e,0xcc00430a45391041035806232c5023,0xcc00431245391040033826132c50a5,0xcc00431245391040833826130c50a5,0xcc02431245391040231826032cd0a6,0xcc4046824732c001a181fc31960c00,0xcc02431245391040235826132c5026,0x8c40426248f8b048286939c810401e,0xcc00426244f870500c7806c868401e,0xcc00426244f870100c7806cc68401e,0x8c06438243f8cc402988cb0801b300,0xc420426240f830580e6a07c860001e,0xcc00425a4d381c400d18843e020ee0,0x1a06998770003d18078cc0c6798000,0xcc0040ba4a382c402a19007c85ce20,0xcc00427a45380c400d18c43e001ec0,0xc41040b2583818442b19006c02f849,0xcc0240b2543818440d1900ec035609,0xcc0240b2543814440d1900ec235a09,0xd80006608f333019e00c33c618001e,0x4267f0002304ccd829f8c008783300,0xcc0240b2543814400d1900ed035a09,0x60c73062601070363c15003260401e,0x430fb0c218061c0f8ce6778f000000,0x60d9288200de03300181c63a60401e,0x42d9f00024c170c62c78310c00401e,0x421ff00034007cc62c7e0100667000,0x42c7f00027014cf021f8c100667000,0xd800039893f0cc46680b00f8603300,0x42a1f00023058cf021f9c0006670c0,0x42a9f02020c5e0f023783003019c20,0xc11870021c383040286f09c0663cc0,0x8618849f070c0091c862040d88401e,0xc160704241b8c04028286a88271b41,0xc130702248f0e040280a39481190f8,0xc260620083f0cd402197083981b300,0xc218630284f170802076c90c60401e,0x826690670c050141a1f7080981b300,0x86e084651c0c01e641e0003661b300,0xc138310240f830582a093ac811801e,0x8658841d0b0c41d1ca60040b90401e,0xc1c0700a4639804122898c108554ad,0xc118700258287041222e08c225f086,0xc1c270024639804122a98e008550ad,0xc1187002186870412a0e18d2057085,0xc118700a582870412a0e085205708d,0xc218601834d0bd503a11c231964000,0x821e86850b040d51ba71c201964000,0xc11a7002582870412a2e18c2057085,0xc2e06060a3e2f121b07300c8060cc0,0xc218601838e23d283c18c132067000,0xc2e0606023f0f121b07b00c8060cc0,0x501f96010c300c782193cc31860cc0,0xc2e0606023d1f121b07b00c8000cc0,0x8660841fc00130599e08fcc001b300,0x898611e63c183e86061c0031860cc0],
[0x8730233d78087e0fc0060070ec6000,0xc10c300a1c311840a50f0c51041b89,0x8f0000ff86061cc38ce6760c0c6000,0x8998119d3c043f07a01c030061b300,0xc070700211b16040a4cc6d841005a9,0x8760207e0f160da1ce00c0c9800cc0,0x84d82c1e63118d29c398060a00401e,0xc070700a11b1604024cc6d841005a9,0x8598099e3c103d87f803000061b300,0x8718039e6c103d27e8030038603300,0x8598099e3c103d87e0030c0061b300,0xc600e0243000e078146b42b10380e0,0x8598299a7c143d07d813000061b300,0xcc00c08060c780a63c14c10381bcc0,0xc600e0143000d048950b20d0858604,0xc604e0043000d478154f02c0a6028d,0x52c1906120b209062a1900ac02f04d,0x52c190c12132110c2878318c0a6c26,0x52c1906120b209062a1900bc2670c6,0x52c1906120b209062a1910ac02f08d,0x52c1906120b20904a23900cc05f086,0x52519031203221032a19005c275a09,0x52c19061207209062a19005c05708d,0x52c1906120b209060a3900bc066486,0x52c1906120b209060a3900bc267086,0x52519031207221032a19005c075a09,0xc604e0043000d47915474a90848225,0x5207918023320116289c0300658fc0,0x19986198c3cfc1806000000061b300,0x5243906120b209062a1910ac06f085,0x5243906120b20d062a1910ac06f084,0x5243906920b209062a1900ac06f085,0xd8008c8403c9803e4c01c6c9e00cc0,0xd8008c4405c98035cc00b27a624220,0xd8008c44054980174c21666ac44209,0xd8008c44054980334c20e66ac44209,0x521593112032012820b8150386708d,0xd8088c4404c98035cc00b63ae05220,0xd8088c4404c98035cc00b27a624220,0xd8008e044188c49ac5106086d70209,0xd8208c0403898033482160dac44601,0xd0309c0480d18131c3604638ec5020,0xd8208c4402c98035c881b63ae05020,0xd8208c0c030980364c21c2ab81408d,0xd8088b0420c8608dc31038430ddc20,0xd8208c2402c98033cc0172ba644220,0xd8108e0440c8c00bc61030c2f59200,0xd8288c4402c98035cc01b63ae05020,0xd8288c4402c98035cc01f27a624000,0x5219930124324130215835018570ce,0x52199301243241300178211185f086,0x52199301243045302158211125f086,0xc70083c107e81ecc4c018070e39c00,0x5219930124324021a1582511a67484,0x521193012432413020d88510a35631,0x521193012432413020788540e1de38,0x5219930124300d3021982511a57484,0x5231930120f21130231844330a6c26,0x521593012432493021982511a67405,0x501993012432413020788540e1de18,0x501393012432413020d88510a35631,0x5431861948348062428a31b31c1026,0x521393012430453020d88500a35a31,0x50a7926120324116247805c870401e],
[0xc0c0700c26300c702289ac208cd822,0xc0c0701424b8047022898e008cd833,0x8c0709860304ccc1a798c40e078000,0xc620610423304c461808fc361e0c00,0xc0c2701426b0107023294e202c5026,0x606726624013311e600c33c618001e,0xc302702412b080c10b2385471014a5,0xc18670040f3800662663ccc618001e,0xc058720430f8404624683cc408431e,0xc0e0701c23f800582988cb3801b300,0x5b80d633427011621f03100704c00,0xc1301b05018d823c5021898c0315a9,0xc1301b0500cd823c5081898c0190e6,0xc1301b05018d8228d001898c0315a9,0xc1c0181d060c0e23d0060c406c50f8,0xc50003e500c2f3980984f8f8000cc0,0xc260360403db007986730c31863300,0xc110183d090c0fe201630286758300,0xc118181d0c0c0fe001e14286759200,0xc11218350c0417e001c31286d70201,0xc118138510ccc23e5000ccc6000cde,0x8c070b0603054c71ab8ec80200401e,0x8c6108663004f099b99c300618001e,0xb0190819941c4ec80188c60067fc00,0x89070b0423054c71ab8ec80200401e,0x8a19041c4c013cc78e7b3408003300,0x8c51083e2218c298181c0080e79fc0,0x8931003c38046c4dac6c78400c5020,0xb309011985190e11b01201871a00f8,0x8867086430c4f01fb98cf036180000,0xf8000f8083c70d1e279c0001860cc0,0x4c19c180608630a63617001801b2c6,0x4c19c180608630a6361700182132c6,0x4c19c180600630a63617003801968c,0x4b80f6327243d302c18010061c0c0,0x4c19c18060c630a63617000801968c,0x4c19c18040c630a6361700082132c6,0x4c19c18040c630a63617000821168c,0x4c19c180204630a63617001801328d,0x4c61c6000158c298183c005185328d,0x4c07c060140a0e819190c50a07fc00,0x40d93c0400c630c78d85c60a01c0c0,0x40671e0501030e63850332b6141300,0x4c07c30021180e81989608430c50f8,0x4cc1c018211912b0107038430c50f8,0x418d18c5004a83e004c062531c01a9,0x4c19c18020d83286067308379f8000,0x406b1e0d00031a63052362e6140201,0x41a718e5000a83e00260323196401e,0x4c07c06028084e918392cc03f7c000,0x31e319950fe00278184c30e003300,0x41a718e5000ac3e80460323196001e,0xde3c1863e630298d85c60a004000,0x460760c4080f00e2540143807190f8,0x4c99c38020d832c6061b0438000cde,0x3c630781be1b089bc1500c3804000,0x4c07c0602c088e898591ca01ff8000,0x4c19c18020c83e86067308379f8000,0x40671e0503030e61860172b2941200,0x44276064080f01e05600c3c079801e,0x404f1c2502030e61860332b6160300,0x4199780408030c2e15853a3210401e,0x4199780408014c66078c3a3210001e,0x41471865040c0f89980c0a0396401e],
[0x4199780408014c6607853a3210001e,0x366f01863c6c0b83194c00801b300,0x4ca1c0e060cb82b01190c10201cc1e,0x4d89c0a040ca82e0071182407180f8,0x4e81c38003de02c1860330c981b300,0x58318220a03060319c078f806010e6,0x4d07c198431b02e00613003187b300,0x18c780791423800e1186fec2604000,0x4199c18140c23ce01e1b30c001b300,0x478160c4090364e2542143905008a5,0x470960a4080365e0542183905208a6,0x5860a18c108c1182c14c0886549225,0xe084380a06126341048589483260ad,0xe080384206d21f4006047939182d20,0xe08038120d92c74001871ac8460213,0xe084380a0c12c34301070ac8260b51,0xe08038320b12cb4108070a88848713,0xe08438220b12c34108070aa8848783,0xe08838420ad24f4204053a79104300,0x5183980905130b8105058a431244ad]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_0 : List (ℕ × List ℕ × List ℕ) := [
(0x10781c0cfc3981800c0c1860cde,[0x1205a8412a1e6,0xe8480a60b942,0x17892a6a16c,0x224816f43547,0x12a58022321e5,0x121129ab395e8,0x12a100e85982f,0x1674bcc510d41,0xe0520c50b922,0x93a8c512d01,0xe85002233125],[0x1ee20c4d62d41025073170880145,0x1ee6b1631040a4a0e62932300415,0xad5a547204027b0ce1a22bc0515,0x1ee3a9ab60c4521901026e580534,0x1ee41cc520c4d584096287ec0711,0x1ee6858b5250731483100dc80730,0x1cf4a8831316d284063a2ec81051,0x1cf4248b53587304031170ac1150,0x1ee6b16520c4a4840839b2741411,0x10e61de31040d494cb22aa341415,0x1cf52ccd614894040311f06c1510,0x1ee6b16a48c48398a10132881514,0x1ee6b02b525073148310329828c0,0x1cf6ad873250100c4522ab483403,0x12a3148d430e102de313b1c44144,0x12863dc100c4a694c722e5f44415,0x1cf41ccd6148102d431272044504,0xc55bdc968c41028e4431c884505,0x1ee6b16a49cc520c410232a8450c,0x12d2ad4470c4833ce1032f4c4514,0x1ca6b16520c4f404073271304710,0x16c539e101cc940c452371f85403,0x1ee6b16a49483120e101b2b45504]),
(0x101e17003f0e601f0f300618cc0,[0xa6500e86116e,0xe8580a64914f,0xa2adcc3b4c8,0x1604292f2b4e6,0xc5400645b8ea,0xe82814b23cc3,0xa7419eb23143,0xc53816a1b104,0xe05a0a64914f,0xc538d4c23968,0x5519077116c,0x732083524ab,0xe828d6f22546,0xa0398645b90a],[0x149290c21b16d4040773d780005d,0x1ee399a42b1631040a4a2de8014d,0x1ee605aa5a50731483100f0c01cc,0x1ee399a22b16100c8a4a2de40245,0x1ee6b16a4a0e62840418b2340251,0x149290c01b16d4044773d7c00255,0xc53bc4d7040c58c8a4a2de40415,0x1ee6b16a49d053040410f2340451,0x832a8064b50c5844773d7c00455,0x18b6bc8670403125474172300505,0x62224cd428e10156c7ba5280545,0x1ee428e66948312d81024d7005c4,0x1ee6b16a4a0e62840418b2440851,0x103480853314d5844773f1140855,0x1cf59cc5231a31212102b03c0874,0x1ee6b16a4a0e62840418b24c0a51,0xc53b1e868c4b2040e4aa9fc0c11,0x1ee6b16a48408398a418b2500c15,0xcf621a770c4522d41025ab80c34,0x1ee6b16a4a0e62840418b2700c51,0x16c6b94941cc52040313eab00e30,0x1ee6b16a4a0e62840418b2781051,0x1ee6b16a4a0e62906100b27c1054,0x1ee6b16a4a0e6290620832801055,0x1ee6b16a4a0e3118a101328c1244,0x1ee6b16a4a0e1018a418b2901245,0x1ee6b16a4a0e62840418b2941251,0x10e11d6a794c3225a1032a241254,0x1896bd4b70c48398a101328c1414,0x1896bd4b70408398a418b2901415,0x1896bd4b718a83840418b2941451,0xef1214b70c85325a1032a241454,0x1ee6b16a49483120e101b29c1504,0x1475b88d78c410310532613c1505,0x1ee51ca4335831216102584c1544,0xe4724a65316d4040313d8d01650,0xc53b1e868c4b2040e4aa9f41c11,0x10d799875840e48c4522aa0c1e10,0xc53bc8d70c4c5840a4a2de8201d,0x2b63d4d71cc941483100f0c203c,0x1ee6b0c458c41025474172302205,0x12820da61040a3956c7ba5282215,0x14d43cc770c4522d81024d702234,0x12871dac59481019e312b0e82834,0x10a32c8f68c4c2840e3a5cd02a11,0x1ee6b16a0a507314831032b02a30,0x1896bd4b70c45220e101b29c3204,0x1cf5a9a4384031310532613c3205,0xe653c8570c4d6216102584c3214,0x1cf6aca461cc94040312ab483700,0x1ae419e76040950c4522ee583a10,0x1896bd4b718a83840418b2444051,0x64a0a41b56c5044773f1144055,0xe45b8a678c4c6a12102b03c40d4,0xeb7258d40405219e312b0e841c4,0x18d3990f2ac831040e4aa9fc4241,0x1896bd4b720e1018a418b2504245,0x1896bd4b718a83840418b2704251,0x10e618ed7948312d41025ab842c4,0x1896bd4b718a83840418b24c4451,0x16d321e4530a31040e3a5cd04541,0x1816bd4b71cc9414831032b045c0,0x1c86ad2a614873040313eab046c0,0xcf434ec70c455a48102ada84814,0x10469c69284067284c5bdef04815,0x1ae41987795631248102ada84844,0xe56a123219c10284c5bdef04845,0xc53b10f68c4b2040e4aa5544a11,0x18d3990f2ac831040e4aa9f84a41,0xc53b1e868c4b2040e4aa9f84c11,0x18d399e82ac831040e4aa5544c41,0x1ed419875840e48c4522a4f44e10,0xcb43cec6b92100c4522a4f44e40,0x18d3990f2ac831040e4aa9f45241,0xcc434ef7254100c4522ee585540,0xcb7a0ec6b92100c4522aa0c5640,0x16a4b4ce614831040f41da245a01,0x1ac4adc650c452040f41da245c01,0x1cf5a9ac498a8388241832d45e00]),
(0x11e0700ccc01e0780c0c679801e,[0x1496002241567,0x20609496996f,0x17898b329a5,0xb0b1497a04d,0xb6b041429e7,0x14896c2bd46,0x1604b1070b542,0x12a1016c2a026],[0xcf70c4522ce84840c6ab06c0351,0x1ee6b16a48c41020e62932400505,0x1cf331a52212b3840312b06c0750,0x1ee3840d60c4522d49419e3c2330,0x12851cc102dee60c45235ba82350,0xee7a50d6148312d41019e3c23c0,0x1ee6ad4941cc520c410332543003,0x1ae784094148730c4b5332546c00]),
(0x1c18070d80e819e1c030186331e,[0xe8300226a4ac,0xe8080a64b44f,0x7120a67b429,0xe1121464b0af,0xe02a022624cd,0xa7321426bc2c,0x204092f2ace6,0x414012f2ace6,0x41780e85992a,0xa6380226a90c,0x107080a67b049,0x22401e932ce5,0xa6600e8709aa,0x5419ac0b8e2],[0x1ee6b16a4a0e6290620832580055,0x1ee6b16a48408398a418b25c0215,0x14b621ae49cc52040313ea440233,0x1ee6b16a4a0e6290620832600255,0x1ee525073148d60c4102f0e80613,0x4c214ed7040f1ad064aa9880615,0x1ee6b16a4a0e1018a418b2680845,0x1ee6b16a48408398a418b2840a15,0x1cf431473040520c4d4adf740a31,0xcc191622b4ee4a1e102a4380a54,0x18e49d6a699e3114810219800a70,0x1ee6b16a4a0e3118a10132a01144,0x1ee6b16152507314831032a411c0,0xa77098d204064ad0f1aa9882215,0x12833dc75148100c4d62f0e82231,0x18b6a90f7148730c41025ba82603,0x1285198f70c47584042b65c82611,0x1487316f6948100c47325ba82630,0x1aa7ad8e4840520c473231f82a30,0x18b4bdca6a0e4198a100b2684054,0x18a339e74040d48c4522df744213,0x18b4bdca68404198a838b2844215,0xeb6b1ca499e1014831219804243,0x8b299821b4e1021ee4aa4384245,0x16c4b54e7840730c452231f84603,0x1cd4a9683bc83114c1032bc44844,0x1ee6b16a49cc520c410232c448c0,0x1ee519ac59483104074272744a01,0x1ee52d8940c41014c7235a784a05,0xcd5bdcc51487404031272744a10,0x1ac4112e38c4b5040533e80c4a11,0x16c43dc950c47214c1035a784a14,0x1ee6b16a4a0e520c4101b2c84a40,0x1cd4a9683bc83114c1032bb84a44]),
(0x123062008708e339e00306e3cc0,[0x227a9ac22c03,0x1cf1904128149,0x41728eb23003,0x64539e12a440,0x16061d423382d,0x2203d6c229a3,0x207a9a21ad84,0x1a03b12813cc1],[0x16e31d256110f68c4102ad502620,0x1cd7a0c9214ec58c4102a8a84a10,0x8d329ec4b8a740c4102d3bc5500]),
(0x1603c38006d8c53063e308c5020,[0x2261dc330168,0x4162d06700e3,0x100118a463c27,0x4160d00594ee,0xec32d0268c20,0x18b10cc773420,0x4c0ad06700e3,0x413ad0c038c3],[0x1ee6b16a4a083104073172180a81]),
(0x162642c013d81d067cbc8000cc0,[0x8333167038a8,0xa622d0c03467,0x107190a610181,0x6459c0e28986],[]),
(0x16604c0c3301e01e3c3c6180cc0,[0x142484e86818f,0x4a4b1ed40027,0x12a60968080ed],[]),
(0x16c0487060c31c266060a06701e,[0x8c4a96303505,0x64525ac42ca0,0x835150c7812d,0x645352c7aca0,0x1841a5a54014b,0x64515097818d],[]),
(0x1206624088ca1a671c8059e001e,[0x4179cc953808,0x2253dc642407,0xa0499a30b082,0xf2a0c26282d,0x413bdc94180a,0x41498ee7a805,0x413254e29c0f,0x1e02a12161c4d,0x413a92e79808,0x4151cce4240f],[0x863cee6916a494c310688c0095,0x4853ccd7156938c810318784134,0x1ee6b16a4a0e628c410132c04a20,0x1ee635673214928c410132c05140])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_0 : OK 15 L16.flatten (d15_2_0.map (fun x => x.1)) := bat_ok (by decide) d15_2_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_1 : List (ℕ × List ℕ × List ℕ) := [
(0x160649c003ca1c87803cf800cc0,[0xc52296c3b460,0x8a19d86100a1,0xa6230ea5b460,0xa63a9636b08f,0x20388644b94f,0xa31c83688af,0x14021c222bc66,0x18732883784ad,0x642b0ea700cb],[0x1ee6b16a4a0e62906100b2b80154]),
(0x1461dc003301e0663c3c618001e,[0x1883a9c258029,0x41621aa70127,0x14911dac02c28],[]),
(0x160e4e001b031cc01363a60401e,[0x1841a5c550168,0x6462d4870125,0x646154059d2e,0x18b215090346e,0x644b00b438aa,0x835a5cc028a8],[]),
(0xb03f8001e00fb018078f039c00,[0x8b5146230027,0x43095ab2014e,0x437052823405],[]),
(0x1260600c8b09625fc31058e40c0,[0x414bd0d1b006,0x413a58d03d06,0x2f1012468ccc,0x9119071b824,0x17892661c8d,0x9118643b9e1,0x2269de041989,0x4103d0d22583],[0x1042a8ed6196f70c410262d84520,0x1cd79ca82198b50c410268b04a20,0x144418eb2b1cd78c41025c805103]),
(0x1230e2008588ab2de00812b3a01,[0xa34882e4280f,0x80728eb1b022,0x602882a491cf,0xb09d446b1c6,0xa34804f72901,0x14b9a61ace5,0xa31254e78408],[0xc1410a91896e7b4ec02aa6001c2,0x20418e92916e7b5821aaa3c01c4,0x1ee6b0e6095681888a025e8008c2,0x2068d6a21528399e263a28c100d,0x1ee6b16a4a0e6290620832dc1105,0x1ee6b16a484e818886015fb4204a,0x1cf5116c3b4c50804940e38c210d,0x1cd79d8b50ca6080484929742142,0x1ae7994b49441180883b19982149,0x1807a86808886395ab4b9f28500c,0x180590a91890e7b4e60aaa705101]),
(0x1232620084c83b27e008189af00,[0x89180226bdc7,0x224946e4280f,0x4728eb0b062,0x16038d84729a6,0x60239a70a562,0x222bdc80112a],[0xc1410a9189cb628077b6a6001c1,0xa06856a10d28399847ba284100d,0x606856a424e6291827bb2dc1105,0x1cd79d8b50cc5409210129782130,0x14962cae7a1a4388c100ec7c2230,0x1495b1af70d07314410129a82430,0x1cf291a81a58b3984102acc42610,0x1a07a468104863954b639f2c5009,0x6d2a9ec4b8874184102d3cc5500]),
(0x1780408cc606a170c4a007190f8,[0x1201acae128e1,0xb48d8173447,0xa4b0a4099c2,0x1804a82271964,0x415818a69923,0x14c480222196e,0x1404b0222196e,0x160609c968d41],[0x1ee69cc520c414a80c5a2d840115,0x14d48d6461dee120a101adfc0117,0x1ee6b16a4a0e6290620832d80155,0x430aca8018874b9ec6a9fb80231,0x1ee69cc520c414a80c5a2d740311,0x1ee69cc520c414a80c5a2d7c0315,0x622a989591ee31da1020b100507,0x463d2152c67439a628ac0c0545,0xab7994e2358941c23102f780a28,0x6c7216d13cea314810269981c40,0x16a6a50733d8520c4103affc1c80,0x645b5024a8a63bdc10315802154,0x1ac1aca87b92a308e101279c2314,0xab79d4e235814a0c310227c2544,0x645a4ce115e83b58102abf82680,0x1ac3ac687b92a208a101a7c82704,0x1ee6b16a4a0e62906100b2e82c80,0x1ee6b16a4a0e62906100b2ec3880,0x1ee6b16a4a0e62906100b2f03c00,0x436152152c87720067b6b444031,0x10711965611ee1a9a1026e2c4107,0x1ee6b16a4a0e6290620832f44115,0x1ee6b16a4a0e6290620832f84145,0x1ee111a329d6c42541019dd44154,0x646ad0273ca63a9210314d04314]),
(0x1232620084c8bb27e408109ae20,[0x1c848c22380a6,0x125121c379820,0x224940e4286f,0x128180a23bc2d,0x10e194e911801,0x12040de269426,0x227148a1bc09],[]),
(0x178040b0c0c2994650a0396401e,[0x220212e31d4f,0x41039e7520a9,0x640352b7b0a6,0x8302ccc2b549,0x92ac2e1a8e4,0x830354c7acc5,0xe5250159c4c,0x41020a7539e6,0x1602a5a33b08e],[0x26189c0234ef2a92c5a2d700115,0x2522c6703122521c67b6b140225,0x1ee69cc520c410316a4a2d700305,0x1ee6b16a4a0e6094831032e00aa0,0x1ee6b16941cc520c4102afec14c0,0x1ee6b16a4a0e628c410132e418c0,0xab399c44358f4840312afec3880,0x43624aa01161399e8736b144015,0x436152152c87019e8736b584025,0xcb41dc14b58f50c452032e05050]),
(0x178040b0c4c61966c0a019e001e,[0x835300b33525,0x14c1816933885],[]),
(0x1232620085c89b27e004109ae20,[0x690390131447,0x64728eb0b002,0x884bced0b002,0x41539e01a485,0x83028eb0b982,0x835398b11c01,0x692b90611c01,0x412bdca49008,0x1047a58d09c02,0x22281ca79068,0x222a92f71003,0x123414e613801,0x1c8014e60a462],[0xa04044919d6e7b48662a84400c5,0xa11a16c0288e7b44649c4740885,0x1ee6b16a48ce629041022c402148]),
(0x178040b0c4c29946c0a0396401e,[0x149015830ac82,0xa9501c221c23,0x12a2b88b0b002,0x12502c4e228e3,0x83530ab03526,0x1692814473067,0x4129d4e0212f,0xac5a9a471869,0x12e028e15944c,0x1490388b09582,0x1470b9e84ac45],[0x1ee69cc520c410316a4a2e180225,0xe64a1ab609ee28c8a0058c40315,0x12a3b165119c32350103e1381444,0x1ee6b16a4a0e628c410133141c40,0x1664292f391ae604031143a82710,0x6b3394411d892840d43e1382881,0xcb41dc54b58f5040311331428c0,0x1af72d4941cc520c410331402a20,0x26189c0234ef2a92c5a2e184015,0xaa399e44396d484031331404450]),
(0x46190bc8bd96780101358e4000,[0x640ad462bc40,0xc41a9624802f,0x83518a24ac2f,0x64118ab53c20,0x4122d4660065,0x61a84179c89],[0xc82152312dcf69d8102aa580384,0x1ee6b16a2250730c410161f01460,0xcb21523121cf69d800aaa542205,0x14b620e4325af70c410162b45420])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_1 : OK 15 L16.flatten (d15_2_1.map (fun x => x.1)) := bat_ok (by decide) d15_2_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_2 : List (ℕ × List ℕ × List ℕ) := [
(0x160c4380c618350c60e030315a9,[0x18732d0d20405,0x1652312e30407,0x6050448735e9,0x12a039e320445,0x10f0354330447],[0x1ee6b16a4a0e6290620832fc002a,0x1ee6b16a4a0e6290620833000251,0x1286a8ec7b8832ac4101a52c0291,0x18928c8712c2a719a043e0fc02d1,0xec2b9287a80d1896609241c0351,0x10d72d8f29d4920c41018df00551,0x1ee6b1683948352441018df008d1,0x1ee6b16a4a0e6290620833040a51,0x14971daf42c83314410330200a81,0x14971daf42c64298400b30100a85,0x1ee6b16a4a0e6290620833080a91,0x1ee6b16a4a0e62906208330c0ac1,0x1ee6b16a4a0e629061100e640c51,0x1ee6b16a4a0e6290620833101405,0x12e7a96d3a083314410331541501,0x1282a9667b84120d870364f01505,0x8f7044900dac3996a2a313c1541,0x1eb1b90661d20215411356041885,0x105625c753c406902b19a4081c05,0x16a3b52873cc520c410312542285,0x1ee3b589414835a84101b02c2291,0xc35a1cf3b085481411356042505,0x14d72d8f424a4398620833102805,0x1af72d4941cc520c410331542881,0xc542d4973c83105870364f02885,0x12e78824180e66b16a2a313c2891,0x1ee6b16a4a0e6290620833182a05,0x1872b92a7ad04100261b55e82a11,0x1ee4354929864089803ae5142a81,0xec2b9287a9a41002b19a4082c05,0x1ee3b52862cc520c41029b703005,0x20599ac73caa4904838db143085,0x18b034c17b9242a84838db143105,0x1282a9667b84120d870369c83405,0x1890bc6471d0d100ab51b3043501,0xc542d4973c83105870369c83805,0x8148dec3b840434ab51b3043881,0xee0b0646ade8100aa49a40c3c01,0x14d72d8f424a4398620833004051,0x105625c753c620356609241c40d1,0x18d41d4973cab20c4101a52c4141,0xe54906c589c60a9a043e0fc4151,0x1cd398a41882f52560432bf04251,0x1286a8ec7b8221ac8029a3d84291,0x18d41d4973c6b0888029a3d84341,0x14d72d8f424a4398620833044451,0x1ee4b4ea5a0c520c410330204501,0x1ee4b4ea5a0a6190400b30104505,0x14d72d8f424a43986208330c4511,0x14d72d8f424a4398620833084541,0x107525ab7b883314410312545105,0x127731af2a16a20c4101b02c5141,0x14d72d8f424a4398620833185405,0x1453a5cc5bc40410261b55e85441,0x128729af31422191803ae5145501]),
(0x178040ccc306611ec083619b300,[0x186514414b40b,0xc51354c7ac20,0x186514015b449,0x17888332905,0x2203d8d214c8,0x20508a61bd84,0x41500a61bd84,0x1aa1190f2ac2c],[0x1ee5a9066b12520c4101e980020f,0x1ee120cb290ed60d4102597c0217,0xab79d4e235831250101a27c0a07,0x18b329093bda520c4103aa680a83,0x16a6a50733d8520c4103b0041c80,0x12e79ccd62d43114810231282a03,0x1ee6b16a4a0e520c4101b3343880,0xe97a1a6731431148102ec184130,0x1ee6b16a4a0e628c410133685050]),
(0x8cc161d01e3c4019860c039df8,[0x430b1697810a,0x62605097ac0a,0x80694c742dc9,0x23009287b16a],[0x16d629ee080e8298622271240429,0x862bdcd1898b5250101ce08042b,0x16d629ee188203a0a43271200469,0x10a5bdc5310ed080624b1da804a1,0x14732ca92350f081831390e404a3,0x441bdcd41d8b52420314e5804a9,0xa733dcd5258b20c41020f7404b8,0xc83b9ed188a46242052c7bc0589,0x16d63dc43154941c4100cce40598,0x18a73d2b3148341c4103518c1980,0x16e43dac398a4080625251101a01,0x1eb63547424833144103a69c1a80,0x10649d4f18820735652327e4200b,0x10c4994f1882071ca45b6a082809,0x1e6635cb4a862290203a27702881,0x1ee6b16a4a0c520c4101f3583880,0x1ee6b08b525073144100f35c3a00,0x18d53dcb20cc541c41024b784407,0xc83b9ed188a46242052c7d44409,0x1a84ace61882053d85238d94440b,0x14b3a0c92918e080627b51284421,0x1683b0ca1892e081a523ce884423,0x862bdcd1898b5242041cd2c4429,0x12b63dc8080a439862536d544461,0x12859d8f314836b8410290d06808,0x18e53d2b41cc520c410351706a00]),
(0x160c4380c618350c60e022315a9,[0x812b8ec4816a,0x812ad49381cc,0x1652312e30407,0x3788294394d,0x242ad4e60127,0x812b8eb50189,0xe0331ed58505,0x16c380856b8c1],[0x8758dac315ca4890f08216400aa,0xec1208130d2e281ea6ad62400cc,0x1286a8ec7b8a058443312574012a,0x14f22441415cd1816761a5b80251,0x14f22441415cd1816761a5bc0258,0x1cf218a2081ac4a16a38f0380298,0x1871348158dc92810f51a58002c8,0x1ee6b168394644a840304ec0042a,0x1ee6b16a4a0e6290620833200a88,0x1ee6b16a4a0e6290620833241405,0x1ee6b16a4a0e62906208332c1805,0xec2b9287a9a41002b19a54c2805,0xcf70824181ac4a16a3970b42888,0x1ee0248141da61b04b5152583005,0x1282a9667b84120cec0369ec3402,0x33852a2384d4316679715c4051,0x18d41d4973cab20c4101a6504141,0x1ee4b4ea5a0c520c410330244501]),
(0x178040f0c0c6186650a0396001e,[0x833154c7a40d,0x832992c7a80d,0x126028a413061],[0x1ac32d000886429d4973e9ac0115,0x1ac32d0100c4521d4973e9ac0225,0x1ee69cc520c410316a4a2dac0305,0x1ee6b16a4a0e62840418b31c0831,0x645a4c273caa404076b2bf80911,0x645a4ce115e8504076b2bf80a21,0x1af72d4941cc520c4103312c2830,0xad5a4c473cea40c410322f82910,0xad5a4ce21de850c410322f82a20,0x1ee6b16a4a0e628c410133283050,0x1ee6b16951d0530c4101332830a0,0x14679dae22565604031222f43810,0x14679da472d2c284031222f43820,0x1ee6b16152507314831033305050,0x1ee6b16a0a1263948310333050a0]),
(0x178040f0c0c29946c0a0396001e,[0x64530ab03526,0x579883129a1,0xac229a64b86b],[]),
(0x160c4380c618350c41e030315a9,[0x263b4ab4018f,0x263b1e8581a5,0xec32d0d28404,0x313dc94054d,0xc13b1ed2810b,0xc13b4ac4016f,0x1a803d8711823],[0x18b3b464299227290f082168022a,0x1ee69cc950d8b29041022e3c02b0,0xc36a12a3b0807082f2ad5c4042a,0x8350509115607b1ae39a5d8082a,0x1ee6b16a4a0e6290620833380aa0,0x66710af08909681475b15fc102a,0x1ee6b16a4a0e6290620833481422,0xcf70444015ac4a16a38f16c1501,0x16a3b52873cc520c410312582085,0x1ee6b16a4a0e6290620833702805,0x1af72d4941cc520c4103315c2881,0x206112b3a06a6984f715b743005,0xc542d4973c83104ec0369a43802,0x247892a2a0607356761a58c4051,0x247892a2a0607356761a5a04070,0x18d41d4973cab20c4101a5304141,0x22391ac1aca07250f51a5604230,0x1ee4b4ea5a0c520c410330404501])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_2 : OK 15 L16.flatten (d15_2_2.map (fun x => x.1)) := bat_ok (by decide) d15_2_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_3 : List (ℕ × List ℕ × List ℕ) := [
(0x16064380c3181d0650e0181cf1e,[0x18732d0d19404,0x2013dc9428ad,0x1a02a16c118ef,0x10d2bd8709802,0x187598ad1a004,0x1a803d87114c1,0xe0618ad23d0b,0x222bdc96a808,0x4103dc969548,0x41795406b909,0x1a8794c70b002,0x86bc223a8a6,0x41281e84a9ae,0x6d414c70ad8f,0xd2a16c118e1,0x10d014c70bd82],[0x1ee6b16a4a0c7014831073000055,0x1286a8ec7b84102c6429a5180095,0x14f22441415ae30c0b3b25bc00c5,0x14f22441415ae30c0b3b25b800d5,0x1471a42071188289ab33f15c0155,0x8350509115603b1ed33a5d80455,0x10d72d8f29d4920c4101909c0550,0x623acc873cac48404536eb40551,0x10d72d8f29d4910c810190940554,0xc36a12a3b080289c15bd5c40855,0x1ee6b16a4a0e6290620833400885,0x1ee6b16a4a0e6290620833440895,0x1ee6b1683948312541018e0408d4,0x1286a8ec7b8a402cc310641c1025,0x1286a8ec7b88502cc31064201045,0x1286a88c7b84102c673164781405,0x1ee6b16a4a0e62840418b3601411,0x1ee6b16a4a0e62840418b3641421,0xaa609a7499eb2040e1a0f8c1451,0x128229657b8c760c410363f41510,0x1654a1cd188e65040c23cb0c1511,0x1af329693b1c42840312303c1550,0x1ee5a8c54a041034ec1924d41805,0x168215ee3b1a218409518e581891,0x1ab4b1ea438c52040311e7b018d0,0x1ee6b16a4a0e62840418b36c1c11,0x1ae7b163525073040520a1481c50,0x18b2254e299a778c41020a642093,0x674116f524ad718011314142095,0x128129647b8e61840563656c2511,0x1ee6b16a4a0e62840418b38c2811,0x1ee6b16a4a0e628c410133902813,0x8752d8910ca00b50673e0ec2815,0x1ee698a95118b40c4101edf02890,0x624b90d2ace65040463d0ac2891,0x1ee690695098b41cc1016df42894,0x10f72d8d4a8c52040311e1802c10,0x1ee290683096c48407536e482c11,0xef510a8199c25b121035a8c2c14,0x10d5a54f21dc560403118c583013,0x1ee3a9a24a0a61840c22e3483411,0x624b8c56a8e85840463d0dc3811,0x8c4b8c56a8e85840313d0003890,0x16f3b509730c52040312a6f03c10,0x14f22441415ae30c0b3b25a04045,0x1ee6b16a4a0e62906100b3944054,0x14f22441415ae30c0b3b258c4055,0x1c753d0b62483134a101b36440d4,0x12d718ef1a8a413161022ee84144,0x109594cd21dca6040313d0144150,0x622a96e3218778409235da44151,0x1682a862698e9611e103ae2c4154,0x1ee6b16a4a0e62906100b39c4224,0x16c724ef429a520c4101a05842a0,0x4540d4b3348f71d21032ecc4454,0x1ee32c893958d50c410218084510,0x1ee22c4938d8d504053218004511,0x1ee6b16a4a0e62906100b3a84514,0x1ed32c8a494ee60403122b1c4550,0x1286a8ec7b84102cc520e5185005,0x109594cd21dca6040313cfa050d0,0x167498ad611c85040313cd485150,0x8371da8788ca4840c2ae9585411,0x12c3a9e86b8c52040312d8205450,0xcd2b1247b8e850c4102cc685510]),
(0x1262606089c91a57c814469c020,[0x602a90b0b982,0x42bd0d0a582,0x22780c92b88a,0x22500ce7a465,0xf291416184d],[0xe62916a1a1af7244103195c001f,0x1495b1af720e628024189eac0095,0x1ee6b16a4a0e628404189eac0099,0x1ee6b16a4a0e628404189eb0009d,0x183598e92b901011427b6a840189,0x12720d6c0a1cf6a80628abe8081d,0x1062914b19ded724410315b8089c,0x16a61dee698a8208610269bc0a24,0x1253996c1b901028827b6a842085,0x1ee6b16a4a0e609483102f5c2160,0x48310653b92d5002c5becd82181,0x1271a08e53d6d61441019b883600,0x1cd79d8b518a820c410269bc4828,0x1ee6b16a4a0e62906100b3504a10,0x1cd79d8b518a820c410269384a20,0x1ca220693bd6d608a1019b885500]),
(0x178040f0c0c2994650a0396001e,[0x1454808311961,0x833354c7ac05,0x832b52b7b006,0xe4a8e15a04c,0x410212e31d4f,0x2201d4e2a12f,0x1265006409582,0xf3150121c43],[0x1ee698e4288600b16a4a2e280115,0x1ee69cc520c410316a4a2e280225,0x1ee69cc520c410316a4a2db40305,0x1ee6b16152507314831033885050,0x1ee6ad8a0a1263948310338850a0]),
(0x126060488b096255c2104ae404d,[0xe06a02b4b982,0x201996e79d49,0x406a1e539189,0x1e0198a448941],[0x1ee6b16a4a0e628c41011ee4009c,0x1ee6b16a4a0e62906208333c0162,0xd2192728dec72d0a08a07c018a,0x1ee634e952d03090c5009f940262,0x436350952ca4399c103dfbc0494,0x25438ef6ac69130c402ab180498,0x1ee6b16a4a0e62906100a0480614,0x1cf5a0a1031a91984722a1f80861,0x12a6a0a31316e0988703de8c0862,0x1ac31d24521eb70c41015af40a42,0x1ee6b16a4a0e62906208334c0e01,0x1ee6b16a0a507314831022680e10,0xc189060a9eb714e9692e941141,0x2b199c72894c4b50f011f141184,0x45b0af720266a46750a0c81405,0x436ad0e7b0a43992102a1c41414,0x1ee6b16a4a0e6290620833542098,0x28310653b92d52d8203e1d02188,0x2b219c728d4c4b50f00a07c21c0,0x362c2941da22b946792e182441,0x36b0aa4a0265b847791ee42484,0x246b0aa4a0465b8677833542488,0xc4384f6ac89394c30aab182490,0x1ee62ca941cc208d4d012e18401a,0x148105a301d2b2bc8c719be04115,0x833284e79d6c695280066484123,0x1ee399a408d2b028ac409c384125,0x5329ae79d0c10d2b2066484161,0x1cf104a301d8b6a089519be04505,0x865a061030e92bc4d72a1f84822,0x1ee6b16a4a0e6290620833744a01,0x246b0aa4a0465b86778334c4a10,0x1495b1af720e62906100a0c85014,0x1a5189c60a92b430ef012e985101,0x1a5189c60a92b430ef012e945102,0x1a5189c60a54c02cef412da05103,0x1ee6b16a4a0e62906208337c5105,0x2d2192728dec72d0a1021045111,0x1ee6b16a4a0e6290620833805121,0x10b188060a5ec714ea692da05141,0x4b219c728d4c4b50f0821045501,0x1ee6b16a4a0e6290620833845801]),
(0x178040f0c0c29866c0a0396001e,[0x832992a7b00d,0xa678064129a1,0x120515c119c44,0x1260286411581,0x1262806a13081,0x679464129a1,0x1852192a6846f],[0x14e7ad832184969d01015e200154,0xa77a4ce135841840b42a1c008a1,0x1ee6b16a4a0e61040520f2e80a21,0x12e79ccd62d45204031231442a20,0xab79da44192c5040313a2f03030,0xae79da44192c5040312e2f0600c]),
(0x17800070c4c61946c0a0396401e,[0x1255018410d61,0xc5a9a371889,0xc5500640bd82,0x18b491c01b545,0x120515cb11d81,0x1c55250261c2b,0x4101d49438af],[0x207112a3090728daf5b1ba00225,0x1ee6b16a4a0e1314831033780550,0xab79da44192c7040312a2f00c90,0x1ee6b16951d0520c4101b3282680,0x10d798ac5a9247040311cc402a20,0x1e17358b52507314831033c4401c]),
(0x126060488b096255c21158ec405,[0x257a9ac22c03,0x202ac8a4386c,0xa17814362c8d,0x202ac8a6b868,0x6478141338a9,0x150d8573d64,0x207946a62c8d,0x14128064639eb,0xa06044f511ab,0x1e0514c460861,0x57844d1a184,0x837a9260b805,0xa17a9ac18164],[0x433c2e6b1233ad0512abdc0099,0x1ee6b16a4a0e62906200733c009a,0x1ee6b16a4a0e628c410121d80a60,0x18d425c2098e402c6f2a9bc80c60,0x1cf5a0a30b1a901887509f2c0e20,0xb2a5a4385825390f19aaf42089,0x1ee62ca941cc208d4d012e1c401a,0x1ee6b16a4a0e611060096fd04a11,0xe53394b090681358903de7c4a20,0x76acae7b023409262298e05015,0xa67240d5086122d8743d8c05019,0xe57188258d4c4b50103f34c5104,0x1a5189c60a92b430ef012dd85111,0x82314e78ca2598ed484e405811]),
(0x178000f0c4c61946c0a039e001e,[0x832accc03549,0x1262a88c08062,0x8c50c064b4ab,0xc92a88310181,0x83614064bd4b],[0x1cf29d662258d50c4102260c018c,0x1ee6b16a4a0e620c410173280690]),
(0xb06398218009b011063a66701e,[0xaa6ac4121c03,0x836a560430ae,0x836a16a4b00e,0x1a0714830ad22,0x1ae2812412061,0x14502c221b4e4,0x834358a4ac0e,0x836a5482b00e,0xaa6adc119c44],[0x1c8191e259d462b581025f000154,0x1af1394941d8b3148100f2f00454,0x1a472ca66092a1840743cfc01281,0x1ea419c44aced28c410322f41520,0x18411c6a599e92a1c1036acc2054,0x1ee6b16a4a0e62840418b3ac3081])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_3 : OK 15 L16.flatten (d15_2_3.map (fun x => x.1)) := bat_ok (by decide) d15_2_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_4 : List (ℕ × List ℕ × List ℕ) := [
(0x16304230d8181d06108ca01cf1e,[0x167618ae1a404,0xeb0312e198a4,0x2013dc96a8a8,0x63a98472069,0x4103dc96a8a8,0x60220e67b14d,0x661d047286b,0xeb018ae23123,0x64020e67a98d,0x643018b534e8,0xcd1a98743964,0x83600e66a968,0x833016c534e8],[0x1ee430a04b48b51cc31073080245,0x12a1300119cab2350673e07802a5,0x18d42cc74bdca08c45201f7402ac,0x1ee6b16a4a0e6290620833980325,0x20510ad1a167499827bae500345,0xc53a8626b88c7a5610210dc0364,0x1ee6b16a4a0e62840418b3a408a1,0x1ee430804b4ab51cc31073201405,0x107228cd4b0af7040312d91c1520,0x107494623388d7840a5b30841811,0x1ee6b16152507314831033b81c10,0x1ee498ab510e860c41034c042283,0x16f634a471cc848c4102a74822a0,0x12a42d877b8c3104042b553022a1,0x1ee290683092d5040b3b1cdc2321,0x643344e2ad287840a3b15a82341,0x1492bce672d0c684031129842360,0x1ee6b16a4a0e62840418b3cc2821,0xc57ac627208a48407636a002881,0x16f634a471cc848c4102a72028a0,0x833082e3812b7b1482b72f84245,0x146490e82b5cb78403132b1c424c,0x1ee6190a59c8d48c41015e044340,0x1ee6106a588ad48407419ddc4341,0x14740c89135ec714c102eb804344,0x12d519621b987790a1022edc4504]),
(0x178000f0c4c61966c0a019e001e,[0x1262a86408182,0x18450c065b4a9,0x1490156313081,0x1454806c11881,0x645300b2b526,0xc95148308182],[0x1ee6b16a4a0e620c410173280690,0x10c4ade62a9c468c4101c8c82a20]),
(0x99811cd20f860008343980331e,[0x18b3082803ca7,0x414316601caf,0x2229d0c5bcc0],[]),
(0x160c4380c618350c41c130315a9,[0x1a803d8711823,0x149008a4799c3,0x16c015a771824,0x263b4ab78188,0x1c62906a6092b,0x8502d49638c7,0x165600c40a4ee],[0x203a5656a1436104f718e440278,0x18928c8712d41339a803e10c02aa,0x1ee6b16a4a0e6290620833a002b0,0x1aa39483105607250f61b33802b8,0x1ee6b16a4a0833984101739802e8,0x20510ad1a0cc3ac4f726e5002f0,0x18b3b464299227290f082158032a,0xc36a12a3b0807082f2ad5c0052a,0xec2b9287a9a010d6121a590082a,0x1ae2bce4425861046a02ebcc08aa,0x1ee6b168394834a841018e4408e8,0x1ee2b1463b4835a441020df808f0,0x8350509115607b1ae39a4400a2a,0x203ad4d299236104f720df80a38,0x45784ee20da062d4941b3a00aa0,0x257818e209a83992a1aee3c0aa2,0x1ee19ca85356c21841026e500aa8,0x1ee19ca85356c31041026e4c0ab0,0x1ec1388138d202ad0d51b3380ae0,0xec2b9287a9a010d6121a41c0c2a,0x1ee6b16a4a0e6290620833b4102a,0x1ee31483105ac42cea0255fc10aa,0x20399aa73ca36104b4a3038112a,0x1ee6b16a4a0e6290620833bc1422,0x1286a84c7b8e6584a400e5b0142a,0x1ee6b16a4a0e6290620833c01520,0xad7316f191491050701b2f81522,0x203916c724655184d7a30b41528,0x1af729693b0c520c410230b41560,0x1ee5a8834a0c76958100a404182a,0x1ea1b9ab3b1202150111a55818a2,0x10b1a5c763d40215a111b3481c22,0x247892a2a0607356761a5904070,0x1c713d05525800ada419a44040f0,0x41495686a88661c6f7033b44160,0x204b48858ca75198f70a4044170,0x140408e9290267b06d72ebcc4270,0x14321d827b8c8035212aee3c42b0,0x1001188b29dc11a9ac4be10c42e0,0x22391ac1aca07250f51a5584330,0x1401208130d6c2b4ef7255fc4360,0x247892a2a0607356761a41c4470,0x41495686a88661c6f7033bc4520,0x1aa39422199607250f6133204522,0x22611cf19ca04a9a859b3484530,0x807ac4e6b02651ca940e5b04560,0x1e12b866391426a50c58215850e0,0xe85316973cc31048503553c5122,0x169731af3a883314410230385160,0x1ec1b826389202ad0d5133205422,0x1e53b92c6a840410261ad5c05460,0xe01896473c296290569b2f85520]),
(0x178000f0c4c29946c0a0396001e,[0xc92a8640b002,0xc92806a0b082,0x1202a8e123843,0x8352cc04b4ac,0x1404946409962,0xac50dcb33524,0x1260286409582],[0x1ee6b16a4a0e628c410133b00550,0x104728cf12ce51840d625f1808a1,0x1ee6b16a4a0e61040520f2ec0a21,0xab399c44358f50403126fec0aa0,0x1ee6b16a4a0e1314831033342540,0x1ee6b16a4a0e62906100b3c84054]),
(0xb30187c07cfc30180070e39c00,[0x1442ac6230407],[]),
(0x160c4380c618350a60e030315a9,[0x221bdc94014d,0x221a9a8481ee,0x4150de873409,0x411a9af4810e,0x12a039e320825,0x1e80354338446],[0x1ee6b168394644a840098ec000aa,0x10d72d8f29d4920c41018ec00151,0xc36a12a3b0807082f5955c4022a,0x83505091140b63da671e5d80251,0x1286a8cc7b8a45806209e450028a,0x14d72d8f4248531c62080f7c042a,0x1ee6b16a4a0e629061100f7c0851,0x24780ce189096356751700c0a81,0x1ee6b16a4a0e6290620833e41406,0x1282a9667b84120cec0364cc1502,0x14d72d8f4248531c611033e42805,0xc542d4973c64088e06364cc2881,0x107725af5b064298400a9b6c3005,0x1ee3b52862cc520c41029b6c3006,0x1277a1ab63822298801aa6ec3402,0x16f3b509730c51048302a6ec3801,0x12a1a024289ec581ae31e5d8402a,0x14d1a50661c4e0102b7955c44051,0x18d4194973c0b2146111e4504141,0x1ee6b16a4a0e6290620834004230,0x1ee6b16a4a0e6290620834044248,0x1cf2180110dac4a16a39700c4502]),
(0x1601c380c0d8c52860c406c50f8,[0xc33b1e8101a1,0xc301d0d131e1,0x73304168d68,0xc33a0416a98f,0xc589a770cc1,0xa4b9e508c82,0x22038ec4ac6a,0x63ad0d09182,0x18019dc26ac28,0xc361da80bc02],[0x1286a8ec7b8831040b29a5d00285,0x1ee6b16a4a0e6290231033d00528,0x14971daf42cc520c410330740a84,0x1ee6b16a4a0e62906100b3d41c10,0x1ee6b16a4a0e62906100b3dc2814,0x62720cf4a8e523161034bcc3014,0x1277a1ab638833144102a7303804,0x1277a1ab638833144102a7143c00,0x14d72d8f42483104073173444045,0x14d72d8f42483104073173404061,0x12d718ef1a8851040c5a2e304121,0x8662ced10d0f725410167e04160,0x1ee61d2b520831040d299f684205]),
(0x1700c0e0c186314cc0a131c01a9,[0xc9029e261065,0x185510264b40b,0x1217014b19587,0x819ccf73441,0x1855a9a149804,0x126229e260c05,0x16c029a570489,0x18b281496b881,0x1265106263c05,0x18522ccd50409,0x1215b8aa38d80],[0x1ee3b58b5250520c4101b2380225,0x1ee69cc520c4162d49022dd8030a,0x1490a0ed010c562de313a1040314,0x1cf4358110d4059c862a5fac0550,0x1ee6b16a0a507314831033e010a1,0xe940c40214c15b98f6aa88c4114,0x105125c00994f1b0eb69298c4118,0x1833082429d6053d0d7262144150]),
(0xb1825c260001b07430c980331e,[0xc50304959d0a,0xc509d096b040,0xa6124083b02d],[0x1e65b9ac4a0e10148312b3c44940]),
(0x170240e0c0c61946c0a431a00f8,[0xc9500850bd82,0x69538ac08162,0x3329012b84c,0x69538ac0a162,0x1205388b11d81,0x185510664b40b,0x697298b09402,0x3729025982c],[0x1ee69cc520c415b00a4a2ddc0311,0x1833082429d607a9286ba2144111]),
(0x150840b0c0c61966c0b019e001e,[0x6c510a64b40b,0x643354c02caf,0x1ea4808309962,0x1841a9a5480cb,0x22021457b8c7,0x83629a65bca9,0x1404b88c09562],[0x14b4b0c31148009de8736a540305,0x1ee6b16a0a507314831033d810b0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_4 : OK 15 L16.flatten (d15_2_4.map (fun x => x.1)) := bat_ok (by decide) d15_2_4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_5 : List (ℕ × List ℕ × List ℕ) := [
(0x16064380c3089d0650e0181cf1e,[0x1289e84a9ae,0x60591864a8ee,0x222bdc96a808,0x835b12e32807,0xc03b1e81a9a4,0x762d0d194c4,0x1a0794c712d01,0x41795494380d,0x6462d4e32407,0x4103dc969548,0x830312e32d47,0x6402d4e3b126,0x86bd86128e1,0x1e8680223a8a6,0x220154943dcd,0x186380646a968],[0x1ee6b16a4a0c7014831073040055,0x8150dee3200259da54b22d400c5,0x1ee6b1683948312541018ec800d4,0x14f224414140e30d875b65340145,0x1872a5cf53500588660915d80225,0x12a4316f380ad718221915d80285,0x1ee321693818d514831057d002a5,0x203ad4d29923430827b8df80325,0x14e6998b2a48f4040311ca64032c,0x14f3258541c8e584031363f00550,0x14f3a4ac419ae2044b00e3dc0a25,0xa86894f399cb604032270f40a81,0x14971daf42cc520c4103303c0a83,0x830098e525a87ac253997b00a85,0x107629ee4acc26840520d9640aa1,0x660116e08948795276b22d41025,0x87095ed10c09719885aab601045,0x18933c0a71da858c452073041405,0x18723c4870da558409518ec81421,0x1ee6b16152507314831033fc1450,0x14d02cc14248511d837badcc1805,0x14d3ad82424a6184047baecc1c01,0xc52290b73da960c4101ca642283,0x1654850d00ce6509ec238df82285,0x1872a5cf53500588660915d42305,0x126689cf2a90b6040321f0782a01,0x10a6adcf21ca960c4101b0642a03,0x414b4a6500883ad837b98f02a05,0xc57314d7912b40c4101d0c02a80,0x1654bd0d10ce65040c2390ac2a81,0xc57314d7892b40c8101d0b82a84,0x128028c17b88511d636365343005,0x128229657b8c760c410363f03410,0x1285b0627a8c7204056ba7583801,0x168228416940930de763adcc4045,0x1682a862698e9611e103aecc4054,0x18f3248241d6a195a103a7584144,0x477158f42da650c810270f44224,0x4a691ee1a009614eb0997b04225,0xe83288f495cb6840313303c422c,0x1286a88c7b8e62ac0110e3dc4285,0x149321ae3898b7948100d96442a4,0x454258f32daa70c8101f0784304,0x1aa208e60a12028deb6398f04305,0x1642a18f525a77040311b064430c,0x18f4990d2adc45040311d0c04320,0x18f4990d2adc25040321d0b84321,0x1e23ad4d29923430810390ac4324]),
(0x178240e0c1c61946c0a031a00f8,[0x14c58c8571920,0x1260298508c82,0x1491b8ab10181,0xc95018510c81,0x1434b8ac10161,0x69538ac08162,0x607290261829,0x41181c931d48],[0x1ee69cc520c4162c0a4a2dec0309,0x1ee6b16a4a0e1314831033682540,0x1ee6b16a4a0e62906100b3e82884]),
(0xe6030cc0cd806003c3c79e001e,[0x16c100a639028,0xa0598221bd84,0x205890732985,0x9428416bcee,0x160130c541027,0x71216c53429,0xa66006413d61],[0xa63840a42d23135cc23e30c0145,0x1a728c487988a6256103aebc0154,0x1ec591cd40c41028e54993900505,0x1a8519895948778c4103a2c41510]),
(0x10364e0018cae7c01c03260401e,[0xa6380640b922,0x671d821a824,0xeb718a122443,0xa601c830b922,0x64014c76a5cb],[0x1ee69cc55b0831040a4a2e200151,0x1ee6b0cb5250720c41014f240350,0x1ee6888b4a8a619d01030f3c08a4,0x1ee6b16a4a0e6094831033f00aa0,0x14e788cd3a0642ad81025e202824,0x1ee6a507314831316102b2b82c04,0xca7a4ab3b4886040313a2f03210,0x1ee6b16a4a0e62840418b3f44111,0x1ee6b16a4a0e628c410133f84150]),
(0xb1821ce10cc0307430c980331e,[0x1288ec4bcc8,0x4131d0903cac,0xa6600225a0ea,0xa6484023b10d,0xc509d096004b,0xa609d026012b,0x14b68064331c5],[0x14b189a43b9e92b0c10215200154,0x1ee6b16a4a0e3118a10133ec0544,0x1462a1a920c410316773e2480a05,0xc83b5ca625631040523c7ec0c70,0x1a8518a418820625677ba2d01015,0xaa3912b6bdc1020c313231c1144,0xc87b8aa6b08100c475a6c4c2281]),
(0x1701c1c083cc62998033e01b300,[0x41729046006b,0x22538cc20163,0x41028c522d83,0x4a6040e31165,0x41538cb20183,0x1420b8cc20163],[0x107525ac23dc532c4100d2980217,0x1ee6b16a424c520c4101f3302700,0x16e7a5076b0c3114810292042a40,0x1ee6ad8a424c520c4101f3882b00]),
(0x81e21ce10cc0367730c980001e,[0xc72b12220023,0x2231d0963ca0,0x222a58743cc0,0xc509d021812c,0xc561d021a424,0x1872802223cc3,0xc50a5874004d,0xc53b12218024,0xc501d0918444,0xe0330830aca2,0x646816a331c5],[0x1e5591c649d03129a10333ec0544,0x1ee6b12820c4b504073173ac0a11,0xaa391067b5810256313a31c2144]),
(0x1630420cd808a530078388c50f8,[0x186380227216a,0xe032c4148d8e,0xc70312e12d41,0x1803216253424,0x20134eb7b068,0x16061da130c4e,0x87b544130a1,0xe602d4e13121,0x22034eb7b068,0x2202d0c3b4c3,0x1588cc1a0ed,0x1673002248d8e,0x22600eb40ccd],[0x1ee6b1683952a20c41018f1008a3,0x1ae2bce4424411a80c32ec1008a9,0x830098e5256129ccd43d7b00a61,0x20430834b4ab13dc63aae640aa1,0x16a620874b5c62bc23102f4c0aa8,0xc51116e635433a50103e4d80ae0,0x1ee6b16a4a0851840638b3080c29,0x1ee6b16a4a0e62906100b40c1c08,0x1e4609c71a1aa2ad2101a62c1c10,0x107629ee4ac833144103597c2a60,0x1ee6b16a4a0e62906100b4102c10,0x1846892a195c733d0102d8942c28,0x2b221457b927619a3100fd02c60,0x1ee6b16a4a0e62906100b4143014,0x1ee6b16a4a0e62906100b4183404,0x1ee11903624e56914102f2503808,0x8b121457b927619a100cfbc3c00,0x1ee6b16a4a0e62906208341c4121,0x1ee6b16a4a0e6290620834204241]),
(0x158840b0c4c61966c0a019e001e,[0xc92a88310181,0x14c2156933860,0x1490388c09562,0x835300b33525,0x1492818312c81,0x14c2156933803],[]),
(0x160642c0c30a1d0670b08060cde,[0x8362d4e32405,0x6402d4e2b126,0x53348c7a167,0xa60348c7a167,0x10e4a96313081,0x120539e121c43,0xec2ad046b866,0xc5021636b08f,0x835b12e32805,0xc55806c3a08d,0x168331ed1a8a4],[0x1ee429a54acc32044c01e5140095,0x1ee6b16a4a0e628c410134080550,0x1ee429a54acc32044c01e4f00895,0x1a87914e3b16100c453272880a81,0x14971daf42cc31148103306c0a83,0xc51116e635e1028674a24d80a85,0x14b425cd63ca310407310cc80a8c,0x16963cc4114ea184086ba1e41891,0x1ee6b16a48507314831034282540,0x1ee6b16a4a0e520c4101b4383440,0x1282ad4f311c100c476369e83801,0xe67b52c521c31148102e6d03c00,0x1cf009646346a384c54a25b04095,0x1a7219c963d6101543120c6840b4,0x1ee6b16a4a0e62906100b43c4114,0x1ee624ea59103134a101a0144284,0x10a1118e5b5e100d27315cf04285,0x128799ae3a96101483131e24428c]),
(0x16064380c3089d0650e0381cc1e,[0x1454b9e218024,0x8362d4e32407,0x64581c9328a7,0x160194c773489,0x640312e3ad46,0x145024221b9e4,0x1457244123c03,0x186380644296d,0xb1958773489],[0x1ee6b16a4a0c70148310730c0055,0x1ee6b16a4a0e6014831073380225,0x1ee6b16a4a0e6094831034240aa0,0x1ae7b163525073040520a1741450,0xa4709af1994b604074270502a01,0x1ee6ad8951cc520c410234082a80,0x1ee6b16a4a0e62840418b4342c01,0x16f3b509730c52040312a7503410,0x14d72d8f4248311cc10173a84054,0x1ed2b8e2518644a16103307c4224,0x1ee61d2b52083134a1019f784304,0x18d41d4973d6520c4101a4984320]),
(0x10784c0c0f1f86660c0c1e78000,[0xa60812a1a044,0x2228064530c9,0x90a8a66a04f,0x2078949219a3,0x20488a66914f,0x417b149215a3,0x20289491bcc4,0xe2504a668d2f,0xcf1154919c24,0x120328e80b4a2],[0x1ee6b16a4a0e3118a10134584144])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_5 : OK 15 L16.flatten (d15_2_5.map (fun x => x.1)) := bat_ok (by decide) d15_2_5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_6 : List (ℕ × List ℕ × List ℕ) := [
(0x160642c0c30a1d0640b09980cde,[0x835b8cc4a807,0xc5031e8229ab,0x14d03d860a0a2,0xc5031e823543,0x835b12e2a806,0x8362d45024ce],[0x1ee6b16a4a0e62906208342c0215,0x1ec1388138cc9015686ab3380315,0xc53a88c6b9e958c41021000031c,0x14d4ac0c439e4298e308b3180a15,0x1ee6b16a4a0e3104062934300a81,0x14971daf42cc31148103305c0a83,0x1ed23862394c86040b4a9c740a91,0x1ae4b10b53c652040730a2080ab0,0x1ee3b12852cc520c410352782283,0x1493bd0c72da100c4521a804230c,0x1ee6b16a4a0e3104062934402a01,0x1ee6b16a4a0e520c4101b4442a03,0x1ee6b16a4a0e1018a418b4482a05,0x107629ee4acc100c4523596c2a0c,0x1ee6b16a4a0e520c4101b44c2a80,0x1ee43549298831040c3ae5042a81,0x1ec1388138cc95140d42f3e44215,0x1ed238cb3a903115210330644234,0x1ee2b524418e3129610330484304,0x1ee1b4e2310a10212a5b301c4305,0x14d4accc439e31148101f444430c,0x103514476b9e432d81026e8c4314]),
(0x86610be08f801802f1f469c000,[0x83618a102c47,0x18b291e219801,0x411ad8533c80],[]),
(0x836507220f800c08f9cc01c0c0,[0x831316801426,0x41220cc0386b,0x16c411e218025,0x41619ee22403,0x16c40de123445],[0x1ee6b16a4a0e628c410134504890]),
(0x1601c230c4db05a00c8c067fc00,[0x222b12e22d43,0x415b12e21403,0x2262ca30248e,0x8c00c4169568,0x149039e7114c1,0x410386c4acaa,0x642b1e8081a2,0x640b1e8134ab],[0x1ee6b16a4a04301cc52073100055,0x1ee6b16a4a04301cc520732400d5,0x10d72d8f29c8312541018ffc0117,0x105625c753d613080d20e54c0155,0x1ee6b16a4a08311cc10173600217,0x1286a8ec7b8831040b29a5440291,0x128728057b422198eb2327280295,0x1286a88c7b8e62840b10e48c02d1,0x1ee6b16a4a023018e428b3e40855,0x1ee6b16a4a0e628c4101345408d0,0x14d72d8f424851040730f3dc08d1,0x12a6216d3148e10de101e8f008d4,0x1ee235862896a4840740f01c2291,0x16a3b52873cc520c4103125c22d0,0xcf72d8d4a907204031161ac2813,0x1ee6b16a4a0e628c4101345c2850,0x18b23c4740d4e284093371a02851,0x1af72d4941cc520c410331782890,0x1ee6b164189494040531efac2891,0xc542d4973d8720c4103651c28d0,0x14d72d8f424831040731738c401d,0x14d72d8f42443014873073704055,0x12d718ef1a841010ac5a2e884115,0x1ee6b16a4a0e6290620834744215,0x1ee61d2b520831040d299f884311]),
(0x160642c0d3181d8030b01818cde,[0xeb190c54818e,0x643b8cc52c09,0xeb2312e28066,0x833b12e32d45,0xa601da8231e3,0xeb1b12e33485,0x8362ce5024ce,0x640312e31d65,0x1860148341d6d],[0x1286a8ec7b88312ca101a54802c4,0x1ee6b16a4a007314831073e40415,0x1ee6b16a4a0e3104062934681c01,0x16a3b52873cc520c4103126022c0,0x1af72d4941cc520c4103318028c0]),
(0x1023ce0006cf1f06601828c5020,[0xca4a0027902d,0xc011c8e42c29,0x64714015a84c,0x802b9eb09982,0x6601c225b92d,0x9409a708cca,0x2200d0971d45,0x9428e268c2f,0x6601c416a5cb,0x64014226394b],[0x1ee6b16152507314831034582460,0x1ee6b16a4a0e62902310347840a8]),
(0x661f0c003d806003c3c79e0cc0,[0x10209d4e6012b,0x16c200a60b462,0x15886443987,0x223a14e6012b,0x1070a98073449,0x20589071a984,0x16c2140613461,0x2838949601cb],[0x1464040c5b52770c4523e2600151,0x1e6704052358940c4b51f3c42051]),
(0x1601c380c1d8c52860e006c50f8,[0x415b12e30c07,0x221b8ec52c09,0x11b8ec4ac4a,0x7331e810da1,0x149039e508c82,0xc03ad0d09182,0x14900c85139e1,0x2270d6c51c09,0x1491b9e509002,0x162c62325c7,0xa48c850b9e2,0x950c8513dc1,0x4102c6e3b126,0x22181c93ad4c,0x14970c850bc02],[0xcd7316f11549410e100ce7c0147,0x1ee6b16a4a0e620c410173640223,0x1ee6b16a4a0e6188052073480229,0xaa609a74996f70d01010f8c0247,0x12a33164181a83b9e11158280285,0x1ee69cc950d8b104042a2e8002a1,0x18958dc1115406a1e621e04c02c5,0xcd7316f21549404e3100e940847,0xa85888c3992f729a100f2840894,0x1ee2b1463b483104095a0e4008c5,0x1eb2390661ca95086103552808d4,0x106629e24ac853b5c100e9880a84,0x12a3b164189a8339e50060780a85,0xa85888c3992f729a100f25c0a94,0x10921c4530deb539a10312b41450,0x1eb2390361522518e10358841894,0x10921c4530d6f731a1029b941c10,0x149095a200d6c3bdc44195e82285,0x624a0ca73ced23161014bc82294,0xe95bcc27286c69101015e4c2807,0xe4589ec1a126729a10171a02814,0x626996a4a0ac23dc101ee542884,0x149095a201d6c1bdc82198ec2885,0x149321a710d6c23dc10158942894,0xc9629c7115036ade1012fb42a14,0x169619e221d43435c10161e42a84,0x16d23c4530dc93b10102a7002c10,0x1ee3b52862cc520c41029b783014,0x107725af5b0c520c41029b303094,0x18b135437b926220e1015b043114,0x1282a9667b8833b0410369b03408,0x16f3b509730c520c4102a6e83804,0xc542d4973c8361c410369943810,0xc542d4973c8361c410369cc3814,0x626996a4a0ac23dc101eed03884,0x12a3b164189a8339e50060ec4045,0x14b2344530d0f7258101f4484047,0x12a3b164189a8339e50060e840c5,0x12d718ef1a8851040c5a2e844121,0x18d41d4973cab20c4101a5384144,0xe00ada24a8ac1bdc82198e04145,0x6232da74a90c23dc10158904154,0x1ee6b16a4a0e6290620834984221,0xc51a5cc5bc020a9a441d8c04245,0x1ee5a8e24a0646002d29a3a04285,0xc51a5cc5bc020a9a441d8f04305,0xab71d4f4244d6106101a8144344,0x107525ab7b8a6208610312305114,0xa77b16e191a25250101ad485144]),
(0x100fce0018cc7f061c60a067000,[0x64115090342e,0xe094c722c43,0x2248064438aa,0x83100ae42c29,0x410392339486,0x83285a972002,0x3214226b92b,0x3290225a1cd,0x83281215a04d],[0xc77308552d0f68403125a400153,0x18d41cc5591c950c4103e9fc0253,0x1cd628a9790e8584031188a80313,0x1ee6a0e362cc512921012f7004a4,0x1ee6b16a4a0e62840418b4600911,0x1ee6b16a4a0e628c410134640950,0x1ee6b16a4a0e628c4101346c1310,0x1ee6b16a4a0e628c410134701910,0xc522dee4b54760c41021c882053,0xc85316520da911dc103e24c2424,0x165530c83b9a97906100a2506104]),
(0x819d02e31380068c78b6140220,[0x6c1150733820,0x67430017144f,0xe628c2270189,0x22618e523460,0xc71944170189],[]),
(0x83e26c260021b67730c980001e,[0xe62b52220023,0x7334221b8a4,0xa669d0222423,0x1a419d4e28166,0x646acc0530ee,0x646816a2b1c6,0x646ac0a2b1c7,0xa669c411a404,0xa601d0218524,0xa63b52218024],[0x149215a879cc102d83139ed80544,0x1ea4196929062704076b2c1c1211,0x1c5219875356313d010266202144,0x1ee6b16a4a0e520c4101b4902540]),
(0xb982c3203201980c0c01e7bfc0,[0x1495b48230025,0x1696a84129066,0x14b4b48228026,0x95a8832b046,0x14912c0d21823,0xc569d4973168,0x14922d8009462],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_6 : OK 15 L16.flatten (d15_2_6.map (fun x => x.1)) := bat_ok (by decide) d15_2_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_7 : List (ℕ × List ℕ × List ℕ) := [
(0x1260e0488b086a55c21058e4405,[0x202ac8a4386d,0x10d01cab4b022,0x1492182e79c62,0x640292e2982f,0x1202182e11c6f,0x448c4f094ce,0xe184c959c8a,0xa06b02b7a902,0x1a02a1e20a58b,0x172d2753503,0xe56b02b7a902,0x16040585729a7,0x207256723503,0x172c8a39468],[0x1ee6b16a4a0e62906208347c0099,0x865a061030e92bc4d53a1f8009a,0x109511a62882f030eb70e500011d,0x2d2192728dec72d0a00a0e4018a,0x1ee6b16a4a0e6290620834800195,0x1ee6b16a4a0e6290620834840199,0x14962cee7b503010c510606c0a60,0x4b23cad00d4c49d060ba0d00e20,0x1ee6b16a4a0e6290620834881019,0x4b219c728d4c4b50f08347c1105,0x4b219c728d4c4b50f0834881109,0x4b219c728d4c4b50f0834841115,0x1ee6b16a4a0e62906208348c1119,0x16d63d2101cc42a84870e5001191,0x1ee6b16a4a0e629062006038201a,0x4b23cad70d4c01d060a60b02460,0xc53b16a4a1af010620ba0d02860,0xc53b16a021af710620a60b02e00,0x1495b1af720e62906100a0e45014,0x1a37a4c72882802d8453a1f85104,0x4b219c728d4c4b50f0060385500]),
(0x81e503e30380060cc8f61180c0,[0x412316803c66,0x641358659420,0x18b411e238023,0x2222ccd02868],[]),
(0x10a648c013cde4f980038600cc0,[0x6431d09538a0,0x83038c909d02,0x833a9c128046,0xc522540434e3,0xa19c412b086,0x83399c952005],[0x12859dc66b1e52040312b3342940]),
(0x103e4e0013cde69830038600cc0,[0x643b926080a2,0x6451d0909402,0x8371c0132845,0x8700c4133945,0xe01b8412b086,0x83028c909d02,0x6431d0e4a8a0,0x14e3852363c82],[0x1ee5b06d5250521cc1008fcc034c,0x14e430cf6a5652040311f3f00b40]),
(0x1601c230c4da85c00c8c267fc00,[0x41595844806e,0x412ad49201c3,0x1620958470069,0x645b0a16a040,0x4172d4500d2c,0x412ad4e23123,0x412ad4e18124,0xa20ad49201c3,0xa112d4919dc4,0x1492b9e711801,0x12a039e7094c2,0x12a014c7139e1,0x251248373d6a,0x4102c834958e,0x2512d4923dc3],[0x1eb1b90661c2a6a4042896040055,0x1ee2b1463b483104095a0eac009d,0x1ee6b16a4a04301cc520732c00d5,0x1eb1b90661c2a6a4042895cc0155,0x168215ee3b12a3344100ce580217,0x1eb1b90661c2a6a4042895f40255,0x1ee331a83916a48c410170cc0283,0x1ee69cc950c41031642a2e5c0295,0x1eb23903614ca6a44101d8840454,0x1eb23903614ca6a44101d8500554,0x1ee6b16a4a0c720c410174541450,0xa85888c3994e1a5e10372841454,0x12e7a96d3a0c5204031331641510,0xee6888b520a61a5e1030f581514,0x1282a9667b987204031365541550,0x16a3b52873cc520c410312a422d0,0x16c335054a88e78c4101da482350,0x1eb2b924618ea684031217542550,0x14d72d8f424e6204031174cc2c20,0x1ee3b52862cc520c41029b403150,0x16f3b509730c520c4102a72c3410,0x1282a9667b987204031369f83450,0x1ee6b16a4a0e628c410134f03510,0x8242d4973cac6840730e56c401d,0x16f3a4c50218d5382418a1204215,0x1ee611273156a4040d10dcbc4311,0x1ac4956a7b90730c41011b3c4350,0x12c3a9e86b8c520c4102d98c441c,0x1ec2384530d0d3a54102f5104454,0x8763d6d419c9504031169144510,0x1427348f2996762461021cdc4514,0x1cf4288531dab60c41026a644550,0x14d72d8f424c7204031174f45450,0xef4114d5b8a648c410332885510]),
(0x83e25c260001b67730c980001e,[0xa611d096b020,0xc50304921d03,0xc76942220123,0xc561d0920803,0x836816a331c5,0x531c411a5a4,0x18d38d255a8c4,0xc53b52220023,0x73346412ca1],[0x10673d8a6a56100c4521f0040d40]),
(0x109e4b0043cfe59930000618cc0,[0x834b906080a2,0x6442540288e6,0x833240e388a8,0x8900cc8114e1,0x60490e8728c2,0x3491070a8c2],[0x149599ee69d031040c214bb4014d]),
(0x160642c0d31a050630b09818cde,[0x643ad4e2b126,0xe41ad49281c6,0x6459d86700a9,0x16419d86480ae,0x643ad4e30125,0x8301d2e2ad46,0xa65b0e30208d,0x833ad49281c6,0x8372d470152c,0x6b010c571d89],[0x168519893bda10148313b1d0028c,0x1eb23903615a24840a399884081d,0x1ee6b16a4a0e310406293494088d,0x1eb1b90661da04948a1056040c15,0x10e79d6c32543114810370d01540,0x1cd23ce54a1825840a1992981c11,0x1ae7b163525052040730a1f41c30,0x16a3b52873cc520c410312a822c0,0xec53485325c31040b7a0fd0280d,0xef728cb625a520403121e24288c,0x1ee6b16a4a0e3104062934e42c01,0x1ee6b16a4a0e520c4101b4e82c03,0x66609ab290e10214973daac2c05,0xe87b1cd5256100c4521896c2c0c,0x16f3b509730c52040312a7383440,0x1a67b9684a9831148101e8703c00,0x10e325a523d431040c3ae6283c01,0x1ee6858b52507314831034f84340,0xc86b1ee4ace310405228cec4540]),
(0x1033ce0007cf3f0e601830c6000,[0x620b927280c4,0x624840a39506,0x610090729924],[]),
(0x99812ce20e066008343806331e,[0x16c31d0113ca0,0x107099e22818b,0x412ad8703cc8,0x18b099e238105,0x2231d0b03cac],[]),
(0x836407e60301b191c60a01cc00,[0x64115096b020,0x22291e96a003,0x1052098903c61,0x41480a34348f,0x105185896bc82,0x80a54f23843,0xa020c22625a7,0x41225a503c68],[0x1ee6b16a4a0e628c4101349c4910]),
(0x126060608989321dc8104ab6049,[0x20328eb1b1cf,0xf1a88533041,0x76a02b23989,0xe00ad2e6a0cc,0x46a1e548987,0x401a4a4721e6,0x4303dc622545,0x4795226a06c,0x1c6004433a92b,0xce004433a54b],[0x1419cd624623bd642a9bb80492,0x1ee3ac2c6a8a9418430129900612,0x1062154369dec7244102d5500a48,0x1ee6b16a0a5073148310226c0e10,0x1ee6b16a49d0310486015f902092,0x28310653a5cb7898d029fd82182,0x66b04a49c245a06e795f902482,0xa4418ed625eb70c41029bb82490,0x33ad0c6a8c20952e7929902610,0x1ee31c23229a95a18028a64c410d,0x10a3980408d8b6a4ae789c284125,0xa031d632290c0b52e78a64c4161,0x1ee6b16a4a0e6290620834c04a01,0x1aa41dcb3148c1bc410272f45101,0x1495b1af720e62806408b3805105,0x1a5189c60a54703d8b412d845109,0x1cf3a0440b1a602c6a4973805121,0x10b188060a5ec728e5692d845141,0x1ee6b16a4a0e6290620834d05801])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_7 : OK 15 L16.flatten (d15_2_7.map (fun x => x.1)) := bat_ok (by decide) d15_2_7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_8 : List (ℕ × List ℕ × List ℕ) := [
(0x1601c230c4da85a00c8c067fc00,[0x12a2b9e709802,0xe0798aa6b928,0xc22d0d09862,0x41281c922d43,0x205888371589,0x202892e1ad44,0x140714c90bce2,0x120714ca0bce2,0x1600b12e19844,0x9538223aca6],[0x10d7254f31d8158c45200f90001f,0x105625c753d613080d20e4080055,0x1ee2b1463b483104095a0f10009d,0x1c71bd05525a02304b30659800d5,0xcd7254f1158459d0100cf8c0117,0x600b1a24a8ef72ca82198a00155,0x1ee6b16a4a08311cc101736c0217,0x1ee5a8874a1853040d10e5240291,0x206b16a4a04f71cc520ee640295,0x457286b325ec4040d39089402d1,0x1ee6b16a4a08511cc100f3d40544,0x1ee430c54b483104075ab3a40a81,0x107715af3254b204031330680aa0,0x10921c4530d8e52de1035b941444,0x1ee6b16a4a0c520c4101f4681460,0x1282a9667b8ec204031364e01520,0x645a1a57b946384024b17b82291,0xa44b50a5b0cf7040311cba822d0,0x1ee6b16a4a0e628c410134cc2520,0xa4689eb199875040e4a27002841,0x14f718a8389ac584032271682881,0x1ee6b16a4a0e628c410134d82a20,0x1ee6b16a4a0e628c410134dc2c20,0x1ee3b52862cc520c41029b983050,0x107725af5b0c520403129b3430d0,0x1ee3b52862cc520c41029b343150,0x10570c8f118ea6840b626e48401d,0x1442ad86424ef70403136de8409c,0xe97b0626acc871541011e6440d4,0x18d41d4973c8312ca101a5284114,0xe00b1a24a86f72ca82198c04115,0x62331a74a88f72d0101586c4154,0xa11a1c67b52a62c02392c104215,0x1ee5a8e44a1821840d29a37c4291,0x16c724ef42883134a1019ff04294,0xa251da962c8e78408199a204311,0x1827194f424a419d610369004314,0x14d72d8f42483104073174344501,0xa87198f6a48311d6102b3cc4504,0x1ee3b4a84994b20c410330444520,0x1ee6b16a4a0e628c410134e05420]),
(0x126060608989321dc8114ab6009,[0x20794ca6ac6c,0x46a1e548987,0x56048f58daa,0x1e30082a214c9,0x60b9e35a547,0xa30d61115cf,0xa284435b9ec,0xac0354143d64,0x1ac014eb2202f],[0x1a452d09700c37b0223972800292,0x2233c8e6b1233950b02a8d40492,0x1ee3ac2c6a8a9418430129b80612,0xc218472a9ed70d0b0a5f3c2482,0x1ee634e95216601462092f7c2680,0x264384f6916c00ca93aab204061,0x20414873356a48c4f7318fc4215,0xc510ce1425cb7818d5118c04a11,0x1833a025325ca6880f59209c5015,0x1a178d4b1188c025072ba0e05021,0x181590693b905008cf6aab445108,0x1ee6b16a4a0e6290620834c45120,0xc1214e3425cb7818d5098585811]),
(0x160642c0d31a058030b01818cde,[0x60590a649d8e,0x33912e2ad46,0x56188341d6d,0xb1b12e28486,0xc2ad0d184c4,0x95386412ce1],[0x1ee6b16a4a0e3118a10134a002c4,0x1ee6b16a4a0e62840418b4a40511,0x1ee6b16a4a0e3118a10134a80a84,0x105625c753cc0111a11ae4080c15,0x18b4b5487b8e311481019b90120c,0x10d714ca21deb60403125e1c1510,0x1ca43d696b0a101cc3111ba81c03,0x169431c66bd4320407115b081c11,0x169431c76bd4311481019b001c30,0x1ee6b16a4a0e520c4101b4ac22c0,0xcf720ea491a312d81015e182884,0xcc6b9287a9652040311e5e42c03,0x1a5438e27a4c102c8353205c2c05,0x2d7292c5a1e520c47301e2c2c0c,0x1ee3b52862cc520c41029b9c3040,0x1065a9ac73ce520c41025b9030c0,0x18b335487b8e311481025b903140,0x1ee6b16a4a0e628c410134bc4150,0x1ee6b16a4a0e628c410134c84510]),
(0x819d03e30382060c38b6160300,[0x16668c414808a,0x44184065b1a8,0x645894d41801,0x16668c224a08a,0x41221ab01c6c,0x22190083316d,0x6b680814a04a],[]),
(0x1601c380c1d8a52860e006c50f8,[0x1491b9e511001,0xcc3ad0d11001,0x18b30022238ed,0x14970c850bc02],[0x1ee6b16a4a0e6284831034b00047,0x437952821d867056d02abd800c5,0x1ee6b16a4a0e62906100b4b40223,0x1ee6b16a4a0e6290620834b80229,0x1ee5a8a34a0c76044d0125200289,0x436152e21ccf5850a036b9802a1,0x436152e21ccf5850a036b9402a9,0x10b1a5c763d40684c428b3480329,0x1cf3b5845150b30861026f800528,0x1690bc64730ca29d001358ec0529,0x1ee6b1604a0c71854428b3480a29,0x227b12b19ca67110d02a9640a81,0x1ea2b9a2330694116101e34c0a88,0x227b12b19ca67110d02a9600a89,0x4361cad2190f7254102e79c0a98,0x1ea2b9a2330694116101e3280aa8,0x12a2a046391cc5bda100dcb01418,0x169231c66bc68388a1029b681450,0x1ee6b16a4a0e62906100b4d41508,0x182711af315433a50102e4d81518,0x12c2350551c4f70cc102f4481528,0x1cd23ce54a04b50cc10312981898,0xea41066289cc5bda1025b081c18,0x2241163525a53b9e60313042289,0x18b49d0a10cad23dc1018bc82298,0x1ee6b16a4a0e62906100b4ec2508,0x1653b5cf605461a50020a7fc2509,0x16c334432150a4b9e101daac2518,0x10b2a5c663c6a690e100b4d42818,0x10f71066281ac5a92111f1702881,0xa2391e86b943325610318b42888,0x2558d0649dc4635ea0084702889,0xe4615e24ad43435c101a1e42898,0xac329eb6b86438901026f802a08,0x1832b92a7ad0409cc01358ec2a09,0xe87298f6a4c520c4102f4482a18,0x62315a74a96c23dc10218942a88,0x10b2a5c663c6a690e100b4ec2c08,0x2e1b0a66ad0f3a54020a7fc2c09,0x4829dcd4bd641a98101a05c2c18,0x1ee3b52862ca620861029b683014,0x8259d4c425a62bdc100dcb03018,0x8259dac73d462a50100dc743098,0x435954c21da643dc1025b083118,0x6b608a6391c943d410365cc3418,0x1ee1a5043898d2a96101a05c3508,0xad398432310f7254102e4d83818,0xa2391e86b943325610318a43888,0xa24918a6ade33390101daac3c08,0x105625c753c43584cd0125204029,0xe971066289687858d02abd84045,0x105625c753c43584cd01241440a9,0x64619492a1e7589c1036be040c4,0xe970c466050b790ad02a9644121,0x18d4194973d622906101e34c4128,0xe970c466050b790ad02a9604129,0xe95906f2890e604ca036b984221,0xe95906f2890e604ca036b944229,0x1ee5a8a34a0c76044d0124144289,0x62399a852d8523dc10252684298,0x14d2a462611c733d610216f042a8,0x18d4194973d622906101e3284328,0x12b3a845205e3439a60313044429,0x3595ec22126729a111f1704501,0x1cf33443215683a5410318b44508,0xe8624a4185e65b5ca0084704509,0x1cf33443215683a5410318a44518,0x14d2244c28dc733d610218944528,0x8748d0a315cc5bda2081c785098,0x16d2284530dc83bd8102526850a8,0x107525ab7b8c520c410312985118,0xc57106f3894d6250102e79c5128,0x1ed2b8463910c5a54100dc745418,0x682096d3b1ca4bca1018bc85428,0x16f4248329dc26354101a1e45508]),
(0x86610be04f801802f1f469c000,[0x18b30de221420,0x83614c102c48,0x83598a10304d,0x222316503c66,0x16c114c478460],[]),
(0xb0c581e180c3b018060c0c61f8,[0x623840a7b566,0x620ade7500cd,0x43581a132547,0x2351c0233d6d],[]),
(0x8d841cf80027b194c038603300,[0x2231d4b6bca0,0x1a031d0910ca1,0xe20b565200c3,0x413bccb1a804,0x41381657a8c4,0x70b48332445,0x2232da753ca0],[]),
(0xb30381c07c3c301801f3e39c00,[0x435958123d40,0x620958b78144,0x415918333d45,0x232894b0308f,0xa4580433bd46,0x235088503d6c],[]),
(0xb30187e01ccc30180070effc00,[0x625958123d40,0x432a9e15b080,0x16a095832004d],[0x16c73c6269d460810522628800a3,0x1ac72d0720cc55244103c59c1618]),
(0x861d08ec021c108d8b401200f8,[0xe65b4412a004,0x3321426b025,0x163300222a9af,0xd32d0229c24,0x10b3b44129804,0x1003b5c510c81,0x10b69cc4124a1],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_8 : OK 15 L16.flatten (d15_2_8.map (fun x => x.1)) := bat_ok (by decide) d15_2_8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_9 : List (ℕ × List ℕ × List ℕ) := [
(0x81bd02e30380068c38f6160200,[0x430990c68085,0x22614863b460,0x411900d62cc8,0xa430c0d62841,0xa468d260b142,0xc095071b846],[]),
(0x87850cec0207980cc8f001b300,[0x168688a618024,0x415b5e428066,0x4d404c522c03,0x4122d0d0146f],[0x125419aa5b9e3110e103027c1504]),
(0x1601c270c0ca85c01c8c067fc00,[0x185191624002d,0xac190224016d,0x8362d0d09402,0x642b44b4300f,0x645b0a10204d,0x16100864730a9,0x220312e1ad44,0x2262d4e22403],[0x1ee6b16a4a04301cc52073180055,0x1ee6b16a4a0e628c410134f40550,0xa4709af198e84a9610330500a84,0x1ee6b16a4a0e620c410174d81c20,0x16a3b52873cc520c410312ac20d0,0x14d72d8f424e6204031174e02c20,0xc542d4973cec20c410369c43820,0x1277a1ab638c52040312a6f83c00]),
(0x863d09ec021c180d8b801001f8,[0x430a166601a7,0x620b588580e6,0x221992b4014d,0x6111cc803589,0xc76a04320025],[]),
(0x81bd02e30382060c38b6940220,[0xe6194414b00e,0x66948253023,0xcb0344148c8a,0xa3335ca08122,0xc51b5ca08122,0xc728d824802e,0x166181a24902a],[0x1ee6b16a4a027314831034501228,0x1ee6b02b525073148310349c2830,0x10311d265b58f728810145a03084]),
(0x863d09ec021c180d8b401000f8,[0x10b6986228024,0x430b588580e6,0x43684063a968,0x43098e8581aa],[]),
(0x160603c0d3181d8030b01818cde,[0xa661da823c03,0x835818671ca9,0x6462ce5724c0,0x35b12431dc5,0xa061da61bd04,0x8301d664b0aa,0x86bd8611ca1,0xc501da81b1e4,0xc5031e81b4e4,0x1671b12e33485,0xc50308369d68],[0x1ee6b16a4a0e6290620834fc0095,0x1ee6b16a4a0e3118a101350002c4,0x1282a9667b9a110c8c01e9d00415,0x1282a9667b9a100c8c11e9cc0435,0xa018964425a13a8cc7ba66c0515,0x1447216f6952760c41018c68051c,0x1656bd247314100c4839a2340531,0x1ee6b16a4a0e1018a418b50c0885,0x1c85bce66a58310405229a5c0ac0,0x1282a9667b9a110c8c01e9c80c15,0x1ee3b52862d4520c41019b9c0c43,0x1ee6b16a4a0e62840418b5101411,0xef511a5621c31040b498f601431,0x6b608a6391ae484087aa5cc1c11,0x14d5b1e5425c310407310f441c30,0x10d5b1ea491c1014c311cfa82884,0x1ee6b16a4a0e520c4101b5182a80,0x67688c561161021ee4aa4d82c05,0xab6b1ea4a1c100c47310fc42c0c,0x1ee6b16a4a0e520c4101b5303c00,0xc56b16a4a083104077baf4c3c01,0x1ee6b16a4a0e6290620835384015,0x1ee6b02b525073148310354c42c0,0x1ee6b16a4a0e62906208355c4415,0x89795cb52181018e31367644434,0x1ee6b16a4a0e628c410135704510,0x8379d22721466840c2ae71c4511,0x4f50d076b964614c102743c4514,0x12d7316f328e3114810235184530,0x1ee5b10651da520c410252785403,0x1ee52ce2499ac184042a18845411,0x1cc3bd485a4c3104052358b85430]),
(0x12706060a1c83a3f78803039c00,[0x89281e330447,0xa44bced1b001,0x42a58d11de3,0x8503ced1a582,0x8503c626a42c],[0x14e5bce86b12418820299c800139,0x1ee6b16a4a062398202935040889,0x1cd79d8b518a408062426c284a01,0x12f5b58a720833144101c3e05118,0x1ee6b16a4a0c520c4101f5285500]),
(0x160603c093181d8630f01800cde,[0x1a743d86100a1,0xb2312e33465,0x1a7020a60bd82,0xc5031e821dab,0x835818649cae,0xed7a0c50b002,0xc53b1e81b404,0xc501d637b088],[0x1890bc6471cc8688055ab3040055,0x1ee0b58b52507314831032bc024c,0x14d12cc3424e1015847baed00845,0x1ee6b16a4a083104073174f008c1,0xcd7a54c215c740c4102cc3c1510,0x16f334e8725852040312a6dc3880,0x18f338e86a9252040312d4e83c00,0x18f124a341cca591a103a7604114,0x1ee61d2b52083134a101a01c4244,0x1ae22cc57a0ec48c4102a6d45110,0x12d7316f3a8c3114810234385500]),
(0x9cc161e01e304306060c039df8,[0x1895204320025,0x1281a9600b44c,0x434b16153d00,0x109531a508082,0x434840b63d0a,0xa4535893010e,0x856b92a3b006,0x236090902d4f],[]),
(0x101e380203cc0307433ce060cc0,[0x6c011460aca2,0x1cc180a611c81,0xa622dc061c6a,0x642a9c05a0cc,0x41720e91bc04],[0x1ee6b16a4a02731483103508028c,0x1875992e53da31040522127c050c,0x62728a9220e66840f5b1b840851,0x883a4cb6bdc5504031322d80950,0x1cf2a1674988c68403129e940b10,0x482988b53dc3684093b1b502051]),
(0x1262606088c93a17cc10469e100,[0x69200e8139a1,0x920de23982d,0xce180225a927,0x920ce8139a1,0xe198223a92b,0x10d01cac4ac83,0x674256e69804,0x1c3019070a562],[0x1aa3110559dcc7892100cf10010f,0xc510ce1425cb7808c6a98c0018d,0x14962c87134ae40cc103ec7c0960,0xa158c893a1cf6804662ac10110d,0x2b219c72a86813c0d625f902091,0x14b33cee6b0a81a44101291c4160,0x1ee6b16a4a0e62906100b56c5120]),
(0x160a4380c6181d0644e03019cf8,[0x1875986d22005,0xab2312e30c07,0xab61060724e6,0x187598606a0a4,0x18732d0d28c04,0xab6106e3a406,0xab0106e33127,0x835b12e684a7,0x6662d0d704e5,0xc31cab40c8d,0x16061dc568c86,0xb6106e324a7],[0x87694ce10d2a7858b022bf00055,0x1ee6b16a4a0e6290620835140095,0x12801cca10565611a37bae1000d5,0x14d72d8f424a4398620835140145,0x140418e908984595a37bae100155,0x22391ac1aca04b8c87aa5600231,0x1ee6b16a4a0e620c4101739c0238,0x1ee69cc950d8b29041022ed802b0,0x1ee6b16a4a0e6214031074000431,0x1ee6b16a4a0c7290031074040449,0x14d3a48660dc2400a15bd89c0455,0xa01ac4431c29629a87bb2d80545,0x10d72d8f29d4920c410190b00554,0x1ee6b16a4a0c72900308b4040831,0x1ee6b16a4a0e62140308b4000849,0xc76912a1b100708a15bd89c0855,0x83009653998a0a5a87bb2d80895,0x1ee6b16839483524410190b008d4,0x1ed2b8e25186442d8102707c0aa0,0x1ee6b16a4a0e62904100d1540c54,0x147430a27b864335610252741107,0x1483b48373c062ad211314ec1145,0x1ee6b16a4a083104073174741405,0x1286a88c7b84158c0731646c1409,0x1ee6b16a4a0e61040520f4981421,0xc51a5cc5bc40220e15358c01445,0x16e68c86131e752501016eb41504,0x1263ac607b822635442a18581505,0x1286a8cc7b8835944101e9a01508,0x16e690a71b1e25250101ad401544,0x41615497340f1916741a1201885,0x16d7952a321837088101e56c18c4,0xa11a1c67b56011c89532c101c05,0x18d518a34916f41dc1009c4c1c44,0x483958a73ccd191610252742087,0x67411aa7b8ab019211314ec2095,0x12c0a8a26b86403d6741a1202505,0x14f6a4ab419c260c8101e56c2514,0x14d72d8f4244120c073174742805,0x14d72d8f424413980520f4982809,0x1832b9267ac88100e15358c02815,0x18d4114973d631040731646c2821,0xcd7106b6094979d01016eb42884,0x730d6973d8d089442a18582885,0xed7148b60d497890101ad402894,0x18d4194973d6520c4101e9a028a0,0x1ee6ad8951cc520c4102343c2a80,0xc30b9056bc4758089532c102c05,0x6a694cc225075bdc1009c4c2c14,0x102599ac73caa490e100dbbc3007,0x10e111a103cc72a92c1ae65c3405,0x2273488780aa31d2c1ae65c3805,0xce1308a6ade819d210163483c04,0x1871348158d2e280c87aa5604049,0x14d72d8f424833984101739c4068,0x12d718ef1a8a462c41022ed84148,0x1ee6b16a4a0e6290231035804228,0x4569dcf3290b1918102707c4508,0x12d7316f3a8833144102343c5500])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_9 : OK 15 L16.flatten (d15_2_9.map (fun x => x.1)) := bat_ok (by decide) d15_2_9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_10 : List (ℕ × List ℕ × List ℕ) := [
(0x16084380c3181d0650e0181cf1e,[0xec598ad22003,0x643016c7b8ea,0x1602312e31467,0xe0618836bd68,0xc3ac646b8c5,0x661c8343d6d,0x180598a7221a3,0xe0618ad22163,0x1603b0642b8cd,0x1a02a16c118e1],[0x1ee6b16a4a0e62906208351c0425,0x1ee6b16a4a0e6290620835200445,0x1ee6b16a4a0e628c410135240550,0x1ee6b16a4a0e628c820075200825,0x1ee6b16a4a0e628c8200751c0845,0x1ee6b16a4a0e62906208352c0885,0x1ee6b16a4a0e628c410135340aa0,0x1cf5b58620507288035260681405,0x1ee6b16a4a0e62840418b5401421,0x1ee6b16a4a0e62906100b5441504,0x1ee6b16a4a0e6290620835481805,0xa45a1a673ce950c410331fc22a0,0x1ee6b16a4a0e62840418b5502421,0x8559d2e3290d78c410332202510,0xc33d485a462090a76ba3d42805,0x1ee6b16a4a0e62840418b5582811,0xc323da75a9022840e4b34102821,0x484998e5a8ef6948100ead42884,0x873156973d8d50c410218682890,0x1246998a42caf7040311ea8828a0,0x8a694e973d8b40c4101ad8c2a80,0x2f7358b52507314831035602c10,0x1ee6b16a4a0e6290620835644045,0x1ea398ae491a86040312e6f0406c,0x12801c4a2158f584c36babcc40c5,0x1c513d0d5258459c6101a34840e4,0x1ee6b16a4a0e6290620835684145,0x128398ad511ec70c4102eb1c414c,0x18900c8d12d4573c2741a0644225,0xe66a9687b12e28c410130e8422c,0x1ee6b16a4a0e628c4101357442a0,0xa8718ef1914b1040c4b5a9c42a1,0xc4688ae1a1e76254102ee4842a4,0x1ee6b16a4a0e6290620835784425,0x1ee6b16a4a0e62906208357c4445,0x8311c05604cd5b9287aa49c4505,0x164699cf51ca960c41023064450c,0x1ee6b16a4a0e62840418b5844541,0x1ee6b16a4a0e6190011175145005,0x10958826381442b46c7ba50c5025,0x1286a8ec7b88502cc31065b45045,0x1a71a92f3148c70961020b0c5064,0x1433352561c4e4040f591e6850a1,0x1035958d49de25040e311cdc50c1,0x103325cb53cec6840520aa0c50e0,0x169515a47b8e860c41018c045103,0xe64a1aa7b8a41b00112d73c5105,0x18679d0e2356a48c4101728c5140,0x14d5992573c4c4040321dbe45141,0x12512146734ef58c81032c905144,0x1ee6b16a4a0e6290620835985405,0x1ec2384638d2a2840d42f5405421,0x14b2344638de82840e4b33cc5441,0x12c3a9e86b8c52040312d8045460,0x89414ee534cc78c4102f5705500,0x4f70da83148a4840c3aea005501,0x1ee6b16a4a0e62906100b59c5504,0xc96956e2218778c4102ad8c5540]),
(0x1262606081c91a17c814469f000,[0xa01914143c4c,0x602a90b0b982,0x42bd0d12581,0xa923d0c129a1,0xa050de25902c,0x428dac11d01,0x3214ec0ad02,0xae1a90c13d61],[0x1ee62ca941cca1b441012ee4001f,0x1cf3a0440b1a602ca3527380009d,0x1ee6b16a4a0e6290031074c40189,0x1ee6b16a4a0e62906208353c081d,0x18d52dc9398a123d03101c44089c,0x1ee6b16a4a0e628c410122300e20,0x1ee6b16a4a0e62906100b5541620,0x1495b1af720e6280831074c42085,0x28310653a5cb7880c6a9fbc2181,0x1ee6b16a4a0e62904100f56c4a10,0x1cd79d8b518a820c4102699c4a20,0x1495b1af720e628c8100b5545420,0x1495b1af720e6288610122305820]),
(0x160c038026d81d0654f80819c20,[0x647156c11c01,0x44154163846,0x832b8ec08162,0x1872986b43404,0x832b8eb12581,0x602b8eb0b582,0xac22d0700cce],[0x6041d62635462902973e9b80055,0x149234ee3158b1a04103df000628,0xca784092b8ed2218312e2f00d80,0x10d5b1e2538a61912101cf302608,0x162511e8638672a4c103536c3880,0xe020c4f485ab2a9c8331bcc4045]),
(0x130620c380cc0301403c9980cde,[0x1cc3ac6412801,0xc5a8a409862,0x14772c6413001,0x1603b98412861,0x1475b1c21a424],[0x128290ca639e311d6103660c0944,0x1cf2a8c46250311d6103660c2304]),
(0x162042c0c3181d0670b08060cde,[0xc52216c0346f,0x1862ad0368087,0xa62216c5346f,0x1802ac643b8cd,0x1601b12e29c86],[0x1ee6b16a4a0e628c410135880550,0x10962ce5534c100c447baefc0885,0x10962ce5534c3104047baf0c1881,0x872b5697b94310408331ae42881,0x1ee5352862ca730403111b00428c]),
(0x160602c023ca1d067cbc8000cc0,[0x83619cb41c05,0x83381650b0ce,0x643b8cb13001,0x168219cc3b465],[0x10962dea734c10148311c8a0244c]),
(0x160a4380c6181d0644e02819cf8,[0xec580866a0a3,0x572d4461923,0x63a0a47a98d,0xab0106e33127,0xe6231e85b405,0xe62018b7b4a8,0xe02198b434af,0x522cec48cce,0x1652312e38c06,0xc0611a82bceb,0xe06186b215a8,0x18b01dc569066,0x1603b0851b8cd,0xb2312530dc7],[0xe95906f2890e501ac306ba40055,0x1ee6b16a4a0e62906208358c0231,0x1ee6b16a4a0e62906100b5900238,0x1aa11dc563cc440d2102cf1002b8,0x68589ee310a93a9a1032e480338,0x1ee6b16a4a0e6290620835940449,0x10d72d8f29d2a20c410190dc0538,0x1ae2a8874b1e13086802dfc00549,0xc57298f69d6920c410210ac0558,0x1ee6b16a4a0e6290620075940831,0x1ee6b16a4a0e6290620835a00889,0xe95906f2890e501ac306b200891,0x1af2384530d0b38029532bdc08c9,0x1ee6b168394834a8410190d408e8,0x149321ae3898b2906103d9640a38,0x1a40b86829cc91014c5be3d40a89,0x1cc4bc4359c85329a10217800aa8,0xa26910f3a46a7016c306ba41421,0x1ee6b16a4a0e6290620835b01805,0x18f49cc56a9c820c4102cf102238,0x1cf43587524a43086102d5b42288,0x12a42d877b84130c042b55442289,0x1037144d79c865b12102ae602298,0x1e74948d40c4b331c102ae6022a8,0x16a1a0c54b08d3bdc100ade82318,0x1633352161c85700487aa5582509,0x14f6a4ab41dc260c8101a56c2518,0x1281b0ea7b965311a20835a02809,0xa26910f3a46a7016c306b202821,0x8b7a8c8394627002d6274d02881,0x16e69067309e552501032e342888,0x1ee6ad8520c415240839b2f42889,0x12672c437a0856354101d9582898,0x1e852c834984c2b5c101d95828a8,0xa7538c8690624802c5be3d42a09,0x1676bc83730462a9210217802a18,0x1476b062724a623d61022b802a88,0xc30b9056bc4758089532bdc2c09,0xe5130887b9691a9a10190d42c18,0xa712d2f4358450dc10190dc4078,0x1871348158d2e280c87aa55840c9,0x107225cb53cac10da101a56c40e8,0x1ee6b16a4a0e62906100b5b84148,0xe54906c589c65002d43dfe44149,0xe8498ae5898f191a102ab804158,0x1cd489683a8a46186103ee8c4168,0xc4688ae1a1e74a961032e484238,0x12c720855a8c76bc6100ade842a8,0x1ee6b16a4a0e62906100b5c04318,0x1281b0ea7b965311a100b5c04328,0x12c1a9e76b886088a802dfc04449,0x1a71296f3158448dc10210ac4468,0x1281b0ea7b965311a100b5b84508,0x162091cc3946a3012d43dfe44509,0xea188a87356c2192103ee8c4518,0x1626998e3a0a37912102ab804528,0x1aa114cf40ceb231c1026ee44548]),
(0x1630023038c89d065cec200401e,[0xc7401840ac62,0xb60dc7694c4,0x10e31d425a42c,0x10b60dc7694c4,0x41028e67b909],[0x1ee0a0e33156013584525f4c0055,0x1ee6b16a4a0e6094831035a40aa0,0xab7b4e9338886040312a2f00d80,0xc9629cb7b507204031148ac2450,0x1ee6ad874154920c4101b3b02a20,0xe022c4f484aa70da8331bc44015,0x1a048cc839541111eb639e884085,0x1e17358b52507314831035b4408c])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_10 : OK 15 L16.flatten (d15_2_10.map (fun x => x.1)) := bat_ok (by decide) d15_2_10 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_11 : List (ℕ × List ℕ × List ℕ) := [
(0x162642c0c3181d0640b09980cde,[0x8b1b127301c5,0x835b12e2a8e6,0x835b12e280e6,0x8b60cee2a406,0x645b8c54a987,0x8372d403992c,0x83581c92a8e6,0xb230c573467,0x60590a64a98e,0x35912e2a8e6,0xc5600646a968],[0x1463ad8e425a31148103ee00023c,0x1001188b29dee08d4d62610c0315,0x1093316f7354720c410166f0031c,0x1ee6b16a4a0e6290620835a80415,0xa61ad446b0e81040973e5840511,0x1ee6b16a4a0e530c820075a80815,0x1ee6b168394831254101907808c4,0xce7a54c2156740c4103710c1510,0x16833cea7352310405230cec1540,0x1ee6b16152507314831035d41c40,0x1ee4b58b51cc520c4102306c228c,0x1ee6b16a4a0c10148311dd142303,0xa61a5af3b1c10090a591cbc2305,0x1ec1b5287296730405209118230c,0x1ee6b16a4a0e3104062935d82841,0x1ee6b16a4a0e3118a10135e82884,0x1af72d4941cc520c4103317428c0,0x1cf519696350311c810167f44304,0x1cf519696350101c432167f04305,0x1cf51d69635052040311a5e4430c,0x14d72d8f4244521cc100f5c04314,0x1ee6b16a4a0e3118a10135fc4504,0x1ee6b16a4a0e628c410136004510,0x1ee430c75a54520c410370184540,0x169530c77b903114810370305500]),
(0x9cc1e1e01f300300060c039df8,[0x434840c53d0b,0x14042cad19d22],[0x1ea625ab3148341c410391e01780]),
(0x1226620098c89b478c40208701e,[0x10e480c119c44,0x417292533c07,0x224bdc532808],[0xa11a16c02849391c67b447400c5,0x180590a9189460a1c77b6a700185,0x1232916c028460a1c77b6a702045,0x1ed5a9c62a58720c4102312c2520,0x1ee6b16a48507314831035ac2610,0x1ee6b16a4990520c4101f5042640,0xc57296f6b12720c4102312c3120,0x1495b1af72027314831035ac5110,0x1495b1af720c520c4101f5045180]),
(0x1226620098c89b479c40808701e,[0x22339093940a,0xa07256313481,0x1004bc8d330a2,0x414bdc0328a8,0x1a028de85b124,0x22718a952007,0x84bc8d130a1],[0x183598e92914f121c1036ab401a4,0x16a61dee68868498a10129bc2124,0x1ee6b16a49d0520c4101b5042610,0x1e85992d2b1c750c410122f83120]),
(0x12706400a1c0fa3f78803039c00,[0x620b92550088,0x622040e4a8af,0x622bdc14a880],[]),
(0x122c620019c93b4fb84080001f8,[0x62719414bce0,0x4130d28381ee,0x624bdc1428c0,0x1273384320025,0x62339e102927],[0x1ee6b16a4a0e620c410175bc4520]),
(0x121c630089c83a8f58a031001f8,[0x430a8ef70106,0x430a1ca380cf,0x430a8e873cc0,0x620a12f300ea,0x625040e7a4c8],[0x1ee6b16a4a06239820292c4000e9,0x1ae7994b4b0a40806241d9d008e1,0x1ee6b16a4a0e620c410175c44a80]),
(0x122c228019c83b4fb84080001f8,[0x1260206123c45,0x43499c179c08],[0x12240c8e314ea7ac206b1b880069,0x1897a8a3689cb21c204193b82049,0x1271a08e514467ac206b1b882109,0x1ee6b16a4a0e620c410175c84520,0x14462daf3a12e3144100f52848a0,0x1495b1af71d0520c4101b5bc4c20,0x1495b1af720873144100f5285180,0x14862daf29d2e20c4101b5bc5500]),
(0x1618030c0fd8641ef0f31860000,[0x2628988180e4,0xc2094e818184,0xa60b08043847,0x222a0803bccc,0x1073300b134a1,0x41419e0610e5],[]),
(0x123c620091c93b0fb84080001f8,[0xc00a4ee41062],[]),
(0x103c620091c93b4fb84080001f8,[0x430b909500c7,0x620994e480e8,0x128019e32844d,0x1273386220025],[0x1495b1af71d0620c410175bc3220]),
(0x18581c02133801604c0f1f9b300,[0x41639e430065],[]),
(0x12186130a0cc1a87700ce003fc0,[0x6413c074302a,0x6479d026002d,0x8f128e303028,0x8f38c0c129a1,0x647a8083ac4c,0x8f19d026802c,0x10a209600b86f],[0x6833cee6ad256088102a8b84094]),
(0x18419c0216380106543869180f8,[0x660c222b5cf],[0x62414eb6b1ee229210193a01424,0x18b6bdc93290720c41015b202834]),
(0x18419c1215380106583871190f8,[0x22429804986d,0x414346a71920,0x1020052a6346e,0xc339e409ca2,0x149181015b44f,0x6079d4962165,0x1e01ad85498ea,0x414358e51809,0x414280d61923],[0x1014886503dcd590e662aad80115,0x1ee6b16a4a0e1314831035cc01c4,0x14d5a127330822bdc100eefc01c8,0x1ee6b16a4a0e6290620835d00215,0x662044a425ac79c055ba2cc0231,0x8b608662b4ea439e102731c0294,0x875b9e268ca652501032f000298,0x12853dc52184160c075b64680815,0x12863d4730c822b5c102e7580827,0x12853dc52184160c075b64640835,0x12853dc732d8520c410363a808c4,0xce410a26ad8379d2102a9c00a88,0x8d3886563d6e499410222e01188,0x8c4086d725ea398a102f3ac11c0,0x14d5a1263b06223dc1016f141288,0xe6495a852dee20c41032c001620,0x14d5a127331e520c4103af0830c0,0x1a3410a652dee104093b23304221,0x1232a0c45a9ee104076b1d544805,0x1232a0c45a9ee104076b1d344821,0x1232a0c45a9ee104076b1d244825,0xe55a548635ee20c410193404a20]),
(0xc1984f1832861e1f0031e78000,[0xcd2b128080e2,0x22600a6511ae,0xc5101ac1a024,0xa66b12708d02,0xa60818d22043,0xd2b0e8138c1,0x20288646a8cc,0xc334223b8a8],[0x1456a0ce4b16438c4103ec300a50,0x1ee6b16a4948838c4101b5b41510]),
(0x181c070280083e70c0000e39df8,[0xc53b5844b900,0xc54100c6a8e9],[0x1855b5ee5250208083399d101141]),
(0x160e038023d81d065cec201cc00,[0x6461dc530168,0x8362d06700e5,0x18b214c773460,0x83714cc11d61,0x6461dc540566,0x3290413a1cc,0x187218ab43460],[0x1ee6ad87414831292101b3c82a04]),
(0x1403838026d8c52863e300c5020,[0x2262d06710e0,0x223a16619180,0x413b00b438c3,0x10e10c850282c,0x10b098043bc4c,0x201118b2b8c8,0x1637018269c29],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_11 : OK 15 L16.flatten (d15_2_11.map (fun x => x.1)) := bat_ok (by decide) d15_2_11 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_12 : List (ℕ × List ℕ × List ℕ) := [
(0x18461c0210f801184330c080f1e,[0x1062394d61460,0xe51316f0182e,0x410316f41cae,0x640394d3a0cc,0xe013dcc59829,0x12c38022221e3,0x12e4006409da2,0x1001b58e51489],[0xea4b1a67148b78c410222f00a90,0x12c3a8cd710af584031222f02460,0x1af62d2e1994838405209b1c2830,0xee6356f225482840311a60c3090,0x18d3b9eb2292540c4101a60c4860]),
(0x107c4c0231e1c78007070001df8,[0xc5491075380d,0xa65100d42d27],[]),
(0x184c1c0211b801304661c2c19a9,[0xe060cc112dcf,0x53394d62024,0xc0604853a9cf,0x1718676ad85,0x8710622a58d,0xa335eb2a424,0x180339e728824,0x85020ce4b58a,0x1c00b1a53a0c3,0x1a5029c641029],[0x1ee6b16a4a0e6290620835e40194,0x14f4a0ce6956c1048301e3e82831,0x18b6bdc90a90731483101b082861,0x1ee6b16a4a0e6290620835ec3005,0x14d5a1242b06031de113ad683084,0x1e03882c2906d32d4943ad684228,0x66204484a8ee2b5eb6035e44310,0x66204484a8ee2b5eb6035ec4828]),
(0x18461c0210f80118136060e0c1e,[0x106710e06a983,0x830358e2a0c9,0x830358e51909],[0x1ee6b16a4a0e628c410135e01430,0x875b9ed10cac3040a4a2f003011,0xe663dcb4910d28c4102b3284830]),
(0x18419c02153801065864c81e0f8,[0x183339e711401,0xe060c8532dcf,0x6c039e7098a2,0x183018a7139e1,0x18e180223a0c5,0x41501a81b926,0x201394d620c3],[0x1ee6b16a4a0e620c410175dc1460,0x1076948a0a4cb639e3101b102864,0x8d3886563d2e5990102a2e03028,0x86688684a8ee7ad810175dc3048,0x12c12d4f435c6190a101de283060,0x16e3a0cf6152d20c4102a2e03420]),
(0x18461c0204f801384360c0e4c1e,[0x12e2a0830b402,0x832a1497340c,0x1cc4002219ca4,0x642a0ce53589,0x88195a97014c,0x64720cd2a80c],[0x1ee6b16a4a0e62840418b5dc1181,0x14d5a127330a3104047baee03081,0x6a42cef131c9690a101b1044814]),
(0x18461c0214f801385360c064c1e,[0xae620e218024,0x1892a1e218024,0x82b92313481,0x18e4140121c43,0x1857002723c43,0x456040f424ee,0x83720cd2a80c],[0x1ee6b16a4a0e620c410175e002d0,0x18b6bdc91a90731481009b442860,0x162219a32b98f3a921022f084814]),
(0x120e628084ca1a472c9019e001e,[0x100515e25982c,0x41400ef32545,0xc7785ac10d09,0xa0a1c57ac47,0x417810a494e6,0xf418e16a44c,0x140414e26382b,0x413bc0871949],[0x1cf3a044080cb2b5835273840035,0x1ee62ce94154d20c4101ae7400b3,0xad4a9ec0116e40c47306e9800b5,0x28219c72896f00d4d625f9400c5,0x2f41c462b88b035835260d40125,0x1ee6b16a4a0e520c4101ac9406c0,0x18d52dc9390cf40403115c4808b0,0x1827a925691687040730eee408b1,0x18d52dc93888f414c100dc4008b4,0x16463926414ea6840313e8580ab0,0x1ee635673214520c410272c014c0,0xc511d017b8805b5835260d42015,0x2b219c72890f00d4d6260482105,0x1cf62da941d433148100afcc2640,0x28219c72896f00d2c6a9f944205,0xc84b98b214ed5040313e85848b0,0x12d315eb1a98e120e1012d3c4a04,0xed525eb2998e20403122eec4a80,0x1857a8eb321a47040312547c4b00,0x1495b1af720e428c4101ac9450c0,0x1286ad8e79d461948100afcc5140,0x1663a9ec2a1ae2040312547c6a00]),
(0x12486080930a629990209980cde,[0x1cf3a92220023,0x14971c411bc04,0x1ee51c221a404,0x1ee49c221a804,0x14979c221b804,0xb431c22a826,0xd431212bc46],[0x1ee299844ad4d384031235882190,0x1cf62ca921947684031235884a20]),
(0x124460408989324d88104af6049,[0x1490b9e3388c0,0x1cf3292101c62,0x1491bdc611c20,0x1ee0a543388c0,0x14933dc300447],[0x1ee6b16a49c8519841022c4421c0,0x41220a3035c74a9eb61b5e44a10]),
(0x18419c12053801065860c03e0f8,[0x2240daa0192c,0x1a3124ca02c28,0x1a3128064ac28,0x2240daa6192e,0x414346a0192e,0x18d038413a0c4,0xc90282278dab,0x1261a8227b40b,0x106104036b14e],[0x86688684a8ee7aca10335dc1188]),
(0x124460408989324b88104cf6049,[0x149704433bcc0,0x12a1bdc609c40,0x1cf3044302927,0x1ee3254111c60,0x207a5871a1a6,0x1200b9a8190e6,0x2f01c666a54c],[0x14d2990459dec70c41026db02640]),
(0x184a1c0210f801304764c0c0cf8,[0x7608c37adc1,0x1c860c8513401,0xc82b583501c4,0x1c34018229c2d,0x6e031a53a0c2,0xc8714e32298d,0x854358e51809,0xc8714ec2286d,0xc8714041a98d,0x1cc00c853a0c2,0x1cc020e120c45,0x1062b58e51060,0xa80106e4b1aa],[0x12863dcb3b5433148100b5880183,0x66204484a8ee6940f5b35e40191]),
(0x817d072303800465cac271c000,[0x642b1a101847,0x83331a241420,0x41035ca19924,0x83694c20302b,0x180198e813881],[]),
(0x817d07230388046ccac271c000,[0x22694c44806a,0x222b4834980a,0x4d094c450069,0x412b58351889,0x1118837358a],[0x16e6bd4c214e8484031191ac12a0,0x1ee6b16a4a0e628c410135f41620]),
(0x142602c033d81d863cfc0000cc0,[0x8331d6c438a0,0xa61b00b3b488,0x83038cc09d62,0xa61a1603bc8c,0x183390a602d0e,0x2271c0452069,0x223b90352480,0x18429d63038c8],[]),
(0x184a1c0210f821304360c0c1cf8,[0x1c91a1a511001,0x128181aa090a2,0x854358e4980a,0x1a5429c049864,0x85401aa6192e,0x12e181a8110a1,0x3425aa12ca1,0x836a1692854e,0xe1a0e16b045,0x1aa4956041864],[0x66204484a8ee2b40f5b35ec0189,0x1ee6b16a4a0e62906100b5f002c4,0x1ee6b16a4a0e62906100b5f83044]),
(0x18419c02163801065834a900cf8,[0xe62b16f71060,0xc72bdcc58064],[0x14d5a1263b0af20c4103af143024]),
(0x184e1c0210e881185360c064c1e,[0x12e2a064101a1,0x83720cc2a80d,0x109015430b482,0x83428ad0192c,0x834340a2992e,0x18503841220e3,0x644340e498aa,0x1002b9230b482],[]),
(0x184c1c0211b8013045268d061a9,[0xc71bdcc1002b,0xc760c027adc1,0x161d051a5cf],[0x662044a415a04acef7322d00151])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_12 : OK 15 L16.flatten (d15_2_12.map (fun x => x.1)) := bat_ok (by decide) d15_2_12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_13 : List (ℕ × List ℕ × List ℕ) := [
(0x18419c02163801065438b100ce6,[0xe66106502dee,0x832b16f300ee,0xc760c8572de0,0x6429ccf0316e,0x832b166381ee,0x187039e510c81],[]),
(0x11c6700060c29cc01360a06701e,[0x644ad4c03505,0x834a96c73500,0x1cb4a0a220023,0x1095806c0a882,0x1057248312d41,0x12440c0b7158a,0xa85a422181c4],[]),
(0x1318420e4331810643b3806331e,[0x107088a6601af,0xc53b5cb12801,0xe8088cd600af,0x1a50184159d0a,0x223b58f32005,0x5335cb128e1,0x224358f31c05,0x416a0e5030cf,0xa601d4b135c1],[0x10953dc712da3230053069d80095,0x1cf3a888598a3104096b201c0541,0x1aa5a12733081015e313af2c1284,0x1aa5a0e9799831040523af341540,0x1ee6b16a4a0e3104062936602841,0x12b63dcd41cc520c410290884540,0x1ac7b8e8499431148102ecc05140,0x1aa63cce42ce310405224f285440]),
(0x1318420e43318106c0b3187b300,[0x41029061b4a4,0x1001358f31c25,0x41500ad220c3,0xa0334413a14b,0xa66a9015b840,0xc5535cb11c01,0x450dc90b162,0xd298225a907],[0x14b4258f6b8e100c45219e2c020f,0x1cf49c462a06d6116102a05c0217,0xac3b88a6a5e640c4102ed5008d0,0x18722d0f6b8c312541015e341207,0x1cf6b16a424e520403119b1c1380,0x1ee6b16a4a0e3118a10136141604,0x1ee6b16a4a0e520c4101b61c1700,0x1ee6b16a4a0e62840418b6342811,0x1ee6b16a4a0e520c4101b65428c0,0x1847a0c559d43125a103a1e85404]),
(0x81fd032303800665cac2718000,[0x4131464601ae,0x2229864601ae,0x2201549635c6],[]),
(0x1318420e5031810643b3806331e,[0x20408c561daf,0x1a02a16a110c1,0xa72c642b526,0x81358f29026,0xc56802251d0b,0x56982259d0a,0x1607286433525],[0x16c6bdc9428e310405219b900303,0xc92154e3b1e100c4d42f4bc0541,0x12c7b8e65a8a810c810375440894,0x166390ae621a95040313cfa80a90,0x10953dc4618a3104075b65d40b01,0x454254723dc0099636365641095,0x64629662b5c103c4849e05c1285,0x10973d8d52c673040520b130128c,0x433a8ad219cb63d0102736c1294,0x1a8498ee629631040523cf9012b0,0x1ee6b16a4a0e3104062936041301,0xa623c4e38da10292c5a2f301405,0xc92154e3b1e100c4d42f4c81501,0x1ee6b16a4a0e6290620836082015,0x1ee6b16a4a0e31040629363c2841,0x1076bca65918e48c4102a5f82850,0x1ee6b16a4a0e3104062936402881,0x1076bca65918e48c4102a5fc2890,0x1ee6b16a4a0e3104062936442a01,0x1ee6b16a4a0e628c410136482a10,0x1ee6b16a4a0e520c4101b6504540,0x16153d0e625a520c47300fd45083,0x12a7b90730c410156c235aac5085,0x10931d4b73d8520c410370e8508c,0xc72150d4b9e100c4a5b322c5101,0x16643c8e61da310409514fb85401]),
(0x10f0401e860f070e60183039df8,[0x430a9a97810c,0x62505096340f,0x4150cc87b52c,0xa45b9ec3a806,0x43005097a9ac,0xa472d4c33c07],[0x1cf624c5189043a9610374f0002b,0x10953ca4081c7330625b6a040229,0x1aa5a1ee188e9080a4332f340239,0x1462a50b690203b86263d0e40289,0x10b714ef2182053123135da8028b,0x16f7314d49862080a441d8c80299,0x10511c895b8cd1b02053f0f402a9,0x1eb6b8e62918a081231226e40823,0x856a54c59c2033c624387b40a89,0x1aa5a1e618927080a463af281421,0x1aa5a1ee080e929862232f2c2229,0x10b534c54b8833b04103d1582288,0x8571d0c4a820698625be6f02289,0x1ab41d8f538c520c410266a02298,0x12c7b883434c72ac4102915022a8,0x1ee6b16a41cc520c410276582380,0x1097358f188a43982052cc542381,0x1ee6b16a3152820c4101f65c23a0,0x1ee6b16a398a4188204a36642a01,0x16e43d49290e6189a10327882a03,0xc753d6918820620a46ba1482a09,0x1ae43d8b3154920c4101d54c2a18,0x1ec51d6d424c520c4103a6a02a80,0xce4b54b61c62080a443c8082a81,0xa64b56853c8361c410391582a88,0x1eb6b8e629188080624aa6e44221,0x10953cc5081c43b0625b68fc4229,0x12b63d07315ae20c410290c44238,0x1673292c18820438a46bcda44a09,0x1cf6b1493150720c4102dd784a18,0x1ac7b928188e62902052ece05401]),
(0x18419c12153801065838b101cf8,[0x2240dcc49c0a,0x6079d492896c,0x22425c051da3,0xe01b165091e2,0x414258351c0d,0x14900da15a04f,0x1120ec4b86d,0x224810d3b943],[0x1ee6b16a4944138c0441b5ec0149,0x1ee6b16a4a0e62906100b60c0194,0x1ee6b16a4a0e6290620836100215,0x1ee6b16a4a0e62906100b6180294,0x8c4086e6a56f398a102b3ac02a4,0x86688694298b79ca103b5dc02b0,0x6273547418ab231e10250dc0847,0x603254c5b5cf11d052056080855,0x12853dc532c43610e10365f00894,0x12853dc63acac20c4103640008a4,0x62625415b5cf218083960380a09,0xe64b1aa42c4f2906103ac1c0aa0,0x4f4002e19964635253aadb01109,0x44380261adee2a50c6aac441209,0x1893996853c4d2906103ac7442a0,0xe32a9246adee1040c3214fc4845,0x16a0948c6a5ee320e31008104854,0x10e69de53284361161026a2c4884]),
(0x1318420e503182194083e060cde,[0x83680a67a548,0x9239ec31c65,0xa1990d72c85,0x64700aa4b4cc,0xa62292e02c6d,0xd229e828866,0x60690c54254f,0xa60116a1b9a9,0x5338835a927],[0x1285a9ec734a101cc3111e2c128c,0x1ee6b16a4a0e1018a418b62c2205,0x1ee6b16a4a0e3104062936302601,0x1ee6b16a4a0e520c4101b6382680,0x10f230a63ad43104096ba1c82a01,0x12b7b904394cc6840312ac3c4150])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_13 : OK 15 L16.flatten (d15_2_13.map (fun x => x.1)) := bat_ok (by decide) d15_2_13 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_14 : List (ℕ × List ℕ × List ℕ) := [
(0x1330401e263302309887c039df8,[0xe64b9aa22c05,0xa47250c3bc06,0x42b9ec3a126,0xc03a56a239a5,0x854b9ec3a006,0x85039ec3a506,0x850250c339e7,0xe60256a2b9a4,0xc77256a23405,0xc7039aa2a564,0xa5b5c6124e3,0xc7a12513883],[0x1ee6b16a4a0e62902018b6200029,0x10953ce620dcd28961032824002b,0x643bd464a1c22b0205b695800a9,0xe41990f4a8a27356103281800ab,0x1ee6b16a4a0e62902018b6240129,0x1ee6b16a4a0e62906100b628012b,0x1686a4af3286471c201310100229,0x1ab7944e198896290101e73c022b,0x1462a5af42c2071c622310000309,0x1ab7948e498626290101e750030b,0x1462a5af42c6471c20130ffc0329,0xe41990f4a8ac708205b69580429,0x643bd464a1cd28961032818042b,0x14838869218ad5b0207b996404a9,0x1a85bd49315c7190201310100829,0x1eb6b8c51898a2250101e73c082b,0xa653d69435c7080622310000921,0x1eb6b8c54918a1890101e7500923,0xa653d69435c719020130ffc0929,0x1ec59dcd524c520c410210f40a07,0x1662a98449c20435e3138a680a0b,0x1893916a3150d081e3138a680a23,0x1273086c220ab6a8207b9d640a29,0x1ea4a1c659c62290206363ac0b01,0x12a7b907698a41898102e3ac0b03,0x854b5475a062330207badf00b09,0x12521d0d5a8cc188207badf00b21,0x1494186f21cac708205b69581029,0x10953ce620dcd28961032818102b,0xc551dc97b0646a02012f3601129,0xa6735495a0833b04103cf741168,0x16d620a621dc9188207aa7b01321,0x1af72d2c5188341c41015d781360,0x10b29da25198448c207b8e141429,0x18b49de572883698410210d81468,0x1095b1aa73ce62902018b6242029,0x1095b1aa73ce62906100b628202b,0x1cf624c72a9a81902012f36020a9,0x14b424ad338ec20c4103cf7420b8,0x1ee6b16a4a0c72142010f6202129,0x1686a4af3282071c622310002209,0xc9215ee5b4626290101e750220b,0x1686a4af3286471c20130ffc2229,0x1aa4b1c77ac62080a43217f42301,0x1ee6b16a4a0a4188e101b6682303,0x1686a4af3282071c62230ff82309,0x1aa4b1c77aca6080622217f02321,0x10b5352e61c833144103d0f02360,0x18f71d49298646a02012f3602429,0x10b535c9314833b04103cf742468,0x1ee6b16a4a0c520c4101f66c2480,0x106525eb6b8a4188203b2cf02481,0xcb439e7524a418981035ab42483,0x1ee6b16a4a083398410176702488,0x1e641dc46246259420536eb02489,0x1ec4a16e3b483314410290602498,0x1ae7a90c4ace620c4101767024a0,0x106791276396518820536eb024a1,0x1057b9a34996c5104101d10824a8,0x12c7b9a83acc520c4102906024e0,0xe42a1866adc9188207aa7b02621,0xca4adcc7b48341c41015d782660,0x1a85bd49315c7080622310002821,0x89339a55bd8a1890101e7502823,0x1a85bd49315c719020130ffc2829,0xa4399686b062724207aa7b02889,0x12a331ab7b90720c41015d782898,0x1cf59dac52420188a43217f42901,0x1ae7a90c4ac62290e101b6682903,0x1cf59dac52420298622217f02909,0x14b438ed624c520c4103d0f02918,0x1a85bd49315c708062230ff82921,0x1cb399e8524a4188206363ac2a01,0xcd439e7524a41898102e3ac2a03,0x10b5352729062330207badf02a09,0x14b41c8d2a4cc188207badf02a21,0x1cd53d874a0c520c4102e6b02b00,0x1af5a5c76282029062322b082b01,0x1cd53d854a08331c4102e6ac2b08,0x189415cf6a8c720c4102e6ac2b20,0x10953ce620dc22b0205b69584029,0x1494186f21ca273561032818402b,0x1aa3090759523610207b8e1440a9,0x1ee515875a5a620c410210d840b8,0x145325877b9a81902012f3604129,0x1c62a50d5a8ec20c4103cf744138,0x18d598e821462724207aa7b04909,0x1cf6b0cb5250720c41015d784918,0xc4188e9428ad5b0207b99645029,0x169429ec734833144101f66c5100,0x1cd7a54b320a4188203b2cf05101,0x12a7b907598a418981035ab45103,0x1095b1aa73c83398410176705108,0x12c71d0433c6259420536eb05109,0x1a75a12e63c83314410290605118,0x169429ec734e620c410176705120,0x1cc491e73216518820536eb05121,0xc96b9e32a16c5104101d1085128,0x1676b9e8624c520c410290605160]),
(0x1228620082c8ba175080c03ec20,[0x224906e7a8a0,0x22710650212a,0x412906943dc0,0x22480851a1cf],[]),
(0x1780401c3e07c1f0c7c70001df8,[0xa6239e8500e9,0xa6710e853c09,0xe823dc6100a1,0xa4339e750509,0xc4014e8539e9,0xc42b9e70250a],[0x1ee69ccc5948a188204a364c0119,0x1aa58c4e4a1e7080a43310ec0159,0x1ea4b9a52040b398624328040419,0xc941d8312dca290206bf0f00459,0x1095a98520c4103ce66b8cd004c9,0x1ea4b9a74040b290623328000519,0x16c78c495148d3982043b0e01119,0x16c718a83906d5244103cce41318,0x1ee6b1673148a188204a36a41419,0x1ee6a928398a20808362f6d020c1,0x1ee6a928398a2081841af6d420c3,0x1cf6a5031148102ce6530c4820c9,0x1ee69ccb614831282042764c2109,0x1ee69ccc59483129210236d8210b,0x1cf618ad42542080833ad0602141,0xeb4106e52582081a62be6fc2143,0x1cf6148d4254101c6232d05c2149,0x1af7254311cc1020a45b30c82409,0x1ee6b16731483129210236dc240b,0x1ee6b1673292520c410236e02440,0x18d721262bce2080835ab65c2441,0xea4a1c62bd82081641b765c2443,0x1af538e62ad841a04102513c2448,0x10b524e3119a5230207bae002449,0x1af538e62ad8820c410251382458,0x1af639473250520c4102d12024c0,0x12f5a98629062081076b8e9824c1,0x12c5a9e6290683b441038e9c24c8,0x1af72967414810246233323c2509,0x1ee6b16a4a0e520c4101b6f02540,0x14f718e8634a2080834af6702541,0x12c7a1a63b8a41ac410291602548,0x12c5a9c6290683b44103cdc02708,0x1ee6a5073316520c4102b7042c40,0x18d718a83bd22080835ab6582c41,0x1ee6ad4941cc520c410336f42cc0,0x1695106e618a2081077b5d782d01,0x14d71ccb63d02080a41a76e02d40,0xef7358b5250520c4101b7082f00,0x1cd78c4941cc102ca453114c40c9,0x10950c4f59481034e663a7884109,0x16d60c4e41cc5229e1026940410b,0x1aa58c4c79cc9080a443b6644119,0x1ee5250d59cc520c410310b44138,0x1ac50c49399652202073c7a44149,0x1ee6a928398a41b04102f7105008,0x1ed70c4731489428205b2cec5009,0x1ed70c473148942961032ce8500b,0x1ee6a928398ac20c4102f7145018,0x1ae79cc94040b188a462b6b05019,0x1ae7a50b51cc2080a41b36885038,0x12a718ab620e41bc410351305108,0x1aa594894040313ce663ad545109,0x12c718aa5906d41c4103ce985118,0x18b718a83906a4b44103cd805308]),
(0x184a1c0210f80130472787060f8,[0xc710de10316e,0x6e331a809402,0x1cc38c8512001,0x41618e37adc0,0xc7608617adc0,0x2219ccc5bdc0,0x41198ec03dcb,0x4161cc302dcf],[]),
(0x180e1c0210f801185333a70301e,[0x1c561cc220023,0x4161cc502dcf,0x2229ccc03dcb,0x834358e4940a,0x412b16073cc7,0xc76040272de5],[0x66204484956c035477bb5e40145,0x1446b9e862ca748c410193e40a30]),
(0x1099c2338009991e4f8c8183300,[0x22335c901ca8,0x223b5c919804,0xe819041601af,0x416a126200a3,0x1a00a0642bc46,0x1a20a126180a4,0x2201cc91b5c4],[0x167520c9639e311481035bd45140]),
(0x111e700013ca1f00433cf800cc0,[0xa622d4c3b460,0x8333967004aa,0x6432dc7008ac,0x16021d8611461],[]),
(0x180a1c0210f8213043238f060f8,[0xc71040e5b06f,0xe61040f72d83,0x1cf0304141cc4,0x6f02c41498ea,0xc71040362dcf,0xa02392d38d0c,0x1a050d055b926],[0x12c51d0d72de33148100b3ec0158,0x124320e55b86f5358100b3ec12a0,0xab510cd625ee41c61009a041c10,0x12853dc419982594e1036a282054,0x1275b9e530c4c51101036a283024,0x18e20daf415663a841026c8c4148,0x1823b46a2a0cb23dc1026c8c42a0,0x16222143625ee398a1035bd84540,0x1653a9064b1cf20c41035bd848a0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_14 : OK 15 L16.flatten (d15_2_14.map (fun x => x.1)) := bat_ok (by decide) d15_2_14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_15 : List (ℕ × List ℕ × List ℕ) := [
(0x10f0486201df04ce00070ec61f8,[0xe6520616b849,0xc7505281b9a2,0x1aa4808533d07,0x10d0248532967],[0x10953ca4189c732c20636a1c0229,0x1ee6b0a41896a3212101f660022b,0x1a961d6818946290207bb4380239,0x1ea4a0a471c20330625b69dc0289,0x1cf6352b3a0622902032acc00299,0xa249887535681b02073f07802a9,0x12c7b8e6434a4080625a90ec02e1,0x1aa5a0a418927330207baf041229,0x1ee6b128398a4080625ab6641261,0x1ee6b16a290624a02039b6844209,0x1cf524e6290204358312e948420b,0x12a7b988080e6188a46ae9084219,0x10953ca4189c732c20636a104229,0x1ee6b16a398a4188204a36905201,0x1ee6b16a398a4189210236945203,0x1ac7b8e6080a4428624aecd45209,0x1e87358b524c520c4101d5845218,0x1eb6b9073158920c4102a6f45220,0x10963ce62914b080626ba7bc5221,0x1a763d4b20dc542441018d005228]),
(0x10f0580201df00ce18070ec61f8,[0x14e31c4340029,0x1a0428ab33d27],[0x10953d66189c729020636a200621,0x1ea4a18671c62080a45b69e00681,0x1ee6b0c41894b29c204a36602029,0x10b534c449c202bc6263af402089,0x1ee6b164525073144100f6782818,0x1ee6b16a398a4188204a367c4601,0x18d73d28290e6080625ab6945201,0x1eb6b9073158920c4102a6fc5220,0x1e87358b524c520c4101d5885600]),
(0x11e050020e3e000e38380e39df8,[0x12a69c625b828,0xe84adc56988a],[0x1ee6b165229231202039b6742049,0x10953cc311dcc080a46aea202059,0x1ee5b1aa4948101c6241b6742109,0x10933d4770c452358102ea20210b,0x12c7b888698e312c202ab3902149,0x10b534e9710662b04103d06021c8,0x10b3b5441a5c2080c563d0602341,0xef7358b5250520c4101b68823c0,0x1ae63d2b51cc520c410216582807,0x1ee6b16731483128204a368c2809,0x1cf4254101cc522d83135abc280b,0x1cf525073040c188a45b5abc2819,0x1ae4bd8732d42080a41a16582838,0x1e77358b5250520c4101b6985400]),
(0x703a61e1e0003c1e0183039df8,[0x43685095300b,0x221b58a4a160,0x436856a43009,0x20609235b50a,0x4160d6a43409],[0x1ee6b0a41896a4a02039b6800829,0x127598620814f4358523b248082b,0x1af638202912a188e642f2640839,0x1ed638a4080624a8e642f2640869,0x109398a47ac62530206ba7740889,0x10a31ca45bc624b9a1032778088b,0x106224205b8ed2b06253f12408a9,0x169430622914e080e66bcd9009a1,0x128399eb2914c188206ba7740a21,0x14831d6f2912e189a10327780a23,0xc82256e080ac3b46253f1240a29,0x10a3aca6690204b86263ceec0a89,0x1483ada42992e0806263ceec0aa1,0x12b430a418820538e66bcd900e09]),
(0x10784c03030f87803c031860cde,[0x60590a6625cf,0xe06a0222b946,0xe06a0c513921,0xd4244a2bce6,0xa0499071b9a4,0xa6700643a568,0x57188342567],[0x1ee6b16a4a0e3118a101369c0344,0x1ec5a4e8335c5204031290640b40,0x62591ee604063a1a92ab4341015,0x1ee6b16a48c48384062936ac1411,0x1285a9ed7148100c473330dc1430,0x62291ee61961021a93ab4482045,0x4b21d0678d402b58e0a60ec2055,0xab7b928391a312981018e942074,0x10e6254b69cc100c4523ed5420c3,0xad52d897040440c4779aeb020d1,0x2f7358b52507314831036b020f0,0x1ee6b16a4a0e3118a10136b42244,0x1ee6b16a4a0e1018a418b6b82245,0x1cf6354858c453040921ecb42411,0x1cf6a96c4148930c4101f20c2413,0xc743cad58402728834b19c82415,0xe64a1ee6a965204031330e82443,0x87534c570c4102d8f4274d42445,0xc47b867688ac5840a4a2e482451,0xea7b92c599a520c41020f902470,0xe873d8a6996101483125f742843,0x14d4398b7a481014c311f18c2844,0x4821d6678d21031ae2aaf802845,0x1cf4256c6840731483129abc2a03,0x1ee6b16a49483120e101b6cc2a04,0x8629dee6840312d28629c682a05,0x1ee6292869cc520c4102f1482a0c,0x873216a61521035c313ea4c2a44,0x1cf6a96c3a5010148311b1f82c03,0x1ee6b16a49483120e101b6ec4304,0x18d7b94941cc520c4102dd3c4b00,0x1ee6b16a49483120e101b6f85104,0xcc3adae784084948312acf45110,0x1e17358b52507314831036fc5300,0x1ee6b16a49483120e101b7005404,0xec339ab78c484840522b1805410]),
(0xf0066001e003bc1e0183039df8,[0x620b5cb48148,0x620b5e95010b,0x236896a401c9,0x610096a4b5c8],[0x1e47358b525073144100f6a01980,0x1075bd2c6a88331441039e581a80,0x8f7354962cc541c4100f6a01e00,0x1cd7b083315075244102ceb06007,0x10d5b0a4080624b8e653e9706009,0x1ec724e6290626ad01029e2c600b,0x1a85b0202912e188e653e9706021,0x18f724a4399ab18901029e2c6023,0x1ed638620812a3a0a432f2486029]),
(0x703c61e1800c3c1e0183039df8,[0x18d0896348148,0x4168d285b00a,0x2260d6a4b408,0x1ac10d095002b,0x231358a02169,0x620b1aa02169],[0x128399eb2914c188206ba7780a21,0x10931ca47ac62530206ba7781089,0x14f42c202912d188e663b2642821,0x1ea5a0a4080624b4e663b2645009]),
(0xe060c3c0cde078030301e7b300,[0x31118b53429,0x416006432565,0x160130c51b824,0x411816c4988a],[0x1ee68c410316a4a0e62936a80055,0x1697840638c4a621a523a7080117,0x1ee68c4c5a928398a10136bc0154,0x1ee6b16312921020e62936c00445,0x1ee6b16312928398a10136c40454,0x14869967604097148313ccc00513,0x1493bc8533963104086b36480541,0x16e7a087614cd504031273ec0550,0x1ee6b16522923120e101b6c81444,0x1ee6ad4941cc520c410336e43c00,0x1ed51cc520c4b63901025e2c4017,0x1ee0b58b52507314831036e84033,0x14d59cc87840c4948313b1304113,0x1cd60c473148102d4943cdc84303,0x1cd7ad4520c4730409433254600c]),
(0x1228620083c8ba1f5080d03de00,[0x149139e401823,0x620910f4814e,0x62090ae7812a,0x2313dc402548,0x430a92443dc0],[]),
(0xbc03e021800c00e0778f039df8,[0x1ac424625802a],[0x16f730a44a9a60806241e77808a1,0x149419eb188ed080a463a7700a21,0x1eb638a44a8206986241e7781089,0x12a321eb188203b4a463a7701209,0x16c424e60806253ca47351103009,0x1cf6918b315075244100d1683018,0x1a773c83524c562c4102115c3088,0x18b4a0e60814f188a47351104821,0x1ee2358b3154941c4100d1684860,0xed7b8835258b3144102115c48a0]),
(0x11e0501e0e26060038380e39df8,[0x620b58a5812f,0x107700864acaa],[0x1ea4a0ee30c4522c206366800909,0x1aa5a0e41a5c2080c563d15c1441,0x1ee69d8b5250520c4101b6f414c0,0x18d53dcb398a41a041024c7c2908,0x1cf6b0eb5250520c4101964c2b00,0x1ee6b16941cc520c4102b70c7000]),
(0x81fd07230380046ccbc0798000,[0x41298645018d,0x861890c680a1,0x831140d32c2c,0xa33090468181,0x25208cd0286c],[]),
(0x126460408989724dc8104ab4241,[0x1c4324023a061,0x664804e7a881,0x664882e7a880],[0x1ee6b16a4a0e628083105e800861])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_15 : OK 15 L16.flatten (d15_2_15.map (fun x => x.1)) := bat_ok (by decide) d15_2_15 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_16 : List (ℕ × List ℕ × List ℕ) := [
(0x1228622081c8ba0f5088c07de00,[0x8f028683044c,0x2243ca32240a,0x10403d6c129a3,0x1e4029ac120c3,0x14403d6c1a0c2,0x2353dc222408,0x10a010615bc4c,0x8f020cc129a3,0x104029ac13d63,0x144020cc1bd62],[0x1ae79d6c51883114204a12b80891,0x18219de67348b514204a12b82a01,0xce79c6c1348b514204a12b84901,0x14e6b10f4996321c4101448c4a88]),
(0x10f8480f030f83873c001860cde,[0xa64b9a8180e4,0xe86a54228026,0xa67256440067,0xe84b5c6080a2,0x1074b4222a806,0xce494643ac08,0x226a9270310f,0x6472d2563cc0,0x1093b5c6100a1,0xce2a56440067,0x1a83a54228026,0x1c50186442567,0x127435c608ca2,0xa9718281b4e4,0x1a7020412a546],[0x14961c61234a0409c65bd5d40155,0x1cf524cd58c41030874168381105,0x1eb5258d70405220e311a6541107,0xe64a1cd5040520c4f5b32b4110d,0x14822ce548402699cc1bdcbc1115,0x167329cd78c4102125230da41134,0x1aa5a1ec30c493840523af441610,0x12a7b9a65840311d0c2168382105,0x10931dae5148103d631332b42107,0x12a5bdac7148100c4839a654210d,0x164428a7489a10306673dcbc2145,0x1463adae78403114884b0da421c1,0x10b5358f324e31148103af442640,0x1ee6b0e831483104095ab6842901,0x1ee6b12b41cc52040312b67c2903,0x1cf634a720c41019484aecc82905,0x1ec4a0a622963104076ba7b82941,0x18d73d0730c452256102b6845104,0x1ac7b8e5204031212652ecc85105,0x18d73d694148730c4102b67c510c,0x10963cc520c4a59da103a7b85114]),
(0x1264604088c87a47c81046bd200,[0x224986e0288f,0x3225680b5c2,0x227186903c8a],[0x1ee6b16a4a0e628024189e800095,0xe84b88a1b0a233d61036820218c]),
(0xc3849c1601c041e000f1e7bfc0,[0x641040c7b5ca,0x821840e53d8d,0x232080a73dac],[0x1eb639aa41cc520c410251b05400]),
(0x1238620082ca5a177080c802de0,[0xee0244128c86,0x417a92023868,0x4123ce950c08,0x41228ee78c08],[0x14e7ad2d40d8731481009c642164]),
(0x817d0b2303800265cac271c000,[0x412b1a471860,0x412b58349880,0x83331a241420,0x221940d62486,0x1a00992a22c43],[]),
(0x1264605088c95a4fcc10469c200,[0x414980e7a883,0x89338613a040,0x41018af22869],[0x1ee6b16a4a0e62144100efc4016c,0xc510ce1425cb7900c6a9880018d,0x1a04158e13c6722c26526864110d,0x1ee6b16a4a0e62888100f3505104]),
(0x1264405088c97a4fcc10469c200,[0x6e49041400c7,0xc910dc479c20,0x464840e7a883,0x69200c26bc28],[0x81325e501d8b50c48736a94040d,0x182598e9221cf6946102ab745104]),
(0x817d0b234380026dcac071c000,[0x8c28c4139808,0xd0992a1ac44,0x184194c238028,0x60310415b588,0x833090c0940d,0xc2144143867,0x642b00239828],[0x1676bd855388830c41024aa80aa0,0x1ee6b16a4a0e620c410175f428a0,0x16c31caa4a1ae2040313eca848a0]),
(0x122c628081ca3a4f7880b0001f8,[0x430bce9500c8,0x437840a4b906,0x411bdc032548],[0x1ee6b16a4a0a720c4101b5c45120]),
(0x1138700083cc62998033e01b300,[0x2270145230c8],[]),
(0x1238622081ca3a1f6880e001fc0,[0x430bce94008a,0x43091c9400ef,0x437840a4b904,0x6209148381e9,0x620bce452120],[0x1ee6b16a4a0e62904100f7205108]),
(0x11166040c0c61966c0b019e001e,[0x83329ac72ca0,0x143611692b806,0x64629a5580c9,0x1c53290220023,0x183510a65b409,0xa2988313981,0x1404b86411961],[0x1ee6ad87314831040a4a2efc0b01,0x1cf5b1a62a0e450c410273282680]),
(0x1119f000c306611ec083619b300,[0xa6129ac02c2e,0x22029043386c,0xa6131ca6a420,0xa66292013961,0x83721270bc02],[0x1ee6ad873148312921022f0c0b04]),
(0x1506460300c284c18063a66701e,[0x22718a763d40,0x41714c703d4b,0x14b730a30a482],[]),
(0x11c1c03304cc67001c60a07fc00,[0x41215090386b,0x490a0a45006e,0xa25840e22583,0x414a0a372c8a,0x41700ab4118a],[0x1ee6b16a4a0e628c410137182150]),
(0x12784c020cde06060c0c1e7b300,[0x1820b9e428066,0xc5700e812961,0xa61012a6202e,0x417306433c05,0x41639e332485,0x22281cc510c9],[0xc8534a311dc1031644bdecc2045]),
(0x11c1c07300cc67001c60a07fc00,[0x414a0a47006a,0x22580a46246e,0x414a0a372c8a,0xa020c226a56f,0x9120837342a,0x4102d2470cac,0x41701286114b,0xb115cc19c24,0x41491c302d05],[0x1ee6b16a4a0e62840418b71c0151,0x1a94156a239e760c4101af4c0c13,0xc8534853b98b78c41025ecc1310]),
(0x1506444300c284c18063a66701e,[0xae5002222ce3,0xac5806412921,0xc72d030a482,0x1c06282221cc3],[0x20228a71ad2f709a8331b4c0215,0x1421b569430af704043993cc0311,0x8a080e54bc6b720c26b1b4c0415,0x6d5092b2bd0c710e10193cc0454,0xe97344a42dec184062929c00b01,0x1a53290c5a4ef20c4103a2f40b20,0x1ee69cc55b0831040a4a2f140d01,0x14e5b08579da6484031235e01320,0x1a77b8a620d6c12921022f142244,0x1cd3a5427b10b198a10129c02444,0xca695883bd692040313a2f424c0,0x1ee6b16a4a0e60948310372828a0,0x181580c74b94f68c4522127c2940,0x16c538a4699e748c410235e044c0]),
(0x1079cc030c1e01860f0f1863300,[0xc53a041481ca,0xe828549134ce,0xae0986c42c47],[]),
(0x105e700023d81d863cf00060cc0,[0x8343986080a2,0x1c20a12450067,0xa6231c801c6b,0x1003b82229146,0x1c3010222a126],[0x1ee6b16a4a02731483103724050c,0xe4729ac32ca100c4f42662408c1])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_16 : OK 15 L16.flatten (d15_2_16.map (fun x => x.1)) := bat_ok (by decide) d15_2_16 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_17 : List (ℕ × List ℕ × List ℕ) := [
(0x150e460304c304c18063a66701e,[0x8c1ad4e400a9,0x1656392408062,0x145730e218024,0x8362d4503928,0x1c51296c00c27,0x2e1296531d80,0xac22d4e48860,0xac5b92410061,0x227296530187,0x4171d6053ca6,0x64615095356e,0x22714c763d4b],[]),
(0x105e700023ca1d067cbc8000cc0,[0x643984e2a00b,0x861940c3ad0e,0x83039850a0c2,0xa6230eb03468],[]),
(0x1047f00038ca85c01f8f2067000,[0x412398829860,0x41231c859860,0x480b98438066,0x641158b73420],[]),
(0x1803ae009e033f0e0078f0001f8,[0x4100d283b546,0xe6700851bd62,0x853ad4f730c0,0x43404c74b94d],[0xe6731ed188a442c205251a80269,0x168731ed290e6188205251b44261]),
(0x1803ae0198033b0e1878f0001f8,[0x620a9c7400c9,0x4100d28329a7,0xc7701651bc82,0x625052833407,0x62404c74b94d],[0x1ee52d8d39820188a4424fc40661,0x14d5a506188203bca463ad6c3009,0x1ee52d8d39820188a4424f444261,0x1ee6b16a4a0e620c4101772c42a0,0x1ee4358b524c520c4101c25c4660]),
(0x1076700023c89d065cec201cc00,[0x64720a238026,0x8343986100e1,0x642b96711801,0x64400e60ad82,0x8e1a0a238026,0x881b987100c1,0x8343987100c1,0x22715034bc80],[0x124595e8539866840311cfd0205c,0x1ae33ca459d095040313309422a0]),
(0x183c380061cdc30f47008001df8,[0x128039e330445,0xc42b9404b507,0xc52352e580ea,0x434840f3b10e],[0x18653d2e6a16520c4101d6603840]),
(0x189c230181f1c18100c00e39df8,[0xc523569381c8,0xa67100d5212b,0x857194069d69],[]),
(0x107c0c1cfe1e3f8e00000001df8,[0x10a3a4a610083,0xc523948580ec,0x435040f43527,0xc53900e4b10a,0x4148ce80354f],[]),
(0x18079202400782e18f00007bfc0,[0x444858302dc8,0x446850372560],[]),
(0x180396621e2c000f9f60c039c00,[0x434840d2b904,0x85600413a466,0x4148c88030ad],[]),
(0x182194c243238107b340980331e,[0x41320ed4b8a0,0xa61352742c20,0xc568960424e1,0x224352501cce,0xa64a1600b5e2,0xc50b52802c47],[0x1232a0c103584589e7539d240055,0x1232a0c103584589e7539d540115,0xc55b9ec6a88311d210229e80147,0x1232a0c103584589e7539d340155,0x12853dc628c4101d845b66600905,0x1653a90f231a930c41039c0c1290,0x1286bdcc31d431040522da703280,0x1053bdc9231a658403129d084290,0x1ee6b16a4a027314831037344980,0x1ee5a50c31d45204031366345280]),
(0x181397024625000fc72031c01f8,[0x430b52770106,0x430a1c6481a7,0x620a1873012d,0x433840c6b928,0x6209ccd60109,0x6209dc043589,0x850292f72d86,0x4170d273218d],[0x18a439e7325ab20c41015d107080]),
(0x18119702c0260046931c18e701e,[0x18d714c11a044,0x18d2b84121803,0x22321803952d,0x41418ad3b809,0xc2b9e412861,0x22325a8614ee,0xe8480c25b42f,0x20118ae4b588,0x2230107625ae,0x2233528014ee],[0x12853dcc398ab204031365f80b20,0x1ee6b1651a541010c241f6101045,0x1ee6b1651a548110c101f6181064,0x1ee6b1651a928110c101f60c10a4,0xcf610a75a9c9404031376481260,0x12d4114e31cac7840312f5001490,0x14d5a1272906c119e103aef03024,0x1ee6b16a4a0e628c410137303220,0x1c86892a22c662840763f5444091,0x497b905618eb5040323759c4811,0x10e69dec598a310404526a284901]),
(0xce04b0103107c470030611b3c0,[0x222254873460,0x64121c902c2a,0x12a411a238023],[]),
(0xc16507030e600465faf2104000,[0x64114cc03427,0x83118ac43420,0x83289ac39801],[]),
(0xc0e483118531700106cb40404d,[0xe65844f1a9c0,0xe65882f229c0,0x623900a5b4c5,0x1ca33c400a4e8,0x1e671d011280b],[]),
(0xce04b0101d05c5100346940ee0,[0x4159de34a808,0x1ca1bc0129046,0x224ac803bdc8,0x2258d077a80e],[0x1ee6b16152507314831037382d00]),
(0x18039662862c000f8760c0ffc00,[0x124414437802b,0x624040d23925,0x430a5854008d,0x432040c438a9,0x105225835844f],[]),
(0x18139702c025000ec73831c01f8,[0x430a1cd480c7,0x620b5273010e,0x18d7002329c44,0x620a1c6481a7,0x433840c4392d,0x1c80b52712c66],[0x1ee6998b5250520c4101f72c14c0,0x1e532d874352e20c41029d107080]),
(0x1076704023d81d065cec201cc00,[0x64398ab4018e,0x643a0a070986,0x8343987114c1,0x6441c41315cc,0xec218ab03468,0x643b1c8284cb,0x83280ec12161,0x6443987080c2,0x871b1c8280cb,0xe4198ab70188,0x8341c20615c6,0x3290ec12161,0x64721660b0e2,0x82382232867],[0x14b3a0c54b08d70c4103ede8001f,0x148725a45b0e62840f10dff0041d,0x12c23cab71d0d5040311b3d0051c,0x1ae33ca459d096040312b0940aa0,0x1ee6948838d6c1292101b3e82144,0x1ee6b16a4a0e60948310374c22a0,0x1cc6990a49de52040312eba848a0]),
(0xc0e483518931700106db404045,[0xe65bc611280e,0x871ad4628820,0xe62296103c62,0x1a01b1482a424,0x8309da03154b],[]),
(0xc0ec83118931700116db404005,[0x16119d8533880,0x16521d8103862,0xa609d6470860,0x1c459d8530022],[]),
(0xce04b1100d07c5900306140fc0,[0x1031254723420,0x6809c8953440,0x2241c8a58069],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_17 : OK 15 L16.flatten (d15_2_17.map (fun x => x.1)) := bat_ok (by decide) d15_2_17 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_18 : List (ℕ × List ℕ × List ℕ) := [
(0xdc0460d0300f8a66360a067000,[0x83424415140b,0x83115097a820,0x83289490a00f,0x22215097b460,0x105189400b489],[0x1ee6b16a4a0e628c410137381310]),
(0xc0dc82d19132700106bb804006,[0x41214c76016d,0x14b31c221808f,0x22590ac33407,0x415110d33007],[]),
(0xc16487110d21f20204fd884c00,[0x41229672bc60,0x22781457110b,0x47584037288f,0x2221cab03c6a,0x4a094e44006f],[0x16e69dea610c848403115acc4340]),
(0x1898130202e604610bc0163ade0,[0x1c90302230c85,0x1837002233d2a,0x64125e173160,0x41610697adc0,0x224906c5bdc0],[0x66204450290b4b5877ba2c800a5,0x1a942ca650c8e3898103d0102924]),
(0x188c118221e3053107e00039df8,[0x626040942dcf,0x148280c763c8e,0x1c0625451b482],[0x1a942ca6510203b86263d0c82889,0x12853dcb398622902063636c2a81,0x1ee6b16a4a0c520c4101f73c4a80]),
(0xc09c82d19130700142bae44220,[0x6732c017144f,0x4b08c802b0c7,0x18728c4170169,0x7198417296f,0x6b094c763840],[]),
(0xc1e483110d21f00301fd880c00,[0x411ad4703c85,0x6411cab51820,0xe512c0e21823],[0x16e69dea610c828403125acc2460]),
(0xc09c82d191307100467a644300,[0x6a2182279c08,0xcc1802242c8e,0x411ac07614c4,0x14c2340149448,0xe0598a17284f,0x2201c8628d4b],[0x18b31503524e473da100aca82c04,0x1ee6858b52507314831035f44260]),
(0xc16487110d21f00205c5f040c0,[0x4121ccb53860,0x6412d4731420,0x14b111e701423,0x64588a70a806,0x830ad473144d],[0x1ee6b16a4a0e628c410137444450]),
(0xc16487110d28700204ff800cc0,[0x6412d470142c,0x8311d8b51820,0x14b111e019427,0x18722c011b846],[0x1ee6b16a4a0e628c410137402460,0x1cf6a8ec4a16530c410137404450]),
(0xc09c83d181227101063ae45200,[0x661296703c24,0x14c234c248028,0x221b5652300a,0x1441b5e912001,0x4119c8a299ab,0x18a010414b4c8,0x1832852d59002],[0x1ee6b16a4a0e1310a31037401114,0x10530ce9635ea591c100b7444244]),
(0xc09c83d181327101067a644300,[0x6a110e66bc20,0x2219160530cd,0xca190e278028,0x4119da03154b],[]),
(0xc09c83d181327101067ae44200,[0x143110e66bc20,0x41191606b0ca,0x4138c0659145,0x41199aa3808b,0x22198ab530e4],[]),
(0xc16407d30061e26ccac2104c00,[0x41395044806f,0x4548407691ea,0x412b5ea20123,0xa2384034b48f,0x2221da542460,0x412b4e352089,0x414940d3914f],[]),
(0xc0bc82d181307101427a664200,[0x61130c06ac85,0x4168d4461805,0xd131441a425,0x18d010a148c48,0x4328614344f,0x222806c591a7,0x80689030998a,0x41018ab50ce4],[0x1ee6b16a4a0e62906100b74800ac,0x16e69dea610c3424a1009acc1910,0x1041bd6d32989708a101c2f45404]),
(0xc0bc82d181307081063a645220,[0x14c1b40149048,0x6c035c909502,0x18a2342248c08,0x645342243009,0xa010d676b82c,0x6c015090b5c2,0x36144171da9,0x4100d65530ed],[]),
(0xc0bc83d181307101063ae45200,[0x221b144581a5,0x411b56550184,0x1a3110ac52420,0x221b0e52016d],[]),
(0xc0bc83d181307101067ae44200,[0x43090ea680cc,0x430ac8029987,0x620954061dab,0x14c6906248028,0x432040c52da6,0x620b0e52016d],[]),
(0xc09c83d18132700102fae44200,[0x2222d4301ccc,0x221a966010ed,0x6609c8a03c4b],[]),
(0xc0bc82d18130700142fa664200,[0x23110ac32da0,0x415948c03467,0x411900d3298b,0x22190ac301ab,0xb398a178c4e,0xb094c763843],[]),
(0x183c160201ecc4c01f070e39c00,[0x1a83a48552cc0,0xa4701a6120e1],[0x1ee6b16839862080a45277343019]),
(0xc0bc82d18130708102ba645220,[0x18728d614804e,0x18a1b44149008,0x41030e520d6d,0x6c01509135c1,0x18a0344148c88,0x18a68c8148048,0x220106d3298b],[0x1ee6b16a4a0e62906100b7500344,0x1ee6b16a4a027314831037441888,0x1e8330a14b9476ac831037442c10]),
(0xc0bc83d18130700102bae45200,[0x6112dac01487,0x411b14d2808b,0x221adac28087,0x221b0e568164,0x41235630158a],[]),
(0xc09c82d19134700146bae04220,[0x2258c86280ec,0x162384a323006,0xeb098a303844,0x6732c017944e],[]),
(0x1033c86260033f0e6078f0001f8,[0x430b94938106,0x620b9a7400c9,0x62704c743409,0x856ad4f33007,0x23009096b947,0x23139483a4c0,0x2270d2832807,0x43004e6539a9],[0x16f4a9ae3148341c41030e981207,0x12a7b8e618820430a45b68681209,0xcb73d8d290203a543122a0c120b,0x1aa7b98b29020188e6426af01219,0x12a7b8c5080883b0625b685c1229,0xcb215aa7246243c203b34e41289,0x1ee6b164525073144100f76c2460,0x1684a9e569ccc20c41039e0c24a0,0x1cb4258d29020188e653e94c5201,0x12d72d8a398201890523cf445203,0x1aa7b98b188203a0a4326aa85209,0x1cb3258d3a020188a453e9485281])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_18 : OK 15 L16.flatten (d15_2_18.map (fun x => x.1)) := bat_ok (by decide) d15_2_18 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_19 : List (ℕ × List ℕ × List ℕ) := [
(0x130c401ee023c00e601f3e39c00,[0xeb339a548088,0x118885629af,0xc75b9a548088,0xe602ca4439a9],[0x16a7350f398a4188204b0cc80619,0x12d72d0f398a408062628f442219,0x10f6b98b314835244101d12c2618,0x1ea5b12e3148341c41034d683c00,0x1497b906188ec080a45b5e605021,0x16e7b1a441cc55244100f7785060]),
(0x187c1c0201f6007007c70001df8,[0xc5690093b14e,0xc5511074b9a0,0xc40354572507],[]),
(0x1a1c2c0031c7c78007070001df8,[0xa4429c6034e9,0xa64900d42d47],[]),
(0xfc07e07e0e3b8fc7000001df8,[0xa432928584ec,0xe8225a228c26,0x14b6b0e4798ae,0x1ae53ce258c2c,0x1cd7858a19162],[0x12838c417b9a62918b50161001c7,0x410148341cca4bd8b6b960c01c9,0x107308202906a4bdac5b914001cb,0x41020e62906d62d497b914001d9,0x620a5077b9ac5a8c520161001f8,0xa41ad4f10409438e66b37540209,0x4102d4e29069431a733f688020b,0xa41ad4f1040e4a0e66b37580219,0xa41ad4f1040e4a1a733375c021b,0x4101ccd5a9e520d287337540241,0x4101ccd5a9e520dc94337580243,0x41018af525a41b1075bb6d40249,0x410292b20d883b9e62b7714024b,0x41018af525ac20d075bb6d00259,0x41020eb20d8d525e62ba704025b,0xa41a92f62da83984103960c0278,0xa419ccd725020816a7b375802c1,0x4101ccc7ad4520dc943775402c3,0x41020eb6106a4b4c57bb6d002c9,0x410292b610683b9e62b771002cb,0x410292f6b16520d0733914002f8,0x41039282906b53ce66b37580609,0x41039282906b53da733375c060b,0xa41bd6a1040e4a0e66377540619,0x410396a2906c4a1a733f698061b,0xa41b4e65a9c20812863f6880641,0x41034e65a9e520dc943375c0643,0x4103cc541dc41b1495b77140649,0x4103d4941dc62b5841af778064b,0x4103cc541dcc20d495b77100659,0x1073358b525e520c410391400678,0xa41b4e6725020816a7b375c06c1,0xa41b4e672d420818943f69806c3,0x4103cc56a9241b1075ba70406c9,0xc523dcd4a0ec5a8620816100e38,0x16a7948310407335287337541009,0x16a7948310407335c9433758100b,0x16a708202906d3992863f6881019,0x16a794831040d399c943375c101b,0x1497948362da20810733960c1047,0xe6688205a9e9438a41b37541048,0xc578820525a83ac8363b6d41049,0xc578820525a83ad841bb6d0104b,0xe6688205a9ee4a0a41b37581058,0x1495882020d8f315077377141059,0x1075882020d8f315aa4ba704105b,0x149788206b168398a41b914010c7,0xe6694837250b53c4103375810c8,0x10758820610662bd496bb6d010c9,0xe6608207ad4e4a0a41b775410d8,0x149588206106f3150773771010d9,0x1496906c104062bd075bb6d41209,0x83620ee1040a4ade62b7714120b,0x1077106c1040f315495b77141219,0x107718ad1040f525841af778121b,0x16a7a50e399a2080a41b37541240,0x1496a0eb315e20808363b6d41241,0x1496a0eb315e2081841bb6d01243,0x1075a92d315e41b04103b6d41248,0xe67948e189a10312852f7681249,0x1286840c189c52296733f11c124b,0x1075a92d315ec20c4103b6d01258,0x206250d189cb398a453f11c1259,0x16a7250c69cc520c4103f68812c0,0x1077292b798a20808363771412c1,0x1077292b798a2081841b771012c3,0x1495a0ee798a41b04103771412c8,0x206148a59cc3139286bf11c12c9,0x1495a0ee798ac20c4103771012d8,0x1496b083104062bd075bb6d01609,0x8363549104083ade62ba704160b,0x107730831040f315495b77101619,0x16a7b928399a2080a41b37581640,0x8363cc552562081077377141641,0x8363cc541d62081aa4ba7041643,0xc57b08341d6a4b44103b6d01648,0x6272ce608189434a453f11c1649,0x16a7b92869cc2080a41b375c16c0,0x107730837a922080c56af77816c1,0x1075b549798a41b04103a70416c8,0x1497a0e61040c5b4a41b960c1e08,0x1497948341ccd62c410391401e18,0x1c940820290673356a7b37583009,0x1eb5148310407331c9437754300b,0x1c9408202906d3996a7b375c3019,0x1cb508202906d3998943f698301b,0x1ac5a0e6525e2080a41b91403047,0x1a7314835a9c94304103f6883048,0x1e62882041dca4ac836377143049,0x1e62882041dca4ad841b7710304b,0x1a7308205a9ee4a0a41b375c3058,0x1ea4882041dcc20cc56af7783059,0x1a7314837250b53c4103375c30c8,0x1e6288206a9283ac8363a70430c9,0x1a73148372d4c4a04103f69830d8,0x1841a92d104083acc57bb6d03209,0x1841a0ee1040a4ade62b7710320b,0x1aa4906c1040f315075ba7043219,0x1c942d4f399a520c410337583240,0x184198af41d62081496bb6d03241,0x1e62906c525683b8410377143248,0x16730c4e08185229286bf11c3249,0x1e62906c41d6d5244103a7043258,0x1c942d4f69cc520c4103375c32c0,0x1aa4a0eb798a20808363a70432c1,0x1841a0ee7a9262b44102f77832c8,0x1eb5392839982080a41b77543640,0x1841bcc552562081077377103641,0x1e62b083525683b8410377103648,0x1cb5312869cc520c4103f69836c0,0x1ac594831040a4bd073391403e08,0x1ee698a44a0e31058b5016107007,0x1073292f1040520d8b6b960c7201,0xa41a92f41cc2081ac5b91407203,0xa41b58b10408399497b91407601,0x1ee6b16a1882941cc52016107e00]),
(0x43c261fe000003e1f78f039c00,[0x856986273027,0x2200d092b1ed,0x18f4a0015886a,0x61408857b589,0x411b1e92a904,0x4100c857b1a9,0x23608854b408],[0x10a5b0620812e290e66bf0c80839,0x8f7358b3154941c4100d6180878,0x1ee6b0a45a9281882039b76008a1,0x1ee6b0835a9283984101776408a8,0x10b224206194e2b4623bdf8c08a9,0x1ee6b0c55a8834a04101f77408e8,0xe84998f0806252ca46bb6740a09,0x1ee6b16a291281882039b77c0a21,0x18f3b9a8188a64a82022ef400a29,0x1ee6b16a4a083398410177800a88,0xe95a18f29820510626bb6600a89,0x1a75a8a643dc9080622335d80aa1,0x1ee6b16a4a0e62904100f7840aa8,0x10a5a5cc08062290e67b5d200b81,0x1ee2358b525073144100f7880f80]),
(0xc30261de000c03e1f78f039c00,[0x18f424435002b,0x62784854b408,0x430bda540089,0x62005282bd8d],[0x14b4a0e61898d080a47bb6dc1821,0x16c735e82902039862526a204209,0x1ee3b14b424836944101b7804288,0x1af7118b3154941c4100d6546018,0xee428c55bc834b4410337746088]),
(0x2079c313c3e000033331e7b300,[0xe07a0c54adca,0x3690224ad8a,0xe33c4c434a7,0xc134ce23c23,0x1608c51adc4,0xa6700e812de1,0xa671c417ad88,0xa07190712de1,0x416006432da5,0x2260c042adae,0x20608832ada6,0x22600a66adc4],[0x2d7b98b50c4522507301630040f,0x18d3bdc3114864254102ee000417,0x1ee6b16941cc520c4102b7680433,0xc7735e10310312965225f8c0445,0x1277998103963121a522b4e80447,0x1cd31de10296523103125f8c0454,0x1ee6b16102928398a418b7700455,0xef635c3125410148642ee000471,0x1e649d81021a52396312b4e80474,0x1ee0b58b5250730c4520163004f0,0xad59d4e4840878c462333900511,0x1ca635e74040b214c312704c0514,0x1672b54e4840610c887b338c0515,0x18d729e7414c31040b22704c0541,0xc7735e32310102965125f880545,0xad59d4e48c887840613338c0551,0x1cd31de32296513101025f880554,0x1a732d43121e103925231d140744,0x1ee6b16312928398a101378c0854,0x1ee6b16a48c48384062937900911,0x1ac7b963118a10292839378c2045,0x1ee6b16a20c47404053277902111,0x1ee6b16522923120e101b7982844,0x1a733dc52296100c4c4276683041,0x1a63ad41021e5239231334443044,0x16661da8794831040e4aa9e03101,0x1e67358a594810212311f77c3104,0xcf69dc520c4c429610276684814,0xeb6994103923121e52334444844,0x187599a87840e4948312a9e04910,0x1cd7998a5a1231148101f77c4940,0x10f6a5c730c4522d8102b6dc5804,0x1ee6b16a49cc520c410237ac5900,0x1a943dc732d8100c4522b6dc7040,0x1ac7b96a48c4101cc52237ac7100,0x1ee6b02b52507314831037b07800]),
(0xc03f8007800c0ce671f3ec6000,[0x620b9a530087,0x61708853b406,0x43004c72b984,0x43004e66b985],[0x14b4a1cc188a4080e67b5d3c1a01,0x1e673020434a449c625ab4442089,0x1cd7b08341d493144102f2d06018,0x1cd5b0c520d0979c4102b7746028])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_19 : OK 15 L16.flatten (d15_2_19.map (fun x => x.1)) := bat_ok (by decide) d15_2_19 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_20 : List (ℕ × List ℕ × List ℕ) := [
(0xa01dc003c3e001833331e7b300,[0x1820b9a428066,0x1c033c4c410a7,0x41639a430065,0xc571c417ad88,0x181008642b9a6],[0xa43214e68c4f584093b37300911,0x2c73dab50c49414873036e41403,0x8c499e1021a3138e55ab5fc2045,0xa43214e60c4b784074b77302111,0x10d4a8ec794c31040b23b6402141,0x1e671d81035052254312f4e86044,0x14f721610352521cc3131e30604c,0x1cd61de102d4429923121f8c6054,0x1e872d895040730c452370e4610c,0x1cb3b1ea4840d214c31235006114,0x1e471d85335031254102f4e46144,0x18f7352732d4311481020dc8680c,0x16f731431148d31d01024f906814,0x14e6ade521cc9404031336b06830,0xc762dc31354523d010265e46844]),
(0xc03d8607803c0ce671f3e00000,[0x62095c7200cd,0x43099a570087,0x2238ca473406],[0x1ed7314941c833144102d2904078]),
(0x183c061f800f003e1f183039c00,[0x430b5e928104,0x23689092bc04,0x4368509281e4],[0x1cd7b0203992a2906242de3011a1,0x1cf6994962d0720c4101529011e0,0x1ee6b16a398a4188204a37944a01]),
(0x113c401ee023c40e0067ce001f8,[0xab239a7400c9,0x8532d4e6a0e0,0x8e014e64ad48],[0xe87b8cb290206b0625259740269,0x1cb4254f290203986263694c2261]),
(0xde03c0101c1c180070771c1df8,[0x107031c25046d,0x14903566410ac],[0x149398887158313c206af7900149,0x1ca635e9398a20808342e6fc0d01,0x1a77b98b5250520c4101b75c0f00,0x1cf6b1462a4e41a04102e6fc3048,0x1ac73ce942d42080a419b75c30c0,0x1ec735673250520c4102b70c5800]),
(0x9839c1d3039c000c0c071c1df8,[0x1205a8622b424,0x2258d2a43407,0x620054942dac],[0x16a3a0c1025c523c626b377c0449,0x16a320a76a5e41b8410337800548,0x1ee3b58b5250520c4101b7a444c0,0x1ee5316d31d0520c4102779c4540]),
(0x983d01e3021c600c0c071c1df8,[0x620b1aa38128,0x436850753169,0x610090753169],[0x18b4a90100c47334a47bb6d81409,0x1ee6b16a4a0e520c4101b79c2940,0x1ee6b0eb5250520c4101b7a02b00]),
(0x983d01e3019c780000071c1df8,[0x614094963407,0x623840c4ad0a,0x6240549034ec],[0x1495a0c311d81038a46bf0540349,0x1cf6b1673250520c4102b7a023c0]),
(0x20f887c9e1c3f000078f039c00,[0x430a9a928104,0x16a2146238026,0x62505092b404,0x23008856a969,0x61508854ac08],[0xa64bc8c71d0d188205ab5d802a1,0x16a418834bcee2b44103378402a8,0x1497b58839862080a472f7ac1c01,0x18f5a54818820290e66bb67c3401,0x18f52ced424837144101b72c4288,0x1ee6b08b525073144100f7cc4380]),
(0x4179331c8f80020cc9c469c000,[0x831316601c25,0x41218ac5b860,0x83608e62ac01,0x413288371569,0x413314e19524,0x646190712da1],[0x1ee6b16a4a0e628c410137c02860]),
(0x41b93c1c1f80010f0a80e78200,[0x430b166200ae,0x62094864818b,0x430b120215c6,0x430adc930145,0xc310614384d,0x411a4cb500ae],[]),
(0x51984cc43c863e1c0001e7b300,[0xc561c414254d,0xc5600e8525a2,0x2250cc55a584,0x5618416a548,0x1802a90d138c1,0x3590227a54e,0x20508c55a584,0xa0618e8125a1,0xc5600e80a5a2,0x1508832a566,0x41500642a566,0x1400b08b33845,0xa0618223a548],[0x1ee6b16a4a0e1018a418b7a80145,0x1ee5a9ac498a41a0e100b7a80154,0x1ee6b16a4a0e62906100b7b40254,0x1ee5a9ac49061020e628b7b40845,0x10d3aca4519831040973f5340c41,0x1287b56c70c410148732ad540e03,0x10d290eb504097198313f5341214,0x1285b1ed7148730c4102ad541a30,0x107635c93040520c4b53f0e81e01,0x1077258d30c4b5040523f0e81e10,0x1cc2b5675040f40c443273902a11,0x1ee6b16a4a0e3118a10137c82a44,0x1af3990a594831040e4b0d702e01,0x1cd4994f58c4521d01032cd42e04,0x1af428e65840e49483130d703a10,0x1cd53d2659d0100c45232cd43a40,0x1cc6bd4b28c4101cc94132b03e00]),
(0x433899d81f003c0181f3ec6000,[0xc74314168c49,0x2200cc72b144,0x613088552d87,0xe660528129a3,0x4160dc53ac86,0x4100ce65b145,0x61008853ad86],[0xa6791cc4346249c205ab4400889,0x1072a4823396a1b0206bf05008a9,0xe86996c72462290207aa80008e1,0x12a7a1cd080e6188a45b30e41819,0x1ee6b16a20d28398410177b81828,0x107724c40816a2b0626bf0b81829,0x12a7a1ae18820398a45b30e01861,0x16a3112371da54304103f78418a8,0x1c96a18b290e6188207aa9082819,0x10d7998e08127290625ab44c2821,0xed7a16e08144298626274082829,0x1ec5b9493a062080a43377002881,0xc7515ab7242043c622334d82889,0xec5a9af299c9188202226f828a1,0x18d72dea3150720c410272cc3818,0x1ee6b16a20d28398410177c43828]),
(0x3f81fcfc1f87e00f0f1e00000,[0x83088c7600ab,0x640898d28167,0x61208a7620cd,0x82184c56acec,0xa609c8348048,0x2222cc56206d,0x2220dab3b986,0x221958b3b886],[0x18b41dca4bc41018a41b77880483,0x18b720ea4b441010662bf7880c83,0x1ed290620816a61cc94396582013,0x1ee290620818b525073356582033,0x1ee290694344102d473337a42083,0x18f104062ad496a0e41bb6782093,0x1ee41d8a4b441018a41af7cc2483]),
(0x71c5f000fce380e073871c0000,[0x43005092bce6,0x6208085499cf],[0x14962c8341de62b8410343e0004f,0x18b524e8291e3138203343d40249,0x1ee6b0415a928398a41837bc6007]),
(0x863cce30001f87ec7c771c0000,[0x856984350029,0x4d08cc540087,0x62684a640087,0x853342249c6a,0x411b4863a4a8,0x430b5c730105,0xa6235e908143,0x221b5c722d06,0x856996a13d21,0x1a11110732c65,0x1a43054912ca3,0xa66912a0bc02,0x2268ce82b806],[0x12f60c4e321a522c203a9d141149,0x12a431e100c47334a45bb68c1409]),
(0x18038ce33001f87ec7c771c0000,[0xad2184350029,0xc4694624802a,0x864942d50c4f,0x436848571cc0,0xc5235e908142,0x866944153c69,0xa43244179daa,0xa4305491ada2,0xa4335e91ad42,0x1a4305491aca2],[0x1ac73d273148a1882042e2080419,0x16c6a5e520c4a39901039abc041b,0x1ec721a3118e9080a45ab4240459,0x16c6a5c520c473282043dabc1409,0x1ac73d673148312901026208140b,0x16c6a5c6290683a84103da7c1708,0x16e7a50d61cc2080a41aad0c3007,0x14b4bdc4198a2081883b521c3403,0x1cd7a0e62a922080835b0ce44039,0x1ca40c410258b290e66bf0a44059,0x1ac73d273148a1882042e1dc4419])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_20 : OK 15 L16.flatten (d15_2_20.map (fun x => x.1)) := bat_ok (by decide) d15_2_20 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_21 : List (ℕ × List ℕ × List ℕ) := [
(0x3fa78381c0c3f1f8070e00000,[0x4309dc53008c,0x4130c85638e0,0x620b98b28144],[]),
(0x447bc012cc38098b3738003300,[0x414188e29c0b,0x1c13888332005,0x1077086428026,0x2271d03010a6,0x1027040433065,0x22220ee0146c,0x1071388333425],[0x1eb431cd3988a48c410177c02190]),
(0x883c8e030163bf100000001df8,[0xa6490e86280d,0x83a8c50bc83],[]),
(0xa0d89e0981c1f000478a819c20,[0x1ab115c323020,0x226b8a340169,0x2268c854816e,0x4d0b8a302568,0x226b8804a163,0xab034ec11061],[]),
(0xa31886c861f0608001b2ec5020,[0x225b0ed28c04,0xc33b5424802e,0x41598a43a80d,0x1a732d2e10101,0x6601c2273549,0x1aa01c4149868],[0xa7331cb6a88943c6100b45004a8,0xaa4bdc369c864316100b4503c00]),
(0xa07898c941c66200063a667000,[0x2b688cc21c03,0x6d591c812401,0x3290224b54e,0x20288643ad4c,0x15088332ca7,0x351022434a9,0x1a41ad2e08102,0x411816d2b08a,0x51a9c913c81,0x836a0404a96e,0x64101ab2b82a,0x640150913941],[0x1ee2b48c5a92838c4101b7d01540]),
(0xa36098c84d8e7000063a60401e,[0x16a398a410061,0x836b8eb49408,0x644354671c09,0x14b29c6411801,0x1a01ad0e33087,0xc551c640ac02,0x834354601d2e],[]),
(0x46393e1c1f9c000c0c00001df8,[0xa459949381e8],[]),
(0xa6600fc0cde1e063c3c6180000,[0xe81012a1b424,0x41200a643c67,0x1203a8416bd0e,0x52182263c6b,0x83580a638988,0xe86ad49185c4,0x3090e82ac46,0x70a08353449],[0xaa4bdcd390c86040312f4500550,0xaf729286040d390c312f4501114]),
(0x26393e1c1f9c000c0c00001df8,[0x85599493bc08,0xa659107501a9,0x230092a3adc8,0xc4594e04b50a],[]),
(0x433a66187f003c1e0070ec6000,[0x2258c857300a,0x62095cb60144,0x432056a038ac,0x43504a47018b],[]),
(0xa0f898c981c67001063a667000,[0x16d10d8523820,0x415b085381a6,0x646b84540169,0x412154069c6b,0x16d111802b823],[]),
(0xa07e1c040107ce100b09e03fc0,[0x23208e05a9ae,0x640896e3812d],[]),
(0x186010318c2662070fc0611b3c0,[0x412250d7b860,0x414b4cc201c3,0x226240f690ce,0x226a5047006c,0x49784033348c],[]),
(0x198010c1233980864c83e00331e,[0x22038cd61d48,0x2229d4d038cf],[0x10e5312b7b4c31148101f5b43140]),
(0x198010c1233980860fc06663300,[0x1cf1850c11c80],[]),
(0x1980103024d8e0e023c0581801e,[0x1ee3158202027],[0xec4a82e33d6d40c4520127c2070]),
(0x1980107138386006d093187fc00,[0xa20bda44006c,0x22235e553060,0xa27846463408,0x222bda44286c,0x11350c215ca,0x222bda301188,0x2203085435ee,0xa00bc8342c4c],[0x432a4c43a18d5bdc1029cd41054,0x1ee6b16a4a0e628c410137dc1850,0x8c3a0af52d2d70c4101a1c81910]),
(0x1980107134386006e093187fc00,[0x412bd4460068,0x22794834280c,0x22215af53060,0x41601e57110d,0x12890c539e4,0x22600af68d0e,0x41534a373080,0x128883635e8,0x50bc6442c4c],[0x1ee6b16a4a0e62840418b7d40251,0x1ee6b16a4a0e628c410137d80690,0x16231ca47a1ac08d4e0260d04025]),
(0x186010198c242a110ec06149b41,[0x2c4b9e66a880,0x12c010a66b9e2,0x1ee4980162885,0xf488c51ad84,0x1804b84d29c86,0x4068d8943c87,0x4120c0f6ad28,0x1ee4b02d2a886],[]),
(0x18601019886632110ec16141b41,[0xa46240f708cd,0x1ee330014a885,0x1cf618050a924,0x253280e59d8f,0x1cf3300522921,0xa46240d789c6,0x806242f68cce,0xa13280b71dec,0xe611414a0cd,0xf3052450d8b],[0x1ee6b16a4a0e6290620837f42089,0xb53127299cd410620bef7c2250,0x1cf599a950c4c285072037f4400d,0x1604b54538c4c404ce23ef7c4112]),
(0x1860101d8c261a110bc02941ee0,[0x978c8263425,0x32bceb4894c,0xf58cc512541,0x1e71ad2151845,0x923da160c46],[0x1ee398a20ad0a1900d625ea404a1,0x6d7b1c72992b4284101355404a8,0x1ee6b16a4a0e62906100b7e01054,0x1ee6b16a4a0e62906100b7e41844,0x44694ee7b16a4a06101b40c1904,0x14d430a311deb238c10273c83044,0x1ee6b16a4a0e62906100b7e83050,0x472b10a5b52673c8100f71c40a8,0x12473da512d0c31d4100eb804107,0xe47a561128ae419a060e09c4115,0x1ee6b16a4a0e6290620837ec4421,0x1ee59cc41b1482b4410272ec4428,0x1ee6b16a4a0e6290620837f04905,0x1ee518e4285a962d03101a404914]),
(0x1301a4c3b0007a610cc0679b300,[0x4d0a5c430065,0x8372da238028,0x224b56333885,0x416a5c430065,0x75a08363dca,0xa049822629af,0xd0a4c51bc44,0x1c022c4142867],[0x1ae3bca44b1683040312b4783050]),
(0x11821181253b00069883c0c50f8,[0x226a98e38c06,0x4169d8030dea,0x1e34002229d8b,0x1ee430012b444,0x221b8ea63408,0x410350c339e7,0x4d004c7629ee,0x41039ec1b50a,0xc720412bc64,0xe6029e24b42b,0x6d7092a61c01],[0xc760c482916d53dc1025ec85050])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_21 : OK 15 L16.flatten (d15_2_21.map (fun x => x.1)) := bat_ok (by decide) d15_2_21 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_22 : List (ℕ × List ℕ × List ℕ) := [
(0x1860101d8c261a110fc06960ec0,[0x12323da260026,0x1e3498402ac8c,0x647a40c134c1,0xcc4bdc02a883,0xcf1b16522809,0x8068dcc09922,0x12478c0163446,0x604bc412ac86,0x1e048c4132c85],[0x12773da5221666086102a8c00154,0x1ee6b16a4a0e62906100b7f840a8,0x1ee6b16a4a0e62906100b7fc4888]),
(0x1860101d8c223a110fc06940ec0,[0x8903da160c46,0x41191606a1e9,0x1e048c4132c85,0x411b5e402127,0x411b4043a12b,0x1e9010a610d81],[0x1cf610653356a488e1022ee00154,0xa74a14b238cc689e100f5541054,0x643156e7a987409a10272e81114,0xc55b1ae7a8874a04100e4d8412c]),
(0x1860101d89261a110bc06160fc0,[0x12c219ae1940f,0x6f4802262c86,0xcc7a54403865,0xcf1b16a21409,0x1864bdc302885,0x2200da47a12b,0x804b4616204e,0x607ac823202a],[0xec7292f2888b6990100f29400ac,0xaf4adcc3888a6a0c100f294088c,0x12a599ae7a0ec2888100f7e80a84,0x1ee6b16a4a0e62904100f7e820a8,0xcf4adcc4044a01ca32372804111]),
(0x198011c133398006cc0f661b300,[0x8363dc240027,0x6c790413b808,0x8c1bdc240027,0x647b16708102,0x837b168138e1,0x8303ce813161,0x8f1b16708102,0x41639e30288d],[0xed4ad0f530c31148103b5a4060c,0xce4b16d3a1e520403129b442980,0x1cf6a12c59cc520c4102accc3880,0xe263564498a37a901039aac4017,0xe46356f498a312901039a4c4207,0xeb731e9434c31148102b3304680,0x1cd510a95b0c74040313cfd04813,0x14e2b4863a12f58c410335cc4850,0x1867b50772d4101483126d005803,0x1ee6b16a4a0e520c4101b8085840,0x16d7a5c7321831148102b7285880]),
(0x1860101d8d261a110bc06940ee0,[0xa67a92c5b860,0xcc7a54503864,0x1e3480c50ad82,0xcc2a54f0106e,0x650292c399eb,0x67948c53923,0x1e3480cc0a8a2,0x12f180cc090a2,0x1e01a4cc110a1,0x5198ea7b96c,0x6f02d8609542],[0x14f43985134e93116100e7140154,0x14548c8b6b1e23b8c102260c1c20,0x49721a530d6f21d8102b10440a8,0x454ad061a9ec3b9a10135c04107,0x169394c3209e86b98a0058fc4115,0x202346641d426256573d5604125,0x1ee59cc41b1482b4410272f04428,0x18039904089cd2bd635256084905,0xc471d0b1954d6244103ec345a00]),
(0x1980108d2e381888b45887000f8,[0xac79068038c7,0x361ccf704ad],[]),
(0x1860101d8d243a110bc06160ec0,[0x12f20d8609402,0x605bcc512541,0x12f010a610d81,0x67a54563864,0x807a44163466,0xcf194895300b,0x2018924435eb,0x1e3580c50a542,0x41011634a1ed],[0x12c72da82888f3994100de2000ac,0x1ee6b16a4a0e62906100b800028c,0xec72dea2902d49903101e34412c]),
(0x186090198c2632130ec06141781,[0x189239e60940d,0x18e0a54569804,0x18031489505ee,0xd090e8489c3,0x8d484437200c,0x2d710e860c09,0x1ab090e8489c3],[0x1496b16f708253010720f7ec0115,0x1ee6b16a4a0e62904100f7ec20a8]),
(0x198010b124f8e080a343990401e,[0xcf02d811a044,0xa079d0223823,0x2263dc731408],[]),
(0x1830260306101f00601b28dd026,[0x8113dc542960,0x225b9e532880,0x22710055bd46,0x820b9e502d46],[]),
(0x1b0003304f36626033c3618001e,[0xa67a44c1b804,0x41780a643987,0x1075804123da3,0xa6781824b823,0x859c6413d41],[0x1275b1c8284067a86223695c0415,0x12773d0b60c45234c102ac282304,0x148499cb60c47790a10368a82414,0x1cf6a98b49cc3114810237243300,0x10a7ad2c7040520c473377943a00,0x12a72d867b487404031171e04053,0x10c7b52e5840730c4522ad3440c3,0x12a72d887b4c31040521f1d84843,0x1ee6b16a49cc520c410238045803,0x1cf6a56a41cc3114810335085900]),
(0x1b0001cc43f19a18ccf00603300,[0xa659c026bc28],[0xac52de741883125a103a2b404c4]),
(0x1818130583251201c031185328d,[0x1e53846c4280b,0xa0605ca69867,0x18b1a8e1015e4,0xa13986b4280d,0x14708ccb790ac,0x14058c442b9e1,0x161380a61a90f,0xe07852c5b468],[]),
(0x4c7c7c183f383018000007bfc0,[0x620916a601c8,0x43091897010b],[]),
(0x1b0001cc53f19a988cb08603300,[0x4f3846428126,0x4179d2428066,0xef1006433125,0x22329e7024ab,0x1e448c0c0a0e2,0xe20bd46480a4,0x837b029038e8,0x4179c6430125],[]),
(0x1b00019c47f33a3098e00ec6000,[0x623840f514cb,0x43784a930087,0x433a9e15a4c0],[]),
(0x198000f128f86020b343998001e,[0x227b1682b8c0,0x16079d0223823,0x223316f29d00],[]),
(0x1b0001cc53e39a18ccb00603300,[0x1e23846428126,0x1e209d2430065,0xa60ade752040,0x4f3848930065,0x10279c0622ca3,0x4101d4b214c9,0x8349c0f0a04e],[0x10a7ad2c71da10148311b7940303]),
(0x198090c1233118808cc2606b2c4,[0x16e204401a909,0x1200adaa214c3,0x1c0485846a06a,0x2704ea419a4,0x160105e850c86],[]),
(0x1b02018c46f31a3098e00ec5020,[0x2251d2033c6b,0x22481e4518a3,0x665a8226a4ee,0x413a9e05a4c3,0x30a8a95b847,0xa02242270dec,0x7598416bd48,0x1202142270dec,0x14b38cc10384d,0x1673014168c48,0x802bc4161928,0x16a180e27182d,0xf290224192c],[0x433118b73da549d010298940057,0x1ee3254d62d0720c41015aac0117,0x12a72d8678da43a0a100b1e00307,0x43311ab73d8549d010298e80417,0x1674b4832890e331e102b3e01844,0x1ee6b16a4a0e62906100b8102228,0x14873d2c688a43986102ec042304,0x127415cb6284133c032368c82409,0x1c56b0ef42d221914101afb44047,0x1ee6b16a4a0c520c4101f81840e0,0x1ee6b16a4a0c720c4101780c4844,0x1065306412cee6a5e10162505120,0x1022a88b7b86d49d81019b505900])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_22 : OK 15 L16.flatten (d15_2_22.map (fun x => x.1)) := bat_ok (by decide) d15_2_22 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_23 : List (ℕ × List ℕ × List ℕ) := [
(0x1b2000cc43f19a188cb08783300,[0x8349de17004c,0x12419de26002e,0xe00a56a23843,0x55982243d4d,0x644bdcc12001],[0x453986a5a5847a1a10398b40057,0x10c7b52e5954101cc3112d340343,0x853994f6b983121610259bc0447,0x14873d2c698e31148102eb882340,0x124419cb628a311de1036a982444,0x1265b10e7b4e31148102ab7c3840,0x1ee6b16a4a0e62906100b8184094,0x16a2a0cf7348c38c410269104910]),
(0x1b08018c43f29a188ce02667000,[0x22015e33a48b,0xa00a56a23843,0x223a9e02a4cb,0x41495e301c8a,0x16029dcd0a142],[0x876206a735e53092102e1e40057,0x1ee6b16a4a0e62906100b80c00d4,0x12a72d88795a638c410131d80313,0xa43b12e5344830de102df0c0417,0x1275b1c829062099ea0368d80485,0x1ee6b16a4a0e628c410138142310,0x1043b4cb7b8aa60c410262d85110]),
(0x132000cc53f39a188cb08603300,[0x2231de0590aa,0xe0128895b826,0xef0888928066,0x412a9e05a4c7,0xe01256a23823,0xc50ade052047,0x837a50c0b802,0x47004a622963],[0xcc5a92e7b4e3114810212000c03]),
(0x198110c1233888808c4ce01168d,[0x26514074bdab,0x265140b6bd27,0x16e0214920823,0x129d2d7b943,0x1c6688ec4900a,0xeb03d45204c3,0x262814d7a4eb,0x14d024e571822,0xce101aa61d24,0x1a0524e51182e],[0x205a92d398ac43c441b9f100268,0x20639e7328ab6a44440f5982045,0xc5521241b0416bceb7025dc2085,0x12773dab41483130c102a8a42248,0x1e17358b525073148310381c4430]),
(0x19811085233980808c49e0132c6,[0x2e1314d21c08,0x16703d46204a3,0xe20348c53826,0x1cb0248850865,0x47081aa638c4,0x20589e853086,0x2e1018451d0d],[0x10062d4f490e62b861136ac40249,0xe24a904634237acce28380c0582,0x1275b14e418041bca20b6ac4220a,0x12773dab41483130c102a8882248,0x1ee6b02b52507314831038103840,0x1815250b38c4d311e570380c4421,0xc56bdc8009875854448e2385900]),
(0x19811085233980808c4dc2132c4,[0xa25240e321ab,0xa13986f6ac0a,0x470b48c3380a,0x455240b6a0ce,0xa24814d599c8,0x1c101c4d1b144,0x2e0314d21c43,0x1cb02149208a3],[0x1ed5b1441942e024c811c46c040b,0x1ed4148b1246e019813aa8400605,0x1ee6b16a4a0e609483103820080b,0x18a73da41944b4192009c46c2054,0xa473dab124e80b0c01aa8402248,0x18b33dca4a04d190a13838204054]),
(0x198190c1233980808c4ce01b2c6,[0x414b50e53006,0x225a4883380a,0x417012d61944,0x417214922dac,0x1cb4002922843,0xe1314d41c24,0x12a119cd59420,0x146035623a425,0x1491356671420],[0x18b33dca4a04d190a101f8202190,0x12773dab41483130c102a8942248,0xc34a9056b9847ace100b81c2304]),
(0x198190c1233980808c4ce01b6c4,[0x28708644ad80,0x1040b16073c43,0x18e091a041c43,0x1cb0a14920803,0x1cb0886452009,0x12a1356671401,0x18e204e013468,0x1c00b14d21c43],[0x1007b9a662d49290613884900415,0x412a0867b9ac4ac6702a8d0042a,0x1234148b73da2099803aa8780605,0x1406bdc8398ac590624860b008a2,0x1255b14e4186209de0236afc2205,0x12773dab414820b0c01aa84c2248,0x1ee6b02b52506290623838183840]),
(0x198010c1233920808bc0605af06,[0x4122d8f49500,0x222316f71500,0x41620af72c04,0x41610ab725e8,0x1cb480821a02a],[0x16e6188d2a4e81a9e100b7c0208c]),
(0x198010c122b910828cc1606328d,[0xae0b40352587,0x253b5ec30c0a,0x1cf6200718824,0xe30b00e7a1a5,0xe00b8ca609a8,0x670b00d795c8,0xa1035ec51c66,0xe30b00f6a0ae,0x70bd46408ac,0x6c004882b9ed],[]),
(0x198010c122b910820dc06263285,[0xae0b4071a989,0x230312e2b48f,0x127699c02882a,0x670b00f720ad,0x1c50b40962867,0xe36002d795c8,0x54986153dab,0x1c5680233a58a,0x1cf610e818801,0x60790a14258b,0x670b00e2a1af],[0x1ee6b16a4a0e6290620838242043]),
(0x198010c122f918808cc060632c6,[0x225990f51c09,0x127519c268025,0x16e1250450c20,0x1ee410e21802c,0xeb13d4641420,0xb325e151045],[0xa4439ea698693b16100b458050c,0x1a3721e62a88c5a4e100b4584430]),
(0x198010c522b910808cc0626b285,[0x2532da978d40,0x1614948353c06,0x1e90ac0430865,0xa0684e663d43,0x160325e1510a2,0x1a5080ca61d23,0x29580a61b544],[0x1ee6b16a4a0e6290620078240681,0x4968548018eb611ee28ea184070]),
(0x198010c522b910808cc1606328d,[0x1670bd46408a0,0x253b5ec30c0a,0x16078cc542424,0x670b00d438af,0xc5029e149d6d,0x3604882aded,0x2079c6c2b506,0xa00b5661a54c],[0x1ee6b16a4a0e62906208382802c1,0x2b71de253403330854a1f080514,0x1ee6b16a4a0e62906208382c0681,0x1ee6b16a4a0e6290620838304062]),
(0x198010c522b910808dc16063285,[0x1e14316339480,0x1811bda521c08,0xe30b00d438af,0x16f0810428866,0x203bda540ccc,0xe30b0082b9ed,0x2f014833ad86,0x167780c542822,0x8040c4b725ec,0x61031682bc8d],[0x1ee6b16a4a0e62906208383840c2]),
(0x198010c522b918808cc0626b284,[0x161494461bd40,0x12152da510cc0,0xa132da978d40,0x12f0ac0511864,0xb088643212f],[]),
(0x198010c522f910808cc16063286,[0xeb0990f2804a,0x45329e1580e9,0xeb0bd45400c2,0x160790c21a428,0xe103d46608a8,0xe103d464144c,0x167105464140f,0x863dc438861,0xc5029e169d69,0xf0ad8428d06],[0x16231ca47a1c353581025fdc4414]),
(0x19881181233a80068c0fc6670c0,[0x227314d21803,0x2263da619c04,0x11314d799c4,0x22701836bc8a,0x647018143c45,0x4103da6230e3,0xea018a90b562,0x14703569098a2,0x227b0e6201a3],[0x1a46256641cae78c41029b4811a0,0x1ee41cc95a9ac20c410161e818a0,0xa84b54e218e21b16103d8942207,0x1cd510a95b0e878403118fd03203,0x12a72c2c43da638c452031d83803,0x1ee6b16a4a0e628c410138343900,0x8d7b1c53a0ca48c4102d3bc5050]),
(0x198010f12cf0e080a353990001e,[0x412bd063b160,0x414158f01ccb,0xe603c2221583,0x1eb2984820023,0x1e24040c29ccb,0xc701582185e4,0xeb2bd4410061,0x16028d06525e4],[0x8b53dcd31d2c40c410175e05090]),
(0x198190c1233980808c4ce01bfc0,[0x16e088834810a,0x41239680246c,0x8808c0b63c4e,0x16e0a14921443,0x16e089044806a,0x102239610246c],[0xa273da45b1434192009c4002015])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_23 : OK 15 L16.flatten (d15_2_23.map (fun x => x.1)) := bat_ok (by decide) d15_2_23 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_24 : List (ℕ × List ℕ × List ℕ) := [
(0x198410d120f940808347e840ee0,[0xe363da509802,0xeb180a60a9e2,0xe01b14d7b8a2,0x67030c513da1,0x16700ca60bd42,0xf58d012b046,0xca680a34ace4,0xf1b1612a047],[0x1275b14873c03105a62929640245,0x1ee41cc95a88d60c410162980590,0x1275b14873c03105a62929600605,0x1275b14e41483104067b68ac2241,0x1ee6b02b52507314831038143840,0xe34b5855bdc4328410222e44490,0x1ee2b0463a46d42c8102b6344910]),
(0x1882108d2e381888b45887000f8,[0xcf581050b082,0x1607994122448,0xc7780ac08c82,0xe0639e41a8ad,0x1e602d88110a1,0x6f3018511d01,0x3638c83a4ad],[0x8862da219c055182973e9b40035,0x248cec7b9a142d462929500055,0x1063906d7ac4a2a58103a2e401a4,0x1462246f2840812dc76b2bf40825,0x12773dab4148a3306100a9c01828,0xa862da31182451c0973e9b44051,0x1463906f6a5882ac4103a2e44248,0x14e234653a0c91040f5b35d04821,0x106224657adca104076b2bf44841,0x14773da85b0693148100a9c05880]),
(0x198410d121f160808347e040ec0,[0x1671bd46080a2,0x16303c8228506,0x6b011e13204a,0x16700ca60bd42,0x16778cc50a802,0x805246b6a0ce,0xa219cd19d2b,0x2240dc059c8f,0xf08d8759448],[0xed1206e0940952c8663f55c0245,0x1ee6b16a4a027314831038340588,0x1ee41cc95a86d608a10122580590,0x1cf4316d3a466289410136344580]),
(0x198490c121b940828646e041781,[0x2d7298721409,0x800a4686adca,0x12a235660940e,0x14d484ce01c85,0x1c060da1410e2,0x1ee60da1410e2],[0x149398a86bdcb600831061300191,0x14940c4d398ac5848f039f3c0262,0xa1224eb73da81898602aac0060c,0x81398ad6292812c6e03f354102a,0x1a15312431ca37b90b00a1001062,0x1cf5b1a730825500694124a8204d,0x623102f62d4549d0e036b24220a,0x1275b14e41483104cf0368dc2242,0x1cf688ac5a50730543012e28300a]),
(0x118810b124f8e080a343990401e,[0xcf02d8122043,0x1672808313d41,0x22020ee330af,0x645a5e62b40a],[0x828c2962d47119e473446c0055,0x44946662d4111de8736a5c0415,0x1ee6b16a4a0e628c4101383c0590,0x1ee6b16a4a0273148310380805a0,0x18152c453a0c0191e96ba2744045,0xaa7ada7339246040312312c4680,0x1ee6b16a4a0e6094831038485820,0x1066a4a77adca204031323045840]),
(0x1309a43394041a188ce0207fc00,[0xa8101cb21c23,0x222a5c01b544,0x51256a1b024,0x22234a803869,0x2040864595ae,0x410212d70c8b,0x1001356e21823,0x12896e22143,0x411b4a943880],[0xa6204ec5a9e91a1c0136a900055,0x6941ccc5a9e5091c01344b800c5,0xa449d6e7b5031198102aab80c14]),
(0x198190c1233918808c4ce01b3c0,[0x12a1356671420,0x16e1046452009,0x225a48853806,0x22038cd22543,0x225812623543,0x41721491ada4,0x415240b720cd],[]),
(0x198010b120f860a033c0791801e,[0xa0235e733069,0x1e032d8222023,0x120599430b482],[0x1ee6b16a4a0e628c410138401830]),
(0x11a010c1333b80068c0f661b300,[0x1ee611a240023,0x22781a51a8c4,0x417b48c2b806,0x410348c33dca,0x830202c3b9eb],[0x1ee6b16a4a0a31040439b83c2241,0x1e17358b52507314831038544430,0x1ee6a0cc59d2520c4102b3785880]),
(0x198010b120f8602033c0799801e,[0x165325e408062,0x1e62802222d83,0x165498411bc04,0x1e9298830ac02,0x5499c21b02d,0x12f5982221403,0x1e05990223023,0x12f32ca122843],[0x6d7b1c64ad42204083975540701,0x12b731e6234aa4040311eff00780,0x1ee6b16a4a0e628c410138441830]),
(0x198010b120f860a03350791801e,[0xf298411ad84,0x932da412861,0x1e902c2221903,0x533da311c8c,0x62bc411ad84,0x1e6280221ad84],[0x12b731e6234aa38403122ff006c0,0x1ee4186d3b08b104055277e41121,0x1463ad0d725e5604031123201c20,0xab731e6234ea48403122fec44c0,0x1ee6b16a4a0e628c4101384c4680]),
(0x198010cd233980800fc0667b300,[0x22325eb010ad,0xa612da97a820,0x6412d8f02029,0x2223d2b61460,0x1e912ca618024],[]),
(0x1980109d2638188034c447c00f8,[0x1e658c8513001,0x3798e263425,0x16f00c8511901,0x41599497b403,0xb7982222465,0x6079cc163448,0x2232da91a80f,0xe678d2263425],[0x149398ad43c801882b639ee80681,0x1ee4186d3b08b514410277e81130,0x1ee6b16a4a0e62906100b8501824,0x1ee6b16a4a0e62906100b85c3110,0xe66bdcb428a920c410318944434]),
(0x198010f120f860803350791801e,[0x4132d8f4a0a0,0xaf32d8218024,0xa90186412da1,0x1e902c2219904,0xc503c411ad84,0x64599492b40f],[0x12f61506134e41b94102f71c4484]),
(0x1980103924783080a8c80d81789,[0xc14140b725ec,0x1677804342881,0x264140e5a58f,0xf5a04429cc1,0x1002b166711e1,0x10c03dc539824,0x10063dc539824,0x180418e42b5ee,0xc14148b625ee,0x1414ee7a98b,0x1671808f52041,0x80798624356c,0xc7601e47090d],[0x4b2a48f1a8e163906682f700245,0x432a4c43a02c6adee501cd40530,0x1a750409709ec5a0a419b4204045]),
(0x419a5339c04021e8fb0801b300,[0x641250d63c20,0x10c100c522c23,0x220212d30c8e,0xd185e84b882,0x60490227b587,0x81388d33c25,0x1408a6231c3,0x1408832b1a6,0x22031a430d25],[0x6849cac6ac447a8c103b82000d4,0x1cd62d49410a31040f31f83c0b01,0xef5a48d531c3114c10222d81c04]),
(0x1980102d25383880a8c80781ee0,[0x16710c8f52020,0x2258c8f51c09,0x180418e42b5ee,0x837ace12a848,0x352dc50a122,0x4101d2a78da4,0x1e0590a8130c1],[0x1ee398a85904a1840d62603c0521,0x12773dab41865628410129340528,0x1ee6b16a4a027314831037dc0530,0x441b509731eb394c1029ebc0e10,0x1ee6b16a4a0e62906100b85820c4,0x1ee311683b4436254101725040c4]),
(0x1980102d2d383880a8c807a0ee0,[0x16f18106110a1,0x6532dc97a808,0xa302dc94194f,0x16f180c8090a2,0x51990f73169,0x91a8222b56e,0x67a0a32396c,0x12052dc511861,0x34ac222bd46,0x607aca612501,0x6b780a60a502,0xa03396362928,0x604a8c50b962],[0x12773dab41865628410129300528,0x442acce4b14d3a06103ec340e10,0x4d4a14f32c87638610161ec1128,0x6c7b5ca320a7590410262404250,0x1a971d8323cc22a16102ae484407,0x16231ca47a1cd604035260784415,0x1476ac8248183714c17a204c4425,0x168134aa731e730c89006e644485,0x12261c6f515ae3208102ef804614])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_24 : OK 15 L16.flatten (d15_2_24.map (fun x => x.1)) := bat_ok (by decide) d15_2_24 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_25 : List (ℕ × List ℕ × List ℕ) := [
(0x119010710cf960808353b90001e,[0xeb7946412801,0xcf02c2219504,0x83515a75bc06,0x6452ce533c09,0xa03bc2222d83,0x83581492b4cf,0x166281440a462],[0x477308a698a35840f4265e00251,0x1467ad076a58e284031123200e10]),
(0x1980103d2c386080a3c319833c0,[0x2223da75b060,0x4121d6f0206d,0xeb20022521e3,0x227ad8620103,0xe203da460468],[]),
(0x1980103d25381880a8cc0781ec0,[0xeb1890f0808a,0x8f02d8810cc1,0x2221d636a9e0,0x1eb00cc8090a2,0x22191403b56f,0x6f010a83ad82,0x8019c41435ec],[0x18971043395687a9a101b0ec02c4,0x1ee6b16a4a0e520c4101b85c22c0]),
(0x119010712cf1e0808353990001e,[0xcf2ac4820023,0x64515a733c0b,0x167794640a802,0x53bd440ac62,0x6452ce54bc06,0x224140f71d66,0xcb0152412868,0xeb314830bd42],[0x1ee69c8c5a0aa30c410273285090]),
(0x321a5339c041a188cb08003fc0,[0x831250d3bc20,0x410212d70c8b,0x602244179dac,0x646a50279c20,0xd111c84bc23,0x416a1245806e,0x16a380a613981],[0x89288ef73466621600aaa5c0055,0x12b6288e7b408198a13885500095,0x684888f338e5629a102f82000d4,0x1ee6b16a48d073148100b8540b40,0xc93918f734a31216102aa380c44,0x1ee499ac41d4520c4102f3c47100]),
(0x118190c123f998808c4ce01b300,[0x4158125228c3,0x415a48833805,0x140324ed0b8a2,0x22721491ac04,0x16e0a14220123,0x1cb121491b024,0x10400c227b96c],[0x1066a4a77adc100c4c22a3042241]),
(0x1b00007c58f07aa1900cc667000,[0x1e2284e919804,0x2279c80328a9,0x2f114c921c03,0x22794c722923,0x22780e61a924,0x487846432ca9,0xc54bc2240cec,0x1e2094c720123,0x22794c718124,0x602904142ded,0x2279c834a8a6,0xf115271b024,0x35904169548],[]),
(0x1882102d2c3818802cc80fa0ec0,[0x6f02d8609482,0x1607a8c50a502,0x8a11d6f6a020,0x410114f69d63,0x64316428dee,0x8a11d6f6a001,0x34ada229026],[0x12851067595ac7b84101a670042c,0x1ee6b1683988550c410277f80710,0x12851c83599ac7b8a100a5e8082c]),
(0x1882102d2c381888acc80780fc0,[0x6f3910c11801,0x223914f6ac03,0xe30350c111c1,0x1e321cc810181,0x1e30110c11cc1,0xe01b50c091c2],[0x1ee6b16a4a0e629062083860002d,0x12a58c476100f304a86b9fdc0125,0x4c52d2f320876b8610169a8012c,0x10431cae5352c58c4103df184a10,0x18943dc233563228e10172904a40]),
(0x1830123184e2e2018c60a01cc1e,[0xa84bc8312c01,0x222bdc95b00a,0x1e05a1421b024,0xf42d2311481,0x12b2bc8312001,0x12b43c8309402,0xb2bc2222143],[0x12773dac1a9681040629299c04a1,0x875b8c82a9ac78c410273140650,0x876a14e7996c28c410273141980]),
(0x1b0001c043f19a198070981b300,[0x410290572cc4],[]),
(0x180612c190e3e201b04c9800cde,[0x16f380222a146,0x227a92c3b90b,0x60390a65356e,0x417b0ea43969,0x11290f72d87,0xe022dca28866,0xa658064434ef,0xf5a1422b026],[0x12773dac1a84102d062929980485,0x876a14e7992312d810173141884,0xa871d6d525832040f11ae484451,0xca6a18e7a56520c4101cf844470,0x8a7adae42581014c311f1cc4644,0x1ee6b16829883128e10278444a04]),
(0x180c131189e5a201c03807180f8,[0x1661a90579001,0x6f119205a02a,0xca08dc05944f,0x207a9221b986,0x160415e3228e6,0x1e058c41424c7,0x16600c8512901],[]),
(0x1860108d86251a0923c029c10f8,[0x91bda12984c,0x37a54c0b8a2,0xf1a54c090a2,0x1271b4ac099c2,0x12b7998513481],[0x1cf6106512da75250101aef80644,0x432910a5a4ed63dc101affc1128,0x4d7b1c72a4c45a06102a1ec20a8,0x6822cc72a5cf6344102a1ec3088,0x1cf6b0ea5a50520c4101affc3120,0x1a470d2c408ea2996103eb804107,0xa820067305af52dc960b7f04115,0x1093a9a512c6c23dc101aef84640,0x1cb7a9a730464020a960b7f04905,0x10a62da7204a9339e3101cc04914]),
(0x180e130188e56201c03c279801e,[0x142315e10316e,0x14612dc578c20,0x41315ea73160,0x142095eb700cc,0xaa0b96660c40,0x14e2998220023,0x14059822239e3,0x41519857b960],[]),
(0x180e130188e56221c02c271c01e,[0x417292c03ca6,0x4153cac5a406,0x1c50292218584,0x2053dcc3244b,0x207292c33ca2,0xa59822239e3,0xc2a4226bdc7,0x1402b82219984],[0x1496b16f720e3104062938000451,0xaa21d2d5b1ee3040312260c1403,0xa6380245b50f7092a1b20642215,0x8a41d2d5b1ee304031165c8221c,0x4a711eb69d281b0a101a4d82a14,0x1055b8c43b58f48c4102b31441a0,0x1ab428a93b1c62040313f8444a40,0xaa41d2d5b1ee3040311260c5220,0xaa41d2d5b1ee304031125d45a00]),
(0x186010f180e562013cc0279801e,[0x16979822180a4,0x1e5125660102c,0x12b298640a1e2,0x64598e87b405,0xa62256f68860,0x227b0c9538a0],[]),
(0x198010e120f9c088834469180f8,[0x1e95990220025,0x12602da411541,0x123301aa138a1,0x6069cc573d4c,0xa0329e419d6d,0xc04aca40bd42,0xc5501646bd23,0x85329e069d69,0x41020cb63d2e],[0x16888c1a90b398a973f5480225,0x1408851b9a7331e952f4fc1025,0xe669068515c91040f5b36101121,0x12a5b86c2988869c4103def41828,0x1ae2a58a1a082798e102d7ec1910,0xd31c8f2a12a1882b63a3e42301,0x6c324ab23ce2439a102aacc2700,0x6e3b56c2a8c47a12100a6203300,0xe472189535eb3144100e7304034,0x16c23c6541cc96a84103b5f04828]),
(0x198010b120f960a013c0791801e,[0x833154d79d20,0x64328ad01d2b,0x833154d79d2b],[]),
(0x1980102d2a38188034c80fa0ee0,[0xf1ad86090a2,0x604b4ce0b0a2,0x1e91ad86110a1,0x16033d23408a4,0x4102da92286f,0x1201b56172845],[0xec7292222ccf6a0610172940720,0x4d1a987719642bd010275f80780,0xd2b1c4089e7419635260841805,0x189710433956f434c102b0ec2320,0x1235b14e43ce6289a1012b804407,0xc15b9ed2a4e41894c02209c4415,0xc05b9ed2a4e41894c0a20404425,0xe26bdcb428c520d210315304434,0x1ee6b16a4a0e6290620838744805,0x475988a2b92c435e100f7d45840])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_25 : OK 15 L16.flatten (d15_2_25.map (fun x => x.1)) := bat_ok (by decide) d15_2_25 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_26 : List (ℕ × List ℕ × List ℕ) := [
(0x198010b120f960a01350791801e,[0x64335e551c09,0x12f5990218024,0xc95814313481,0x643356a29d20,0x1e902c4121903,0x83018e5535eb],[0x43410cc2b9a77840952f50c1031,0xe669068515c91040f5b36181121,0xaf520eb7258d30c410134903300]),
(0x1980102d2a38188834c80f80ee0,[0x36a585119c1,0xf22d88114c1,0x180714e333da8,0x18033dc321ca8,0x220286d59d24],[0x809de4289cc699635260700125,0x261116c3a8037152d43dfcc0511,0x12a290ec5980e1882d43dfcc0521,0x1ee6b16a4a027314831037d80530,0xe663dc8191a55244102d7ec0928,0x444bc68719aa2b0e102d7ec1c10,0x1ee520cd4b0e520c4102f85022c0,0x1ee6b16a4a0e6290620838644015,0x682312a5b8e5335e20838644025,0x1a45304972de730d01016ee44047,0x16231ca47a1cd604035260704411,0x1ee69d844a84b3150100dcb84844,0x1ee6b16a4a0e6290620838684845,0x1285b1aa21ca67b84100e9cc484c,0x477308a6a0af32d2100e9cc5844]),
(0xc8648b100d09ca100a03f7c000,[0x41214ca4bc60,0x221aca903886,0x64509a50a406],[]),
(0xc07c5c0802a0461800f9e03fc0,[0x8313161539a0,0x64089ab71c0a],[]),
(0x1b00007c54f07ac1900cc667000,[0x222bd6448067,0x45784834ac07,0x222154079d63,0x413bd4028cc9,0x4f094c718124,0xe9798a10384c,0x22780e61a924],[]),
(0x1182102d2b383880b0c807a0ec0,[0x1e322d0611401,0x1630248232825,0x2252ce41bc09,0x415008b3bc6d,0x6f02cc8090a2,0xf22d88114c1,0x6b2002a32448],[0x475988a2b92c4346103f7d402c8,0x1267a9076356520dc100b5f00e08,0x8762149735e62896100f634220c,0x4d49c6f230cb428a103a1c02284,0x16231ca47a1cd600235260604411]),
(0xd1841cd03027b07433cf800000,[0x833056703ca2,0x8718966780a1],[]),
(0xdc0461d0600f8ce6760c0c6000,[0x125220435002b,0x620a5e54008d],[]),
(0x1b0000cc43f1989980701e1b300,[0x1508c51bd64,0x837a4ec13801,0x18071d236bc88,0xd41d65728cc,0xc552ced12001,0x17886432925,0x14f100c519c24],[0x43690cb520a7625c103f5400254,0x1ee6b16a4a0273148310386c0503,0x1274298f6b88100c462af8440581,0x883bcad62cc31040e4aa5d40d01,0xe66910a2b84103d634b360c1205,0x1ab79d842a0c100c4e4aa5d41501,0xec4a9c67ada31148102127c1803,0x10452ccf3b841035832a5ef41805,0x1ee5a8e83104d604032a5ef41811,0x1466a4ee5bc8100c454323201a01,0x1ee521a961c83104062af8442501,0x1ee6b16a4a0e520c4101b8903240,0x1682354230ca971d8103f5404054,0x14e234a74184f584034b360c4811,0x1486352f5b8e31148101b89048c0,0x1cf4b56a39883104054323205801]),
(0x89e5b0200c782783fc31860000,[0x8e1158302426],[]),
(0x833f60086033cc0071f3ec6000,[0x620b9a7200c5,0x620b96538086,0x237088532c07,0x4170de53ac86,0x61008c7239a5,0x4100ca46b967,0x61008a433967],[0x18b69dcf3246221541022504048b,0x18d73d64315075244100d12c1407,0x1ea7358b3a062080a43272b41481,0x18e53da75a462080c5220fd81483,0x1ea7358b188a4080e64272a81c01,0x1af72d89080e629103129e301c03,0x1cd7a0e652c20188a44b32041c81,0x1cb4b58f20d4531c410237c42228,0x1ee6b08b525073144100f87c2260,0x1cb43587081e6290625271746021]),
(0x847f0c09004789e3c7ce000cc0,[0x22220ee0286d,0x41239a83a460,0x1020b9a450069,0x1c20a0e44806a,0xed180a613081,0x41220ed0246e],[0x1093906c5944d7840a33aff80291,0x651110b624ed7840a33aff82111,0xa9219e7429a10396313310c2484,0x1ea698a83a4810396313310c6084]),
(0x859fc00130599e08fcc001b300,[0x480b9a6200a3,0x22721251b4c4,0x80b8a619c44,0x220212d194c4,0x22720a623403,0x41439a6200a3,0x412a126181ae,0x22335c802ca9],[0x14c494e4734c240d6103d8600117,0x1ee6b16a4a0e520c4101b8700270,0x10c499c752da10148313ee58040f,0xee63cad590c312921022f4c0507,0xcf7316a4a0e313481014e081087,0x125229ee419a312d8101f6bc10c4,0xee63da55914101903126f4c1407,0x18e53dab499031040521cfd81483,0x18e53dab4a06520407308fec1503,0x1ee6b16a4a0e3104062938841881,0x1ee6b16a4a0e3118a10138881884,0x1ee6b16a4a0e628c4101388c1890,0x1cd7ad483a4c100c4523321018c0,0x1ee6b16a4a0e628c410138944113,0x1ed721263ad8520c4102b0704503,0x1ee6b16a4a0e62840418b8986011,0x863a9ee415ab60c410276c46013]),
(0xc19cf01031e060630301e7b300,[0x41639a6180a4,0x22639a5224c3,0x2c008a6239a3,0x1820b9a6200a3,0x22614836a5c6,0xc0b8c51ac44],[0x1ee6b16312921020e62938780845,0x1a762cce48c487948102a5e41113,0x1af730ab5040941cc3111e381303,0x1af7214b6040731483125e301903,0x1ee6b1631288101d053278782045,0x1ee6b16a4a0e3104062938802141,0x1a1701e730c4522d494332547800]),
(0x1119a302b0c987e00c03186331e,[0x1483998248025,0xc54052a138e0,0x146114e872420,0xaa418414b8e0,0xa6121ca3a420,0x22428c5638e0,0x4151988700e5],[0x18d7b92a414873040312c1a42330]),
(0x907c3c24001e27930c01e78cc0,[0x222292e6b060,0x22239aa4ac60,0x4e0a9245806c,0x4a0b9a35808c,0x1c00a56c23c43,0x1ae5048359447],[0x1ec735045840928c463aadb80a11,0x18b6a0ea3040970c4523e86c121c,0x12b414861a9e1009ac3bb5c01245,0xa75350f58c8e484061335581251,0x16f7212a6948730403132d541603,0xad73ce66254100c4442ede81641,0x1eb214cc4a1a1038e312b6002244,0x1ec735045840950c47316db82411]),
(0x1980108d2e31188894e006c10f8,[0x12768d427002c,0x1e019ca809982,0x1271b4227280c,0x1057906c5b806],[0x1681348a01c23618a973f57c0115,0x1ee398a85904150c0d6260200511,0x1ac4bd6e3a0ca20c4101762c0514,0x1ac4bd6e3a02a314831036300518,0x1093a98b3146d23dc100af001484,0x476996a1b1c57a1210125e020e0,0x1681348a01c23618a973f5204015,0x1cf4314d0a4eb3148310361440e0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_26 : OK 15 L16.flatten (d15_2_26.map (fun x => x.1)) := bat_ok (by decide) d15_2_26 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_27 : List (ℕ × List ℕ × List ℕ) := [
(0x198010b128f160a013e0381c01e,[0x12f280221ad84,0x1a029d246286e,0x64028ad59d26,0x5624ed08dc2,0x227a0ac3380b],[0x1681348a018232a5c763f5780115,0x1ac4bd6e3a06a3148100b6380503,0x1ee398a859041035835260240505,0x1ab79d2c2150e3040312a60c1680,0x1466a4a772dec204031223202070,0x1681348a018232a5c763f51c4015,0x1cf4314d0a4eb3148310361c40e0,0x1ee434aa3b08658c41026a4c4850]),
(0x1b0001cc53e39a19c0301e03300,[0x1e13888330125,0x2279d2428066,0xa612de752020,0x1ea0806433045,0xe20bc6428126,0xa60ade76a04a,0x64484023a9ee],[]),
(0xc47cac1102386004f8f8003fc0,[0x6241181039ab,0x6223161021cd,0x430916e600e8],[]),
(0x118810b12cf1e08083e0189801e,[0xaf32c4118104,0x1262ac8308142,0x6452da02bd26,0x4142dc5024cf,0x6452ce62bc09],[0x2762149735e658c452036542310,0x1cf4314d0a4eb3148310365440e0]),
(0x109823027c101f803003186331e,[0x16a6bdc218024,0xa6100e87302b,0x107080a67a44a,0x22300e85a8ae,0x41380a67ad0a,0x41039ed2a966,0x2202d4d2bdc6,0x1e01296d41027,0x2203dcd3ad48],[]),
(0xcff86061cc38ce6760c0c6000,[0x124414435802a,0x434040e21d25,0x4148c88018ae,0xa2ad8d4bc88],[0x14c5bca439862081a943b1f8081b,0x1eb4b4e6728a4188204321f40899,0x16e315ec5250720c4103776c2380,0x1ae41cc562d4920c4103f6a06180]),
(0xd03cf80060cc73000070effc00,[0x626040e5156d,0x620b9ab20185,0x62704a46280b,0x616080a715ab],[0x14c4a0e65bc62081a523b20c1283,0x18b6a0e61892e080a453e96c1a21,0x1eb424c753420188a463a8701a81]),
(0x867bf030c00781e3f3f6180000,[0x640b4c2401c7,0x4408d07701a6,0x64088ce400ad,0x830b4ce40047],[]),
(0x1940118007d7c63007870039c00,[0x85438ea0a403],[]),
(0x18261c012c386080a370981b3c0,[0xc813dcc0142b],[]),
(0x18219c010d381880a8748e40ee0,[0x6614887adc3,0xa60316f72067,0xcc014883bdc3],[0x1ee6b16a4a0e62848310389c0254,0xa02182e1a44c7b4e85aab240425,0x417b9ac48ce85a8062929540429,0x12773da41944c304085aab242029,0x836bdcb414c752441031498242c,0x1045142d4bce662dc310389c3840]),
(0x18219c012d303880a8748640ee0,[0x1e8599241b005,0xc51a0ee7b00b,0x605a8c511de1,0x41034674a9c4],[0x1ee5a90d60825181273132dc0425,0x417b9ac48ce85a8062929680429,0x605a92d095827b9073132dc0485,0x128614cb3a9a47b84100ef001430,0x12773da41944c304085aab342029,0x16a7b80c3a123105a62929682085,0xc173c041306549da85aab342089,0x128194cb3a9a47b841032f005084]),
(0x18231c052c383080a8708a41b89,[0x805a0627b926,0x15a8c519de9,0x95a8820b46f,0x16043c4932885,0xf3202b224ac],[0x627b9a5490eb401860aaaf80065,0x16808c09731e46984a29f2180252,0x12773da3130253010b5129280425,0x417b9ac48ce85a8a6012928042c,0x417b9ac48ce85a8a6012920042d,0x16231ca3531286808f0ba1080492,0x10652d2523462080ef7314f0050d,0x149398ac58c447850d03a1080612,0x16a7b80c3a123104c52368e81901,0xc173c041306549d0b536b341908,0x12773da41944c3056802aaf8202c,0x12773da4194466050b02ab582052,0x12773da41944c3056802aaa42064,0x1cf1840c5a5025148d31f2182092,0x835a92d414c77b8410314f04429,0xc57b9ac49c485a883006b4c4509,0x830940933d076b04b72abf44901,0xc82840f224625b8ed62abf45108,0x437b80c310285a8a93b6b345801,0xe973c085b146290620b68e85808]),
(0x18381c0123398080834ce01b31e,[0x414ada6400af,0x414ada5438cf,0xc50b56972840,0x416b925620c0,0x22325c02a1ab,0x14890f6b166,0x169100a64282f],[0x149398ac58c48691e103a0800415,0x1c75b4cf53123114810235b45300]),
(0x182c1c0121b8c080a146b1099a9,[0x10133dcc48c0b,0x1001bdcc59841,0x1600a46f32905,0x9599440b4af,0x1260ada54100f,0xc04850f6b165,0x1c00b0ad19cc8],[0x2063dc8189aa3ad243162040415,0x149398ac58c404348f0ba124042a,0x16231ca35312123d0d03a02c048a,0xe51ac464a140791816ba0e42015,0x12773da4194405a1860aaadc2054,0x1ee6b16a4a0e62904100f8a420a8,0xa809803491aa13cec72ee802431,0xc50b00469d6e129e848e47824a1,0x12140c4d398a05b08f729e885300]),
(0x18261c0124f0e080a0539904c1e,[0xa5944121de3,0x1ca395a410061,0x412a14f73160,0x412bce05b148,0x160515e122043,0x222a0ee7b00b,0x55a82221de3],[0x1c56ad42224c33a1e10334a40494,0x1ee6b16a4a0e62906100b8a82094]),
(0x10d821338c0c03990f00079b300,[0x41601667b8a4],[]),
(0x10c6210f830c0127231041e001e,[0x642b98642c0a],[0x1ee6b16a4a0e628c410138a03030]),
(0x182c1c1120f8c080a043a901cf8,[0x605a84149de5,0x16043c890a8c2,0xa58c8509d22,0x1202a8cb1bc8d,0x4100d0f3b16a,0x1435802249de5,0xa40356971947,0x22181eb3a14c,0x1c33a9822bc2d],[0x18e3a0c278d2a215a102d3cc01c8,0x1ee6b16a4a0e6290620838a40249,0x16231ca35312123c086ba0180489,0x149398ac58c41434047ba0740609,0x83539ac0242233d6541d79c0615,0x10652d25234623bdc10315280714,0x10c208e54adcf1b4c102b2901904,0x627b9a5490e1330085aab542049,0x627b9a5490e1618085aab382051,0x141311275b5cf2b103100f604704,0x144309275b5cf2b10100cf304904,0x16e31d2250d8d215e10235f85804])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_27 : OK 15 L16.flatten (d15_2_27.map (fun x => x.1)) := bat_ok (by decide) d15_2_27 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_28 : List (ℕ × List ℕ × List ℕ) := [
(0x10c6214f870c03872310416401e,[0x41381ec418a9,0xaa600647a167,0x1ec28022598ea,0x16050dec218ae,0xa062827221e3,0x64581453218e,0x70a1854a84d],[0xab6006808927511c67b44700095,0x14e7992b3a18168c4520121002d0,0x1ee6b16a4a0e620c410178a00550,0x1ee5888341ca00b1a64ab1700815,0x12b6290309ca2011c67b452c0825,0x16d731e72a146204031278a00d40,0x1a84918e595463840313f83c12c0,0x1eb51dac720a430c410275043280,0x18e7b5693854830c452012344c20,0x167519ed2a1cc204031278c05420,0xcd490ef4296e604031163047020]),
(0x18260c4120f860a0a043b904c1e,[0x145381a30a482,0x64035662a5ca,0x2203dc82b16a,0x645356939805,0x8369d2a32cae,0x14e380640ada2],[0x149398ac58c41021a47ba0680605,0x12c3ac8e698af4040312a3201380,0x1ee6b02b52507314831038ac1850,0xa449d0a6196f704031376441910,0xc50b00469d6e1894f4265c42045,0x20328ab6888819d8973f5982405,0x1ee6b0865250728c4102f8b03840,0x1e17358b52507314831038b44310,0x1ee6b16a4a0e628c410138bc4700]),
(0x1858180d433199008cb3807b300,[0x41401a6228a3,0x2202da62154f,0xa584e5134cf,0x2058864321e5,0xa06984172147,0xc51356a01c28,0x20588c51a144,0x1600a86f32445,0x10a584e57b4c2],[0x1ee5358b224e530c410222d80390,0x12a31d0d20c4c595c103d5280417,0x1ee6b16a4a0e3104062938b01881,0xc51b04d3adc453d010265dc2414,0x1614312a7b9a730c45200fcc4603,0x18e4acc851de100c452374905240]),
(0x18261c4124f8e080a0439904c1e,[0xab5244f22003,0xa5946409d22,0xa5944119de4,0x835240b698a7,0x160414c908de2,0x160794c951102,0x55a84121de9,0x222bce05b148,0x41281e83b16a],[0x1ee4b58a59d0628c410122f801d0,0x149398ac58c41021a47ba0780615,0x1035bd8671d2a6948100b1d84710,0xce49d047956c6840312b6444b00,0x1a93ac8f430ae3040312b3b05300]),
(0x10ce210e870c03a72300416401e,[0x128015a2204ee,0x64714c053128,0x642b98a42c09,0x4101ccf2b589,0x834b98b428c5,0x7115ec42829,0xe225662b468,0x2249ccd2bc08,0x41395a96190f],[0x12e7b4a4188c10216762aa900125,0x1ee6b16a4a0e1314831038b802d0,0xa62052f009cd19d885aaa900815,0x1ee6b16a4a0e628c410138c00a50,0x167519ed2a1cc484031138c03120,0x167505ed321cc48c452038b83180]),
(0x1858180c43f19a808cb08663300,[0xeb519e268025,0x4102d2333c85,0xea100a64b42f,0x415bcca21c03,0xa60342a71d68],[0x1ee6b0ca4a0e31040b2178b02141,0x1a6531e95a1c31148101f5a45600]),
(0x1059a4338c041a868fb08063300,[0x22401a432465,0x1201b58f11c81,0x41034ce220e9,0xa60398a12ce1,0x20134ce4a0e4,0x416a1230148e,0x1070b92d32845,0x1282358f11c61,0xa60398a11d61],[0x146224eb6b9e560c41020f600153,0x1ed62d4941cc3104047178bc0941,0x1ee6b16a4a0e520c4101b8b40943,0x168624aa7b9a730c41010fcc1143,0x10b7b0ce3a545204031371d83043]),
(0x18381c01233980868c4ce0032c6,[0xed139460142c],[]),
(0x18381c01233980828a4ce01168d,[0x160da7795c8,0x6009d0c511c5,0x160da7429cf,0xe3848c2a06d,0x33848c53dc5,0x2460da7429cf],[0x624254b2bce1618046ba0c80191,0x2063dc8189a75a4862aa204024c,0x6261828290eb6b92a03de740268,0x416292820d6d399cf0174c4041c,0x20639e34096d224aa39b218042c,0x1cf3940a1250b330836866cc044c,0x149398ac58c48691ee0073540468,0x16231ca3531247a1a103a0c80494,0x1ed224ee130685942602aac80590,0x149398ac58c48691e103a0d40614,0x604ad01791ca130ed29b2181103,0x10132c8249d4f1b00d7174c41181,0x14f6204e018a349dab2066cc1901,0x1892096a2b4ce19c087873541902,0xe51ac464a14f2302d03a134202a,0xa049d415998e1350478da3c2055,0x12773da41944b430c102aaf42068,0x1ee6b16a4a0e6290620838c42095,0x205b1a3709e821ca9519be02115,0xc5629271116d40dcf0821042185,0xe51ac464a14f2302d7021042415,0x603bdc16918912d48299be02485,0x817a56028c46521cd3b18c42845,0x206b165508e4325ee40da3c2885,0xc5629271116d40c0f0ba1343022,0x87608696a1e12b80b32aaf43802,0x1892096a2b4c119c087ba0d44181,0x1ee6b16a4a0e6290620838cc4205,0x1404102c58c47699ee2a734c4301,0x1803096a0b48e1a0a77a734c4604,0x1004b46172de6130a722a2045801,0x10271ca30b4ca2300b4bde745802]),
(0x18381c01233980868c4ce00168c,[0xc1129c74940d,0x181039e838c4d,0x817316313ce8],[]),
(0x18c0198007fcc00e0767cec6000,[0x430bdc53008c,0x43784c720185,0x4f08cc728184],[0x14d3ac6243d260818523b37800a3,0x1687a8204b862398a46354e04099,0x1676a86243d26080a463a2e840a1,0x1cd5b12a398622902043cfd44219,0x18d428624bca4080e65bb5084881,0xef5a8c56b1c820c4102752848a0]),
(0x13182433b0019a180fc379e0000,[0x1a4119e302425],[]),
(0x1301a58383049aa0e08c006701e,[0x1a7114c903c28],[]),
(0x1870180c46f31a2898e00ec5020,[0x8349422601ee,0x4123ccb2a809,0x1e910c8553020,0x414bc041acaa,0x832a5e27282c,0x22501e331527,0x411bcea4ac05,0x4f4840452ca3],[]),
(0x18231c012c287082a8708c41789,[0x1ca38443281ac,0x1ca3b4ac18022,0x14e69c2c19402,0xe69c8261861,0x181015a77a9c8,0x2c015a74394f,0x140384432a5ac,0x14e6844961467],[0x206a545188877218b33ec6c0252,0x1ee6b16a4a0e6290620838c80262,0x149398ac58c447850d03a0840612,0x149398ac58c44785a803a0700614,0x14b284083a5ae110cc78f55c0650,0x1ee6b16a4a0e6290620838d01181,0x6262d45490ee404cf036b702062,0x1ee6b16a4a0e6290620838d42085,0xc55212469d6c7b84100e5c02089,0x121290e06894e3218b78dffc208c,0x142398a05852f2310d70e0183088,0x1ee6b16a4a0e6290620838e04301]),
(0x18261c012c287880a370981b3c0,[0x224ada478068,0x22225c01a1ab,0x16e1010619424,0x225a4cf18104,0x1620a4c8201e3,0x641356972820,0x1e85992103045],[]),
(0x18219c010d285880a8748e40ee0,[0x14e38da22802c,0x35a8c511de1,0x9591414344f,0xa600d0f3b16e],[0x1a3518a01208c3856973f52c0425,0x16643527731e520c4102b3e81a40,0xc5408203a48f1b54b63a3ec2029,0xc55212469d6c7b84100e5e0202c,0xc55212369d6c7b88100a62420a8,0x1ee6b02b52507314831038d83840,0x1e17358b52507314831038dc4700,0xc351c4b4b8ac435e10137d44b00])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_28 : OK 15 L16.flatten (d15_2_28.map (fun x => x.1)) := bat_ok (by decide) d15_2_28 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_29 : List (ℕ × List ℕ × List ℕ) := [
(0x18231c052c287080a8708c41789,[0xb7848950d05,0xa5844329d2f,0x91a88b6bc41,0x206290f3a4ad,0xa00bcec59948,0x10f02d8549824,0x1a30082a71d24,0xf5a14133124,0x605356239121,0x1441a4e15bda2],[0x416a54828ce67118b03ef580252,0x4132da548d483918e03f7f40432,0x149398ac58c447850d03a08c0612,0x872de33302d2888951e09c0615,0x4951da0405c35bc8561b41c0622,0x1ab008a9228670a18f71a6740645,0xcb100ee6bca860c2a4929d00651,0x2472de33990d600495156080705,0x1433040f2a48d1390c59f8601181,0xc5408203a48f1b56c72a3ec1188,0x18671ca022d216a84343e6a81881,0xcb62920138a119d0d23dfd4208c,0x455b9e03048938d8d5218fc4611,0xe152125719627b4646024d84701,0x125408203988f1b56c72a3e45108]),
(0x18231c052c287080a8708a41b89,[0x950deb1102d,0x203a8c51ad8d,0xa0b5693886c,0x1600bc6931145,0x1e058505530c9,0x6d0082a224ee,0xa06194142cee],[0xa14b540110eb60dc643ef540065,0x416a54828ce67118b03ef540252,0x16931ca05044d40de463a0880425,0x121290e06894e3216c1bdffc042c,0x1a1214e34a14c588ce03dffc0492,0x149398ac58c447850d03a0880612,0x149398ac58c44781a80ba0400615,0x1ab008e930caa0a18f7125140645,0xcb100ee6a0af60c2a4925140651,0x10652d2523462080ef7315600705,0xcb62920138a119da8791fd4202c,0x1225b140184e67910e2b6b382052,0x627b9a5490e85858602ac142054,0x6262d45490ee405e6036b382064,0x4b5312f31ca86b861011fd42092,0x865a92e4006f3b4222b15604611,0x101729e462da7315221825cc4701]),
(0x1846180c58d0faa0e08c2667000,[0x165511e268023,0xa20a8e9201e3,0x415a8cf22403,0x22281e719924,0x412a8044ac6f,0x414bc062acea],[0x1ee6b16a4a0e628c410138d81310,0x1ee41dac524c520c4102d3bc40d0]),
(0x1047a58287041aa6e38c2067000,[0x41020a43b866,0x223b4a043926,0x80b8cd22c43,0x22720a369c80,0x642b98a0ac02,0x60238415a0aa,0x640156a0b1c2,0x41021271b4c4],[0xea424ae32c4f68c810324d80057,0x10e53c8c5b4e62a44100e5cc0117,0x1664246a7b98769481008fd80153,0x1473158b1888f0a1a903a0b00825,0x1ee6b0e620d2512d4102381c08c4,0x1643250a7b98568c4101cf602113,0x1ee6b16a4a0e628c410138dc2310,0x1686a4ee63cc520c4102b3683480,0xef5b88d530a640c410262d86090]),
(0xc03ce61180fc03e67070e00000,[0xe0310af12123],[]),
(0xa21e4c083320078838fe060cc0,[0x646010133845,0x6023c48531c6,0x6403c48331ca,0x640314613ca1,0x8363c282b806,0x14c33ce91b8a4,0x22039ab220e3],[0x1e43990562563504027361e4081d,0xeb33d8e43543104052272e01980,0x1ab2a54f3b981010c31238c02244,0x1ee6b16a4a027314831038f0488c,0x1e8598ec4b5c31040522b6546600]),
(0x10f0201fe000c0ce671f3ec6000,[0x1a3088af38086,0x4d08ca4381e6,0x4168c85301e7,0x430b586200ef,0x23688af38086],[0x1093a8207346279965232828008b,0x18f6b968080ca2912311d2780a23,0x1ee6b16a4a0a4188e101b8f80a83,0x12a61c205b862418a46bf05c1089,0x1ee6918b525073144100f9083018,0x1ac73cc541c835244102cd144807,0x14c4ac6243c20291a7339b004883,0x1897356f398a418901028fd44a03,0x1a95a06253c20290e663b1485081,0x1cf3b4835a4c543041029cc85088]),
(0x10f0007de60fc0ce67070e00000,[0x62311a12bce0],[]),
(0x1846180c58f07aa0e08c2667000,[0x224bc062acea,0x415a8cf1a404,0x12029d4263c2e],[0x14f2a1cd331623a46101234c0057,0x104515a979ccc58c4103b89c1310]),
(0x1099a2338c0a031f4c00e01b300,[0x41031a352085],[]),
(0x1858183013f1e206c3f01800cc0,[0xc502dc8234e3,0xe90bdcc22843,0x413bdcc22503],[0x1cf6958b4a0463840a1934d4005d,0x104515a979dc31040662f89c04c1,0x1864352e5bce31040522b3880cc0,0x1ee6b16a4a0e520c4101b8ec444c,0x1ee6b16a4a0e520c4101b8f44c40]),
(0x1858183053e3e206c3b01800cc0,[0x1e9189400b087,0x643bcab0a809,0x8303ccb09d42,0x1471ad2f2b486],[0x1492ad023906c704066bdcb0005d,0x1493ad04698ac7040313dc70015c,0x1ee6b16a4a0e520c4101b8e4444c,0x1ee5a9ac39925204031235ac44c0]),
(0x182e1c0108e8e0809363d80401e,[0xc57006412ce1,0xe0339440b46c,0x642b5693a80e,0x223316f3a00e,0xe395812204d,0xeb3008311541,0x16e2802221903],[0x81398a24380f5b5835273540415,0x10031cae2082b78d4d6273540425,0x1ee6b06b525073148100b8f43840]),
(0x1858183013e3e206c3f01800cc0,[0x833bccb0a802,0x83381e12a446,0x833ac057a8c1,0xa602dc81b4e4,0x33bcc412961,0x643bcab10141,0xa63adc8201a3],[0x4c71c8d315635040f4264d8005d,0x1ee6b16a4a0e3104062938e804c1,0x1ed7216a3992520c410331d8444c,0x1ed7216a3992520c4103319444c0]),
(0x1198023f0f1c1c860c4ce000cc0,[0x8303ccc41d62,0x833bccc0ac02,0x64381857acc2],[0x1cd62445311477840342efb4005d,0x1696a1c7331e31040522b3d83840,0x1ee6b16a0a507314831038fc484c,0x16753da643983104052278b85840,0xed521e9331c31040522e2e86840,0x1cd6292f320e52040312f8487040]),
(0x114c201eb8200630078700ffc00,[0x62221a102cac,0x432840d42c8c],[0x1cf3b50b4a88331441031cc80a98]),
(0x1198023f0f1c1c860c40e060cc0,[0x8302c48325ec,0x12f220025b423,0x4103d4d220e3,0x1281006452c2d],[0x47311e5635c3504085a58b4011d,0x10e5a5ea634610148730ad18058c,0x1a84b1cb328e31040523f8081580,0x1eb5358e41cc5204031275ac3500]),
(0x18219c010e3118809478c6210f8,[0x1c91b4ac09d02,0x60425cd5898f,0xe1b4ac11d01,0x22034c74a9c3],[0x1a071ca40a0cf609635274880415,0xc02882b20d074b9ec6aaf580431,0xc26b9e8230eb2a92100f7f80a48,0x16643527731e520c4102b3c81a40,0x1ea724433a16d214c10331041b00,0x805a92d08d8233dc839748c2015,0x1cf3a96c3250d20c4101750c2034,0xc24950f5106d3b1c102eedc2407,0x805a92d08d8233dc83974882415,0xa24ad881bdae218e102b6182434,0x1ee6b16a4a0e6290620839042485,0xa263dc91accd2214101dc002494,0x1ee6b02b52507314831038e83840,0xc329c4d7b1287296101371c4b00,0x1ee6144b690e65250100ef0050a0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_29 : OK 15 L16.flatten (d15_2_29.map (fun x => x.1)) := bat_ok (by decide) d15_2_29 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_30 : List (ℕ × List ℕ × List ℕ) := [
(0x11e000ffc1c7c1f038380e38000,[0x23788a65808c,0x4f08cc55808c,0x620bd4c20166],[0x12f5906a698a83b04103921c010f]),
(0x10cc099ef800fc3e00070ec6000,[0x43504e6281e4],[0x1ee5a0e663420290624ab1b002e1,0x1696b90a18820398a463f3d80a09,0x1ee6b16a41cc520c410279004a60]),
(0xc2648cd4009991f8c40e01b300,[0x12d0888328106,0xa60a92f6ac40,0x22035e641544,0x41425a30148f,0xc56a9225bc27,0x913c682b826,0x2233daa020a9],[0x1ab2a9e72398100c4941b8c01a01]),
(0x819e430a0310138439341e001e,[0x10d0302221ca3,0xcc0346409522,0x8615e40a862,0x66956223823,0x1a803041214e3],[0x18e798eb6a90520c410272e41940]),
(0x10cc219e7830003e1f070ec6000,[0x183088e6201e5,0x430b1a53008f,0x23608c7201e5],[0x1485a462638a4080e66bdb0008e1,0x1cf3354941d8b20c410152f409e0]),
(0x18381c0103f198808c4fe603300,[0x470b946180a4,0x16e0806432045,0xeb088ca200a3,0xb13cca1a424,0xee100a623423,0x158883339e5,0x20388832adc6],[]),
(0x10e608cf3c107a1fc030061b300,[0x220292333485,0x640254d70448,0x410292d78c86,0x640a542381a8,0x221a92d30085,0x416a9230148f,0x836a54171c40],[0x6e3958b6900f419411267fc0055,0x6e3958b6904f419410267f80057,0x1c33b0ad5bd04104065267f8005d,0x1885b92f534c31148101e96c0073,0x1656a5cc7a861020463934ec0075,0xab6b92f6040a198e81134ec00d5,0x10c5a5ca78c4d3040521e96c00dc,0x1e95b50e6040a3148311e81c0113,0x1cb628e940c4d291e101a3c40117,0x1cd7ad4941cc311481032d140133,0x14c5b8cd7a48100c4741519c014d,0x1c33b0ad5bd04104065267d40151,0x169614c47a8e870c41036b640153,0x1c33b0ad5bd04004465267d00155,0x1ee598a7231a100c484ab1cc0171,0xea619c878c454840d22efd401d1,0x18a599cf6840921d0311519c0217,0x12f5a1ac728c100c4521e81c024c,0x16e61d484b4a31040479a3c4024d,0x6e3958b6904f419410267d40254,0x6e3958b6900f419411267d00255,0x12b618af221ca38403136b64025c,0x147638cf415231348102efd40274,0x1ae7a96848c4730405232d1402cc,0x1cf594c43840c6a12312b1cc02d4,0x1ee6b16a49483120e101b9140604,0x1eb7350951cc520c41032d18060c,0x1ee6b16a48c48398a10139180614,0x16f731493948d30403121210061c,0x16d729ec40403124c521f9140634,0x14732d8f2a1a10248313afc80644,0x1687b8c93b1a52040312b1d8064c,0x14732d8f2a1a32244103afc40654,0x1ee4a9663b1a5204031212940670,0x1ed6296731483139010278ec06c4,0x1cf6ad8950c452040839b9140901,0x16f721aa4948730403132d180903,0xea331657840868c4923afc80911,0x10b799c74948c68c4102b1d80913,0x1af62d4638c452040e4278ec0931,0x1cf6ad89520e3104062939180941,0x1eb729874b4c520c410212100943,0xea3316578c886840913afc40951,0x1ab73d4860c410148931f91409c1,0x1cf4ad473148c68c4102129409d0,0x1eb734c75148312121032d001604,0x1cd7ad0961cc31148102acfc160c,0x16f719aa38c45204084b2d001901,0x1ae7a16c48c473040522acfc1903,0x1cf5a0ec335231148102a1b0224c,0x1ee6b16a49cc520c410239202600,0x1ed62d4941483138c101f8ec2604,0x1285bd8d7148730c4102b8f0260c,0x1ee6b16a4a0e520c4101b9242640,0x1473316e23501024a313efc82644,0x1ee6b16a49cc520c4102392826c0,0x18a5b5e971483104073227a429c0,0x1cf6ad89520e209066281adc310c,0x12a4316e7840520c4733483c320c,0x1ed62d4941483138c101f8e43404,0x1ac73d0a5948311cc10278fc340c,0x1cf6b168494873040312b90c3600,0x1ee42d4731483135810271d83604,0x1ee6b16a49cc520c410239303900,0x1ee59d0660c4d4840522a1b04113,0x14c5bdae48c4521cc10227a44630,0x1cf6ad8951487304031239204900,0x1af6296848c452040e31f8ec4901,0x1095b1ee69cc52040312b8f04903,0x1cf6ad89514883840311b9244910,0xea32d847040d40c492befc84911,0x1cf6ad8951487304031239284930,0x14942d8f7148101cc313483c5103,0x1ee6b16a48828398a4181adc5203,0x1cf6ad8951487304031239305600,0x1af6296848c452040e31f8e45801,0x18d721eb50c45204073278fc5803,0x1ee6ad8941cc520c4102b90c5900,0x1cf4296638c452040d6271d85901,0x1e85392d61cc10148312d4e06600,0x10f525cc6840730c4522d4e06900,0x10f525ac7040520c4732d1c47100,0x1e85352e6148101cc312d1c47200,0x16d531e94040311cc5238fcc7600,0x1ab53d8848c4101487338fcc7900]),
(0x118383e3f001f87e38380e38000,[0x85018433b428,0x4100da5510ce,0x8501843405af,0x6268485724c0,0xc46944179c60,0xc409462401a7,0x2220da5500c9],[0x1ec690683b922080c55a91e40079,0x18f6906e4a0e62ac410291e4010f,0x16e68c4c43cc5228203a5ce40149,0x16e68c4c43cc5228e1025ce0014b,0x1cb68c4f33107080a4525ce00159,0x1ee58c4c68405224e642b1c801c9,0x1cf58c41031a7320a44ab1c80349,0x1cf6ad8521cc31242042b9280409,0x1ee6b16731483125410238fc040b,0x1cf6b16521cca080624a38fc0419,0x1a9531e52040b3990313b804041b,0x1cf6ad8521d031242032b9240449,0x18e7ad23134c5228e1021234044b,0x18b7b505219c9080623ab8e40459,0x1cf6ad8521cc31242042b92004c9,0x1ee6ad8741481018624ab9240509,0x16c7b5067148311d2102b8e4050b,0x1cc7ad2d30c47080a45212340519,0x1cd62547794c10206222efdc0549,0x1ee6ad8731481020624ab9200709,0x1a9531c52040732c6243f8041409,0x1cf6b10521cc10292312f8fc140b,0x1ee6b107314891882052f8fc1419,0x1cf6b16a4a0e2080a4199ae03007,0x1ee6b168398a2080834ab9003401,0x12c52da4198a2081e83b83e03403,0x1ee6b1683a92520c41019ae05038,0x1cf6b1662a0e41a44102b9005408,0x18952da62906f41c410383e05418]),
(0x11cc019ef800fc3e00070ec6000,[0x2250ca433407,0x62004853a9a6],[0x1ee5a0e663420290624ab1dc02e1,0x167535e918820320a47338b80a09,0x1ee6b16a398a4188204a390c0a61]),
(0x1870181c47f33a3098e00ec6000,[0x23788855812a,0x430bcea28164,0x430a8a9301eb,0x620bceb20145],[0xe44ac683158e5344103dc78002f]),
(0x180e1c0108f160809363d88401e,[0x16e2804121903,0x7719a412861,0xa04392d10d81,0x10c280226bdc9,0x41730c72bc08],[0x1ee6b16a4a0e6290620839100415,0x1ee6b16a4a0e62906208391c2015,0x1ed7192b51c8560c4102312c30a0,0x16e6a587799052040312a3203280,0x1ed7206b51cc96148100b1943840]),
(0x4cc219ff800003e1f070ec6000,[0x4160c85301a7,0x23008e623d85],[0x10f52c204b4a4188e66391d808e1,0x1cd62d49290207986241f8480a09,0x10f52d2d080a4188e66391c40a61]),
(0x18c038021800c0f05778ae01c38,[0x4309d6c73c05,0x61689c559c09,0x620aca0635e9,0x221a4e06b98b],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_30 : OK 15 L16.flatten (d15_2_30.map (fun x => x.1)) := bat_ok (by decide) d15_2_30 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_31 : List (ℕ × List ℕ × List ℕ) := [
(0x1cc099ef800fc3e00070ec6000,[0x620a9e7280c4,0x61508c723c05,0x6150885301a7,0x2300885329a7],[0x1ab531ee3a020188a4324fd802e1,0xef5352818820598a47338b40a09,0x1ab531ee18820290e6424fcc0a61,0x1a95a9e818820290e663b7245401]),
(0x18c038021800e0f053782e21c18,[0x4168c055bdc9,0x2270ce56bc09,0x4103da361567,0x6d0816972845,0x2203d2b38d85,0x1ee29c6220026,0x2200d8b2a5ed,0x227006d3ad25,0x16010d8f6a829,0x1a902dc140c4a,0xe39504134c1],[0x1ee6b16a4a0e62906100b92c2124,0x6d7b8c541d4962c8100aea03180]),
(0x18c038021840c0f0474aa8018e8,[0x12208d0b73580,0x2c00d0b3a44f,0x1035a4416b980,0xc209d0e7900c,0xc3004a74bdcc,0x49585a81b80c,0x1810092b3a06f,0x1e008cc759582,0xc305483ad2f],[0x6e629a9121e12ace6201ac41406,0x2715ac09d6f2212a30f8242083,0x2715ac3856f4114930f8242105]),
(0x18c018121800e0f05378a621c18,[0x1cf29c0223026,0x1ac5a42253808,0x1af00c412156a,0x1c30342221528,0x1835a5e14004a,0x1ee29c2223006,0x222adc97b1a3],[0x1ee6858b5250731483103934101c,0x6d7b8c541d4962c8100aebc3180,0x1a3239073154962de100aebc4604]),
(0x194001e101f700301f9f0039c00,[0x622bd0102c8c,0x23008a47310b],[]),
(0x18c038121900c0f05378ae00c38,[0x6c13d2b3a820,0x221aca0635e9,0x2219d202b98f,0x4163d2301567,0x4178d8b024e5,0x61608ef49560],[]),
(0x1078183053e3e206c3b01800cc0,[0x83381225bc26,0x64381664a8a2,0xc559da823803,0x4149d8e1a004,0x644bce102c4a,0xef2256a13061,0x835a8e57a4c0,0xea1ad2f2b486,0x413a50e1b004],[0x16362045391a97040653e5cc005d,0x1a85a98f21dc530403124f60015c,0x1e752c8d621c310405324f60044d]),
(0x1900066101fc003060070effc00,[0x622840a7b88c,0x437916162805],[0x10a5bcae20d8d3244101f5bc4828]),
(0x1076240f830702c6d39c000401e,[0xed118a803829,0xc7401a122443,0x1a1388a033d09],[]),
(0x1059a4338c041b1e4f708003300,[0x22220ed4b860,0x220388d320e5],[]),
(0x1047a58383041aa6e38c2067000,[0x41401a7224c3,0x1a13880533928,0x410348e31509,0xed098a943c40],[0x1c8525856ace613c610128140057,0x1c8524ac388cd5bc610129000117,0xea3218b2bd2470403136fc83013]),
(0x18c038021800b8e658733823018,[0x4133dc550ce0,0x413b9e500cc8,0x1a370022228a9,0x68534224b80b,0x223950e034cf],[]),
(0x10f0601c1e30c0ce671f3e00000,[0x6229de103086,0x626040f395a6],[0x1cf6354941c833144102d2f42078]),
(0x1980300e3001a1e0f02c0e60e18,[0x226aca34bc0a,0x415246d61560,0x2252c0363da9,0x415246d61567,0x4158d2d0154f,0x1230b4055b84a],[0x107725657b5462304100dad01520]),
(0x18c038061800d0f054592c11421,[0x4103dab28d44,0xcd239482a402,0x102524865b80d,0x406a4ae5186b,0x2078c855b4ec,0xd10c85585c9,0xc179d4c2a004,0x1e8628e659001,0xc13bd0c2a804,0xcd711282a802,0xcd7090922805],[0x1ee6b16a4a0e62902310392c02a8,0x1ee6b16a4a0e62906208393804b0]),
(0x18c038061800d0f054592e11c20,[0x64088e56b9e0,0x6a5898f68029,0x1ed0880322caa,0x1af104045a8a3,0x1404a04d61166],[0x1ee3958d5a06232424029ed41288,0xe57b8c91896863420229ed44228]),
(0x18c0b8021800d0f055782c11829,[0x1034840e59dac,0xd4a04a0916e,0x1034840c71d6d,0x60704493ada5,0x1c00a0a7490cd,0x1035a4e16b982,0x1004854c6996e],[0x1ee6b16a4a0e62906208393c0845,0x1ee3958d5a06232424029ee81288,0x282286f1156c3b5c901a2183088]),
(0x18c0b8021800d0f254782c11823,[0x81320ae034ea,0x287112d3a806,0x1a6239482a422,0x101029cd61126,0x81719a0428a7,0xe60808543dcc,0x60918a2bd07,0x1c140087694c9],[0x402b8e16b1045bd461a782404c8,0x6112d0d3b14523dc901a00424a0,0xe57b8c920d686344102a9f04228]),
(0x18c018061800c8f0543aa811023,[0x2311882b94f,0x10a0b4c44880b],[]),
(0x1059a4338c021b1e4f708003300,[0x64134074bc28,0x1a2204074b868,0x223b88d32005,0xa64398a0ac02],[]),
(0xa58643090320218a3c319833c0,[0x2011d83711e8],[]),
(0x1386220fc00260e08343e003fc0,[0x83689c00ace8,0x35914e11d21,0x830b5683b840,0x411a0ed5bc04,0x33904152dae,0x8302da270509,0xe02354e09862,0x83581ca11d21,0xb1a1490b082],[0xa6220e972de31040c6a9eb40e01,0x148299276bc8b6040313a21c1190,0x1cd61de95216101483119e30304c])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_31 : OK 15 L16.flatten (d15_2_31.map (fun x => x.1)) := bat_ok (by decide) d15_2_31 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_32 : List (ℕ × List ℕ × List ℕ) := [
(0xa58641890720a0ca8c80d81789,[0xe053d6e11023,0x853204c59dae,0x1a033168110a9,0x1a06186241125,0x151cab7a1c3,0x14009d23589ee,0x3124ea685ec,0x1285948d0b0ce,0x124188ad7998a,0x168039a6090a7,0x1a603168490a2,0xc06b16811489,0xc6986241125],[0x12f5150220467581cd61a58800c5,0x12f5150220467581cd61a59800cc,0x1ee6b16a4a0e6284831039440311,0x10a494402056e68dec31e3d00322,0x1ab508a1190e97010f61b3700330,0x1e951dcc5b4652010111a598044a,0x14e6b12732065201e112d5c8044c,0xe8104066ad8a2152e78e9c8044e,0x1071292f239816940b30e9c804cc,0x1ee6b16a4a0e6290620839500622,0x1e951dcc5b4652010111a5880642,0x1cf69861288ec491685039500885,0x1484b9e66b16520c4101e3d00891,0x16d5250c73ce2180a409b3700911,0x1cb79d88498606a8222914fc104e,0x1ee6b16a4a0e6290620839581085,0x1cb78985498206a86741179c10cc,0x12443d4e61dab2984100e6501105,0x18e7a12b6a8a2180e60933241111,0x1cc788e1198a86812a5933241310,0x1af704cc59043524e80174801405,0x16413dc76a8a142403332e4c140c,0xc1681047adcc29d221aa0fc140e,0xa1139ed428c301c8962d5ac142a,0x16e7806869c224a98629179c144a,0x1af700cc59043524e8096040144c,0x266b123289c079d0b22a0fc148c,0x1a950023588a773d864115e014a8,0x16e78025688674a9864114fc14c8,0x1cf69861288ec491685039581602,0x1ed70ce0520415a4c46174801604,0x8942c40285af6194770e6501610,0x12d51d88718a05bc221915e0180e,0x2510c8c024ce41dea6ad5ac188c,0x1484b9e26b16520ce009a5b0202a,0x8a1a040604c96acaf3bb9042222,0x14e7a125589ac00ce121a460242a,0x12f515026ad87305c3012408244a,0x18b6a4e5099e272064501e6424c8,0x6703dca5a5ac2988808a514282a,0x1af7254c41cc520c4102d49c28a8,0x16c6886a711e90a0e6281e64404e,0x1e951dc030d856850b11240840cc,0x1ed71440204c940d4762d49c482a,0x1441a4a76bcc862c4103b9044881,0x10a494e12016e68dec11a5b04888,0x1ca7b0e4005a858d2229a460488c,0xe3030812a1af599c950a51448a8,0x1a8530a3591e0718223a72f86028,0x1042a9225b1a67b8e008f7f0602a,0x4f29023418ed601c952d608604a,0x2331c4e5bd4d020ac49330860a8,0x1e22b5ca624e4400261ad60860c8,0x10d50027709ec598a41a72f86808,0x61334a9031475a04f713308680a,0x1af7002c588865250728f53c6828,0x88298e1781aa5b92c10f7f06888]),
(0xa58641890720a0ca8c80b81b89,[0x20728c57a567,0xe053d6e19022,0x4060d0449daf,0x6203dac51127,0x5599416a5c8,0x4303dac3a48a,0x806a06259d86,0x313dac51127,0x180208cd1a50f,0x1a04184c5a485,0x14009d2f5886e,0x21bdac3a48a,0x1271386f5048b],[0x1ee6b16a4a0e629062083940002d,0x1ee6b16a4a0e62906208394800ca,0x1ee6b16a4a0e62906208394c0125,0x1ee6b16a4a0e62906208395c0292,0x1ee6b16a4a0e62906208396002c2,0xaa40cc46096d0052f71da180312,0x163615a4305277280f1238d4042d,0x14e6b1251a082081e63ad830044c,0x462902f0206b638e95357a4044d,0xe520c096ad8a120cf7069c8044e,0x18848027289aa73d63312e6404ca,0x1a9521c519c820818b33ec640642,0x1484b9e46b1673144100e46c0829,0x1ee6b16a4a0e629043007958082d,0x1cf69861288ec4910b02b950102d,0x1af70c8c594c752441022c84104d,0x1c47a9a81812661c222ad4fc104e,0x1af7048c598435250701607810ca,0x12443d4e61dab2984100e5d01105,0x12b41980734a323d47106eb81282,0x1ac590aa498e8780620bb8e01310,0x1af704cc59043524e80174841405,0x1641bdc76a8a242401332e10140c,0x1af704cc59043524e801747c140d,0x1ea58106610236b8e22a6bf0140e,0x10e798e51a882081ac4ad9001429,0x1841bdc76a4a20290132eda0142c,0xa1010483b9a952ccc78f4fc1441,0x10638c8d495cf5b04102b6101449,0x1af704cc59043524e801609c144c,0x1063b9ed2086a004a962d8fc148a,0x1a9500a159c6473d864095b014a8,0x1af720e658803524a40b160814c8,0xc46a4ec1a902080ae7af8741602,0x18d591257a9c2080c819f8641604,0x82594ee0b0cd4006a4bdfc41610,0xa1010483b9a952ccc78f5381640,0x2510c8c024ce41d4f5b55ac182c,0xca5808f38d287358508ac1020ca,0xc7410616b9490098b7956042449,0x12a4316d091cf10ce6281ff024c8,0x1af7254c41cc520c4102d4ac2829,0x80398aa6b16973c681064f0288a,0x1af7254c41cc520c4102d4a028a8,0x1ee6b16a118244006939795c402d,0x61220ca014ed6244e7ad5a4404d,0x10e784cb2a4e41898d02a06440ca,0x1ee6b16a4a0e6290620839744121,0xad5a0c97a9c20818321e578480d,0x1ca7b0c11a1a05912511e66c4828,0x1ee6b16a4a0e62904100f9644829,0x1ca7b0c11a1a05912511e648482c,0x1cb79d840290130d222b5608488a,0xe3030812bda8599c950a9d048a8,0x1ee6b16a4a0e6290620839784920,0x1ee6b16a4a0e62906208397c6021,0x21902d324aa7b98b41f5686028,0x232144d5b9090298779ada46029,0x18e22da72a8c2081e848e7a86048,0xc3220e16b9490098b7959086049,0xe9619051b4820814f72d560604a,0x21902d324aa7b98b41f56460a8,0x1c96ade6500e520c2243308c60c8,0xa8100cc1a8875b52e7866186801,0x6d2818272de730549412e6c6808,0x6d2818272de730549412ddc6809,0x1a8515c2784e322c0c49a0fc680a,0x82581a6731e83946a4873806828,0xe3235ea705696080829b7f06888]),
(0x105e210f8c04621ecff00000cc0,[0x640b40943847,0x1a21840943c87,0x833a1a228026],[]),
(0xa4a640c90322206a8c80781ee0,[0x643810b0b5c2,0x22024ea63c6d,0xd6250508cc2,0x4418ee6bd6c,0x603a90b115c1],[0x1ee6b16a4a0e62906208395400c5,0x810184a4b0e87b8656af8a400c9,0x16f71c8d1a84929901032f0001e0,0x16e79128298e31040c6aaf540449,0x105238cd5bd4760d2100a9c008d0,0x1ee6b16a4a0e6290620839641085,0x16d5250c73ce42886101b3dc1114,0x8258586735e8394035274841405,0x8258586735e83940352747c1409,0x10a490a76996c73c4100f7fc6210,0x1ed1190551c8c5a46103a2406220]),
(0x18c0b8021800d0f2553aa811025,[0x1c4304482b407,0xcd220ae0044a,0x1c129da332404,0x908d0d62dc7,0x26916a2bd0e,0x1a62082e51500,0x1cd004441a0a9,0x1c13b4c44a0a3,0xc021d017b1c5,0x13b98922066],[0x1ee6b16a4a0e62906208396808a1]),
(0xa41e46090320228a0e03039cf8,[0x18a48c85101e1,0x183025017b445,0x221a12d02d8e,0x18d0250228c24,0x6c480222a1af,0x18a025e508c82,0x14c1a4af09002,0x221b54062d28],[0x18a4886b390a16a00673e0200309,0x661158a49d0d23dc102ed641054,0x1484b9e36b1673148100a4ec18a0,0xab13cec40dc9229a101b4104884,0x1e469dc240cc55a9210332086084]),
(0x18c0b8021800d8f0553aa811424,[0x446a0ae51820,0x2e6906511c08,0x1c4104c069d05,0x2e6912029d02,0x1056892e51824],[0x1ed01165424ca3844363831421a0]),
(0xa41e46091320228a0e03019cf8,[0x14c1a4af09002,0x1801a5027b425,0x14c024af08c82,0x14c48c85101e1,0xa48c8f09ca2,0x18a48c8f0b8a2],[0x1ab639e941d462906100b5f001c4,0x18a4886b390a16a00673e0340309,0x48099a551c891bc0b63a2180609,0x1ab3144c721e91914101f2900708,0x1484b9e66b16720c410164dc08a4,0x661158a49d0d23dc102ed641054,0xc43890f5b58e2a8610277fc1508,0x1ee6b16a4a0e62906100b96c1608,0x1ec7288b489a8398a100ee0c4884,0x1882ad267354f20c4101f3f448a0]),
(0xa41e43094320238a0e0381cc1e,[0x18a495e408062,0x1e428c0c3992a,0xaa481e309c82,0x18a49483101e1,0x18a2a48f08062,0x1e050dc7218a9],[0x18e798e92216d50c4101732801d0,0x18d41c44729eb194c1024f300704,0x1882ad267354f2040311f3f84890,0x18d41125729eb3040311cfb86810]),
(0x18c018121800b8e65873b023018,[0x413154f38c0e,0x413150e3b40f,0x6e03422220a9,0x10f0284158ccc,0x1ed00c4159544,0x1ca02022499ac,0x4100dcd5150f],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_32 : OK 15 L16.flatten (d15_2_32.map (fun x => x.1)) := bat_ok (by decide) d15_2_32 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_33 : List (ℕ × List ℕ × List ℕ) := [
(0xfc207fe60300ce67070e00000,[0x2200cc7634a4],[]),
(0x1b0020b260029946533cb90001e,[0x1af3948311801,0xe62bda218024,0x1af3144121c03,0xe6794640b402,0xd2b88b128e1,0x1af3946409962,0x223b9e92a00d,0xc76944123dc3,0x646acca3b005],[0x4d4a9e662c6e204083962301221,0x1cf1adac32922220e10162304144]),
(0x1079a433b0019a783fc31860000,[0x4628483381ae,0xa60b50e20043,0xa66892470061,0x413350e180a4],[]),
(0x1b0020b260029967433c990001e,[0xa069c411bdc4,0xe66940413c61,0x227a0e92b806],[]),
(0x1999c3130c7e060c0c0000001e,[0x51192a71027],[0x1ee6b02b52507314831039703030]),
(0xa41c47090328218a0e0381cc1e,[0x1aa2a56220023,0x185035e40a462,0x837a4cc2b40a,0x145481e409c62,0xac6a48313c01,0x1aa0142222563],[0x18e7950a31d6d20c410273281520,0x1c311d054914b3040f63762c4901,0x127690ae5998f504031236446300]),
(0xa0a640c90322206a0e00ec60f8,[0x6f128c703829,0x638d0b135c1,0x1aa0256509062,0x1af03041424c4,0x201192d3b06f,0x14601c2270deb,0x1806a5040bca2,0x220192c3bda3,0xd4b06229824],[0x2a5b9e92990461da31034641414,0x1631308f3152e4354101f5841424,0x1af7254c41cc520c4102d4882814]),
(0xa4a640c90322206a0e406c60f8,[0x3399680b5c2,0x14619c0e13d61,0xca19c415bc0e,0xd198a80b162,0x14601c4158dee,0xa06906b62909],[0x16943546614e323dc100af0001c4,0x1cc784c011483434e952f55c0215,0x18a4886b390a07182d43dfd00311,0x1cc784c011483434e952f5381015,0x1484b9e36b1673148100a4bc18a0,0x16f71c82315ac5250100ef002520,0x1c311d054914b7b1a101b62c28a0,0x125120c3734ef62d410132b848a0,0x10a11cc46946b639e10278006820]),
(0xa49e47090320218a0e0189cc1e,[0x1ac2a50218024,0x18a495e410061,0x456840b62909,0x1a02b16821843,0x14d0142222563,0xa06a4221a984],[0x1ab639e941d4620c410175e001d0,0x16e38da2230c543d2102b2681414,0x1484b9e56b16730c4101247418a0]),
(0xa49c47090328218a0e0181cc1e,[0x14d2a56218024,0xac6a50220023,0xc4b5e411861,0x1402a4e413c61,0x14d0144122563,0xac034411a504],[0xe64396c2a5ed504031122f401d0,0xe65312e2adaf404031122f41520,0x10a490a7699631040c73f8004301,0x10a11cc46946b4840c73f8004901]),
(0x10fc201e660300fe7f070e00000,[0xa7310624802e,0x43095a7600c4,0x432040c33ca7,0x43384a4030cd],[]),
(0xa4364c09032025085c15071b89,[0x1a36082822c09,0xa06190149daf,0x1202314f694c2,0x3435c20916c,0x206a0c519d8b,0x12c690a613c03,0x10102d8d71467,0x1800b5e6410a3,0x1804986d78485,0x1a01a12c0944b,0xc503dac3852a,0xd2b16848826],[0x10b69d261a8ac7104103f8601510,0x270258852da27b8a419ae641831,0xe3539ec209a6415200aee641891,0x1263b50b130aa0046473f8604805]),
(0x18c238021800b8e65c73b003018,[0x2228cce6a0e0,0x4e08cc7400ad,0x6e134e541020,0xa20b9e6180ed,0x226a0ae0186a],[]),
(0xa4664c0807202448ac0606b685,[0x1a12316349500,0x148dea638a4,0x1a11b16848085,0x640a12c7340b,0x851a56a6182d,0x50a98f1992b,0x1a1190a062d28,0xd2316349502],[0x14e6b1240206579c4b09a00408a1,0x85389634b1467350103e03c1414,0x1456006132d2d389c879066c1428,0x1ca7b0c919c44004a86af8284881,0x1a81a4cf5b88c004aa38af906009,0x87520c97adc313001696cdc6081]),
(0xfc207f660300ce7f070e00000,[0x43095a7600c4,0x6209d853008d,0x432040c33ca7],[]),
(0x1b0021c260007a984f33e603300,[0x41690c71bc0e,0x1af11c642a426,0x1a1008c521d6e,0x6411dc07a5a1,0x4169d66180a4,0x1af088c5180e4,0xe17888333405],[0x8d4a9e65b1c3120e101621c1244]),
(0xa46648c903202608cc060e30de,[0xc91314f69420,0x460bdac50127,0x41324ef6814c,0x224bda601d8a,0x22324ea601ed],[]),
(0xa4364c49032025085c05071b89,[0x12c0b5e6190a0,0xa16190049daf,0x1893048068de5,0x92306d3044f,0x1893048d28c0f,0x1a060ca14ad02,0xc0794893a981],[0x4b0a58a334a37b8e4021ec40312]),
(0x18c0180a1800d0f05449a811465,[0x18d4242b70d40,0x295b58803943,0x433d0a28447,0x1800bd0a39963,0x124119a803945,0x18d5a06153809,0x1404accc6bd02],[0xcd1a98f005047152758b93804c2,0x6443d8b328a2734e90839381340,0x245bd833b4a970946402d443180]),
(0x1b00231202c9806730076759220,[0x64629e24002b,0x1436016713501,0x220106c33d4e,0x740d2d6156f,0xb4292d238ec,0x4103dc6610a3,0x10b51c806a583,0x64030415a9e8,0x14f0302238c88,0x6a031a712161,0xe81ade05258d],[0xa87b8c451d896856310346c1054,0x1ee6b16a4a0e62906208398c1205,0x1834a0af7114b3b44101b4182608,0x2d7b98b51cc94148310346c3600,0x1a74a142710ab1b1e101b4184054,0x6a21d062a5eb6b8410330fc4888]),
(0x1b00231202c9802f300b6759220,[0x14f60c8238028,0x1ea1b04139008,0x37950713521,0x67020a953dac,0xc510e813d61,0xa1b1a70ad02],[0x1790c341d62634ae4aa6101015,0x1ee6b16a4a0e6290620839881205,0x80a5c4530c75b5e21977f43201,0x8d7b98b51cc94144100f4603204,0x1a4321e22ad437258101f2083210,0x2d7b98b51cc9414831034703600,0x10329189538c75b44103f7e440a8,0x1cb7b506610a21a92101e67041a0,0x432a1e732d44725810372084520,0x6a21d062a5eb6b8410331004888])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_33 : OK 15 L16.flatten (d15_2_33.map (fun x => x.1)) := bat_ok (by decide) d15_2_33 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_34 : List (ℕ × List ℕ × List ℕ) := [
(0x1b00231202c9806f30076758220,[0x6413d4c32020,0x221bd4c29006,0xb4292d238ec,0x180510e813d61,0x14060d6713501,0x220106c33d4e,0x1ea0302238c88],[0x1ee6b16a4a0e6284831039801054,0x1ee6b16a4a0e62906100b98410a4,0x1cf5b54931062080ac41f9101205,0x1834a0af7114b3b44101b4142608,0x1ee6b16a4a0e62906100b9944054,0x1ee6b16a4a0e62906100b99840a4,0x1a32910f730ca49c4102f8584188,0x6a21d062a5eb6b8410330a84888]),
(0xa06e4c090320a448ac06263285,[0x6d010a958588,0xa9018616354f,0x25029a332567,0x1a90302311486,0xa1029a958cc7,0x163005042b5ca,0xa90186d7858a,0x1206b02511864,0x2302d2d5148e,0x1a90302510cc4],[0x18418520515a67b8eb1217cc1115]),
(0xa4664c0903200668fc36063300,[0xa613dac3a420],[]),
(0x18c0180a1840d0f05469a811065,[0x1e80996a20980,0x18103d0a39963,0x1843040f71d48,0x184304083a9cf,0x147321e262c81,0x8c3040e51d0f],[0x1ee5a5a0398650a88c122cdc2980,0x1ee3a980598622242d2a2cdc3088]),
(0x18c0180a1840d0d25478a811065,[0x8c0994073d07,0x1ca0a004634c9,0x1e83280c12c24,0x1c00b08619d09,0x8c3040f428ee],[0x4d425c509d8023d4658ef903088,0x1a273d073158b5248100ef904e00]),
(0xa03e4c09032225083c05858fc0,[0x22235c362c09,0x12d0306230485,0x22680644392b,0x8048dea0b8c2,0x4168d0b4b804,0x1135cb20d0c,0x20691021b989,0x41201ac72123,0x183684c95a882,0x1804b5e5120c1,0x8348022339aa,0x22691634b80c],[0x14e69523608867ad0101d894112c,0xcb690e54a14c70c4103f7f81414,0xa35344f3398821d610266701424,0x1ec6882600ce42a9095bb93c6009]),
(0xa42e4c49032025086c05071b89,[0x189690a613c03,0x2d2b16830c09,0xd0a12c588a3,0xc02a98f39121,0x1ac4844332005,0xa60a4ea63c0d],[0x1ee6b16a4a0e6290620839900305,0x1ec6882600ce42a92b72393c4890]),
(0x1b02230202c98067300f6778300,[0x641398a32c20,0x6a610025b828,0x411900c73d46,0x180510e813d61,0x412194e79460,0x1441b1c258028,0xe099432b482,0x6e028c15904d],[0x1c27a88c495033ada101b0a800ac,0x1424acc8395cf231a100d97c260c]),
(0x18c0180e1800d8f05478a819822,[0x225a9a879120,0x416916a03d05,0x1414116203da6,0x1205b58813943,0x1af0880b28d44,0x20b5e550c89,0x1e80a8061308b,0x1405858879922],[]),
(0x1b00238220c8c137148308ddc20,[0x832b9e268029,0x14f4308230027,0x42b9024a82d,0x22780851b90c,0xf430a138c46,0x410118873d45,0x14f0204133087,0x64014224b9ed,0x1ea62166090e2],[0x882adac33d2a71c2310388c02a8,0x1ee6b16a4a0e62906208399c0c05,0x8c3b963315a943d4208399c2601,0xac43962399aa4bc610139a440a8,0xeb4a1a1538a67918310388c4114,0x1ee6b16352507314410139a44118,0x1ee6b16a48d07314410139a84128]),
(0x1b0022c21308191f038c801bfc0,[0x14f620e428066,0x1ea3b0c522003,0x140621661b4a4,0x1ea3b0c522163,0xe063d65224c3,0x14f620e5204c3,0xe8530c51bd64,0x1ea3b0642a006,0xc51ca623d63,0x8343d4c11c01,0x647a0ec12801,0x107530642bc06,0xc3a8a61a164],[0x1a76292e79963114810236502640,0x1ee6b16a4a0e62840418b9b04091]),
(0xa43e4d09032025087c05058ee0,[0x1ac10c8941820,0x1ac1250321420,0x1836a50230025,0x4d08c894018b,0x1a20b16848064,0x1ac48c05120c1],[]),
(0x18c0180e1800d8f05479a811026,[0x1414116203da6,0x227a8a4034cb,0x226916a03d05,0x148134c44802b,0x2a4116033da2,0x4a434c458029],[]),
(0x18c0180e1800d8f05479a811822,[0x416916a2bd00,0x2a4116233da0,0x22535e44140b,0x1121e46994b,0x1ed1046052ca4,0x817984a3a005,0x1e85058011964],[0x71248f3050d5b1ca28e9f03088,0x1697b82a194e66808860acdc4441]),
(0x1b0423020189806d300e2b70609,[0x10e6808a30969,0x1405848e38dac,0x2859c0c4bd4d,0xe6848a48d65,0x2859c0963daa,0x149dcd2a96f,0x1c8034444a8cb,0x1603b58a49028,0x1a05a1c439949,0xa239835844d],[0x60784c52292e11d0b63799010a8,0x68308803bcac0a92b73793c11a0,0xc910cac3856a7b5047037482015,0x1ee6b16a4a0e6290620839ac2205]),
(0x1b04230201c98067300b2f59220,[0x1401b1c23902b,0x220398a28c86,0x75a06c6bd49,0xa610614384b,0x2200c8a2b98f,0xd5a1c449947,0xa610eb0b502,0x18050d070bd62,0x805390d11961],[0x60784c52292e11da85b399000a9,0x1ee6b16a4a0e6290620839a00291,0x1627b9062a48369d410330ec08a8,0x1cf5b4c5129282040c19f82c1051,0x663958222dae4a1e1029ebc1058,0x1243158b51dcd43c2310371810a8,0x1617b8662894d62407221f141241,0x1cf6a18222ce3494c1029ebc1850,0x1cf6096321ca85352101aee42207,0x12762d04718036bd411178642245,0x1ee6b16a4a0e62906100b9b42504,0x857b8ea6990b6244100ef242604,0xef2b94360162690293233802605,0x162424ea699e4638a100edfc2644,0x6a03d04719896ace11178643205,0x857b8ea6990b6244100edfc3604,0xe552483138cb6040d43e8c440a1,0x10329189538c75b44103f7e840a8,0x1cd49cc5229e3104085b39904881,0x6a21d062a5eb6b8410330ec4888,0xe233589538a85906103f7e848a0,0x1a173d8b51cc94148310371848c0]),
(0x1a01a7024c106279330079e001e,[0x4c0a568280e6,0x416256733505,0xc0a4e82bc46,0x41600e833565,0x64944123983],[0x1ee6b16a4a0e1018a418b9a40145,0xeb4a1aa714c313c8103388c0147,0xe8525cb3148f604031376384c10]),
(0x1b002272380819a713e0006701e,[0x10f2b04719804,0xaf400640a582,0xf414411a4e4,0xc543c411a4ec,0x741822539ec,0xa043c643a582,0x543c640a582,0x82b047199e4,0x1ed41441224e3],[0x8c3b96331441035287ab99c0285,0x10d7b8c521d8b50403126ff00d20,0x1454a18f718eb684031125d42850,0x1454a18f718eb6840311260c2910,0x67115ac4a80b205ee3220644095,0xa832dac7a5c720c4102b2e44520,0x1af4396a4b0c520c4101f1e048d0,0x12e6bce62a14b204031331444920])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_34 : OK 15 L16.flatten (d15_2_34.map (fun x => x.1)) := bat_ok (by decide) d15_2_34 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_35 : List (ℕ × List ℕ × List ℕ) := [
(0x1b04231201c98067300b6759220,[0x6c5010713d61,0x14c1810b110e1,0x10038dab6254f,0xb521cd62487,0x6c500e813d61,0x742de36b12a,0x140610eb13501,0x71a0a9635eb,0x1071816a4b58f,0x363d68124e1,0x18a18168090e2,0x1005a92763464],[0x12830d8222caf535c101f5b80217,0x12c6b902798eb2914100ef180254,0x149867711622bd886ab5680255,0x6441d86684450296973f4200615,0x1cc325e2510ab1b4e10217bc0654,0xc97b9a35b142410a101f29408a8,0x16d629cf1a0e6289210137700a07,0x1cf02dac4a0453982a1917b00a45,0x12b60cca6bc052044e3a17d00a85,0xc74ac41021a57b98a1917b00e05,0x149395a82316670c4103def81250,0x12a59982234e57206103ec341850,0x1aa20cae32d8f4244101f5b82207,0x14069c4b4058520cc973f4202245,0x10962caf728cd20c4101f7e42254,0x6e215623b1a64a90103def82504,0x857b8ea6990b6244100ef182604,0x1e57196c49062080e86ab5682605,0x6472cc2628ad4a1e101f7e42614,0x1a3524a7311eb638410217bc2644,0x10e218e35b5855244103ec342d00,0x10329189538c75b44103f7e040a8,0x6a21d062a5eb6b8410330f84888,0x885b9457b1a24986101f29448a0]),
(0x1b04231201c9806f300f6758200,[0x41199442b80f,0x18a010e810d61,0x411808a7b985,0x18a20d6811c01,0x32090c0bd46,0x22180a6639e4,0x110dc66148f,0x14c00d68110e1,0x6063c8239828],[0x12563962690ef1a8c1021f1c00ac,0x1ee6b16a4a0e62906100b9a80254,0x4b291c331d2c6a9e102197c0a8c,0x6e215623b1a64a9e1021ef8102c,0x282244c38deb7340532b960120d,0xe220d89415ea339a102e39c128c,0x1ee6b16a4a0e62906100b9bc4054,0xac439623a5af190c102b99440a4,0x1ee6b16a4a0e62906100b9c041a0,0x16409d022b5835240673e0244c01]),
(0x1b02238220c8c137188308ddc20,[0xb1a92d619c7,0x4140085639ea,0x3538eb125a1,0xa60ccb134e1,0x22281e81b08e],[0x2d23d40189662b92c41f91c0055,0xac43962399aa4bc8100f9a402a8,0x1ee6b16a4a0e62906100b9b804d0,0x8d7b8e610d4962d01016e480a07,0x1eb418ee691222802a1b20780a45,0xc509da87b84950d805920640e05,0x10962cc521d4e685e3100bb40e44,0x1ee6b16a4a0c520c4101f9b01098,0x1ee6b16a48d073144101399410a8,0xcc3b962415a91bd4101399810d0,0x149395a820d8b3384103ded01228,0x1693986f731412144d0217981245,0x1cf5b549314831040c41f91c1281,0x8c3b963315a943d4100b9b81490,0x18a41c8f73562298610248041644,0x16e534e84b1e2190c1016e482207,0x1824994f71c642802d42f5782409,0x67115ac4a82f719005920642605,0x1a37b90c5a44751481019b082e04,0x64ace11150d23dca1b20783205,0xee311622a1e96354100f2683208,0x2b524cf735843a0a3100bb43604,0x6c33962291a943d4101f9b040d0,0x1ee6b164525073144100f9a44114,0x1ee6b16a48d07314410139bc4128,0x1c5625a2598e41a90103ded04144,0xac43962399a91bd410139944150,0x1a47b96a4b0c541c4100f2684844,0x6189412152e3b1ed42f5784c01]),
(0x1b01a30203098079300f79780c0,[0x22531c44006b,0x22728c46806b,0x225390d20163,0x225a80c7110d],[]),
(0x1b06230200c98067300f2f59200,[0x8a1b9826802b,0x6e200226954b,0x6a239826802b,0x143710416818b,0x18a010eb10d01,0x18a00d0b090e2,0x14b68d072300e],[0x1ee6b16a4a0e62904100f9c03500]),
(0x1b2022c22308191f03cc0183fc0,[0x6411de80302e,0x83121c77a820,0x6409de85304e,0xe440c0a13981,0x10419de25002c,0xe3411a25382c],[0x1c5625a2599e720403521ed000d1,0x1477b989434853040312e7cc0ad0,0x10b7b9ac4994100c4521f29c12c0,0x1477b98942c8530403135a6012d0]),
(0x18c021808720e700601c1ee3cc0,[0x1ee1106a0142b],[]),
(0x18c0218085a0b70060161aaba01,[0x1cf20d411140b],[]),
(0x1181c3000d079956f0a80840226,[0xee4942259803,0xad01c225a12f,0xa4b5c15904c,0x8099a43bc45,0x1c95016309582,0x223a006690a9],[0x14242d8969c657b8c10122541540,0x16e1a0ec234aa499e100b5f42034,0x18f434ca22c45724e100dad02490]),
(0x1b0020c060ca1b194c30e00331e,[0xc511d4b7b420,0x22038cb41d49,0x22500a643d6e],[0xcd4292b3bdc520c410322c43440]),
(0x18c0206091a2370018454d061a9,[0x1cf1ad4638022,0xe61882f0296e,0x16a10cef3040e],[]),
(0x18c0200c9622c70003547100ce6,[0x1cf30c8b01caa,0x14b29cc303dc4,0xc75bdc3228a0,0x8371cc55bd40],[]),
(0x18c0206091a2370018454b061a9,[0x413bdc359940,0xe67082b03c6a,0x16a1844e018ef,0x16a1b9e209807],[]),
(0x18c0380019c338f07878f0001f8,[0x430bd2b38146,0x624040e59d2a,0x62585e049d48],[]),
(0x18c0200c9611a706005471180f8,[0x1ee30c8501d6a],[]),
(0x18c0218085a0770060161aaba01,[0x1cf190aa58022,0x1cf1948a58820],[]),
(0x18c0218085a06f0060151caba01,[0x1ee110ab50460,0x16a1844403dc5,0x851bdca0044b,0x221a96f710a0,0x1ee10d642840a],[]),
(0xa41e4c09232426083c05838fc0,[0x3491a232c2a,0x411ad8d72124,0x411b5cb4a08c],[0x18e7a12b6a8a730c41013590010f,0x1ec5b9a30a04a3a406293948012d,0x1ee6b16a4a0e310406293948030d,0x1643292813da760dc10162001424,0x16a490c71bd88689c10162001604,0x1ec5b9a638d2a2140808b9c4410d])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_35 : OK 15 L16.flatten (d15_2_35.map (fun x => x.1)) := bat_ok (by decide) d15_2_35 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_36 : List (ℕ × List ℕ × List ℕ) := [
(0xa4364c09232426085c15031789,[0x4058d44425cd,0xe053d6e28486,0x533dac50527,0x268cc959188,0x16040cee1102d,0x1a040cac5a422,0x18a799c4288e9,0xce2a4ef61142],[0x18e7a12b30867695400935b000d1,0x1ec5b9a33952a0890031397400f0,0x18e7a12b6a8a730c41013594010d,0x1ee6b16a4a0e6290620839c4010e,0x1ee6b16a4a0e6290620839c802a2,0x1ee6b16a1142349d0031397402d0,0xe268d647a1c54a9860819c4032a,0x1a42b1633bd2a088c043b8d004e0,0x65125803854e32da879204c050e,0x14e6b125308ef191000ad858062a,0x1ea391c2635680052628df680650,0xa43a0c36b9405bc490b20e006a2,0x12f5150301c4e6b16131265c070a,0x1484b9e26b166380a41864b8080d,0xe64398f094024a9632354f8086a,0x1ee6b16a4a0e6290620839cc08e2,0x12533d6e1b08201c2a6a18c0090e,0xe64398f094024a96323550c092a,0x1e4728e80b4025b12628df681070,0x696144e584c051da879204c110e,0x12543d4e61da31016131265c112a,0x1ac590aa13c2349cc043b8d01290,0xa8310e07b963534490b20e012a2,0x14c4b9af20865399000ad8581322,0x4950c8d3150c580ef705560140e,0x4943dcc31d606a8a41872d81422,0x105309404856e38de4636040142a,0x184104074256d2994f70f52c1430,0x1810104d324a75a14f70f5481448,0x1074b14b308656b9e00939641460,0x2950c8d3150c588ef7015801486,0x1841bdc7088c86952a02ed8414a2,0x432254c0156d418ef7055601506,0x184104074256d2994f70f5481510,0x4f7250051dac598a41872d81602,0x10c51d25709ab199e00939641610,0x1844b566709e51a14009f8681622,0x1810104d324a75a14f70f52c1640,0x18f71068289a73052a02ed841682,0x102514ce184e05a5e46360401702,0x10c1040573da91914732d73818a2,0xa43a0c06b94c5bd2208e1201922,0x14e7a126030e25b4a41864b82105,0x12f594c23b00e20c2a6a18c0210e,0x1ec5b9a6220aa3a4620839cc2292,0xee619025152f0056323550c230a,0xee619025152f005632354f82312,0xa8310ec7b9605352208e120260a,0x1010304923c656b94732d7382682,0x144180a65a5a71218f706644280e,0x1af7254c41cc4280620ad48c2886,0x16e7a9253090c190e00b54f82892,0x16a4b9ec20865418e00b54f828c2,0x14029067424466ad8f7066442906,0xe54b58b4094673c83005c8c4109,0x109510cd5886c29dc00be93c410c,0x1c469ca34b146089005be3b84805,0x18a4886b390a8680ce7861104809,0x1ed71d6448988314600ab1144904,0x1c7291a613023525005be3b86005,0x1e75b5c8288c4624600ab114600c,0x1821a928011ab29cce7861106101,0x1453ac83735e6089006274c06801,0x188100c571de91914d5866986808,0x1803204921c657b94d5866986900]),
(0x10399c0123f198808c4fe003300,[0xc5129c70342b,0x644098e09c0b,0xa6129c05b4e1,0x7139461b424,0x4131d6028d4e,0x220396428d06,0xee0806433045],[]),
(0xa4364c09232406285c15031b89,[0x4302d8d2212e,0xcf0148a61d21,0xc503dac50527,0x4b00d444392d,0xa603dac3a42a,0xa390af5a4ce,0x472dea1a4e2,0xd40cac5a422,0x1e60148a0a4ec,0xe953d65305c4,0x1800946d7a506,0x12e38d44409eb,0x4302d8d2250e,0x16200d44425cd],[0x1c61bda8009613952c513950002d,0xaa11c8d5852060dc879abcc012c,0x1ab78dc5028cc4a0e11139500292,0x89388a35bd487358009abcc0312,0x12f5150301c4e6b16121a65c032a,0x1ee6b16a4a0e6290620839d404d0,0x202144f3a0ca60dc95b58e4052c,0x1e951dc3015880888d59a5ac0650,0x1282b0ee509a3219eb081cdc070a,0x1e951dc3015880888d59a5b40710,0x12f62d022994e004ed20f5640712,0x1e3235c24ad47004a83314fc0728,0xa81040c1a88973ceb69a6440730,0x1484b9e46b162080e628e9a4080d,0x1664b9e33818112885435858090e,0x16e785286900c29cc250e044092a,0x6f3a02a58880715ac49a040092c,0x1eb72540695063902260e9ec0a90,0xea6802e2a0cb625e220f3980b02,0xa7330446a9c85a5e008d79c0b12,0x87330655bd286b9410097cc0b22,0x1484b9e46b162080e628e9ec100d,0x26034e9291427b98b40f3981128,0x1402b9a65a5e11b0883897cc112a,0x4e618a9684e07916850d79c112c,0x1eb72540695063902260e9a41290,0x2441c655a5ec6a9c011a0401312,0xa43a0c16b94c5bd2200e0441322,0x1ec7256a3a0c520c410358581330,0x2c010ee6a0a2525e658e9ec1448,0xe22a12f0194170dac5939501460,0x8b1882a030ad71de849a5ac1490,0x8b1882a030ad71de849a5b41510,0xed63dc21914b004a941a6441512,0x1811b5c75a9e02888849abcc1520,0x1881bdc53816a090493358e41524,0x1e1225666b940130a838d79c1528,0xe41040c2a8cd42d2e78f5641530,0x2c010ee6a0a2525e658e9a41640,0x4050c8e399015a5e56358581702,0xad23d4059dc64242260f8681710,0x1c22a9a85bd2019c2c21a0401720,0x82339ec52023494eb681cdc1906,0xa6104044a968735e71b14fc1912,0x1a760d6503c8e4a90111a65c1922,0xb088ad48cc7791c85314fc1924,0x1e1718855344b3b123401cdc1930,0x1ee6b16a0a507314831039f420c1,0x1cc3a9e202d2d20c2829a5b4410c,0x4088af1b50b3b1c951a644410e,0x10a5b121291ed3880e30f564412c,0x1ca691e149868288075b14fc430a,0x46290233ac0973d8a4358e44312,0xed615265050b7b883101cdc4328,0x2510c87025687a9cd61a5ac4805,0x1cf68d825a42821ca051abcc4902,0x2510c87025687a9cd61a5b44904,0x6088eb2bc8e4b10d50f5644906,0x1a9515c75904c0a06079a040490a,0x14e790a95b1a20810638f868490c,0x1cb78d84399091142a0358e44912,0x1ca7b0e11a1a92880b21a6444924,0x881a8493b0057b9613358584928,0x16a491ec69c282984070d79c4b02,0xa82286c4b8267b5623839d46005,0x1cc3a9e202d2d20c2829a5ac600c,0x12a414e302c4c6bdc13139506802,0xe5200296ad867b94240e9a46808,0xe5200296ad867b94240e9ec6a00]),
(0x487c8cf201382998030981b300,[0xa60adaa43c40],[]),
(0xa4364c092320a6086c15031789,[0x15a147695c3,0xd1a12c0944b,0x220ccc7352b,0x1c55902a43ce3,0xc04b14f69482,0x120618627b485,0x753d6e30485,0xea03d6e31025,0x14703d6e28486,0x1403bd6e30485,0x189018622b48f,0xa79d2671481,0x8561d260a9af,0xa23d6e484e6,0x1203314f690a2,0x1c009c6b7910a,0xa453c4673127,0x18901862791a5,0xc498627b485,0xf51d26090ae],[0x6d5a0897a9cc088c029e404006a,0x65508880818d4b8c77af90400e2,0x148391211804e5b0cd79704000f0,0xc838c8c525a17adc50098a0026a,0x1ee6b16a4a0e2180a60939580305,0x65404801196f6a5ca3b2e50030c,0xe64398f094024a96369150c032a,0x2b31c024a14e695ec20e50c042a,0x720d0c525a57adc111a09c046a,0x1a853dc438ca0324225b150c050e,0x2b31c024a14e695ec20e4f0052a,0x16e785286100d29cc21aa040062a,0x1e95b1c20202a31ca41b57380668,0x1ea3adc2018236a485432e500708,0xc72a9091b0447b960686044070a,0x6f3a02a588807158d326040070c,0x485902371de90298569b3080728,0x12d5bd4e01cac190c808a674086a,0x1ee6b16a4a0e6290620839e008d0,0x1ee6b16a4a0e6284831039e41091,0x1456a1697b1c2180e609332c1111,0x460b8ef4b10a1816569332c1211,0xed63dca424a15804321a5a41422,0xc80102550d8f49d6e68b9cc1620,0x4609ca95218f1816e6939581700,0x18f720e620c250344952d6242092,0x8f03906484ed289835aa65c210e,0x69618877a1ca089a02ad7cc230a,0x80689634b1467b907286044230c,0x8f709636a9890a0e6281e68240e,0xa10184861dcb20dea4b54fc244a,0x16c690683382753d2201665c260a,0x25942720ded325c853150c260c,0x16a4b9ec41cc520c410354fc280e,0x47300a16a9c85a5e41b1770284a,0x1ee6b16a28c8649c2800b9cc4105,0x1256bd8e19c820282859b308430c,0xa258da45052773d864015a84328,0x6833c8e53527089802ad4844868,0x1cd788c30808a5b1283970404890,0x144184a01218f31dc95b5738490c,0x2321448525e7581cd61a5a46005,0x1cc229e9120e16940b30e50c600c,0x1a2180cc4102b29d2e7aa040610c,0x1cc229e9120e16940b30e4f0620c,0x4368161795c74a98641150c6308,0x1802b8cf4a9030888d59e4046808,0xa1135ca624607ad0721a09c680c,0x188094c071de91914d58a6746848,0x1a77b0c1400434b88552f9046880,0x25035ca624667ac883898a06908]),
(0x18c021e087e03f3060070e39c00,[0x579186524e2],[0x1ee6b16a41cc520c410279d04a18])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_36 : OK 15 L16.flatten (d15_2_36.map (fun x => x.1)) := bat_ok (by decide) d15_2_36 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_37 : List (ℕ × List ℕ × List ℕ) := [
(0x18702460c1e43ec098800039df8,[0xa40352c598e8,0xe66808c724a8],[0x1062b4691308b3a8207b9d8800a9,0x69695066088b3a8207b9d880129,0x18b4b5cf51cc520c41020c5c0187,0x1ee5b54929062618203a16400189,0x1ee5b54929062618e1021438018b,0x1cf5a987698a4188204a23a40199,0x12a5b5cf29186188203a164001a1,0x12a5b5cf29186188e102143801a3,0x69695066088b3a8207b9d9001a9,0xec5a9ee69862290204a23a401e1,0x1cf6ad2a21586188203a15bc0321,0x1ee5b54929062618203a15bc0489,0x12a5b5cf29186188203a15bc20a1,0x12f5358b3a0c520c4103b73c2260,0x1ee6b16a225073144100f9d03480,0x1cf4a18d51c833144102cd6c3c00,0x1496adee21462618203a15bc4109,0x16c535e93a0833144103b73c4418,0x1cf6354b490c541c4100f9d04b00,0x1ee425ac3a8c520c4102cd6c5a00]),
(0xa41e4c09332422883c05019ec0,[0x60711ea0a4e2,0xf4986521d8a],[0x1643292813da760ca103a20000d4,0x18e7a12b6a8a730c410135b8010f,0x1641bdc76a8a009982426e10030d,0xaf70ce4521ab608c10273e820c4,0x4943dcc6954032c271932d8410d,0xc943dcc68d423aca1010de0430c,0x18b6b88f4a906388a100e490490c]),
(0xa07e4c090321a608cc06663300,[0x41035c44ac66],[]),
(0x18601c020f3801803c33799801e,[0x16c2bc41200c3,0x1ee61822200a3,0xa67904c1b80b,0xc50b16f71040,0xc50bdcc00c4b,0x222b166701e8],[]),
(0x18c0b80a1880c8f05478a8090a6,[0x101534c45b809,0x485058930164,0x2a409ab30124,0x142430864bc0b,0x27b0865a0ea,0x1239482a5a6],[]),
(0x18c0b80a1880c8f25478a8010a6,[0x24339483b405,0x142621e64900b,0x86385e272805,0x148489a15900c,0x407b0865a0ea,0x1434c471549,0x80b44a72d24,0x81419ae1140a,0xc021d4f2b041,0x4a4196c23c01,0x1338483a485],[0x1287a8c5385c020c4d62f8300143,0x1ee49cc55350c20c4102f83028a0,0x1cf3a54d31483430400af8385208]),
(0xa4264c09232426083c45018ee6,[0xf490aa09cc2,0xc053c65230e9,0xa33c674b8a4],[0x1ee6b16a4a0e6290620839d800d1,0x1ee6b16a4a0e62906100b9dc00d4,0x70890c7b9655346921a23c0429,0x693144d721ec5116101f24c0708,0x1e77258852da4188a101b550082c,0x14e7a124330075b4a110e61008c1,0x65124cc2214d7b96101f24c1128,0x241c256b94c5bc6921a23c1301,0xac20c493b90f599410371e81424,0x6913146214e86b9e102ee0c1428,0xe620c4b4b94f6a1810172781520,0xa31308f3396941d410371e81604,0xe31188f439ab525810172781608,0x6c52448715a6391e102ee0c1700,0x1484b9e76b164018a110e6102091,0x1e961dc412c686a8a101b5502304,0x6c2090b73ced4a8c10179b8280c,0x624308d53d2b3b8c10179b82904,0x1ec5b9a638d2a214410239c84051,0x1821a928298eb0b5cf0120f04069,0x1ee6b16a4a0e62906100b9ec40d0,0x1ee6b16a4a0e6290620839f040d1,0x1e67254b634e52206100a5c8410b,0x10e784cb6900c29d4910e0644129,0xa3329095b58473c4101da9c4268,0xe3589a5731e4524c10219c44270,0x101339ec390ab0354910e0644309,0x18a4886b69828395cf0120f04311,0xe54b58b70de642881009cd04328,0xaa40cc47b5c962c4101da9c4330,0x1ee6b16a4a0e6290620839f84841,0xc72a9097adc41882c03608c4851,0xc72a9097adc41882c0360884861,0xe64258a735e520c4102d5304870,0x1e37284c42566234a101eed44883,0x46190ab4b94f6a18101f2444890,0xa10304620ce87b56e4aa64c4891,0x26a42c595e83906e32b98848c1,0x444a86d2b90f3b0c102edfc48d0,0x1c27a9ab4a18520cc101f5c04903,0x1cb7898539909090605358fc4911,0x14b490263a18f00dae2895604921,0x10a498257b48c3adc31026284930,0x1ca689e51a08b624c101f5c0600b,0x1ec5b9a6220aa3a4620839f86011,0x1c262de92182541c605358fc6049,0xca41ca412c6973c2c03608c6051,0x1ea10dc66a48c5a0a101eed46083,0x9089a8214ec7ac6e32b9886091,0x442986f439ab5258101f24460c0,0xac1040868de63916e4aa64c60c1,0x4a1912f638ed414c102edfc60d0,0x1440ad2f1a00661dae2895606209,0xca41ca412c6973c2c0360886211,0x1060a92c5b4e523dc31026286248,0xe9619051b48a7b84102d5306250,0x10e4a8e36888532de1032b806803,0x142594864b1077b9a100ee086810,0x12b3a9e5690ce00d011338746811,0x14520967731e6425a100ee086840,0x12a7acee19005335011338746841,0xe258da4731e5524c10217a86850,0x163131c7290cf6a50102ae0c6890,0x16c70c4f491a73150102ae0c68c0]),
(0xa42e4c092324a6086c15031b81,[0x16e204433a00a,0x147090a65bc0e,0x1601a08e69c22,0x8053d6e488e6,0x205a147195cd,0x140390a60a5ee,0x16e091033880a,0x147205e67140b,0xea0808e33d65,0xe0090a65bd4e,0x1cb200271a142,0x2051dcb2a086,0x1cb004433910a,0x140205e7594ce,0xb238271a142,0x16c40ce1111cd,0xe5910350447],[0x2510c8c7b8ed42c0932ada4002d,0x1ee6b16a4a0e6290620839e800d1,0x18e7a12b6a8a730c410135a0010d,0x1ec5b9a30a04a3a4a601397c012c,0x40886c4256d299ea3bb568012d,0x2510c8c7b8ed42c0932ad7c022d,0xc838c8c7b961535202898f00269,0x1ee6b16a4a0e3104a6013978030c,0x1ca7b0c11a1a92896039266c030d,0xed61526789cb52083005c7c0329,0x1c778d84104a0499a85aad7c042d,0xe3539ec4256623441016e84050d,0x148591a20302973ce628f3440708,0x148591a20302973ce628f3400709,0x1ee6b16a28c8649d011039cc082d,0xe64398f4ad42080a41b54f80869,0x1020b86d5bd853014749397c1025,0x1456a1697b1c2080e61935a01029,0x12b409830808f51da533b568102d,0x1e10344a42d2520d8771b4981069,0xee78d466a48c5a041016e30110d,0x12468cca79dc20818b416e301129,0x12b4398f51c62080c4696e841229,0x4e794c961da41816a405c7c140d,0x1074b14b6bdc5300620939781421,0x10d1b0267b94b01d2511266c1429,0x1432358b315020812e79e4d41449,0x1810104d5a9073152e78f3441601,0x1810104d5a9073152e78f3401609,0x10c51d251bccb734410139541700,0x1694354203c2c3b8a419b498210d,0xa83356c2286973c4101e4d42309,0x1cb78d84399090142a6898f0240d,0x16a4b9ec41cc520c410354f8280d,0x144180a6131075b52e7866c828c0,0x1074b14b6bdc3104c52039e8600a,0x696350e5bce20808532b15060c0,0x188100c51a88973ceb6866c86840]),
(0xa43c4d09232626083c05018ec0,[0x60491a232c2a,0x1260148a60ded,0x8a01d2658dee,0x1c322c0712141],[0x8e588c369d4f2a181026e34010f,0x60634aa42d227b887306e6c012d,0x6d2818272dea4a087306e6c030d,0x824b58b71de542861019c3c032c,0x825a0ce51d23634a103e7e0070c,0x883096369d8e4a8a103e7e0112c]),
(0xa11e4b09032023893c0591c01e,[0x18928c2d79804,0x834bda501d8a,0x416a1250398b],[0x1ee6b16a4a0e628c410139fc4890]),
(0x18181c02133800e08c4be0032c6,[0x18111d0f71006],[]),
(0x18601c0209e841802b3457a02e0,[0x2278c8663960,0x411980b711ec,0x1801b82241cc5],[]),
(0x18601c020b7081822a1d54e4085,[0x1cf20c4628181,0x861b16f0880e,0x18130cee7a004,0x1cf310611158b,0xc460c400adcf,0x83098a07adcc,0x6f005653114c,0x1e6600834ac22],[0xa425e63b82b2304d196f90201a])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_37 : OK 15 L16.flatten (d15_2_37.map (fun x => x.1)) := bat_ok (by decide) d15_2_37 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_38 : List (ℕ × List ℕ × List ℕ) := [
(0x18c0380013cc18b8635cc0070c0,[0x64139e741420,0x67790412b80c,0x6403cac11d41,0x41020c923963],[]),
(0x18181c02133008e08a4de013685,[0x1ee20c4838181,0x2c38de42a00e,0x1cf220e11006c,0x2c1b9e401d05,0x2301d042b9ea,0x2303dc4520eb,0x1cf2302311d00,0x1e0231623a503],[0x1cf6002849c4b514833379683081]),
(0x18181c02133008e08a4dc2132c4,[0x627910c5b801,0x101591a21b80f,0x2c21c40199ee,0x1ee1b024408e0,0x10122dc01346f,0x2c21c40199cf,0x1cf19020608e8],[0x853d2d32d8709062717828200b,0x1ee6b16a4a0e629062083a002822,0x62320ea2b16d491ee083a003082]),
(0x18181c0212f800e08c4be022f06,[0x223bdc452180,0x1ee2086c38101,0x41610ae400ef,0x1e2204075a988],[]),
(0x18181c02127800e28b4ce013286,[0x8c0bdc838c40,0x1cf620e400462,0x2c139e401d06,0x1ee6100311d01,0x1002086e5b58f],[]),
(0x18181c06133808e08a4ce013685,[0x6f0810453167,0x8800c4c5bdc1,0x161021491bda4,0x47a0e35b822,0x47a0e35b982,0x10f0112b60443,0x10f02d8448c41,0x6009d042b9ea,0xb7844853483,0x1600bda920948,0x1e008d043b16a,0x600bca75b144,0x2078d2a39564],[0x1eb6b925600e8191423079d80095,0x1ee6b16a4a0e629062007a000990]),
(0x18181c06127800e08a4ce0132c6,[0x1041316f70c20,0x8f0b16838c40,0x432200b735ec,0x2323c0b62907,0x4105cc59d0f,0x120585a25190f,0x8c7a0e00b862],[0x1ee6b16a4a0e629062083a040823]),
(0x18181c06137800e08a4ce013685,[0x8f0b16838860,0x830a0ec5b9e0,0x801b168709e7,0x617b14741480,0x1e3204075a988,0x10478c4063961],[]),
(0x18601c1209e841802b3057a02e0,[0x4f08c8b61920,0x4f185693100c,0x41200cf3b16e,0x411992b6100f],[]),
(0x18061c023438013853e0066701e,[0xec114cf0202e,0x4161c0672de5,0x470b166281ee,0x187114ce0202f],[]),
(0x18181c02133010e08d4ae00b685,[0x6c0bdc449d00,0x6c0b9e401d05,0x1ee4106c01c22,0x830bdcc59d00,0x1e3231613a500,0x1ee1900860827],[]),
(0x18301c02233081c00f9c067f0c0,[0x222316f72460,0x416112f72c03,0x1ee1904128188,0x4103926231a3],[0x14432da74158f704031265e84980,0x1e4418ed6152b50c4103a1cc4b00]),
(0x18601c42073019802c0f58fcc00,[0xaf0ac0a22443,0x2222dc02b46f,0x14058525121ed,0x83095c05b04f,0x37904163966,0x41580646b9ea,0xaf08c045304b],[0xe65bdc82b44a48c81031ec80454]),
(0x10c1c1c3030c18e63f707860000,[0x52184179c6c,0x83101c92ac26,0x41301a7220a3,0xa0119a723c23,0x64080a64bc4e,0x64100a673029,0xc23dcb2a866,0x329022638cf,0x60090c54b04e,0x20288646a4c7],[0x12a3a1cd5b1e520403119c0404b0,0x1e829d8d5a5431040471a1cc2841,0xe47a1cb331a950c410174582850,0x14b3952d431e3111c101a1cc5104,0x1a643d8b238e9504031174585110]),
(0x18181c06133010e08c4ae00b685,[0x236248802de5,0x10f181644882c,0x47a0e35b982,0x1015a48f0306d,0xb0a14d78924,0x2f5a48353100,0x10f5912303022,0x10323161725e0,0x10078c4463961],[0x1ee69d695058629062023a0009a0,0x2c49d6d53dc629062023a004920]),
(0x18281c020b3099802c1f7878c00,[0x2222dc57b460,0x41215eb0286e,0x1cb291a218026,0x410394d21503,0x1e55914218026],[]),
(0x18c0184213301898604fc6870c0,[0x6413dc70302a,0x1ee090c01b047,0x2223dc70186a],[0x1e17358b5250731483103a084610,0x1ee6b16a4a0e628c41013a0c4860]),
(0x1061c4c3800e187f330c79e0000,[0xc428c41601af,0x226a486380a8,0x647940d608ca],[]),
(0x18181c06137010e08c4ae203285,[0x6f0b1693a004,0x18708cc52380f,0xe96040f2a866,0x801bdc70898b,0x9285aa62cc3],[0x813b5ee0186b4258a1179904241,0x1ee6b16a4a0e629062083a104242]),
(0x18281c02233081c00f9c067fc00,[0x412316f0246e,0x4122dc50346f,0x22711a51ac0c,0x226112f72c03],[]),
(0x18181c1211f040e0834bd001ee0,[0x1e3131683a420,0x417a0ec5b860,0xe810dcc79420,0x2240dcc59c0f,0x411a0ec5b9e0,0x4179d0c03864],[0x1444086e2adac31d2103f8584244]),
(0xc2648cd20119a1f80701e1b300,[0x1420b5e6200a3,0x646a4ec13801,0x416814623ca9,0xa653ceb0a002,0x22029243346f,0x1a01286431c25,0x83035cc524e2,0xa60290b6bce2],[0x18f719643b441029251a2ef00605,0x1cc3a9267ada3114810212800c03,0x1e95398b6a0c100c4521e984124c,0x1cb23cc929d026b061029e681254,0x1a85b1ca7a4c31040521e9841270,0xed22cce63c4a484051a2ef01811,0x1ee6b16a4a02731483103a144103]),
(0x18c0184013cc989e634cc087000,[0x2223dc701865,0x83139e743020,0x1cf390c260023],[]),
(0xe0182fcc305e198b3c30180000,[0x64309e809ca0,0xa6411a278023,0x48204e033465],[]),
(0x18620c2208f82190233047833c0,[0x1c419c016b048,0xe322548101a1,0x1641a42053c4d,0x449de153048],[0x14c59d2610dcd43c810145a001a4,0xe95a9837184d43c810145a00264,0x1ee6b02b5250731483103a0c08c8,0x1816bdc942d4731483103a0c4308])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_38 : OK 15 L16.flatten (d15_2_38.map (fun x => x.1)) := bat_ok (by decide) d15_2_38 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_39 : List (ℕ × List ℕ × List ℕ) := [
(0x18221c020af801902b344f802e0,[0x2261067301cf,0x2c118ee00c8f,0x22639e4180c7,0x41198ec011cb,0x1e302d812984a,0x409de97204c],[]),
(0x18c0180e0f221878703fe660000,[0x6629022701ec,0x4f090e6500a3,0x8f08cc50304a],[]),
(0x18c0180e1631030054586900cf8,[0x18b79c2228064,0x33b041725e5,0x18b3bc2220065,0x2279d4062163],[]),
(0x18601c1205f101801b23373e020,[0x1e512d8302424,0x1e510c8b0242c,0x16c790600a4a2],[]),
(0x18301c4207f800c68c0fa667000,[0x22215cc79c60,0x221b00e79c85,0x41639e430067,0x18410c0f720a1],[]),
(0x198030302cd81966b070807b300,[0x22221490386f,0x834a9025802d,0x2243dc6180a4,0x22411c97a803,0x480bdc6200a3,0x82098f49861,0x813cc51b024],[]),
(0x18221c020af821902b304f803c0,[0x4408d8e01cc9,0x222306e780e6,0x224916f39803,0x22198e4031cb,0x1cf600c128888],[]),
(0x18621c020ae821902f3047803c0,[0x8209cce48d80,0x1c410d8702026,0x4121cce48183],[]),
(0x18601c2203b0818025164cee001,[0x1eb20823018aa,0x16c78d2620402,0xc478d2c1040b],[]),
(0x18601c42073101800f2c1fe0cc0,[0x222316f0246e,0x16c13c6449420,0x22580646b9e9,0x8f58c222b006,0x410248f3b16d],[0x1454348671d8b48c4103f7dc4910]),
(0x18601c0a097081822c1c54e408d,[0x181019071b92f,0xcf0316219121,0x333dc12158b,0x3730a133d04,0x403248b3b5ec,0x7625c813426,0x2c0190e79c69,0x91194f3856c,0xcf0316408869],[0x1aa701091102c1aca779a0040464,0x1eb73089120e01a8a169a0040886,0xed101817a563338a4523a044015,0x1ee6b16a4a0e629062083a184211,0x1eb720a3128800a4e66379ac4301,0x1cf119aa0116538d894078684921]),
(0x18381c0203f80066cc0f661b300,[0x1820b9e430065,0x18e3806428906,0x2c139e32a086,0x180138c521c23,0x41730042bc66,0x1803b88328906,0x6463ce80ac02,0x182004832b9e6],[0x16d61c8f4b843428c1015a9c2854,0x12c42cee33da52040312ae582870,0x18e391a57a0c950c4102ef4c28d0,0x10d1b12e3bc41010aa59b1003005,0x1ee6b16a4a02731483103a1c4203]),
(0x18601c220bb0818025165cac209,[0x1227994461d60,0x6f12d8628480,0xc41316f02467,0x1227900a61d66,0x20798a34b96c,0x18b7980919022],[]),
(0x18601c2603b0818026164af6041,[0x16c30443491e0,0xb0bdaa19526,0xc47b16348440,0x6f588262b004,0x805a8454a1e1,0x18b7844649c64],[]),
(0x18c0184e173103004c5c5904c1e,[0x223bd050298b,0xa71316f40c20,0xaf12d8751020,0x4179d4562160,0x222bd0c580ea,0x412ad007b4ea],[]),
(0x18181c0e13f800e08c4ce603300,[0x207898759464],[]),
(0x180e1c8218f800989343d88401e,[0xc3b9e122043,0x11316f71907,0x201316873ca7,0xc31c411b9e4,0x1802b82221d03],[0x1ee329ab6212720c41016ea40833,0x2f69167414ce0092a1b20bc0835,0x1ee6b16a4a0e628c41013a20083c,0x1ed5a4ee231431040532299c0931,0x1ee6b16a4a0e131483103a243090,0x1075316d4bdc609483103a244260,0x16c7b5ca3a0c428c410279fc4580,0x18b53dcd3a0c520c410278404980]),
(0x18301c42273801c00f8c067f0c0,[0x18478c022b828,0x647b16228028,0x6413dcc5a020,0x8f1b16228028],[0x8b4b1c7535e540c4101af204823,0x1ee59987415a920c4102b98048a0,0x18e4916f2a0ea68c4101af204903,0xcc5bdcd490e828c4102b9804910]),
(0x18601c0e097081802c1c54e40cc,[0xc24b16f39020,0x2f4ad8600c4a,0x122028cf3856d,0xc14b16f38c40],[]),
(0x18181c2212f020e08347d001ee0,[0x183120ee79420,0x223bdc362004,0x2261d0e20c0f,0x4143dcc59c03,0x183404ae79c02,0xe81b9e12b040,0x223b06e2200f,0x1e022d824a02a,0xf22ce148c4a],[0x6e59987410a96bc4102b9c00868,0x6e491e74184b6b0a102b9c01484,0x1ee690674184b4b0a102b9844094,0xc558dc4389ed62541021f204244,0x1ee59987410ad48c4102b9844850,0xc55bdc72286d62441021f204980]),
(0xb1838d9827020e9b9808c5020,[0x1ac1152323820,0x183695227802e,0x2268d0049cac,0x416b104480a3,0x18d10c8503829],[]),
(0xb603b1982702388f83201c0c0,[0x226b1047806e,0x8d60c222a009,0x10200464599af,0xd230414b865,0x646b10228029,0x226b10373c80],[0xe6791ac5954970c410237385090]),
(0x9982cd8c252216c7c41140300,[0x183690e17004f,0x71b56f0b902,0xc225ee0b542],[]),
(0x701c13f840c0098605cc6070c0,[0x411b1a751880,0x83388ac0a80d,0x83034af11d01,0x1885142459c6e,0x41028cb1b124],[0x18b6bce65110570c410251ac0870]),
(0x166057330107a5910032704c00,[0x64134e50242a,0x4129da40286b,0x832b4e202829,0x413a8a45b460],[]),
(0x9e03f19c2782188fc30000cc0,[0x412218d3bc60,0x8341da133045,0x4d0b1047006f,0xa0398645a50a,0x417a18d591c7,0x1a7120837942b],[0x1cf59d282988d60c4102b7445090])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_39 : OK 15 L16.flatten (d15_2_39.map (fun x => x.1)) := bat_ok (by decide) d15_2_39 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_40 : List (ℕ × List ℕ × List ℕ) := [
(0xb60371982702388f83001c0c0,[0x8d60c224a005,0x830a18d31440,0x10c134640142f],[0x1ee6b16a4a0e628c41013a285090]),
(0x13605731810fb198003a01cc00,[0x4d404837940e,0x4d2290103865,0xa82092d03c61,0x221b40853885,0x1a428c414a140,0x411a90d2b880],[]),
(0xbe03f18c278218cf830000cc0,[0x8d11d8302428,0x643a041301a5,0x416b0e47806e,0x833a44d2b006,0xe41a126680a2],[]),
(0x18c0018e86031f066078a8010f8,[0x353dcc12ca1,0x645940f628ee,0x14c039e548c88,0xaf02d4c30c87],[0x4c7ada35188941ca103a2443404,0x1a4499685386261de1016ed44207,0x168534c51048361c0973f5644215,0x14d5a1ee3152720c41032ed04254,0x1a54394960064088ef32e9d04a05,0xe6428835b1222bdc10357b84a14,0x1cf4b14b308e8190a10376b84b04]),
(0x1830060e860c1fc0071828ddc20,[0x645bdcc100a1,0x6459441601ee,0x227ad002b483,0x1651bdcc09002,0xf290416216a,0x642ac4f6002e,0x207886b434a9,0x4178c8b4b4a0,0xb28c41735ec,0x645bdcc128a1,0x1e0111282a82b,0x832ac22701ec],[0x168534c54b8403b1e32075780039,0x168534c54b8403b1e320757c0429,0x18f4b90b190a6688e102b7a83404,0x168534c54b8833b04103f5584288,0x14f1a0e4139853356102671c4904]),
(0x18c001b280c2e7186063a60401e,[0xcf01d8222c23,0x415bdc53280c,0x2263dca59406],[0x1463a5647b4a86040313a3204510]),
(0x18600cc203d987860c0c79e0cc0,[0x41639e440067,0x70a1496344e,0x647ac4c2b806,0x4103083439e7,0x4c0b9e438068,0x8363dc258025,0x1801386442c27],[0x896bd83128a8718e102f8d82054,0x1ae7b12732d031148102ba142c40,0x18b521e7335231148103ba1c3440,0x16c435cf304031254521f0e84107,0x1cd5a985225031040733cf0c4303,0x10c735e31296101487326d144843,0x167629a3125e83148103b8ac4850,0x1cd5a18951cc31040523cfc44903,0x1ee5b127335031148102b86c4c40]),
(0x18180732c0c667e00c00061bfc0,[0x6f4918242c27,0x923c413a868],[0x4c7ada37040a311283962440115,0x168534c5225c100c4763f5744341,0x12a72daf404031148733321c43c0,0xcf4b14b70c47414810376f84b10,0xed7218f3254100c4522f5304b40]),
(0x1822060e860c1fc0071828ddc20,[0x857ad4c13801,0x522c2260dee,0x855bdcc12801,0xa07ad440b982,0xc539e432ca7,0x802ad4c0b9e2,0x802bc225216c,0x8503dcc0ad42,0x1e0091282984b,0xf51128604c5,0x417816540c89],[0x1ac73c205a924120e530f6080215,0x168534c57248361c4103f5840314,0x6669d0f524857096103396c0914,0x4e6a56a7a0a4398610334140944,0x1589c83998a290696bf99c1421,0x86bd8b189242982772b8d02029,0x2041589338ea589a323eeb82089,0x45611cf38da84a96101b3d42488,0x1ee6b16a4a0e62906100ba443408,0x6e3b1a6589452250103f7fc3480,0x6241589338ea591a103ee48408b,0x147198a8789a1239604b2e6440a9,0x1cd30c047852a5a187116c0c4219,0x10f284e468d2a1398059ac104289,0x43391ac5950f7254101a5cc4298,0x12861887595af7286100af4c42a8,0x1ee6b16a4a0e62906100ba484310,0x168534c54b8403b1e32075644429,0x1497b8a242d87698610124c444a8,0x1497b44b430c770c810179b844c0,0x205218929c8e688c35bd8304829,0x1ee6b16a4a0e629062083a4c4901,0x1061b0ab3b9446a5e100a27c4a18,0x434918b695ca43cc101dff04a28,0x1ee6a58b41cc520c41029aac4c18,0x436912a614cf71d0102d8e84c28,0x435912861cad53dc101b5504c40]),
(0x182606c280cd8479400c9980cde,[0x415b10f72927,0x415bdcc4a8e8,0x225b10f72807,0xb0a5c74344f,0x16011d097342c,0x227ad4c4b808,0x41601677a5ca,0x205890f6292e,0x205898e7a8e8,0x225bdcc42809,0x227816951d0c],[0x1a352cc512081025c763f3a80145,0x168534c520c497040763f3a80151,0x1ee6b16a4a0e629062083a2c0215,0x1ee6b16a4a0e62906100ba300217,0x64415896bcc10394b11ee8c0285,0x12c534883b8a10196313d84c0287,0x64415896bcc11394b01ee880295,0x1ee6b16a4a0e629062083a340415,0x1ee6b16a4a0e1018a418ba380485,0x1886bd6a3b92610403217a380851,0x690284f611cd418e12af4740a15,0x1ee6b1615250731483103a401540,0x1ca7b5663a123104052331181580,0xaf40d89311ae5040b11ee8c2211,0x1ae524882b0e65840313d84c2213,0xaf40d89311ae5044b01ee882215,0x1ae7acc84a8e520403132b082283,0x12a72daf41181014c311f1f02284,0x6651cad7088103d0b6275b82285,0x164725af629053040311f1f02290,0xe250cad219cf4040b6275b82291,0x1697a1ae308aa38c810315e42294,0x1886bd6a3b9262840418ba382411,0x1095a9ee698e520c41032e002a03,0x1ac5944439861021ee4aa56c2a05,0x109729af2ad8100c473130a42a0c,0x1a87b9664a8e100c452331183440,0x1ee6b16a4a0e520c4101ba503480,0x1ee6b16a4a0e101843217a384105,0x14400c4f725863b5012af4744215,0x1465a1ee3a5a311481032e004283,0xa65b4441b0e87840e4aa56c4291,0x14b721af624a3104073130a442b0,0x16a3b5ee6212520c4101aa444a03,0x85719af52d8101d031270b84a04,0x1aa19ca85b121038c2792e484a05,0xcb711af61547404031270b84a10,0xec1b4a84a96e30402792e484a11,0x1223390768d6f2a8810319c44a14,0x1265a9a43a0a1031e313b6ac4c04,0x1485a5a4298ec7840313b6ac4c10]),
(0x18a000f280c3e7604c0f9e00cc0,[0x1e71902230165,0x1e71904b30025,0x2012d4c1bdc4,0xef184c51288b,0x8359de169440,0x417ad4c1b804,0xe02342b2b866],[0x1cf4b14b119a101d032176b80145,0xcc729ed4ace310405221200090c,0x87599aa4b8a100c487b34f42141,0x1ee6b16a4a0e520c4101ba3c2340,0xcf4b14b3a1a31148103b6f83440,0x1ee5358b41123114c101ea4c4484,0x146625ab43c8101ca313b8bc4884,0x1484b567638c31040523f8904c80]),
(0x9b82ad8d258216c3c00940220,[0xe910dac2b820,0x9099841a845,0x4148dac29c06,0x1200b0c36a844,0x41499a42a003,0xa038d017184b,0x222812639068],[0x1ee6b16a4a02731483103a280328,0x1865b9a77a50351481009ac43120]),
(0x9782f188e51a38ccc001800c0,[0x830a12639440,0xe9201ac13861,0x9219850a862],[]),
(0x8f82bd8b24e206d3e00064000,[0xc52056801c62,0x222a12468067,0x223218723403],[0xc7731af2a14448c4102f71804d0]),
(0x1e18fc2cc0679f80c0c0000cc0,[0x6839022301a5,0x4809da44806a],[]),
(0x17807f23309807f0c030618000,[0x8329909100e1,0x22200a67a86c,0x144300e8130a1,0x8519909100e1,0x2263d4e1b404,0xa051822391a8,0xa0b58e32c45],[0x1aa3a5051acce790410305a02054])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_40 : OK 15 L16.flatten (d15_2_40.map (fun x => x.1)) := bat_ok (by decide) d15_2_40 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_41 : List (ℕ × List ℕ × List ℕ) := [
(0x11e07f24c06629fc0000600cc0,[0x14719022281a6,0x6449cc8100a1,0x64135270202a,0x12a1802233085],[]),
(0x87834c932460c6a3e00004300,[0xed118ac03c28,0xa609da863c40,0x10c094c76bc40,0x830992043847,0xe00a18623c43,0xa61218d03c27,0x128100832ac2d,0xe91006462825],[0x1e961d0d0a9cb314831037d040e0]),
(0xf803fcb0e660663c0f0000000,[0xc8214070a443,0x43404043bcc5,0x10621c050a443,0x4140c042bcc7],[]),
(0x1130066087fc00f000070e39c00,[0x4514e61a501],[]),
(0x1f87f0ac2981994c030618000,[0xa4198e910101,0x4128064530cb,0x222816a1b8c4,0x1a01316e23c23,0xc2350713c61],[0x1e961d0d5396520c4101b7d02070]),
(0x1606420ccc1c1d800c4c601bfc0,[0xeb639a428066,0x41021644b46a,0xeb030642b9a6,0x83035cc42ce2,0x1001354f19c24,0x22400644adaf,0x835b5cc09c02,0xeb730642b406],[0x1eb6b144720e3114c102675002c4,0x16a68c4521c2e4a1e60333180415,0x1ae7a90b624673148100b6a40503,0x14b4984321cac784086bb6b81411,0x1ee6b16a4a0e628c41013a5c1c10,0x1ed618a941041038e35aba382205,0x14b69d88719e10148312526022c0,0x109535cf62cc100c4521e5482501,0x1ed72d4941cc520c41032cf450c0]),
(0x9e03f19c259a188cc0001801e,[0x413290b4bca0,0x4132d2a038a8,0x148115eb31c20,0x12828064134c1,0xc541c4b1a804,0xc5508eb4a001],[]),
(0x1186420f0c04789eb3738003300,[0x833b5ca12401,0x2243c8d29c06,0xa63bdcc0ac02],[0x1ee6b16a4a0e310406293a540a41,0x16a6b989418e10148313fa3c1a40,0x1aa5a50e618e52040313fa3c4a40,0x12b51d0f619a31040523b7005240,0x14b4bd87419a100c4523b7005840]),
(0x1186420f0c047998b3f0001b300,[0x220212433465,0x8134cf21c23,0x20408c51ade4,0x410212430daf],[0x1ae79cc520c4a5b10102762800d4,0x1ee6b16a4a02731483103a580503,0x1ed7314b49d0520c410192001980,0x1ed618a4188084b8e15aba342015,0x1ee6b16a498e310408217a542501,0x1cd7ad2c51d03114810192004680,0x1eb7358941cc520c4102ad0850c0]),
(0x1a0c078201cfc0ce7f070e00000,[0x853812832da1],[]),
(0x33c407f980cc00e0767ce00000,[0x853814b124c3],[]),
(0x10cc401e9800fc3f8067cec6000,[0x620a9a578086,0x23508c7201e5,0x2278d46690e0,0x221a9a4320a7,0x430a8e6201e5,0x14208d8623ce5,0xe603dcc12963,0x141198a47a047,0x2250de7200c5,0x141118a47b867],[0x1ee698a462d491890101fa5c00a3,0x1cf618a443527188205ab43002a1,0x18f71d6d080a4518624a12780a09,0x18f71d6d080a6510624a126c0a29,0x16a6b1cf4a0202906231fa3c0a81,0x149438ad61c207986222e9c40a89,0x1cf61cc56a12a1882022f4e00aa1,0x1af72928188e6080a45b30a42219,0x14e5b109188a4080e66bdb802261,0x1cf618a46a12a188203af46822a1,0x1ee5356c3148341c41026ad02a60,0x12b520e663c62080a46bb6cc4281,0x1ee698a461d2a1882042fa5c42a1,0x18b6a5cf3148341c41029a7c4a60,0x1275b1cf6a0622902032b8904a81,0x1cf69cc55a50c20c41029cc44aa0]),
(0x118c421f1818c53060e00039df8,[0x43684097ad48,0x627840b4258d,0x2313560525e8,0x4140c8d7a54c,0x620b58f50109,0x4140ccf6ad8a],[0x1ac391cb298207a0625264980a89,0xec6aca4719e8080625264980aa1,0x14d5a5073148373c410337b85088,0x16a414c921c206b86263ecb45089,0x18e5a12f3a883314410377745098,0x16d51cc9415cf20c410337b850a0,0x10a5a48531dae0806263ecb450a1,0x1ee6b16a4a0e62904100fa6850a8,0x16e63ce84a8c520c4103777450e0]),
(0x103c481f6003c4c0181f3e39c00,[0x437840d6154b,0x437840b5158d,0x620b58a281e4,0x61588856340f,0x14b7b06248028,0x620ada56008f],[]),
(0x8d835d90e51a2898c00106020,[0x2241065024eb,0x413a00b29883,0x14808d6603c47],[0x18d399282156278dc1029ac440c4]),
(0x1660409cc6183c4ec0a031c01f8,[0x430b54f380c8,0x43098e8501af,0x6113d064a9a0,0x233090d51c0f,0x627840969d46,0x430992a681e8,0xc953c6220025,0x430bd0d500c9,0x620bd06481aa],[0x1261b8e8634af52c410137845028,0x14d5bdc941cc520c410337c45820]),
(0x1660404cc3191c26c09018e701e,[0x223354f39528,0x6125075382f,0x2233d0d494ea,0x649de25b42e,0x207892629d4d,0x1698af3a848,0x1309ea41527,0x22301a8514e9,0x1003b441614cb,0x220354f398a8,0xe8035cb11981,0x1070198b135c1],[0x10c53ccb0052d71c43216b700095,0xad5886c0912031dcf42b8c800a5,0x16f6886e0b12041d462939600145,0x8f324e86956c7040312aeb00163,0x18b6a48530c400bd0772b8e00525,0x12d415eb10c865040e3b0f100561,0xad5886c0912031d487bb8c81045,0x1cd7a9280b166394831038701890,0x1684b8cc6a8ef2040510ee482161,0x18a435273116f70c41017a2022a0,0x1ac321ee4ace4504031167c42320,0xa23a9e66a1cc584032277702321,0x1ac321ee4ace250c810167c02324,0x1ac3a1ee4aca45040311a5c82360,0x1684b8cc6a8ef1948100ae582560,0x12a699ee3b0a44040312d84c4520,0x682b8ef690cc484025aae8c4521,0x12a699ee3b0a240c8102d8484524,0x1ee6b16a4a0e62906100ba705024,0x12e62cea214cf68403122bb45420]),
(0x160c421cd8183d0e188030ffc00,[0x620b548201e5,0x627840d4950a,0x221a50a219e5,0x4148ca4781aa,0x61488a47b40a,0x411a5a552c8f,0x436850f2a804,0x61688a47a408],[0x12c321ae5a820290e313f4e82303,0x18d5a0e6291c9188207aa8384321]),
(0x18cc198201e3c00e1f67ce00000,[0x57104369c28],[]),
(0x118643030c047998b3f0001b300,[0x41701242b466],[0x12a398a41ac487b981037a302017,0x1ee6ad89520673148100ba582503]),
(0xae03bda3247ac053832004000,[0x41214c70346b,0x60a1a223ce3],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_41 : OK 15 L16.flatten (d15_2_41.map (fun x => x.1)) := bat_ok (by decide) d15_2_41 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_42 : List (ℕ × List ℕ × List ℕ) := [
(0x1198403f3001f87ecfcf6180000,[0x6413ccd38028,0x64088e8281ed,0x620b504281e6,0x22234ef32c65,0x2223cad3a468,0x4418405399a8,0x62091267b4a8,0x831350f30025,0x837882769500,0x4120cef2ad06],[]),
(0x114c401e3800f93e67e700c6000,[0x620a1a530087,0x430a1e7200c5,0x2240d44334a7,0x23008c72a1e4,0x2240d862bce4,0x2200ce623d05,0x2200ce66a1e5,0x2300885321a7,0x2200ca43a1af],[0x1cf6b0e832c20290625264f40299,0x1cf6b0e832ca41882052650402a1,0x10a10c8e5a5862b4203bdfa802a9,0x1af720cc3ac62290205265040889,0x4a43963224ad618203bdfa808a9,0x1af720cc3aca4080625264f408e1,0x1ee6b16a4a0a41882039ba640a81,0x16a6a4a77b82041862232f3c0a89,0x1aa59de92b90608062232f3c0aa1,0x1c86b0ef32c2029062526a0c2099,0x1ee69cc520d8b52441023a6820a8,0x12673caa2306d12c2041d9c420a9,0x1a873ccc3aca408062526a0c20e1,0x10e7b58b524c520c4101f2d42298,0x146190a773da85b041027a6822a8,0x6651dc42bd6c6a041027a6828a8,0x1ee42d4d624833144101f2d428e0,0x12b520ec79862080a46bb6ec5101,0x14b4b1e839820188a46bb6ec5401]),
(0x1126420e1c04789eb3738003300,[0x20408a621de3,0x14086431da5,0x22400a669de4,0x14086431daf,0x1408a621ded,0x1000b4af1ac44],[0xc41ad856bdc2524e10219640097,0x1aa59de92b1c810c8101adf80194,0x1095148e6986f0044b3b267c0195,0x16a6a4a77b1c32204101adf80494,0x149439a52186113c0b3b267c0495,0xa61a98772d0f23441027a480594,0x1ee6b16a4a0e310406293a600a41,0x16d620ee4bcc520c4102a980118c,0x18f721441944101d2b3374481485,0x1e46a8cb615c31212101e27c1584,0x123214c75090c6b96103f9dc2054,0x16f298e8691431040e4b3534208d,0x123214c75090c6b96103f9ec2094,0xa01ad876bdc4524c112293c2095,0xaf5a1a63914100c4e4b353420b1,0x1af720ea5a4c5204031330d8218c,0x1a27ad8a28dc74040921a2302191,0x1ee6b16a4a0e62906100ba6c2194,0x1e26a8ab60dc101d0921a2302485,0x1ae7a92c5a0e4198a100ba6c2494,0x1cf6a9683a4c1014831330d824b0,0x1ee6b16a4990520c4101fa642580,0x1662a1e7611a31392102a51c2584,0xa659d88791ae48c4102a51c2590,0x1cf61068514474840b3374484191,0x18d5b9283bcc31148102a98044b0,0x1a47ad8a315c848c4101e27c4590,0x1e77358b5250520c4101ad345083,0x1c732d4f2b123104046a31e05181,0x166531e46a5c100c47414f045201,0xc773cab5312100c446a31e05481,0x1ee6b16a4a02731483103a745580,0x146591ac7a5c310407414f045801]),
(0x1f86f1ac2b801f0c038660000,[0x2230064534a7,0xa61006452027,0x412018d33865,0xa6201280ac62,0xb51d06724af,0xe51d825b42f,0x72a92b13cc1,0x14009d8e33c45,0x3110a66202d],[0x1287b9ac2988311d6102b7400a84,0x12873da43158311d6102b7401144,0x18d399282ac4103c64539ac42405,0x1e96a16c728e31148101b7d0240c,0x1892ada83984453c61039ac42414]),
(0x1cc0198007f0c00e0767cec6000,[0x620bdc530087,0x430bd87280c4,0x2278cc728184,0x62784a4301c7],[0x1ee6b0e65a8a4080624a3a782881,0x1cf6b12a188e62902042de2c4219,0x1cd7914941cc562c4100d2904618]),
(0x1b80036209e60070c7a701001f8,[0x430a186381eb,0x620bd68600e6,0x43784063b988,0xe67a06228024],[0xca69deb6250e20c410175bc4680,0xcf5a14d638e920c410175bc7020]),
(0x1b8001f220e060e08f4fe000cc0,[0x871bda6080a2,0x8c79d0230025,0x83780222ad06,0xa63b58a1a404,0xe400cc50bda2,0x22220ef5b060],[0x1ee6858b5250731483103a78140c,0x12b41d462b88f604031376304890]),
(0x63c407e3800390e7fe73000000,[0x87314625802c,0x4309507200cd],[]),
(0x798fc1733e00660f030003300,[0x22400a61b0e4,0x1072012b12861,0x30910762c4e,0x41280e8690cc,0x2040864330e5,0x1074806450966],[0x12873da628c4b391410337400914]),
(0x18602c0c0fc787863c3c1860000,[0x2284e87a8c4],[]),
(0x9783cd91e61a60a8c00840300,[0x4119d265940a,0xa4498026a02c,0x411acc43a00a,0x221a4ea21406,0x224994519c04],[]),
(0x12e07b127ec64c18013001cc00,[0xa15088372c0c,0x641214559c20,0x221ad4043885,0xa22040a4386b],[]),
(0x98370603006314cd8b803005a9,[0x18b0b5e54900a,0x149684435b80c,0xb6152121daf,0xc2accd0a88f,0x1490b5c36080b,0xa1a4cd73041,0x90a8e3589cd,0x16c6848553c09],[0x14e614c1110034b4eb7a2b2c0055,0x1ee6b16a4a0e629062083a8400b4,0x820ad89520c72bc6e683a8400d4,0x10b490a638c4163d4d7036280541,0x1484b5c63aca3105ec0125c40542,0x10a498ed72ca37b0410125c40548,0x1ab798a2090604a8ee622b281015,0x1ee6b16a4a0e629062007a7c102a,0x16d78826290603b92a622b2c1034,0x1ee6b16a4a0e629062083a981085,0x1cf6a92c5a0e6188a4083a981091,0x18d5bd0921dca298620078c8110a,0x1ac5a48f41dca188a60078c8140a,0x1af71cc520c2252d884836281a20,0x2c039a732c65129e84925c42a20,0x18101cce6ac657a04a4925c44a20,0x8202d89520c72bc6e687a7c6041,0xc2021e449d4e2b06d5878c86201,0x460112879d4e1b4ac5878c86801]),
(0x98370603046314cd8b801005a9,[0x1003bc6e21825,0x1201a8e112dcd,0x171d4942c6f,0x1e0095c8598ec,0x1c008de8498ea,0xe04044e2a46f,0x2479d8b424ae,0x2271d497ac68],[0x1ee6b16a4a0e629062083a7c00aa,0x1ab798a209060525c7432b2c00b4,0x1ee6b16a4a0e629062083a8000ca,0xea688287b92058c8533341c014a,0x1476a1e20b9202156333341c044a,0x127514c322c4143dcc683a300541,0x1484b5c63aca3105ec0125c00542,0x10a498ed72ca37b0410125c00548,0x1cf68d092880122ccc51c4880681,0x1ee6a4a3408013308b51c4880981,0x1ec698a418820425c752fa340a21,0x1ee6b16a4a0e629062083a8c1034,0x1ee6b16a4a0e629062083a90104a,0x1ee6b16a4a0e629062083a941054,0x1ee6b16a4a0e629062083a981085,0x1cf6a92c5a0e6188a4083a981091,0x1ec694c32080b425c7507a341540,0xca2a1a2090603b12e7af5982a20,0x14628828690604b8ec7af5984a20,0x1cb418a209060635e951f26060a0,0x67784494380c594ca693a4c6201,0x1ea2a189698eb1048303b9106220,0xe37a5011380c32965693a4c6801,0x14f2a5a8618eb20c4103b9106820])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_42 : OK 15 L16.flatten (d15_2_42.map (fun x => x.1)) := bat_ok (by decide) d15_2_42 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_43 : List (ℕ × List ℕ × List ℕ) := [
(0x989f07030061946ccac210401e,[0x1a54818b10d41,0x12a280225b9ac,0x414814d398ae,0x835818d798a7,0x225012531dae,0x6403dac42cc7,0x56a46b11d81,0x1a56012a18964,0x1a55016c09122,0x6402ccc2bda7,0x41028e96b8a6],[0x1cb394c111003431af4ab2600055,0x1ee531a849cc159483102d080550,0x1ae63ceb52506204031178a00690,0x1cd62d4f3a50620c410178a00990,0x1cb418a2090603b1af4ab2581015,0x1cb418a2090603b1af4ab2601025,0x1cd62d4f3950620c410278a01680,0x1ae63ceb51506204031278a01980,0x1ee5b58941c2651483102d081a20,0x1ac5a8ef4a1c520c4101b8b02540,0x1ac21d497a0ae58c4101b8b02a20,0x18d5bd2a3a1c52040311b8b04540,0x18d225e7520ae5840311b8b04a20,0x10a2b1c76ad2f2040311b84c6600,0x10a2398d3ade92840311b84c6900]),
(0x98670c0301e05063033187b300,[0x41681861bca4,0xc563da15a040],[0x14859c8c694c970c4103f4941213]),
(0x9583cd92e43a60b0c01021220,[0x670aca803c4a,0x1271194403025,0x22399442a568,0x220290b49c64,0x223a14b28c06,0x41280e81acc9,0x2259c6851404,0x223aca850c04,0x1402256260c2e,0x53250160c4d,0xe9209860940a],[0x1ee6b16a4a0e629023103a880868,0x18d73cc5090eb52123103a8844c0]),
(0x9583cd92e63a60b0c41001220,[0x413a14b28066,0x2238cc8500ab,0x1601a8e27902e,0x2238cc55810a,0xe112cc01a08a],[]),
(0x981f060311e0540143807190f8,[0x16060da17a445,0x166635e510081,0x166030a40b5e2,0x60725e712d01,0x1e0195c8598ec,0xb634622a424,0x6a4b96143c47,0xcb6b0a413c01],[0x14859c8c694c14b9e31034940544,0xc82b9696a9e33b0410134600548,0x1ec724a63a1aa20c4102ed641094,0x1ee6a58b41cca2904100f96c1248,0xed621ee49062594c102a62c1508,0x1484b5cf62ce520c4101a4dc1540,0x1462882c390604b9ed42f57c4821,0x1ed1a8c8391251040b63a2286021,0x18e3944a68c8b7a12101a5ec6804,0x1ac29d487992e20c4102f8a86820]),
(0x2f87b1a72c60c760130604000,[0x835144159c08,0x2221d4533060,0x8331d4249428],[0x18d73cc521d6a40c41027a8808d0]),
(0x97833c97256226a3c02104000,[0x1272054503062,0x64118e84ac20,0x4408c0731509,0x127209400b065,0xc71a5022342b],[]),
(0x98c71800198c53060e00c315a9,[0x1a801d453048c,0x20435ec2acea,0x56a1243b941,0xe0684c863cab],[0x820bcae1816c4a9063b7a840a05,0x148498ef191cd2896160282410d1,0x1ee6b16a4a0e629062083a9c1285,0x1af7156752504100261b16201291,0x1ee694831018b52507307a801501,0x1cf6a92c5a0a439862083a9c1885,0x1ed71d455a440410261b162018c1,0x1ab7a547730c510483022b041a81,0x82015e37358b52507307a806081]),
(0x8d8580e11019959700f8640300,[0x871bcc26040e,0x8010da65202f,0x62b5c809122,0x1e01898a0ac87,0xf19d4262c2e],[0x1eb6b8a7530684988100b7381288,0x16f6b865424ca208e10337482064,0x1667b12569d045384100dad07008]),
(0x8d8580c0101b951700b8620220,[0x166095a712403,0xcb114033a42d],[]),
(0x8c1d8300400f947432c9884000,[0xd19c415a4c4,0xe008dc623c4d],[0x1cd63d6a4a0e628c410137d01860]),
(0x98670c000ca651870b00618cde,[0x107291e01b8cd,0x1a8199403b085,0x1a731160424a3,0x5698e863c8b,0x6069d4943886,0x10469d43038a6,0x128539a411c61],[0x1cb7992c6a8452040740eca4001d,0x16e7b1a64a8410148740eca40035,0x820bcae181ab6254831fa840055,0x82095e37340b6254831fa840095,0x1ee694831040b6254831fa841015,0x1ee6b16a4a0e310406293aa010c1,0x16e7b1a64a841010a71a2ca410c5,0x1cb7992c6a844284071a2ca410d1,0x1ab7a92e3998520403122b101540,0x1ab7a547730c520403122b101a80,0x127329ae5bd8520403122b1060c0]),
(0x981f03018089d061c8ca07fc00,[0x105209e00b86d,0x646a16c13c01,0x41435ca1a404,0x412b5c91a804,0x836958b0bc02,0x60235eb430a2,0x20135c921548,0x185435e71acc4,0x416a12a23803,0x41695491b804],[0x14e6352b3a004794c110eb2c0055,0x14e625a75bc80414c110eb2c00a5,0x1ab7a92e390a660c41022b301510,0x16d79dc9530c520403122b301a80]),
(0x83c460e8000dc364478a819c20,[0x14d120a401829,0x1034bda26002b,0x143780226152e,0x41035e92a064,0x22520a44b40f,0x687a4eb0b582,0x103024225bdac,0x684856c11ded,0x1e04a96c0b902,0x943c4160d4b],[0x10d798a471d2a5b02310389402a8,0x16d4b9ea20d07314410337b41580,0x18f7350b398834a841016d644488,0x1276b1ee20c413140a5a36086201,0x1ee0b58b5250731483103adc6a00]),
(0x80dc78280031cc6141b2ec5020,[0x832b9a25802c,0x14d31c8248028,0x41035c539066,0x41010e62b54e,0x64014415b9ac,0xc051d090b5e2,0x7335e910d01,0x1aa0182249c88],[0xe522d89439ea334231036c402a8,0x1a8798a24a96c71c6101389810a8,0x16e7b52a3990c208a100f9b810d0,0x1ed710624a0e65a8a103309c1144,0x1ee6b1615250731483103aa41414,0x1ee6b16a4a0e62906100baa81418,0x1456b1c231d0958c8103fa441488,0x1c1014c35a924120ef6376084045,0x12522d8753dc8305a31036bc4144,0x1ee6b16a4a0e629062083abc6201,0x1ee0b58b5250731483103ad06a00]),
(0x981f03014181d061c8ca07fc00,[0x341022615af,0x836a16c13c01,0x105180227b88c,0x1a5180225a48c,0x83435ec12c01,0xa7250233427,0x3690226150b,0x60291ec0a162,0x602916c0b5e2,0x41435ca1a404,0x1135ca1a504,0x1807ad0333487,0x410212a1b5c4,0x22035ca1a124,0x416a12a1b804],[0x1ee6b16a4a04301cc5207a9c0055,0x1ee69483104e80316a49ba9800c5,0x1af72163524c1610071157100245,0x16e7b1a64a8e540403111e94024c,0x18f71cc4189a8584092aad6408c1,0x1ee6b16a4a0c520c4101faa00a50,0x82095e3734e80316a49ba981045,0x1ee6b16a4a0e609483103ab812a0,0x1ca6ad8f2988311d01027a701504,0x10a5b4ae4988311d8103f5501604,0xc311d847b9a8584092aad641841,0x1ab4a0e6291cf60c4102b7c818a0,0xa93350e52c8311d8103f5504284,0x1ca6a1277ac83104062b14884601,0x18532dcf5348311d01027a706084]),
(0x98670c01018651870b08018cde,[0x1ae4288312401,0x1af5b0060a0a2,0x10b0304133da5],[0x1ee6b16a4a006390a308ba9c1095,0x1af7316a4a0e52040311b1581283,0x147418a4189210398b7b5b601285,0x16e7b1a74a8c100c452219a0128c,0x1ee6b16a4a0e62840418baac1291,0x1ed5a928399c3104052337981883,0x1ee6b16a4a0e1018a418bab01885,0x1cb7992c6a844284071a2cbc1891,0x1cb79d2c6a8c3104052219b818b0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_43 : OK 15 L16.flatten (d15_2_43.map (fun x => x.1)) := bat_ok (by decide) d15_2_43 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_44 : List (ℕ × List ℕ × List ℕ) := [
(0x831c632800a87c01303266701e,[0x647a56553408,0x647a16053589,0x10950064335e7,0x9220ad79c6a,0x64401ec6ad49,0x10a025833bc86],[0x1ee69d0062d4931483107a980215,0x16e7b52a60c41020e629398c0885,0x1ee68860398a40b16a4a3a9c0a05,0x1ee6b16a4a0e629062083ab41085,0x1ae78d6c41d493148100b0541150,0x1af718ac42cea48c4101134c1520,0x163129263b1a8284047bad6440c1,0x165221c669d4c78c410267104150,0xee688cf62c642840a4a3ab04881,0x16c229053992e78c410365fc6110,0x1ee6b16a4a0e628c41013ac06210,0x16f2292c399a828c4103add06240,0x1276b1ee5a8c520c410236486300,0x1ee0b58b5250731483103ac86a00,0x1ee6b16a4a0e628c41013acc6c00]),
(0x98670c010d8659830f00600cde,[0xa831da46286f,0x6839185734ca,0xc5020647b4ec,0xc5035ec22163,0x83035ca2a126],[0x1ee694831002c5a92839ba800055,0x1ee694831002c5a92839ba7c00d5,0x14e625a75bcc520403122bc00ac0,0x1ab7a92e3910310405332b300ac1,0x1ee6b16a4a0e520c4101bad860c0,0x1cb431af491431040531f2a060c1,0x148235cf618a311d610267c460c4,0x10a23d8d718a758c410267c460d0]),
(0x981f03014181d260c9cc07fc00,[0x1a5411421802c,0x8828c227b40c,0x3235ec12d01,0x28289845346e,0x410212a239a3,0xad409840806a,0x68291417b44c,0x100214417b86c,0x105200227b86c,0xa81006453c2e,0x81148353c2e],[0x1a9531cf59c04414c110f2600055,0x1ee6b16a4a0e628c41013ac40a50,0x14e625a75bcc520c41022bc40a90,0x1ee69483101060ad8951fa7c1025,0x14e625a75bcc520c41022bb81a80,0x1a9231cf5a0a638c4102b2a06090]),
(0x981f03014089d061c8ca07fc00,[0x64435ec12c01,0x416a12a23803,0x41435ca22403,0x1805bda332087,0x1404b9a13a046,0x1457250233427,0x640216c0b5e2,0x410212a1b5c4,0x64035ec12161,0x22035ca22123,0x836a16c13c01],[0x820bcae180c86ad8951fa8c0055,0x820bcae180c86ad8951fa9400c5,0x1cf6a165628e12080930e8a40245,0x1ee695885a8e1224c200e8a40845,0xa7238cb409a91840c53f9840a41,0xe522d0e309a91b14103f9840a44,0x1ee6b16a4a0c520c4101faa00a50,0x1ee6ad89510e628c41023ac40a60,0x820bcae180e86b16a49ba941045,0x1ab7a54773080414c110eb0410a5,0x16e7b1a74a8c5204031219bc1283,0x1af72164524c3284023b18e812a1,0xce6bc495218b38403217a6c1501,0x1c66a54f1218b38c81017a6c1504,0x1ee6b16a4a0e628c41013ae01520,0x1cb79d2c6a8c520c410219bc188c,0x1ed711485a4c3288e10318e818a4,0x1ca6a1267ac831040561d8e81a81,0x14e699e84ac831158101d8e81a84,0x1ee6b16a4a0e609483103ae41aa0,0x4a43cc97358b38403217a6c6081,0x142425cf3358b38c81017a6c6084,0x169431ea734e628c41013ae060a0]),
(0x80dc78281031cc6181b2ec5020,[0x1e04a9633b988,0x12f5206032cec,0x1e95206c3ac06,0x1207a0c75b54c,0x751909135e1,0xc750109135e1,0x37296f0a582,0x1207a96c3a066,0xa78cc76092e,0x14031de910d01,0x1473012f08d02,0xf4a06c32d47],[0xee5a928795ac110c100ee200154,0x18f5b90d20cc55244101f7700247,0x1a8798a24a96c71c8100f89802a8,0x16e7b52a39988110610179b802d0,0xc7350f224a7584c35097b00345,0x1476a5c22150f58cc103341808a8,0x1ee6b16a20d2810407317ab40a21,0x1ca690625b0e87952101ba700a88,0x10a59062694ec4b9e101b5500a90,0x1af7180c5a0a4188275258e40b05,0x1aa7b96c3148341c410270a01144,0x1ee6b16a4a0e62906100bae81150,0x1ee6b1624a0e62906102baa81414,0x1ab4b9ec41cc520c4102b7b41504,0x16d4b9ea3148341c410337a81580,0xc24b16a2b4ef7208100f2b820a8,0x1694148361c4d53dc101b5c02207,0x820a4082b56c3bdca1996082a05,0x1ed71062424c75958102b09c40a8,0x16e7b52a399882906100b9b84130,0x1ca605e811d604948d19ac0c4245,0xcf7348562d49404e3100e084344,0x16c21cc36a5c543d4100b9b84830,0x12b691cf60868518a101da204b04,0x1ee6b16a4a0e62906100baf06028,0x27299025316d4bdc019308c6205,0xed23ca6525c262d0100ef306220,0xae6286478966424e103605c6244,0xca1adee411a92b0e1009c886a04]),
(0x8c1d832040f03c1500c381cc1e,[0xaa62c64081e2,0x1455b1e408062,0x14b600640b5e2,0x647ace0534ac,0x37916a33587,0xb628830b5e2,0x14562c8f10061,0x837acca63405,0xaa5b064101e1],[0x1ee6b16a4a0e62906100bad40514,0x1ee69cc54a88313161023aac0914,0x1ec71da64254b08c452038f812a0,0x1ee6b16a4a0e628c41013aec42a0,0x1252296e31dec684031236044680,0xe85a9c96bcc520c410334c84a80,0x12742d442998f7040313763c6050,0x12742d4e315ec204031376406220,0x1cd0a9e63a16c48c452036c86810,0x1cd329e43a16c484031176c06a00]),
(0x81e4f0200c6619e3c3c6180cc0,[0x1023852a181e4,0x4809dea20123,0x2241d4f1b124,0x107124835342f,0x1493bda00ad02,0x223a14f18124,0x4143c80538e9,0x413bc8353909],[0x1ee6b16941cc52040250faa80151,0x1ee6b16a4a0e628c41013aa40153,0x1ee69ccc5948a48c41023ab80913,0x1ee6b163125073040a217afc4051,0x1ee6b16951d0620c41017aa44150,0x18d53d631390731481024fd46043,0x1ae3bd852040b52503118fdc6803]),
(0x831c63284007c3e6063a667000,[0x8a19509101e1,0x6a2912f12001,0x8a1950f10121,0x3511090b5e2,0x8352441434af,0x1432150f13121,0x140794647092c,0x8352440434af,0x60510224b4af,0x412806473547,0x64501280b5e2,0xa194414b88f,0x145780647092c,0x645150f10121,0x5128ee1b024,0x1057a8836052e],[0x16973da753044414c100f2700154,0x1456b1c231d637a121013a4402a4,0xc41a1ea3acac6840e1266bc0a81,0x1a573cec2212a58c4101ade82213,0xc428dcc3a56a404027b5ff02a11,0x16973da753044414c100f24c4054,0xad5910963d467040311e6784b10,0xce10c876214b484056bdff06211,0xc27b92a2ad8469d0100daac6214,0x10e1bcc75a9ac4840520af506a10]),
(0x8365e02040318d85c63a60401e,[0x96214b1b5e4,0x1607a9090b582,0x120431eb19544,0x16053d2c09502],[0x610208f4a84e698eb2b3ab40115,0x10100d2a23c4e6aca63b3ab40415,0x1ee6b16a4a0e628c41013af40550,0x1ee6b16a4a0e628c41013af80a40,0x12722d4e7b10d2840311b6a80aa0,0x1ee6b16a4a0e628c41013b000b40,0x1462a16f4b08e68c4101fb000e40,0x1af73107524c52040312f14c1053,0x127428833144102dee635b5c1055,0x18f7354941cc520c4102f14c105c,0x1ee6a8834a041018eb2b3ab41105,0x16e7a90760cc52044903798c1115,0x1cd5bd07524c520c4103378c111c,0x1ee6b08352d0910407317ad41151,0x1673258f5350e09483103b0412a0,0x14e6bd2820c4102ca63b3ab41405,0x1ed5b94941cc52040313378c1413,0x14e7ad8341cc52240113798c1415,0x18e6bd4b20d0911cc1017ad41454,0x1ec735073154920c4102f2281510,0x1ec71c83524c51040d42eeac1511,0xec73d4920cc51350102eeac1514,0x1462a16f4b0ee68c41013af41540,0x1ee6b14b424c720c41017af41550,0xc43b0af5b5c850c4102724022a0,0x12f61dca315a820c4102f4a82a20,0x18e6bd285a8e628403113af840c0,0x1462a16f4b0ee68c41013b0041c0,0x167225ec5390d28c4101b6a842a0,0x1ee6b16a4a08628c4101fb0044c0,0xef624c5729a82040312f4a860a0,0x1ee0b58b5250731483103b046810,0x1e8534a65b1c438c410272406820,0x1cd2b1497ad072040311b6a86880,0x18d2b9eb5250720c4101b6a86a00]),
(0x8c1d8321001f947532cb900000,[0x640b4e502c46,0xed10d2522c20,0xe610dc023c25],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_44 : OK 15 L16.flatten (d15_2_44.map (fun x => x.1)) := bat_ok (by decide) d15_2_44 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_45 : List (ℕ × List ℕ × List ℕ) := [
(0x79bc0c33c781e0cccc0003300,[0x7120832b826,0x22300e850ca9],[0x1ee5948950c47430c1037ac80117,0x1cd50c4f31d0522d810276c80147,0x16e7a54520c4c31d01037ac80417,0x14d73cc311d0b614810276c80453,0x1ee6b16a4a0e520c4101bb040543]),
(0x8c1c1f280027c1f403cf800cc0,[0x147190a6101e1,0x871b5e6100a1,0x1aa1802232085,0x147190cf100a1,0x67690a613c01,0xa623da752c60,0xc51bda752c8c],[0x12b618a47a8e31350103b22c4144,0x1276b1ee31481029631236406044,0x1276b1ee314810296312363c6204]),
(0x829c632800c1f066060a06701e,[0x9520640b5e2,0x1aa024640a0a2,0xc5700e26342b],[0x1ee6b16a4a0e628c41013afc1450,0x1e8218ea5b12e68c41017aec2a10]),
(0x829c632800c1e266060a06701e,[0x1054b54410061,0x14d4242221403,0xa8524221b404,0x1aa2a48312001,0x1056a4640a802,0xa84b54119c44,0x1402a5830bc82,0x1004b5e412c61],[0x1e62a12270da72316102bae81054]),
(0x829c63280089f066060a06701e,[0xa84a9a410061,0x1aa2a48312001,0x1056a46412801,0x1404a0830b1e2,0x14d2a4221a004,0xa86a44122803,0x1054b54121c43,0x12042883095e2,0x952064135e1],[0x16811cc570dec2352102b9b80254,0xee688cf62d4940403217ab00a81,0x16c21cc3715e81352102b9b810c4,0x18b6bd04724e55040311a5d441a0,0x18553d09710eb6840311a5d46300]),
(0x8a8407e80031cc7800f3e67000,[0x41229a501c6f,0x83115ea6b020,0x1aa114c722423,0x22510e51b40f,0x1e51a96c0b882,0xaf191426002b,0x1aa0888538066],[0x8c69dcb2990f50403126a300a50]),
(0x829c472800c1f066060a06701e,[0x1054a9a410061,0x105524221b404,0xa86a46412801,0x1aa4246411401,0x14d2a4411a004,0x1aa42483115e1],[0xa3138e87ada46040932b8a80a11,0x1aa720e4619e958c410178800a50,0x1ee6b16a398a41250100faf010a4,0xe84acaa6918f70c4101a6041450,0xef214c9729a858c410334bc6280]),
(0x8a1c1f2800c67184330e000cde,[0x73358b208a3,0xd21d0928866,0x53988363dab,0x1401bd282b886,0xf2a96c238c3,0x3690a6428e9,0x60510c5435e9,0x60690c543ce9,0x83680a64bce8,0xa07988361d4b,0x642814f3a0cd,0xc5380645a9ac,0xa0398835a9ac,0xc5181ea6b087],[0x1ee6b16a1040941cc520fabc0215,0xe8229cc7b52312ca101ada80944,0x16f2292c435c730c41016ec80950,0x16f2292c435c311cc1016dd00b04,0xeb4b9a82314530c4103ea6c0b10,0x16c6bd074b8c520c4102a6340b40,0x4720c01418ab6a9897bb08c1055,0xee7b4a620c410310a5a5ff01145,0x1ae7a96c41cc5204031270e8114c,0xcd4a1ec72d47104032175101151,0x18d52dc67a12101c432175101445,0xce10c872b5ec4040a5a5ff01451,0x18e31d0d5a9e1014831270e81470,0x18f7350b4a88311cc1016ec81484,0x1884b5e77288b28c4101ada81490,0x1ee6b16a10408498e5193abc4015,0x10b530876b923114c103ea6c4484,0x18f7350b4a88730c41016dd04490,0xec3392b43da31148102a6345480]),
(0x1f8f0c33e660663c3c6180000,[0xe00a06452c49,0x41380644990a,0xe80812a1bc44,0x71214923c23,0x7520225912f,0xe05a149209e3,0x9428415b0ef,0x3090a63b848,0x1494016f134e1,0x2040883498ea,0x1e052d8d43927,0x41180e82a886],[0xcb6b9ec2040742543116a640117,0xca5bdc8235256040311dc880153,0x1ee6b16a48c48398a1013adc0514,0x1ee6b16a4a0e628c41013ad00550,0x1ae7b0652040b52507308fdc0833,0x18b7b501038c950c4521cfc80853,0x10e798eb5040d61483126f500913,0x1aa639e3104073250522f2b00b03,0x1ee62d431250101ccd217ac01045,0x18f6a16638c41024ae22add01105,0x18d7a9673388940c4101746c1150,0x1ee6b16522923120e101bac81444,0x1e831d4312d89704042b7aec4051,0x8a62ce313909694c103f8944054,0xce6b1eb20c484a8a101e2244114,0x1ee6b16951d0620c41017ad04150]),
(0x887c7c280099e660c001e7b300,[0x224b546200a3,0xa6525e8100e1,0x1aa3242240ca7,0xca2a5e708102,0x125698e80a802,0xa6429a9004ef,0xa95184143407,0x1a9080a622043],[0x1ee6b16a20c4940407317acc0a11,0x16c6bd07314831040e4aa6000b01]),
(0x8c658c200c3e1990f706618000,[0x40184a64bc8e,0xc5201a712861,0x64300ed120a1,0x6094835b44f,0x221812e33085,0x83300416b8a7,0x41201c92b066],[0x1c94296f395a100c44333a281501,0x1ae3bd055a923110c1033a281504,0x1cd3bd6a4152430c41033a281510,0x1676a9cf4950100c44333a286041,0x10b4bda5728e3110c1033a286044,0x1684bdca694e430c41033a286050]),
(0x8c1d83214017967433c9900000,[0xc7205e503862],[0x1c94296f3948d6040311ba2802b0,0x1a65b1cf21d282840312ba886030]),
(0x9b0703020ca85c01c8c201cc1e,[0x55bd221b824,0x1007b1c21a824,0x1855bda410061,0x18502c640bda2],[0x18d7b967415492040311b8801700,0x1ac7914e598e848c410178781d00,0x1a7625c55910f5040311a6081e00,0xca29d8973c831350102f5842054,0x1ae7952a5b107304031132102150,0xad78dc7309092316102baf06014,0x1cc3a9a8790ab48c4101a6586050,0x1ee6b16a4a0e62906100bb0c6084]),
(0x998730003d98466c0c31863300,[0x4163d4343887,0x4178d072158e,0x41729e329c86,0x227b1c339488,0x20708a62214f],[0x1ee6b16a4948838c4101bb106013,0x1cf6a92c5a0e520c4101bb106043]),
(0x98670c030ca651870b00000cde,[0x1ed5b0e50a0c2,0x87b1c132845,0x643a12e32805,0x10b3bc0133045],[0x1ee694831040c5a92839ba8c00d5,0x1a5598ec19041021ee4aa4d020c5,0x18a4b50b7b8c520c4101f1d420cc,0xad5b066390487840e4aa4d040d1,0x14c4aded438c31148101f1d440f0,0x1ee6b16a4a0e3118a1013b0860c4,0x1cf6a92c5a0e628c41013b0860d0]),
(0x98c700c2808a470072337d9020,[0x1835bda240027,0x37adc70a502,0x22035eb2b064,0x6c02c413bda8,0x220306b335e4,0x12038d4e5950d,0xa0235c908d42],[0xcf7358b5250720c410171e81114,0x1e9388ca72d8d190a1023a6c1a40,0x12b7088a63da82986101f2701c40,0xef019686844a2906e4b34202015,0x10c205cb794cd524e31038882114,0x1a5700ea1b16f0890921a2286005,0xaf11dca60c896a16101b3f46014,0x1830290e2844b4b5e639399c6021,0x1ee0b58b5250731483103b1c60a0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_45 : OK 15 L16.flatten (d15_2_45.map (fun x => x.1)) := bat_ok (by decide) d15_2_45 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_46 : List (ℕ × List ℕ × List ℕ) := [
(0x9a8707020db05c00c8c201cc1e,[0x606918b33ca7,0xc2ac6413da1,0xb2b08313da1],[0x1ea28824181a9721863af91c0055,0x677aca6535092044e033a4c00c5,0x1ea28824181a9721863af91000d5,0x12a5a0e62918f704031376ac00dc,0x1ed188274016c728c449623c0215,0x12f638e86a8c520c4102f6000293,0x1ed188274016c728c44962280295,0x18a4b50b7b8c520c4101f1c402d0,0x1a5598ec191e81040e4aa4e802d1,0xc829d6f6a883139210333a402d4,0x16d3b9287b046504032174a40851,0x1e9621ae3a8c520c4102f5fc0893,0x18b68824180e62b9287aa3fc0895,0x1e8698aa491cb6040311f110089c,0x1cc3b54f424453040322e5ec08c1,0x18d2bd0418947584064bb8a808d1,0x1cf6a92c5a08311cc1017b0c0a84,0x1a579cc37098b52121013af00a94,0x1cc3a9a87916530c410266580ad0,0x1ee6b16a4850731483103b101510,0x10d7b8e95156c2040311b8841520,0x1ee6b16a4a0c520c4101fb081a10,0xca61dcb7b52828c41013af83800,0xca61dcb7b52828c41013b003840,0x1cf410cb5152c68c4101fb003a00,0xa96396869d4f2040311b3f84520,0x1ee6b16a4a0e609483103b1860a0,0x1a77a50e3158b20c4102bafc6120,0x14f63528391cb2840311b8786420]),
(0x98670c020d8641e303379f8000,[0x227006479948,0x4130064628af,0xc51018f22c23,0x561822591ed,0x351022699c9,0xa0118836342f,0x60090c55344e,0x83080a65344e,0x41780a64118e,0xc5101ec1ac24],[0x1ee69483120cb6254101fa900055,0x1a9531cf588c740c8101725c0097,0x1ee6948859cc96040312b96c0251,0x10c498eb2b5ee2040312af3c0293,0x1cf6a16521cc10258312b96c0845,0x1884aca63b5e10388312af3c0887,0x1af2a9c8618e1011631269fc0a07,0x1ed2a18a718e4584031269fc0a13,0x1ee6ad8951cc520c41023ae40a83,0x18a3b5eb72123118a1013b1c1a04,0x14c3adcd7a12628c41013b1c1a10,0x14c4ad0d719e10148311ef502283,0xae118ea58c8c7a121037b142414,0x1c51296638c884b1e1037b144114,0x18a4b5cb419e52040311ef504883,0x1ea415a459981038e312627c6007,0x14f411656998e3840312627c6013,0x1cb218a83a5a31314103f9806044,0x16e220e62a5ac50c4103f9806050,0x1ec2a1ae52d2310407313a746083,0x885a9e7731a3114c1027adc6104,0xce6a9e559d8820c410274646110,0x1c66956a79d83120810274646404,0x10459dca7b1a530c41027adc6410]),
(0x98360442818344a18383df0009,[0x1ae480433914b,0x1cd1012a21c6b,0x1c15010733d23,0xcd180a40b04a,0x2b3818f69509,0xcb7808570988,0x2e4014978ce6,0x161600e86a5e5,0x166201ec120ae,0x1a6280620a88c,0x1ae480623914b,0x1ae008e91a964,0x1003b98f4996a,0x1e0618e823825,0x21b8a44acca,0x31192a205c5,0x5235ec10563,0xcd2804362881,0x9535071ac22,0x1a61808553041],[0x1ee6b02b5250731483103b140225,0xae118ea58c8163d09683b141540,0x1413adcc7a12d20cc5103b141811,0x1276a04533d8e52c64083b14240a,0x1670a9c6290624258f683b1460a0]),
(0x9e070300cce85401c2c071801e,[0xc063d4223823,0xa04b96143c47,0x1e02acc40b062],[0x1cf6a0cc5a92720c4101788420b0]),
(0x8c670c090ca64998030e000cde,[0xa051883634ef,0x60390c54b54e,0x1403bc412b1c6,0xee500221a5e4],[0x1aa790627212b284063b3b0c0151,0x14f59109388a36818133abec0255,0xed62ca64b8887840312a6080550,0x14d7b90920c4102ca63b3b0c0a05,0x1a7625c4594c1021e312a6080a84,0xee52ded6212520c41019b9c1243,0xed62ca64b8887840312a6041510,0x1a7625c4594c1021e312a6041884,0xc5431ab50c81038e27a605c2245,0x1ed7206a5b12730405209e30224c,0x18d791663a0a10254313b8802884,0x1af710ca5b12311d01015e1c2a04,0x1ed72d892194740c41015e1c4150,0xa6428646356e384027a605c4251,0x1af72d8940d4101cc5209e304270,0x1ac79d0522cc95040313b8804510,0xee32ded6212520c41029b9c7000,0xcb3b98d7a14311481025b907100,0x1663bd0a731a520c41025b907800]),
(0x8c659c200c3e3190f706618000,[0xc50816f21c43,0xc5180ed12c81,0xc53816f20943,0xc5580ed11141,0x22780a67116c,0x64680a6408e9,0x1602bc41530c7,0x7334645a0aa],[0x1eb698884b0e550403139ac81510,0x1a97b0e85988550c41039ac86050]),
(0x8c1d8e21101db064734b100020,[0xe62142278c0b,0x833144159c0f,0x42b4e15244b,0xa03056411da3,0xe078c856056e,0xc7015eb11061,0x66950258c2a],[]),
(0x831f030a40299c06cdc060401e,[0xc03b5c122443,0xc069d8312081],[0xc71240a215011b1ae5bf9d80055,0xc44146a3a441031ae5bf9f00415,0x1077308b2bda93040312a65809a0,0x1e929d865b5c82040312a3200ac0,0xc44146a3a441031ae5bf9d81405,0x1ee6b16a4a0e609483103b201920,0x1eb7348649ca86040312a3201a80,0x12f3a9cb634c520403123a601d00,0x12c3348b7a8e570403123a6020d0,0x14c3b82f425a658c45203b2020e0,0x16c69cc8795c920c4102a65821a0,0x1056bccb3b1c92040312a65828a0,0x16f7148861da930c4102a6582920,0xcd2ad8f3a5c820c4102a3206140,0xc77248f6aca860c4102a3207100]),
(0xa60300e030186003c3c679801e,[],[0x18973da52040732d431232540c03,0xca49d031148102dee635b900c05,0x12a320e102de31148e635b900c41,0x149418e10398520c4b7b5b901441,0x1463a5031398b78405235b901450,0x12c7b9a520c4b51cc102325414c0,0x18f6a5cb50403114873232543030,0x1283a8c522dee60403135b903050,0xc74292b7948e60c41035b903110,0x10951cc520c410398b7b5b904805,0x1ec4b5cb51cc520c41023254480c,0xe65212b7840313985235b904904,0xe84994e6040522de3135b906104,0x1073254e60c4b79481035b906110,0x1ed7312311cc102d452232546300]),
(0x81e630d4001e199cc33618001e,[0x416b0ca42c07,0x41035e753106,0x41535ec2a0e6,0x4c0bda8500eb,0x416356a398a8,0x201356a41987,0x416814562cc8],[0xe8335cc50c4102d2523f84c0c05,0xa869167625c65040313e5c81053,0x14f42d8d70c4520407326d341a03,0x14c3b9e848c45234c102fb201a04,0x1ca330ed4040312d2523f84c4205,0x12f7356851cc520c41033a1c4d00,0x16a7212d7948730c41033a1c6600]),
(0x1fe30c0f08619fcc336180000,[0x41600a64114d,0x41600e8291a6,0x1608c539148,0x1801290d33c25,0x20608c54114d,0x41634c538d48,0x180134ca3ac28,0x160907511a6,0x160907311a5],[0x16e790c85158d4840311dcd00853,0x127429cb7b08530c41037b1c0c50,0x16d6392a79cc520c41023a741a03,0x1cf5a928394cc20c41037b1c4850]),
(0x8c1d8e21101d90f4334b100020,[0x643144179c0a,0x80115276ac26,0xd219225202b,0x85335eb08142,0x628da25202f,0x62b4612204a,0x83298e25002f],[0x1eb698884b0672a9c1009ac812a0,0x1eb69904625ca29c61009ac81508]),
(0x8f0580e040379d1540b2e04200,[0xcd11d401a024,0x3385c42bcc2],[]),
(0x81e5b0240c660790f3061180c0,[0x41224ce43060,0x1227840e59188,0x412390933c60,0x8225a70ac62,0x1200a1eb21c43,0x414a18b201e3],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_46 : OK 15 L16.flatten (d15_2_46.map (fun x => x.1)) := bat_ok (by decide) d15_2_46 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_47 : List (ℕ × List ℕ × List ℕ) := [
(0x8f0583200c3e3c1530c3e00c00,[0xa011d640b469,0xa038dc223c26],[]),
(0x81bdb024206386f0f306140200,[0x43090e93010e,0x430b90930085,0x23120c04b487,0x430a5a72010e,0x120121c43bc23,0x411b8e031524],[]),
(0x81e530c400e62793300618001e,[0x223bdab03109,0x1070282b23da3],[]),
(0x8f0583204c36261430c3e80c00,[0x2222caf3b060,0x640acaf6a847,0xa7081c921843,0xab2054f13060,0x1e0094837284c],[]),
(0x8f0583204c361e1431c1e00c00,[0x227940461c6e,0x222156f03067],[0x16f6992c220a770403129ac84a10]),
(0x8f0581a044371d3500d2c04201,[0x8619d4d0a040,0xc46a8e300448,0x1a611d444a060,0x147190061202d],[]),
(0x89e530e800e62793300618001e,[0x4d0a568300e5,0x226a5672bd06,0x1a00a4e831045],[0x12e6bcac20c4a598e102349c1414]),
(0x8f0583204c361c7500f3804000,[0xea10d0623401],[]),
(0x9e0503e0c0665400f3c21180c0,[0x4122ccf6b060,0x6412d0d01c2f,0x641196f01428],[]),
(0x8f05832048361c5500a380c04d,[0x1496840b33068,0x606a487594c1,0xcd00d0122547,0x204254d62cce,0x14058483799ac,0x369127514cb,0x120404e660dae],[0x6b391cc689492850f01ba180154,0x1633904d638287a92501ba18022a,0xe910caf6ad0a0988c03b96802a2,0x12710d6d794c46214103b9680514,0x1ee6b16a4a0e629062083b240a81,0x1cf6b10952c8311cc5083b240d01,0x10a0088f499a5730675878247001]),
(0x1c841c060c562986320800031e,[0x12b1310e02825,0x1e512cec03426,0x417b0c77140b,0x22731097940b,0x1c6021e21ac24,0xe80192121443,0x1c5121890282b],[]),
(0x851d8300401f987239019e0000,[0x8618560125a5,0xc1288834240e],[]),
(0x307e0cc630a636170038603300,[0x220348b61d46,0x410348b328e5,0x2201d436ac86,0x187009e55b4c1,0x4b5048361c0d,0x1a2604c559c0a],[0x1cb41c833144c6bd2102b25c0057,0x1ee6b16a4850520c47302cfc1443,0x1ac3a92f419c520c4102f8ac3440,0x18d4bcea419c31148102f8ac5440]),
(0x79bc0ccf0781e0c0c0186001e,[0x14930064130a1,0x22300e8534a9,0x12a191ec28166,0x120128a65902c,0xc5100e84b82a,0x9328221b0a4,0x2229c084b4ca],[0x12c3356451de3120a103ba0c0544]),
(0x1e1b03c371e05401c2c01040c0,[0x1681112719420],[]),
(0xc19cf0c0318661e303079e0000,[0x2684a640d8a],[0x1ee69ccc5948a48c41023b181113]),
(0x861fc0c0c0781e0cccc000331e,[0x224a98d30165,0x18b6a86903c22,0x224a98b301a5,0x12a130ab6bc20],[0x6e79cc10148d62d49409e3c10c3,0x1c8514896bd6100c47331b001143,0x1c8525a523d6100c47331ba81443,0x1ed7148101ccb50c494332543300]),
(0x1e1b03c371e85400c2c01040c0,[0x16808d2721440],[]),
(0x1818033120e78018fcbf0018000,[0x100119e12ac64],[]),
(0x18600c3180fe001830036183fc0,[0x14209168180ef,0x8313d0a62420,0xe82244a02c6d,0x1e8128645a420,0x224116a1bce0],[]),
(0x18380c0da03980864cc0180331e,[0x413212a3bca0,0xa61350703829,0xc54096a3a401],[]),
(0x9e0503e0c0663a01f2c0700c00,[0x22291271b40f,0x24180a25bced,0xa0209070a46f],[]),
(0x1b0001e019f33b018078f0001f8,[0x430b8eb40149,0x613896a7b8c0,0x61138ea4acc8],[]),
(0x9e0503c0406e7a00f2c0704c00,[0x830bdab29840,0x83135eb01827],[]),
(0x1980214118207d001f8fa07fc00,[0x4478ca103568,0x821b9e102d0d,0x645bdc12a040],[]),
(0x79833f33181e06f0f00003300,[0xe00a0c523043,0x831012a43c27,0x4b384832a506,0xa438c225a50c,0x71a18b09882,0x222012a43467],[0xe532d28731446840313f9340550,0x1ee69cc942d4310405231e1450c0]),
(0x9c1d0f210059f063c701878000,[0x4130d0d224a0,0x1a418966080a9,0x224b5ca18104,0x414a06d71540,0x83334225a4a0],[]),
(0x186028004c087f8030001e7bfc0,[0x6412d2103dcd,0x61790095b942],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_47 : OK 15 L16.flatten (d15_2_47.map (fun x => x.1)) := bat_ok (by decide) d15_2_47 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_48 : List (ℕ × List ℕ × List ℕ) := [
(0x8e1582a040363c1500c380c84d,[0x207a9c65a06c,0x1400b5e331168,0x66a0613b949,0xd228e65a062,0x204198e53d2d,0x30996d7114f,0x6704e87b523,0x1a0418470912a],[0x28030e352c4d315cf4939680a81,0x1ee6b16a4a0e629062083b280a82,0xaf390083242d52d8e10f3801225,0xa24bce352d0d305cc0139681282,0x10d0b8833154913d67033a102054,0xc72a48f4356c7284100e8c42064]),
(0x8e1582a040363c1500d380c845,[0x2a6996303c88,0x83699613bd40,0x6133daa72c80,0x8a5b5e311820,0x235180f5b88d,0x1660910d19d4f,0x830bc0b69546],[]),
(0x8e1582a04036bc1500d3804845,[0x232196a035e7,0x2a335e302c88,0x261a9c0221ed,0xea0910d188c0],[]),
(0x8e1582a04036bc1510c3a04805,[0x830accd7a805,0xe130d2e69404,0xad01d6448861,0xc508d2e200ef,0x232bcee59804],[0x1ee6b16a4a0e629062007b28005a]),
(0x1059f000c31c1d803070181b31e,[0xa6135c801c2b,0x1020b9a6480aa,0x102704a64b40a,0x22321602a5ae,0xa60b5c859c4c],[0x1ae7a50b6282521cc31036d80503,0xe66b10f72d452040312673412c0,0x1ec488262900e3a1a35ab5a82015,0x144339af5a58100c483977305081,0x1865a14971de52040313660050c0,0x1e45a54d41ca31040663adb85201,0x1c47ad87324a310408537acc5401]),
(0x130381e39800fb018078f039c00,[0x14522c4338026,0x620b56570088,0x2368928201c5,0x850a9a33004b],[]),
(0x1183e0803600f87ed8b80f38000,[0x62099c55008d,0x620b9a920145,0x430992d28144,0x435040e3152d,0x4350406495ae,0x617192a2b444,0x62704a44980a,0x61308a46b80a],[]),
(0x889d87208027b87600c7880c00,[0x41228ed2a060,0x413a48d4140e,0xea011011b44f,0x83094e05184d],[]),
(0x1261cc010f386000333379e001e,[0x224316e698e0,0x4c0b9a730105,0x1c00aca640c47],[0x1c6610a103d03135475a67f42445,0x1aa721231148103d673332a824c4,0xed4ad0c78403114ca23b63c2505,0x1c47a9ab28c46384084b3acc2511,0x1a87b96951cc100c452337ac25c0]),
(0x8b4582e04035bc150073624120,[0x142184cd7900b,0x4d0996a38c80,0x2250c8d7acc0,0x4d0a8e4180cb,0x4a0b5e330164],[]),
(0x33c398219c0c00e077ffe00000,[0x18531c435802a,0x4309dc560086,0x433040c23ce5,0x43284e60308e],[]),
(0x33c39801fccc00e0767ce00000,[0x61388a4638c0,0x623040c2bce4,0x433848563806],[0x16a498a4431a7080627bb8f800b9]),
(0xde05c0001e03980383871c1df8,[0x620a9c8580e9,0x430a16a3812e,0x623852a72d00,0x4150ce85b920],[]),
(0x1918050d602b84064c0c980331e,[0xc51350a03827,0x4a321a14b0a0,0x10d0998053845,0x107101260acaf,0x1a85158170c46,0x1072a42233d4b,0x2a408a60352c],[]),
(0xb0c3862084c1305056088cd0a5,[0x1a61014472d07,0x2d281285b883,0x1004844f299c4,0x80094cc4a968,0x1a6029c259d04,0x1a6500485b887,0x83082e525e4,0x803282b41582],[0x16e7b58522903498470079f000a9,0x414012d628ce3ade41979a0090a,0x128315cf6a96139183101bd01114,0xae3250d791821a967081bd01242,0x18e0a5ab38c48500c42bfa002405,0x1ee6b16a4a0e629062083b2c2421,0x18e0a5aa20cc55804743fa002460,0x9408243acce629ed1979a04290,0x1230bccb6b0ee209454037504821]),
(0xb0c2866180c1307046088cd0a6,[0x8812921315a0,0x101208ad50126,0x282080933daa,0x88088a9501a6,0x1012292d008a6,0xc0530413bc8b],[]),
(0xb0c2866184c1307046088c50a6,[0x1041292d09406,0x146090ec12c08,0x104508ad0a406,0xc24002a71c8f,0x88088a953406],[]),
(0x1c100e010612a6800334b100cf8,[0x10e0b06d59840,0x1ab0b06e01848,0x1070a46d0284f,0x416356e40c09,0xe80a46f6a840,0x1ed385491a002,0x1ed120e30a809],[]),
(0x1c100e0107126680132cb904c1e,[0x1ee5940121c43,0x22634ae49c08,0x227950b4b007,0x224b4a74380c],[]),
(0x1c100e0103526680132c9704f04,[0x1ee11d6400c25,0x167088642bdc0,0x2b708642bc0c,0x27788642b809,0xa20a5cc3b40f],[0x1c15bced4080a214c3627a104490]),
(0x1c100e0503126680122c950ca46,[0x102614295bda0,0xa14890c7ada0,0x48604a95bda0,0xa1625686bc02,0xa0135e9720ec,0xd2890c70527,0x22b56c385c9,0xa14a04c7ada0,0x1024b1e16ac05],[0x14e1948c5bd27120cd083938090c,0xe91904163dab028ce41782c0c03,0xeb1904d638294194f01782c0c90,0x4d1b0eb23d21028ce41782c4103,0x411b0e92396d4194f01782c4190,0xe14246a134c57316f013b2c4412,0xe542466139416b160793b2c4481]),
(0x1c108e0103126682122c9504b0d,[0x1a50b0ee40809,0x10e098ac1ada0,0xe8485e050cad,0x1070a8a91bda0,0x1a50a5c74080c,0xc2b56e49848,0x1a54b0e243801,0x8098ac1adaa,0xc6a0450ad26,0x1a1020e93154c,0x10e618a100dab],[0x1002b5cb0a9e93904c30f82c0095,0x1cb2984c69c0f5110908f8300c90,0x1ee6b16a4a0e629062083b302045,0x402b5cf31d6c5110908f8304190,0x18d1904e794275a12a01bb284490]),
(0x1c108e0103126682122c9704b06,[0x4171d85225a0,0xad4b0e143840,0xe048941291af,0xa2730ed0242b,0x1a149d82038aa,0xe608c1591a5],[]),
(0x1c100e0103125e80102b9904306,[0x2202da57a1c4],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_48 : OK 15 L16.flatten (d15_2_48.map (fun x => x.1)) := bat_ok (by decide) d15_2_48 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_49 : List (ℕ × List ℕ × List ℕ) := [
(0x1c100e0101d2468010288f041f8,[0x413bdc352c09,0x43331415a40e,0x6262d2133c0e,0x62524c13b00f,0x614a98279807,0x225b1e372406,0x237a96249807,0x23030e25a5c6],[]),
(0x81e20f23028011fcc3061180c0,[0x18d208a602861],[]),
(0x1c100e010652c6840538af01c30,[0x471952f72820,0x2313dc502ce9,0xe513dc151069],[]),
(0x836217260201b198f60a01cc00,[0x22025a44146e,0x64115090302d,0x9120647b02e],[0x1ee2152a431a758c4101b4504910]),
(0x1c100e1103d21e80182397261c0,[0x805b9e129c4c,0x1601988163848,0xf10cea2242b,0x332d4163c48,0x4100cef3114b,0x41010cb38dcf,0x4120163399ee,0x4102d4323cce,0xf21c612a849],[0x1ee6b16a4a0e62906100bb34090c,0x435a4a44358e3bcc102b9b40c0c,0x64435cf3a5865a8a20839a0100d,0x713c2d42dca2312530fa101221,0x1271118d5a14e7840530fa101241,0x167730692154d408c103f85c1260,0x18a12d2e220ed7840530fa103021,0xa13c2e411a75a58530fa103041,0x6971167621aa2984103f85c3060,0x6a7116d614e9408c103f85c3220,0x16d7306a221272984103f85c3240,0xac5a04e4b4643bcc102b9b4410c,0x1ee5b4cc3a0644944102b9b44418,0x853bd6e418496b06102af24441c,0xcc59dee6a483408a102b9b44484,0x16e3a0857b52230d8102af24448c,0x8a6a06e2b0e64bd6100bb344490,0x189398626a0ae7ac8102af24450c,0x653b58e321227ac8102af244c0c,0xa442d4f49ccc6b8620839a05401]),
(0x1c108e010612c6860438ad01872,[0x1a209d8e50c09,0x14e384a469802,0xa485e74104d,0x4750c2d7b925,0x1a24846c3b80a,0x12201d8d5046f,0xa0a0e923da6],[0x14901d0f2096e0b1a329bb240249,0x1ee6b16a4a0e629062083b3c2049]),
(0x833a19e6020c30f9f60c0c6000,[0xa4424437802e,0x43484a40350c,0x622840d49c88],[]),
(0x1c100e010692ce800639ab01821,[0x1cf09065588e0,0x8329d6e78440,0x222b9e419d60,0x642acef0044e,0xeb2906e0082f],[]),
(0x83601bc60c8ff186360a004000,[0x64098a703448,0x4194226a4ea],[]),
(0x1c100e0506d2c6800638ad09822,[0x455906e09c0f,0x247950a1180b,0x1e058462424a4,0x1602184e0b0a8,0xb1158e09864],[0x1ee6b16a4a0e629062083b380903,0x1514626acef6190e227a180c03,0x675340f2ac226190e227a184103]),
(0xb0634320c060181c030611b2c6,[0x1495b58018444],[]),
(0x1c100e0504d2c6882038ad01c38,[0xe3289ea72420,0x1ea484e341440,0x12078462530e8,0x23488ea615e0,0x1e72a84102464,0x204bd8242c6a,0x61788092b0ea,0x1413bc091a045],[]),
(0xb0634320c060181c0302312686,[0x1492358b08c02],[]),
(0x1c100e0d0592ce822038a911032,[0x1050904f32d40,0x1ea2846222407,0x14123da02a507,0x12a780283b443,0x1ea3952320801,0x1470046f6a4a4,0x2a4a0ed1100f,0x120509a87b023,0x1413912d7a005],[0x1ee6b16a4a0e629062083b400033,0x2c1b8ca3952b409a4783b404488]),
(0x1c200c1d0b059d0670a88858300,[0x2f1194428d00,0x4f0a8c44a060,0x22428c468de0,0x222bda932808,0x2253d0419809],[]),
(0x18219c112d34381070a88060ec0,[0x12858c4178145,0x8b40c4178146,0x142184805b509,0x1421840943564],[]),
(0x1c100e1105d25e80102ba724220,[0x222296678c07,0x415948e79c03,0x227a96321807,0x22219ea58c0e,0x222bdc759003,0x41390ae52c0f,0x225b9e531c04,0x2272ce533c04,0x830bccb0204a],[0x1ee6b16a4a0e62906100bb484488]),
(0x1c108e090592c6822038ab11038,[0x3485e761542,0x538c8f0ad4e,0x248d0f0ad4c,0x148da71394c,0xa49c4f0946d,0xa078c871394b,0x278d095b145,0x138da973145],[0x1ee6b16a4a0e629062083b440033,0x1ae5112c2bd663850200f37c0217,0x2f12c6d6392451d06017b300432,0x18f38d6d0b92400906517b300823,0xe862c821b926505e5037b3c0c06,0xea63c897150b688c008fb281248,0x4a69823730e87a4ab013b381288,0xef62889409cb014cd08fb281380,0x12372ded6082451d00317b302031,0x2b1bc8d49d853390a00bb3c2414,0x12472d021b0e6505e02b7b3c2805,0x2c1b8ca3952b409a403fb402c04,0x1042bd49730eb688c100fb284288]),
(0xb21b60e23038061b04c800331e,[0x224b5802a966,0x490a1a6600ab,0x1a209d26500ab,0x223b5055a4ca,0x41324ed42ca0,0x22335093aca0],[]),
(0x1c4011300ceb8106f08f001b300,[0x412290c0386f,0x10f080a619c44,0x64130085342f,0x220386c2a906],[]),
(0x1c40093d1c099e06b0cc0603300,[0x143110070b1ed],[]),
(0x1c40087d140b1e06e09c0667000,[0x4123daa02465,0x4a1840d2a48f,0x14223da12a460,0x1a51904a60028],[]),
(0x1c200c2d0a15870004709621ee0,[0x221b1eb4900d,0x226a4ea1900c,0x14303da22a428,0x6702dae0b0a2,0x16a23ce611401,0x227a56353004,0x6a4bda811401,0x22391aa5a40c,0x676356171440],[]),
(0x1c60083d0c099e86b08c0663300,[0x1420b5e448067,0xe9080a66b84a,0x4909de6680aa,0x1aa080643b049],[0xca5b0ef6b92100c48217a6010c1,0xe97b1a872d431148101bb2010c3,0xe84b5ca7996311481033a241a40,0xed5a1cf5192520c41033a243140])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_49 : OK 15 L16.flatten (d15_2_49.map (fun x => x.1)) := bat_ok (by decide) d15_2_49 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d15_2_50 : List (ℕ × List ℕ × List ℕ) := [
(0x1c42086d180b1e0ee09806c5020,[0xaa1106d0302f,0x1aa10c854b020,0x41791202b4ca,0x417a4aa3b406,0x226952a03c64],[]),
(0x188190f0b3307b81300c6798000,[0x162091a6500a3,0x462846468169,0x163110a653c20,0x165218227b460],[]),
(0x1c100e4107d26680032c9f80c00,[0x2221caf0246e,0x16228483039ec],[]),
(0x1c308c190614c74240588c019a9,[0xc16b94861407,0xe00b0ae6acc3,0x1a1480c863943,0x18d09d2370806,0xa0a4a86bcc3,0xd4850663943,0xd304ec48dc8,0x266a0ee4940a],[0x1051ad8669de013941227b240055,0x1871b50f594c013941227b240215,0x14d58c442980743dc960758c1261]),
(0x1c210c350855870440709a032c4,[0x1241a98d78801,0x890a9827b403,0x2d20c4902987,0x18409d221b40b,0x8c19d2d58801,0x18400c4d09d2b,0x2d124e450d80,0x83031493b42b],[]),
(0x1841987158381900e09c007f0c0,[0x8a58c022b42f,0x1000b4ce1b044,0x1601a8227a485,0x1a440c0512981],[]),
(0x1c140e4105d23e9020279f80200,[0x411ace033dc5,0x2228d4f31c0b,0x61309c429c0b],[]),
(0x1c20148007e538b06787b006000,[0x4121de3718a0,0x2278ca441c0b],[]),
(0x1c2004e101c5f970678780c0000,[0x432bc0142c86,0xa6221e30082d],[]),
(0x436260d83f003c1500c381cc00,[0x411954b63c80,0x41600a342c89,0xa01902272d87,0x221ac0a2bc8c],[0xcc490ef6ad0570c4102ba0c6410]),
(0x78630cdf0c60000303079e001e,[0x1605048c41922],[]),
(0xcc0383180c303c1500c381cc1e,[0xb7a8a30b082,0x1ec2ac411a804],[0xcf7350762d4920c410176a81910,0xea410ce5bd2c68c41017b003410,0x1ae799075258b204031176a86050]),
(0xcc038c183001b074030e01b31e,[0x1475bd8430065,0x18f3aca622803,0xea62ca61bc04,0xea02c832b1e6,0xa33d8b110a1],[0x18e3bda6525052040312f4ac1940,0x1ab3b1c97a0c310405229b901c80,0x128399cd7ad8310405229b903440,0x1cf3354962d0100c87117aac4205]),
(0xcc0383104c303c1500c381cc1e,[0xaa5bd8410061,0x1ec52c2221403,0x1ec2ac830a802,0xaa7ac4123003,0xaa62c640bc02],[0x1ab7b9022b064498e102bad40914,0x86521af29dc96040312f4a01a80,0x1cf5b50920d85104063abad44221,0x1e7731a4299494040312f4a06050]),
(0xc0637014c00181f0f0079e0cc0,[0x1074bd8b0a802],[0xea411c628c4102de9637b000505,0x10a49cc523d8312dc10376040944,0xe9520c520c4f6040b7376044111]),
(0xa2c66008192d70021577101828,[0x1c22a82323ce0,0x13ad036b045],[]),
(0xe1c03fcc1c6398ef8f80000000,[0xa62204368027,0xc51910713420],[]),
(0x1c108831509c04185315b90680c,[0x1c102dac398a2,0x475952f6100e],[]),
(0xc305180c13420301898c05d0e6,[0x16150900335e9],[]),
(0x582dc083166106030286141e70,[0x16241d490046f,0x14348568008ec,0x12a3880b0b468,0xe0189c84bc25,0x12242c0a1b427,0x235a40a430e2],[]),
(0x16060cc03f078166cc8f0018000,[0x83099c829c40],[]),
(0x10e188f2c3c787e000001860cc0,[0x49504e82380c],[]),
(0x3838f1dce1fc18000000001df8,[0x1483a40511881,0x865156043927],[]),
(0xa30660082930f02142ca464a0d,[],[0x881944d3b92c7996102bb4000ac,0x104188ad625c7585e602bb400152,0x8819d262b84c7b4015abb4002a1,0xca2aded730e90a064103b4802a8,0x8819d2671582005ed5abb400341,0xca2aded6392719028103b480342,0x1437358f21d6532448083b480c0a,0x881b981395220196d7abb400c0c,0x1041b1c1124a75b4067abb400c12,0x60305af28888725875abb441015,0x1e4625a510cce41c015abb401061,0x8f635253384341c015abb401181,0x1e8714c938dac2096102bb401424,0x1e8714c919d8d5848202bb401450,0x236b98f3912812cc5503b481460,0x10f718a96b0e32096102bb401884,0x10f718a9634675848202bb401910,0x616b1cf4a0e412cc5503b481980,0x6e425a578886005875abb442025,0x6e425a513cc461c015abb442051,0x10b384ac4b46e7988202bb402228,0x10b384ac6a5c3209e602bb402242,0x10b3b5c20a4a3230067abb40240a,0x6e408c74bda46156102bb442414,0x1eb684c349d8e4148202bb402460,0x1c343525219e2005875abb444085,0x1c3435253104f61c015abb444111,0x1683942c1b92d7988202bb404288,0x1683942c70da9209e602bb404302,0x1683b9a228c29230067abb40480a,0x1c3418476912f6156102bb444814,0x16f69823639274148202bb404980,0x18e788ad4a0e41996102bb44600c,0x18e788ad424875846602bb446012,0x1ee6b16a4a0e629062083b4c6015,0x18e7a4e6120a41b4015abb446201])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b15_2_50 : OK 15 L16.flatten (d15_2_50.map (fun x => x.1)) := bat_ok (by decide) d15_2_50 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c15_2 : OK 15 L16.flatten (d15_2_0.map (fun x => x.1) ++ (d15_2_1.map (fun x => x.1) ++ (d15_2_2.map (fun x => x.1) ++ (d15_2_3.map (fun x => x.1) ++ (d15_2_4.map (fun x => x.1) ++ (d15_2_5.map (fun x => x.1) ++ (d15_2_6.map (fun x => x.1) ++ (d15_2_7.map (fun x => x.1) ++ (d15_2_8.map (fun x => x.1) ++ (d15_2_9.map (fun x => x.1) ++ (d15_2_10.map (fun x => x.1) ++ (d15_2_11.map (fun x => x.1) ++ (d15_2_12.map (fun x => x.1) ++ (d15_2_13.map (fun x => x.1) ++ (d15_2_14.map (fun x => x.1) ++ (d15_2_15.map (fun x => x.1) ++ (d15_2_16.map (fun x => x.1) ++ (d15_2_17.map (fun x => x.1) ++ (d15_2_18.map (fun x => x.1) ++ (d15_2_19.map (fun x => x.1) ++ (d15_2_20.map (fun x => x.1) ++ (d15_2_21.map (fun x => x.1) ++ (d15_2_22.map (fun x => x.1) ++ (d15_2_23.map (fun x => x.1) ++ (d15_2_24.map (fun x => x.1) ++ (d15_2_25.map (fun x => x.1) ++ (d15_2_26.map (fun x => x.1) ++ (d15_2_27.map (fun x => x.1) ++ (d15_2_28.map (fun x => x.1) ++ (d15_2_29.map (fun x => x.1) ++ (d15_2_30.map (fun x => x.1) ++ (d15_2_31.map (fun x => x.1) ++ (d15_2_32.map (fun x => x.1) ++ (d15_2_33.map (fun x => x.1) ++ (d15_2_34.map (fun x => x.1) ++ (d15_2_35.map (fun x => x.1) ++ (d15_2_36.map (fun x => x.1) ++ (d15_2_37.map (fun x => x.1) ++ (d15_2_38.map (fun x => x.1) ++ (d15_2_39.map (fun x => x.1) ++ (d15_2_40.map (fun x => x.1) ++ (d15_2_41.map (fun x => x.1) ++ (d15_2_42.map (fun x => x.1) ++ (d15_2_43.map (fun x => x.1) ++ (d15_2_44.map (fun x => x.1) ++ (d15_2_45.map (fun x => x.1) ++ (d15_2_46.map (fun x => x.1) ++ (d15_2_47.map (fun x => x.1) ++ (d15_2_48.map (fun x => x.1) ++ (d15_2_49.map (fun x => x.1) ++ (d15_2_50.map (fun x => x.1)))))))))))))))))))))))))))))))))))))))))))))))))))) :=
  (ok_append b15_2_0 (ok_append b15_2_1 (ok_append b15_2_2 (ok_append b15_2_3 (ok_append b15_2_4 (ok_append b15_2_5 (ok_append b15_2_6 (ok_append b15_2_7 (ok_append b15_2_8 (ok_append b15_2_9 (ok_append b15_2_10 (ok_append b15_2_11 (ok_append b15_2_12 (ok_append b15_2_13 (ok_append b15_2_14 (ok_append b15_2_15 (ok_append b15_2_16 (ok_append b15_2_17 (ok_append b15_2_18 (ok_append b15_2_19 (ok_append b15_2_20 (ok_append b15_2_21 (ok_append b15_2_22 (ok_append b15_2_23 (ok_append b15_2_24 (ok_append b15_2_25 (ok_append b15_2_26 (ok_append b15_2_27 (ok_append b15_2_28 (ok_append b15_2_29 (ok_append b15_2_30 (ok_append b15_2_31 (ok_append b15_2_32 (ok_append b15_2_33 (ok_append b15_2_34 (ok_append b15_2_35 (ok_append b15_2_36 (ok_append b15_2_37 (ok_append b15_2_38 (ok_append b15_2_39 (ok_append b15_2_40 (ok_append b15_2_41 (ok_append b15_2_42 (ok_append b15_2_43 (ok_append b15_2_44 (ok_append b15_2_45 (ok_append b15_2_46 (ok_append b15_2_47 (ok_append b15_2_48 (ok_append b15_2_49 b15_2_50))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem leaf : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1.H3 :=
  c15_2

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1.H3 :=
  OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H3.leaf
