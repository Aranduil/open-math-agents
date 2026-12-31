import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1_H1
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
private def L17 : List (List ℕ) := [
[0x1ff03fe0ff87fc7fcffbffff000000000,0x407fff0000001fc1fc3f8fe7f7ffe00000,0x9f80c00003f81fc1fc3f8fe7f7ffe00000,0x8f80e00003f81fc1fc3f8fe7f7ffe00000,0xf8000f0003f81fc1fc3f8fe7f7ffe00000,0xf000007e01fbf03f001f87e3f3f7ff8000,0xf8000f803e000fc0fc1f87e3f3f7ff8000,0xc70041c040fc07fc007003e1f1f3effc00,0x98e04e01f80038007c0f83e1f1f3effc00,0xb0708700638303f03dc07000f0f1e7bfc0,0x9e0003c1cc0198007c0f83e1f1f3effc00,0xfc00003e00f807cf81f07c01f1f3effc00,0xc0f07801980003c0cd87e1ef0f01e7b300,0xe1c0300e303981df03e0070383871c1df8,0xb30080703e0231f3019c00e070771c1df8,0xc3001980c187c00300078600f0f1e7bfc0,0x3f00e600678003c0cc0781ef0f01e7b300,0x8f0021e1199b33003c19866cccc061b300,0x9e00430e33381e019c33b319860c0001f8,0xb0308106186023c3305f9f8b3f00018000,0x87c0106699e5cc230f80018030379e001e,0xbe00030e33381e019c33b319860c0001f8,0x9f004187998303030c19866cccc618331e,0xe0c00a60700243f7001801f0f001e7bfc0,0xe600200e443a462600302f1e0073039df8,0xe600200e413a1620e0c03b138074f381f8,0xe0c02260318203d03e981810fc01e7bfc0,0x92c0c20241710d90db6021130062b70609,0x9206c20245413c12a303203c0300a71b89,0x9203c20845413c12a301a09c0300e59ee0,0x92c0c20441e10f10f360203300c3b50485,0x92c0c21041b10d90576021130062b70609,0x9218c240422931931b0c243c00623061a9,0x9203c24042a136115301a41c0180f01cf8,0x92c0c24040a90790576024118063d36009,0x93c0900f21c4f0201e1c78038380e39df8,0xb070801e7c03e03e00380e00f0f1e7bfc0,0x1f808c0fcc0186001c038c06078f039df8,0x92c0c20441290f109760205300c79500cc,0x9211c240463131531b08a41c00631061a9,0x8c83a0e060670c020d80480b3f0181b31e,0xb80384e18061500e02c64600333e01b31e,0xb9808439801914098229c198063a66701e,0x98834861c18020c93380098b3f0181b31e,0xa03c9380819d80e7001e1f9f00c061801e,0xa60c90e08c6460e1c3063074330e060cde,0x90f04e011e040c102f981800b0c1662f06,0xa3309806986430f0c066198c3c3618331e,0x9c0c4381c60103088c98461c00c47830de,0xa3309806986033f0cc66198c3c36183300,0x903c4e01138403110f260608343f800cde,0x9c304381c4210c082c85c178430163ade0,0xb98084384c1918d84f083186060a06701e,0xa4c0800e91828c330003a61c0076141e38,0xa4c0800e91828c330003a61c0076940e38,0x80f84e01170406121f4c0c007870039df8,0x99c0c00e31c18e18e31c00e073f7ff8000,0xb8308606478133033e06606cccc0003fc0,0xf00c0e60461930e0cf80018c3c3618331e,0xf00c0e60461b3020cd8601ec3c36183300,0x3f007e01f8003c03c07801e0f0f1e7bfc0,0x9c284381c4410c081c83c0f88300e79fc0,0x860770c1c039800660cc3319860c039df8,0x860770c0f039860660cc3018060c039df8],
[0x8c38e1806038c1cc1d80600c0c071c1df8,0xc30c3860819f030c0061986c3c3618331e,0xc30c38618183c30c0c61986c0c0618331e,0x81879c00033a19f81cc00f07878f0001f8,0x81879c00033a19de1ccc0f07860c0001f8,0x9700c060461930e0cf80018c3c3618331e,0xa60c90e1301a6038c006301403ce060cde,0x8780c0c0c03c81c781f00ce18070ec61f8,0xa3309807078003f0cc66198cfcf0003300,0xc6601231003a26381c302309887c039df8,0xe6000330c03e01de03c00f07860c039df8,0x730007f0063b0e30e1e078007070001df8,0x4b60c03c240ec013820c00c158630f5409,0x4878c60c240e0613838000c51e030315a9,0xc98024c1203cb8246203dc118073039df8,0x700ce180019bc03c000781ef0f01e7b300,0x860f03e0d19c4cd330e6261c000061b300,0xa4c0801691828c330005a49c00b6122f06,0xa4c0801a91828c330006a45c00d6313285,0xa40c80469602b0303011b810c235f803c0,0xa40c80469602a4303011b210c235fe00c0,0xa4c0801691828c330005a61c00b6160f06,0xa4c0801691828c330005a61840b6160f06,0xa460810690c286318041a314483c0c50e6,0xa4c0801691828c330005a49c00b6160f06,0xa460810c90c2863180432234186c0c45a9,0xa40c8106930298303041bc18c13207cf00,0xa4608106906283314041a195083c0670de,0x9260c00a48c12494633000a98e00acd831,0xa4038130930291300c4c28903980eddc20,0x9260c00a48c12494633000a98c20acd831,0x9206c08249412c14c303090a8868231789,0x9203c08849412c14c303890a8838819ee0,0x9230c0844861231433180848cb0838168d,0xa4c08016918285330005a29c00b2941ee0,0x9230c0844861231433180848591858168d,0x9260c00a48512614633000c8ae00ac54a9,0x9230c08448612314331808489a1850b2c6,0x9230c0844861231433180828c91858168d,0x9260c00648c1261463300068ce00664d1e,0x9260c00a48512614673080c8ae00ac50a1,0x9260c00c48c12614633000a89e00c4d871,0x9230c08448612314171808485b0858b28d,0x9260c00c48c12614633000c91e00c554a9,0xa40c8106928294303041aa10c83387fc00,0x9260c00648c12514633000694e006c5c38,0x9260c00648c12514633000694c406c5c38,0x9260c00c48c12614633000a91e00c554a9,0x9260c00c48c12614633000a99c10c554a1,0x9260c00c48c12614473000c9ae20ac5429,0x9260c00c48c12614273000c9ae20a4d061,0x9260c00c48c12614672080c9ae20ac5421,0x9260c00c48c12454633000c9ae208c5429,0x9260c00c48c12614473000c91e00c554a9,0xa4c0801690a285330005a29c00b6141ee0,0xccc0007e01f8f1cf1d83e0e383871c0000,0x5230c98040328c330084261c0062b516a9,0x5230c98040328c330084261c0052b516a9,0x5230c98040328c33008426141062b516a9,0x5230c98040328c330084a61c0062b516a1,0x5230c980401a8c330086261c0032f41e18,0x5230c980401a8c330082261c0032f41e38,0x5230c980401a8c330086261c0030f41f18,0x5260cb00401a9836000a0f198608e01cf8],
[0x5260cb00401a983600080d98c60a604f1e,0x8c60870080f76009800ac30061e2af5409,0x5230c980401a8c330086261c0030e61f18,0x5260cb00401a983600080d98c308680f1e,0x5264cb0840c2983600018d78b60a0040e6,0x5260cb0040c2983600018978b24a0260e6,0x5260cb0040c2993610018978b60a0060e6,0x5260cb0040329876040c0f198608c019a9,0x5264cb0840c2983600018978b60a0060e6,0x5460d300101918e60d367181060a00431e,0xa460870080f2057181c0430061e2af5409,0x5430d18010194ce70d1e599000c618001e,0x5230c980401a8c33008626144030f41f18,0x5530d38010190ce30d1e599000c618001e,0x5460d300101918ce0d367181060a00431e,0x5230c98040528c730482265c208616030d,0x5530d38010190ccb0d1e599000c618001e,0x5230c98040328c320484261c0052d49a71,0x5230c980401a8d331084261c0032740e1e,0x5230c98040328c730484261c0062d41a29,0x5230c980401a89331084261c0032740f1e,0x5230c980403288730484261c0052d41a71,0x5660d700009918e60c363181c60a00401e,0x5430d60002192cee0c1e6183040998001e,0x5630d70002190ce60c1e3184c30818001e,0x5430d18018018ceb0c9e3980c03618001e,0x8d80840682a700ce002a4c01878a819cf8,0x2998ac304c3d81c7833030180000039df8,0x52608b0240329876040c0f198608c019a9,0xc4c0360101e6c01300198783c3c679801e,0xc13070030461809a3226260704ce01168d,0xc444330100dce0118103c06181b2eddc20,0xb180900783010608622a7000778a819cf8,0xb18090318301019806333301e668ac4409,0x5230c980404a8cb3088226184096160713,0x5230c980404a0cb3088226186096160713,0x5230c980404a0cb3088226186096360313,0x5230c980404a8cb3088226184096360313,0xc4603301108e6011810c430061e2af5409,0xc4033301122660100d304881878a819cf8,0xc4c03601019ec01300198663c3c79e001e,0xc40c30611a060c1131c0700033c9980cde,0xb0608407e00046026131d8918e006c50e6,0xb0608431e0004182153c5c106c130315a9,0x5460d300003919e61d307000728a0441f8,0xb0608419e00040c241365c110e0181c0de,0xb0608431e0004182153c58306e030315a9,0xc444330100de41118101836781b2e19c20,0xb0608431e00041821528dc106e030315a9,0xb0608431e00040c21d2a5c103c43019cf8,0xb00384c1e00046025023d071483c0c50f8,0xb0608407e00046025023dc114e006c50f8,0xb00c8407e00054038107d39608c067f0c0,0xb0608431e0004142193c58306e030315a9,0xb00384c1e0004502613190f1483c0c50f8,0xc4283181103c7010c087c0f88300e79fc0,0xc00730c1340618121f800306787c0c61f8,0xb060843063034162190c13086f802315a9,0xc01c3301101e44103101c266063a66701e,0xc01c3301111e60093211c398023269f01e,0xb0608430630341a2150c50306e030315a9,0xb0c08460660343203d184070cc31863fc0,0xbc008430630059870483303e0180cc45a9,0xbc00840663005507808c309c4033019cf8],
[0xc0383301103e48096203c7180074f381f8,0xbc0081307800d188942304a98314dc01a9,0xbc0081307800d188942284c98314dc01a9,0xbc0081067800d608d02a070832769180f8,0xd01847014031183181c040c18668ac45a9,0xd0184701403118318180c0c18668ac45a9,0xbc00813078005148982304a91384dc01a9,0xd00c458148010c34c1604070c03679b31e,0xd00344194281603441064c0130f3e7fc00,0xd00c458148190c3401604070c30679b31e,0xd01847014031182982c043006668ac45a9,0xd18040e1426180f80cd8361700c981b31e,0xd0c040594119c43c4066046ccac07800de,0xb0c0921817814cd8c31819903c0061b31e,0x8f80800e8f01e1f860038c060183039df8,0x87c090068783f01c301e00630301860cde,0x4b06c1e0a045c0201a6006051a80a71789,0x4b03c1b0a105c0001e62030d4a4071e0f8,0x4bc0c078a015c023021801a3c2a1a584c4,0x4bc0c078a015c023021801a3c0b1b504c4,0x4bc0c078a015c023021801a0d2a78584c4,0x4b0cc186a105c000720998093b019e0c1e,0x4bc0c01ea105c02342060061c301f1b0c0,0x4bc0c03ca105c023060c00c15253d36009,0x4b18c18ca10dc0206203180c5a131c19a9,0x4b0cc186a185c020320998093b019e0c1e,0x4bc0c036a105c0031203830173437c0c20,0x4bc0c078a015c00306188183523795008c,0x4bc0c036a104c123020c00e1b232f3e020,0x4bc0c078a01dc02302180183c0f7878cc0,0x4bc0c03ca10dc023020c00c1e252b36009,0x4bc0c03ca10dc023020c00c15263d2e009,0x4bc0c03ca10dc023020c00c15262b36009,0x4bc0c03ca10dc023020c00c15253d36009,0x4bc0c078a01dc02302180183c2b79580c6,0x4bc0c036a125c02302038301b342fc0c20,0x49e0c03cb00d6021820c00d98060af5409,0x4bc0c078a01dc02302180180f0f79e0cc0,0x4b0cc126a105c0007209980c3b019e0c1e,0x49b0c01eb2056020c2260078c03801bfc0,0x4bc0c036a125c0230203830173437c0c20,0x4bc0c078a01dc0230218018192a7858486,0x4bc0c078a01dc0230218018152a2b5048c,0x4b03c1a8a105c0001e62030d8a4071e0f8,0x4bc0c03c210dc023060c00c15263d36009,0x4b60c03c840dc021820c10c158630f5409,0x4bc0c078801dc023021801a3c0b3b50484,0x486cc6060485182073801066ce0181c0de,0x4863c630042518201f8013047e006c50f8,0x498cc0a6b005600072098c18360a06701e,0x4bc0c078801dc023021801a1d2a3b50484,0x4bc0c078801dc023021801a1d0b7950484,0x4bc0c02ea105c00312038301b3437c0c20,0x4bc0c06c004dc023061801c152e6d70601,0x4bc0c052a015c02302180183c2b79580c6,0x4b44c036a104c123020c00e1b232f1e020,0x4b10c01ea104c42302060260f233f9b000,0x4b0cc0c6a405c420327000663e0266431e,0x4bc0c062a015c00306188183c2a795008e,0x4bc0c06aa015c00306188183c23795008c,0x4b0cc0c6a485c420327000663e0066431e,0x43c1807aa015c06302188183c2a7950085,0x43c18072a015c06302188183c2a7950086,0x49e0c8269044e0211209f006013389f01e],
[0x4b40c01ea405d020c2460060f8c8783fc0,0x49e0c838901ce021820e700601c26e4c1e,0x48f0ca18901cb020c28658030f0061b31e,0x49e0c82c104ce021860b700600530b6071,0x49e0c8289044e0218209f006013389f01e,0x487cc28694048c213281ce00c3ce60001e,0x498cc8869104e02032387001c43e060cde,0x4983c8b09104e0200e127000714c03e0f8,0x1798903f330466019ff000e07070ec6000,0x49e0c82c9044e021060b61060051cb3641,0x49b0c898901ce020c221f00304c878331e,0x4983c8b09124e0200e127000314c03e0f8,0x4983c8b01124e0208e0a7000314c03e0f8,0x133c911f2384c3220e386188343e060cc0,0x17e0930f30c478201f0c00e071830ffc00,0x9078130ebf03f8201c0c03e1f183039c00,0x87c0007ef1c78e071ce380e073871c0000,0x80f8860fe00031c31d9c670c0c00001df8,0x5103c1e070074008c007867c00c1e7b300,0x50c3c6186107080c306181ec3a319643c0,0x500fc6606407200cc0078660f83999b300,0x503cc780401e00cf02181983c3c679801e,0xc106700330402c1aa23820a46708c41b89,0x500fc6c06487200540078c61f831867000,0x50ccc660601f00ccc066078cc8f6198000,0x50f0c618601f00cc3078078f0a318780c0,0x50f0c60c604f024c187806c71a80a70201,0x50f0c6066067030c0c78066b4ac0678200,0x503cc780601f00cf001e1983c0f6180cc0,0x50f0c6086047020c0c78066f0a80659306,0x500fc1e068078004c00786733c01e7b300,0x560cc1e0481e00c4c3061e130c01860cde,0x5063c6186487240c303181e5393c067000,0x5246c930490e485261236429846c2c19a9,0x5078cf00403e01de003c0f07867ce001f8,0x518ccc60421e10d8c0c63194c30e000cde,0x518ccc6042061018c0c63194c30e018cde,0x51e0cc18409e04d830f03c1500c381cc1e,0x503ccd80481e40db001e0790c30679801e,0xc106700313010603e33010c98f802315a9,0xc1607021106100c23f061c0838f207cf00,0x5043c6606407300cc0078660fc31863300,0x503cc780601f00cf001e6600c0c679801e,0xc4c0700908188c08ac99a67c0086958226,0xc40340e14c0403300d187004c33e01b31e,0xc04370411c01030273c00262c13c0e4c1e,0xc04370411c01061663c0046384447c10e6,0xc103710113010611533030098540e19cf8,0xc04670411c01061247c004c38454dc05a9,0xc05870411c0100c21fc0068275471180f8,0xc04670411c01045663c004c38464b881a9,0xc10371011301071173303008c5c261cc1e,0xc04370411c01071273c00862c13c0e4c1e,0xc04670411c09060647c008a3846c0c19a9,0xc106710313010611e33030098510c315a9,0xc04370411c010516638204638434fa00f8,0xc11441c1401d802450702f1c4033019cf8,0xd0304e01260203330198018cc8b611b2c6,0xd0304e01260203310598018458a631328d,0xd0304e01260203320511018cc8b611b2c6,0xd0304e01260201710598018cc8a631328d,0xc1147101101918011f01b08e06330c50f8,0xc143710111810301f318380cc3c0600cde,0xd01848c1380200fc006210e54e03019cf8],
[0xd0304e01260201b2051401cc68d6149b41,0xd06048073802053810419306387c0c50f8,0xd00348c138020538107013063c406c50f8,0xd00348193802143440461c01f8c267fc00,0xd0064e01260204722183060f0a80a71789,0xd01848c1380a01bc006090c78e030315a9,0xd0304e0126020172051401cc68e6149b81,0xd0304e0126020172051401cc68e6149b41,0xd0304e0126020172051401cc68d6149b81,0xd0304e01260a01b3011481cc68d6141b41,0xd0304e01260a01b3010481cc68d6141781,0xd0600839380204fc00461065c9cc01cc1e,0xd0304e01260201720d98018cc8a611b28c,0xd0304e01260201720d98018cc83611b28c,0xd00c08e1380210f500581067cb09800cde,0xd0304e09260200f30114016c38b0861fc0,0xd00c48e13a0200fc00781063cb01860cde,0xd0304e09260200f30106016c38b0941fc0,0xd0300e03260203720998018cc8a431b2c4,0xd01c48c1380200fc00681265ce0181cc1e,0xd30048612062303131981060fc0181bfc0,0xd0300e09260201f30114016c38b2941ee0,0xd04348612062a0323019e0043b3818331e,0xd0c0480d38020a382063060458e2341789,0x904c48613a0200fc00581063cb09980cde,0xd30048c12062243241b00060f83187f0c0,0xd0c0480d380202782463060c68d6141781,0xd0c04819380208f80c66060cc8f611b3c0,0xd0c04807380203383061860c30f2941ec0,0xd0c0480d380202702463060c58e6141781,0xd0c04807380203303061860478b2941ec0,0xc0314e0126020173051401cc68e6141b89,0xd0604c072c0205341031831e0030ec50f8,0xd0c0480f38020a382003860c30f6960ec0,0xd30040e1206220f030381864fc31803fc0,0xd00349193802143440460c01f8c267fc00,0xd00c4ce12c0200f5001e0078c30e060cde,0xd1804461206210f10118407800f8663fc0,0xd00c44612c0210f501184064c3cf800cde,0xc0434c61206250313019b004f33e603300,0xa4c0820651828c330c8442903c4614121e,0xa4c0820651828c330c8646103c0294121e,0xa4c0820c51828c331884c2306c02341631,0xd00c0781218240f401604060c30679b31e,0xd30048e1226220f131981064f839803fc0,0xa430838050628333c081407c0310a1b28c,0xd01c49c1380200fc00680265ce0181cc1e,0xa4038218560294303c905410c13271b300,0xa4038230560291306c9044918072f1e020,0xd3404861206220f031a01060f839983fc0,0xa430838050628333c081c07c0300a5168c,0x904c49613a0200fc00580063cb09980cde,0xd3100919201a38300d860c063e0266431e,0xd00c4c613c0210f501180064c3cf800cde,0xd00c4d81318240f401600070c30679b31e,0x9403c0305300f80f82c18f01b182819026,0x9460c00c5088e60e62f003c66060ac4409,0x410facc144001b223081a388fe0201c0c0,0x48cca6612010f0233198078050a231048d,0x48cca6612010f023319807a0d0b6318084,0x481ea7812100c620795018c052623c0409,0x48cca6612010f002351887a0c0b6118084,0x9130c0065860b30b327821e33c0061b300,0x28c328663999cc2f001e1980c0c618001e],
[0x4836a7812040c180d5449e230290c70201,0x4b18a0cd24001e0a607360c41e002005a9,0x9130c0064860730b327821f3300061b300,0x48cca6612018f02331980780c0b2310486,0x5330d980007ccc330019866c3c31863300,0x4836a7812048c1a095441e030290c70241,0x48c6a63121000782991c780052623c0409,0x4836a7812048c180d5449e030290c70201,0x48cca6612018f0233198078050a231048c,0x4b06a1b12108c608985c18cc0a101081a9,0x4b0ca1e12018cc083c59998c083001b300,0x518ccc6042185311c3c00184c30e000cde,0x48c6a63121080782991c780052623c0009,0x4e0ca36102198c1130b83014003860331e,0x4027a7812040c0e0cd461e0302c0678300,0x4035a7812040c1a0d9449e230290c70201,0x4a83a1792200cc2c0c1e11e4c8c8180cc0,0x4bd0803f2100c70ac0179a603231960000,0x4d0ca3e10019b038307806130031860cde,0xc0030781e000330331986600c0c6180cde,0x4053a639210007c28d1e78003233960000,0x80f0980290673000c506215c031185328d,0x80f0980290673000c506215c0311a53285,0x80c39808918700c3111425103c46141ee0,0x80f0980290673000c505219c031185328d,0x80f0980290673000c505219c0311a53285,0x13335986781ccc330018060c0c0186331e,0x80c39808914730001d18251c0076141ee0,0x80c39808914730001d18251c0076940ee0,0x488da6432010f02331980780c0a61180c4,0x4889a6432010f02331980780c0a61180c6,0x4885a6432010f02331980780c0a61180cc,0x488da4632010f023319807a0c0b6118084,0x80c39810918730002d18249c00b6160f06,0x800f9900930703020d302a10c83a07cf00,0x8078990090371802610320b4198c0315a9,0x8063990090c700c3810a22903e00ec50f8,0x5a30898d0846019300e061045302341789,0x80c69810918730003908a23c00e6141789,0x5a30898d0846019300a0e1045306341b89,0x5a308987084600d310e2610c3306140ee6,0x83c098028167c00304160342a1c54e404d,0x83c098028167c00304150382c1a54e404d,0x83c098028167c00304150382d1a54e4045,0x8063990890c718020d0c2316083c0c50e6,0x5a30898d084601930280c5106c02341789,0x5ac0883d090606101a8094138062bf0409,0x5a0c89e108163010c280c19c0300a5168d,0x5a0688f10c061802628090de01802315a9,0x8047990090a718020d0c2296083c0c50f8,0x5a0c89e1001e3010c281403c031185328e,0x5a0c89e1001e3010c28140bc0310a5328c,0x83c098028157c00304160342c1c58d404d,0x83c098028157c00304160342d1c58d4045,0x74309780007a30e03e18618333379e0000,0x5a0c89e1001e3000c68140bc031185328c,0x83c098108137c003201302c2e154aac209,0x5a0c8a61001e3014c281c18c3c01863fc0,0x5a0c8b81001e7010c201c19c3301863fc0,0x4683b261024780020c23a287043a801e38,0x468cb2610217800214262607145c40328d,0x4a0989e108163010c681419c031185b286,0x5a09894308163010c281419c030185b2c6,0x5a09896308163010c281419c031185b286],
[0x520d89c308163010c281c19c03018532c4,0x520989c308163010c281c19c03018532c6,0x520d898308163010c281c19c03018536c4,0x520d894308163010c281c19c030185b2c4,0x520d892308163010c281c19c030185b684,0x500d89c308163010c281c19c13018532c4,0x500d89a308163010c281c19c1301853684,0x4605b261024780021822a607046d201a71,0x4686b261024f800218232606846e001671,0x468cb261021f80023026244704cc4026c6,0x4485b2610247800218232606945e001a71,0x4485b261024780021822a606946e001a71,0x4686b2610247800214272507145d001b89,0x4487a249024780020c23a606c43e000f18,0x468cb261001f80021426244704ce01968c,0x468cb260001f80423026244704ca212686,0x468cb260001f804230262447045e01168c,0x420db261021780023026a46704cc6032c4,0x4686b261024f800218272507046d001741,0x4686b261024f80021826a507046d001781,0x4d30e58000784cc0fd6199e3ccc6180000,0x9f004078e78430c0300781ef0f01860cc0,0x46839069024780021c25a507447d000ee0,0x4233d98088644c080d19a67c0001e7b300,0x4687a249024780020c27a507043d000fc0,0x4607a269024780020c27a507043d800ec0,0x4607a249024780020c27a507043d800fc0,0x860c3007c06180c540702a0e08c067f0c0,0x46879049024780021c25a507047d000fc0,0x5603c198480780070019879300c679801e,0x4433919918003c0fc318380030c061b31e,0x74609318109a60ce0f083186060a06701e,0x8660300dc3018184604c22291e00cc45a9,0x5660c318408704063031b071360a06701e,0x8330980482670c0c08460988545e01168d,0x40cc92e1001f80033007ae0730f6603300,0x831898408237060c804308a8645a3061a9,0x464cb0e1001f90023007a60334fe603300,0x83189840822f060c804308c8645a3061a9,0x8303984082a700cc804a0b094588701cf8,0x83189840822f044c804308c8645b1061a9,0x83189840822f044c804308c8546b1061a9,0x8cc0e04060c085447902a0dc0213dc1809,0x8cc0e00461808944f102a19c00379500cc,0x8c03e04060c09507612238103240f00cf8,0x1e38cf8001f80fc71ce380e073871c0000,0x8c30e0047800e30930460981170c40968d,0x8c30e0047800e30930460981162e00968d,0x8c30e0047800e30930428983070c40968d,0x8c30e0047800e30930428983062e00968d,0x8c30e0047800e309304608a2270a21168d,0x8c30e0047800e309304608a2251e01168d,0x8c06e0107800ec0984580e006458a41a71,0x8c30e0107800e189144308a3070c241a71,0x8c30e0047800e30930428982251e01168d,0x8c30e0107800e189144308a3061e041a71,0x8c30e0047800e309304508a3051e01168d,0x8c30e0047800e309304508a1170e01168d,0x8c30e0047800e309304509a1170a213685,0x8c30e0047800e30924450983061c2132c6,0x8c30e0107800e189144288c3061e041a71,0x8c03e01078006509c04a0e007438641e38,0x8c30e0047800e301344609a2370c2132c4,0x8c30e01078006149184288c3170e049a31],
[0x8c30e0047800a149304608a2271e01328d,0x8c30e0047808e30930450983070c2130ce,0x8c30e0107808e189144308c3070c241a71,0x8c30e0107808e189144308c3070a241631,0x8c30e0047800a14930428982271e01328d,0x8c30e0047800614930428982370e01b28c,0x8c038218960703040d183810f302760f00,0x8c06e0127800ec09c0488e006458c41631,0x8c30e0127800e189184308a1170e041631,0x8c30e0187800e0c90c4188e1470a841e18,0x8c30e0127800e189184288c3051e041631,0x8c30e0047808e30924460982270c2132c6,0x8c05e0107800ec0984580e006458c41a71,0x8c21e0047800e30924450983061e0132c6,0x8431e0047800e30924458983071e013286,0x8434e010780061c90c438863470e060e18,0x8c31e0107800a149144308c3071e041a31,0x8c31e0047800624930450983170e01b286,0x83c0b800017bc30c301186023305fe00c0,0x79800fef3019e007c0f80e0767ce00000,0x80f08e00c064f010c398180050a0a5168d,0x8f00a06006630f3030419808fcc6018cc0,0x8330b8000663c30c304198083c0601bfc0,0x902cc0064c81a41642160072c0358fcc00,0x8c30a380107b33303101a07c030061bfc0,0x80f08e00c064f010c3111820c0b18526c6,0x801b8e00c604c0d0638c04e44242f1e020,0x80f08e00c04cf010c3111820c0b18532c6,0x83188806c604c0d0e20de08c0a037a0c26,0x83038830c604c6108e0de08c0a0291e026,0x83188806c604c0d0e20de08c0a029c0c26,0xb3008058381a30f08d861a0d0a019640de,0xb130858021e203f8307820703c01e78cc0,0x83188806862481d0e20be00c0a437c0c20,0x83c08806816441d30247e0034286160ec0,0x80c68e00814cc15303c081c30286149b81,0x83038838c60487108e07e00c0b01f1b0c0,0xb00c81e03860b03d005e10630b00018cde,0x83c0883081348e13025c60005260b305a9,0xb00c81e03860b0dd007e10630b00000cde,0xb05081183b00a0fc00761260c8c001cf1e,0xb01481c038c0a0fc007c10e44e00019cf8,0xc04333003c61531832260607030e000cde,0x82d08818811c8b1342566000333071831e,0xb01890421e03c028846314a062631c01a9,0x90430f00f01d10c630a60184c30e003fc0,0x801ec0426600f18a9982c4c183823c0009,0xbc0080701e0030c28d8c468032729a00f8,0xe0c030063061431b328600703c06183fc0,0xb0608b00036203f070f04066c0f381c0c0,0xb30088301e0029b3011c04c052623c05a9,0x830c89c0809cb810322e6001383381cc1e,0xbc0080461e203502e183c4e183807180f8,0xf80000e60c605318c23801e4f33e603300,0xb18088600a6203f130d84078c03801bfc0,0xc0f01e6079bc0fc0c781e0cccc0003300,0xb030898009e203f430784073c031e78cc0,0xb0c08e0006c00fb0615084c1e350d28009,0x824c8960c01cac11321e60003c31980cde,0xb0118e0006c029b3011c04cc6a501081a9,0xe60000e68c661318c0c1b074330e00331e,0xe6000398819e4c1b000781f0c03679b300,0xe600003e8f06441830318c6530f3e67000,0xbc0080781e0030c2cc8e458132319e001e],
[0xf8000d8009e04cdc328186033c079e001e,0xbc0080781e0014c28c8e4581323396001e,0xe0c00e18219e0c1f020780033331e7b300,0xe0300398281f8007c087999cc00061bfc0,0xe60000e68a661318c0c1b074330e00331e,0xb1809c020cc01560e0230bc7846c201809,0xb0308380618381a41460303f0080c49a71,0x98c0cc0009e04cdc328186033c079e001e,0xb04c8260606380e40c582813c809980cde,0xb00382386019a42540462190f80c07fc00,0xb030838061a380ec1060310a8030658ee6,0x9e00c0600e6070c730e1a793300618001e,0xb03083806183832c0840b04a10d185b2c4,0x798ccc000f807d9e33c00e0767ce00000,0xb03083806183832c0c60306f00c181968c,0xb03083806183832c0c60206f00c0a5168c,0xbc008380606087043d18207c0301f1b0c0,0x8f80c030433c01e7800c0ce671f3ec6000,0x89c0c018099c80e4c107a1fc000679b300,0x1e18033f00f9e0061cc38ce6760c0c6000,0x81f0780186608cccc107e18c003061b300,0xb03083806181036c0860b04e10d18532c4,0xbc00838061808a84f106213c00278584c6,0xb0308380618b832c0c60304f00c025328e,0xb00382386019342c40462188fe0007fc00,0xb0308380618b806c0c60304f00c185328e,0xbc00820e6600a907510c2310320071e0f8,0xb801838061808a84f10621b810279580c4,0xbc0082c06060a3043d482276080067cf00,0xb01882c064c3a02e003028854030e19cf8,0xb804838060c086c46d11a0f44202f1e020,0xb8108380606083c43d11a2750203f1f000,0xb06082186703a02e000e2185c13261cc1e,0xac04838060c086c45d11a0744202f1e020,0xa8108380606083c47d11a27d0201f1f000,0xe0701c188c1e6018c021b07430c9803fc0,0xb01c82c06463a02e00302c05c13261cc1e,0xb01c82c06463a02e00302a05c03261cc1e,0xb014838061c380ec8060288d8030f01cf8,0xb01c8380616380ec80602a05c032704c1e,0xe0700718e01c80c531c676040038603fc0,0x8f006067f800330330619863c3c618001e,0x84707007f0001c0630a63074330e00331e,0xf810041e2f01e0118f01818600f2664300,0xbc00838061808f0cc006e04c10d7950485,0xbc00838061808d8cc103612c0064b48271,0xbc0083806180074cc106604c10d7950485,0xf840071821998c103f0630043338783300,0x84707006f1806c0630a63074300800331e,0x841c7006f0601b0780a80c6530f3e04000,0xbc00838261800f4cc106604c10c7950085,0xf80401c638c126046c4d88ee3e008c5020,0xbc01838061808d8cc103610c0064b48271,0xb404838061808cccc103e10c0076760318,0xbc01838061808f0cc106604c00c2b5048d,0xbc01838061888d8cc103610c0066b48231,0xb401838061808f0cc106e04c00d7950485,0xbc0482066600bc0f011861003300660f1e,0xbc0080e07800614930460943162e00b28d,0xbc0080e07800614930460943170c40b28d,0xe81001d8381920c47c478b8ece0201cc00,0xbc0080e07808c24930460943062c6032c6,0xbc0180e07800e3093046094304386036c4,0xbc0080e27800e14930460943062e00328d],
[0xac0180e07808e30934460943062c6032c4,0xb40180e07800e30930468943051c403685,0xb40180e07800e30930468943170c40b285,0xb40180e07800e30930468943162e00b285,0xac0180e07800e30934460943051c403685,0xbc0080e07800e189184289c2851d001789,0xbc0080b07800e18918430ca2158c2061a9,0xbc008380606083cc7111e60c0031f830c0,0xbc008380606083cc7111e60c003391b0c0,0xbc0080e07800624930460942370c40b2c6,0xbc0080e27800e149184309c2870d001b89,0xbc00838061800accc106604810c79580c6,0xbc0080e07808e30914450983062e20328d,0xbc00838060e083cc7111e40c0031f830c0,0xbc0080e27800e14930450983062e00328d,0xbc0080867820ec0950540e00b438e41ee0,0xbc0080b07800e189145088c3851b1019a9,0xb40480e07800e0c90c438962854d001ee0,0xb40180e07800e30930468942370c40b2c4,0xbc0480e07800e0c90c418960c689801fc0,0xb40480e07800e0c90c438962c68d020fc0,0xb40480e07800e0c90c438962c6cd000fc0,0xa40480e07800e0c91c438962868d001fc0,0xb80180e07800e309304509a1162e003685,0xb801808c7800ec09c0540e20e458c41b89,0xbc0081a0606007cc3111e40d0131f1f000,0xbc0080e07800e30924458982263e0032c6,0xbc0080e07800e30924458982261e0132c6,0xbc0080e07800614930418982370e01b28c,0xbc0080e07808e30924450982270c2132c6,0xbc0080e07808c14930450982270e21328d,0xbc0180e07800e30930450980343e0036c4,0xb80180e07800e309304509a0362e0036c4,0xb06087006303072870c0700601c26e4c1e,0xbc0080e27800e04930418982270e01328e,0xc2601b0180c37829800c43180070e39df8,0xbc0080e27800614930418982370e01328c,0xbc0000e27808e14930450982270e01328d,0xbc0180e07800e30930450982251e01168d,0xbc0180e07800e30930450982251a213685,0xb80180e07800e309304509a2251e013685,0xbc00821c6600aa0f0118e1006310a69b81,0xb80180e07800e309304509a2370c2132c4,0xb80180e07800e309304509a0370a213684,0xb80180e07800e309304509a2361e0132c4,0xb80180e07800e309304509a0351e013684,0xac0180e07800e30934450982251e013685,0xac0180e07800e30934450982271e213285,0xa80180e07800e309344509a2261e0132c4,0xbc0180e07800e30928450983063e0032c6,0xb40180e07800e30928458983063e0032c6,0xb40180e07800e30928458983162e00b286,0xb80480e07800e0c90c4588e2868a801ee0,0xb801821c6600aa0f011861206300c71741,0xb801821c6600aa0f011861206300c69b41,0xb801821c6600aa0f011861206300c69781,0x90e0c00e38c126046c4d88ee3e008c5020,0x9700c098059920c23e478e0b3738003300,0x9700c098059920c23e478e0b3f0001b300,0x94c0c218119980c83f07a6100c0679b300,0xac0480e07800e0c91c45896286cc800fc0,0x9700c098059920c13e478e0b3738003300,0xcf006019818020c300599e08fcc001b300,0xf0c7e00607833c33c6018033336183300],
[0x9438c180113909c31e63e00d8b801001f8,0xbc0080e07800628930428982370e01b28c,0xbc0080e0780060c930428982370e01b28c,0x9e18c30000f807c61cc38ce6760c0c6000,0xbc02838261800f4cc106600c10c7950085,0xb80180e078006289304609a2370c2132c4,0xb80480e0780042c90c4189e2c70d800fc0,0xb80180e078006289304609a2361e0132c4,0xb40180e07800628930468982361e0132c4,0xb00c838061808cccc105e18c0036958206,0xb009838061808d8cc107612c0062b70601,0xb821838060c0878c6103642c0062bc1809,0xb8308380606083cc3101e60c0032760f00,0xb803838061808f0cc106606c00c4b500cc,0x8330b8001863cc03c066106c083001b31e,0xb803838061808f0cc106606c00c2b5048c,0x83c0b8000782e04c301e056302218580c6,0x83c1b8000783f00c301e056302218500c6,0x8381b8000783f00c301e056302218580c6,0x8314b800183bc6036061948c0a00120cf8,0xbc00808c78006a0944540e00e458c41789,0x8330b80018628cc3c06611ec083001b300,0x8306b8001e028340d87815230290c70241,0xbc00808678204b0990540e00b438e40fc0,0x860ca0e030198f263301b014030e060cde,0x8d80a0606262dc0e0c01c060c0c981bfc0,0xbc00808e78004b09c0540e80f438e40ec0,0xbc00808e78004b0990540e00b438e40fc0,0xb801808c78006a09c0540e20e458c41b89,0xb801808c78006a09c0540e20d468a41b81,0xb801808c78006a09c0540e20d458c41b81,0x807cac0002798f26c027b07430c9800cc0,0xb401808c78006a09c0548e00e458c41b41,0x84f0a60021e0fc230e1e6000f0f1860cc0,0x81f0ac0009e17c230c9e01f0f001860cc0,0xb401808c78006a09c0548e00d458c41b81,0x81f0ac0009e17c270c1e01f0f001860cc0,0xb0608700630307284cc0700601c26e4c1e,0xb00c88e1841ac01c02580187cb09818cde,0xb0288700618301e81ca0680280f8f41fc0,0x8e01a01c1e03c1b0c06011030290c69b41,0x8e01a01c1e03c1b0c06011030290a71b41,0x8e01a01c1e03c1b0c46011030290c69b81,0x820fb8001e03c0c0cc32150302c0e58300,0xa3033060de0133003e060663c3c6798000,0x8a30a38060617c08cc81c070c001e7b300,0xa221883180323012861c600c6a631881a9,0xbc00809c78004a49c0580e00d469a01b41,0xa2218831860201909a1c600c6a531881a9,0xa221883186020190961c600c6a631881a9,0xa2248831860200d09e1c600c3a329a00f8,0xbc0080f07800498918428cc3151f0001a9,0xa03c8e01860200d0ce1801853a3396001e,0xbc00809e7800e309a0540e003438601fc0,0xb0508418670340ee000e438606c261cc1e,0xb81080d8780048c90c418e62c4cd80031e,0xe0301086281c23140f06161b04c878331e,0xb80880e07800e189184309c1168a201789,0x120f141f099a8330c0e0780300c679b300,0xb80380e07800e309304609630518603684,0xb80380e07800e309304609611708603684,0xb80280e27800e24930460963062e003286,0xb80380e07800e30930460961162a203684,0xb40280e27800e24930458983062e003286],
[0xb40280e27800a24930458983063e003286,0xb40380e07800e30930458981143e003684,0xb80880e27800a149144309c3069d001b81,0xa80380e07800e309344609a2270c2132c4,0xa80380e07800e309344609a2270a213684,0xb80880e27800e149184309a2870d001b81,0xb40880e07800e189184708a2870a241789,0xb40880e07800e189184708a2851e041789,0xb80c80e07800e0c90c4189e14689801ec0,0xb40880e07800e189184708a2868a201789,0xb00c80e07800e0c90c438961468d021ec0,0x10c7078f07c0c1cce1fc7f000000001df8,0xb80c80e07800e0c90c4189e2854d001ec0,0xe0c01218306408d4321198123c0469c31e,0xe0301218306420d43241861833081e0cde,0xe0c01260318402d4c20598107c0163ade0,0xb02480b07800e0c90c538c63478b0200f8,0xa40c80e07800e0c91c458862864c840fc0,0xb40880e27800a149144708c2869e001b81,0xa40c80e07800e0c91c458862854a841ec0,0xe060123034c421d462438c107e00039df8,0xa40c80e07800e0c91c45886286cc800fc0,0x740391981182332b0201c610cc36180cde,0x458390d9108103c87ec1c20606cb81cc00,0x7103847846008f02f099966c3cc018001e,0x4383907922002cd2ce41e003c70806001e,0x4607f0c00cc181de03c003018070effc00,0x4307d8308700c1cc61b05c000803039df8,0x7160841e448083c270b61d8e083001c0c0,0x40c796612040c1dc1e07980c0886141fc0,0x423391992800b0db0e818610cc0618331e,0x423391992800b0d70f01861000c618331e,0x4c83c660826210fc00180e08343980331e,0x40ccc660e00023cc30599e083c0001b300,0x4c07e58009c30624615064007c00f381f8,0x4133c398e0008cc4f161b870c00618001e,0x4cc0e41809831c24c10621983407818cde,0xe0302e00461d3020cf80018c3c3618331e,0x5033cd8008660c1430e1867330079e001e,0x50c3c61821863010c381818f0f01860cde,0x5603c360026780053039b617003860331e,0x5603c0784a07100630198787c33e60001e,0x5618c0c648270107800d8c6471b2ec5020,0x5603c19848074000f061999cc306180cde,0x50c3c61860070000f1819e0f0f01860cde,0x41c3ca1841863004f2819e1f0001860cde,0x48c3a6312102c0d28e1c600c4a031c10e6,0xb0098700630305a85804f0060151caba01,0x44c38e18418330f0f180000f0f01860cde,0x48cca661201ac3123e19e00c083619b300,0x48cca660201bc3033c19980c3c36183300,0x483385182202d0d2ce4660030b0818331e,0x48d0a6192102c0d28e16600d0a019640de,0x48d0a6192102c0d28e16600d0b019600de,0x63c02e06407d00e333800600c0c679b300,0x44c0ae61001ac3033e19818c3c36183300,0x3318e60061c109f08183980c0a00f381f8,0x67803c3040fe06061c3000e0778f039c00,0x30f0c4600e6140cc33981980300061b31e,0x30f0e060266180e43301a610cc0061b31e,0x3780e30033c007e1800f80e0778f039c00,0x26c3c206a60203283e60261300c1863fc0,0xa4308380906202f044e04198330185b684,0xa4308380906202f08ce041941301a532c4],
[0xa4c0820691428c330085c5104c06940ee6,0xa4c0820c91420c73008745105c06341b89,0x920cc102491158158706904e08c2054345,0x9206c1104b015815a307102e1852034389,0x9203c11043215815a305908e487201c2e0,0x9260c10448c14614533010498e00a594e4,0x9260c10448494614533010498e0084d873,0x9260c10440c94614533010499e108c5833,0x920cc104490954148706105900ac06f0c4,0x9260c10240d1451463301058442304d863,0x9260c102485145146330105862130cd0a3,0x9260c102485145146730905866030c50a3,0x9260c102485145142b30103842130cd0a5,0x9206c1024941541543031119805c075849,0x9260c10448c145146330105844132554a5,0x9260c10448c145146330105840332dd424,0x9260c10448c145146330007840332dd424,0x920cc1044b0154154306105910ac02f08d,0x920cc1044b0154154306103910ac02f08d,0x920cc1044b0154114b06103900ac02f04d,0x9260c10448c145142730105852230d5065,0x9260c10448c145146b31103840130cd425,0x9260c10448c1415427109058460305d0e4,0x920dc1044b0954114b06103900ac067045,0x920cc1044b0114514706105900bc066486,0x920cc1044b0144544704905900cc05f086,0x920cc1024b0154154306105910ac02f08d,0x920bc1084b41541543019119004c01ce26,0x9260c10240e1429417301218250182f08d,0x920cc1024a81489187061219005c05708d,0x9260c10440e1431433301218211125e486,0x9260c10240e1429417309218250186708d,0x9260c10440e143102f3012182511266486,0x9260c11040b141943b3412381500c2da09,0x9260c10440c9431433301218211125f086,0x920cc1044a81581583060239003c25708e,0x920cc1044a8148558306121900ac01f0ce,0x9203c1104a81491493019219408c03ce38,0x9203c1104a81491493039219008c03cf18,0x9260c10440c943102f3012182511267086,0x9206c11042895815830312190098235631,0x9260c10240e1431417301218250185548d,0x9206c1124a81581487031219008c02da71,0x9221c10440e1431433301218250125f0c6,0x920cc0064a8158148706121910ac42f08c,0x9061c10440c942542b3012183501867086,0x9205c1104a81485583031219006c04da71,0x9221c10440c9425433301218250185f086,0x9205c1104a81485583031219008c02da71,0x920cc1044a8158148b060239001c25708e,0x9061c10440a9415433301218350185708c,0x9260c108484946142730109856024c5871,0x920cc1044a8150540e06921910cc057484,0x9260c10848c1461463300078403325d4a4,0x9260c10848c1425427301058422305d0e6,0x9209c1044a8148548b06121900cc05f0c6,0x9260c10848494614273000d852234d5061,0x9260c10848494254633000d852234d5061,0x9260c10848c146146330007840336dd822,0x9260c1084849461463300078422345d066,0x9260c10848c14454632080d840226d5c28,0x9260c1084849461463300078402345d862,0x9260c10848494614273000d850234d5861,0x9260c10248c14614273000d8402345d862],
[0x9241c10848c14454633000d840226d5c28,0x9031c180486942953238103c1301813285,0x8b03c0608667000cc07801ecccc061bfc0,0x4f00e00e0603f03f000380e383871c1df8,0x9260c108488942942a31109866022c54a9,0x9260c108484942942a311038660304d0e2,0x8b03c800866603dc0260060cccc061bfc0,0x4338860e0600fe0fe1e3f8e00000001df8,0x206743c130380601fc3fbf1f8070e00000,0x9260c10a48c142942f311098560304d0e4,0x260c4399c60000d83e86181c0036183fc0,0x9260c10448c1451463301050b80c2c50e6,0x9203c1104b01581543019115884261ed26,0x9206c11049095815430311158802c2f849,0x9203c1104b01581543099112884265ce26,0x9260c10448c145146b231031881c0cd823,0x9260c10448c145146b231030980c0c5863,0x9260c1024851071433281050590c06684d,0x9260c1044861071433281030a91c06f485,0x9260c1044861071417281050a90c02f04d,0x9262c10248d1451463221051881c0cd425,0x9403c2405600b60b620dd41041b071d026,0x9268c1024871059417281110690c02da09,0x9268c1024871059417281110590c035a09,0x9260c1044861065433281050b90c267086,0x9260c1044861065432289050b90c066486,0x9260c1044861065432289050b90c267086,0x941cc2405680b0ca8e07d41000f19640c0,0x9260c1044861065427281050b90c267086,0x920cc1024a81489587029215080185708d,0x920cc1204a195815c30e10743801863cc0,0x9260c1044829071433281050a90c02f04d,0x9260c10248a1069467209091882c0d5425,0x9260c1044829071433281030a90c02f08d,0x9260c10448a1461447209090a80c0c54ad,0x9260c1044829071417281050a90c2670cc,0x940cc2205500b0cb0e07d41100f1964f00,0x9260c10448a1461067209090a81c0554a5,0x9260c1044849065433281050b90c267086,0x9260c10448a1461067109090a81c0cd0a5,0x9260c1044829461463301090380c2550ec,0x9203c1104a815814a3019211884065cd26,0x9260c1064861071437289050a90c067484,0x9260c1064861071427289050a90c066486,0x9260c1064861071417289050a90c06548c,0x9203c0184a815815130192154880e1de18,0x9260c00648a14614633010b0b80c4c50e4,0x9061c1044861065433281050b90c267086,0x9221c1044860075433281070a91c06f084,0x9205c1104a815815830312150880a2da71,0x9221c1044869071433281030a90c06f085,0x9260c00648a1461467109090a80c4cd0a6,0x920cc1044a8118558b051215081186704d,0x9061c1044869075433281050b90c267084,0x9221c10448a1065463301090a81c05d0a6,0x240f2546561ab0303090541100f19643c0,0x9205c11042891855830312150890c35a31,0x920cc1044a8958158b0512351801866486,0x94b0c280546083c83e19c1940338783300,0x9260c00c48c14614633000d81063cf5409,0x9203c1204b01581583019215884161ed26,0x920cc1064a8158158b0512351801866486,0x9218c00c4e017017030c043a10631899a9,0x920cc1064a8158140f051211180186f484],
[0x920cc0064a8158150f0592150801a67484,0x92c0c01849814c14c360015230c79500ce,0x9214c0064e017117030a007a00331c1cf8,0x9205c0604a097017030305188300a71b89,0x9205c06046097017030305188310c71b89,0x9205c1044a8118558b051215081186708d,0x9205c1044a8118558b05121508118670cc,0x92c0c01849810c508f41819300d7958084,0x9218c180483141541b0c18141a031345a9,0x920cc1204b0158108f02921508318570cc,0x920cc1204b0158148b05121508118570ce,0x920cc1224b0158108f029215083185708c,0x9206c18049814454a30298148801d81789,0x9260c10848c1461463301091582c2d502d,0x9260c10848c1461463301090582c2d506d,0x9260c10848c1461427301090582c2d5065,0x920cc1224b0158148f051211180185f086,0x9260c10848c1445463301091582c2d502d,0x9260c10848c1445463209091482c0d542d,0x9260c10848494614633010b0582c0d5065,0x920cc1204b0158110e0592151821a67484,0x920cc1204b0150518a0592151821866486,0x9260c10848c1065463209091481c0554a5,0x920cc1204b0150510f0512151821a67484,0x9218c00a4e017016830880da00631c15a9,0x920cc1204b0048d583051231180185f086,0x9260c10a48c1461467209091482c0554a5,0x920cc1204a0958110f0512151821a67484,0x920cc1224b0158110e0592151821867484,0x9241c10848c1445463111091482c0d542d,0x9241c10848c94614631110b1482c0d5425,0x9260c10848c144506b301091582c2d502d,0x9260c10848c146506a309091582c2d5025,0x9260c108488946106b301091582c2d502d,0x9260c10a48c146106b209091482c0d542d,0x9260c10a48c146106a309091582c0d502d,0x9241c10848c946106b3010b1482c0d5425,0x92c0c018498108d4c341019300d7b58084,0x9244c00641a10b14c344007300f6f58200,0x9260c10848c146104e119091582c2d502c,0x9250c0064861271433480070c93c07fc00,0x9260c10a48c1069467209091482c0d5425,0x9430c0805c00e0ce0e19e800c30e06331e,0x9260c10848c104d463211091483c0cd832,0x9230c1024851431433181854281606b685,0x9260c10848c104d463019091483c0d542c,0x9203c18049414c14a301981488417a0ee6,0x9260c10848c104d462119091582c2d502c,0x9260c10848c104d067211091483c0cd832,0x9260c10848c104d467219091482c0c5c30,0x9260c10840c90694631110b1483c0dd424,0x9260c10840c904d463211091483c0cd832,0x9241c10848c946506b111091482c0d5425,0x9203c18049414514a3019814c801f81ec0,0x9260c10a48c1049427211091482c0c5871,0x9261c10848c104d463019091482c2d5828,0x9261c10848c90494632110b1482c0c5831,0x9230c18248514314361898541806063285,0x9203c18041614c14a30198948841780ec6,0x9206c18041494c14a30318348811d81b41,0x95c0c01859808cc8ce61c600c0379e001e,0x9540c01853808cc8cec1c600c3cf81801e,0x9221c10848c106906b3010b1483c0dd024,0x9206c18249414c14a70298148801d81b81],
[0x9206c18249414c14a70298148801d81b41,0x9260c10840d146106b301091483c05d066,0x9206c18249414c10a70298148811d81b81,0x9201c1044b0158158b05121508118670ce,0x9260c10a40d146106f309091483c0d5024,0x922cc180491940d50f260610390598031e,0x9244c120483902d44f281090388c05de20,0x9270c1064a61431633580870c038003fc0,0x9250c04648e14314b3500270c033f7c000,0x9270c1064861531633600070c03601bfc0,0x9260c1224071419457281110688c06da01,0x9241c120407141945b281030688c075609,0x92b0c0064861331433580070c430783fc0,0x9244c120405901d44f2a111038cc05de00,0x9264c120007901d44f2a111038cc05ce00,0x92c4c01641a10d14a34400730076758220,0x92a0c00648610f1433500070c333ff8000,0xc8132218a60603c8825061813231f7c300,0x98600c31330606041c43a0e87e03039df8,0xc4c04070503c81f3001c20fc0380e39df8,0x98600c3103c780041c43a0e87e03039df8,0x878000f13300663860f000e07070e39df8,0x9e0003c1cc0198005c0782e0f171ebbe00,0xc8300780a0663c0c0a81582300d18536c4,0xc8300780a066304c0a81582300d18536c4,0xc8c40630a01ef000d201e30072437c0c20,0xc8300780a02e3c0c0a81d80310c181b28c,0xc8c1060ca186f000361841c31296d70201,0xc8130618a50603cc429041823c01f7c300,0xc80c0466aa060f080f20067803cf81801e,0xc9300586a0663c040e0658730c01863fc0,0xc89806c0a0361e0a06036c01898c0315a9,0xc89806c0a0361e0a0602ec01898c0315a9,0x8e38038ff0387e07e0e0381c0000001df8,0xc4303181101c7010c081c07c030186331e,0x66089c20821a0ce4a02234160139681226,0xc4184303c020980667c00c2192288550a5,0xc430420dc040b004db0338130082b70609,0xc4184305c02098464fc00c61a6088c502c,0x88c38861186230c0fe18618333379e0000,0xc4034219c100a4103f8616023331ff8000,0xc4034219c100b4007f8616023331f78000,0xc40c40e1c200e040f7182824c2af810085,0xc4134219c100b0103f8614013231f7c300,0x880fe0802c1a0f38c0a00984f3cf800cc0,0xc4034099c200c4103f162a0432cbf04c00,0xc40340b9c200c8103f0e2c0430fde040c0,0xc4034099c200e4007f162a0432c9f04c00,0xc4034099c280e0103f1628053309f00f00,0xc4304099c200c0c0bf06286703cde000c0,0xc04530311c0606091a90c8c385ee201809,0xc0163303124e60085a3041b806090b3a41,0xc40340d9c200c4103f162a0432cbe04c00,0xc4134099c200e0103f1628053309f00f00,0xc41340d9c200e0103f16280530f9e04f00,0xc86041398419c021b1481c66cdc00040de,0xc0344097c200e010cd05a987433d600206,0xc41340d9c200e0103f1628053309e00f00,0xc40300f9c2004c103f0e2c0630fde000c0,0x80f0f800186033023d98466c083001b300,0xb10398601663302b008641903306180cde,0x9301c08844892c12d382084a872844062d,0x9301c08845890c92d382082a872844022d,0x9304c08444892d12cb83082a8708040633],
[0x9302c08844890c92d382082a870844062d,0x9302c08845912c12d38208429718240233,0x8c1ce300131b04e80c304c1106cb80401e,0xc41c40c7c400c4117231d006cec260401e,0x9302c08244b12612678088ca4588106823,0x9308c0a0445920d24f88090a4438124e26,0x9304c08445812d124b82012a9708048a65,0x9301c08444890d12a384084b274884062d,0x9302c08845912c12a30088cac718240313,0x9302c08245912512a38408485708041665,0x9302c08245910d12a3840849174884062d,0xc5844407118612160dc1c50403091a0ee6,0x9301c08845810c50b384084a2748a4028d,0x9302c08841192c10a784088a4708640354,0x9302c08845192c00b784086b0748840254,0x9304c08445812d12ab82082b07182402ad,0x9304c08445a12c12a38408893708048e16,0x9304c08245810d12a78408492618840a65,0x9304c08445212c12a38408893708048f16,0x9308c0a0447109525b880908666c00e049,0x880f88e1801ae01532384064c33e603300,0x88638e01028203d07f880c00f8ca667000,0x880f8e21801a1b1173880066ce03e1cc00,0x880f8e81801a1310f3800063cb09f80cc0,0x9201c08c45812a12cb81088ac718240313,0x9620c180496043c13f21a208cc02780f00,0x9640c1064b804f02f3462603383806001e,0xc80c2703900a62918a28f001c60a06708d,0xc8032711904260d1822c7081360a01ed26,0xc980246190125c1132054618005980968d,0x889824c1940a1e041a036c01898c0315a9,0x889824c194221e040e01ec01898c0190e6,0x880d2701904a619182287001628a275601,0x888c24e196020f040e21e600ccc6000cde,0xc80d27059080629182315020c61a067045,0xc860270990227810620e700601826e4c1e,0xc850201f841a171c438001e6ce0381cc00,0xc8602701902270504e0960862182cc5438,0xc988240f908260d182324078864a01e1f8,0xc860270190327810620370060110cc45a9,0xc80c2407908260d1823040f8864a81e0d8,0xc8112701920266101a307003805c0315a9,0xc80c27018092631182285021c23245f046,0x881c2701928263100e307002c13c01cc1e,0x38c0c2a0e06080c04d907401c033964c1e,0xc9802439908263118228c158162a06548d,0xc9802439908a631182284158062a02f08d,0xc9802439908a631182284158062a02d48d,0xcb002871a102c6031051e06c4a031c10e6,0xc9012439908263018a284178062a266486,0xc980242d908a0391a22840b8068b035409,0x5019c980091286b30890e08a11829c9025,0x88432459930203d24218418133fc6e0000,0x5740d0e00461a0e0ce460603cbc801801e,0x84f016061e1ecc130e606000c0c1863fc0,0x9e0000f8c1e18cc60ca1b194c30e00001e,0x8c3007060b9ee001cc27c1e700c9803300,0x5230c98008628c33008641901c0631328d,0x5230c98008628c33008641b02c16113685,0x5218c8c008328631808340d8160ccc45a9,0x5230c98008628873008641902c0611b2c6,0x5230c980085a8c73048361046306d40222,0x81f03018c6660cd802801e1f003061b31e,0x93c01818786330f00c18060333379e001e],
[0x813c3180c781b318328606130c00618cde,0x813c49811782033330984610cc00618cde,0x5230c980086a8c73048641902c06113285,0x5230c980086a8473048641902c06113685,0x8d300586079eb004cc07c1f30c01863300,0x52d0c838081aa8303089c47002c1f7c000,0x520cc8600a1a9331c081c078030e60331e,0x5203c8180a8284f070b04c1800cb81cc1e,0x5206c98009428172209846108c00a71789,0x524cc8e00c1aa332c0a1c070030800331e,0x52d0c838091aa830b089c07000c1f7c000,0x1833c0782a18e0d531c64604030e00001e,0x660cc1e0081e0017008786733001e7b300,0x18cc43e0287883d4cd19d810000061b300,0x183340f82a18e0d531c64604030e00001e,0x9cc43e0287883d4cd19d810000061b300,0x660cf0600a1870183266060f03c0600cde,0x1e30f18009e04cc43081b99c300618001e,0x1670c0783a1970043ce60188c300600cc0,0x13838718231898d1b1367001060a0040de,0x170c8e60027923c1ce5988083438003300,0x9cc85e0287883d4cd19d810000061b300,0x8187e0106c0314299001c0f8860a01cf18,0x81e0e020631303283088502520b344f046,0x8138e0806c0109a81818c316005cc881a9,0x8270e100780113203c380660fcc661b300,0x812ce0806c010ce80c1e4196013c6e001e,0x801fe200609b18294046519038c267fc00,0x8138e0806c0909a8181c4316006ccc05a9,0x81c2e0086301068864c1f02461828cdc20,0x80a3e20066010528e003c47c02329c10f8,0x81c8e02063010368188c70058052c2f841,0x81cce020630102e81c8c7085803261fc00,0x3f61874618c32c321801e333379e0000,0x60f60674198332332801e1f00f061b300,0x60f22674198732332801e1f000061b300,0xc0f1986451bc328b008060c3b319e0000,0x50f60674998332733001e1f000061b300,0x50f22674198732332801e1f000061b300,0x208f781944601c03c181d863cfc0000cc0,0x9350c04644e13312b3b00268c0f061c000,0x9340c01445811c528b21818b03d1a60084,0xec00039819844c083d07e18c003679b300,0x980cc0023c01449e06898181a60a46f404,0xee0000d80c1c04e7800e3c1500c381cc1e,0xe84001661464230d0d81d8630b0018331e,0x9302c09045112c12a384084947082216ad,0x9302c09045112c12a384084947182212ad,0x9302c09045112c12a384084857080296e4,0x9302c09041912c02a78400685708429264,0x9302c09045110852a384084057082212e4,0x9302c09241912c12a38408695708421624,0xb04287006183032834a0506300b998b284,0xb0588700630300e80c8a510500b2e3ec20,0x9980802d13066011813042d80151caba09,0x98e0820f14c61814610c50f60800039df8,0x9838820f15060617016044f18200f381f8,0x9828808f1c460c1501c041e70078e41fc0,0x8c30a600047f20c1318649883c0601bfc0,0x8c18e040183b01cf01e054018380f381f8,0x8c60e100183b01cc618c50060e03039df8,0x8c30e08004782ccc304789eb3738003300,0xb0708c000a62630e332036003038603fc0,0x7b0cc06c1841c1e02a00184c03860331e],
[0x87c0a018219e30d0c386000333379e001e,0x87c0a018618630d0c186006333379e001e,0x22334879c6004010f09e207cc00679801e,0x26074e31c300201c624c0c0e0870039df8,0x21874371f00010061ca3b7178008001df8,0x40c78671e000c1cc1c7c1f0c0c00001df8,0x107820c6bc0580e0008a0f054638e010f8,0x3f18661e1bc0c33c661983c3c6180000,0x3f219e981f0300c0a1d064c8c6180000,0xc1c0380491873004111426182092b516a5,0xcc02205a950702844068e401dc31964084,0x500fc980498640c3c106279c3001860cc0,0x5215c98249064913010c608a21a31d042d,0x4c18e0c0083107a860334c10678aa00409,0x4c03e0180b0114e88c2e459500fde04000,0x4c03e0180b0114e88c2e459500fbe04000,0xe0841c1082c2587410401c354882417055,0x5182cc04414261381028161493093116e4,0xe0841c20819a42f410301172790c0ba220]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_0 : List (ℕ × List ℕ × List ℕ) := [
(0x1fe07f83fc3fc7f9feffff0000000,[0x83104c751509,0x12a5b1af0ba02],[0x20e6290620c1ee6b16a48000000ff,0x358b52507818a4188207b80040101,0x18a4188208316a4a0ee6bc0080103,0x18a41882082d4941dcd63c00c0107,0x18a418820839ac5a9283bc010010f,0x18a4188207b9ac5a9283c000c011f,0x18a4188207b9ac5a9283c0008013f,0x18a418820741ac5a9283bc004017f,0x316a4a0ee698a41882083c0080301,0x2d4941ccf714831040d6400140303,0x14831040f72928399ac5c00180307,0x2d4941dcd618a41882083c00c0701,0x2928399ac594831040f7400180703,0x2507315ee690620818b54002c0707,0x39ac5a928398a41882083c0100f01,0x39ac5a928398a4188207c000c1f01,0x39ac5a928398a4188207c00083f01,0x41ac5a928398a41882073c0047f01,0x41ee6b16a4a0e629062080000ff00]),
(0x93c1800107c87d0ffc0001f3effc00,[0xa35c1e122840,0xa3111e152c10,0xe84b9e66a980],[]),
(0x40fffc000001fc3f8fe7f7ffe00000,[0xc43bdc328440,0x62704a743cc4,0x4728c81039e6],[]),
(0x9f8180000fc0fc1f87e3f3f7ff8000,[0x18a3adae78128,0x1485b12f71c0d,0x10959dea6858e],[0x360f72d4941cc520c410300144fc0]),
(0xc3c0700207ff800003e1f1f3effc00,[0x65810416bd80,0x6428a010358f,0xe83254b7818e],[]),
(0x8f81c0000fc0fc1f87e3f3f7ff8000,[0x16a3a5ae4018f,0x1684a98d79dc0,0x10951d8e7ada1],[0x41ea4a18b398a41882073402041c1,0x41e941dac314831040b53802441c3,0x3e0d62d4941cc520c4103801847c0]),
(0x503f9f0100107ff00001f1f3effc00,[0xa36104102dcf,0x10931e0a6816e,0xe95190e5b410,0x1096c1c602cea],[]),
(0xf8001e000fc0fc1f87e3f3f7ff8000,[0x12a69c085c1cc,0x18e4ac0d3bd48,0x127521ac83960,0x18d72d4879d20],[0x41ea4a1cd398a41882062c01c05c1,0x41ec5a928398a4188207340280cc1,0x41ee52507315a4188205b001c1c41]),
(0xc1e0e00403cc0187e1ef0f01e7bfc0,[0x62512017b520,0xe62a16c781ae,0x43811496bc01,0xc86140773dab,0x64829a24bc20],[]),
(0xc01ee004e001c1f87e00f0f1e7bfc0,[0x43611c103d6d,0xe64940f83948,0x12a3a0107b4c5,0x8208d8b701af,0x640b9ac78162,0x430918b039af,0x12a341e8034a7],[]),
(0x4fc180fa003c007003e1f1f3effc00,[0x6569022031d0,0x64115a103a0c,0x16a3a40f73106,0xa2191ae60030],[]),
(0x9f0180001fc1fc3f8fe7f7ffe00000,[0x8309cc5101f0,0xc4096071804f,0x833844f2a0d0],[]),
(0xc1e0e004c0003d87e1ef0f01e7bfc0,[0x64509e103930,0xc541d8b035cf,0xc72a16c781ae],[0x41ee6ad4941cc520c410300306033]),
(0xf00001f80fdf03e007e3f3f7ff8000,[0x646982204185,0x6221985805a0,0x86115ac80023,0x2230e0469cac],[]),
(0x4fc180fa003800f003e1f1f3effc00,[0x82195a1041cc,0x12859cce0354f,0x85089a3601d0,0xa480c41039ac],[]),
(0x87c0e007380c000f83e1f1f3effc00,[0x440946f681d0,0xa480c2203dae,0xc861d2a6bd60,0xe8531e60352b],[]),
(0xf80000f807cf81f07c01f1f3effc00,[0xa460c220416d,0x45191ab03030,0xa30b6045804c,0x232ae026988c,0x1ab130850806e,0x2220cad33170],[0x418b7b9a4188204a0e62a802c801f,0x396a31483104106b1283bc0248027,0x41cd41cc520d8b5244103c0348067]),
(0x503f9f01003001f003e1f1f3effc00,[0x851882e7b1a0,0x1483a4cd041cb,0x416b883330a7,0x432902d781cc],[]),
(0x8ce1c001e0063cc781e0f70e07bfc0,[0xc72adcd7818a,0x8208d09701f0,0x8280d0103d2e,0xe65b5e563940,0x830c1e91010e,0x8208de970110,0x830a5d078048,0x64441e203829],[]),
(0x461f6784003c000781ef0f01e7bfc0,[0xe8331b0700ab,0x4408d49681cf,0x1072996c681d0,0x43791416b920,0x644bdc20342a],[]),
(0xa1c1180107d07ff00001f1f3effc00,[0x44096037816c,0xa2091e38016c,0xe85356673d20],[]),
(0xa0e1300203e03cc031f8f70e07bfc0,[0x64089e98010c,0x644c1e103048,0x821c1e80242c,0x647882864120],[]),
(0x83c1300207fe003003e1f1f3effc00,[0x64115e1031b0,0x8563e0103443,0x44195ed60410,0xa41b58283c20],[]),
(0xa1c1180207d07e706001f1f3effc00,[0xa322d81041e2,0x838144103d6c,0x641158f8040b],[]),
(0x901f80013c0dc17841e008f007bfc0,[0x83635e20202e,0xe53213002d4f],[]),
(0xc380f0040e001c1f87e3f3f7ff8000,[0xa6110107b461,0x10959c0e53d8d,0x432840f838c4,0x16c4a80d3c10e,0x1285b9a703d8a,0x16c435ca4c0e0,0xa6141e403423,0x432be0133880,0x4178ca674080,0xc5810616bc40,0x14c5b5c8824e0,0xe84b9aa7b160],[]),
(0x9e008707380c000f83e1f1f3effc00,[0xa311030035cf,0x658104173da0,0x1076180d4c16a,0xa3091ee68050,0x85141ee68023],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_0 : OK 16 L17.flatten (d16_0_0.map (fun x => x.1)) := bat_ok (by decide) d16_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_1 : List (ℕ × List ℕ × List ℕ) := [
(0xbc010381e0063cc781e0f70e07bfc0,[0x64488307b900,0x830a5d078048,0x611110973e00,0x64441e103849,0xc76140e541ab,0x838080873d21,0x18d580a77b8ca,0xa601dab73150,0x10923e011a840,0x18d2814b3bcce],[0x41ee6b128398a41ac410280382807,0x41ec398a40816a68c49438030a013]),
(0xc1c0780407fc007003e1f1f3effc00,[0xa3209a1041ec,0x6469441831e0,0x83115ed60030,0x65241e163440,0x850c1ed60043,0xa41359078061,0x412b5907a464,0x222c1ed61883],[]),
(0xf8001e00f000fc1f87e3f3f7ff8000,[0xc5790411c1c0,0x64094d07004f,0xc5091ee18050,0xc40be051804e],[]),
(0x8ce1c0007c063cc7b1f8f00007bfc0,[0x8308909701f0,0x830a5d04004f,0xe62bdab40149,0x8280d2173d00,0xe60156d42989,0x8248c300390f],[0x41ec5a8e6080a4725031340304193]),
(0x93c1300407e7830003e1f1f3effc00,[0x451902f031b0,0x83794410418d,0xe8325cb6014f,0x127439ec5980a,0x832b58f80440],[]),
(0xc780e0070000fc1f87e3f3f7ff8000,[0xc520c4e83c20,0xc578c22041c4,0x1483a58d7016f],[]),
(0x3f80c1fe0fc0000007e3f3f7ff8000,[0xc520c41831a0,0x14b3a5ee6010d,0xa2090c36820c],[]),
(0x8f01c0001fc1fc3f8fe7f7ffe00000,[0xe331422041e4,0x863c1e100c45],[]),
(0xfc0000f807c07cf03c1e01f3effc00,[0x83614410414b,0x4428d6a83020,0x1ed700c76250b,0x640b2055004b,0x14c0ac851006d],[0x396a798a4188204a0ed6400241e03]),
(0x461f878100203f8001ef0f01e7bfc0,[0x4353dc103124,0xe643585041cb,0x2219149039ec,0xe8835865b8a0],[]),
(0x9271820121ca1d43e70408781c1df8,[0xa6625c47a9a0,0xc42b9e96b140,0x620c1e83814b,0x625c1e13a900,0xc54b9e46b140,0xc47152c53da0],[]),
(0x91e1880103c83d07de100f01e7bfc0,[0xc77218553da0,0x43592010292f,0xe8639e56a8c0,0x430920b5012f],[]),
(0x1fc070fb87f87c00000001f3effc00,[0x64594220414c,0x432916c00550,0x12831dee601ab],[]),
(0x98e09c07e001c00781e0f0f1e7bfc0,[0x18a5a4e6400ad,0xeb329ec480a8,0x1093296c034a7,0x16a624a70190d,0xe662d4879520,0xe65a9ec400a9,0x18941daa28166,0x10c495ab30547,0xc551d6c03d09],[]),
(0x3fe0ff87fc7fcffbffff000000000,[0xc8094e918044,0x4540c813a926],[]),
(0xb0710e018e181f03b81c0070e39df8,[0x1a521928780ec,0xcc2a5ed40087,0x8561928780ed,0x1a4315887a4e0,0x12d3a0cc0148e,0x16a780222c066,0x1a9430a771880,0x14b0be0220065,0xa66100f3ada9,0x10931dac2b880],[0x31f0525cd10408398a41ac0345838]),
(0x607ffe000000001f87e3f3f7ff8000,[0x1495b0ed83900,0x83118af7002d,0x12c3a90b7020d],[]),
(0xcc000f821c39c0c001e0f0f1e7bfc0,[0xe62a58b80148,0x641358103e0e,0x83789a1641c0,0x83689e1031d0,0xe65a58504148],[0x41ee6b1283996520c4102803c5030]),
(0x9261820122ca2d45e60404be022f06,[0x1f02086a0810b,0x417a96804085,0x820a0eb5020f,0xce6946902987,0x14b791030c002,0xa3324ec53dae,0x224100b51e0f],[]),
(0x183e60fbf83f80000001f1f3effc00,[0x12831d50581ec,0x64088ae581ac,0x8508dcd5804c,0x1493220f580ec,0x10a49d6c8180f],[]),
(0x4cf1883a2031810c10f07e03039df8,[0x430a50c7020d,0x1472980f7208b,0x1672180f530ae,0x411b59072500,0xe6a54512c83,0x1477988503968,0x85339ea034eb,0x2280d2d4380c,0xe62280f5a0ae,0x1675180f730a4,0x22431b032467],[]),
(0x49f1903a4033001c40f38c00e39df8,[0x1654188f024ee,0xa62212f70167,0x430c1cd4814c,0xa6590e8781c9,0x430b5907012a],[]),
(0x4b0f83c2803600038f19860c039df8,[0x625a54f4002e,0x4b48de10290e,0x4158d28501cf,0x12b43dc100c4c,0x85031b0418e9,0x2313dc852560,0x625840a4b5e8,0x6b1254f70028],[]),
(0x3e0198033c003c0781ef0f01e7bfc0,[0x10661de56c160,0x62091ca78130,0xc879d6c2b410,0x441852a801cf,0xe83156c835e0],[0x41ee6ad4941cc520c41030040c033]),
(0x4cf1883a2031810c20e8798c039df8,[0x430a50c7020d,0x16523dca41cc0,0xe62ac0f73144,0x626a50173200,0x628358103909,0xe65b9ea024a4,0x43485907200d,0x853ac0f720ca,0xc7728ab03c89,0xeb2980f73144,0xa452c0f720e6],[]),
(0xf8001e0031c31d9c670070771c1df8,[0x620a1ec80167,0xa623a0a6812f,0x430b208780eb,0xa6229ee801a9,0xa64ba0403d4d,0x624058b83ce0,0x61608e87c160,0x433b20103d0b],[0x41eb525073148e189a1030044401b,0x3e073148b5250e189a1030044801b,0x418b525031040e399a523c044c01b]),
(0x43f1a03a8027001c471c0070e39df8,[0x10931c0f730a4,0xa64900e3b50f,0x620b5907014b,0xe97a0a663880,0x109239e702cc5],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_1 : OK 16 L17.flatten (d16_0_1.map (fun x => x.1)) := bat_ok (by decide) d16_0_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_2 : List (ℕ × List ℕ × List ℕ) := [
(0xf800183831c31d9c670c0c071c1df8,[0x430c188500e9,0xc5229ee481b0,0xc4515ae83d20,0x4100d0c49d6a,0x12a80085138c3,0xc57112a7c1a0,0xa65360473d20,0x149241c6080a2,0x613898848170],[0x41ec5a928398ae20c4103404840d8,0x41e941cc5239ac188205a80508059,0x41ec5a928398ae20c4103405480d8,0x32010148941cc31396a6bc0408309,0x41eb5250731483139a1030058830b,0x418942d4101cce188a47b40408319,0x41ee6a0ec5a92520c410180348338]),
(0x49f190384033009c40f38c00e39df8,[0xc55a12f70087,0x430c1ca4b1a0,0x86594e8781c9,0x43504107258d],[]),
(0x47e18079002e02387000f0f1e7bfc0,[0x64141c10358b,0x14933dc83b0a0,0xa74980e7b548],[]),
(0x5199911844133311a21c00c47830de,[0x1a6129300142e,0x1e821cac0246b,0x418356603949,0x6463dc702d05,0x1047b163038e5,0x2061292d59420,0x6443dcb2a8ec,0x643b168795c0,0x41700ca5c1a7],[]),
(0x8f00407b83e7c0000e0700f1e7bfc0,[0x441b58102a0b,0xc74b9850410f,0x6222e010358a,0x4468c2a03170],[]),
(0x9e00803f01c3001c070c7c771c1df8,[0x430b208580ed,0xc5539a47c120,0x4342e01634e0,0x1af4a8a65808c,0xc55100d7c12e,0x8571949035f0],[]),
(0x9e00860730001c1c070c7c771c1df8,[0x620b208780eb,0x430a1ec80167,0xc55100d7412f,0xc57112a035f0,0x626040f3b968,0x10760da00c162],[]),
(0x9e00807cf000c0781e00f0f1e7bfc0,[0x831320e5802d,0x6413201035cb,0x2410d6c039b0,0x646082e0416d,0x8270d8103570,0x6472e020342c],[]),
(0xbc0100381e0780f003e1f1f3e39c00,[0x620b6057008c,0x432b60163880,0x41232037b8ad,0x12859dc03414f,0x679d092c164,0x1283ae00538cf,0xe603d492a164,0x16a781096b8ec,0x41232036b8aa,0x61289ac83880,0x61688a40418e,0x850c1a338046,0x18d0b8835804a,0x1005a4c7741ea,0x14b7a009638e6,0xc7781092c164],[0x41ee291ac5a928188e101804c02a3]),
(0x8f00407d83e600380e0700f1e7bfc0,[0x64589a164140,0x646ae020302a,0x62231ab00550,0x640ae0c5004d,0x83531a15c040],[]),
(0x9e00063f01cf001c070070771c1df8,[0x620b208680eb,0x18b3a0624802a,0x2242e034b4ec,0x12a038c5391e8,0x1076004354169,0x626040d3c168,0x43384105b50c,0x12a038853bcc8,0x12a03c855b8cc,0x8073e054b4ca,0x16c3802353509,0x62604e87b96d,0x1e9028a6611cb],[]),
(0xc38081c20e201f003f1f8070e39df8,[0xa643584040e9,0x435be010314e,0x10931c0c6bca4,0x14b1ba000b44f,0x1ac29928200f0],[]),
(0xc01eb8053020c386006f0f01e7bfc0,[0x6a48964081ae,0x815086e6bd20,0x2220d2a7b9a0,0x12a235c21802b,0x8a48c415b9a0,0x1241286d72c20,0x41225ee5306d,0xc50317071d0f,0xe8800a66bd8b,0x221a9ee68089,0x1491856d74082,0x8a4896d0806e,0x83139a90ad4f,0x836a5e15b84a,0x820b9a978d40,0x12a690225b860,0x1491896d0808e],[]),
(0xc0e03c038039c0c001e0f0f1e7bfc0,[0xc72a58b70148,0x8313581041ee,0x627902d641c0,0xa641d6a73120],[]),
(0xc700838500203fc00e00f0f1e7bfc0,[0x830b1707004f,0x6413e0b7002c,0x83089ec581d0,0x148301a972ca7],[]),
(0xe30043809c083d07fe0000f1e7bfc0,[0x43591e1829c0,0x6413e010296e,0xc74140a6412d,0xc74b1450410d],[]),
(0xe60041c10e101e03980c7c771c1df8,[0x6243e0102cee,0xc5531646c120,0x624041072cef,0xa65100b6c12c,0x1071ba007b041,0x1493356023cac,0x10713a036802f,0x1496900672d85,0xe81ba017b040,0x430be0072d07,0x1493356403cac,0xc462a054ac0d],[0x41ee6b16a498a20810419c0602903,0x41ee6b16a4a0e2080833140642941,0x2d8d73e062a92820c4101c0605058,0x2d8d73e083a924198410140645148]),
(0xe600078130103fe00600f0f1e7bfc0,[0x64131707802e,0x43791815c1c0,0x821b161741e0,0xe8499606c145,0xe0515683412d],[0x41ee6b1673292520c4102005c5840]),
(0xe30043809c103d07ce1800f1e7bfc0,[0x830ad507004f,0x441be0172d40,0x43591e1829c0,0x640be0a7004b,0x837ad4274020,0xa0636074a8c8,0xe62b1404b608,0x86356e33d27,0x221ad507148f,0x16a0c1e228c86,0x2223e0a7146b,0x128601a571ccb,0x1a9020e67b0ae],[0x2dac419253b883788205400644491,0x41ee6b16a398a448c410200684590]),
(0x92c1840106c86d0dec004980eddc20,[0x417a964040a9,0x457ad4104083,0x415c1e522860,0x25141e41ad40,0x858296143c40,0x14b291e280028],[]),
(0x9e01007c3c3c00781e00f0f1e7bfc0,[0xc72a1ea68130,0x8208dcc68170,0x10729949681f0,0x620916c681d0,0x640b9b06004b,0x10733e0d500a9],[0x3dae61cc10148940c4b5400589033]),
(0x63c18f038038000f83e1f1f3effc00,[0x83088b0681ee,0xe93218b6814e,0xa3091ae78050,0xa30920f6804e],[]),
(0x92c184010788550f6c080980cf5409,[0x20f2a96110064,0xa3229700044f,0x4482d4503c6d,0xee3250c005aa,0x1873250e005af,0xa3588302280f],[]),
(0x3f01607ce001c0380e00f0f1e7bfc0,[0x646082e6c160,0x831320e5802d,0x148024e563ccb,0x611116c835c0,0x8270d8b03430,0x12a021e6694ec,0x16c035c44846a,0x627058b82085,0x18b235c102043,0x10a2a4e6581ec],[0x39b079cc9428a4188205b00382c81]),
(0x9219840118c94d31c388093c06701e,[0x470be062a960,0xe61296f82420,0x2282d4603ce8,0xe20be0b280ca,0xc77ad414c040,0x1c460c09429a5,0xc712d4f82420],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_2 : OK 16 L17.flatten (d16_0_2.map (fun x => x.1)) := bat_ok (by decide) d16_0_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_3 : List (ℕ × List ℕ × List ℕ) := [
(0x9219820128ca8d51e1840b080e30de,[0x1061297079420,0x14b43e0228026,0x647152c03daa,0x646152e029af,0x106141eb0142a,0xc813e0a0142b,0x4153e064ad07,0x4182d4603d07],[]),
(0x9219840118c94d29e388083c06701e,[0x1f01296701825,0x413be0a014cb,0x271296603e05,0xe2341e10154b,0xa67a8224c0e0,0x2282d4703cc8],[]),
(0x90f08c0666098203fc018070e39df8,[0xc74954c03d04,0x18521da978106,0x6282d416bdc0,0x430c1ee6814b,0xa43b1097b4c0,0x18649c8553d00],[]),
(0x5247926024148f26121904c471c31e,[0x6a23a0733560,0x22498af5818e,0x223254b781cc,0x836c1c742d40,0x6451ccb801cd,0x224b1662bdc0,0x2263dc92acc0,0x2232d89515ee,0x1227b16603825,0x465b9e153120],[]),
(0x19e0e07cf000c1806000f0f1e7bfc0,[0x640898b681d0,0x4470d8b83420,0x1ae232030880b],[]),
(0x4ce0b07a03e1c0c0301800f1e7bfc0,[0x835882d0414c,0x1c629d09581ea,0x1ac58c4124140,0x821b1ab02830],[]),
(0x92c1840105c86d0dec0849806ddc20,[0x228106553d60,0x16510c907a020,0xa1141e402d43,0x20f588a102864,0xa2241eb50c20,0x415c1e522860,0x412ad4f18090,0xab8106103c48],[0x41ee6b16a4a0e62906208006c4055]),
(0x920784011509e12a60680e03019cf8,[0xa77a96604083,0x1f02a96618087,0xe582d4603c83,0xc4541e502cee,0x867ad45640e0,0x14b214f000ccf,0xf032d4500c88,0x14b3c1e3220a6],[0x41ee6b16a4a0e6290620800704245,0x41ee6b16a4a0e6290610080744254]),
(0xc0f05c068007e203fc018070e39df8,[0xe6225e5401cc,0x10931ca4501cc,0x620ad50701af,0xc74954c2010e,0xe62b9882292f,0x109398850398a,0x620b5cb501f0,0xe5490ce03d0c,0x12661ca80388a],[]),
(0xc1e07807000fc0078660f0f1e7b300,[0x105519c763d20,0x1484996770185,0xc53b80f50909,0x149320ec72ca0,0x4103e0d30c85,0x10951cc55b1c0,0x1494196c280ee,0x4178c04741a5,0x1493b1c5400cb,0x107629265b8a0,0xa7339880a92f,0xe84996c2814e,0xe8719697b145],[0x260f7358b51cc520c4102004060f0]),
(0x92c1842106c86d0dec0849806ddc20,[0x2051106b52020,0xab110700202f,0x2253e0502c89,0x4182d441bca0,0x1c73250d50d80,0x8582d4143c40,0x1873250e78da0,0x4182d4503c64,0x2282d441bc05,0x412ad4f1a490,0xe0339e94314d,0x2512d441be00,0xa25c1e41a820,0xa1141e402963,0x255c1e21a88d,0x222c1ea5a483],[0x2d4c6ba0f4a0c7214031040780255,0x41ee6b16a4a0e62906208007c0855,0x2d4c6ba0f4a0e62906208007c2055,0x41ee6b16a4a04131c0520c0702815,0x41ee6b16a4a0c7214031040784055]),
(0x92c184090788790f6c081980cf5409,[0x447a96504066,0xa35c1e202881,0x1c73250c505a0,0x18d0a12e598e0,0x4353e054ac80,0xa482d4343c40,0x1cd404c702590,0x1874982d021cf,0x14b8146443c41,0x14b13e0548c86,0x220ccf5a550,0xee6a50602981,0x1c761829029a8,0x1ac704c802ce9,0x18d7212102ce6,0x20f28d0b1048a,0x1f010cca2a48b,0xd404cc5a5d0,0x124798671358a,0x821a96f018b0,0x622a96f02490,0xa412d500206f,0xa322d500044f,0x1cf4b146190e2,0x1cb2b2081b422,0x20c42dc50888d,0x1cb4320120da5,0x12478cca63847,0x688102d59dc5,0x8182dcd1b105,0x26639e74292d,0x1283b1460b9ed,0x266a12e830eb,0x1286b20132dc7],[0x41ee6b16a4a0e6290620800780251,0x2502094e083c8b331cd50c06c0255,0x41ee6b16a304e928c8240007802d0,0x2502094e05a8903398d78c06c02d8,0x3e0c3b94b425a110c853000781422,0x2125208077c02a6b98658c06c142a,0x3e0c3b94b099a8110654800781502,0x21252080752c2f6b1c680c06c1506,0x3e0c3394b425a0088a438c06c1c22,0x3e0663464425c0088ab3a806c1d02,0x41ee6b16a4a0c72144100c06c2251,0x41ed718834a1875944102806c22d0,0x41ee6b16a4a0e629062080098280c,0x2d4c6ba0f4a0e6290620800784051,0x1c050892883c8b331cd50c06c4055,0x2d4c6ba0f304e928c8240007840d0,0x1c05089285a8903398d78c06c40d8,0x2d4c6ba0f4a0c72144100c06c4851,0x10667360f4a1875944102806c48d0,0x296e3b1f0425a110c853000789022,0xe2215097c02a6b98658c06c902a,0x296e3b1f0099a8110654800789102,0xe22150952c2f6b1c680c06c9106,0x296e331f0425a0088a438c06cb022,0xc8d619f0425c0088ab3a806cb102]),
(0x92c1848103c83d07ec0908c067cf00,[0x225c1e32a880,0x647a96134040,0xee498ac521a0,0x18d2a127019cb,0x4153e0402c69,0x6482d4243c20,0x1cd2a12c018f0,0x187498ae021af,0x640a96f01850,0x14b2051079462,0x22241eb51460,0x1f01112a59823,0xd414ce8258b,0x261bda752584,0x221ad5079480,0x6412d507a020,0x20c2adc140c4d,0x1ee3298338489,0x123504c7131cf,0x10180cae21dab,0x650c18e5a1a2],[0x41ee6b16a4a0e6290620800882805]),
(0x9219848118c98d31e1890e0066431e,[0x227a967040c9,0xeb118b07a020,0x207118ab0202a,0xe282d462bc20,0x2282d4703cc5,0xe65c1e142840,0xe112d46041e5,0x223a8a07a606,0x413ad4f2a4d0,0x1ae0212383085,0x18d021245b865,0x83731496bc08,0x2782d466bc45,0x1a86396524003,0x836250e029af,0x470c1ea580c5,0xe20ad4f280d0,0x4131c107954b,0x64039e94314d,0x1267a98313881,0x1cd400642a590,0x8303149439ed,0x4131c0b815ea,0xe03090b7960a,0x2282d4703ca6,0x41341eb014ea,0x223c1ea2a4cb,0x2232d50794e0,0x60239e94298d],[0x41ee6b16a4a0e6290620800802245,0x41ee6b16a4a0e6284041880842851,0x2d4c6ba0f4a0e6290620800804845,0x41ee6b16a4a0e62906208009c9405]),
(0x9261820103c83d07e60408c8663fc0,[0x1f0191424002b,0xc56212e029af,0x225c1e302887,0x831296f02030,0xc56250e3a9a0],[]),
(0x81f03804ce1303e007007070e39df8,[0xc523d48680ec,0xa6425e4034ea,0x43741ec5b420,0xa6510e86bd20,0xc44152a7b4e0],[]),
(0x3f0133866001c03801e0f0f1e7bfc0,[0x4408d8d701f0,0x169520c7600ad,0x640bdd06804c,0xc75940e4c148,0x6478981039b0,0x169428c7680ac,0x16a2a5c7600c8],[0x41ee62d4941c41018a41b40942603]),
(0x7e019e000e00e06398e070771c1df8,[0x1c83b44350029,0x1895a8a66808e,0x18a4aca66808e,0xe86b8434802a,0xc55900f54189,0x62404106bcee,0x10d3b8410246a,0x16c229e6680a9,0x10770043541a9,0x2240dcd03cf0,0x18b5008673d2d,0xc45952a0418f],[0x2a0732dc943d82080a41b408c3740]),
(0x98e1007ce031c1c07000f0f1e7bfc0,[0x620916c801cd,0xe57992a6010b,0x64139b06002b,0xe62bd2a5810c,0xc759528629ee],[0x41ee6a50520d87308205a808c2c31,0x41ee5b58941cc520c410280902c70]),
(0x9261860103c83d27ee0808c0603fc0,[0x4123cea5a460,0x6412cf07a020,0xce2a50d3818a,0xc57240c3bdaa],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_3 : OK 16 L17.flatten (d16_0_3.map (fun x => x.1)) := bat_ok (by decide) d16_0_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_4 : List (ℕ × List ℕ × List ℕ) := [
(0x9219848118c98d29e388083c06701e,[0x1c32158d0212a,0xe20c1eb280ca,0x836250e795a0,0x413c1e650165,0x1c41a50d2818a,0x223c00b2a0ca,0x1c41b549400ac,0x415c1e7428c0,0x837240c53da5],[]),
(0x9219848118c98d29e3880e0066701e,[0x1e5524e220023,0x8970c0c53da5,0xe20c1e650165,0x1cd2a12403070,0x834b0ad021cf,0x4181c062bd6a,0x836b0a803dc9,0x41541e72acc9,0x647240c53da5],[]),
(0xa19938003c20cfe00183333061b31e,[0x8d1a9e8700e9,0x14940d6d038e4,0x4133170038af,0x1a942864038eb,0x646a9e8480ee,0x12a21dcd42c60,0x1a450ce873d20],[]),
(0xa19938003c20cde601e3333061b300,[0x8d1a9e8700e9,0x1496a1c458067,0x1076a9e458069,0x1a7221497ac60,0x836a5e75050e,0x14d2250702c6e,0x14d42483038eb,0x22780a61c184,0x12a40d6d038e4,0xc57802c44047,0x10768d6979544,0x646a1ca78127,0x644352a7b8e0,0x180115d07ac26,0x1493b40b1b904,0x12a1b40e3ac88,0x12a68d6774104],[]),
(0x830f7000783e00038f078183039df8,[0x430ade95010e,0x853b5907b8c0,0x620a5cb78148,0x4140ccf5b52a,0x435040e43569,0xc76008543e09,0x2258e0e4b548,0x80694e6731f0,0x4148d4b4380f,0x14b48d800b902],[0x41ee6b0a45a8624a0e10180a0408b,0x3dcd83107524833144102c0945007]),
(0x39e1607c3c0c01806000f0f1e7bfc0,[0xe8299ac4816a,0x1072992a681ec,0x837098183560,0xc829dea6812b],[]),
(0x88790e060c1332e0407f00c0618cde,[0x1662a1e448067,0x10730d2b238a0,0xa659128780e3,0x8332d07038af,0x16440ca673ce0,0x165418834bce0,0xc51ad8f3b488,0x14c03e02185a4,0x107595c334089,0x6532d8f40487,0x8332d8f3a8a8,0x165219077a460,0x16629128180ef,0x22541ed72580,0x416c1ea03989],[]),
(0x9071820121ca1d43c704067f0001f8,[0x430c1ea3810b,0xa46192e029af,0x856992e02987,0x435c1e13a900],[]),
(0xb8190e060c080c81c67c00c679b31e,[0x1641a1ed70187,0x645b1c8780ed,0x2232930038af,0xe8235cb0246c,0x10b69c834b980,0x1641b1c8680ef,0x835b1c77a90d,0xc5029307844c,0xe822c0e6246d,0x835a1ed3818e,0xa6504027a60c,0x22329307b805,0xeb1b5c82a48c,0x16821c0e6a46c,0xe822e0e6a46c],[0x41ee5a8e831483104096b00a0440d,0x41ee6b16a49483104083980a4500d,0x41ee6b16a48c41020e62900a85405]),
(0x9071820121ca9d43c704067b0001f8,[0x435c1e13a900,0x1030894f580d0,0x233090a041e7,0x435a0e179a00,0x62820e151960],[]),
(0x88f11c06181661cc40e60070e39df8,[0x855a5e7700c8,0x10522567500ce,0x430c1ec501ae,0x430b5ca7820c,0xa9220e65016e,0x165490c773d00,0x8b395287b8c0,0x62805ac53c0e,0x1282ad4e38086,0x62835c103d4c,0x165225e7400ce,0x430b5d07814c,0x620c1ed7018a,0xc72adaf43089,0xe622c0f4b0a8],[]),
(0x9251820121ca1d43e5040879181fc0,[0x620c1ea58107,0x430a0eb7820a,0xc9710ac03daa,0xc9610ae029af],[]),
(0x9251820121ca3d43e5040878181fc0,[0x434120179d40,0x4382d4103d07,0x43820e10116a,0x622050f02d47,0x1f050ca80ac02],[]),
(0x9271820121ca9d43e70408781c01f8,[0x6113e0832d40,0x10250de182cc0,0x85499ac501cf,0x221c1e802d47,0x4382d4803c27,0x4342d4101df0],[]),
(0x9271820121c89d43e704087c0c01f8,[0x221a968041e6,0x189299ae79c80,0x8553dc603128,0x430a0f05016f,0x430c1ea58107,0x1242b146039ed],[]),
(0x660138020c10c660814c28d6160b05,[0x20f1858601488,0x2d1b9e851c80],[]),
(0x660338020c10c260016c28c6160f06,[0x1a223dc861c20],[]),
(0x9071880111c91d23c7100984fc01f8,[0x627a96734020,0x4351cc1825e0,0x6209d697820a,0x4148d6703e06],[]),
(0x660338020c10c260016c28c6360b06,[0x1e96044d31c05,0x20113c8c29807],[]),
(0x91e1880123c83d87ee08080007bfc0,[0x627902b0410a,0x4408d68501f0,0x4408e0a5812f],[]),
(0x90e1880103c93d07ce100b09e03fc0,[0x441bd2102cea,0x624916103e07,0x644c0e20282b],[]),
(0x91e1880103ca3d07de100f0007bfc0,[0x43592010292f,0x620910a801e9,0x645c1e102849,0xa0331486bdc7],[]),
(0x88f11c0019d7e3f000e18070e001f8,[0x16929dc832880,0x620be0c301a7,0x10959dc53008a,0x436840a79a0c,0x1093954b238c0],[]),
(0x84f0e0071808608390f07e03039df8,[0x620b9a978208,0x620a5107b9a0,0xea6188503d68,0x438250173da0,0x1098080373da1,0x628250e6bc20,0xea2b1e60208b],[]),
(0x8730e007c002602384e47274fc01f8,[0x4371cc1835e0,0x43098f0039af,0x62818e16bdc0,0xa85100f6392b,0xaa431e40192b,0xc770e017b440,0x2219cce03e0d,0x85431ea0192b],[]),
(0xa199380230d0cf861803333618331e,[0x1a41a1ca3812f,0x8a48ce8701ab,0x1820be06380a8,0x835356e38128,0x2263e0642ca7,0x12a1b56e3c088,0x891a8e8701ab,0x1492356e40067,0x1a440d2a7b8e0,0x2263e06400a7,0x410316639608,0x1a450ce873d20,0x41614107acc7,0xe81b42f4b08a,0x646a1ca3812f],[0x41ee6b02b52507314831000c458c0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_4 : OK 16 L17.flatten (d16_0_4.map (fun x => x.1)) := bat_ok (by decide) d16_0_4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_5 : List (ℕ × List ℕ × List ℕ) := [
(0xa199380230f0c1861863333618331e,[0x646a9e8480ee,0x8a1a507701ab,0x2263e06400a7,0x417b1a8300e5,0x1444b56e40067,0x6d4112a7b8e0,0x4c0be06380a8,0x8369dc97ad48,0x182784a644007,0x1071b58f4888a,0x1072340f4886a,0x1e76a0a223023,0x835356e39528,0x41030a643e07],[0x41ee6b02b52507314831000bc50c3,0x21cf6c183114810254b31c0b450c5,0x260f7358b51cc520c4102005850cc]),
(0xa199380230e0cf801983333618331e,[0x1a41a9e8480ee,0x10419d2a781ac,0x1820be06380a8,0x1077b1a40a462,0x834358f500e9,0x836a1ca3812f,0x1492360e3ac68,0x1043b58f4806a,0x2203170394c8,0x4163e06380a8,0x1492340e42c67,0x1a41a1ca78127,0x1072358f50069,0x41614067ae07,0x4163e053acc8,0xa60c1ec5b840,0x12a6b8e30408b],[0x41ee6b1673148a48c410200b0481c,0x41ee6b16520c41029283980b448c5,0x35f07302732d4520c4940005848cc]),
(0x84f0e0063808608390e87f80039df8,[0xa43bd6a038c8,0x624c1e16a1c0,0x1872ad0653480,0xe6515847a160,0xec298085348b],[]),
(0x980e9c0760001c3c4c01878f039df8,[0x62625eb50028,0x1091a96c03422,0xe62b9b07a880,0x6c0a5eb4004a,0x10912d4c1b420,0x18258d097a820,0x10962d4168860],[0x41ee6b16a29128188e10180ac0a23]),
(0x98708e073000e103e00f8070e39df8,[0x186221e548167,0x1073256c2b480,0xe832d2c2b480,0x854998772d00,0x10c3a566010ad,0x8561deb484c8,0x18431deb404a9,0x12b41d84814cd],[0x41ee6b1695148101c623200ac04c9]),
(0x9c3087071808608390e87f80039df8,[0xac21deb40146,0x430b9b04810f,0xc72ad0c53480,0x624b9a17a200,0x8c3954b03cc8,0x221a5107b5c0,0xec598856a140,0x43725107b401],[]),
(0x9c3087071808608390f07e03039df8,[0x620b9a84820f,0x430c1e9401cd,0x430a5107b9a0,0x414b9b07a064,0x23139b07a500,0x430a510701af,0x434c1e16a1c0,0xe65a9a022185,0x856280f33967,0x8552c0f3a586,0x14c01de532c88,0xa402dcf32927,0x620a50d7820e,0xf4b964128a3,0x16c381456bc86,0xc329a72ad04,0x43741e903428,0x14c580c77a0a4,0x628040e6bd09,0x1286c02233867,0x850292f3adc6,0xcc38164428ad,0xcc02d072a9a4,0x411c1e96adc8],[0x41ee6b16a4a0e6188a10100c00623,0x41ee6b16a4a0e6290201880cc2129,0x2a0b69d062a5cf20c410300642138,0x41ea4adac398a4081031380a44603,0x41ee6ad87418a4081231280ac4883,0x41e832cea6b0a4081231380a04a03,0x41ed62d47418a4081231380a04c03,0x41e832cec734a4081231280ac5803,0x41ee6b16a4a0e62904100c0f4a128]),
(0x81f0b804f000e39c18007070e39df8,[0xa6229e8580e9,0x620b9b06016f,0x221b1707b5c0,0xc52216a78127,0x620c1ee5818d,0x628040c5bdae],[]),
(0x90f09c0478206103f3060070e39df8,[0x620b9aa7820b,0x620c1eb501cd,0x85601097a8ee,0x620ad507b5c0,0x128315a0628e4,0xe62b00f42c89,0x85431403b926,0xc7431a022d25,0x415b9a362a0f,0xc7601097b4ab,0x1ae5c0234a848,0xa4301097a987,0x438040e6bd4b,0x625840d7aa0e,0x461509728ef],[0x41ee6b16a4a0e6290610080b800ab,0x2a0b6a0e973cc520c410300602c80,0x41ee6b16a4a0a4188203980c82c81,0x41ea49ca41896d430c10380a8402b,0x41ee6b16a4a0c520c4101c0dcac80]),
(0x980e1c0760081c3c4c01878f039df8,[0x430ad496010f,0xc7839a553c80,0x857b5c75c0c0,0x23609287814b,0x1285b0410286d,0x436040f43969,0x434b02b53d00],[0x41e831d6a2912e189810340ac4823]),
(0xc270700411f8009c10e4747f001df8,[0x4369d017b200,0xa67a4e402dae,0xc55912e3bd40,0xe810da1641e0,0x10768c507b020,0xc92156e6814f],[]),
(0x98709804ce0301e078007070e39df8,[0xc5221aa3812f,0x62639a17c160,0x86515076bd20],[]),
(0xb00f3000661e03c00f07860c039df8,[0x430b92b6814c,0x434840f5350b,0x617098d5bc0a,0x4170ccc53dab,0x435840e43549],[]),
(0xa19938040f100fe60603333679801e,[0x1043a9ed58069,0x8850ced5bd20,0xe85246473560,0xe32214902daf,0x1493ada44006e,0x646bd4832ce5,0x643a5ed5150b,0xa603e021b024,0xa6780226c184,0xa60be0218184,0x14940dcb6c0e4,0xe32356a7a505,0x107235697b943,0x10959c0a1b5c4,0x14921c0b6b868],[]),
(0x98718600c1cc1d83e0ec0c071c1df8,[0xa623dcc50169,0x18d5b8a638088,0x620c1ea40127,0x1cc6aca401cc8,0xa66100f7296d,0x61809493bc08,0x16c69cc443cae,0x14913e0328024,0x16c69107305c5,0x866958b4bdca,0x12f504c412ca3,0x856182f6a96e,0x18b6808643dc7,0x43005493c1e8],[0x3e0522d473250e080626340bc4319,0x41ee6b16a48828398a41800e04338,0x41e9439a73148c188205a80e84419,0x41e9439a73148c189610280ec441b,0x3e094396a69cc2080a41b008c4538,0x41ec5a928398a2080837340f84c01,0x41ec5a928398a2081c41b40fc4c03,0x41ed62d4941cc520c410381004c07,0x41eb5250731483138206b01044c09,0x41eb5250731483139a10301084c0b,0x41ea4a0e62b9a20808362c10c4c41,0x41ea4a0e62b9a2081841ac1104c43,0x39aa4b168398a20808383c0f84cc1,0x41ee6a5073148c188205a81149019,0x41ee6a0ec598aa20c4102411c9118]),
(0x99809805f020c0078600f0f1e7bfc0,[0x82184105b5cf,0x10c3a9e6480ab,0xe852cac6bd20,0x12a3a0c55818d,0xc54300f4b8ea],[]),
(0xb8190e010f08cc99a07cc00679801e,[0x8b1bd0c281a6,0x1a34118b4bce0,0xe82312d5b860,0x41329307b8a0,0xc50254220603,0x169191a8280e6,0xa60be0218144,0x1a7620830256e,0x8d1a1ec48167,0x22519d02a40f],[]),
(0xb8190e010f08cd98600cc03679801e,[0x645bd0d28186,0xe82312d5b860,0xc55be021a824,0x12b19107301a5,0x6469deb41589,0xe8234096386b,0x6b23cec285a6,0xa603e0220543],[0x41ee6b16a48c41020e62900d04c05]),
(0xb8190e010f08cc99c07c00c679801e,[0x1641bd0d30185,0x1462be0218024,0x647ad46680ac,0x41329307b8a0,0xc50a92278203,0x645bcec329a5,0x835bd0d28186,0x8358187321a5,0xc553e011a444,0xc50293020443,0x16a2bc640b0c2,0x835b0af3a9a8,0xe80312d1adc4,0xc57a96314081,0x1f032864130a1],[0x41ee6b10520c4101d6a3240d04a05,0x41ee6b16a0a507314831000e44a0c]),
(0xa4c1001a4614633000698e006c50e6,[0x1282be0b2006c,0x16d41de33280e],[0x41ee6b16a4a0e6290620800d44494,0x41ee6b16a4a0e6290610080d844c4])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_5 : OK 16 L17.flatten (d16_0_5.map (fun x => x.1)) := bat_ok (by decide) d16_0_5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_6 : List (ℕ × List ℕ × List ℕ) := [
(0x9261800923092946660014ce00b685,[0x1ee12989014c7,0x627a0ea5c004],[0x41ee0b58b52507314831000d8424a,0x39f0131ab4a90521cc30800d84262]),
(0x83e0e0067008c007a1f0f001e7bfc0,[0x43204104b5cf,0xe83256c034af,0x14642de5038ec,0x432040e4c1ed,0xc82b1e70254b],[]),
(0xc8704e0481e7021c40fc0380e39df8,[0xc523d0e5016d,0xa622ce8681cf,0x430c1ed4814c,0x620a92c6820f,0x86594e8781cd,0x166239af400a7,0x86714eb0350f,0x23141ea03589,0xa622d4d381ee,0xc55b9af40087],[0x41ed62d4731489188204380b45219,0x3e0e6b16a3a502080a419808c5238,0x41ee6b16a498a820c4101c1389218]),
(0x701fc079c01c03801e0f0f01e7bfc0,[0x8208dcd4818a,0xc72a1cd78190,0x620914b6812c,0x1cc2b507100c1,0x622052a6ad8e,0xe8299ac839e0],[0x29307b9ac59cc520c410200f0380f,0x292208107314838316e6bc0e03813]),
(0xb2190381c31a0e218607043f800cde,[0x1a33118903ca7,0xc5230ed03869,0x12f2316a0206d,0x646a4e6780ac,0x1844b54f30065,0x14f5a0890b002,0x64695e932987,0x646b0e6780a9,0xc56348371d20,0xa669d830408e,0x14b0be0818044,0x836a4e57accc,0x836354f28126,0x1236354f28486,0x12c1b54f2a086,0x8d1a4e6780ac,0x14803e0162c49,0x644b54f30585,0x1832354f30525,0x644bcad59d8a],[]),
(0x830f700019f81cc00f07878f0001f8,[0x620ade95010c,0x625040c49d68,0x624040f5192b,0xc723d8228c2d,0x221810b32547],[]),
(0x830f700019de1ccc0f07860c0001f8,[0x430bd6930107,0x435040c41d69,0x430bd87480c8,0x4148c8f59d0a,0xe66bd8120c45,0x430a58b4014f,0x624040f51d2b,0x234096a7b126,0x614896a4300f,0x4160ce653c0b],[]),
(0xa19938040f100f861803333679801e,[0x646bd48300e5,0x22331707b8a0,0x1a41bd48300e5,0x645356041927,0xc57848362da2,0xa6031627860d,0x149411c06ace3,0x1a7220af53069,0xa65802223e03,0x36914932d05,0xc50ad8220203,0xa60be0c18044,0xe84b5c01b144,0x6d0114929d06,0x12a1a1603b88d],[0x41ee6b16520c410292839811840c5,0x41ee6b02b525073148310012058c0]),
(0x421f178100183ef800100001e7bfc0,[0x221912b501ee,0xe8518b00356e],[]),
(0x49e1807a8030c0e061803031e7bfc0,[0x831359072820,0xcf429654b0e0,0xc83a56e500af,0xe67a0a90394b],[]),
(0xc78020390e131f9c000070771c1df8,[0xc5535640412f,0x4343161740e0,0x434040b740ec,0x1cb3a06250029,0xf4b50e33145,0x866954902df0],[]),
(0xcf00430201e7800c0f078070e39df8,[0x625840c6c14f,0x10973ce55008b,0x10973ce4598aa,0xc7495802410e,0x435b5817c140,0x1ec52c4348408,0x100724c7530ab,0x1c44154f33527,0xa43ba00434c9],[]),
(0xc780203c0e101f9c180070771c1df8,[0x1497b4a638088,0x1ea4b5c8200e6,0x12a2bd60238cd,0xa65100d4c1eb,0x2010d0c59dd0,0x1497b8c43aca8,0xee0204153069,0x12a7b5c8280e4,0xe80b12f135c3,0xa44b5663c14f,0xa65100b6c12f,0xe87314f1b401,0x856994902df0,0x12a69107305e5,0x10c01c43785cd,0x12d7910728546,0xe8030617b84d,0x22031633ba08],[0x41ee6b16a498a20808341c12411c1]),
(0x6c01301a18018cc1b210c6098833c0,[0x411c16701889,0xe25846454006],[]),
(0x4c07700418260009b210c60989bf00,[0x411bdc969480,0x6402d2263827],[]),
(0x4b19831a843600064c00363a66701e,[0x4133590014ee,0x207118ac0282d,0xa06296f39130,0x18d118a782820,0x1e9220aa0306b],[]),
(0x4b61807a90360018418030f8663fc0,[0x1ac2404151c60,0x1e959d05028cc,0xc542d4f01d2e,0x18d2095009c60,0xc92bdcb50107,0x18d2054e81c62],[]),
(0x4f8181e200f301800663c3c79e001e,[0xe85096f0b120,0x1e83896a0812c,0xa62359070460,0x2253da044127,0x10a3bdcb08122,0x1e809c0c4ac4a],[]),
(0x7e01f80003c03c079e0f0f01e7bfc0,[0x620916a8012f,0xe8299ae78190,0x18e335493aca8,0x1691298d1b824,0x1eb5242268c8c,0xc74158d7a5d0,0x2220d4b8312f,0x12a585cc215a3,0x222260f5946a,0xa63b20f7050d],[0x39a20818b82928398a41bc1280133,0x358520d6a8250733c4103812c0137,0x39ac5c041018a41a9283bc1280833,0x358b540a41bc410250733812c0873,0x358b5412879cc520c4103813c0933,0x35905a92838c41018a47b80901f01,0x358941e0b518a478c410380903b10,0x41ed62d4940c4101cc52380f03f00,0x3dc520c410358b525073401dcc033]),
(0x261f1f8303f3c18060000001e7bfc0,[0x10629d8b70209,0xc72a14e60130,0x43791610258d],[]),
(0x4b1983188436010e4c00363a66701e,[0x891ad4f720a0,0xf0118ad0282c,0x12b23dc82b060,0x413b586281d0,0x6442d4f71409,0x123220af0296e,0x2283587338a0,0x10923dcb53060,0x8342d4f0152e,0x4768410730a6,0x644a0aa5b5ee],[]),
(0x4b61807890360138418030f8663fc0,[0x16933dc83b0a0,0x836c1c153040,0xa932d4f020ee,0x1e95a0e6628a0,0x418358403867,0xc92a0ea581ee,0xa64a0ea5b5ee,0x1ca400c51b524,0xa651d096ade0,0xe84b9ec32965,0xa64ad47435ee],[0x41ee6b16a4a0e6290620801302115]),
(0x48798c1890303138700033ce060cde,[0x8333dcb530a0,0x224c1c83b1a0,0xc522d4f01c6e,0x209120ed62820,0x416c1c93b100,0x1228358103907,0xa6590ef72803,0x1a9120f00282e,0x414241069d8e,0x1ee1998a59c85,0x224b58e82d07],[0x41ee6b16a4a0e6290620801342115]),
(0x807e6600f1cf1d83e0e383871c0000,[0xcf214626802e,0x4178cc54808a,0xc523d8e181a2,0x430bd0a30124,0xa66918e78161,0x4148ca4399ea],[0x41ee69ccc59483128204a01405109])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_6 : OK 16 L17.flatten (d16_0_6.map (fun x => x.1)) := bat_ok (by decide) d16_0_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_7 : List (ℕ × List ℕ × List ℕ) := [
(0x43e180790024c2604610f001e7bfc0,[0x6222dc103530,0x81189c05a590],[]),
(0x4be188788030c1e041803001e7bfc0,[0xc82ad4f480ee,0x440b59070069,0xe83240a734ab,0x412380c4ac6d],[]),
(0xa40700c258158301830e08330dd026,[0x1f03212c58ce0,0x1283be0b61860,0x16c33e0700d09,0x1093ad9078066],[0x41ee6b16a4a0e62848310014c44c4]),
(0xa4c100324614633000c91e00cc45a9,[0x12859030030af,0x16c0c1e541120,0x1098048563d60],[0x41ee6b16a4a0e6290611001444491,0x41ee6b16a4a0e62906208014844c1]),
(0xa40700c258151301830c48330ddc20,[0x1f01ad89018e8,0x109618677ae00,0x18b4c1e61a0e0],[0x41ee6b16a4a0e62848310015044c4]),
(0xa419001a54158306026d08c067fc00,[0x1093b16f280d0,0x1c5189006c081,0x8d128a303c2e,0x831340573c2a,0x20f61c062ad09,0x830a8ad03c4e],[]),
(0x9261801123093146660024ce00968d,[0x1ee2a987080c9,0x1257182c53da0,0xcc4944e79da0,0xa9600ce7a9a1,0x241c1ea3890b],[]),
(0x92618011230931466600245e01168d,[0x16a21d100046f,0x1f05048302ce8,0xe85c1e322822,0x1cf3a98502426],[]),
(0xa419001a54154306006d08c067fc00,[0xa67ad8704128,0x1093c1ec580a6,0x18b49cb03200f],[0x41ee6b16a4a0e430c4101414c44d0]),
(0xa4c1003a4614633000e98e00ec61f8,[0x4a08da7499c0,0xc71b40e0a04a,0x61135ca618e0,0x436840a724e6,0xee3354200c28,0xc7539eb6a002,0x4133803540ed,0x221b8e603550,0x1463b4230384f,0xc03b56853dc3,0x437040a6a4e6,0x14368402325c7,0x1ae1980752041,0x1a238403730ca,0x14330402724ed],[0x41ee6b16a4a0e62904100c0d4002f,0x41ee6b16a4a062398a101014c006b,0x41ee6b16a4a0e629061008144022b,0x316d5250e83c62390202981500269,0x41ee5250d62ce629061008144102b,0x316d741ea4a062390202981501069,0x41ee6b16a4a062398a1010150120b,0x250a741ed62cc7288201901441229,0x250a741ed62ce629061008144202b,0x41ee6b16a4a062390202981502069,0x316d741ea4a062398a1010150220b,0x41ee5250d62cc7288201901442229,0x316d5250e83c62398a1010150300b,0x41ee6b16a4a0c7288201901443029,0x41ee6b16a4a0623902029814c3209,0x41ee6b16a4a0c728c410100d43228]),
(0xa4c1003a4614633000e98e00ec50f8,[0x221a8ee499a0,0x1cd09c061a04a,0x1aa09c061bc4e,0x1ca09c061ac4d,0x4d38403331ca,0x1c2184ea819a0,0x63a90b6b9e2,0x411b54e618e0,0x4a68403324ee,0x4e384033414d,0xc07a14d238eb,0x1cd098670204a,0xe67356053d02,0x1c7128066ac23,0xed0b80652043,0xee329a100c4b,0xea134061bc2e,0xed3284e00c2f,0x1ee5a146234e5,0x1804c1e512081,0x98316513c81,0x2004b1640a0a2],[0x41ee6b16a4a0e629061008154002b,0x41ee6b16a4a0e629061008158012b,0x41ee6b16a4a0e629061008160022b,0x3e0c7296d1984829d210100740323,0x41ee5250d62ce629061008158082b,0x41ee5250d62ce629061008160102b,0x250a741ed62cc7284021901481229,0x41ee6b16a4a0e6290610081881254,0x3e0c68cce52c4829d210100741823,0x250a741ed62ce629061008160202b,0x41ee5250d62cc7284021901482229,0x316d741ea4a0e6290610081882254,0x41ee6b16a4a0c7284021901483029,0x316d5250e83ce6290610081883054,0x41ee6b16a4a0e6290610081d83214,0x41ee6b16a4a0c728c410100d83228,0x250a741ed62ce629061008158802b,0xccd63e0e52c4829d21010074a023]),
(0xa461021a431433180868cb0878331e,[0x415352773005,0x226b9872c00a,0x5519ae5a04f,0x2096006412ce1,0x3241e84b167,0x4172a073240d,0xc5039eb12901,0x1cf5a145234c3,0x83641e83ac09,0xa66a90f72c01,0x838250b63c07,0x12c3806413e01,0x1ae114063a02a,0x74c1422382c,0x14d114063bc2e,0xc56b9e052d02,0x10a7ada5238c3,0xa6539eb0a002,0xc50356f0a902,0x646250f3ac10,0xa60290f0b562],[0x41ee6b16a4a0473148100c0d80057,0x41ee6b16a4a0e62906100815c0117,0x41ee6b16a4a007314831041480255,0x41ee6b16a4a0e6290620801640315,0x41ee5250d62ce62906100815c0817,0x41ee6b16a4a0e628c4101016c0913,0x41ee5250d62c07314831041481055,0x41ee6b16a4a0e1018a41881741245,0x250a741ed62c66394410101601254,0x41ee5250d62ce6290620801641815,0x250a741ed62c07314831041482055,0x316d741ea4a0e1018a41881742245,0x41ee5250d62c66394410101602254,0x316d5250e83ce1018a41881743045,0x41ee6b16a4a066394410101603054,0x41ee6b16a4a0e3118a10101b03244,0x250a741ed62ce62906100815c8017,0x316d741ea4a0e628c4101016c8113,0x316d5250e83ce628c4101016c8813,0x250a741ed62ce629062080164a015]),
(0xa461021a43143318086ccf0060331e,[0x1a60940a3bc4e,0xce6942238148,0xce1140a3ada1,0x1c60940a3ac4d,0xc57356013d0a,0xc50b40a73c47],[0x41ee6b16a4a0e3118a101016800f4]),
(0x660138020c108e60018438c47603c0,[0x8f60e060044d,0x30309ec59060],[]),
(0x9261801123093142e600245e01328d,[0x1cf298ea4802c,0x1071ad440820f,0x1071848a03e0b,0x241ad4f38110],[]),
(0x92318101218919436302045b1045a9,[0x14b0be0300907,0x1cf22985004e9,0x14b7882704068,0x1f00a0ea0086b,0x411a970400ef],[0x41ee1b58b52500398a40881484245,0x39f03b1ab4a90120cc510015c4251]),
(0x9261801123092546660024ce0132c6,[0x12733dca2840c,0xef02986204a3],[0x41ee0b58b52507314831001544249,0x41ee6b16a4a0e6290620801704261]),
(0x920781012609614a60620548701cf8,[0x835a0e57aa00,0x1ee088ea60069,0x1072a96378204,0x18a4888f09c0e],[0x41ee2358b525073144100c1744254]),
(0x9261801123092546660024cc2132c6,[0x16a23e01400e3,0x1277942c538c0,0xcc724050bda2,0x127299cc505af,0xce624050a9a2],[0x41ee0b58b52507314831001584249,0x41ee6b16a4a0e6290620801784261]),
(0x92618011230925466600249e0132c6,[0x16a09d1078c80,0xe823e0b0046a,0x16a0c1e838c80,0x1f058c2402907],[0x41ee0b58b52507314831001604249,0x39f002d8a424e4198a20b41784261])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_7 : OK 16 L17.flatten (d16_0_7.map (fun x => x.1)) := bat_ok (by decide) d16_0_7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_8 : List (ℕ × List ℕ × List ℕ) := [
(0x660138220c10b262006488351183c0,[0x4123c70020cc,0x4130df00208a,0x417c0c440d80],[]),
(0x49f1043a4032603040fe0180039df8,[0x18d129301bc20,0xeb2a1e672480,0x626a92173200,0x430c1096818a],[]),
(0x920781012509614c60624548700cf8,[0x20f2ad4718088,0x16880c8503ccd,0x12713dca0102c,0x2238183535ee,0xe68006b230ae,0x1ee124ea61020,0xa88106b03cca],[0x41ee6b16a4a0e62906208017c4055,0x41ee6b16a4a0e6290610081804454]),
(0x660338020c10c26000a468845492a1,[0x221b1cd79120,0x1a50bd2341d80,0xcd604444bc0a,0x407b0ed22470,0x411a5ec719a0,0x53302978d50],[]),
(0x9261801123093546660024dc2132c4,[0xe153e0432c60,0x14b1be0701028,0x1ee3298749420,0x16a20cf078028,0x20f20ceb50028,0x6482d4103ce8],[]),
(0x92318109218919436302146b10e1a9,[0x1a16256672005,0xc1821cd5a403,0xc15c18d43803,0x85731476bc09,0x62441ea59c06,0xa44b14f69c0e,0x80724ea63cad,0x280d0b3bcca,0x6082d4233ce8,0x435c1e742806,0x253e0822c67,0x479d251398a,0x52314f69d2e,0xa4724ea6bc0c,0x435a0ef32810,0x1c561029029a7,0x16a79d0324045,0xc14412d1b80b,0xd05802d13903,0x1c9600a4329a1,0xae4902c01daa,0x1634083001ccf,0xe97a98513883,0x14b10d2acce,0x1c960085329a1,0xc06860848d6e,0xc00adcd1c188,0xc00a18d1ad30,0x14c79d241b8a2,0x1a0098a9831cb,0xd0a6062b90c,0xd0b1062a56e,0x4382d4733c08,0x10753e032ac44,0x43820ea5bc06,0xa96102e7a9a0],[0x41ee6b16a4a0e6290620801840055,0x41ee6b16a4a0e62906208018c0195,0x41ee6b16a4a0e62906208019401aa,0x41ee6a50762d46290620801840215,0x20e96ba0f62d46214430041840255,0x41ee6b16a4a0e6290620801980295,0x39f032d8a424ed188a40801980315,0x41ee6a50762d46290620801980455,0x39f0321275b14d188a40801980855,0x41ee6b16a4a0e6290620801a80925,0x24e8041cf5b142190c1694178092a,0x41ee6a50762d462906208018c0c15,0x41ee6a50762d46290620801940c2a,0x41ee6b16a4a0e031483104170102a,0x41ee6b16a4a0e03148310417810aa,0x39f002d8a424ed20cc5104178112a,0x39f032d8a424ed188a4080194118a,0x41ee6a50762d4031483104178142a,0x20e913a0f62d4030464694178148a,0x39f032d8a424ed188a40801a81491,0x39f0021275b14d20cc5104178182a,0x39f0321275b14d188a40801941c0a,0x24e8341cf5b14d188a40801982055,0x2d4c6ba0f4a0e6290620801a82125,0x39f0021275b142190c1694178212a,0x24e832d8a839ed188a40801982215,0x41ee6b16a4a0e61048500c17c2305,0x2d4c6a507741e6290620801a82825,0x39f002d8a424e2190c1694178282a,0x41ee6a50762d461048500c17c2845,0x24e8041cf5b14d20cc5104178302a,0x20e96ba0f62d46290620801844015,0x41ee6a50762d46214430041844055,0x2d4c6ba0f4a0e6290620801984095,0x314b341cf424ed188a40801984115,0x41ee6b16a4a0e6214430041844215,0x2d4c6a507741e6290620801984415,0x314b341cf424ed2144100c17c4491,0x314b32127839ed188a40801984815,0x2d4c6ba0f4a0e61048500c17c4905,0x20e96ba0f62d46290620801988055,0x20e96b16a741e6290620801988215,0x39f032d8a424ed2144100c17c8291,0x39f0321275b14d2144100c17c8451,0x20e96ba0f62d4031483104178902a,0x41ee1250762d4030464694178908a,0x314b341cf424ed188a40801a89091,0x41ee1316a4a0e030464694178940a,0x314b32127839ed188a40801a89411,0x20e96ba0f62d462906208018ca015,0x20e96ba0f62d4629062080194a02a,0x24e8341cf5b14d188a4080194b00a]),
(0x9219818120c90d41e183053b90301e,[0x8e60c092a9a7,0x162804082bcc7,0x22441ea31c0b,0x20b095063b440,0x83638093a9a5,0x4182d4743ca6,0x644b9ea61c0d,0x64639e76a8a9,0xd00150272c2d,0x415c0083a8c5,0x18d015233388b],[]),
(0x6601380a0c10c661808c48a61412ac,[0x1620c1c8010e6,0x1eb1400731504],[]),
(0x660338020c10c26100ac48a61492e4,[0x820a14e7ada0,0x10a7056469849,0x20d43c043b043,0x1a60a9e24900c],[]),
(0x660130220c10e264006c80f29190c0,[0x413218f03604,0x1189aa83984],[]),
(0x92618011214931466600345e01328c,[0x1071ad4f08090,0x20f1ad4401d01,0x1f021d030054b,0x2e334e0640a2,0xce0314511d2d],[0x41ee6b16a4a0e6290620801904055,0x41ee6b16a4a0e6290620801a04c41]),
(0x9261801923093146660034ce01b2c6,[0x415c18d23808,0x224412d5b804,0x12c698050bdc2,0xc5731476bc09,0xc54b9ea69c0c,0x4d6256172006,0xa6624ef7280d,0xce61429029a7,0x2282dcd23008,0xc97142c03daa,0x53bdc61a58a,0x1864942e79da0,0x12e6980512981,0x8b441e311c01,0x12e680a612981,0x1a008926831c8,0x905a0e30a802,0xa17192c3bdaa,0x18e4980509da2,0xd105865b930,0x1a00a56272186,0x85c1e30a882,0x88041e30ad42,0x209711a21a02a,0x20442d4311c01,0x10402d43141e1],[0x41ee6b16a4a0e62906100819c012b,0x41ee6b16a4a0e6290620801a40329,0x41ee6a50762d462906100819c082b,0x41ee6a50762d46290620801a40869,0x8a47296c6a1233bcc1040174090b,0x41ee6b16a4a0e6290610081b41114,0x41ee6b16a4a0e6290610081b81194,0x250a1ba0f6b167110a10181581494,0x41ee6a50762d46290610081b41814,0x29093c1cf635632184101415c1914,0x41ee6a50762d46290610081b81c14,0x20e96ba0f62d462906100819c202b,0x20e96ba0f62d46290620801a42069,0x2d8a710456a1233bcc1040174210b,0x20e96b16a741e6290620801a42229,0x41ee6b16a4a0e6290620041902309,0x2d8a73509208a33bcc1040174280b,0x41ee6a50762d46290620041902849,0x39f0131ab4a90429c610180d82914,0x20e96ba0f62d46290610081b43014,0x39f03a548635632184101415c3114,0x39f03b1ab4a9032184101415c3814,0x2d4c6ba0f4a0e6290620801a44129,0x2d4c6a507741e6290620801a44829,0x2d4c6ba0f4a0e6290620041904909,0x41ee1a9286b167110a10181589094,0x41ee1b58b52507110a10181589414,0x20e96ba0f62d46290610081b8b014])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_8 : OK 16 L17.flatten (d16_0_8.map (fun x => x.1)) := bat_ok (by decide) d16_0_8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_9 : List (ℕ × List ℕ × List ℕ) := [
(0x9261801923093146660034ce01968c,[0x12d088ae01988,0x1cc2982d38920,0x1c93144c505a0,0x1893144e785a0,0x1ac104ce59520,0x5331476b9e9,0x66152e7a9a7,0x1cd104c981580,0x1cc6982511d20,0x18e6944609d20,0x12e6982502982,0x12e614460a9a0,0xe820ccf8154b,0xa07a9861b927,0xc053dc9230a7,0x1896982513dc0,0x12c714460bda0,0x262b989389aa,0x16a190a7419f0,0x45724e60a98d,0x1aa4b9022c026,0x10782d440bc62,0x1273148f60d4e,0xb820e313c8d,0xb820e46bc61,0x85c1e46a862,0x10082d436bc81,0xc16144d7b927,0x456182d3b92f,0x1f01902b3890a,0x262a5cd7898a,0xa2325cd7858a,0x1042d4411c6d,0x1042d4369c81,0x10190283896a],[0x41ee6b16a4a0e6290620801ac0115,0x41ee6b16a4a0e530c811001ac012a,0x3e09338e86848010d656281a00195,0x3e09338e86848202c6c2a81a001aa,0x41ee6b16a4a0e6290620801bc0315,0x41ee6b16a4a0e530c811001bc032a,0x41ee6b16a4a0e6290620801c00391,0x41ee6b16a4a0e530c811001c003a2,0x41ee6a50762d46290620801ac0815,0x41ee6a50762d4530c811001ac082a,0x41ee6a50762d46290620801bc0855,0x41ee6a50762d4530c811001bc086a,0x41ee6b16a4a0e6290620801d40915,0x41ee6b16a4a0e530c811001d4092a,0x3e093342471d0010d656281a00c15,0x3e093342471d0202c6c2a81a00c2a,0x41ee6a50762d46290620801c00c51,0x41ee6a50762d4530c811001c00c62,0x3e0c1394b68cc0414e90900701191,0x3e0c1394b68cc801ca149007011a2,0x3e0c1346672960414e90900701c11,0x3e0c134667296801ca14900701c22,0x20e96ba0f62d46290620801ac2015,0x20e96ba0f62d4530c811001ac202a,0x20e96ba0f62d46290620801bc2055,0x20e96ba0f62d4530c811001bc206a,0x2d4c6ba0f4a0e6290620801d42115,0x2d4c6ba0f4a0e530c811001d4212a,0x20e96b16a741e6290620801bc2215,0x20e96b16a741e530c811001bc222a,0x2d4c6a507741e6290620801d42815,0x2d4c6a507741e530c811001d4282a,0x2d4c6ba0f4a0e6290620801bc4115,0x2d4c6ba0f4a0e530c811001bc412a,0x2d4c6ba0f4a0e6290620801c04191,0x2d4c6ba0f4a0e530c811001c041a2,0x2d4c6a507741e6290620801bc4815,0x2d4c6a507741e530c811001bc482a,0x2d4c6a507741e6290620801c04c11,0x2d4c6a507741e530c811001c04c22,0x48d325f071d0010d656281a0a015,0x48d325f071d0202c6c2a81a0a02a,0x20e96ba0f62d46290620801c0a051,0x20e96ba0f62d4530c811001c0a062,0x20e96b16a741e6290620801c0a211,0x20e96b16a741e530c811001c0a222,0xccd131f072960414e9090070b011,0xccd131f07296801ca1490070b022]),
(0xa071180121d11f9c0008747f001df8,[0x1f059d021b020,0xa64b56403d4e],[]),
(0x9261801923093146660034de213284,[0x1c66144d08127,0x1864944e005af,0x1cc334e510029,0xcc714093bda1,0xae618093a9a1,0x1c60944d02587,0xac718090bda7,0x1c6614093a9a1,0x1a7088a65b1d0],[0x41ee6b16a4a0e6290620801c40855,0x41ee6b16a4a0e6290620801c80869,0x41ee6b16a4a0e6290620801cc0c51,0x41ee6b16a4a0e6290620801d01015,0x2d4c6ba0f4a0e6290620801c42055,0x2d4c6ba0f4a0e6290620801c82069,0x41ee6a50762d46290620041a02849,0x2d4c6ba0f4a0e6290620801cca051]),
(0x19f1163c4e330103a0f38c00001df8,[0x856190778169,0x620c10e68149,0x62539b040027,0xa662d2f38088,0x43505b03a40e,0x43684e84b950,0xa6231a9401eb],[]),
(0x526196010214c36000c36c62340629,[0x6c139e5004cd,0x1d019d0d0a840,0xed43a030044a,0xcc13dc502464,0x602b0e20b5cf],[]),
(0x3ce130787c063cc7b018000007bfc0,[0x640894b481d0,0x8208e097010b,0x640b9305804a,0x8270c2a82160],[]),
(0x526196010214c36000a36c66148271,[0x1a313a08604e0,0x1861bdc50a440,0x1862b9e348440,0xe8141cd5a860,0x1cf28d2c10406],[]),
(0x8331300211f860c008e27474fc01f8,[0x627b1a1040c7,0x85720c903d6a,0x623b581019f0,0x4303e0c69cc1],[]),
(0x8361300203f8c0c001e4c0f981bfc0,[0x1f01904c3802d,0x126415cb01d4f,0x64141ec01c2d,0x22641e30348a,0xc559d0903dcc,0x1265a0e503dca,0x20f20c0d61c41],[]),
(0x80f1300241f9800c20e87e03039df8,[0x626a1210320f,0x43625010360f,0x436a50f83020,0x12878c226c180,0x624b5900202f],[]),
(0x83c1300205fe003002e0f171ebbe00,[0x43835842bc20,0x1ac1be0500444,0x41190af03590,0x6209490031af,0x432c1e1611a0,0xe95a08033dca],[]),
(0x523193010094633010a98e004514ec,[0x1a143a0762860,0x67721412c1a0,0x2560dc079d28,0x1a309d8853810],[]),
(0xa00f3002462260302f0f8870039df8,[0x16208daa401cc,0x1f0310082b0e9,0xe64be050208d],[]),
(0xa131180211d11e4c60047274fc01f8,[0x1f00886b380cc,0x4309cd07b160,0x433c1e161960,0x625c1e603027],[]),
(0x523193010094633010a98e0045d0e4,[0x14838ccd70600,0x666c1c850027],[]),
(0xa00f3002462600302f1e0073039df8,[0x43431c10296f,0xc72be090208d,0x16208dca601a8,0x20f39109030c5],[]),
(0xa131180211d11e4c60047278f061f8,[0x6279ccc5c020,0x6261ccf02c30,0x18b0c1e3300e2,0x1a8714c04bd44,0x623b1700182f,0x6259ccf03030],[]),
(0x523193010094633010298e0045d0e6,[0x109639e3080a4,0x1cf2a12c20460,0x109239ec08ca0,0xc369c0a42dd0,0x836140f72d09,0x184784a84b802,0x1466820272c27],[]),
(0x8c31030221f9800c20e87f80039df8,[0x628358803c29,0x18d08c5078109],[]),
(0xa431030241d41f0c0c08798c039df8,[0x4342d900242f,0x62641e102d09,0x42a90b3bdcd,0x628212b63c20,0x434b1617a200,0x430c1e802d89],[]),
(0x523193010094633010a98e0041d0ec,[0x12870c850bd80,0x20e3986d00548,0x10a6ba03004e6,0xe11b5504180e],[]),
(0x8c610602433b001801f0c031e7bfc0,[0x18d1892478201,0x416c1e30308e,0x1f06102303449,0x10b32927030ae,0x20f2092d0806c],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_9 : OK 16 L17.flatten (d16_0_9.map (fun x => x.1)) := bat_ok (by decide) d16_0_9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_10 : List (ℕ × List ℕ × List ℕ) := [
(0xa131180211d09e4c60047274fc01f8,[0x4332d8179e00,0x18b79cc204023,0x628316603c27,0x41198ef03170,0x1a8225e051cae],[]),
(0x80f10c0281e7800c73060070e39df8,[0x43629700342f,0x625b581029f0],[]),
(0xa00f0c030628603040f8078f039df8,[0x1f021d853014b,0x624b58173d00,0x14b21d85301f0,0x20f2296c380a6],[]),
(0xa071060241d41e1c181f8000e39df8,[0x16c08de250130,0xc54392402ced],[]),
(0xa071180211d11e1c6008747f001df8,[0x623ad810220f,0x43620ef82c20,0x1f03b16012061,0x6242d8101e0f,0x6259d0f83020,0x623be0b62020],[]),
(0xa4610e0203d03f183810c031e7bfc0,[0x227ad840406a,0x64641e14ac40,0x1c55190d024eb,0x1076a54e618a0,0x1c849ca6829a0,0x1a5519077a5c0,0x1c64292502da7,0x1a872547030c5,0x10d31c09531c5,0x1c64140a4aced,0xc54340a73ce9,0x237ad8434045,0x23641e442c47,0xcd4140a4bcee,0x10d31c09530ae,0x10e29c096c0ca,0x221ad8f82880,0x222016f8286c,0x149314e87b9ab,0x22201eb8286c,0xa5bdc50b4c2,0x641020c5a42f],[0x20cc3b9ab504052260313c0ac0534,0x1907635ca5948100c4983c0ac0ac1,0x41ee6b16a4a0e6290620802281055,0x316d741ea4a0e6290620802282055,0x3e0c729684840d1148730c0743015,0x41ee62d494344101cc520c0743045,0x39a7620cb504052260313c0ac4134,0x35cc3990a5948100c4983c0ac82c1]),
(0xa0e11c0203d83f38300000f1e7bfc0,[0xc74140d73d2a,0xc72a56e4014d,0x8280d6103d4c],[]),
(0x8c610e0203fb009801f0c031e7bfc0,[0x4163e040346a,0x836c1e14b040,0xc54b9670290d,0xe852cae624c0,0xe84b8c502970,0xcb2a9277a1c0,0xe87292b030a6,0xc53a54e03568,0x57196a4bd0d,0xe82ac0a730c9,0xc55b80953507,0x236be042b046,0x23831a243c87,0xc542c0a4bdc7,0xe832c0a4b1c5,0x64135907a420,0xe85b809540c5,0x22231af02870,0x41181ec6a890,0x2223e0c6a860],[0x41ee6b16a4a0e6290620802040455,0x31ab7c1c9520e6288241802042055,0x41ee6b16a48408398a41882682415,0x358e83d6a4a0e1018a41882682445]),
(0xa0710e0281d41e9c181f8000e39df8,[0x430ad8a4c1e0,0x1c52190d580e9,0xc54100d4bcee,0xa4498e85b40e,0x620c1ea4818b],[]),
(0x5231930100d4633010898e006554ac,[0x1851bdc809009,0x20a684c21ac07,0x2012db049d4f,0x12f2848b1880c,0x18578c880b809,0x1a750cce0a010,0x140385c35a5b0,0x60415a7785cc,0x60434ac805c7,0x1890144f71023,0x200385035bdaa,0xf60503140a9],[0x41ee6b16a4a0e6290620801e00055,0x41ee6b16a4a0e6290620801e400d5,0x41ee6b16a4a0e6290620801e80155,0x3e0e63569520a4398620801e80255,0x358b83dc728946490281801e00305,0x358b83dc728946490281801e40307,0x358b83dc728946490281801e80315,0x31ab7c1c538924518281801e80345,0x41ee6b16a4a0e6290620801ec0451,0x41ee6b16a4a0c72140110c1e00455,0x358b5250728a067902e1801e40705,0x358b5250728a067902e1801e80b05,0x31ab4a905389e48182e1801e81305,0x41ee3944a4a1a66106b0801ec1803,0x41ee3944a4a1a66106b0801e01805,0x41ee3102a4a1a76140b10c1e01807,0x41ee3944a4a1a66106b0801e41885,0x41ee3944a4a1a66106b0801e81905,0x3e0e29c49521846986b0801e81a05,0x29286b1707b8e6290620801e42055,0x358b83dc728946490281801ec2304,0x358b83dc6205474944800c1e02305,0x2928394507b9a66106b0801e43805,0x29286b1707b8e6290620801e84055,0x2928394507b9a66106b0801e85805,0x25486356f838a4398620801e88055,0x254829c4f839846986b0801e89805,0x1ca283dcd62d46490281801e0c005,0x1ca283dcd62d46490281801e4c007,0x1ca283dcd62d46490281801e8c015,0x14e27c1cc6ad24518281801e8c045,0x1ca283dcd62d46490281801ecc084,0x188183dcd62d474944800c1e0c085,0x1ca25250d62e067902e1801e4c405,0x1ca25250d62e067902e1801e8c805,0x14e24a90c6ade48182e1801e8d005]),
(0x5231930100d4633010898e0065d0e6,[0x22829eb3240d,0x41224cb7a80c,0x18f490650a002,0xcd541c70a002,0x227920b4980c,0x1a68290713801,0x8c7a5050b802,0x1486c1c710cc1,0x83625050b9e2,0x20d0290711861,0x12c03dc509062,0x16d8186712901,0x18403dc512501,0x20d018670a902,0x1cf610650a502,0x415412b33c0d,0x224bd4b64004,0x223408b53c0d,0x18b23dc50a122,0x14d01867141c1,0x8c025050bdc2,0x1483b5661860e,0x836142f42d2e,0x1cf2250508d8b,0x1ab341ca10ce1,0x32b0ee4b50f,0x14d041c711861,0x18f0250511061,0x8615ae21c6f,0xcd041c70a902,0x1ec0106512501,0x20124cb7a88c,0x20589507b4c9,0x1c040ccd2a8ec,0x1483986d73205,0x1287106c3bda5,0xcd029070c1c2,0x1890106513dc1],[0x29286b1707b8e6290620041e400a9,0x29286b16620cf02bdc20041e40305,0x41ee6b16a4a0e6290610081f00450,0x41ee6b16a4a0e6290610081f40454,0x41ee6b16a4a0e6290610081f80458,0x3e0e63569520a4398610081f80470,0x41ee6b16a4a0e6290610082080478,0x41ee6b16620cea2a5010081f404d0,0x358b83dc8309474948100c21404d8,0x31ab7c1c64092551c8100c21404f0,0x41ee6b16620cea2a5010081f80550,0x358b83dc7291484984100c2140554,0x41ee6b16a4a0e6290610082300558,0x3e0e6356430ca93a9010081f80650,0x31ab7c1c5391265204100c2140654,0x3e0e63569520a4398610082300670,0x41ee6b16620cea2a5010082080750,0x3d903212a72c822b4e100c084082b,0x41ee6b16a4a0e62906208024408a9,0x3d903212269c8a2b96100c0840b03,0x41ee6b16620cea2a5020802440b05,0x31f04192e52cad208e100c084102b,0x3e0e63569520a43986208024410a9,0x31f04192d11cae2296100c0841303,0x3e0e6356430ca93a9020802441305,0x41ee6b16a4a0e6290610082481803,0x41ee6b16a4a0e62906208024c1805,0x41ee6b16a4a0e629061008250180b,0x3e0e63569520a4398610082501823,0x41ee6b16620cea2a50208024c1881,0x1883394507b9aa6250b00424c1885,0x41ee6b16a4a0e6290620802541889,0x3e0e63569520a43986208025418a1,0x41ee6b16620cea2a5010082501903,0x41ee6b16620cea2a5020802541905,0x3e0e6356430ca93a9010082501a03,0x3e0e6356430ca93a9020802541a05,0x41ee6b16a4a0e6290620041e42029,0x41ee6b16a4a0e6290620041e020a9,0x41ee6b16620cea2a5020041e42301,0x41ee6b16620cea2a5020041e02305,0x18836b1707b8ea2a5010081f42450,0x20c283dcd62d474948100c2142458,0x19027c1cc6ad2551c8100c2142470,0x20c283dc72914d4b16100c2142550,0x19027c1c53912c5356100c2142650,0x29286b1707b8e6290620802442829,0x29286b16620cf02bdc20802442b01,0x25486356f838a4398620802443029,0x25486356430caf3c1c20802443301,0x18836b1707b8ea2a50208024c3801,0x41ee3944620daa6250b00424c3805,0x29286b1707b8e6290620802543809,0x25486356f838a4398620802543821,0x41ee3944a4a1a66106b00424c3881,0x29286b16620cf02bdc20802543901,0x25486356430caf3c1c20802543a01,0x18836b1707b8ea2a5010081f84450,0x1ca483dcd62d484984100c2144454,0x29286b1707b8e6290610082304458,0x1ca483dc83094d4b16100c21444d0,0x29286b16620cf02bdc10082304550,0x18836b1707b8ea2a5010082505803,0x18836b1707b8ea2a5020802545805,0x18836b16a4a0f02bdc20802545881,0x10c36356f838a93a9010081f88450,0x14e47c1cc6ad265204100c2148454,0x25486356f838a4398610082308470,0x14e47c1c64092c5356100c21484d0,0x25486356430caf3c1c10082308650,0x10c36356f838a93a9010082509803,0x10c36356f838a93a9020802549805,0x10c363569520af3c1c20802549881,0x18836b16a4a0f02bdc20041e4c005,0x18836b1707b8ea2a5020041e4c081,0x18836b1707b8ea2a5020041e0c085,0x18836b1707b8ea2a501008208c450,0x9a73212f6408a2b96100c084c803,0x18836b1707b8ea2a502080244c805,0x18836b16a4a0f02bdc2080244c881,0x34474192c7c0ae2296100c084d003,0x10c36356f838a93a902080244d005,0x10c363569520af3c1c2080244d081])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_10 : OK 16 L17.flatten (d16_0_10.map (fun x => x.1)) := bat_ok (by decide) d16_0_10 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_11 : List (ℕ × List ℕ × List ℕ) := [
(0x5261960100d4c3600183ccc61180de,[0x11069c4a22c03,0xcf6144922c03,0x64700e8641a6,0x225812f830c8,0x83039e6430a7,0x2202d8943cca,0x227ad89828c0,0x646ba070150c,0x1861bdc512481,0x2080b56a19c44,0x83615ae31c0f,0x22829eb4240d,0x1cf614261ad24,0x16c3246513dc1,0x1e6014491b164,0x642b9ec034c7,0x224ad8f040ca,0x10d02887141c1,0x66144f72d24,0x833b4ae43010,0x6624850b9e2,0xc06144922de3,0x415412b43c0d,0x20801c4a1b564,0x1ab541223bc28,0x18b488af540c1,0x186024850bdc2],[0x41ee6b16a4a0e6290610081fc0454,0x41ee6b16a4a0e628c41010200045c,0x29286b166240ef28c201381e404a5,0x41ee6b16a4a0e628c4101020c04ac,0x41ee6b16a4a0e62906208021c1805,0x358b83dc72a1464840311020c20a3,0x358b525072c0cf200430b81e420a5,0x358b83dc72a146484041881fc2301,0x358b83dc72a146484031102002303,0x1ca483dcd62166504031242242450,0x41ee4188a4b4ec28c4102c20c24a0,0x1ca483dcd62166504031242382550,0x14e47c1cc69948584031242382650,0x41ee3948b521a660c410242242700,0x41ee3948b521a660c410242382710,0x3e0e29c8a5998868c410242382740,0x41ee3948a4a1a66040b10c2182b01,0x3e0e29c89519886840b10c2183301,0x1ca483dcd62166504031242583803,0x41ee3944a4a1a660c8b00421c3805,0x1ca483dcd621464ac4100c2184454,0x41ee6b16a4a0e6290620802705805,0x14e47c1cc6992852c4100c2188454,0x3e0e63569518a8390620802709805,0x358b83dc72a1464882418021cc005,0x1ca283dcd621464ac0320421cc405,0x41ee3948b521a660c41024258c40c,0x358b83dc72a14648824180270c805,0x31ab7c1c53992850824180270d005]),
(0x526196010114c36000633c32941238,[0x4163da334005,0x413150e79c0c,0xcc039e909482,0x227960361c06],[]),
(0x523193010114633010298e004514ec,[0x1a11a14763a00,0xc153a0d020e2,0x16a04c83dc7,0x1c36840a424ec],[]),
(0x526196010314c36000637c76140218,[0x36088f6c0c1,0x32896f0c0c7],[0x358b83dc72a1464904100c1fc0057,0x358b83dc7299444a04100c1f400a7,0x358b524872a2067b84100c1fc1807,0x41ee6b16a4a0e629061008210c007]),
(0x526196010114c36000637c76140238,[0x4d184e863a00,0x412b86c034c7,0x41034cc80dc8,0x6e130e0095a6,0x2230dcc034af],[]),
(0x526196010314c36000627c76140318,[0x4140dcd830e0,0x6e0890d300ec,0x1860946f72440,0x606c18143c44,0x1a2184e863a00,0x413b86d03105],[0x41ee6b16a4a0e62906100821400a7,0x41ee6b16a4a0e6290610082181807,0x41ee6b16a4a0e629061008220c007]),
(0x54c1ac0001899ac30f1986082005a9,[0xad23a090050c,0x286a40b28dd0,0x1cf2b0e122806,0x81700ac6bce9,0xe623dcc028a2,0xc761140289cf],[]),
(0x526196000314c36000e33c36160318,[0x41734cc40c07,0xcf60ca220029,0x416c18343c07,0x20e3810d5082b,0x227018543cc7],[]),
(0x54c1ac000509e2cc0c7836088010f8,[0xc33bc222818a,0x1cf31c412018a,0x22434c04b1d0,0x606c1814bc4b],[]),
(0x5461a60040c8ce61a79cc00618001e,[0x644b0a6039ed],[0x41ee6b16a4a0e628c41010224015c,0x41ee6b16a49cc520c4102022c190c,0x41ee6b16a49cc520c41020234c10c]),
(0x523193010114673090498e008c5833,[0x1ee6212500444,0x109639e510480,0x1287104503d81,0xa4785885b809,0x185788884b803,0x1476820332c4e,0xea3020b68c2e],[0x3a0f28c4c5a8c9220270341d02093,0x41cf1944b62888324270341d020c3]),
(0x5419a180500e32d809e73038603300,[0x2221dcc0346f,0x227348c31c05,0xee10026634a3],[]),
(0x523193010154633010499e108c5831,[0x103835e00b047,0x1e51b16149002,0xa023dcc5a501,0x12028dc25a98f,0xe06a87072c46,0x6385c8591b0,0x1a7441c232801,0x1e52052b40c0c,0x1e548c8b1040c,0x1852212e0880f,0xea6820372c46],[0x41ee6b16a4a0e62906208023c1805,0x358b83dc620cea2a50110023cc082]),
(0x5461a60040c8cce1a79cc00618001e,[0xf04a083081a2,0xc523dcc4a860,0x64835e043127],[0x41ee6b16a4a0e628c41010238015c,0x41ee6b16a49cc520c41020240c10c]),
(0x54c1ac0001c99ec38f19860c0001f8,[0x221814641de9,0x10982cad1b802,0xe67a8ac0b803,0x2200d2b34107,0x85700c74bd8d,0x10082cad1b922,0xc723dcc128a1,0xc03bdcc11543,0x41180c75a9f0,0x12802cad141c3],[0x1ca45a9ac440cf080624b822400b9,0x41ee39549434cc1882022c20020a1,0x358b39549440cf1888103820020a3,0x41ee39549434cc1902012c1fc20a9,0x41ee6b16a4a0a41882039825c20e1,0x3e0e6354b291281882039825c21a1,0x41ee6b16a398a41882042422c2601,0x41ee6b16a398a4189210202642603,0x41e47358b525073144100c26cc007,0x41e85a9ac398a4080624b8234c019]),
(0x5461a60040c4cee1879cc00618001e,[0xe8241cd4ac60,0xa64bc6410181,0x1103a5a40806b],[0x1ca45a9ac4a20678403138238015c,0x41e85a9ac49cc520403138240c10c]),
(0xd0c0803d060e02cc0ce7867ce001f8,[0x6261d4e68026,0x4c08ced500ce,0x61688ec038d0,0x1863b9a178860,0x2238c8d740cc,0x626040a3c1c6,0x433840d640ce,0x23608c7501ae,0x6c11d4e3002d,0x85781693c106,0x416194e6a067,0x1811194e6a067,0x1097808b540ae,0x857a00b34127,0xa403e093a166],[0x20cb51d2f188a4834206380ac2069]),
(0xc00e81c6301c021c00e3f3f7ff8000,[0x622840d730c4,0x1495be08730e0,0x85335c300450,0x6268485638c0,0xe8641e96ad40,0x1277b16a14101,0xe95c1e82b144,0x61339a203ca4,0x61235c2030c5],[]),
(0x29875819332c3078660c0c0000331e,[0xce2a9a248030,0xc2094e8701aa,0xce5142203530,0x2e508c563520],[]),
(0x5427a0e018098e363078c60a00401e,[0x12c120ae0342f,0x1cc115090342a,0xa87248313401],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_11 : OK 16 L17.flatten (d16_0_11.map (fun x => x.1)) := bat_ok (by decide) d16_0_11 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_12 : List (ℕ × List ℕ × List ℕ) := [
(0x5661ae0000c8ce61878cc0c618001e,[0xc57302a23d23,0xa64a86c13dc1,0x1cd380644b10b,0xa06192a789c4,0x169400226a8ee],[0x41ee6b16a4a0e628c410102582150,0x41ee6b16a4a0e520c410182602170,0x3e0e6354b4948838c4101826021d0,0x41ee6b16a41cc520c410242342700,0x41ee6b16a41cc520c410242402f00,0x3e0e6354b4148730c410242403700,0x41e85a9ac71cc5204031242343900,0x41e85a9ac71cc5204031242403b00,0x3e0852d8d71487304031242403d00]),
(0x523193010114633000498e00c4d873,[0x10a684e672e00,0x2543dc45a580,0x1ee2b10448402,0x18b23d2040c25,0x20e534c112007,0x18b2bd0418409],[]),
(0x523193010114633000698c10cc5c38,[0x1a11894763a00,0xed0c1ca01848,0x14831c0e805ab,0x1c35002d130e9,0x1026841073cec],[]),
(0x44f18a3a2022e30028e87b88001df8,[0x4309e0973580,0x1233882d041cc,0x620c1cd4012c,0x620a51068187,0x620c1c9401ac],[]),
(0x526996210214c36000633c3614021e,[0xcc7148913c61,0xe87356a0c062,0x1cc300221b4a9,0x1a743a0250023,0x1a83ba021802a,0xe86ba021802a,0x2080356a11c81,0x20801c8a13561,0xcf0316911481,0x881c8a0ada2,0x1e60148913161,0x3228c94396d],[0x358b83dc72a1464900110c21c2055,0x358b83dc7299444a00110c24c20a5,0x41ee6b16a4a0e62904100c2102304,0x41ee6b16a4a0e62904100c2202314,0x3e0e63569518a83904100c2202344,0x41ee3948a4a1a662c4100c2202b04,0x3e0e29c89519886ac4100c2203304,0x358b524872a2067b80110c21c3805]),
(0x526396090214c36000c36c66140229,[0x6e3844d03105,0x6e6882761500,0x1c7684430150a,0x6d4082e030f0],[]),
(0xc430630441f1810c10e87f80039df8,[0x62825016bd80,0xee2ad060308a,0x221a5107b580,0x23141ed0212c,0xc722d0e030aa],[]),
(0xc460660403f301182190c031e7bfc0,[0xa64292e5bce0,0x10e32d27530a0,0x3809246bd81,0x64135907a420,0x64141ed62420,0x220359050c8f,0x10e31c09530ab,0x12a298e8781cd,0x221b5845020f,0x10732d2e530a0,0x1c75a0a662540,0x1c6514e80256f],[]),
(0xc430630441f1810c30180780e39df8,[0xe62ad0e0308a,0x430b5907812a,0xee21808530ab,0x430a54f601b0,0xc743a0c2ac04,0x853380853ceb],[]),
(0xc430630441f1810c10f07e03039df8,[0x438250103d8d,0x2312510031af,0x626a1307b020,0x628250d03c2c,0x128188107b1a1,0x624b5900202f,0x22441e3625a6,0x14e395005bcc4,0xaa010e67b96d,0x16601c8a638b0,0x8552de0325c7],[0x39ac83cea32020290624ac0ac9281]),
(0x523193010114633010498c2084d873,[0x10a6ba01100c7,0x2e019846a12a,0x2523dc858189,0x1a7508ce82003,0x10961001719e5,0xa38ccb1260d],[0x358b83dc72910a3242310021420a9,0x41cf2182849d63614405341bc30a1,0x41ee3942620d4d4b1604082543881]),
(0xc460660403f301182180f331e7b300,[0x4d0be0430065,0xc55814e13d01,0x411b58478205,0x64141ed62420,0x83135907a420,0xc502ce813941,0x14e2a1e05a4c7,0x416be0430065,0x10772d2c2c00a,0x140339af3a4a8,0x10702d2c33a0a,0x55994e13d01,0x14e419205bce5,0x226be0433065,0x75ba083258a,0x410358428e06,0x411c1ed6008b,0x2278064331a5,0xca015077b96d,0xab301470b902,0xac59c4170e08,0xc552de0409c7,0x1ab3150714141,0xd0594ea13501],[0x41ee6b16a0a507314831002740433,0x41ee6b16a4a0e6284041882bc9051]),
(0xc430630441f1810c20f0780f039df8,[0x628212103dac,0x430a5107b580,0x62435907a420,0x626a501831e0,0x221a130031af,0x418250d63c66,0x224b5902206f,0xc059ca4625d0,0x1cb3a9802a0c4,0x1ca2ade03a086],[]),
(0xc430630441e3810c10e87f80039df8,[0x430c1ed4012c,0xee2ad060308a,0x624c1e1021ac,0xee298085308b,0xe62ad0e0308a,0x1c5310085bcea,0xe62ad005408e,0x1c7598a40214c,0x855b9aa3bc06],[0x15866adee540833a04102406480e8]),
(0xc130e004118c01a344a98314dc01a9,[0xc82902d7818e,0xc750443035f0,0xac239a800566,0x12151dc0821e3,0x1f050ce233521,0x185435c401961],[]),
(0xc460660403e701182190c031e7bfc0,[0x41235907ac60,0x10e31c09530ab,0x1c6394095bd0a,0x83141e0625a1,0xe832d2e530a0,0xa63b9aa4bd68,0xa63b80953d0b,0x16f5144d30c2e,0x1074ba0c32c05,0xe8338095b0aa,0x1c831c0b2b149,0xa6539077a560,0x10772565640c0],[0x41ee6b16a4a0e62840418827c8451]),
(0xc160e004130c01a641eb0331f9b300,[0x1f05104148067,0x1ae2984158188,0xc50b1ee0204d,0xf1388a32425,0x83129b079c20],[]),
(0xc430630441e3810c10f07e03039df8,[0x430c1ed60128,0x430a50c6820f,0x14e3950023ccb,0x41825036bd8b,0x855a92d73c06,0xc75ba0c2a00a,0x855814e6bce9,0xe6581ca620b0,0x14e21de0320ab,0x8052de5725a7,0xc03ad0c53a05,0x43825016bd80,0x434840f621b0,0x12d13e0328024,0x20c0a12330047,0x62804084bd8d,0x226be032212a,0xc75a98e02085,0x855b9aa03cc7,0x416212373e06,0x145201c76996f,0xe672d0c2c00a],[0x2a0c5bdc83b4c520c410241246118,0xc487c0ae6b0eb3282022427c8129,0x1da87adcc540833144102412482e0,0x41ee6b16a4a0e62904100c2dc8528]),
(0xc130e004118c01a304a91384dc01a9,[0xc82848d7818e,0x2a4be03018ee,0xe680c2013daa,0x1cd2b0040ad06,0x1424c1e3018eb,0x20f1a4ca3b841,0x67906273545],[]),
(0xc130e00410cc01a184e943847a00f8,[0x837190c7b4a0,0xc910d4f83820,0x185235c830d60,0x4149c60835ea,0x1f0124c102867,0x10671404635e3],[]),
(0xc430630441f2010c20e8798c039df8,[0x430a50c7820d,0x43825016bd80,0x853b9aa5bcc0,0x1453100d73ceb,0xaa3b9a403ccb,0x1ac4c0223ac66,0x1ac4c06230027,0x43804086bd89,0x85701467b4e8,0x8a714c70356f],[]),
(0xc130e004118c05a344c98384dc05a9,[0x14978443740e0,0xa85902e03d8d,0x6a141e9004e6,0xac439a409960,0x20f19cca48041,0x1cd2b1e459901,0x67808296bd40,0x1270c1ea0086b,0x6a13e09304e0,0x1687140c0b489],[0x41ee6b16a4a0e6290620802784015,0x39b07a92c59d0610c850042784035,0x358b518a20a46043c9071c1304055,0x358b518a208d2023d1071c1344095,0x250b5082d614e0811c61bc07c4215,0x25107948d7198359c410280704251])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_12 : OK 16 L17.flatten (d16_0_12.map (fun x => x.1)) := bat_ok (by decide) d16_0_12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_13 : List (ℕ × List ℕ × List ℕ) := [
(0xc4606604433301182190c031e7bfc0,[0x3690507b029,0x83135900242f,0x83141ed0242c,0x1ca580a613d01,0x107719802a56a,0xc5521e05a5c7,0x221b5847820a,0x221c1e4601ab,0xb538e80b0c2,0x14e594060bd07,0x22600645be0e,0x10732d20740aa,0x10733920530ab,0x1405b8c513d01,0x140339af588a8,0x6d0be0452445,0x1603ba0c3090a,0x2030b1a45a447,0x1ae5a8c50bce2,0xc5500e87a56d,0x107580a662550,0x1d052ce80b0a2,0x4178064531ae,0x411b5907808a,0xe05a0c5625d0,0x221c1ed6008b,0x5518e87a5cd,0xa63a9205b50e,0xb538c8114e1],[0x41ee6b16a4a0e6290620802982055,0x41ee6b16a4a0e1018a418829c2245,0x358e83d4b48408398a418829c2415,0x41ee6b16a0a507314831002a02603,0x41ee6b16a49483120e10182a428c4,0x358e83d4b48c45220e10182a46034,0x41ee6b16a4a0e3104062902e89241,0x358e83d4b48c48384062902e89411]),
(0xc130e004118c05a344c98384d881a9,[0x81638a803d66,0xc953e0370440,0x10e5848503d89,0xa85902e03d8d,0x1062b1ee69020,0x1f050c4733521,0xc8714040b5ec,0x143141e9304e0,0x433c1ea69920],[0x2d4d608262a460821e43b81344035]),
(0xc130e004118c05a344c98384bc01a9,[0x20f1882648147,0xc953e030082e,0xe90c1e30094b,0x1438082903ce6,0x12713e0300548,0x703882a0192d,0x20f38c2a69922],[0x2d4d6082628d20811e83b81304035,0x3e09518a419c207204c6ac2044225]),
(0xc106e004160c11ac470832369380f8,[0x4e60d0133d60,0x411996c7b5c0,0x1820b9a818166,0x685b8414bd80,0x415a06e03d8d,0xaa23e0900ce6,0x41331ee6a060],[]),
(0xb18120660c080c81c67c00c679b31e,[0xa67a9210404c,0x12a099c278205,0x643b1c06a90b,0x8372d403b208,0x10b69c644b980,0x168235c70246c,0x12a0c1e6700a2,0x41519d02a40f,0x41341e9038aa],[0x41ee6b16a4a0e6284041882800551]),
(0xb18120660c080d80466cc0f679b300,[0x643ac0e6410d,0x10b1b5c70248c,0x41041e671544,0x1cc190e808162,0x140095d07a446,0x835b98780500,0x1076ac6403989,0x100b8ca22443,0x8b38c0e6410d,0xc57892a64001,0x12c7b5453acc8,0xa613e0a62420],[0x41ee6b16a4a0e6290620802840855]),
(0x5461a60000c8ce61a61c003294121e,[0x1cf2254c014c3,0x6872d27041a4,0x667948c0b92a,0xe46c1c81a560,0xe442d2e80da1,0x1036a5643b810],[]),
(0x523193010110673010499c308c5832,[0x1017888c038b0,0x128230c07b5c5,0x1212900b619ee,0x180115ae1a50f,0x18523dc800829],[]),
(0x523193010114673090498c208c5833,[0x10a341c7009a1,0x14833a0768820,0x16e098a450127,0x1282058f700a6,0x20e6a14700446,0xea8184d5b801],[0x41ee6b16a4a0e6290620802882093,0x358b83dc72910a3242310022020a9,0x41ee6b16a4a0e62906208029420c3,0x41ee3102a4a1a7614401ac1e820d1,0x41cf4242b62883314403b41c420e1]),
(0x523193010110673090498c308c5832,[0x1d0405a702846,0x10a6ba07104c0,0x14811e017180d,0x2d3a1500184e],[0x41ee6b16a4a0e62906208028c2093,0x41ee6b16a4a0e62906208029020c3]),
(0xd0c08c0500c833062a0130f3e7fc00,[0x1650888f68070,0x83141eb2a820,0x225c1e469460,0x187339a979500,0x835c1e10144a,0x20f1116302825,0x513dac19c24,0x1f010dab2a824],[0x1c041ad2a28602419cc6bc06c4055]),
(0xc118608410cc41a1c468c2c47640de,[0x1f0389410192d,0x8c5b9a329900,0x64439ac79960,0x1f0508e133520,0x16c215a04406e,0x120829650b8e2,0x60231ee5a0cd],[]),
(0xc130600c118c05a344c98384dc05a9,[0x1ae410ac79960,0x1434c1e2098e0,0x20f11cc3029a9,0xa8639a40bd60,0x1cd2902832dec,0xa4635c833d60,0x1cd610a833d60,0x85439ac0196f,0x674c1e20b540,0xac5b9a409900,0x10b0048e49587],[0x2d48388241a4a06c0cf7301345054,0x20eb510620952033db07301345094]),
(0xb061086780020c21a797083e060cde,[0xc9235c501c6c,0x64331c04a0ad,0x41441eb71d40,0x1141ea72167,0x1262140e61c6d,0xa5a1ac811e2,0xa6235c901c6c,0x120710e61b4b0,0xa66a4643b980,0x83625402c1a6,0xa6481ac3bc8e,0x1105002223963,0x415a0e0539f0,0x1251b5c661c8a,0xb53e0261d0d,0x6f6b02b2a146,0x1ac219404bc65,0x418010a73d67,0x85404123963,0x1eb5002269d0c,0xb7a8e16404d,0x1cd1a4c509c90],[0x41ee6b16a4a0e6284041882a8021d,0x41ee6b16a4a0e6290620802ac0895,0x41ee6b16a4a0e628c410102b40913,0x41ee6b16a4a0e6290620802b80a15,0x106a635664c1e10384541c1800b05,0x41ee6b16a4a0e6290620802c00c15,0x41ee6b16a4a0e6290610082c40c94,0x41ee6b16a4a0e1018a41882c80d05,0x41ee6b16a4a0e6284041882cc0d11,0x41ee6b16a4a0e3104062902d0120d,0x41ee6b16a4a0e6290620802d41215,0x41ee6b16a4a0e1018a41882d81305,0x31a43aa05419231396103c2e89504]),
(0x523193010154633010491c208c5829,[0x1e51b16911020,0xaf0b16901068,0x14833a07009a4,0x6652db0004e9,0x2278d0c834a0,0x4168d1003cec],[]),
(0x5461a60001c8de63a61c0076140238,[0x225156331c0f,0x6281de14140b,0xc57a92c13801,0xe802c507046d,0x610094f414d0,0xe45c1c80a5a2,0x12b81c8d13901,0x1d059c88125a1,0xca03dcc19482,0x11002d2d11c83,0x205c14243c67,0x112a0333d65,0x807256d3410c,0x62bdcc12923,0x10059c8d13a03,0x120710ed3410c,0xc503dcc1a922,0x65148c1a5e2,0x13c0a343c4b,0x4100d1031d6a,0x20128e332caf,0x11001c8d1ad22,0x2200cf032d05,0x412bce33400a,0x10702d2d141c3,0x1c0490a64298d,0x1460148c13dc3],[0x41ee6b16a4a0e62904100c2b000a7,0x18833960f7354c4a02012c1f401a9,0x41ee394c41b54c4a02012c1f420a9,0x358b524e522206788201b82102151,0x41ee39549434cc20c2012c1f421a1,0x358b5260f120e6290201b82102609,0x3a0f195ac59d444a0410180d45a10,0x41cf28d8d59127520410180d49c40,0x41e2525ac5a0e6290201b8210c109]),
(0x523193010154633010499c308c5c30,[0x2076854342c40,0x185788881b820,0xf008d0d5004b],[]),
(0xc070660441f3009c20ff8000e39df8,[0xa64392403ceb,0xc541009734eb,0x436840a4b1f0,0xa6225c8680ef,0x43541ed62401,0x86715070256f,0x611292d63e00],[]),
(0xc00e6c0498360103cc01878f039df8,[0x620a9c97810d,0x624b94103d0b,0x620a9696810f,0xe62c1ed62880,0x23709090296f,0x4148e0a5b50e,0xa4800c763dab,0x85341e7581ac,0x1a623e07128a1,0x434040a5b52e,0xd7a8a71c0c2,0x435040f439a9,0x4150ccf4b9a8,0xa43020c7aced],[0x41ee6b16a3152820c4101c2e029a0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_13 : OK 16 L17.flatten (d16_0_13.map (fun x => x.1)) := bat_ok (by decide) d16_0_13 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_14 : List (ℕ × List ℕ × List ℕ) := [
(0xc070660441f3009c40f38c00e39df8,[0x620a92f601b0,0x620b59078149,0x22541ed62467,0x620c1e9501ac,0xa6011076adcf,0xa432de03b928,0x611292d63e00,0x850190b4b8ed,0x1075ba0c22806,0x805b9263bca8,0x436840a831e9,0x12a7b4622c024,0xe803a0c2ad46,0xe802d4c33a05,0x107700856196a],[0x41ee6b16731483129010242a4240b,0x41ee6b168398a2081241a82e02c03,0x41ee6b16a4a0e3118202902ec8249,0x2dec54107490662b84103412482c8,0x41ee6b16a4a0e4198410143009248]),
(0xd060980503030e61e60cccc618331e,[0xce5098503d21,0x1077888b74001,0x14549822681cc,0xca2b9ac10121,0x1077ac0124043,0x2273d263b4a8],[]),
(0x4c47866240380011939c01c469f01e,[0x104694f073060,0x832b1a801e0a,0x883c1c3015ac,0x6821cb0731a0,0x88814e30398d,0x643c1c8615a0],[]),
(0xb06108618c1a0e21a184c43f800cde,[0xa6230ed4bc60,0x8d199cc28127,0xea5be0230025,0x127190c5701b0,0x22441eb71d40,0xcd6146479d20,0x836a4e5640ce,0x8d30d2c3b8a0,0x64699cc38125,0x16a03e0228506],[0x41ee41cc558c4d60404524280005d,0x41ee6b16a4a0e6290620802e41055]),
(0xb06108618c1a0e602184cc07818cde,[0xc5230ed4bc60,0x1a4199cc28127,0x127190a6701b0,0xa61b4074bc8c,0x833b60e32405,0x1a430c074b8ac,0x16053e0829c46],[0x41ee6b16a488e530c880042e40915,0x41ee41cc55904c684034a82801911]),
(0xb06108618c1a0e21a194083e060cde,[0x8c199cd2812a,0x832a5406c0cc,0x64619cd2812a,0x1475be0230025,0x41441eb01d4e,0xac698640292f,0x83615c9541a6,0x1862140a4bc6d,0x14e4418312481,0xa62354c03c69],[0x41ee3156a48c4d6040441c2a8021d,0x41ee6b16a4a0e6290620802f00a15,0x41ee6b16a4a027314831002f40a8c]),
(0xbc0108618c02cc399064373980331e,[0x10730a017b8a0,0xc57a0e10404a,0x834b96d81d80,0x1a458d8903947,0x12c6a9c05a083,0x834adcd51d80,0x22320f0038af],[0x41ee634c51840b5112241c2e41055]),
(0x522393010114633010498c20ac5c38,[0x101130ed781c5,0x6e60409128ad,0x4d38dc183140],[]),
(0xbc0108618c02cc78106c0f0181b31e,[0x1a448c0e51d8b,0x834adcd51d80,0x644b96d81d80,0x8119d029c2f,0x1ca62464141a1,0x1ca4b1a408062,0x646a40e5418b,0x41041e8714c9,0xa6788e80c00a,0x835b52c03947,0x1896a9c158864],[0x39b05a9ec424e6284031102b4029c,0x41ee315ac1880b5248141c2ac0315,0x39af3992820c50530a102c0b80714,0x41ee6b16a4a0e6290620802f80a15,0x41ee6b16a4a0e6284041882fc1311,0x39af62ce65149040c410240c01710]),
(0xbc010261e0068c89846134c389f01e,[0x1a438c0e5158b,0x643adcd0158a,0x1e83258a0ac02,0x833b96d81580,0x1a462dc3514e0,0x203092f8150e,0x22341e90150e,0x645b5872b940,0x943e02514cb,0x643adcd51588,0x22498a0839e8,0x18a3816d43c86,0x14c59de821803,0x8369c0e5c18a,0xef42829634cb,0x1405bcec419a9,0x8d38c0b7154c,0x41025d0418af,0xe3690ce5418b,0x1207a0a15404b,0x646b9672c180,0xa5b12f2190d,0x1e752cc96850c,0x646340b71547,0x1e80196a0a582],[0x41ee41dac3146102c8a1242840265,0x41ee315ac5a8610248241c2b802c5,0x41ee315ac52d231040441c2cc030d,0x41ee315ac52c610248241c2c00345,0x41ee315ac52c681248101c2c40364,0x41ee3158d5a8610248241c2d404c5,0x41ee6b0c55a8610248241c2f008c5,0x41ee6b16a314610112811c2f80a25,0x41ee6b16a4a0e6290620803040a85,0x41ee6b16a4a0e6290620803080c85,0x41ee6b16a4a0e62840418830c0cc1,0x41ee6356a315231040821c2fc1261,0x41ee6b16a4a0e6290620803181305,0x41e76a8a642dc46040312416c1360,0x31a93154b20cf01390103c27c8264,0x3e0442cea695c648c410302e8830c,0x3e0242ce568cc44b9410302bc8344,0x31a2518e580d644b90103c2bc8544]),
(0x4c47866240384011999c01c469f01e,[0x1620a926281ee,0x415bdc530149,0x64614e803a0a,0x8381ca80398d,0x1043c1c3015ac,0x41798aa4b960,0x208231a72a460,0x415980e4b54f],[]),
(0xd0188c0504c983283180363a66701e,[0xc53894f80161,0x16209db0780a6,0x22798ab040ec,0x644b14e6bd00,0xeb33e0a09402,0x22599a07b207,0x223ac102b4cf],[]),
(0xd0068c051808322e700136cb81cc1e,[0x832be0b018ee,0xc782d446bc60,0xe433e0351560,0x643c1eb014ca,0xc5391ab78203,0x167291b01980f,0x645c1e7028a6,0x83341e751560,0x87341eb51460],[]),
(0x523393090114633010498c208c5833,[0x22734ac3810a,0x1487184d040e1,0x16e098a450127,0x128230ce78025,0xed3214e00830],[0x358b83dc72910a3242310021820a9,0x1ca25250d62e06790600b824420d1,0x2924394307b90d331601882703881]),
(0x523393090114633010498c20ac5831,[0x6e5044d4b0e0,0xc1728893ac0d,0x660a8ed4c1cb,0x1476860332c0e,0xc352db0480e1,0x14b96629d44,0x6652da74c020],[]),
(0xd0188e0500c8c318381030c679b31e,[0xa6141eb4a820,0x2232d30034af,0xe8239ac52460,0x644314e6bce0,0xe87112c1b40a,0xc58094b4bc01,0x41599b02a40f,0x83621ee6a807,0x222ad307b4cc,0x20f2854e58cc2,0x22480a66be0c,0x83500e87b5cb,0xc5780225256e,0x107680644a990,0x169119af2a830],[0x41ee6b16a4a0e6290620803100055,0x41ee6b16a4a0e6290620803140455,0x39b07ad89518a8388241803140855,0x314b4c1cf68824198a83803142055,0x41ee6b16a49cc520c4102031c2903,0x41ee6b16a48c48384062903202911,0x41ee6b16a49cc520c410203242930,0x2d2c53a0d78c4101cc52203246803,0x2d2c53a0d7840628c483903206811,0x2d2c53a0d78c4101cc522031c6830,0x2d2c53a0d790620a0e62803148055,0x39b07ad89514873040312031c860c,0x39b07ad89520e3118a10103208644,0x39b07ad89514873040312032486c0,0x314b4c1cf6840311487320324940c,0x314b4c1cf698a1020e31103209444,0x314b4c1cf684031148732031c94c0]),
(0xb3010038f811e33030e18183039df8,[0x626a5cc50028,0x1091a98d13c20,0x1a3125cc4002a,0x1091314d03c23,0x12d1a98803c22,0x626840e54189,0xc778164440a9,0x4160d2d72900,0x12d620230284f],[]),
(0xd0188e0500c8c3981980303679b31e,[0x881b9ac500e9,0xa65c1e250029,0x834298e03ce9,0x107239a30312a,0x107235490406c,0xe4721230354c,0xcb2c1e250029,0x64731270350f],[]),
(0xb60101c1f0031e6000e070771c1df8,[0x1aa2ad8933c80,0xc45952d83140,0xe803e025846a,0x12a2b16d33c80,0x18b4a9a63948f,0x1070be0250069],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_14 : OK 16 L17.flatten (d16_0_14.map (fun x => x.1)) := bat_ok (by decide) d16_0_14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_15 : List (ℕ × List ℕ × List ℕ) := [
(0xd30080e518080f09b186063a66701e,[0x20b114c70342a,0x1241b9ac50105,0x225c1e6500e5,0x64720a963540,0x1620c1e6280ea,0x1c9229882bc60,0x1092314e03c6d,0xeb118b00342f],[]),
(0x4c0f86c248380003971c0180f381f8,[0x620bdcb30149,0x231254f69960,0x435a92f71820],[]),
(0x8138e00414cc01a1c469c2c476401e,[0x184435c301965,0x64439ac0196f,0x20f128090b8e6,0x414be0a298e0,0x223c1ea0192d,0x1ae2300b34103],[]),
(0x4c0f83c2603800039316018c039df8,[0x624a16f6a820,0x620bdca48168,0xe62b5900248e,0x14912d0f03023,0x4352d0f72420,0x1d03152d220ec],[]),
(0x523193010114633010492e2084d073,[0x20e434c702841,0xa123dcc0250b,0xcd3ba0850440,0x1a7141c61a900,0x81039ec3212a],[0x41cf2182849d63614405341c030a1,0x41ee3942620d4d4b1604082443881]),
(0xd0c080e504ce03c00d8136cb81cc1e,[0x1620c1e868125,0xe41b14e680c5,0x12b141e802825,0xc72314e03c6d,0x643b14e680c5,0x415a5a578208,0x225c1e868125,0x643b5402c0cc,0x6723146039a5,0x161141e969500,0x64398ad5018e,0x22595e06b130,0x83618a7729a0,0xe4198ad7018a,0x1620a5a578208,0x1620a5b0780a8,0x1690a0b07a840,0x64398ac501ae,0x415a0ad7b209,0xe4198ac701aa,0x222ad8083da9,0x6469e00628a6,0xc7239ac53c60,0x643b9a554186],[0x41ee6b161525073148310032c1813,0x41ee6b16a4a0e628c410103301823,0x31482c0ef3396968403110330811c,0x30293410f3b96a68c4520032c901c]),
(0xb18120607c08cd98660cc03061b31e,[0x1072312d03c6b,0x8d40d6c4b8e0,0xe84bc8d33005,0x646ad28600ee,0x646ad277410c,0xe8634647a560,0xc5781423c028,0x16460c0e441a7,0xa67a44a3c008,0x8d60d070256e,0x836a1cc48167,0x1636902e44187,0x645b600625c8,0x1a41ad28700ec,0x1a41b128700eb,0x22800aa5bcce,0x1076a58379480],[0x292f5b58670c5021d010140a804d4,0x20cf3ad4971490604031340a00cd0,0x292f5b588714903040311c0a414d0,0x41ee6b16a49cc520c4102033451c0,0x15f07356c51cc94040311005058c0]),
(0xd0068385500833260678033e60331e,[0xa6129a70402e,0x413298e3bca0,0xc22840c535c7,0x169220f00346f,0x838254b03ce8,0x8343e0b0292e],[]),
(0xd018838510ce03a0078033cf800cde,[0xa430c0c3b5ca,0x415c1e868127,0x4b0a5a74020f,0x169120f07a820,0x643314e6bca0,0xa6229a70406e,0x415a1a04b20f],[]),
(0x4c478662443840119990cc0469f01e,[0x16232921715e0,0x22498ab029ed,0x838212568187,0x901b1a728109,0x16f5098532401,0x64821a72b80c,0x10480c0d2b8ec,0x833b59072500],[]),
(0x4c47866244384011999c00c469f01e,[0x4b518af0242e,0x110231a72a460,0x64441cd280ec,0x12a13d6503026,0xe82359072460,0x1497858533962,0x83441c7281ac,0xc258409735ea],[]),
(0xd218860500c8c31819903c0679b31e,[0x1c41b148480ef,0xcb13e054a820,0x644314e6bce0,0x4132c104b4af,0x162304104b4af,0x166114104a82f,0x64439ac524e0,0x1e96b1440b862],[]),
(0x8f01003a781e1f0c0c060183039df8,[0x430a5cb60148,0x430ad897010a,0x2258c8e4c148,0x434840c5c10a,0x2240ccc5c12a,0xc77b0ad4c008,0xc76be0560088,0x625040e44169,0xc703e04634a9,0x2248d6a0390c,0x614894b63808,0x435852873140,0x12858de013141],[0x358f4b94b29206188203a00a003a1,0x21f0734c55258b20c4101c0544780,0x41ee6b14941cc520c4102c3388807,0x41ee6b128398a41896102833c9803]),
(0x523193010114623090493e308c5032,[0x181439e50104d,0x82439e503026,0x4d82060330e1,0x28308106bcee,0x1a643a0702822,0xf03356a08c08,0x822a12e79981,0x17a164118b0],[]),
(0xa067406130f30198018cfcf6183300,[0x283888c5806f,0x10760a040806b,0x1a62bdca10121,0xaf598224b40a,0x227356623ca3],[]),
(0x4c4704e2403840119990cc0469f01e,[0x1041c1cd280ec,0x4b098ae78149,0x2041a12c380ad,0x460adaf7012a,0xa7231c802870],[]),
(0xd30080e518080e31c398063a66701e,[0x183239a9520a0,0x223c1e602d45,0xe65c1e26a820,0x189439a40146f,0x83639a82812a,0x413c1eb280ca,0x1cd60de951504,0xe2504cf2ac10,0xa715e261c24],[]),
(0x523193010114673090492e208c5033,[0xe6441cd02841,0x14833a0703424,0x1cb0a8a430127,0x2073356040d42,0xed141c602903,0x12023d4b60c25],[0x358b3106728a0a7a5000b81e820d1,0x41cf4242b62883314403b41cc20e1]),
(0x4c278662403840119990cc0469f01e,[0x22594ca039e9,0x1623292f0142e,0x223254f0156d,0x1eb1254503026,0x18e2806459d0a],[]),
(0xd0188e0500c8c2985810c03679b31e,[0xe8639a30248a,0xa65c1e202829,0x415c1e56a8c0,0x64731287b4e0,0x2253e0502ccc,0x836a5875b900,0xa67a96274020,0x1074b5c483060,0xef1b0a172844,0x255be02228c3,0x67725882b486,0x1a58052858ce2,0xe84b5c353090,0x14b289d00b0cf],[0x41ee6b16a4a0e6290620803280055]),
(0x4c8781e240390041879304cf800cde,[0xc5231b002467,0x83331c7028b0,0x41439eb69d40,0x4143dcb49d40,0x10258409735ea,0x4152c083a5cf],[]),
(0x4c4f05c2403880039b118c00f381f8,[0x624bcc10296d,0x624ada1039e6,0x435b921534c0,0x23708cb6a540],[]),
(0x4d0f07c2403a00038f160980039df8,[0x853b9886a8c0,0x620ad0e78149,0x430bd0a68169,0x853b1c8028d0,0xc72b1b042480],[]),
(0xc700438403e9c2c041e000f1e7bfc0,[0x64104105358f,0xc74940b5410e,0xc72a58e4014b,0x441840d541ec],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_15 : OK 16 L17.flatten (d16_0_15.map (fun x => x.1)) := bat_ok (by decide) d16_0_15 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_16 : List (ℕ × List ℕ × List ℕ) := [
(0xc0f0e00421cc00a3d0e78b88001df8,[0xc5235cb01d88,0x620a50a3be00,0xa4339ab79d80,0xc5239ac78167,0x620be0a48107,0x411a12f828ed,0x2352122835e0],[]),
(0x80f0e00411cc0183d0e78b88001df8,[0xac32d04039a7,0x1ae2b008240cb,0x435040f41d30],[]),
(0x523193010154663090493e208c5030,[0x50405a700ccf,0xed141c61a900,0x687880c834a1,0x474343070cc0,0xaf0906943160],[]),
(0xc218e204a0c0c059d067073980331e,[0x22341e83a8a0,0x480c1e6500ad,0x64724eb7b580,0x8c1b5c750169,0x8c1ad49381ae,0x22320f07b4a0],[]),
(0xc0b0e10489c600c3c0f805871381f8,[0x62329216be00,0x434c1e132900,0xe56100a5bdae,0xac3ad44719a0,0x4150e067a5a0,0x620a5a64020f,0xa43ad4d71980],[]),
(0xc070c60131cc1e03e00f8f80001df8,[0xe82ad8d34080,0x620c1ea3812b,0x1072b16d34080,0x1a82ad8704086,0xc56110d02cee],[]),
(0xc260660403e7011821f0f001e7bfc0,[0x641040d63e09,0x10732d2e030aa,0x64104096bd90,0x10e32d27030aa,0x43204104b58f,0x821840c6a60f,0x432040f8352c],[]),
(0xc130630441e3810c10e87f80039df8,[0x1c53a90403ccb,0x624840c6a20f,0x434840f621b0,0xae390085bcca,0x16a21da0740a6,0x1c7218085b0aa,0x209035835044b,0x22181307b1a8,0xa4538e67a160,0xa4338085bcea,0xe623808530ab,0xce59c850214c,0x18d4be035082b,0x1a9041e25046b,0x148310ae13ce1,0x10b218ee0b0a2,0x8e3152a3bd68,0x10a3388513ce1,0x168238c7130a1,0x16a31600734e4],[0x41ee6b0e51890b518202242bc0329,0x358e83ca71894642c202242bc0529,0x41ee6b0ea2910b188203242e82321,0x358e83d472906242c203242e82509,0x41ee6b0e65156820c410243002d20,0x358e83cc7514835a0410243006308]),
(0x523393090114633010492e208c5033,[0x1ae38448030ca,0x10e3044d030e4,0xa4605e072d09,0x20711a662149,0xed141c61a900],[0x1ca25250d62e06790600b825420d1,0x1ca25246d62d1033dc00902703881]),
(0x523393090114633010492e20ac5031,[0x24724ca62c05,0x22734ac38c06,0x6651c100896d,0x1cb0a8a939066,0x1476860372c06,0x12396649d45],[]),
(0x45e18079002a02386000f8f007bfc0,[0x620b584581d0,0xa63bdca0250b],[]),
(0x4e31843a1838808c10e4767f0001f8,[0x430b4c770208,0x7060827034c8,0x221b1b0320e0,0x624359001c2e,0x70131a830027,0x4138e0c6a0ce],[]),
(0xc0f0e00481c600a3c8f8038f001df8,[0xa62394f580ec,0x430c0ed40149,0x434be0102907,0xc55118d3ac0f,0x437a541440e0],[]),
(0x43f1083a8027001c670c0000e39df8,[0x625b58102a0e,0x62531b002c29,0xa6439e44b4e0,0x18d12d5003c23],[]),
(0x4b61807a8028c2c0418430f8663fc0,[0x412359001c6e,0x1267a0e50396a,0x22241cd01c6c,0xa64bdcb400ea,0x4d704043c06b,0x126594083a9cf,0x222358e01c70],[]),
(0xc270e00481c700e3c0fc00071c1df8,[0x4343e014a8e0,0xc5239ac4816f,0x620c1e8680ea,0xc522d4d70189,0x43404104b4ef],[]),
(0x81f12038f00f1e63e0038380001df8,[0x625220102d27,0x430c10a5812e,0xa623dcd40187,0x433840b4b90a],[]),
(0xbc0104399805e07c23098870039df8,[0x430b94c401b0,0x6d5882c03948,0x2312dcd0310a,0x6243961031b0,0x224396d83064,0x853a510038cf,0x4362dc1521a0,0x430b94d80188],[]),
(0xbc0104399805e0f023180073039df8,[0x437218d82c20,0x6d0adc85004c,0x2312dcd53100,0x430b94c801a8,0x4d0b103581ca,0x620a14d70170,0x221a14b719b0],[0x41cb525ac41cc520c4103c0608207]),
(0xbc010139e007609c0b038074f381f8,[0x626adc65002c,0x430b94c301b0,0x620994b801ae,0x6d0b0ce5804a,0x437198182da0,0x625b0cd53820,0x221b60e5198b,0x2233963231b0,0x221b94c31db0,0x221994b825ae,0x4162dcd51868],[0x41cb525ac41cc520c4103c0648207]),
(0x8f01403878261f000f078183039df8,[0x430a5cb60148,0x435a5c103148,0x434040c5412b,0x625840e44149,0x2270c8c5220b,0xa43b5907b8c0],[]),
(0x8f014038781e1f0c0c060183039df8,[0x430b1698010e,0x624a9810390b,0x4148ccc5410b,0x625840e44149,0x437040c5a60a,0x2258c8e4c148,0x624840c5410b,0x436040e4ae08,0x4170dac5a20a,0x4160dae42a09],[0x21f0734c55258b20c4101c0484780]),
(0x66013802181112418308817a81f018,[0x4128dca82c0f,0x22798706ac08,0xd439e249424,0x20d33c4161500],[]),
(0x4c71843a1038808c10e4767f0001f8,[0x1642992a03dc7,0x620b1a830207,0xcb2a8ef73080,0x855bdca3a4c0,0x14b799250388c,0x620a0ec71a0d],[]),
(0x4b19831a842e02064c00363a66701e,[0x47698b073020,0x1245a0a3029ee,0x413c1c6281ac,0x207618a253420,0x644ad4f400ae,0x41398b0031ae,0x20e2854c698e2,0xae1ace12092d,0x647a4082b94b],[]),
(0x4b0783c2812e0201cc01878a819cf8,[0x495a06f0282e,0x224ad4f70068,0x414a06f02d4e,0x12f10d0a5b020,0x207331a550c80,0xa73359070c80,0xe6acc40a0a2,0x1e94296200c2c,0x802996e821ac,0x68789895b941,0x681240f0b16a,0x417a4085b943,0x415a069729e0,0x224ad43735e8],[0x41ee6b16a4a0e6290620803400155])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_16 : OK 16 L17.flatten (d16_0_16.map (fun x => x.1)) := bat_ok (by decide) d16_0_16 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_17 : List (ℕ × List ℕ × List ℕ) := [
(0x4b19831a842e02064c00363a0670de,[0x835950f6a920,0x12f2150a5b060,0x12442d4f71460,0x1057a96361130,0xf0618a00b542,0x644a0af72960,0x41680c75b20e,0x1a872cc220023,0x207031a151845,0x1e92150b0306a,0x1241ad45401ee,0xe6081906a84e],[0x41ee6b16a4a0e6284041883440d81,0x41ee6b16a4a0e6284041883ac4c81]),
(0x4b61807a902e0218418030f8663fc0,[0x12642d4f71ca0,0xa64bdc850167,0x646002253a08,0x222359071c60,0xc53ad4f6a120,0xc54ac0e3b50f,0x12f520e502ccc,0x16649407435ee,0x83031a250608,0xc55a0e9729e0,0xc54ad47735e8,0x412358e01c70],[]),
(0x4b19831a842e02064066063a0670de,[0x835950f0292d,0x1245a0a3029ee,0x1e95150362c80,0x123220af0296e,0x10553c8982c6c,0xe6035905844e,0x6442d4f71409,0x41800cd538ec,0x1e92150a0306b,0x22341006a987,0x160195cd79c89,0x1241ad45401ee,0x4130190728ed],[0x41ee6b16a4a0e628c410103540da0,0x41ee6b16a4a0e6290620803602185,0x41ee6b16a4a0e628c4101036425a0,0x41ee6b16a4a0e628c410103984ca0]),
(0x4bc180f2806e0230430061e2af5409,[0xe942d4f704c0,0xb0231a350440,0x65235900044e,0x1e942967004cc,0x1c2691662a003,0x656883073004,0xe95982f72808,0x1c059862391a8,0xce5a1a249007,0xc84ad47701e2,0x822b5833020e,0x4e235061ac05,0xce42c823b409,0x12f3a9680b0c0,0x2051b1a402841,0x5231a350450,0x942967604cf,0x6d11560205d0,0xe932d4f70500,0x1ac10cb05848e,0x14b49827735e8,0xc743dcb2352a,0x62241cd42cac,0xe59862491a8,0xe1350629d64,0x1e93a0203316a,0x601156d605d0,0xa3135902040e,0x75982f7292d,0x12732d4f70408,0xb019020629a2,0x12832d4f130ee,0xa4135903286e,0x10d1b882598a7,0x1643b9061892d],[0x41ee6b16a4a0e6290620803480278,0x41ee6b16a4a0e62906208034c02d8,0x41ee6b16a4a0e6290620803500338,0x3e0e5a9ac290624a0e60803480986,0x3e0e5a9ac290624a0e608034c098c,0x3e0e5a9ac290624a0e60803500992,0x41ee6b16a4a0e62906208036c0d84,0x3e0e5a9ac290624a0e608036c1258,0x41ee6b16a4a0e62906208038820aa,0x14227b86d34168200ea6241a820cc,0x41ee6b16a4a0c720c4101437820d8,0x41ee6b16a4244131c8500c3402115,0x41ee6b16a4a0e6290620803a42132,0x41ee6b16a424e620c4101437c2138,0x3e0e5a9ac31c854244100c3402151,0x41ee6b16a4a0e6290620803a82154,0x41ee6b16a424c720c410143802158,0x3e0e5a9ac20c414a0c7014378218c,0x3e0e5a9ac20c41424e601437c2192,0x3e0e5a9ac20c41424c70143802194,0x41ee6b16a41cc520c410243902198,0x3e0e5a860291a2399280b036c2258,0x41ee6b16a4a0e6290620803b822d0,0x41ee6b16a424c520c4101c3b42318,0x41ee6b16a4a0e6290620803c82350,0x41ee6b16a4a0e6290620803cc2390,0x3e0e5a9ac290624a0e60803b8290c,0x3e0e5a9ac290624a0e60803c82914,0x3e0e5a9ac290624a0e60803cc2918,0x41ee1816a39928291a20b036c2984,0x3e0e5a9ac20c41424c501c3b42990,0x41ee6b16a4a0e6290620803d840aa,0x41ee6b16a4a0e6290620803e84c06,0x41ee6b16a4a0e6290620803ec4c84,0x3e0e5a9ac290624a0e60803d880aa,0x3e0e5a9ac290624a0e60803ec9248,0x3e0e5a9ac290624a0e60803e89260,0x414e6b00f4a0e6188a40ac3e8c406,0x2a0e03dac188a44a0e60ac3e8d060,0x41ee6b16a4a0e6290620803f4d401,0x41ee6b16a4a0e6290620803f8d402,0x3e0e5a9ac290624a0e60803f8d420]),
(0x4bc1807a842e0230418030f267cf00,[0xe942d4f714c0,0x412359071460,0x1e942967014cc,0x646002243a0a,0x22690b01b00e,0x10650127239e3,0xe932d4f71500,0x12f3a9682b0c0,0x22181ae62c90,0x1c01b50612c81,0x658054f11d8d,0x64031b050448,0x640358270606,0x1003292f1b0e4,0x6403a0d30448,0x12732d4f4140e,0x1203ad4f718a8,0x10602967225e3,0x20688645ba05,0x97a967414cc,0xe643dcb53523,0x83831a250028,0x106700e91a964,0x4103590590ae,0x10a3012f230e3,0xc8700eb1bd24,0x22241cd0146c,0x18d088832ba0b,0x646020253428],[0x41ee6b16a4a0e628c410103580983,0x41ee6b16a4a0e62906208035c0985,0x41ee6b16a4a0e6284041883680d81,0x41ee6b16a4a0e6290610083701264,0x41ee6b16a4a0e60948310037420ac,0x41ee6b16a4a0e62906208037820c5,0x41ee6b16a4a0e62906208037c2125,0x41ee6b16a4a0e6290620803802145,0x41ee6b16a4a0e6290620803842185,0x41ee6b16a4a0e62840418838c24c1,0x41ee6b16a4a0e6284041883a02581,0x41ee6b16a4a0e6290620803b02905,0x41ee1896a39928284046b03682981,0x41ee6b16a4a0e6284041883d04c81,0x41ee6b16a4a0e6290610083dc9244,0x41ee6b16a4a0e628c410103e09260,0x31ee2416a3992828c410343e0d060,0x242c6b9f00216a38c462902b4e101]),
(0x49e1807ac02b021841803cc061bfc0,[0x412359072460,0xa642d4f724e0,0x107500647b986,0x83600304344a,0x60610223ba08,0xe0520c5239e3,0x836020243427,0x1c96ae012bc46,0x3611070b942,0x10702966615e4,0x1403b0cf22503,0xe05206433985,0x412358072603,0xa602d4849ded,0x1801c0ea13c81,0xa65b9e86a8e9,0x6403a02385a8,0x107039eb194c4,0x8370022431a7],[0x41ee6b16a4a0e6290620803902055,0x41ee6b16a0a5073148310039420cc,0x41ee6b16a4a0e520c4101839c2443,0x3e0e5a9ac48c41020e521839c3034,0x41ee6b16a4a0e3104062903c44c41,0x3e0e5a9ac484062a0e31103c49214]),
(0x49e1807a402b0218419030c1e7bfc0,[0x412359072460,0xc83ad4e480af,0x1067ad454b8e0,0xc8794eb53920,0xc54392b534e0],[]),
(0x4b19831a042832c04c01363a66701e,[0x222b590018eb,0x644ad4e2810f,0x223c1cd600c5,0xf0331a251420,0x1241ad48281cf,0x837a9690390c,0x645150e62d2f],[]),
(0x4b61807a1028c2c0418430f8663fc0,[0x1262a0ef7016a,0xa67a96963900,0x222359071c60,0x22690f073003,0x1262ad4e3810f,0x1265bdc53a900,0x64735400c102,0x646841073048,0x83141cc6a820,0x1073254e7b4ab],[0x3e0e5a8622358101cc94143682035,0x3e0e5a8601358521cc940436c2115,0x3e0e5a8c43b58100c494143542431,0x3e0e5a86223587304094143442511]),
(0x48798c1a1028c206700433ce060cde,[0x2269d095b200,0x209431a101c4a,0x647296643ca0,0xc55bdc402867,0x533c643a96c,0x1a24840772e08,0xee02d222b426,0x86ba0922843,0x1216a0e273203,0x2961d0233605,0x14b310ee7b4a3],[0x41ee6b16a4a0e628c410103bc2813,0x41ee6b16a4a0e6284041883c02911]),
(0x4b19831a042e02064c01363a66701e,[0xe2698a10320e,0x1245bdc82a860,0x413c1cd280cc,0x8958c082a9cf,0x470b590700a6,0x647ad4903905,0x1cf2150953163,0x647a5ab538a8],[]),
(0x4b61807a102e0218418430f8663fc0,[0x1262a0eb701ea,0xc92bdc802d47,0xc54ad48381cf,0x221b59071c8b,0x12853dc662ca0,0x83031a24060a,0xc55bdc802927,0xcb49407735e8,0xa64240f59d4e,0x107339ea5b0a9,0xc92ad48781c7,0xc54ad4e7b507],[0x41ee6b16a4a0e6290620803b42115,0x246252e0e235863840f2a03442491,0x24c452e0e3b58100c4f2a03542581]),
(0x4bc180da012e0230430071b2eddc20,[0x2268c855b200,0x45090707018d,0x12853dc602cec,0x106539e702d24,0xe97ad461b900,0x640c1c5129ac,0x1c302ca23b429,0x222359070cab,0x205231a150c40,0x12043d6750ccc,0x222906c7020d,0x45684041b1d0,0x412b58372e04,0x2d288ce82c83],[0x41ee6b16a4a0c7214031043b820d1,0x41ee6b16a424c7214031043c82151,0x3e0e5a9ac20c41424073143b02191,0x3e0e5a9ac424833144101c3c02903,0x41ee6b16a4a0e6290620803d42911]),
(0x48798c1a1028c206700433c9980cde,[0x224a0ec7020d,0x837ad453b8c0,0x1226a0e10320e,0x209431a151c40,0xc57a9630388c,0x416a0f07312b,0x20e4a0ec0a84d,0x64339eb534a0],[0x41ee6b16a2140941cc31043cc2115])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_17 : OK 16 L17.flatten (d16_0_17.map (fun x => x.1)) := bat_ok (by decide) d16_0_17 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_18 : List (ℕ × List ℕ × List ℕ) := [
(0x4b19831a842e02064266063a66701e,[0x22698b0730e0,0x2020b1a6280ea,0x4181d4c300ad,0x1e9220aa5b060,0x22831a72b8ca,0xe20c1cd280cc,0x500b1a7518a0,0x834bdc82816a,0x834aca0735e8,0xe2804062b98d,0x644a0aa701eb,0x834bdcb53505,0x41614d0534e9],[]),
(0x4b61807a902e0218498030f981bfc0,[0x641359071c20,0x901b1a23802a,0x12f320ea5b0a0,0xc54a0ea581ee,0xa64ace0735e8,0x64641c153447,0xa64bdcb53507,0x12f4198a29c0b,0xa64bdcb3810a,0x2036102253407,0x1262bdcb3810a,0x646400713541,0x1072a9e91b0c4,0xa65a5a079dc8,0xc54a0ef7014b,0x1e9329683b0a0,0x14929d0f230c3,0xa643dc951d60,0x101b0ea13c81],[0x41ee6b16a4a0e3118a10103e41074,0x41ee6b16a41cc520c4102439c218c,0x41ee6b16a4a0e3118a10103f03034,0x41ee6b16a4a0e520c410184009070]),
(0x4bc180da812e023040e181b2eddc20,[0x2020b1a4500a3,0x221b1a551200,0x2269070730a0,0x222906c72a0d,0x41831a51b88a,0x41695432320e,0x500b1a551060,0x202095432018d,0x45690700302e,0x221b1a551209,0xc702d496a1ee,0xc8580e9229ee,0x4169070730a6,0x228140d63864,0x222b59070c80,0x222907073580,0x16641c8e7b409,0x1e93a06a3300b,0x1e902966620e3,0x2280c8d538ac,0x12f0296619d0c,0x450b58370204,0x166021ae79c89,0x20208c8d600aa,0x450906c7020d,0xcb3a1ae79009,0x16601c8e7a1a9,0x12878167538cc,0xe46ba01320ab],[0x116a635ee399098086101438c02c3,0x41ee6b16a4a0c720c4101438c20c3,0x40ef7348262d451a5010180cc2203,0x3e0e5a862399a44a0a10303442243,0x246252e0e234c7795010303442283]),
(0x48798c1a9028c206487803c9980cde,[0x226a0f00312e,0x223b1a952200,0x500b1a950107,0x414b59001d0e,0x30131a9020ea,0x490a0f07018d,0x2281d09531a0,0x121120f073580,0x8302d46695ee,0xa602d4440dee,0x496a0e173200,0x224a0f06a98e,0x2023b1a952020,0x223c1cd6212a,0x49804086b987,0x500a54768188,0xa62016e7a06a,0x832816e7b4ca,0x416a5474320e,0x41831a93b90a,0x201488ac6a907,0x83301ea59cae,0xc5581e34288e],[0x116a10dee831a941cc10143a00217,0x1d6a635ee810c3125010143640247,0x1d6a219ee831a940c410143640a13,0x41ee6b16a20c4941cc10143a02017,0x41ee6b16a3988940c410143642093,0x412f735863ad4520c410200c82203,0x3e0e5a8c44a0a101da31303542207,0x24c452e0e79507684031303542213,0x41ee3116a3b583125010143643007]),
(0x4999911a44270206447c00c47830de,[0x16821caf72460,0x22341cd4814c,0x460a92c6820e,0xa743c644816c,0x22341ca481ac,0x1461359071420,0x223292c6820e,0x6472d4d380a8,0x2060b1aa49440,0x8342c05735e7,0x83701676bd0a,0x22331c081d49],[]),
(0x4e71013a1038808c10e4747f0001f8,[0xe81359003c23,0x8b315493bdc0,0x624359001c2e,0x16a299e02312e,0x855b9e933540],[]),
(0x49b1903a4827020c40fc0180f01df8,[0x620c1cd4814c,0x430a92c7020d,0xa442c063b5ee,0x4150c8e61db0,0x10b29ccf72480,0x430c0ec6812a,0xa432d4d4380f],[]),
(0x87c120c6181663c000e18070e39df8,[0x16929dc832880,0x1093954b238c0,0x62684107b98a,0x1093a88b7b8c0,0x18d03e0238466,0xa442c0e3c126,0x1f06a98230467,0xc7225805bca8,0x8532d80440e9],[]),
(0x83e120660c1332e0407f00c0618cde,[0x16839126180ae,0xe8599c448065,0xc53a06478169,0xe83248b7b8a0,0xe6414834b16f,0x642ad80440c7,0x107199cb7a485,0xeb220a672460,0xc542de9234e3,0x1ac03e0230545,0x1535c27a60c,0x1062ade9180e4,0x20a600221b9a4,0x10732de9200a3,0x22501af72590,0x8342d4e2c0e6,0x10628411b9a4],[]),
(0x8f8101c6300ce38007007070e39df8,[0xa6221ca60127,0x626840b639f0,0xa622988480ee,0xc54900e3c148,0x12a399602b904,0x10951cc57b08b,0xa64100c540e9],[]),
(0x49e1905a41270218417c0301662f06,[0x4a0b59070085,0x41510ae601b0,0x22241cd61549,0x22229307018d,0x820c1cd60149,0x226a92473205,0x204131aa48c20,0x4a090ae601b0,0x22510ad601d0,0x41241cd60149,0xe5039e812cc1,0x166414603b5ee,0x225359070085,0x22510ae61db0,0x1e859c692b006,0x1662810f70ced,0x1c06944159d46,0x1683992f28c0e,0x10f3816660ca9,0x1e01a4c861d70,0xf42d8930ce5,0xb419c51b4ef,0x2041292c00c2d,0x1662a1a038dcf,0xe5039e809962,0x10d7296608ca4],[0x41ee6b16a4a0e6290610083fc0853,0x41ee6b16a4a0e6290231004042053,0x41ee6b16a4a0e62906208040c2889,0x41ee00d2d62d07314241283ec2a81,0x41ee10d2d62d07310a10283d02a88,0x41ee6b16a4a0e6290610084104053]),
(0x580f83c0e036003c4c018070e39df8,[0xc72a5b042880,0xf0325a54008a,0x1092c16033c87,0x626040e5356f,0xa7341cd48088,0x16c03dc340449,0x626040a5b5ee,0xe62c1096a880],[]),
(0x4879941a5024c206507300c799801e,[0x10a1359001c2e,0x414292c6960e,0x4c0a55028106,0xa6701630bc82,0x41441cd4814c,0x22620a053930,0x41620c58392a,0x322ca66bdc7,0x41625502b506,0x1e02ad8919cc4,0x83038ed2ad46,0xa6700640bd62,0x110131aa49c20,0xa603dc34ac8c,0xc5480225b98f,0x414292c7020d,0x480a92c6820e,0x20e620224b547,0x1202b16f09cc2],[0x41ee6b16a4a027314831004082033,0x41ee6b16a4a0e520c41018414ca40]),
(0x4999911a04270206447c01c47830de,[0x460a92c6820e,0x41541c6625a0,0x16823dc702465,0x41341cd4814c,0x206131aa49420,0x6442c0e2b4ef,0x46829216b980,0x22625463ba00,0x460a92d041cc,0x22829260398d,0x642ad4d7b808,0x83595cd7a808,0xc2541c1625a0,0xca0b5901944e,0x6442c053b5ee,0x10079cab4906c,0x1e801ca362c89],[]),
(0x9f0180c078019c3c0ce67070e001f8,[0x16a4b0ad0390f,0x1ab525c560088,0x16852485781ac,0x109228e66bcab,0xe603e0348448,0xa45b40e44149,0x2010cc7641ee,0x1ab2a1ca4b080,0x10a4b5ec28564,0xa44b4e05410b,0x1282c14d33087,0x14b23528830ae],[]),
(0xa38120660c080d80660cc03679b31e,[0x1043b5c96006b,0x881ad2e600ed,0xa67a98104049,0x228298673ca0,0x644398b4c0e0,0x83435c9600eb,0x1071ad2e6008d,0x1043ad23635c0],[]),
(0x4999911a44270206447900c469f01e,[0xc20a92c7020d,0x10b21caf0246e,0x2020b1aa480c5,0x460c1cd4814c,0x22331ae49550,0xa743c834816c,0x8b40c053b5ee,0x6442c0e7b4e5,0x2253590714c3,0xe57a0644816c,0xe803dc462c69],[]),
(0xa1c108c780001c43af0f8870039df8,[0x1a72b10603c89,0xe6495a40218e,0x62584104394f,0xa43b989440c0,0x1a7618850212f,0xa9610e6039b0,0x853b1c96c0c0],[0x39af4a15061cc520c4102c0dc1498,0x39af3991020d6c2a8410240f414a8]),
(0x4bc1903a0626623003ff8070e39c00,[0x62804a46818a,0x2030b1aa28044,0x1283bdcb280c4,0x1e941167600c5,0x221a89073580,0x43828816b980,0x620c1ca201a5,0x620b1aa20205],[0x41e47358b525073144100c420c818])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_18 : OK 16 L17.flatten (d16_0_18.map (fun x => x.1)) := bat_ok (by decide) d16_0_18 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_19 : List (ℕ × List ℕ × List ℕ) := [
(0xa0e1086780020c21a787c43f800cde,[0x862b5c760069,0xc521d8d73c60,0x89331c36c0a0,0x64724e5834c0,0xc53b5c47a460,0x20589107b947,0xec680a3790cb,0xa6230ed03c69,0x414016f81d4e,0x83339893c0a0,0x64335c7600a9],[]),
(0x49e1905a412702184178430163ade0,[0x500b1aa48083,0x41810696818a,0x415359000c8e,0x440a9306818e,0x241292c71e0d,0x222292c6820e,0x41831aa4b883,0x1e859c692b006,0x1ca234e511801,0x50090696818a,0x41241cd60149,0x1e83ad8930c05,0x1c531daa4100b,0xe803dc54accc,0x879c692ad86,0x22640032352a,0x81808ad4b94c,0x16641460735e7,0xc559dae4280f,0x22241cd60d49,0x1e83816648cac,0x1ee394cb53504,0x415359070c86,0x22625441ba08,0x2248c905b588],[0x41ee6b16a4a0e6290620804240899,0x41ee6b16312507310a10283702503]),
(0x4879941a5024c206507400c9980cde,[0x224359071d40,0x1011292c6960e,0x202620e10352a,0x41431b049d40,0x322cc56bdc7,0x41429306818e,0xf32d8919ca4,0x147680221b204,0x500a0ec6812a,0x480c1cd60149,0x41441cd60149,0x83599ae7a805,0xc503dcb48c8c,0x506040753528],[]),
(0x4b19831a842872c04266063a66701e,[0x223c1cd600c5,0x834bdcb50105,0x47098ac7020d,0x891a0aa701eb,0x8353dc82ad2c,0x1e41a9682812c,0x837a58a580a8,0x5009d453018d,0x41831a6280ea,0x223c1c6281ac,0x2231d506958e,0x644258a595ee,0x647a96860125,0x2020b1a6280ea,0x834bdc82816a,0x41641c62b4ea,0x1241bdcb2810a,0xaa1b12f10081,0x69220af72960,0x837a969020ac,0x41398b07018d,0x413b590328ae],[0x3e03419cd3ad8950405208434ca10]),
(0x4999911a44270206461c00c47830de,[0xca1359071420,0x223292c71e0d,0x22329306818e,0xd0131aa01429,0x41341cd60149,0x460a92c6820e,0xeb700680bc82,0x1460b5901944e,0x41829266b980,0x1ac4c0462a82f,0xc20c1cd4814c,0x413352052e0e,0x8342ca03b5ee,0x83bc644956c,0x41618e08392a,0x644016e2b4ef,0xd01292c0142d,0x835810f694ee,0xe85bdc303089,0x10f380644956c,0x1ee3ac6413501,0x4169960825ca,0x22480d03b58b,0x835a1a0395cf,0x605a1a4395cf,0xd0629222b420,0x413292c6820e,0x1860a55041447,0x41541c6025ac,0x1ee22d4d38468,0x41341cd4ad4c,0xa18292c1bccd],[0x41ee6b16a4a0e628c410104180543,0x41ee6b16a4a0e62840418841c05a1,0x41ee6b16a4a0e6094831004282443,0x41ee6b16a4a0e62840418842c24a1,0x41ee6b16a49d041040619443028a1,0x3e0e11c8b53469284083303dc2a81,0x41ee2150d62ce648c410283c42aa0,0x41ee6b1652250638c410283f03403]),
(0xa70120c618001d03c0e6067cec61f8,[0xa9435ca6008b,0xab61109039b0,0x12d620a40296f,0x1282a98d03c8e,0x854b98b54100,0xe6041e26046b,0x8b414cc741a9,0x1188c7741ea,0xc703e026046d,0xa44b5ca5810c,0x12822d4e680ac,0x12d2314043cab,0x1092b40c53d64,0x855b9a982900,0x128535c402caf],[]),
(0x49e18862802b021861803031e7bfc0,[0x2041b1a24802a,0x10733d2a5b0a0,0xc54a1ae52c07,0xa642d2e7b4e0,0x83135900242e,0x83141cd0242c,0x83141cc6a420],[]),
(0x4879941a1024c206581304c7818cde,[0x8332ce02b5ee,0x480a92c7020d,0xc51bdcb62487,0x22829286b980,0x110131aa01c29,0x1481359071c20,0xa623dcb3a460,0x414352052e0e,0x22541c8625a0,0x10a688f073001,0x10a0b59019c4e,0x149620412ba06],[0x41ee6b1631114941cc10143702294]),
(0x660138020c108e60018458a4b503c0,[0x18379202684c0,0x5030483031eb],[]),
(0x4b19829a802e020e4066063a66701e,[0x83595096a9c0,0x1241a0ae7816a,0xed118ae82c20,0x413b590280ce,0x8b1b9e92810d,0x835a0a9029cf,0xa668567131d0,0xe2341cd0142c,0x41818ad038ec],[]),
(0x48790a1a8029c206487803cf800cde,[0x6433dcb034aa,0xc523cea0306b,0x83339eb3b4a0,0x500b1a83812a,0xa621dea73060,0x500b1a93810a,0xc57918a59c03],[]),
(0x499991184427020e447c00c47830de,[0xc2641ca03429,0x22329307018d,0x8b40c0e2b4ef,0x16440c05735e7,0x41341cd60149,0xc2641ca4b401,0xc20c1ca4b580,0x225180c6a5d0,0x41831aa4b8c0,0x6442c05735e7,0x832ad4d7b808,0x1ee594e923103,0x1e801ca462c69,0x22331ae49d50],[0x41ee6b16a49d02018a408c40c20a5,0x41ee6b16a4a0e62840418843024a1,0xde27412d61544584063a03ac2a81,0x19e47412d6154758c410203982aa0]),
(0x45e1907a4027021841f00301e7bfc0,[0x64608300352a,0x64141414b1a0,0x645358174040,0x640b5907004a],[]),
(0x4a39829a802832c04066063a66701e,[0x105491ae50163,0x470b590700c5,0x647a96961500,0xa671c22031ab,0x895a0a37a9c0,0x22698a7031d0,0x6442d49715e0,0x4768405831c6],[]),
(0x660138020c10ca61018458a494070d,[0x16f2c0e110106,0x1070bd70688a0,0xc1831657a403,0x1ee3b44009103],[]),
(0x41f1843a4025820c30ff8000039df8,[0x853a16e4b4c0,0x620a90e801ac,0x43641010352a,0x43535810220e,0x62831a102149],[]),
(0x499991184427020e447900c469f01e,[0x41835862b940,0x460a9307018d,0x16821caf72460,0x460b1aa481d0,0x1683912f1940e,0x1ac504e6125d0,0x1c0534e312c86,0x8342c053b5ee,0x41641c603549,0x6442d4e2b4ef,0x10f01ca34ac8c,0x22340096958a],[0x41ee10d2d6216451cc10143d02087,0x41ee00d2d6216251cc52043ec20a5,0x41ee2150d61d6650c410243c42483,0x3e0e11c8b50da6604094143dc24a1,0x41ee2192d6216750c410143982883,0x41ee10d2d62164504073143ac28a1]),
(0x178701fdc0230e1801e3c3c79e0000,[0x1283a8227818b,0xe8530220392f,0x6433822030b0,0xa619022801cd,0x861b9b0100a1,0x1483b16f10121],[0x31b07b92522d4311cc10200c4280f,0x3e08339a101d65231231284342847,0x358e4c1e311cc522d410200c428c3]),
(0x13f1233ce021e203f0078070e001f8,[0x2258ce6801cd,0xa461de970106,0x430ad50701a6,0xac490c77b900,0x62584c76a9d0,0x620c0ee5016d,0x62684e653970],[0x41ee6b16a290624a0203984342469,0x41ee6b164525073144100c4382478]),
(0x3ce1307e60003c07b018070e07bfc0,[0x830b9225020b,0x4408d097020b,0x14b039a7194c4,0x830b9305004b],[0x358e188204a0e68148b53c0c42613]),
(0x4bc1903a0626623040f98070effc00,[0x430a8ac6820e,0x70088856818a,0x1095bdc7280c4,0x70131aa28024,0x62804a46818a,0x430b1aa241c5,0x12b43dc7280c4,0x12f42d8538086,0x2368890730aa,0x62831aa28024,0x10932d8f71487,0x12803c8532d87],[0x41e87358b524c520c4101c438c818])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_19 : OK 16 L17.flatten (d16_0_19.map (fun x => x.1)) := bat_ok (by decide) d16_0_19 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_20 : List (ℕ × List ℕ × List ℕ) := [
(0xc8301f0099d7e1fc40e00070e001f8,[0x23808c76014d,0x620b4ea6020f,0xe64920a58505,0x430c1ed50186,0xe6520a982c81],[0x408f7358b525073144100c43c83e0]),
(0xc380c0380fd8e31c38fc73871c0000,[0x1281b4ec13820,0xc5241eb10143,0x62804c56008d,0x62605a782124],[0x414f7358b41cc520c410244409807]),
(0xc40ec3011e1661cc40e6067ce001f8,[0x620b8ec501af,0x43684e65018e,0x165241e930107,0x6d1314e30027,0x430b4c77018a,0x430b8ed5018f,0x43505a6730ef,0xa45c1e938106,0x160240e6430a9,0x436854e63c06,0xa442d49801e6,0x430b14e301a7,0x128281ea5b890,0x430b14e3bda6],[0x24cc3b94d188205c10523c32c420b,0x3d107358b524833144101c43c9860]),
(0x43e1087a802f021861803001e7bfc0,[0x22241cd62c60,0x641412c6a820,0xc5439eb4b4e0,0xa643dcb534e0,0x10733d2a030ab],[]),
(0x8170e00421cc00a3d0e78b88001df8,[0x221c1e9028ed,0x620a50a381f0,0x86595ac72007],[]),
(0x81f0183b31f31d9c670c0c00001df8,[0xa623d4e381a8,0x430c10c4816a,0x231016c51d09,0x850192e3b548,0x62604103a968,0xa67100f521a9,0xc4495ae43d47,0x235890c480f0,0x862b4093b94f],[0x41ea4b9a8390662b04102c43c44c8,0x41ee6b1620a928398a41804404cc0,0x41ed62d4941cc520c410384447c00,0x3e0e6a9241a0e2080c562c43c9301,0x3e0c5b9aa4882520d07300440b300,0x3e0b5358732502080a41b8444bc00]),
(0x810ee004360c009c5b0278741381f8,[0x620b5c660168,0x430ad0d70186,0x62719817b560,0x18f021c33844a,0x1ed020c338445,0x43585ac3200e],[]),
(0x5219918100d533381008fb3801b300,[0x414408f6ac05,0x8f08c0b4244c,0x81346c33825],[]),
(0x41f1883b0031810c13087f80039df8,[0x14821da5301cf,0x4160d3043560,0x69089706818e,0x1482b9e6680e4,0xa43a90e034cf],[]),
(0x810ee004360c819c5b0078741381f8,[0x430ad0d70186,0xaa79cc404128,0x20f495c638144,0x430b0ce4016d,0xaa490073220f,0x620adee680cc],[]),
(0x8270c60071d81e839f1f8000001df8,[0xcd41584038e9,0xc5221cc481a7,0x86694e87012c,0x620c1ea40167],[]),
(0xc4708e0441f0015c3b107200f381f8,[0x430c1ec4816d,0x430b1a97820b,0x144315a871c0f,0x85539a8798e0,0x10429cca4b9a0,0x105235c638149,0x620ada07c0cc,0x856a1e64b947,0x1454100e6bce6,0x430ad2c78206],[]),
(0xc4388e0448f041663992310469f01e,[0x4c0ad30280cf,0x41618af80169,0x1441b9a778105,0x83521e5381cd,0x833a1ee69549,0x41341ec4956d,0x460c1eb4818d,0x10419cae4814d,0x8342927701a5,0x41331b07812b,0x460c1ec4816d,0x10419caa681c9,0x1441a1ee680a7,0x4c098ab801e9,0x413256f69590,0x83539a778105,0x2262d30280cf,0x6821caa039a9,0x22341eb68189,0x41618ab801e9,0x8341cae68149],[]),
(0x522790e110148f16100c3cc210401e,[0x10b01cc40c062,0x16e3284921403,0xa83b44c23803,0x64734c82c00a,0x835a8e533410,0x10b01cc410e0f],[]),
(0x81b0e10429cc0183d0e38d801381f8,[0x430a20d780ca,0x620a5a67820a,0x624a8c10220f,0xa441ccc7ada0,0x8c2ad0d018ee],[]),
(0x241f219a9331c081b19b0408603300,[0x2201dcb214ca,0x1201388d2a026,0x1a44806f12901,0x7128ab23023],[]),
(0x4971813a4024626040f38c00f381f8,[0x62640c153520,0x430994e481ac,0x4309a096818e,0x626a8c1031d0,0x165410063a5cf,0xab4100f324ee],[]),
(0x41f1943a4025820c50f60980039df8,[0x611220a0358e,0x4a68c28831c0,0x6a409a1641c0,0x620c1cd60149,0xa43ad0e7b4c0,0x43641010352a],[]),
(0x4971913a4024625040f18c00f381f8,[0x6269a0172540,0x620a92c3020d,0x43535903002e,0x16829cce0348f,0x4130d4d4c1c0,0xa459d2f73008],[]),
(0x5231121901106f3010098c308c5c20,[0x20e41c416a806,0x600a8ab3a450,0x14871c226c006,0x1630c0a053c47],[]),
(0x49f1843a4025824c40fe0180039df8,[0xe62a1eb0248e,0x620a9306818e,0x855b9e7680c8,0x16521da8781c6,0x165239e7400cd,0x8b395c87b4c0,0x430c1cd60149],[]),
(0x81f0e00431cc00a3d0e78b80001df8,[0xa43216d030ef,0x4309d4f6a500,0x411a9a04a20f,0x8629d8d02d0f,0xa621d8b7b9a8],[]),
(0x501f8f01843800a801e630f3e67000,[0x22231ae79860,0x641158f0282d,0x83130af0282e,0x412358e29860,0xe66ba0808122,0x22238ad61c60,0x20942da7014ca],[0x2a0e035e149d0660ca222c3f49015]),
(0x501f8781c038009801e33c01e7b300,[0x41490cd7b803,0x412392d61460,0xa66ba08100e1,0x22225cd79460,0xa66a13072c07,0xa63b56e02510],[0x41ee6b16a49cc520c41020448910c]),
(0x5247926124324126247904c47830de,[0x2041adaa400e5,0x6481ca86816a,0x41339ec6812a,0xc20a54d781cc,0x643a90b6960e,0x226b9e9530c7,0x460b9ec6812a,0x9019ca86816a,0x833c1cd58148,0x41718ea601a9,0x8382daa280e8,0x413254d601cf,0x261254e7b1a0,0x20322da72a900,0x4e0b589500c7,0xe450c107216d,0x1cd3a92121843,0x8382da72b948],[0x35f05b1463a5c8194810080b43243,0x41ee6b16a4a0e6290620804843245,0x40af6356751909704031100b4324c])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_20 : OK 16 L17.flatten (d16_0_20.map (fun x => x.1)) := bat_ok (by decide) d16_0_20 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_21 : List (ℕ × List ℕ × List ℕ) := [
(0xc130e004c00119a344a98314dc01a9,[0xc71844a03e0e,0x22798e3541c0,0x816190503dcd,0x1f019cca48440,0x1cd2b0040a166],[0x3e0e5b58941cc520c410283046025,0x2dd07a50d618e5104830283046031]),
(0xc160e004c00131a641eb0331f9b300,[0x1ae298414018b,0x1f01904138149,0x1e00b88329c46,0x6a790413c009,0x64129cf01c30],[]),
(0xc130e004c0010c83c46943847a00f8,[0x642a0cf681cb,0xcb635c580c80,0x20f1040919d46,0x1ae5948c01903,0x1c079ca40ad02,0x2253e0900ce6],[]),
(0xc118e004c0010c89c461c2c67e001e,[0x1852196d0406e,0x126115500342f,0x1f0128a1024c7,0x1cd22cc301588,0x1458192203c2d,0x64439ac79960],[]),
(0x50799e0100f00de00783c3c679801e,[0x1862bdc410061,0x1504ada8100e1,0x1a83ba0a20123,0x8e1b586400a7,0x1495c1c80b4e2,0x64735853bcc8,0x2095a90713401,0xac7986413801,0xc50b1a3111cf,0x12a82da8100e1,0xa663dc410061,0x1802bc411acc4,0x1052c2243d27,0x1a743a0a20523,0xe86ba0a18124,0x6473586380a8,0xed4a0ae8106a,0x1c3690c543007,0x1a77214924003],[0x41ee6b16941cc520c4102845404cc,0x41ee6b167314831040a4a04782b01,0x41ee6b1673148a48c4102047c2b10,0x35f05b145238c7404031240b4305c,0x41ee6b16a4a0e62906208048830cc,0x41ee6b16a4948838c4101848c3110,0x41ee6b16940c473040a21444c3111,0x41ee6b16a4948838c410184903113,0x41ee6b16a48c48398a10104943114,0x41ee6b16a49cc520c410204983130,0x41ee6b169414831040a31c4503131,0x31d05b50f304052254311c48c3134,0x316d741e8398aa48c410104943150,0x314b835e740405238c31240b431c4,0x394f641a31148b404073244983310,0x316d741e3104094148a31c4503311,0x41ee6b16941cc520c410284a83330,0x350b831c52254f3040311c48c3350,0x316d741e520c4941cc102845440cc,0x316d741e3104073148a4a04789031,0x316d741ea48c473148102047c9130]),
(0x50c78c61843840c60c60f63a667000,[0x8d1ba0810121,0x644a0ab6820e,0x64695100ad22,0x646ba0911501,0x4e0b586200e3,0x834b4a070a08,0x22398af7018d,0x223b8a03118d,0x223b1ae28ccf,0x1a37112814001],[0x41ee6b16a4a0e628c4101044c001f,0x41ee6b16a4a0e60948310046030a0]),
(0xc130e004c04119a344a98384dc01a9,[0xe97844a04068,0x127141e30054b,0x6a78829040e6,0x1430c1e700926,0x1f05082638069],[]),
(0x50f18c19813810c18f01b78a819c20,[0x226a0a4801c9,0x1ae120a449820,0x414248e801ab,0x22735682c124,0x414248d595d0,0xae23587080c2,0x8e2b586120e1,0x490a06b6820e,0x480b5702012e,0x226a07072d24,0x8e2b586100e1,0x1872bdc61a880,0x856b9e60b0e2,0x1a42b8060a0e2,0x85039e711981,0x1c42982d020ec,0x226a0a482dc9,0x8e33585004e8,0x1cd290060a0e2,0x416ba0928d04,0x224c1cd1950b,0x414c1cd59103],[0x41ee6b16a4a0e62902310046430a8,0x41ee6b16a4a0e6290620804683141,0x41ee6b16a4a0e62906100846c31a0,0x41ee6b16a4a0e629061008474401b]),
(0x501f8d81903900d801e330f8663300,[0x1c20b58428066,0xc56ba0812d21,0xc54a0eb6820e,0xcd2ba0808122,0x226b9e433065,0xc5381300b562,0xa66ba0909d02,0x22039e428d86,0x226b86433005,0xa64c1cd58507,0xc56a42081dc8,0x221b9e468185,0x53993013561,0xc56a44181dc8,0x209320eb028ad,0xc56ba0908102,0x1ac0b8642a046,0x1c32b58141049,0x1ac138a61a424,0x125320eb7320d],[0x41ee6b16a4a0e520c410184500073,0x41ee6b16a4a0e628c4101045c2910,0x41ee6b16a4a02731483100470308c,0x316d741ea398452250100c46c3094,0x41ee6b16a4a0e3118a10104803184,0x41ee6b16a4a0e520c410184a4908c]),
(0xc118e004c4010da1c668c2c67e001e,[0xaa119307b420,0x22814e903d46,0x141141e539920,0x1f048941398a0,0x1841b5c828166,0x4a094ef80126,0x414c1ea398a0],[]),
(0xc106e004c10161aa470832371190f8,[0xaa4be04018e3,0x1f0524c4380a3,0xaa8106933ce0,0xe91c1ea010ab,0x20f2a923334e4,0x1c303d613a045,0x36ad4911e08,0x285892373dac,0x1453c1e321920,0x415b5cc19808],[0x31a53bd041acc2541c10244304017,0x29602c089408c13bdc36b03cc4055,0x31a043ce409443541cb32440c4095,0x41ee6b16a4a0e6290620804584205,0x1c4c6c06b311054bdc10283dc4207,0x31a04bd0119885141c75a83b04215,0x35cf8292c59d061040520c4584225,0x29602c087408c14bdc36b03b84245,0xc0a5bd0d118812c1c93b03ec4285]),
(0xc106e004c101618a470832371380f8,[0x4140d8d79960,0xc9541e4680a3,0x1661306d0402e,0xaa23e0930ce0,0x126541e50106d,0x415b5cc41803],[0x1c4f83468590c9729810142bc4027,0x2d401b449410c179d8583836c4035,0x2d401b44f410c149d858383ec4225]),
(0xc106e004c10161aa470832369180f8,[0x20f194e901146,0x106131ee0102d,0x8329cca4820f,0x1453be0401923,0xc9515b02006f,0x8351cc57ba09,0xaa4c1e3018e4,0x20f2a4ca1b487],[0x358a59cc312081814097b83b84035,0x140b51d10218411b5897b83b84225,0x3e09521641b8a23358101c2684234]),
(0xc106e004c10161aa468832371180f8,[0x64541e6380a9,0x14548c90018ef,0x127241e500d4b,0xc723e0500d4e,0x83541e901ca6],[]),
(0x50c78c61043040c60c61f63a667000,[0x834a0ab7020d,0xc7139ec6a820,0x223b1ae280cf,0x22398af7018d,0x20922da82a860,0x8d1ba0808122,0x41714cc6bce4],[]),
(0xc1186084c0014da1c469c2c476401e,[0x645b9ac29900,0x64435cc79960,0x413be0a71920,0x184439a029963,0x1f0124ca3b420,0x414c1ea018e5],[]),
(0x508f93c12032011c20f80788e01df8,[0xc52356a01e0e,0xa63a9a45c1c0,0x611358e524e0,0x434b1ae79c20,0x2270d896bc07],[]),
(0xa00f06038234201818f07c06141fc0,[0x183089e440127,0xe9700222b070,0x434358103cee],[]),
(0xc430870700041c7c6c087980039df8,[0x221ad2c03e08,0x620be0c70169,0x231256c73e00,0x620ad2c401f0,0x437a56174180,0xe6729044b4a0,0x430b1cf58130,0x4362d21021f0,0x62625617ba00],[0x35cf4c14c59cc520c410200dc2087,0x296e83ca6410203b523130398208b,0x150e83d46590ed0812313039820a3]),
(0xd18081c4c0101e13e00d8b80f381f8,[0x4332d4103e0e,0x430be095814e,0xa8239ac300eb,0x43599e1829c0,0x625840f325d0],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_21 : OK 16 L17.flatten (d16_0_21.map (fun x => x.1)) := bat_ok (by decide) d16_0_21 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_22 : List (ℕ × List ℕ × List ℕ) := [
(0xd0309c0418101f038c06067cec61f8,[0x430be07700cb,0xa9729885b480,0x1097148a63560,0xa4525c86b160],[]),
(0xc046e084700831663992310469f01e,[0x1c9780c223023,0x8a40c0f2b8f0,0x1820b5cb480a6,0x1074c1e46a860,0x6453e0772500,0x1f0391a851523,0x103510ef82405],[]),
(0xc106e0044c08303e660434cf800cde,[0x1f0298874806a,0x83328ef838a0,0x41439ab79d80,0xc5541e349c80,0x8329d4f838c0,0x41435cb49d8f,0x1473112f1b8b0],[0x41ee6b16a4a0e62906208049c4055,0x41ee6b16a4a0e3104062904a04071]),
(0xc118e004c4018d91ce08c4cc6030de,[0xc713e0a71420,0x414c1ea59cc0,0xca11d2f81420,0x14613e0701429,0x642b1e76b808],[]),
(0xc4c0e00420c4608b9369be008ddc20,[0xa2241e900c28,0x414be0502083,0x458250403c23,0x222be0940c80,0x414c1e522060,0x20f2a50208083,0x41241e500d28,0x1f0088a46a123],[0x41ee6b16a4a0e6290610084ac4047,0x41078ca66b94462d2241c49c4055]),
(0xc00ee0044e0b005c63027c00f381f8,[0x624998d7ac20,0x430b5cb30189,0xcc1256d04023,0x1ec7002352447,0x1eb038c238468,0x4168d6c4b806],[]),
(0xc1068385032c02418e0b3f0181b31e,[0x6482d896bd40,0x1497b1640406e,0x201212f6b966,0x8a1b169041e7,0x531c48635d0,0x1441a4f07818b,0x414396f2a406,0xc5681013b850,0x203510a75b589,0x8104a67b9ab,0xa67002263507,0x20069d632a886,0x1441c1eb3812c,0x8a1b16f80127,0x1441b169381f0,0x190381442a466,0x645316f80127,0xa6035c838450,0x64641e93ad4d,0x645400b63527,0x20408a65b5cf,0x645c1e93b14d],[0x316d741e83a8c520c410244b040cc,0x14907b5cc5a9231190101c4a042c4,0x41ee6b16a4a0e6284041884e08911]),
(0xc4068e050c203301b81300c79e0cde,[0x8363e0672ca0,0xc55c1e46b060,0x107725410344c,0x226a9285b8e0,0x323e067316a,0xc5831634bc8d,0x1ae09d6954048],[0x20eb5358520c49804067b83bc4111,0x41ee6b16a4948838c410184b04113,0x39ab6292730c452040883c4b04131,0x10ac6a96742603119e10383bc8244,0x35cc5a5463a2010148313c4b0824c,0x3e0d72d8950403120e52184b082c4]),
(0xc04680e5c02302118382f1f5efc000,[0xe87b16974140,0x12a82d876bd00,0x642b9a10184c,0x22335c30148b,0xc5104835b9af,0xa620c41835cc,0x83694c28382c,0x22339a35948f,0x148641e72ad20,0x60214c2639b0,0xe95be0a03106,0x832b5c201830,0x22198ad72c80],[0x358a5a0e41c125104067b83c00491,0x14907b5c642d8a38c410244a00493,0x35cf81c4c599494040520c4ac0691,0x31ab51d0980c82299e10383c00924,0x10af839ac5a0c7504031244a0092c,0x8ef839ac59943215210204ac0964,0x20eb5359049065104067b83c04211,0x35cf8148b6190a38c410244a04213,0x35cf81c4b628c4184054a04ac4291,0x1d0a5b1a322602299e10383c08064,0x39b0790a833167504031244a0806c,0x8ef839ab628c84948100c4ac8164]),
(0xc160e044c0011d83c8ea8708e41fc0,[0x4309d307014f,0x221be0a724e0,0x620be0a3812e,0x430c1ea024e4,0x430c1ea224ee,0x430a9c7481f0,0x10b235cc014c9,0x2279d2a3406e,0x6251d2f83820,0x2280d6453927],[0x35cf3ad904292520c410180f4200f,0x296e818ef2b504189210303ac208b,0x150e834ef51964189210303ac280b]),
(0xc046e08470083166780231c47830de,[0x10a241e702465,0x186135cb01429,0x834280f2b8f0,0x416180e4bd6d,0x83541c53ac08,0x22335e959c0c,0x20f41ca34a88d,0x1ae59a0c124a1,0x83429657ba07,0x22618e973dab,0xc26040e4bd6d,0x8a40c0f2b8f0,0xe8041e34a88d,0x16c035c181845,0x41618095bdae,0x60229657ba07,0x64428053ba0f,0x83521c0395f0,0x20801ca44a86d,0x1118e973dab,0x1ae0accc21443,0x83029653c1cf,0x1ac580c22a430,0x1ac32d212c040,0x413256d79d80,0x41018e95b5ee],[0x41ee6b16a4a0e628c410104b40ab0,0x35cf820e62b16a484031104b40ba0,0x41ee6b16a4a0e628c410104d018b0,0x41ee6b16a4a0e6290620804d42a05,0x35cf820e62b16a488241804d440a5,0x35cf820e62b16a484031104d08b80]),
(0xc106e2044c08311e660c04c7818cde,[0xa6241ea3a460,0x188135cb01c29,0x83519c029df0,0xc51c1ea3a48d,0x224392f5a80c,0x416200e4bd6d,0xa68112a1bc07,0x833c1c02a966,0xb3b9ac18904,0x5341ea69127,0x8135cb61c29,0x64328ef038b0,0x1ac42d213c040,0x22025cf6a14c,0x642c1e658147,0xc5a20d124ee,0x11214f6b92b,0x83380a65be0e,0x20029d2d1b0c4,0x416214e6bd69,0x41425c06a98f,0x20f1a8a612481,0x832a8f0038cf],[0x41ee6b16a4a0e6290610084bc08d4,0x41ee6b16a4a0e628c410104cc18d0,0x41ee6b16a4a0e6290620804d84095,0x8e32152d43dcc32d410404ac40d4,0x35cf820ea331252040312c4b040f0,0x41ee6b16a4a0e1018a41884f48a05,0x41ee6b16a4a0e520c410184f88b00,0x35cf8196c4a083104072a83208b01,0x35c4440eb2a9266040313c4d08b10,0x86a5a5e471ca1041864343708c05]),
(0xc046e08470083166780131c469f01e,[0x22635c548166,0x1820ad26281ae,0x16c2b5c201830,0x22718ac7b560,0x83521c0815e7,0x416b1e62b92b,0x7520c9235f0,0x1ae58a0c0a4a6,0x416180973dab,0x22618ae6bd69,0xe8041e34a88d,0xc26040e4bd6d,0xc01392f5a82c,0xc04bd813b84a,0x4162d2d700c5,0x14703e044a066,0x64041e75a145,0x1078006a4bc8d,0x4c698a14b960,0x1820b5c548166,0x182098ae4816d,0x22698ac4b967,0x26608e95bdae,0xc12d2d740c5,0x834014f838e5,0xea03e0830c89,0x3521c4815e7,0x41698ab03989],[0x41ee6b16a4a0e6290610084b80097,0x41ee6b16a4a0e6290620804c00895,0x41ee6b16a4a0e6284041884c40b81,0x41ee6b16a4a0e6290620804c81065,0x41ee6b16a4a0e6290610084dc1464,0x41e90b9aa390651200c32c1cc2a05]),
(0x8780e007300c001e0663c3379e001e,[0x1cd2c022180c4,0x20f71822180a4,0xa6708900b40f,0xc50b9b078c40,0xe8131ea6a420],[]),
(0xc00e6404580a613c6c00798c039df8,[0x6262d2d70028,0x43639a143d60,0x1f031c8568149,0x617098b7b500,0x18312d2d70028,0x85041c83a966,0x858296833807,0x415b9a343d84],[]),
(0xc10ee0045808607c6c087980039df8,[0x611218b039af,0x430ad2c701a8,0x620b9ab78188,0x853a90f038d0,0x430a18d7816e,0x611392043d8b,0x625840d7250c,0x411b9ac7a568],[]),
(0x86c0e007180c100d9301b980eddc20,[0x228106503dcd,0x1c278c814c0a0,0xa20b9b01808f,0x450906e03e0d,0x20f2906d4044e,0x4171404835e3],[0x3588398a41816f141c90a81344055])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_22 : OK 16 L17.flatten (d16_0_22.map (fun x => x.1)) := bat_ok (by decide) d16_0_22 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_23 : List (ℕ × List ℕ × List ℕ) := [
(0xc430e00c380418b31cce69802c45a9,[0x4643e0722460,0xe38250603c41,0x1856902a43960,0x16a7048c4b4a0,0x624be07020ce,0xe68212203c6d,0x128399e28106d,0x10938c4f0b8d0,0x16c0b5c581140,0x1f031d2368448,0x145239ab78580,0x1f0188c8490ee,0x81615ca6bd68,0x1cd5952a23c2c,0x2452d8d4c0ae,0x1ae5b0a40a150,0x5531e40a1cd,0xc5960d72024],[0x358a59cc820c417a6050383d40095,0x28e1031027c0c46aca34b849c00d5,0x31ab521e7190b0300224b83d40528,0x41e1031623a8c4438a36a449c052a,0x2f818837358b29d0252449c0728,0x41078ca66b8482296c3a449c0895,0x2d4418450024ef2b0c86b83d41320,0x28eb4a18d83cc51048303849c1360,0x2f810c54ad8d19d0253849c1720,0x2963240a148106135e76383d42884,0x41ee6ad8851cc51048302449c2886,0x410794645a448329ac3b849c2894,0x106b520c76b2057a4410383d44051,0x3e000890c51ca36acc44b849c4055,0x35cf818a30816c228483a449c4251,0x2404184b052de7135066383d45240,0x2d2f81065081ac328483b849c5250,0x3e0b4a04d3a8a6600640b849c5260,0x12c68a0552cc708d0f2383d4840a,0x1d400896c83ca3438c46a449c842a,0x39b078c860050229d8b52449c8c0a,0x123240415a8c82b0ef6b83d4a802,0x1d4e6ac487c0a6600640a449ca806,0x2570794c40050219d8d53849cac02]),
(0x8618e005070c00299c063d0066701e,[0x20209d65301ae,0x41835c6280eb,0x2063b5c00b102,0x1c6789070c009],[]),
(0xc418e08438040cb19c6d39c006701e,[0x8c1954b035c8,0x1ac22d0554060,0x470c1e9400c5,0x64539ab0158f,0x470c1e62a500,0x223c1e628128,0x836154e43d6d,0x413a12f2b8d0],[]),
(0x866062070c0d00079180f8c8663fc0,[0x1cd18904801e1,0x22741e403467,0x416c1e30388b,0x64141ed0202e,0x2273e0303489],[0x31af820e62816e488811a82045015]),
(0x86c06027180c100d9301b980eddc20,[0x1ae289100808f,0x605a6026382a,0x4173e0503489,0x226c1e4038ab,0x85139af02030,0x45839a403c23],[0x20eb51062081b033dc92b01305051]),
(0xd0309c0498101b3033006668ac45a9,[0x284b5cc500b0,0x10d224ca64005,0x1844144e4bc0d,0x263c1e35016d,0xeb341e30044a,0x6b13e07004ce,0x812b14d7012f,0x125235ca60500,0x4303e0762cce,0x242a5ee6818a,0xe68016253c6d,0x1403408d3a50b,0x184439a513d20,0x10d22989040a6,0x1c013d0c59483,0x80621e2699c9,0xa94314d0048e,0x10d0120a2a4cc],[0x41ee6b16a4a0e6290620804e400aa,0x41ee6b16a4a0e6290620804e80945,0x3e0a6356e290624a0e60804e81055,0x41ee6b16a4a0e6290620804f01845,0x254b63dd020d07104c50342282311,0x2d4c695e0188e6811280b83cc2611,0x29602b5ec81128188e60b83cc2701,0x200d62969205e7808c51b840c4251,0x358a5a207314417a4830383b44611,0x35807a86b39a024a0a40b83f85841,0x31ab53c604a0a439a020b83f89805,0x1095316d808c5205e71b840ca105,0x31a742e0a7a483314410383b4a501]),
(0xd0309c0498101b3022206668ac45a9,[0x284b5cc800aa,0x8e431622bc09,0x812b14d7012f,0x10a235662c009,0x6203e0662cee,0x18e03d2519022,0x14d040a932027,0x7341e36844a,0x1256b14803881,0x125620206a9c4,0x12d2a98804081],[0x3dcd6296980ce8208a608041004aa,0x41ee6b16a4a0e6290620804ec08aa,0x3e0a6356e290624a0e60804ec10aa,0x2d4c6c12e2144131de3020340188a,0x296e8352c31de32144102034018a8]),
(0xd0c09064e0100fc00b8136cb81cc1e,[0xe4198ac535c0,0xec214ce03c6d,0x643b5cc500a6,0x225be090150e,0x87698ac53860,0x1872b9a40986f,0xc5611e71a9cd,0xa6639a3790e1,0x224aca043a0f,0x83698a753980,0x187339a40146f,0x6461c066a9c5,0x833b5c554186],[0x2d4c6c12e20c41018ef2a03601815,0x35c42c10f59cca484031300a85850]),
(0xd0189184e0100fc00e0433ce060cde,[0x225be0901d0e,0xc5235cc01c6a,0x4179d096400e,0x83700a65a98f,0x84adaa79202,0x67615e16a5c6,0xc70ce5234cf,0xa6181aa6408e,0x414ace043a0f,0x830314d714cf,0x20389ee82d89,0xa6235cc19c0a,0x705356830525,0x2012cef83928,0x10b03e0220523,0xd328f0224a3,0x18b43c221b924,0x5334833a990,0x1ae1b0a679c81,0x413be0962c0e,0x5698643b950,0x64500a6439ab,0xa1b56832485,0xf42c2223923,0x2094002269d6a,0xa62314d01c6e,0xa6035cc810ea,0x1285c1e153440,0x830298d414cb],[0x41ee6b16a4a0e6290610084fc0714,0x3e0e6a50c5a8e628c410102b40a13,0x41ee6b16a4a0e1018a41885041885,0x41ee6b16a4a0e6284041885081891,0x41ee6b16a4a0e31040629050c1941,0x41ee6b16a4a0e6290620805142415,0x41ee6b16a4a0e3118a101052c5184,0x2d2f81cc56b083129010384b45904,0x41ee6b16a4a0e520c410185385940,0x41ee6b16a4a0e520c41018540640c,0x41ee6b16a4a0e628c4101054c8710,0x41ee6b16a4a0e520c41018560a070,0x41e95990520c4c6840a3b84b8a411]),
(0xd300918483100f062e0430f8663fc0,[0xa63b5cc82120,0x12c71d067b4a0,0x107730a90b4cf,0x4103e0462c67,0x417ace0241c3,0x107499ee68185,0x1262b148701a7,0xa64b5cc400ea,0xc54b40754188,0xc54b40a64107],[0x2d2f8290731483131a10384cc5184,0x2d2f81cc552083131a10384d05884,0x29c6440ef4b5831040522c0a05980]),
(0x82e0e0071c0c00079184f8c8603fc0,[0x2221e0d7ac60,0x228116d71c03,0x1f0700624102a],[]),
(0xd0309c0498100f3022807638ec50f8,[0x185239a978d00,0x125235cc00d0a,0x20659d0a13401,0x415be0700cce,0x2278cc76400e,0x223ac607ba06,0x12d2a0602418a,0x1a84920a2980c,0x18e1bd2509002,0xac4b9a403d03,0xc03adaa1120f,0x2058a0770ccf,0x148235664c005,0x9051927405ab,0xa340883a5ab,0x1f031c4168d6a,0x113e0770d6c,0x148012064b565,0x120434ac50c90,0xa4435cc53d26,0xe0341e268d6a,0xa02312d78d0e,0x16d520e931604,0x1c663d0412ca1,0xa04906e43d8a,0x1e00b8cb1904c,0x882b5cc50126,0x125435cc50c80,0x125435cc50c04,0x20602daa09d02,0x2200cc763e0e,0xd001d0a0ada2,0x1c063d040aca2],[0x41ee6b16a3150920c4101c4fc0658,0x3dc428c466250b3c1a10281740748,0x41ee6b16a4a0e62906208050008a9,0x39e100867520a45c12c3342701055,0x41ee6b16a4a0e6290620805181821,0x41ee6b16a4a0e62906208051c1829,0x41ee6b16a4a0e62906208052018a1,0x212a5bdd0399a2290610300742314,0x41ee6b16a4a0e6290620805242489,0x41ee6b16a4a0e6290620805282491,0x3e0a6356e214414a00730c5282509,0x3e0a6356e20c413140941c5142581,0x41ee6b16a4a0e62906100853c4078,0x1cad6296920de8818410384304254,0x35cf829073156c20c410244bc4258,0x41ee6b16a4a0e6290610085444458,0x3e0532d0920cea6b0410384c44650,0x41ee6b16a4a0e6290610085545054,0x2d2f8290720dac314410384bc5058,0x41ec038ca4a0eb290611345185821,0x1c4a4c18f1950d219c102c2806218,0x25675410f3144120c0c6b84d88981,0x41ee6b16a4a0e62906208057c9805,0x3e0a700cc290624a0275b45309821,0x14e95b54e330831040883c4d49881,0x39a75410f20c413140c5a44d8a181,0x41e9599056b0831040a3b84c0a501]),
(0xd0069c04981063223061878a819cf8,[0x496a0610394c,0x1034a9c28002d,0x41435c950d80,0xeb341e500c8a,0x22639a978d00,0x663c1e55016d,0x414b5cc53d03,0x663adaa78205,0x4299cc3a1f0,0x411a5ee5300d,0x4299cc821eb,0xc7041e56ac8a,0x1a8524c00b202],[0x41ee6b16a424c710c052044e80155,0x41ee6b16a4a0e6290620805101055,0x2d221bd10234e57198102827c4207]),
(0xd0189c0498100f283180363a0670de,[0x891b5cc50105,0xa84a9c48006d,0x1e8638c11ac44,0x64639a979500,0x64435c951580,0xeb818a013d41,0x832a5ee6b00a,0x113e0772ccc,0x12468c0563948,0x4103e0b618ee,0x4132d007ba07,0xeb800c12bc4a,0x834b0a043dae,0x4132d8f83807],[0x2965208e3830c8684097b8370a181])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_23 : OK 16 L17.flatten (d16_0_23.map (fun x => x.1)) := bat_ok (by decide) d16_0_23 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_24 : List (ℕ × List ℕ × List ℕ) := [
(0xd0309c0498101b20b3006668ac45a9,[0x884b14d718a0,0xc13adaa78203,0x1c613d041958b,0xc13c1e35016d,0x125435c050584,0x16313e07704c0,0x1256902063948,0xeb341e350440,0x1042b14d71809,0x1633882033a0f,0x125235c050588,0x10d4a984818a0],[0x31ae7acaa4260131c602083d802aa,0x41ee6b16a4a0e6290620044ec04aa,0x41ee6b16a4a0e62904100c50006a8,0x206f7320d2192229d6a08047408aa,0x41ee6b16a4a0e6290620805301824,0x31ab03a0a4a0a4398620bc3f81864,0x41ee6b16a4a0e62906208053418a4,0x41ee6b16a4a0e6290620805485068,0x3e0d0282e2904b4a0e61b05185824,0x31a05ba0f4a062398a40a83e85860,0x3dca490c383168104e503442490a4,0x41ee5006d4a0e6291620b04f09824]),
(0xd300918483110f06360430f8663fc0,[0x415be043806e,0x1262a0ee5018d,0x4b0be0470067,0xc92b14d70107,0x227ad8e180e4,0xa64a0ec501cd,0x223ad8f80dc0,0x1e20ad8e180e4,0xc5620e96a9c0,0x227ad87241c3,0xa64b14d3810e,0xc54b4e04418a,0x1262a0ec539a0,0xc54a0ee6818a,0xc56a60041d4c,0x9419ec51dcd,0x4103cee1ad84,0x189320ee6bca0,0x227ad87201c3,0x4102c6473e07,0x645c1e10344a],[0x41ee6b16a4a0e520c410185501883,0x41ee6b16a4a0e520c410185884780,0x35c63c16f42923104052300a45940,0x41ee6b16a4a0e520c410185b06940,0x15cb641af5250100c473100b06980,0x41ee6b16a4a0e520c410185c48470]),
(0xd0069184831503260678033e60331e,[0x83441eb69d20,0xc5134ea0402c,0x22330ee6bca0,0x1641c1e850127,0x8b1a550780e8,0x835c00853527],[0x41ee6b16a4a0e520c410185588170]),
(0xd01896048c1403981980303679b31e,[0x107225aa0406e,0x644258e53ce0,0x1072352a0406c,0xc5141eb6a420],[]),
(0xd0069064e011438801e600f3e7fc00,[0x64134aa0402c,0x41230ae6bc60,0xeb33e0971500,0x169441e7014ca,0x10649da07b20b,0x83115aa74020,0x412158e53c60,0xe642d8f4b810],[0x41ee6b16a31c43025052044f00155,0x2d2c538c4820a76840313c3204113,0x2564728cc29e0868c4103c320805c]),
(0xd0189184e01103a0078033cf818cde,[0x83399ee53005,0xa621daa0406e,0x12812db00282f,0xa6234ea64060,0x225a1c0831e9,0x4102d8f821c9,0x12b8010253c27,0x1024840d7b20b],[0x358a7020b10de7325052043f81115]),
(0xd0c0901ce01053820c618638ec50f8,[0xe23040a60dae,0x16523e0900d0e,0x88495a07b20b,0x169441e550c80,0x2231c0e68d8a,0xcd6002722848,0xcc680e243824,0xe23040e68d8a,0x1692a060229f0,0x2269e0060d46,0x4131c0a60dae,0x8f414cc5b809,0xd05356911101,0x1654906043a0f,0xe2098606a9cc,0x8f021cc494cb,0x18a698e243824,0xcc3b9a179040,0xc0639a221c2f,0x1c863c2722cc5,0x1004914d79a0b,0x98206b6bd44,0xa023e0b60d0e,0x4101e0a6346e,0x10922db0028af,0xd0a986820e2,0x94416568c8a],[0x41ee6b16a4a0e62906208055c0155,0x41ee6b16a398a41040940c51c06a1,0x41ee6b16a4a0c520c4101c50406e0,0x3e0a6356e10d28398052045341129,0x41ee6b16a4a0e6290620805681891,0x41ee6b16a4a0e62902310056c18a8,0x41ee6b16a4a0e62906100857018d0,0x3e0a6356e214414a00730c5681909,0x41ee6b16a4a0e6290620805741911,0x41ee6b16a4a0e6290610085781950,0x3e0a6356e20cc54a04101c508240b,0x3e0a6356e105283980520c5202429,0x41ee6b16a41cc520c4102458041e0,0x35cf829075b0c520c410244f44360,0x35cf825073154c20c4102c4e043a0,0x41ee6b16a4a0e62906100858444e0,0x3e0d72d025118538d210184dc46a0,0x25675410f20cc56b0410384f48813]),
(0xd300918483110f20360030f8663fc0,[0x1620be0470067,0x227ad8374087,0x2223e0b61c60,0x4122d8f83860,0x14c6a0c9200a3,0xa64240a61dae,0xa64b4e064148,0x16278407241c3,0x1264140a71dac,0x188035c5224c3],[0x41ee6b16a4a0e628c410105641813]),
(0x8238e006130c00518c69363988701e,[0x2243e0601dc5,0xc2820e173da0,0x645954903d8d,0x1452240b1b98f,0x644b1ea29c0b,0x1af01d02184c4],[]),
(0x8270e006160c005388ea747b1001f8,[0x103309c1041ed,0x43439a17c0c0,0x436c0c103907,0x62784c83b5c0,0x2061b9a812c01],[]),
(0xd0189384e0100fc0078033ce060cde,[0xcd2a98480067,0x169120f00282f,0xc52314d01c6e,0xa6235cc51c60,0xa66a98383887,0x224ac0743a0f,0xad5192723203,0xe84c04b5002d,0x224ac0f83907,0x1305a0e10344a,0x128041e26ac2a,0x224ad877ba08],[0x3e0a6356e424c10148311c5581940,0x2d2c538c4441e100c453b43201941]),
(0x82e0e0068c060027c1f400f9e03fc0,[0x833882e041ed,0x6478827035ca,0x6479d4173440,0x43091aa3820f],[]),
(0xd0189e048c100f18198033c679801e,[0x8d1a988300e5,0x1072314d72460,0x107235cc52460,0x1a7520a34b090,0xc57802b1c044,0x646a988338e5,0x415bd2e2b006,0x2002adaa124c1,0x4178166740ac,0x112ca64c1ee,0xd42883818e9,0xa6041e16ac4a,0x836a988300e5,0x1a851c091b204,0x112d8e825e6,0x833b5c82818a,0x1a0228e82c066,0x14d800e831125,0x83680e833985,0x14c3b48349510,0x64680e82b946,0x643b14d7010f],[0x41ee6b16a125073148100c53c0654,0x41ee6b16a48408398a41885801815,0x41ee6b16a4948838c41018590481c,0x41ee6b16a494831040839859c9901]),
(0xd0189384e0100fc00e0033ce060cde,[0xcd2a98480067,0xa62314d71c60,0xa6235cc51c60,0x16803e0220523,0x414ace043a0f,0xa66a98383887,0xad329833a090,0x1a5519271b204,0x1418356838d25,0x16c43c411b924,0xcd514071b204,0xd828a6410e9,0x415813079d0e,0x16043c4123923,0xd32a071a4a4,0x1304002269d6a,0xd2a864820c7,0xa61b5cc81c8a,0x64700a65a98f,0x414816f83907,0xa63b5cc50c10,0x642b5c64018a,0x2035356930505,0x415a5c041df0,0x10b781211c044,0x833314d780ae],[0x41ee6b16a31c494148100c5440714,0x41ee6b16a4a04101cc520c5841885,0x41ee6b16a4a0e31040629058c1941,0x1cae6ad49820810198313c4b45904,0x41ee6b16a4a0e628c410105b88710,0x41ee6b16a4a0e520c410185cca070,0x39a95c18f41cc100c45228594a430]),
(0xd0188e048c100f18381030c679b31e,[0xa60c1eb6a849,0x107235cc52460,0xc5141eb02829,0x1071b5cc8248a,0x2232d202ba0f,0x644314073da7,0xc5809404bd61,0xe8235cc52403,0x7435cc8248a,0x41599c0825e5,0x83621e03a9cd,0xa0341eb68949,0x22480a663e0e,0x64500e85b9af,0x834314d73ce0,0x18a19dee6a488,0xe1b16f40487,0xf12d8e31025,0x2232d30038af],[0x41ee6b16a314831250101c5881234,0x41ee6b16a49483120e10185941834,0x41ee6b16a4948838c410185981910,0x354f4b910604073148312c31c1930,0x148e6ad493a1868040313c4cc1950,0x41ee6b16a49cc520c410205ac5830,0x35cf82d8650c452040941c58881c1,0x35cf82d8950c452040839859484c1,0x35cf82d89520e5204031185988640,0x35c42a96749a0860c4103c4cc8650,0x25ea6a1cc81cc100c4522c31c86c0,0x35cf82d8951487304031205aca4c0]),
(0xd0c090e4e0100f880d8036cb81cc1e,[0x8d1a986280f0,0x833b5cc280ca,0x12b120b00282f,0x836a986800e5,0x64514c7839a0,0x1a419e0560146,0x415a1cf83009,0x224ac0f83905,0x415a5c0415f0,0xa882da90bd42,0x1a41a987280d0,0x109801626bc2a],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_24 : OK 16 L17.flatten (d16_0_24.map (fun x => x.1)) := bat_ok (by decide) d16_0_24 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_25 : List (ℕ × List ℕ × List ℕ) := [
(0xd0189384e0100fa0078033ce060cde,[0x1a62a98480067,0x4b4840743a0f,0x643314d720a0,0x224ad8f83907,0x224ac0743a0f,0x1620a5c081de8,0xa6235c051d83,0x1303adaa12001,0xa66a98480067,0x12b120f07a820,0xc5690e01b94c,0xad5190383087,0x4102d8f3a1d0,0x13059d010344a],[0x41ee6b16a41cc520c41024590418c,0x2d2c234ea441e100c453383209881]),
(0xd300938483100f20360030f8663fc0,[0xc92a0ea701ac,0xc569d0903950,0xc56a98880127,0xc551d09039b0,0x1a53298880d27,0x1266a0e50394c,0x158883741e7,0x648002b6bc4a,0x18a434a61c124,0xc56a0e963940,0xcd2a98980107],[]),
(0xd0c0103ce01053c00c618638ec50f8,[0x470986e5018d,0x223314770da0,0xec139a603c23,0xe6135cc53c20,0x1095c1e4534a0,0x522d8e80de9,0x416a98700cd0,0xa022d8e40df0,0x1654906043a0f,0xab225c080de8,0x1a35002783049,0x1ae33041780e4,0x223986e6818a,0x1652013070d0f,0x10922db0028af,0x20050d0b11521,0x1863b9a10104f],[]),
(0xa4c10419461463319091883c0c50e6,[0x4a0b966680e8,0x4a684c702dc8,0x1cd11d0a00c26,0x14209d0e581a6,0x463840b6914e,0x1420990d581c7,0x2259a0053887,0x5241e940d6c,0x1aa3b8411a0c0,0x1c2684083c146,0x2253566410ee,0x413a9cd5a0c0,0x141309cd5a0e0,0x8082d850bd22,0x4171900511a7,0x22728c742da0,0x102212510d81,0x4151d0e5c1a6,0x14209d0d301cb,0xf5a54728cc4],[0x41ee6b16a4a0e6290610085a00293,0x41ee6b16a4a0e6290610085a40453,0x10663a50a62dae2c1e10085a00613,0x41ee6b16a4a0e6290620805a80651,0x41eb38c48339ac229210142800683,0x10663a50a62dae2c1e10085a41093,0x20ec6adc5028c9141e32042b81161,0x10663a50a62dae2c1e20805a81291,0x20ec6adc5028c9141e32042d42161,0x20ec6adc5128c9241e100c2a83160,0x41e9301455b9ac120e32042d43821,0x41e9301455b9ac120e32042b83841,0x41e9309455b9ac220e100c2a83860]),
(0xd300138483110f06360030f8663fc0,[0xa66a98901d10,0xc92a0ee5018d,0xc92b14d70107,0x1092b5cc53cc3,0x8303e0142c4d,0x189339a83bca0,0xc56a98919d10,0xc54b4e04418a,0xa64314901dae,0x415bcee1b004,0x128335cc03caa,0x645c1e153440,0x41781636408e,0x126620e56a9c0,0x1cd424c51b14f,0x227ad8e19c04,0x125320ee52d8d,0xe3b1624bc26,0x4102d8e23cf0,0x6482da00bd42,0xc53a60a6340e,0x4b004643be0e,0xa64b14d3c10e,0x113cee23163],[0x41ee6b16a314831250101c52c0784,0x41ee6b16a2900941cc31045480895,0x3e0b490e5635c830c410284a02690,0x39a732d2c441e3114810284b02780,0x41ee6b16a4a0e3104062905d08071]),
(0xa431070141941b3c10305e030315a9,[0xca3910e281ab,0x1ae29d460a080,0x14629dcd0208b,0x8b5144f3a406,0x1c7320ad00550,0x1473110d581c5,0xe653964440ad,0x1c73150d20540,0x38082c4bd0b,0x1463910d589c5,0xca3b964408ad,0x1cd51507204c0,0x14432da503ce2,0x1c83b6013300a,0x853280d5bdc7,0xea33964400ad,0xc7538082c1a4,0xc75150e5c1a4,0x1c651c082c1a4,0xea339654008d,0x1473356570088,0x862a80b708ed],[0x41ee6b16a4a0e6290620805b402e4,0x41ee6b16a4a04131c8500c5a80474,0x41ee6b16a4a0e6290620805c80654,0x8242a50762d466b8707805b40664,0x41e9620ed5b883314410282e406e0,0x18aa5a5c302187690507843041138,0x40c6adc43a8a3324507a02b81158,0x14073250262d416b89078c5a812a4,0x8242a50762d466b8707805c812c4,0x18aa5a5c302187690507843082138,0x40d62dc43a8a3324507a02d42158,0x40532dc43a9836a4507a02f03118,0x41e969d4c5b883314410202f03818,0x41e46810c4b8675a8462843083828,0x41e46810c4b8675a8462843043830,0x41e931d455b883634410202d43a08,0x41e931d455b8836b0410202b83a10]),
(0xa407046158158307921508c067cf00,[0x835396268028,0x8a1890d581c1,0x1441b9624002d,0x4a684837adc0,0x6452d060c002,0x222356a73c60,0x221a80b6bc8e,0xe0641e942ca6,0x836a808099c2,0x1202be070ad82,0x645050e141ab,0x1c8680642c14c,0x2203c8a4b565,0x2252da37a480,0x2003212721583],[0x10663a50a62e051040d73c5a0044d,0x292e321eb6360708c45200414062c,0x8242a50762e03028cd73c5b40645,0x41ee6b16a4a0e628c410105bc10cc,0x41ed62d49398a4189c10201801107,0x41ee6b16a4a0e6290610085c012c4,0x20ec6adc912890794c100c2d82107,0x3e0968c4e21547430c102c1b822c4,0x41e96814c5b84838c853042f03805,0x41e931d455b8831040c6a02a83a01]),
(0xa0991c0108d04ee64004c23269f01e,[0xc50c1e25016c,0x647250702da5,0x874356373d20,0x16d221e701869,0x1cb42483014f0,0x41618b002d4f,0x10d49d40199c4],[]),
(0xa00f1c011610e2c3c00275871381f8,[0x1237082802da6,0x434356173d20,0x430a5eb700c8,0x1cb1990904022,0x436852e0190f,0xc84b96100c50],[]),
(0xa219118110d20e9e4010c83e060cde,[0x1ab490e6780a3,0x833356973ca0,0xe8809815bd40,0x16e292001a0c9,0x8930c0d5bdc5,0x41620f07ad40,0xa66a48302dc7],[]),
(0xd0181e048c140f801980330679b31e,[0x64435cc03cea,0x1072352a0406c,0x4132d8f838a0,0x107225aa0406e,0x41599cf2b010,0xa613e000b56c,0x1076920a62403,0xc513e0c0342b,0xe82352a6406e],[0x31a05ba0f5250311cc52043e80855,0x29646b9f060c47304094143e008d1]),
(0xd300938493100f062e0030f9e03fc0,[0x1a62a989020f0,0x6412cf07a820,0xc92a0ed72980,0x1262b5cc3810a,0xc54314901dae,0x1a62a98938110,0xa66a60760148,0x1a53a98682123,0xa6535c983107,0xa64b5cc3810a,0x14d3c126200a3,0x835895079c01],[0x296e8352c3988103ca31203641944]),
(0xd30090e484d18301a386063a66701e,[0x832a98d02130,0x1241a0aa601ae,0x834b5cc50105,0x644260a615ae,0x14d2c12410061,0x6d2a98982081,0x836a9892b910,0x834a0ad72980,0x836a989820a0,0x64620a9329ae,0x22041e66ace5,0x83620a9729a0,0x1a41a98880125,0x22041e651d6d,0x891b14d720a0,0x1a55412413061,0x413acb03280f,0x1e601d0e12d81,0xcf3ad8e12001,0x16678022440ee,0x4159d5079406,0x646950953990,0xcf02d8e09d02],[0x3e0a6356e3150920c4101c54c244c,0x3e0a6356e3150920c4101c5b8844c,0x10ec6c1cf2a968484031182eca00c,0x39a75410f3156c20c410244cca04c,0x39a7515643410c78c410244cca40c]),
(0xd0189e04cc100f18380030c679b31e,[0xd02a5626802a,0x1a83a98448070,0xe82314d72460,0xa612d307a820,0xd0494226ac0a,0x14d40130218e3,0xe86a98383889,0xa68256253c2d,0xb0498ea0ada2,0xed520a91b204,0x18a1b5072a486,0x12b0c0a642847,0xd04940a0ada2,0x10d51c0923203,0x25309a95b20f,0xe34120a72dac],[0x41ee6b16a3148940c4101c540061c,0x35cf82d86525052040311c5400943,0x41ee6b16a4948838c410185d41910,0x41ee6b16a49cc520c410205d81930,0x21897b9ab514831040734031c5830,0x35cf82d89520e5204031185d48640,0x35cf82d8951487304031205d886c0,0x3d2c435ca58c4521cc104031ca4c0]),
(0x8a6046057020c30001f0f001e7bfc0,[0x441c1210358e,0x64089af8012e],[]),
(0x88605805c020c0601800f0f1e7bfc0,[0x626902f83960,0x4460dc103e0b,0x6279161731a0],[]),
(0xc3003303063e003000e18070e39df8,[0x1673154920110,0x89414e66016f,0x1052258033d67,0x1303ac85030ca,0xec2ad0982880],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_25 : OK 16 L17.flatten (d16_0_25.map (fun x => x.1)) := bat_ok (by decide) d16_0_25 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_26 : List (ℕ × List ℕ × List ℕ) := [
(0x94618019430730e65e00f33061b300,[0xa6539e8600ed,0xce2a84d38188,0xa67284c381a8,0xca2b9e8600ed,0xc57282c43da7,0x4182dcd23003,0xc5730ea13da1,0x64801275bd01,0xa6039a143047,0xe87806954086,0x225c18d23803,0x1ee3a8692b106,0xa66b80a0a182,0xe81be0930085,0x645c1e90a002,0x2d6396234005,0x8302d090c1e2],[0x41ee6b16a4a0e1018a41885dc0075,0x41ee6b16a4a0e6290620805e02055,0x41ee6b16a49cc520c410205f8a2c0,0x402f7358b52507314831005fcb003,0x41ee6b16a49cc520c41020608b300]),
(0x4b31431c80060dcc4c6046088c50f8,[0x221ba0c018e9,0x22341cc50ce0,0xc23840e8218a,0x663c1c26002d,0x1e54ad4403503,0x1d00b14333447,0xe1141cc0186a],[]),
(0x4999598400cf0067e660c0c6183300,[0x1464c1cc100a1,0x12a29a017004c,0x6442c2f034ee],[]),
(0x4b074364800633c00b81360a01cc1e,[0x64714c704189,0x64341cc514e0,0x187218b073460,0x67241cc018aa,0xe4341cc0146a,0x6481c0c338aa,0x6461c10328ae,0xec341c40146d,0x8372987440a6],[]),
(0x481f4f04800633062a01303267fc00,[0x642b9e202c29,0x835bdc251420,0xc7431500352e,0x2074b14603505,0x225bdc469460,0x165111af70403,0x20e49cca2b50c],[0x10c30412f2856241d8e6a807c2055]),
(0x9419860140c4cc39c78c3cc600001e,[0x64339ea3b0a0,0xef3002222ca3,0x1c438c056a8c8,0x8a70c0c33da5,0x1c33a904331a5,0x837290c301a5],[]),
(0x4b31431c81060fc00c6186088c50f8,[0x411a990018e9,0x413315070ce0,0x18a389a608203,0xf01314303426,0xf01298333420,0x207618626a820,0x4181c0c53866,0x463840e52190,0x66131500b4ee],[0x10c30412f3b04b735450a007c0645]),
(0x9419860140c4ccb98f8c38c600001e,[0x64339ea3b0a0,0x8a1b9e6680ac,0x223240f3acb0,0x1222c1e13acc0,0x8a70c0c33da5,0x647290d28186],[]),
(0x48674664c003c318380030c061b31e,[0x14c81128180ed,0xc512d2f72820,0xe82315072460,0x1692bd40134c1,0x14c3c0834b500,0x1ee289490b4cb],[]),
(0x46474665040c3380046c090469f01e,[0x6459ca803209,0x832ad8801e0a,0xe8231700346e,0x20822d8503467,0x83441cc280eb],[0x3e0e2ad4419d21020c26b03b00895,0x41ee0940830da76088952c3c88815]),
(0x4b074364840633c00b80360a01cc1e,[0x64618b0028ee,0xc5391aa60203,0xe41c1cc280ca,0x18a391b0300a3,0xe480c0663945,0xf0618a46a860,0x1ee4854b2b502,0x8638c0e8218a],[]),
(0x481f4f04840633062a00303267fc00,[0x1657894468061,0xe6431500352e,0xf04b14603505,0x2222caf73460,0xf0329890150d,0x7341c96a18a,0x64280224b9ea,0xab1894e7b481],[]),
(0x411f59851000f2261068f4fe000cc0,[0x14933170734a0,0xc5541cc58127,0xc53ad9022543,0x8301d02305eb,0x1673006483caa,0xc55a8834b8f0,0x11206463dcd,0x64039e830445,0x60390412b9e6,0xa6524eb6020e,0x20e32d8a2b527],[0x41ee6b16a4a0e628c410105e40253]),
(0x4999598400cf0261e600c0c618331e,[0xca2a4416020e,0x1462c1cc10121,0xa6829a24802c,0xc55303073520,0xb3bc2223503,0x22725a5440ca],[]),
(0x48d94c1c8406330e3066060a01cc1e,[0x1220a0aa7020c,0x6459d45701e6,0x8b1bdc6280ea,0x414b15073500,0x645bdc6280ea,0x2024840c2b50a,0x414a0b06014e,0x41431500352e,0x122820a10394c],[]),
(0x44274665000c3380046c090469f01e,[0x833b1680160e,0x645a14583807,0x16e20c092a8e8,0x2071ad884b480,0xe82317073460],[]),
(0x40e75865000cc2381068343980331e,[0x4131d0f734a0,0xc5439e149c40,0xe8119af2802e,0x4143dc669ca0,0xe9728642ad86,0x12a02d9028c86,0xc53bdc10204b,0x1cf309670b4a8],[0x3e0e4ad483948100c466b03c4204d,0x41ee094022296830da93b03c82055,0x3e0e2ad4640c41024e46b03d02245]),
(0x4a29431c80060fc00c6186088c50f8,[0x2270cc702989,0x418298740cc0,0x14e1206932c20,0x4161867029d0,0x2281d060394c,0x14e00cc2584e9],[]),
(0x48b94c1c8006330e3066060a01cc1e,[0x1ca2150958460,0x8b1bdc7018aa,0xc5591a7181ee,0x64718ab03ce8,0x1280299018444],[]),
(0x4999598400cf02666600c0c6180cde,[0x149641c6100a1,0x10b3bdc410061,0x18a4c1c6080a2,0x22780e86a970,0x1491020c39828,0xb43c83134e1,0xe85bdc30a482,0x149641c511cc1,0xeb020640bdc2,0x1075bdc410061,0x1805402233525,0x189028c50c1c2,0x418012a6a18f,0x12a0ba0c41847,0x1508e882d2c,0xe80816f51049,0x121508b03bd88,0x1ee41c834956a,0xe14086f54169,0x224416f534e9],[0x41ee4990a6948311d6103042821c4,0x3e0e4a0c5229a758c410304282350,0x41ee0b58b525073148310061023c0,0x41ee4a16a6948311cc103040825c0,0x3e0e4ad05229a730c410304082b40,0x41ee6b1652292838c410186342c50,0x3e0e6ad8a49483120e10186342d04,0x41ee5b58a4a0e520c4101862c2d40,0x41ee6b1673292520c41020648c043,0x3e0e6ad8a49cc311481020648c103,0x41e17358b5250731483100668d003,0x41ee53163104052250d31c640d005,0x3e0e52d8100c494148d31c640d011,0x35707b14941cc520c4103864cec00])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_26 : OK 16 L17.flatten (d16_0_26.map (fun x => x.1)) := bat_ok (by decide) d16_0_26 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_27 : List (ℕ × List ℕ × List ℕ) := [
(0x48cd4cc4804782333301e060ac4409,[0x1c82244661c05,0x4332c807b5c7,0x8543040835c9,0xc712d007a9c3,0x109230c0829c5,0x1601bce66a841,0x20c2a5a122808,0x180815492050d,0x1eb19da132802,0x1c0110e62a468,0x1096114029a0e,0x43599a0391ee,0x1c611c881a40b,0xe6589401a1ee,0x85621a070a09,0x96202a71e05,0x75982a725e3,0xc53b86249168,0x1037244629c8c,0x104b0a453501,0x1e03ac62534c1,0xa06102d70e09,0x8e2a06261809,0x605882d715e7,0x4e198a43a00b,0xce3892859003,0x10e490e62880c,0x1221b8c722165,0xe47206530989,0x1408050979d8d,0x2005050c7952d,0xf504c780d6d,0x1a08048550d8f,0x10684855258f,0x1e00b4eb8086a],[0x41ee6b16a4a0e6290620805e80155,0x41ee6b16a4a0e6290620805ec03e0,0x41ee6b16a4a0e6290620805f40ea0,0x41ee5316d290624a0e60805ec101e,0x41ee5316d290624a0e60805f41c0a,0x41ee6b16a4a0e62906208060c20d2,0x3e0e6ad8a39928188a408060c212c,0x41ee6b16a4a0e6290620806202154,0x25d05bc2853064281a23983782492,0x41ee6b16a4248331c410145f02511,0x25d043c2b281a2530643983782528,0x3930585e81914c688a0398378282c,0x3e0e6ad8a20d09104c70145f02845,0x3930405eb688a01914c39837828c2,0x41ee6b16a314831050901c6042c05,0x10410316f2a468736063a818c2c0a,0x41ee52440398a46202b1b461c2c0c,0x3e0e6ad8a20cc54244101c6042c11,0x3e0e50920290e60ad881b461c2c12,0x41ee6b16a20c41424c70146302c14,0x41ee6b16a20d28398410146242c28,0x41ee5316d105093148301c6042c41,0x3e0e6ad8a4a083104e60146242c82,0x10417b160736062a4683a818c2ca0,0x41ee0244a6202b398a41b461c2cc0,0x3e0e52d8d4244120cc501c6042d01,0x3e0e0092a0ad88290e61b461c2d20,0x41ee5316d424c720c410146302d40,0x41ee6b16a4a0e629062080674c028,0x41ee6b16a4a0e629062080678c02a,0x41ee6b16a4a0e62906208067cc02c,0x3e0e6ad8a39928188a4080674c082,0x3e0e6ad8a39928188a4080678c08a,0x3e0e6ad8a39928188a408067cc092,0x41ee5316d290624a0e6080678c0a2,0x3e0e52d8d188a439928080678c0a8,0x41ee5316d290624a0e608067cc0c2,0x3e0e52d8d188a43992808067cc128,0x41ee6b16a4a0e629062080680c2a0,0x41ee5316d290624a0e6080680d00a]),
(0x481f4f0484063207aa063032667000,[0x8312caf72820,0x415b9a619c04,0x165091af72843,0x112ce67b5c4,0x128700e61c184,0x6022d28129cf,0x2223dcb03465,0x165789440806d,0x3290224b9ea,0x5525ac19e04,0x4100daf22cae],[0x3e0e2a5aa4184b60c8101c3dc0057,0x3e0e525a512d066040321c3dc011d,0x41ee6b16a4a0e6290620805f00155,0x384a291e03b06d820c90ac318c015]),
(0x48374f0481060e0da8878182819c20,[0x162204082a9cf,0x1641150e0182f,0xa87104138166,0x684a8f00bd82,0xb290226b9e6,0x4122c0f728a8,0x20c3a5a342806,0x225954020dee,0x2001b5275198f,0x1034a8ec10201,0x1611114073d05,0xa45b9a011cc1,0x1a830190228eb,0x1a080cc75158f,0xc1711272c10b],[0x41ee6b16a4a0e6290620806000e81,0x25d05bc2853005688c321c37820c9,0x41ee6b16a4a0e6290620806142889,0x41ee6b16a4a0e62906208061c2c81,0x41ee6b16a4a0e62906100863884a8,0x41ee6b16a4a0e62906208063c8681]),
(0x28665078b3cb327821930c30003300,[0x102384a61816a,0x10a38a040806b,0x10b31c227a8a0,0x41228e802c6c,0xe850a040806b],[]),
(0x48674664c003c099b980f00061b300,[0xe82313072860,0xc512d2f0282e,0x6443130734e0,0x4132d2f734a0,0x12e38cc508904,0x12042890334e5,0x12c38d4e83504,0x4132d20734af],[]),
(0x4b19419c9000f0a60e78330e00001e,[0xc5130f00282e,0x187819a22802a,0xa0398221ba04,0x22639a832405,0x83039eb32505,0x643a92f32c05,0x1873054e834a2,0x141395b01b1e6],[0x3e0e49c8230ca1029a85b04300075,0x3e0e4accc23547404031143c40153,0x41ee6b16a4a0e6290620806040155,0x11cc3bcc24960a4040b1b42ccc051]),
(0x48c74c6484003c29a39e0032667000,[0x645159012401,0x222a8ef1ac04,0x188725661b404,0x166700e263c28,0x10903a0333087,0xc7039e14ac48,0xf59d423142d,0x10c03a033248b,0x415156f21c03,0x642a93013001,0x20060da92150a,0x1603344f628e8,0x109730e61b404,0x1c63ad280b002,0xc33ad2e0b102,0x286256e21cc3,0xc434903292b,0x1c659d880a402,0x1204349039586,0xe602d28139af,0x1ee11d453342b,0x1ae31d895c10f,0x1cd32d2c3c10f],[0x41ee6b16a4a0e6290620806180155,0x41ee6a4e562166510620806180e05,0x41ee0b58b525073148310062c200f,0x41ee4990520ceb129a103042c2027,0x3e0e4a0c53ac831040a6b042c208d,0x10410316f736065152341c18c20a5,0x41ee524406216169cc520c61c20c5,0x3e0e50920585886948730c61c2125,0x41ee6b16a4a0e6290620806302145,0x41ee5316d4a04101cc520c61c2485,0x3e0e52d8d105280148730c61c2825,0x41ee6a4e562166510620806302c05,0x20ab6408e399e968c410285bc5920,0x150b6120e7a4e6684031285bc94c0,0x41ee6b16a4a0e628c41010650d440,0x3e0e6ad8a3992828403110650d900]),
(0x4bc1407c840630a803e63032667000,[0x1858094468061,0x41280646ba07,0x837018244029,0xac0c0836a84f,0x41611b01940e,0xc7039e912d01,0x120428ef21563,0x73352f11561,0x83028504b0a8,0x646394812401,0x5140ed23c23,0x2203490330a7,0x1287016723cc3,0x185091b072843,0x640b0b072848,0x411b0b03348e,0x41241cc2b460,0x1851c0225348f,0x1603a1af728c9],[0x41ee0b56041927610451a83a82c05,0x41ee6b16a4a0e628c41010644da00]),
(0x4b074364840630898b86360a00401e,[0x1267202218164,0x4b404067b5c9,0x220352f32ca7,0x109039e222c23,0x126439e120963,0x100525845b86f],[0x41ee6b16a4a0e62906208062420a5,0x41ee6b16a4a0e6094831006282ca0]),
(0x9099840150c5cc99c78c38c600001e,[0x2239569041e6,0x20f48945580c1,0xc50284973e04,0x12231e0102caf],[]),
(0x1e61e6000fc0fc0781ecfcf6180000,[0x640c0cf40047,0x430910728206,0x440bd0330205,0x221bcf033485,0x411c0af42487,0x4408ca6401e7,0x43205e6824a8,0x43810e10150f,0x830bd1028046,0x1a05b90754189],[]),
(0x486746604007c219b990f00061b300,[0x412bdcb034c9,0x1072300e82869,0x107241cc4a860],[]),
(0x48374a2480060e0dbc078182819c20,[0x412b9e402163,0x12c441c750cc0,0x1034a8f008182,0x10501022339e7,0xe64020c73524],[]),
(0x48e70a648006c3383180303860331e,[0x1e758946080ad,0x644b15073500,0x14e49c0622ca3,0x14c241001bd2d,0xb29de2734c1,0x1cf289005b0c1,0xcb3944153dc0],[]),
(0x4aa140fc800632f001e63032667000,[0x182216010346e,0x41230102b46e,0x1d01890061881,0x1e0599483c12d,0x4c1841073485,0x8c08c1072845,0x128701671bcc4,0x1004a8cf1c164,0x63b50f0c162],[0x384a011e54850658da76403182415,0x388c399e252163684092c02cc2c11,0x388c119e758d486a4a10402cc2c14]),
(0x4a2742e4800632c18d86360a00401e,[0xa671c8308182,0x126020221b9e4,0x6463a062a0e0,0x6463a002a0c7,0x105025612384a],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_27 : OK 16 L17.flatten (d16_0_27.map (fun x => x.1)) := bat_ok (by decide) d16_0_27 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_28 : List (ℕ × List ℕ × List ℕ) := [
(0x4a8743e48006c2c18784f0c9800cc0,[0x1c438cc508182,0x64330103b4ae,0x414ac0f3b50e,0x18431e03734a0,0x1861941072887,0x1c009d0911964],[0x41ee6b16a4a0e520c410186402170]),
(0x119e9998f0e3319807e0c0c6180000,[0x142485a6380a8,0x1220a8c5381a8,0x833b00f13901,0xc54b41013941,0x412b92d22cc3,0x1071b00f12c81],[]),
(0xe000078003fc0019866cccc061b300,[0x18b411c083ce3,0x149309c00bcb0,0x18b221e083867,0x22499e02b550,0x12480d6c13ce1,0xcb815493b828,0x1071b1a08388b,0xc50a9a04b850,0xd02804942827,0x1b028507190c2,0x47804c51b524,0x6a8242263cab,0x1f04858b11143,0x1d029d49430cb],[0x41e17358b525073148310064c800f,0x402f7358b514831250730064c80f0,0x41ee09483125073358b50064c8f00]),
(0x80f1300241b9800c20c85e030315a9,[0x1280b58378a00,0x18e59e083002a,0x20f4882d0206c,0x1ac48c027a201],[0x41ee6b16a4a0e6290620806544885,0x41ee6b16a4a0e62906208065848c1]),
(0x8319308210f830c80862343476431e,[0x895a0c303dca,0x1c922d0a01466,0x64720c953d60,0x106724642bd6d,0x206c1e63b045,0x16470c0a33109,0x124720c303d6a,0x6452d2e0190c,0x123411cb79940,0x1ca4ac0524103,0xc82240e1b56f,0xca2398b04069,0x413c1ec2980d,0x10e524051b564,0x1cb4a8c32c088],[0x40c3146b3a92e4348283c3080525,0x40341cad2316e5192283c2d42125,0x20e30808c2b56e5192283c2d42425,0xc4541d2d3316e5040483c2d82521]),
(0x80f1300241b9800c20a86e030315a9,[0x1f040823625a0,0x1096be0313020,0x1ac4c1e112060,0xac51d2133c0b],[0x41ee6b16a4a0e6290620806604885,0x41ee6b16a4a0e62906208066448c1]),
(0x80c7300246380c302289483c0c50f8,[0x18d7a1241c0a0,0x12828c90781ac,0x1ac1be0549100,0x1288140c1bc8d],[0x41ee6b16a4a0e62906100865c4894]),
(0x80c7300246398003a3094e006c50f8,[0x1096be051b080,0x227186753d60,0x4e58403334ea,0x2219d20729eb,0x20f2a1241b1a0,0x1f0694081b089],[]),
(0x5a31131c21300d301c098e300c50f8,[0x413291000cee,0xe20c1c618148,0x10a389b030061,0xa95906f0358e,0x1d03a14168c46],[0x104131d2e5358580c085bc27800d5]),
(0x80c7300245380c302309483c0c50f8,[0x1f01b1a9010a8,0x647a5056c180,0x1eb1040332187],[0x88d7c06e5b1462a12101c1444894]),
(0x80c7300245398001a3094e006c50f8,[0x12868c90030af,0x832c1ec4012d,0x18d2be0918088,0x1ac28c8978208],[0x41ee6b16a4a0e62906100866c4894,0x41ee6b16a4a0e62906100867048c4]),
(0x5a071364203031281c1805c261cc1e,[0x8351d65301d0,0xc72291073460,0x64341ca414e0,0x415bd454b40c],[]),
(0x5a19178400f301180660ff31863300,[0xe8298227020a,0xc542830734e0,0x8f60c0913561,0xc82c1ca100e1,0x106394417020a,0xa63c1ca08102],[]),
(0x80f1300a41b9800c20c86e030315a9,[0x1281b1a178202,0x1cb51827220a0,0xeb704ca030a8,0x167504ce020ac,0x1091c1e20818d,0x18d80c020bd09,0x1472982b231c0],[0x41e731483081ab628497203040cc1]),
(0x8079320240f8c02620683b09818cde,[0x86195477adc0,0x16a3b883814c0,0xa672c6a410e0,0xe41b94b018ad,0x14339165499c0,0x16a3146e61c80,0x7729a45a470,0x16071a0a2b0e8,0x14b1940673087,0x1662140a3b1c3,0x8e59c03534c5,0xeb2280e2c0c3,0x1602b9883c0c4,0xa658c0473cea,0xb2a90c740c4,0xe450c0e2b4cb,0x71b92d3408a,0x1472380b2c0c3,0x83380a66bd69,0x1602a90c3c0c4],[0x88e83ced62c66504054a0144005d,0x31ab83ce620d41038454a066c0075,0x41ea6344e425663840519065c021d,0x41ea4a16e6b041018e519065c0235,0x3e06104e54a08b728036b06540255,0x41ee6b16a4a0e3104062906880271,0x31a67c14b190ee104054a066c041d,0x88d7c06e5b0e1019454a01440435,0x10ce83d4d62ca3104074a014c044d,0x41ee6b16a4a007314831046600455,0x10cd7c0ae5b14100c474a014c0471,0x41ea4a16e6b0e310406214688060d,0x41ea4a16e6b006390a30886540615,0x41ee6b16a4a04101cc520c65c0645,0x41ee4244a635673040520c65c0651,0x41ee4244a635663840519065c201d,0x41ee6b16a4a041018e519065c2035,0x3e054a0e61048b728036b06542055,0x41ea4a16e6b0e3104062906882071,0x10cd7c0ae5b14100c4742414c220d,0x41ee6b16a4a006390a30886602215,0x10ce83d4d62ca31040742414c2231,0x88d7c06e5b0e1028c54241442245,0x31a67c14b190e27040542466c2251,0x41ee6b16a4a0e310406214688240d,0x41ee6b16a4a006390a30886542415,0x41ea4a16e6b04101cc520c65c2445,0x41ea6344e425673040520c65c2451,0x31ab83ce620d41009c542466c2605,0x88e83ced62c6a304054241442611]),
(0x80c7302246398003a3098e00ec50f8,[0x2231dcb00d4f,0x2270cca69d60,0x14b1b84701830,0x3729a15a450,0x221a8eb499c0,0x1677186140940,0xeb3282e00c4c,0x4171c065bd43,0x1cb11c061a141,0x16e128030c0e6,0x2271c0653d63,0x223b8033356a,0x16a3b80334041,0x2259c061bd4e,0x1603b988540c2,0x1603b9881c0ca,0x4a704035a4e6,0x4170cca5a4e0,0xd7a50514081,0x1207b58514081,0x1e06a504130a1],[0x144d62cea4a1c68106103c1880057,0x41ee6b16a4a0e629061008684022b,0x3e05088864254060cee5b46580255,0x3e0b634e8115c92194100c2680323,0x144e83d4d62ce6490610201d80417,0x41ee6b16a4a0c728c41010670042b,0x44a634ae4248078ceb3406640455,0x41ee6b16a4a0e6290620806980615,0x41ea4a16e6b0c7184042886580629,0x31aa209677c1c3414c10246840654,0x41ea4a16e6b0e629061008684202b,0x3e06424850894060cee5b46582055,0x48d7c06e5b040414ea3241482215,0x41ee6b16a4a0c7184042886642229,0x31a67c14b191c2414e10246702254,0x41ea4a16e6b0e6290620806982415,0x41ee6b16a4a0c7184042886582429,0x31a77c16a209c3414c10246842454,0x88e83ced62d462a0610241602628,0x3e08114eb635c92194100c2683023,0x106c7c04e52da829d210180744047]),
(0x8079320240f8c02620683b09980cde,[0x642b9e05b4ca,0x1cb1a80734085,0x83500a64bd67,0x83714063bd6a,0x18250c3bc4d,0x224b58f3a010,0xa05988343d4c,0xe04b54483862,0x41835883bc09,0xc55a90023983,0x12d380221be04,0x83700a66bd67,0x228250c3bc0d,0x14b700a63b090,0x832a9e05a4ce,0x416a50f3b010,0x75120e1b569,0x16e514061a087,0x14b1940673087,0x1482b1cb0c0c2,0xc55806463dc8,0x1603290c240ae,0x83500a63bdc9,0xc55918073d43,0xa622de05206e,0xa770e0a6a564],[0x88e83ced62c66504054a0160005d,0x41ee6b16a4a007314831046580255,0x41ee6b16a4a0e62906208068c0315,0x148e83d4d62ce3104064a01b0044d,0x41ee6b16a4a007314831046640455,0x41ee6b16a4a0e1018a41886900645,0x41ea4a16e6b066384051106840651,0x41ea4a16e6b007314831046582055,0x88c7c1ae52ca1024c33a019c2245,0x41ee6b16a4a0473040520c6702251,0x41ea4a16e6b0e1018a41886902445,0x41ee6b16a4a066384051106842451,0x41ea4a16e6b0e62906208068c3015,0x41ee6b16a4a0e6284041886b0401d,0x41ee6b16a4a0e6284041886c4a211])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_28 : OK 16 L17.flatten (d16_0_28.map (fun x => x.1)) := bat_ok (by decide) d16_0_28 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_29 : List (ℕ × List ℕ × List ℕ) := [
(0x5a071364243031301c1805c061cc1e,[0x83398b072140,0x22624af73560,0x1c51a98b38824,0x643c1c628148,0xa0820836b0ef],[]),
(0x5a31131c21300d301c1804730c50f8,[0x223987072900,0x148389a308206,0x4a3840332e0e,0x223c1c618148,0xf0418620282d,0x4140cd0628e0,0xc3805aa438e2,0x18b700a913c81,0x1483c0236bc46],[0x41ee0a0cd4b06559c041283c80255,0x3e0e29069100eb605464343b08215]),
(0x5a0711e43030c10611980700660cde,[0x10a810e6180ad,0x22624ef73560,0xa62291071c60,0x64400a66ba09,0x18b039e930445,0x415bd474b40c,0xe913d806a161,0xc52014e42c70,0x2263dc703569],[0x3e0e118675152b404046344308251]),
(0x5a071364243031281c083dc001cc1e,[0xe4518a372200,0x83418a702a0c,0x642a910018eb,0x1c05b14411869,0xf0218a80346a,0x10b01582205e3,0x148818a723460],[0x1c201b1d06bcab518824a007000d5]),
(0x5a0713c42131810c13180540619cf8,[0x2053a9041b4c0,0x226246f0356e,0x6913c0c6a161,0xa43a910034ce,0x2052214768cc0,0x1805a4e6121cf,0x60535612bc50,0xe53291058c8e,0x14821db030c05,0xe62014e82ca8],[0x41ee024ad43023110e65a83b40255,0x3e0e18828500e55992463440c8245,0x2a0e088806bd0649d832ac3f88605]),
(0x5a31131c21300d301c1846330c50f8,[0xc7129100342e,0x223c1ca400c3,0x223a1c01b0d0,0xa96106f73560,0x22398705010e,0x16c70c850bd22,0x207121461b420,0xa0591e97358a,0xa45812f7358a,0x223c1c618148,0x223a86072e06,0x1201b1af2910b,0x37a16c8092d,0x223a9067020b,0xe1508ab80dc6,0x2073214100c4d,0xa44ada0629ee,0x41398685320e,0x16c039e911481,0x12f60c8543560],[0x41ee6b16a4a0e6290620806940155,0x41ee6b16a4a0e62906208069c0545,0x188302d282a85063dc70b469c0855,0x41ee6b16a4a0e6290610086a00c07,0x308331d2d2b841828085bc4588215]),
(0x5a0711e01031c10611883bc8060cde,[0xc5541c402067,0x495840f734ec,0xc553a045a060,0x4163dc903568],[]),
(0x83c13002073e00300380f1c1ee3cc0,[0x18d0c1e411460,0x416be0303087,0x22831a403c6b,0x1674b8ca08102,0x1f01b584080a2],[]),
(0x83c1300205be003002c0d151cb3601,[0x1f02358201461,0x411948f83580,0x8513e0368580,0x1ac190af80440,0x416be032b080],[0x3e06104e5729604a06d610660480d]),
(0x83c1300205be003002c0d151caba01,[0x20f6148313420,0x1ac23e0309440,0x2223583015f0,0x20f1948c68440,0x1cf01c2d49888,0x85641e20b460],[0x41ee6b16a4a0e6290620806a4480d]),
(0x5a31131c21300d221c1806330c50f8,[0x414186702a0c,0x2250cc75a200,0xe2518610220e,0x2073214268c20,0x14c5b804098a2,0x41398087320a,0x10a1c0e27982d],[0x41ee0a0cd4b06559c041283b80255,0x41ee099054806d51d8222c3b88215]),
(0x5a0702e42031810613893ec001cc1e,[0x9019da550106,0x6432910734e0,0xe4341c341540,0x8329db072900,0x83541c7694c0],[]),
(0x5a071364243031281c1805c061cc1e,[0x6432150614e0,0x83514c75a200,0x87518a30220e,0x207321440146d],[0x41ee0a0cd4b065010475a83cc0255,0x41ee099053806d6088952c3cc8215]),
(0x83c1300205be003002a0e161caba09,[0x1ac1be0428041,0xc851c2903dcb,0x1283056a031cf,0x20f194820b580,0x2b72909830c0,0x1874ade450808,0x12651c285bdc0],[0x18ac081476916383c497203084981]),
(0x83c1300205be003002a0e161aaba01,[0x20f110ad0046c,0x1ac1be0428440,0x411b58f01490,0x144726015b007,0xa41b58103e02,0x1f01844c68085],[0x41ee6b16a4a0e6290620806a8480d,0x41ee6b16a4a0e6290620806ac4909]),
(0x508711e42030c106198c3fc0000cde,[0xa623a0a3ac60,0xa6221c783060,0x83328e0835c5,0x417b1a8480eb],[]),
(0x5a0711e03031c106119c03c0660cde,[0x225bdc93b580,0xee5b12228026,0x3291ca434d0,0x496040e3b56f,0x83341ca034a8,0xa61a9047020b,0x12263dc103567,0x225b9e90358a,0x1225840f634ee,0x16c11dc979420,0x4163dc93b560,0xc50215060c87,0x297896c038ed,0x2262c0e3a92f],[0x40ef22d4e634c1015231200c02807,0x412f1188e3b50100d656280b82905]),
(0x5ac1107c24303101d01508c067fc00,[0xae1ac223a48c,0x641040a2ba0b,0xef618a943560,0x1e73250d5940c,0x22228b073460,0x602142264168,0x127618af0356e],[]),
(0x5a0711e43030c10650140b01818cde,[0x8331d505b4a0,0xa6238eb53060,0xa621d500206b,0x83328f0034ae,0xe01952b83086],[0x292e83d863a1a31148102c538054c,0x292e41d867c1a520c4102c5380c70,0x2dcd11d9030de92a0810285784454]),
(0x5a31131c21300d305011483c0c50f8,[0x6e5b0e248025,0x1e56106903568,0x66380226ae09,0x834b1af5a0a0,0x1e52250d60c0b,0x1256106f0356e,0x1e548c8c0216d],[0x41ee6b16a4a0e6290620806b40455,0x41ee2a0c43b04d4ad4100c3d00554,0x41ee498a438c415a00a6b040c0c15,0x41ee2a0c43b04d4ad4100c3684544,0x3e0e39066081251358852c3b44c05]),
(0x5ac1107c04303101d01508c267fc00,[0xae5b04438069,0x22238ab0246a,0x62204055416e],[]),
(0x5ac1107c24303101d00509c067fc00,[0x4122d4e02465,0x64509100940e,0x22228b00346e],[0x41ee6b16a4a0e6290620806b80455,0x292e41d847c0a668c4102c50c0c1c,0x2dcd3a1902912678c410285644413,0x2dcd19990080e27a0892a85744415])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_29 : OK 16 L17.flatten (d16_0_29.map (fun x => x.1)) := bat_ok (by decide) d16_0_29 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_30 : List (ℕ × List ℕ × List ℕ) := [
(0x5a0d13c42071810c50306e030315a9,[0x16e488a41980c,0x16e608e619009,0x1e3131a84840b,0x20a29da122006,0x1c032ca4624e2,0x6f4b1a15a002,0xea315102040e,0x6f1250d6040b,0x1c63ad44608a0,0xa2c0e66a081,0x103a8850b4c8,0x604bd820a16d,0xf6a12283061,0xf625035b422,0x1834882f0216e,0x8e2992b50807,0xce21c4b53005,0x4c1ad00499ee,0x1cb124c41940c,0x491ada0611ee,0x1c42ad46488e0,0x1e3625015b402,0x20a01da121506,0x145241c7004cd,0x20a280e66a081,0xe5329700048e,0x162624ce79060,0xa05102d72607,0x75182873205,0xea2983072004,0x4b4b08e0186f,0x1c63918b2880a,0xea341c540480,0x1834bdc20a160,0x200404ca694ef,0x14b7192239185,0x2000b4e579148,0x160724c4608a3,0xb73086488e3],[0x41ee6b16a4a0e6290620806bc0455,0x41ee0a0c53b0820352b50c3ec0515,0x41ee61cc54040d2092b50c3ec0c45,0x41ee6b16a4a0c7214430046bc2055,0x41ee6a5075948361841028624220e,0x41ee6b16a4a04131c8500c6b42215,0x41ee2ad074b58620c410286242226,0x41ee4256a634c71048500c6b42245,0x41ee6b16a4a0e6290620806c82286,0x41ee6b16a4a0e6290620806cc22c4,0x41ee6b16a4a083104c70146b82305,0x39305a98d29864089e03a0378230a,0x3e0e6a50530c41590ec028614230c,0x3e0e6a50530c4122cec02861c2314,0x10417c0c5181cd625683a81a82434,0x104100cc583d89735683a81a8244c,0x2dd03158f40c2d501243886202454,0x41ee498a2401aa091671b042428c4,0x41ee4256a6344120cc70146b82a05,0x39303158d52c22191e03a03782a22,0x3e0e199054b564104ec0286142a24,0x3e0e199054b48b104ec02861c2a44,0x41ee6b16a4a0e6290620806dc2a84,0x41ee6b16a4a0c520c4101c6c02b01,0x41ee020a2324246a9671b04243114,0x41ee4256a634a4398620806c83206,0x41ee4256a634a4398620806cc3214,0x41ee4256a634a4398620806dc3304,0x41ee0a0c53b0820352b50c36c4511,0x15f0718e9191aa0804b6204ec4518,0x41ee61cc54040d2092b50c36c4c41,0x15f020ce9338206a84b6204ec4c60,0x41ee6b16a4a0e6290620806f488a2,0x41ee4256a634a4398620806f4910a,0x41ee6b16a4a0e6290620806f8c02a,0x41ee6b16a4a0e6290620806fcc0a2,0x41ee6b16a4a0e629062080700c408,0x41ee6b16a4a0e629062080704c40a,0x41ee6b16a4a0e629062080708c418,0x41ee4256a634a439862080700c420,0x41ee4256a634a439862080704c422,0x41ee6b16a4a0e62906208070cc428,0x41ee6b16a4a0e629062080710c430,0x280b6b1d04a0e6290620bc710c448,0x280b6b1d04a0e6290620bc70cc450,0x280b6b1d04a0e6290620bc708c460,0x41ee6b16a4a0e629062080714c508,0x41ee6b16a4a0e629062080718c510,0x41ee4256a634a439862080714cc20,0x41ee4256a634a439862080718cc40,0x41ee4256a634a4398620806fcd00a]),
(0x5a19178400f301184070cc31863fc0,[0x837b1a24802b,0x10a3c1c6100a1,0x8f1b1a258029,0x6463dc90b562,0x8c1bdcb10121,0xa440222b4e6,0xe8541c612ca1,0xe8500ae0acc2,0xe8541c6100a1,0x6463dcb10121,0xe82a966081d0,0x8f60c090b562,0x6463dc910161,0x644bdcc68560,0x6463c090b562,0xa6501c782d0d,0x417b58302890,0x8303c414b1ab,0xe31d2b530a8,0x1830116913dc1,0xa63820a5b50e],[0x292e83d8638c45204085b4538220d,0x41ee6a5075948c30c41028628221c,0x3e0e330ea42d2311481034634224c,0x41ee498a43a9a1021631303fc2845,0x292e83d8438403114c85b450c2a05,0x41ee498a43a9a3121610304042c44,0x41ee0b58b52507314831006d82cc0,0x41ee6b16a49cc520c410206e44cc0,0x41ee6b16a49cc520c410206e85130]),
(0x83c1300205be003082c0d151cb3a01,[0x1f01948c0804d,0x2641caf7340b,0x2e59e0443406,0xe67242853d60,0x2a7220039566,0x16e3242751100],[]),
(0x5a0711e43030c02650043f01800cde,[0xc5228f072060,0x83519b029c0e,0xc521d505a060,0xc52296e03070,0x645192e2ac10],[0x41ee6b16a4a0e6290620806c00455,0x2d4c11daf30e05491010385784454]),
(0x83c1300204fe003202e0b17169ae20,[0x1f0088ad60064,0x10649dca00d6f,0xb4b98a3c104,0x416c1e523060,0xc850d2703dc5,0x14b4b9803c106,0xee418035b549,0xc75246803dcb],[0x41e7314836ad4c081024b830840c5]),
(0x5a0711e01031c10650143b09800cde,[0xc521dcb03070,0x1c0621222b426],[]),
(0x5a0712a42031810c50903e03019cf8,[0x4c4840f72163,0xe523a0a58cc0,0x147341c540c80,0xaa241c768cc0,0x1c81b14709802,0x417b1a858c09,0x1e36a12183040,0x417a50d58c0c],[0x2dcd11d9030d254114103c5782207,0x2dcd19990081044954713c5742305,0x2dcd0059030d254114713c5742a05,0x2d4c11daf30ca9221c10405782b04]),
(0x52a1107c20303101927900fc07fc00,[0x64121c583020,0x22216080346e,0x22811a851403,0x6413a0a02c25,0x838096a43801,0xc74ada0729ec,0x1c062cc722923],[0x41ee2a0cd4b16720c410283e02053,0x3e0e0904b2a9a3020c93b03e82055,0x2a0e088806bc655a0c93b03f82115]),
(0x5a0712e420303130521039cc01cc1e,[0x64398aa041cb,0x645140873207,0x147214d00346e,0x147341c469460,0x642a81071907,0x227b1a859409,0x2263dc943560],[0x41ee0a0c53b1a0190495a836c2055,0x3e0e0046621d0a5a4a26b03b42215,0x41ee2a0c43b1a2184095a83682251]),
(0xe180606083cc3161f8030036183fc0,[0x41522043806f,0x107088646814f,0x41429af180e4,0x83140ea0242b,0x1070bc8a0244d,0x49428837c0e0,0x147221200bc62],[]),
(0x83c13002057e003002c0d161cb3601,[0x1ac78443240a0,0x41194907b580,0x885a42c3bc0e,0x1c13ada44c008],[0x41ee6b16a4a0e6290620806d0480d,0x41ee6b16a4a0e6290620806d44909]),
(0xe180606083c40d61b87300c6183fc0,[0x1420a2043806f,0xe8111ea03423,0x10713c8a03429,0x831281042c27,0x6a41041040ed,0x414292f180e4,0x22511e8180f0],[]),
(0x528703e42030c106198c3bc0000cde,[0xc5221c783060,0xa623a0a02c67],[]),
(0x5a0f12a42031810c50103e03019cf8,[0x4158dec72120,0x1824840f1a16e,0x224bc6c6a160,0x12b139e019181,0x4163c6903568,0x10e0314711861,0x1e36040943562,0x1cd0254508c82],[]),
(0x5a2712e42031810650103e0381cc1e,[0x6e22d47498a0,0x1c521d2b0306a,0x8371d2b300aa,0x1c41ad46280e9,0x64518ae82ce0],[]),
(0x528713e42030c10658103b01800cde,[0xc51acee83080,0x413a50d63c0e],[]),
(0x522712e420303130521038cc01cc1e,[0x6472d47640c0,0xe3229662ba00,0x41495ec6a1c0,0x8351c062ae0e],[]),
(0xe060186023c3305f9f8b3f00018000,[0x47411e6180b0,0x64304e8040a2,0xa8218223bc60,0x101208a603c70,0x832a007140c1,0x224160332c8f,0x41314646a50f,0xc51a0070bc82],[0x38c97adaa61e031040522004cc083])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_30 : OK 16 L17.flatten (d16_0_30.map (fun x => x.1)) := bat_ok (by decide) d16_0_30 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_31 : List (ℕ × List ℕ × List ℕ) := [
(0x83313002117e001c08c26464bc01a9,[0x1f06844733060,0xab228c9405c0,0x221be0d61cc0,0x14672d2580480,0x1064900e2896f,0x124720c553d60],[0x40383cad3316e490483a82d44131]),
(0x83c1302204fe00320260b13169ae26,[0x12b3b94321900,0x685192703965,0xc770d286a960,0x1285a8e3019cc,0x6b72927820c0,0x12641d630394f,0x12b3a00a730c3,0x16e5240719106,0x1c34a80b34107,0x6a42c0e4c0e6,0x1493200b3b1c3,0xe6720095bd43,0x16e52407190c8,0xe6524085bdc3,0x351a0e43565,0x14838c0671569,0x1cb42407510c3,0x1cb42803340e9,0xe85980953c6e,0xce59c0353509,0x6649c0e5350b,0x12e19c0b410ca,0x12619c0873d6a,0x169328083b1c3,0x12e1ac0751106,0xb4b98a24107,0x1434ac0e3c106,0x1c71ac0941146,0x10a398035952e,0x10a72c091b0c7,0x6651c0e5b528,0x1261a00753d6e,0xeb5380941066,0x1433380b4c0e8,0x6b4b80a3c0c8,0xe61a40853d6e,0x143398084956e,0x100324aa3b06f],[0x3e076b1285a9c0290c31046d000e5,0x44e6b167518047c0a34a06540165,0x4477c16e500c46b0a34a065401a5,0x31ab83cc72140e089434a066001c5,0x41ee6b16a398a4104034a06540265,0x3e07088c4581ca4a0a36b066002c5,0x35847c00e52cc7088a342465402e1,0x3e06104e5729604a0836b06600325,0x41ee6b16a4a0e6290031046a40345,0x21267c16e02885088e36b06600361,0x3e07088c45016e6b0a34a06540385,0x10a97c16e501066b0e31046d003a1,0x3584104ae3acca83c0342465403c1,0x41ee6b14b398a4104034a06600465,0x41eb105ca394c44a0036b066004a5,0x41ee6b16a4a0e6290031046a804c5,0x35857c1c052ce61048342466004e1,0x358e83ce64a16a290031046a40525,0x41ee08960310e54a1436346600545,0x82a83cc43956e6b0034246540561,0x41e04a16e31c85089436346600585,0x8246b0ca3acae83c0342465405a1,0x41ee6b16a4a0e6290030886d005c1,0x358e83ca43996a104034a06540625,0x212e83ce629140105636346600645,0x41ea2916e49d066b0030886a40661,0x3e066b10952c0e214e30886d00685,0x3e046b0c752c0e088a342465406a1,0x3e054a0e672d401048363466006c1,0x358e08804519677c0a34a06540705,0x3e06634850396a088e34a06600721,0x41ea1056e394c46b0034246540741,0x41ea1056e394c46b0034a065420a5,0x3e06634850396a088e342466020c5,0x358e08804519677c0a342465420e1,0x3e054a0e672d40104836b06602125,0x3e046b0c752c0e088a34a06542145,0x3e066b10952c0e214e31046d02161,0x41ea2916e49d066b0031046a42185,0x212e83ce629140105636b066021a1,0x358e83ca43996a1040342465421c1,0x41ee6b16a4a0e6290031046d02225,0x8246b0ca3acae83c034a06542245,0x41e04a16e31c85089436b06602261,0x82a83cc43956e6b0034a06542285,0x41ee08960310e54a1436b066022a1,0x358e83ce64a16a290030886a422c1,0x35857c1c052ce6104834a06602305,0x41ee6b16a4a0e6290030886a82321,0x41eb105ca394c44a0036346602341,0x41ee6b14b398a4104034246602381,0x3584104ae3acca83c034a06542425,0x10a97c16e501066b0e30886d02445,0x3e07088c45016e6b0a34246542461,0x21267c16e02885088e36346602485,0x41ee6b16a4a0e6290030886a424a1,0x3e06104e5729604a08363466024c1,0x35847c00e52cc7088a34a06542505,0x3e07088c4581ca4a0a36346602521,0x41ee6b16a398a4104034246542581,0x31ab83cc72140e089434246602621,0x4477c16e500c46b0a34246542641,0x44e6b167518047c0a34246542681,0x3e076b1285a9c0290c30886d02701]),
(0x5a8703e42031c106118c3bc0000cde,[0xa621d4e02c68,0xc52390753060,0x4149dec72160,0xc5228ee02c70],[]),
(0x83073002153e00118b0385469180f8,[0x836be07330a0,0x22728cb00d28,0x22599091bdc0,0x4e5840653528,0x20f28c8d618e0,0x646940f330f0],[]),
(0x83313002117e001c08c25464dc01a9,[0x1f018446601a7,0x85720c903d6a,0x125599040bdc0,0x223be030198d,0x12b220c5005ca],[0x40383cac3356e490483a82b84131]),
(0x83c1302204fe00320260b17169ae20,[0x1cb49cca20d00,0x14b4a1c660ce0,0xe84994b78dc0,0xc81a9cb024e5,0x14b720093b0c3,0x93a16a331cf,0x10659c091bdca,0x1604b98a3c104,0xc7720091bd4b,0x14b320091b0ee,0x10a32c091b1c7,0x640356e09e02],[0x41ee6b16a4a0e6290620806e000e5,0x41ee6b16a398a4104034a06580265,0x82b83cc43954e6b0034a066402c5,0x41ee6b14b398a4104034a06640465,0x41eb1054e394c46b0034a066404a5,0x41ee6b16a4a0e6290031046ac04c5,0x358e83ca43996a104034a06580625,0x358e83ca43994b104034a06640645,0x358e83ce64a16a290620806e00685,0x41ea1056e394c46b0034a065820a5,0x8246b0cb3a8ae83c034a066420c5,0x41ee6b16a4a0e6290031046d42225,0x8246b0ca3acae83c034a06582245,0x82a83cc43956e6b0034a06582285,0x3584104ae3acca83c034a06582425,0x3586290ee4ad0a83c620806e02445,0x3584104ae3a8cb83c034a06642485]),
(0x83c1300a05be003082c0e151cb3a09,[0xee5a428228c0,0x1060a8ee2a560,0x1c70996a6a500,0x1684a9c6004ec,0x16e0a8e8024d0,0xc849dcb78540,0xe6720095bd41,0x1cb31c0909148,0x93214b3b1cf,0xe04988e7b568,0x1c75980153509,0x1604a88e640e8,0x10671c095bd41,0xe65a00973d41,0xc85a801714e9,0x16a438014c0e6,0x15a906714f0,0xa0a20b331c5,0xc00a1a753dc5,0x1465a001494ee],[0x3e08634c71b94b214024846e000e5,0x3e0508886029cb635033a46580265,0x3e050888602dca635033a466402c5,0x3584104ae3a8cb83c680246640362,0x3586290ee4ad0a83c401846e003a2,0x31ab7c0e84b8a600c4450420403b0,0x3584104ae3acca83c6802465803c2,0x44a635c5011667c1033a46640465,0x4457c1ca02c86635033a466404a5,0x3e08634c70394b214234886ac04c5,0x82a83cc43956e6b0680246580562,0x8246b0ca3acae83c6802465805a2,0x41ee6b16a4a0e6290610086d405c2,0x4457c1cb02886635033a46580625,0x31aa08966011c57c1033a46640645,0x31a87c14b1b8c7214024846e00685,0x8246b0cb3a8ae83c680246640722,0x41ea1056e394c46b0680246580742,0x41e71810e519656b0824842040e81,0x3e06634850394b089033a465820a5,0x3e06634850396a089033a466420c5,0x358e83ce64a16a290401846e02162,0x358e83ca43994b1046802466421a2,0x358e83ca43996a1046802465821c2,0x31a87c14b038c7214234886d42225,0x31ab08946011c57c1033a46582245,0x31a67c14b03885089033a46582285,0x41ee6b16a4a0e6290610086ac2322,0x41eb1054e394c46b0680246642342,0x41ee6b14b398a4104680246642382,0x44b635c5011467c1033a46582425,0x31ab21548199c77c0024846e02445,0x41ee6b10752cc5180824842042449,0x31a67c16a03885089033a46642485,0x82b83cc43954e6b0680246642522,0x41ee6b16a398a4104680246582582,0x41ee6b16a4a0e6290401846e02702,0x3e0600cab49dc8634445042043160,0xc0783d655190e6b08248420440e1,0x667c1c849cab63444504204a700]),
(0x83073002153e00118b0345471180f8,[0x16f10d2833020,0x22720cb00d2a,0x8329ccd601f0,0x642be0d618e0,0x1430220c12ce1,0x414b9e653408],[]),
(0x83073002153e00118a8385869180f8,[0x460a5af7006b,0x646c1e5030c7,0x22720c903d6a,0x642c1e7331a0,0x2230d696a80f,0x1f02358730ca0],[]),
(0x468d64c4087c002304c98384dc01a9,[0x185590300190e,0x674882f0354e,0x1c13a4ab53103,0x2e62c6a41d25,0x185410300196e,0x1e35082733520,0x1203a90b7b1c2,0x1c14ac68614ea,0x2e4a90c19567,0x205220cd5840c,0xe35082f0352e,0x16214981d65,0xe950c025bdc1,0x223806a6992f,0x20e284865b1a8],[0x10417b9b03316a4950301c1840515]),
(0x468764c4093c0021846983847c00e6,[0x185590700190e,0xa85907073580,0x83820cd600ab,0x20540c8c0196d,0x1c35b0e940145,0xe97014243c2b,0x41029af71cc9,0x2056106803566,0x4151ccf73409,0x22781476b926,0x6c580b04990a,0xac410700196e,0xb04106c69960,0x16c2a0032260e,0x12a039e259c2c,0x1d04158369964],[0x41ee6b16a4a0e6290610086ec0654,0x2dcd19106614e24c1e10285704984,0x154d7c0ce1212758c81030180c884])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_31 : OK 16 L17.flatten (d16_0_31.map (fun x => x.1)) := bat_ok (by decide) d16_0_31 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_32 : List (ℕ × List ℕ × List ℕ) := [
(0x468d64c4007c002304c98384dc05a9,[0x2e51d891a160,0x6a4bdc2098e0,0x674882f73540,0x93a90e1316f,0x3389ca6992f,0x185441c401961,0x12a0044760deb,0xa0231b0584c8,0x1d04142c69964,0xa8610300356e,0xa0441cc69964,0x14919c0e0ac4f,0x1682b00172604,0x160430e122930],[]),
(0x468764c4013c0021846983847c10e6,[0xac5c1c419900,0xa8590700358e,0x6e430e902965,0x223bdca0192d,0xac441c401963,0xe048c4f5b548,0xb06106833560,0xa0231b058cc8,0xa4441cc69960,0x1c3624a851d60,0x12051d8b1386f,0x103580b04b587,0x12a01d8b7b862,0xe90a90b78dc2,0x410192a6b9e4,0x1d040c8c2996d],[0x41ee698a418520130eb42860420d1,0x41ee6906c584e0128a64a06b82191,0x3e0e6b1620a4e02906652069c2419,0x3e0e6b162094e04906a3206b42451,0x3e0e2a0c419da24ad4103037024c8,0x10417b9b03316a4940341c1982511,0x3e0e08966224a860c0a3b46cc2611,0x41ee6b169514e2410610186ec2650,0x10c3025670b04d2bdd042869c2889,0x41ee1a887285001358b3244242909,0x41ee09882595283a8036346dc2911,0x41ee6ad8a4a060290223986f02981]),
(0x468d64c4087c002304c98384d881a9,[0xac5903071900,0x24820c55b580,0x88594e0835cc,0x105610300356e,0x1c93a90b1b002,0x81431a5599d0,0xb04048c69960,0x10b230ee2a410,0x3788e93394d,0x4351ccf73409,0x4303dc76a926,0x1c1481681958a,0x607882a6a4c7,0xb06102803566,0xb04102c0196d,0xe1481e34354b,0xe97014243c6b,0x12e51d8b1a002,0x16c005c982145],[0x41ee69ccc590412a9230206c80195,0x10417b9b032507615630281980515,0x3e0e08964330ed48caa0206cc0615,0x41ee090c259d8d2a9230206dc0915,0x41ee6b16a4a0e6290620806f00985,0x2dcd19106614204c0e27a85684981,0x9cc3a904184a05bd268342acc481,0x9cc3a144184a05bd268342b8c881,0x29cc48824194e033d68834284cc01]),
(0x468764c4093c0021846983847a00e6,[0x16c1a14983805,0x1855907071900,0xb040c8c69960,0x832a0cd5820c,0xb060c8833560,0x12e3a90b13001,0x1c951d8b12001,0x1243b90b13001,0x149039e161c4b,0x2013dc969d46,0x413a9af71809,0x22029af49cce,0x832b1a65be08],[0x41ee49068384a0135865a83902099,0x3e0e2a0c41a4203ad426b037c2419,0x41ee00469410c5135875a83842819,0x3e0e2990419c204ad426b03782889,0x41ee6b16a4a0e62906208071c8449]),
(0x468d64c4087c002304c98314dc01a9,[0x242b1b07190b,0xac410300196e,0x81820c5031ab,0xb06102833560,0x18b4152e0a890,0x1c93a90b13003,0xb04102c69960,0xb04048c0196d,0x1686152e81c81,0x3789273394d,0x12e51d8b1a002,0x12151d8b1a00f,0x1055903073580,0xac590300190e,0x16c43820228a9,0xf3354381c41,0x24431b059805,0x43780ea3392d,0x1885952e80081,0x4303dc96a8e6,0x1481a42772dec],[0x21ca014236092733c8d82c2f8c481,0x9ca29907604604bc8d82c304c881,0x21ca388296146033c8d82c2f8cc01]),
(0x468764c4093c0021846983447c00e6,[0xb040c8c69960,0xac590700190e,0xa49d8b10dcf,0x1885952e80083,0xb060c8833560,0x74a90b10dcf,0x642a0cd6020b,0xb04106c69960,0x13a9a2499ee,0x1e009ccd48c4a,0x2056106803566,0x1002ada321e0e,0x18b438604a8a4,0x413a9af71809,0xe49d8b0a142,0x2253dc733520],[0x41ee6b16a4a0e6290620807202019,0x41ee29067599025358102442c201b,0x41ee6882c59d203290520c69c2039,0x41ee2906830520135875a837c2099,0x41ee09048315201b5875a83a42419,0x41ee0046931105135875a837c2819,0x41ee01c295898d3290520c69c3019,0x41ee6b16a4a0e6290620807288189,0x41ee6b16a4a0e62906208072c8509,0x41ee321674b14d290620807288909,0x41ee6b16a4a0e629061008734c508]),
(0x8f0100c209b860c008c26464bc01a9,[0x1f01b1a638041,0xaa4902b031c8,0xc71b1b00082f],[]),
(0x468d64c4007c002304c91384dc05a9,[0x1855c1c401901,0x1055903073580,0xe4a90c39162,0xa0820c45b1a1,0x433bdca69920,0x1845ba0551900,0x1c14816819587,0xa4441cc69960,0x1271a82012dee,0x8584903b589,0x1427006723d26,0x185441c409960,0x6f3804a69921,0x378827525a6,0x16c2a14e0a490,0x6f100e968546,0x1056103073560,0x1c05112b12186,0xb06102803566,0x1875b828524a4,0x6253dc733520],[0x3e0e69068484e012d862a85f020d2,0x41ee50828494603308b3b460420d4,0x41ee698ac58c20228493a06c02192,0x41ee4082958ce0229862b46b82194,0x3e0e6b16638ca0489440a06bc2452,0x3e0e42566394206104a1b46b42454,0x14207c0ce6ad8a4104919c17c2512,0x10413a5a83316a7160303c1982514,0x41ee6b16a4a0e6290620807382834,0x41ee09882595283a9830346c82914,0x41ee32d074b060291420b46f02984,0x41ee6b16a4a0e62906208073c3052,0x41ee6b16a4a0e6290620807403094]),
(0x468d64c4087c002304c91384d881a9,[0x8951d8b121cf,0x81431b0598a0,0x1682b00172604,0xb06102803566,0x893a90e13160,0xe97004343d4b,0x2056048833560,0x16e221472a40c,0x16c2a14e0a490,0x12a700435bcec,0x18859520805c4,0xa8590303b58e,0x242a0cd5820c,0x16e230ea42405,0xb04048c69960,0xe9701425bc68,0x149700e363c4b,0x433a9af71809,0xe3a90b1b122,0x4351ccf4b40e,0x62029af49cce,0x1626214e81d24,0x4378149338ed],[0x41ee6b16a4a0e629062080724201a,0x188301c295898d820af53869c203a,0x41ee29066404e01352b628378209a,0x41ee00467410c51352b628378281a,0x14226280881d6923cc37341a8288a,0x18836882c59d20820af53869c301a,0x41ee6b16a4a0e6290620807448648]),
(0x83c1001a85260c304c7801828c50f8,[0x18d829641bca0,0x14b60c857b600,0x646be050314b,0x16a8106d63ca0],[0x3e014a0855b947335831006884a14]),
(0x4699658400fc002601eb0331f9b300,[0x2062b1a258028,0x837a9a248027,0x6453dc9100e1,0x1e41a9a248027,0xc5641cb08102,0x8353dc713521,0xa6831a24002b,0x1862c1cb08102,0xc5441cc68560,0x8a1bdc9100e1,0x6453dc708122,0x16e430e92a806,0xa6641c810161,0x417b54301490,0xd06140813561,0x1c93a90b1b004,0x1cb6214929c06,0x12e51d8b22003,0x222b590180c4,0x418358500ccf,0x833bdca0052d,0xc5040225b1a8,0x8f00c414a9a7],[0x41ee0b58b52507314831007502f00,0x41ee6b16a4a0e520c4101878ccb00,0x3e0e6a92c59d031148101878cce00,0x41ee6b16a4a0e520c41018794d0c0]),
(0x8f0100c2097860c008c26454dc01a9,[0x20f0b1a3388c0,0x812ae064300a,0x14662c0f2a424,0x18d10c10304ef],[0x3e014244a72d8d31ca320065c4825,0x3e074246a72d8d088802986984c21])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_32 : OK 16 L17.flatten (d16_0_32.map (fun x => x.1)) := bat_ok (by decide) d16_0_32 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_33 : List (ℕ × List ℕ × List ℕ) := [
(0x468764c4093c002184e943847a00f8,[0x18459540819c8,0x1882ac6072604,0x882ada061e0e,0x4151ccf73409,0x12e3a90b13001,0xb0231a640c0b,0x413a5af50c0e,0xac410705980e,0x1c03a4881316a,0x224a86f71807,0x52410c68d66,0x164430ee2a810,0x10c5952080dc4,0x1cb6112a29c08,0xb4388c4a8a7,0x205431a32180b,0xb430ee82924,0xb0220cd58c0c,0x88594e0635d0,0x1842acc072a08,0xee5248b12001,0x1c951d8b12001,0x1cf3a90b09122,0x1ee4a90b11d81,0x1cf51d8b11121,0x20e5a14761125,0x1cb221472a40c,0x16c4112e028b0,0x16e230ea2a408,0xc868c90130a1,0x1cb430e922805,0x893a90e13161,0x1cb411272a80c,0x8b6214e81ca0,0x205220cc68d60,0xac220d070d60,0x1877290b0a482,0x16e6214929c04,0x205620c32340b,0x8b430ee028b0,0xb0610664340b,0x85431b071960,0x832b1b05a0ce,0x106231b058cae,0x1ac2a0d058c8e,0xc81b58579201,0x185410700196e],[0x14207c0ce6a1275906262817c0515,0x14207c0cd711235a0e262817c0631,0x41ee6b16a4a0e6290620807300985,0x41ee6b169510e32a0c20807300a29,0x41ee191675312d2a0c208073010c9,0x1420190c9741af5a0e262817c1451,0x41ee6b16a4a0e62144100c6ec2017,0x41ee6b16a4a0e6290620807482019,0x41ee6b169514e2220c100c6ec2033,0x3e0e6a92b60d0011cc52046f02039,0x39304344028586190ef52c3782059,0x41ee6b169510e32a0c20807482091,0x3e0e6a92c59d0610c052046f02095,0x3850490a66a06a5b0ef0047482099,0x41ee6a507310416140b1a860c20c9,0x39304344501187184cf52c37820d1,0x393030445610071b50f52c3782191,0x39303044c2b408190ef52c3782219,0x41ee6b16a4a0e62906208074c2411,0x8c583c8c4a9cb01d0168c1a82451,0x8c541c8c7292b03e0168c1a82511,0x8c541c8e63d300296168c1a82611,0x41ee191675312d2a0c20807482811,0x3e0e31d285a98d10c052046f02815,0x3850520a3690c95b0ef0047482819,0x3e0e31d2b40d80129a52046f02831,0x3850520a3690c95b0ef00474c2889,0x3850520ad1b0c75912f0047482891,0x393039040604a61b50f52c3782911,0x41ee09106114e0625ab1a860c2981,0x41ee09102324ed6140b1a860c2a09,0x39303904c034a8184cf52c3782a11,0x41ee115675312d220c100c6ec3013,0x3e0e00d286296d11cc52046f03019,0x3e0e00d2c41d66129a52046f03091,0x41ee6b16a4a0e6290610087584984,0x41ee6b169510e32a0c10087584a28,0x41ee191675312d2a0c100875850c8,0x3db05988e124ac40d4101c30c85c0,0x3db05988270caa4258101c30c8648,0x3db062485119cb40d4101c30c8f00,0x41ee6b16a4a0e629061008760c408,0x21ca114696bd90310e102c2fcc428,0x41ee6b16a4a0e629061008764c440,0x41ee6b16a4a0e629061008768c448,0x41ee6b169510e32a0c1008760c480,0x21ca1146d4918733e0102c2fcc484,0x41ee6b169510e32a0c1008768c4c0,0x41ee32169391432b1a1008764c500,0xde452202694c95b0e10386ecc540,0x41ee32169391432b1a1008768c580,0x41ee321674b14d29061008764c600,0x41ee321674b14d29061008768c608,0xde45220d130c7595210386ecc640,0xde4496066a04a5b0e10386ecc700,0x41ee6b16a4a0e629061008770c888,0x41ee191675312d2a0c1008760cc00,0x21ca3906c495a233e0102c2fccc04,0x21ca3906963db03144102c2fccc20,0x41ee1916a3a1262b1a1008768cd00,0x41ee191675312d2a0c1008768ce00,0x21ca83c6c69522310e102c2fcd408,0x21ca83c6d611273144102c2fcd480]),
(0x8f01001a0d380cc00b0345471180f8,[0x1f0618e503483,0xe6241ec68ca0,0x1ac29067801e6,0x1ac194d03900f,0x1588cc5406e],[0x18837c0ae6a96c3a12100814c4834,0x8a77c06e6a96c221210181d84c24]),
(0x878021e233f331980060f0f6180cc0,[0x41611e8800e3,0xe8609640806f,0x18440c225c0e0,0x834056c040e2,0x2c208e803c70,0x188391e258023,0x41430837c0e0,0xc50414e1ada4],[0x3e0e6b141014873250312c0508c0c]),
(0x8f0100c2097860c008a26464dc01a9,[0xc763e020b460,0x1614bca0530c8,0x1ac80c470bc06,0xe66882f03070],[0x35817c14b31c64708a940066c4825]),
(0x81e0181cf000cf981860c0c186331e,[0x1224040a2c0c7,0xe5320497a820,0x4151c082b0c9,0x142484a6820e0,0x27408a662540,0x146494e858820,0x2611549720e0,0x12a3a041014cd,0xe2504082b0c9,0xa64240a0ac47],[0x3e09410a312dca399a10306880057,0x1489441e312dc1019aa3b06880075,0x14907a5031040b719aa3b068800d5,0x10a943e0b70c4a399a10306880117,0x41e94148b70c41019aa3b06880135,0x10af8250b728e3119a10306880147,0x41e52082b724e830daa0306a40155,0x10af8250e59d43119810346880174,0x41e52250b70403119aa3b068801c5,0x10a943e0e58c475198103468801d4,0x25107948100c4b719aa3b06880315,0x2505241e102dc3119aa3b06880345,0x3e09410a313967519810346880354]),
(0x9e0081e33c030c0781ef0f01860cc0,[0x1ca491e268023,0x83709aa80121,0x22711ea80123,0x14970de16ac44,0x1c450c226c120,0x1c31114983420,0x417260351c8f,0x64705a981542,0x22538640412f,0x14e124837b420,0x1ca224416bc60,0x412392a03c70,0x644b80d14141,0x64489ae04141,0x831381053429],[0x298b73601014831250733c33c3700,0x398b51487336031250103c33ca043,0x41ee6ad4941cc520c41030754b00c]),
(0xe18009e083cc3167f9830036180cc0,[0x142091e8800e3,0x834092a040e1,0x14821c2203c69,0x222290703c70,0x8350928080f0,0xe80a9af1b844,0x645052781502,0x4a40464040ef,0x22511e8180f0,0x10a11c830242f,0x41429af1ace4,0x1805ba057a4cd,0xc5041cc1a564,0xe85092478061,0xc50256c241c3],[0x416d3b9ea60403114894185fc830c]),
(0x518798610c130f86000333379e001e,[0x1a41c1ca28126,0x414316f018ee,0x22731663bca8,0x1820bdc8300e5,0x836c0c552c09,0x835357071520,0x4f02d85404c7,0x16f080c53c048],[]),
(0x518798610c330186006333379e001e,[0x645357071520,0x2263dc8300e5,0x901adaa30125,0x4c0bdc8280e6,0x645c0a64b40a,0x182005072bdc6,0x9068cc54ac0a,0xc13cc542c27,0xc5735630c082],[0x1d267a9c311481021905b44903005]),
(0x430fb0c2182600038ce6778f0001f8,[0x430bdc930107,0x855b59001d4e,0x90614e65b40a,0x18d240e5500cb,0x856a8e65b20e,0x411bda7440c9,0x1ac240c753cab],[0x41ee6b0e6290625a8204a075c3009,0x41ee6b0623982042965224408300b,0x41ee6b0a44a020188e65a83943019,0x3e0e5a9062902049c626b03743209]),
(0x446726624023c101a670cc0061b31e,[0x1462b9e238028,0x8b441c3634e0,0x1cc3a08328166,0x2233dca4b4a0,0x833ac0e8350c,0xa60a92f70047,0xc50292f40447,0xe85b1c301490,0x64441cb634e0,0x413292f734a0,0x2233dc9034aa],[]),
(0x446726644003c0f8267cc00061b31e,[0x413292f034ae,0x64441cb4b0e0,0x1420bdc6600ad,0x4133dca4b0a0,0x1e20a926600ad,0x18d725630c082,0x8342d30034ee],[]),
(0x446726644003c0f8660cc03061b31e,[0x901ad28600ed,0x8342d30034ee,0x83441cb4b0e0,0x2253dc6680ac,0x4a0bdc6600ad,0x9058c0d42587,0x227a96c339a5,0x14f080a66244d,0x1400bca66a44c,0x415300d72de5,0x16480d076b80c,0x417a8c56b80c],[0x292e42c8568c47604067c050c201d,0x292e42ccf6948760c41040538221c,0x41ee189a8604072914b3243fc2415,0x3e0e688871b161024a65206a02445,0x41ee6b16a49cc520c410207782a0c,0x1905229e97040311d905b444c2c05]),
(0x830730020e380cc00a8385471190f8,[0x18d29ccf80083,0x1630a80c4404e,0x14272c614b100,0x10e1280359c29],[0xc4541da961a0f22dc10282d84807])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_33 : OK 16 L17.flatten (d16_0_33.map (fun x => x.1)) := bat_ok (by decide) d16_0_33 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_34 : List (ℕ × List ℕ × List ℕ) := [
(0x8f0100e208f830c00a62353476401e,[0xc5831a218024,0x1481b80549c8b,0x1cc22a0559c60,0x418358733ca0,0x128539e023563,0x1691a0c073c8a,0x19028022198e4,0x1c8224a01b54b],[0x40383ccc49107515a25b82d40a15]),
(0x5187986100330186066333379e001e,[0x901b56a28126,0x83541cd0192b,0xa67358220023,0x4c0bdc7020a6,0x41701876bd05,0x4c784a63b808,0x18013d0732c25,0x1ab1c1c929146,0x182784e833805],[0x41ee6b1673292520c41020774284c,0x1d267a9c311481021905b448c3035,0x41ee6b16312921020e62907843045,0x14e47a1cc68c41019504ac77c3105,0x25487adc521cc31041063475c3301]),
(0x830730020d380cc00a8385471180f8,[0x18d798e4040a3,0x2252c6c41809,0x20f3106c01cad,0x1c302207129a1,0xe61b58579200],[0x41e17358b525073148310076c4834]),
(0x740726604c10f09e207cc00679801e,[0x8342d30014ee,0x83825672b906,0x4f0a926600ad,0x1420bdcc281a6,0x203490e82ac06,0x169190a638208,0x417a926600ad,0x8b1c1c8300e5,0x4153dcd30185,0x835c0c542407,0x2203cc56292d,0x142005ac2bdc6],[]),
(0x740726604c10f09e600cc03679801e,[0x1420bdcd30185,0x8342d30018ee,0x4153dcc32da5,0x2041a566380a8,0x20448d072ac06,0x4153dcc281a6,0x6482d2733905,0x20448cc53ac08,0x6459cc54260e,0x1420bdcc281a6,0xa0bca66244d,0x14f080a66a44c,0x10224a63bc68],[0x41ee6b16a48c41020e629077c2405,0x41ee3ada860c41019452244282407,0x41ee419a96148100c475a8374240d,0x41ee62d494040d11cc520c6a02415,0x41ee419a961041014675a83882445,0x41ee395a860c410114b3244042c05]),
(0x8f0100e208f830c80a62343476401e,[0x835a50a315c0,0x6a5910e0152c,0x1c81a80559c89,0x1095a9c379480,0xb1a8cc43c89,0x10a2240b2bdc3,0x12470c0b2990a,0x837280b2b109,0x12450c0b299c8,0x1c8524051b48b],[0x358e83ce65a883104054a0670009d,0x358e83cc752c44184054a0684011d,0x41ea4a0e62904102dc36b06580195,0x358e110ca3ae0f184054a0684021d,0x41ea104e53112802dc36b06580295,0x8246b0ea715280196383c6640315,0x8ae5b06d51d09304047c01880391,0x102283ced70d8b019454a01482095,0x3e074246a72d8d304440146982115,0x3e076346e52d09304440146982215,0x8a77c06e6a96c304044241d82311]),
(0x8660601f0c0c0c460988c4ce01b31e,[0x12a0898b014ce,0xa662d226a820,0x4c0ad49818a0,0xca2a5810096f,0xcc0ac054b44a,0xcb0b00553449,0x1623040c4c145,0xc5629a04bce1,0x224adc054106,0x5531e65b4e9,0x205a60863846,0xa0331e713549,0x11260b5218e,0x1601311053426,0xb1311033429,0xa6628090bc4b,0x121328025b8ac,0x204adc83404a,0xc2aced140ca,0x4b3240162145,0x1460b00559c49,0x140324ef138ab],[0x10a942dca3b583119e10406880037,0x10507994e1a5076958102c1440117,0x106d62d4e3a501015e234065c0135,0x3e08498eb70c825158103465c0217,0x3e02228c372121015876ac1440235,0x41ee6b16a4a0e6290620807800315,0x41e413866525076958102c1440417,0x35841b8eb52501015e234065c0435,0x41ed62d473082940cae0106d00515,0x41ee6b16a4a0e31188101476c0534,0x41e6238ad5250311d8102c1500607,0x82d6194e2a50758e0403c6540615,0x18907b54e2a50311d610301500634,0x88f80dca321210156d3b01440705,0x212f82dc638c8a115a103065c0714,0x212f82dc638c825158103465c0817,0x88f80dca32121015876ac1440835,0x18907b54e2a50311d8102c1500907,0x35820b8a65250758e0403c6540915,0x41e6238ad5250311d610301500934,0x41ee6b16a4a0e3118a101076c0a07,0x41ed62d473082848c807146d00a15,0x41e94396731061015aa13065c0b05,0x41e4138665250d395610301440b14,0x39b07a92c5a0e6290620807800c15,0x3e02228c3721210156d3b01440d05,0x3e08498eb70c8a115a103065c0d14,0x251079cce59061015aa13065c0e05,0x10507994e1a50d395610301440e14,0x10a942dca3b58311a0103c6880f04]),
(0x8331300a09b860c088c26464dc05a9,[0x1280b96569140,0x1652292e60500,0x14e0ad2581100,0xa84902e7a960,0x207220a69d69,0x805952833d4c,0x1692902e02906,0x10e504853ad20,0x109514040bdcb,0x16a414044b1c1,0x1092b8012356a,0x16a4b801240a8,0x1697140441941,0x12b41404519c1,0x16e2a80124128,0x16542404099ca,0x1454ac040b1c8,0x14542c040b1c9,0x10953801234ab,0x14b2b80124109,0x10e2a4012356a,0x14e2ac0144124],[0x41ee6b16a4a0e6290620807880195,0x31a87c14b31c22700834946d40295,0x31ab089462b909201e33c06580315,0x48d7c06e51909101653b01480385,0x21277c16e0880550c8d330698038a,0x44b634ae51909201e33c06580495,0x10ab634ee4280130de24c06e00515,0x31ab7c107314207244450c2040531,0x41ea4a1cb104a0399a41b06980585,0x41e2205c33292869cab030148058a,0x358e83d285a8e6290620807880615,0x3e0d091461b909101653b01480685,0x3e07424225b80550c8d330698068a,0x250a83c4172ca0399a41b06980705,0x102283cca70d2869cab030148070a,0x41e7181c82b58b328824842280e11,0x31a57c14b424c770443200788218a,0x14866b14871c205a44f1c06e0228a,0x41ee6b0e8298015a88248c20422c8,0x3584105c53292859c6f040658230a,0x8246b0ca7152859c6f040658248a,0x41ee6b16a39841424640146d4250a,0x3e056350952cc770443200788260a,0x3e0600da54396c3a4445042283188,0xc0783cad7218b328824842284191,0x667c10e6956c3a444504228a608]),
(0x8319308208f830c80862343476431e,[0x10a5b80521d23,0x16c1e22b0c7,0x14b2398044069,0x1091b9e05348b,0xa76c10e12801,0x12e5200523563,0x322de95190c,0x644ade67300a,0x223c1ec69805,0x109700646bd65,0xa03c10e6ad42,0x14b7006483125,0x20029d6a131c1,0x2269ccf83005,0xa069d28829c2,0x835812833dcc,0x834816a7b1c6,0x416c1e62b007,0x16950c04299c8,0x12870c0453d65,0xf028022531ae,0x8724ed53ca4,0x1601a8cc4408e,0x835a1804bd4e,0x834a9e07310b],[0x3e056350952cc7205c200c7880195,0x41ee6b16a39841025032906d40295,0x41ee6b16a4a0e62906208079002c5,0x8246b0ca7152801d6383c6580315,0x88c7c1ae498e82840352c19c0391,0x3584105c53292801d6383c6580495,0x14866b14871c201a56283c6e00515,0xc4541da961a0f504045b82d80531,0x41ea4a1cb31462384046b06900591,0x31a57c14b424c7205c200c7880615,0x3e0c111266b8e82840352c19c0691,0x250a83cc572c62384046b06900711,0x102283cca70d2801da562c1482095,0x41ee6b16a4a0e62906208079820c5,0x3e07424225b80530d446346982115,0x41e2205c33292801da562c1482215,0x358e83d285a8e6290620807982245,0x41e3289c45358b384064a01742311,0x21277c16e0880530d446346982415,0x144383d4d7118b384064a01742491,0x41ee6b16a4a0e62840418879c2511,0x41ee6b16a4a0e6290620807a03085,0x41e93a8642984b731a10202c430c4,0x41ee6b16a4a0e6290620807a43105,0x358e83d285a8e6290620807a0a205,0x1d4983ca61904b731a10202c4a244,0x358e83d285a8e6290620807a4a405]),
(0x468720e4083c00298468c3c676001e,[0x10522da019e0e,0xac22cc072a03,0x417a9a649407,0xea4896e79401,0x1ee024e14284c,0x1423840f71925,0x1ee480e262828,0x2279ccd4940a,0xe2504054b5cf,0x83441cb0158d,0x835b0a0419d0],[0x2dcd19106614e25260103c5702017,0x2dcd19106614205260713c5682055,0x2dcd01501610c35260713c5682215]),
(0x4b314318810e0fc00c6186088c50f8,[0x4151870030e8,0x2250cc703209,0xc381c226b94c,0x1871187073420,0x223c1cc500c3,0xc23840a6220e,0xc3640223a80d,0x6681c0c0b44a,0x1c3600226a4e5],[]),
(0x4bc14078840e33c001e6003207f0c0,[0x641315071420,0x22241cc53460,0x83608b072801,0x106700eb13d21,0xeb4bdc62b500,0x73352f6156e],[0x292e590ad3b0cf80c4102050c218c,0x41ee428404ac6c694873046dc2485])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_34 : OK 16 L17.flatten (d16_0_34.map (fun x => x.1)) := bat_ok (by decide) d16_0_34 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_35 : List (ℕ × List ℕ × List ℕ) := [
(0x1e06827f0c0c00460988c4ce003fc0,[0xe8111c36c020,0x2271d040346a,0x1aa62ce130045,0x1ae0906704048,0x169628c5101e1],[]),
(0x4b074360840e33c00b80360a01cc1e,[0x871b150718a0,0x833b150700a6,0x14e219283ac60,0x8381c0c538a6,0xf0214cc53460,0xc53a98e23470],[]),
(0x4b314318810e0fc008e186088c50f8,[0x411a98749a00,0x8b439e503526,0xc3809ac080ea,0xec141c603423,0x85701686bd2c,0xf01186c0342a,0x1c3600416a4e5,0xf060cc20282d,0xf010ccc0342a,0x14c3c1c61882d],[0x3e0e021a33944b311490b03402461]),
(0x4b0741e0900ec3c00e0030c8060cde,[0x6433a0c034a8,0xc5229c802470,0x64329c802cb0,0xc52394862460,0x224bdcb3b500,0x642c1ca034cc],[0x41ee429804ada521cc31046c82095,0x292e599ed3b20520c4102053821b0]),
(0x481f4f00840e33062a00303267fc00,[0x12743150014ce,0x165789440806d,0x2223dcb2b460,0xc7441cc53520,0x7819286b94c,0x1c56002248da7,0xab1894e7b481],[]),
(0x48374f00810e0f01a88181828ddc20,[0x8b139e543420,0x1274315070cc0,0x1ca4a0060ace2,0x1874c1c603503,0x4b2040f728a8,0xe311285898d,0xc7441cc53520,0x1073248e8058a,0xf061860429a9,0x2222c0f728a8,0xf0498604354c,0x225954070de4,0x1a833a0c214eb],[0x3e0e40cc04ac4c51da52046cc24c1]),
(0x48674c60900ec3182800303866331e,[0xa612cef0282e,0x644c1cc0350a,0x2233dcb034a7,0x18b7350414061,0x83441cc53520,0x128500702b086,0xc50acef72848,0xeb095af3284e,0xee080c56a44c],[0x3e0e021a348587289662283402415]),
(0x4b314318810e0f820c6186088c50f8,[0x22720e602989,0x460b150400ee,0x223a9861a200,0x413c1cc180ca,0x10d239eb600a6,0x223b14672200,0xe23040a70e0c],[0x41ee1350c3948a5992100c3fc2183,0x41ee034ec4144a5992120c42424a1]),
(0x4c71ce0001c0fc1fb8fc73871c0000,[0x1093c0436002d,0x86794435802a,0xa623dcb10141,0xe86243070c4d,0x1e5218435802a,0x10981c226b86c,0x85519e258c2e,0x237888501cd0],[0x41ea7358b41cc520c410247b4c007]),
(0x442764e4083c00218468c3c47e001e,[0x83640a803566,0x83596080358e,0x18440c1071965,0x64440ac0196d,0x10b830e91b804],[0x384c3906a414206a4cb7c02ac2095,0x390a00d850a447591a67c02f82415,0x394c01c65090496ad067c02842815,0x390a135251b087584067c02fc2891]),
(0x44a760e4083c00218468c3c676001e,[0x18b23a082a460,0x8c58c102990e,0x147124ae7ac20,0x105710e01b56c,0xe9701425bc28,0x22515e673407,0x417a9a639409,0x64431a059a0e,0x645b01071905,0x223a80f2992e],[]),
(0x422764e4083c00218469c2c47e001e,[0x645960c0190e,0x168231c582460,0x83440ac69960,0x83640a833560,0x8c28d0b341c0,0x644160c71960],[0x28ad7b850325076040b190180201d,0x384c39068514206a4cb7c02b82095,0x384a29d8640c20591a97c03042415,0x384c01461511076a4cb7c02b82815]),
(0x6c01301a34030c87a3920c019070c0,[0x4119dca02c90,0x4123a0951860,0x1e53c0034248c],[]),
(0x6c01301a34030c87a1920d019070c0,[0x4151c035c088,0x64385f01240a,0x830a92e3b440],[]),
(0x48674660c00fc318380030c061b31e,[0xe82315072460,0x83441cc534e0,0x2233dcb4b4a0,0xa65894f0a40e,0x1075249033005,0x14e400c522ce3,0xa67a56151c40,0x10753a0333085],[0x41ee3106102167495825347382055,0x41ee62d4941cc520c4103477820f0]),
(0x198f87c0c1cc1d9c670c0c00001df8,[0x1c76a0c55808c,0x436040f42967,0xc569010429c7,0x23609670250f,0xec5a0626802e,0xc571107825a0,0x1076918b285c6,0x43385495bd0c,0xe8585cd19182],[0x41e7314831040d5a98943866800db,0x41eb718a41a0e2081496344381cc1,0x3e062adc41a0ea4b04103443834c8,0x41ee6b1620a928398a41807b43cc0]),
(0x8d81c0018c04f099a1903c079e001e,[0x20f2984118124,0xc57a56220023,0xc523e0950460,0x1a859c0c13941,0x20f2a422238c3],[]),
(0x119e9999f033019801e0c0c6183300,[0x22231ae39468,0x225350029126,0xaa3242259db0,0x43205076a58e,0x225a5c5434ca],[]),
(0x8c31c001e007189288c261863c01a9,[0x41498e303a0f,0x693c1e209900,0x107125801aa0f,0x2219cc9741e0,0xc8780622412b,0x816994503d6e,0x433c1e971900],[0x41ee485ac5a907314831002a84125]),
(0x8cc1c08183043c47a0683e0207f0c0,[0x644be0152040,0x414c1e40206e,0x8343e010244b,0x22225100386f,0x834c1e12a040,0x1f0091c941443,0x10908dd079444,0x128804021bdc4,0x228212473c60,0x667a14b134e1,0x1ac280ea8196e,0x14b2b40721983],[0x41ee6b16a4a0e6290620807a81485,0x3e0e4192d3a98428c4102c4a0848c,0x41c503cc8634eb50c811243b09085]),
(0x8cc1c0098604784f20c86e002f5409,[0xa47a50254060,0x109115c32060f,0x654c1e202081,0x827a12504066,0x432a1307b880,0x434c1e572080,0x128115d078064,0x432a5100388f,0x1ac080eb8194e,0x16651c8f6a00c,0x10a32c44695e7,0xa643dab228e2,0x1485bda7200c5,0x62225107b8a0,0x43225107b805],[0x41ee6b16a4a0e6290620807ac148c,0x25005316d83ce6184822b87a81494,0x2d406346e83c89384c241408044c4,0x2d80718ed7c10908c445142286086,0x41e0734ec5a8c92848240c07c60c4,0x4071b52c7c08e521622982e480aa,0x3e0e4092d3a980298640ac49c8498,0x3dc10404452c6d419276143cc908a,0x3dc10404452c6d419276143b8908c,0x3dc10404452c6d419276143c89098]),
(0x8c19c08180c58c71ac0e08c206431e,[0x417a506040ea,0x1223840f828c5,0x417a1275c0c0,0x474c1e602025,0xe64c1e272020,0x22825062bce0,0xa88004172ced,0x128389d0798a1,0x2e3c0684b4c5,0x413c1e82acc9],[0x41ee6b16a4a0e6284041887b014c1,0x2060310e55a84f741814b434080a5,0x41c953d07290cd60c4102c3c49083,0x41c22bd686348a4840331c43090a1,0x3dc5640833892b504064343dc90c1])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_35 : OK 16 L17.flatten (d16_0_35.map (fun x => x.1)) := bat_ok (by decide) d16_0_35 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_36 : List (ℕ × List ℕ × List ℕ) := [
(0x8c61c0006c073087b990f00079b300,[0x417a566200a3,0x20f1904140127,0x20448c0243827,0x834c1e203828,0xa67894b4b401,0xcb6940253c2c,0x640c1e901c4e,0x20448c070b902],[]),
(0x8c61c001e00730878980f30679b300,[0x1f01904138128,0x64125d079c20,0x410396d814c4,0xa65b4016384a,0xa65b5e15004c,0x833c1e970500,0xcd5940c0b942,0x834c04143807],[]),
(0x4a0f89c030031ce39f1f8000001df8,[0x430bd28580ea,0xc4495cd3b008,0xa6690104a18e,0x435840f72149,0x4178ce85a40a,0x2313d2752160,0xc5810e86240d],[]),
(0x8c07c001e007609a0a838034f180f8,[0x20f224e500d06,0x1253be0401903,0x853c1e971900,0xca12c6f0242d,0xe8225807aa05,0x22581ac3394f],[0x41ee485ac5a907314831002d04134]),
(0x8cc1c02180c46c4da2898e008ddc20,[0x227a504540a0,0xa44c1e172040,0x81121255c1e0,0x22825041bca0,0x109090707b845,0x492840f82883,0x440be09580a8,0x25141e41a120,0xa28040923c68],[0x2d406346e83d24118a70a008040d1,0x41c553cc8189272358102c3d09083,0x41c303ca7635662292112040c9089,0x41c153cc8181272b58222c3ec9091]),
(0x8c60c20193043c47a0683b0801bfc0,[0x12823e0113860,0x834c1e102047,0xa65b5e863807,0x41225100386f,0x224c1e472060],[0x41e0720ad62ce650c241242284095]),
(0x8c31c0006607149338d260041c05a9,[0x4119de970110,0x693be0209900,0x812a16a031e9,0x10f49c801a841,0xe3141e80052e,0x18f428012ace4,0x203b1287160a,0x1238082803ce6],[]),
(0x8c07c00060c5509c3b1340049180f8,[0xe6225d078ca0,0x68480f00b0a2,0x6a031eb3844e,0x12f30c8509c02,0x20f29cc920068,0x1c82414d3b005,0x20f2a4e418106],[]),
(0x8cc1c02180c46cc1a31804430ddc20,[0x222c1e91a080,0x663adc8501ac,0x2223e09520a0,0xed5986c43940],[]),
(0x8cc1c02180c46cc1a31846030ddc20,[0x221a0a903e0b,0x228150903c64,0xa9110700382f,0x10c6b966800e3,0x490c1e4400a3,0x2052258e08c02,0x222be0952080],[0x240119c462b9eb6a9882404e801c5]),
(0x8c60c20193043cc620780708603fc0,[0x4122a077b060,0x6411dea82c20,0x20f111c04a023],[]),
(0x8c07c001e003509c0b0340747180f8,[0x20f41489198e0,0x2042a5c63b408,0x6d130ce0402b,0x20f2a0c91ac87,0x692a0cf3ac10,0x2072a1c023069,0x20f395241990e],[0x41ee499ac5a90720c410142c84034,0x28e04b02b194cd811027b86c04035,0x3e0e3994d4a083594410305784434]),
(0x8c07c001e007509c0a8380347190f8,[0x1f02a46730104,0x8329cd07a5c8,0xa9241e800ce6,0xe548c907b900,0x1f04906733905,0x12740c85041ea,0x1f042480198e5,0xf02a1c04b083],[0x1026128e942d8d814037b873c4015,0x41ee6354b20ce2325010147b04017,0x41ee6354b20c20125073147a84055,0x41ee6354b29060125073047ac4095,0x2500629ab08c8e141e73147a84115]),
(0x8c07c001e005509c0a838034f180f8,[0x832a5c678207,0x163128cf0242c,0x20f3a48519900,0x12443e05018eb,0xa7241e900d0e],[0x820218a71ad8d7a50a8386bc4035,0x41ee499ac5a90720c410142d84134]),
(0x8c39c00198054cf0207800c266701e,[0xc713e090202a,0x22494cf028ee,0x22398af82540,0x10a5bda438066,0xe2498af82820,0x4132547815e0],[]),
(0x8c31c001e047189308c261871881a9,[0x1064be030082b,0x815a8c5635e0,0x274a0107b06a,0x1656848a33d80,0x1ec5a80409ca8,0xad6102b0194e,0x242b5eb728cc,0x6913e08304e0,0x623a5d04180f],[0x1026128e942d8d78e050387384035]),
(0x8c31c021e0070c91886231871c10e6,[0x413c1e971900,0x1093bc6a12c01,0x1a55906c33940,0x1118e973e04,0x6a5b12869c05,0x16a2b1e01a08d,0xad62dc051864,0x12803e0151c4b,0x208092733d0e,0xd6160e2186b,0x1ac00c8b71550,0x167425837aa01,0x10049d6a80de2,0x22041e871d26,0x2249cc0839e8,0x1078258312801,0x1ec50c853b968,0x85581ac3394f,0x83531a53b968,0xc734e32aa04,0xe04404163923,0x1a56106b71940,0x233b12872a05,0x83a5837ae02,0xed1a1d04858a,0x83a58312a0f,0x10979d6a10c01,0xc1a9c5411a7,0xa46816a33d8e],[0x3c4759185199a943a010287680354,0x41ee6b16a4a0e6290620807d40a49,0x41ee6b16a4a0e6290620807dc0a89,0x41ee6b16a4a0e6290620807f00c89,0x41ee6b16a4a0e6290620807fc1521,0x41ee6b16a4a0e6290620808082849,0x41ee6b16a4a0e62906208080c2851,0x1020124682ad4e3c1ed6187d84251,0x1020124682a96e3c1ed6187cc4291,0x41ee6b16a4a0e6290620808204311,0x41ee6b16a4a0e6290610088244350,0x39ed1052c3a0a080c865a84244489,0x41ee6b16a4a0e6290620808284491,0x39a22206a494c75be010302d89424,0x39a32ac88618e24c1e10285849504,0x41ee6b16a4a0e62906100883c9520,0x41ee6b16a4a0e6290620808409881]),
(0x8c07c021e007609c0b0380347190e6,[0xa7410707b920,0xf040c8563920,0xa9441e4198e0,0x2053a5c041864,0x14b600221bda8,0x1072a58322a0f,0x220198d22dcf,0xb04906733900,0xa7ace813121,0x201194b73da4,0x850de961567,0x1a06396119850,0x8b79909140a1,0xb53da249828,0xe5490707b900,0x1091be05590ea,0x41581ac7b946,0xa43c1e971900,0x833a1d04958a,0x10938dea2ac10,0x53c1e971904,0x10903c6a29d64,0x180734e30aa02,0x2012dcd7998a,0x22035eb6194e,0xa62ce80bc62,0x225818d7b946],[0x2d27315ea20d82435c10404f40534,0x41ee6b16a4a0e6290620807d008c9,0x3dae189504a0872b1610185781314,0x41ee6354b20ce2498a10207b01434,0x41ee6b16a4a0e6290610087f41514,0x2d40188a4399014bdd06343484059,0x2d40188a43a0c14bdd063434c4099,0x35803992808c85141cf52c35c40c9,0x2d40188a4499013bdd06343504149,0x82022caa1a50e3c1ed6187e44251,0x82022caa1a12e3c1ed6187e04291,0x82022caa3a50e1c1ed6187e84341,0x41ee6b16a4a0e62906208081c4491,0x41ee6b16a4a0e6290620808308889]),
(0x8c31c009e007189308c261871881a9,[0x1866b964080b0,0xad5848c03946,0x433c1e971900,0xab5102d0198f,0xc71880e4920f,0x123441e2018e1,0x849d6a831e2,0xad6102b0194e,0x242b54b70186,0x246adc563cca],[0x41ee6b16a4a0e6290620807b80135,0x41ee6b16a4a0e6290620807c00435,0x41ee6354b20c20399222a07a81425,0x39871050a20ca05bd268342d49421])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_36 : OK 16 L17.flatten (d16_0_36.map (fun x => x.1)) := bat_ok (by decide) d16_0_36 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_37 : List (ℕ × List ℕ × List ℕ) := [
(0x8c31c009e007189308c261863c01a9,[0xc71a5c178202,0x1a56102b71940,0x815b58533940,0xc81248f1ac10,0x623c1e971900,0x10149d6a1b010,0x16a615040bc0d,0x10903e0758c4a,0x16a6102503da8,0xcc6b96580081],[0x41ee6b16a4a0e6290620807bc0135,0x41ee6b16a4a0e6290620807c40435,0x41ee6354b29060399220a07ac1425,0x3960118281b0e54bc8d8283089421]),
(0x8c31c009e007189308c261171c05a9,[0xf01a1c113009,0x8b2a8cf6240d,0x16a6150023c2d,0x10748d40105f0,0x12278068240e6,0x1a55902c03946,0x433c1e971900,0x1ac080ab8114e,0x40498f07b864,0x1a02b0ce0c08b,0x10049d6a131f0,0x816956a73d86,0xa46816a73d86,0x203100e870526,0x207021c148d82,0x18a0816d410a7,0x624c1e733900,0x164028cf6152d,0x1207a0c35c04a,0x1283be0352c40,0x180504ad3b968,0xc6854b820ae,0x248c86439f0,0x10009d6a82583,0xa7ace82b124,0x1a02b0ce54081,0x18a0048b395a8,0x18a5848501da8,0x10449d6a131f0,0x20a62ce82242d,0x12f1010722866,0xad6102b0194e,0x493be0351904,0xad62dc02182a,0x1f01882733909,0x943c62598ea,0x1ac5848583948,0x12013ce832864],[0x41ee6b16a4a0e6290620807c80255,0x41ee6b16a4a0e6290620807cc0295,0xc062ad8a3a12e692020bc7c00435,0x41ee6b16a4a0e6290620807d80495,0x41ee6b16a4a0e6290620807f80b48,0x41ee6b16a4a0e6290620808001285,0x2500629ab08c8e39a022bc7a81425,0x41ee6b16a4a0e6290620808101485,0x41ee6b16a4a0e6290620808141524,0x41ee6b16a4a0e62906208082c284a,0x1026124e86296e1c0ad7808142852,0x1026128e942d8d78e050387404015,0x41ee6b16a4a0e6214430047b84055,0x41ee6b16a4a0e6214430047bc4095,0x14061a4e86296e1408d7847bc4215,0x2060218a70b54e5bd228305104251,0x1026124e86296e1c0ad7808104252,0x1026124e86296e1c0ad7807d84254,0x1026124e86296e1c0ad7808004292,0x1026124e86296e1c0ad7807cc4294,0x14061a4e86296e1408d7847b84415,0x3e0e1054d31ca04a1641b05104485,0x1026124e86296e1c0ad7807c84494,0x3e0731483428204b9626b02d4604a,0x18ae1048352da0824ec43c7a86052,0x102e11d285a98680da503c7c06054,0x1026124e86296e1c0ad7807f88d80,0x39a01202a28c875bd268302d49421,0x1026124e86296e1c0ad78082c9520]),
(0x8c31c009e007189308c251871c01a9,[0x1866b964800a1,0x10748d42081f0,0x1223be0351900,0x2034844703906,0x207404430392c,0x2281cc343dc9,0xe680c020bdc9,0x12838d4f0ac50,0xa4035eb7194c],[0x14061a4e86296e809a40bc7bc0135]),
(0x8c31c021e0070c91886271871a00f8,[0x2020a5c638068,0x2241c700392f,0x49820c13bc60,0xc81a4225be00,0xcc70c8082cad,0x223c1e971900,0x41325d079c60,0x29120c37ae07],[0x2060218a70b54e7ad891405100135]),
(0x8c31c009e007189308a261871c05a9,[0x4943e03598e0,0x433c1e90190e,0x2074044363920,0x12740d40105f0,0x2034882733900,0x4349cc0839e8,0x693c1e201901,0x1a56008b71941,0xa4581ac7b946,0x349cc20b9f0,0x2248cf07b906,0x55918d7b946,0x67408307b920,0x123441e2018e1,0x56902c3394b,0x1402b1eb6a081,0xc7048d3a8b0,0x1603112f2a84d,0x1e05894831d24,0x1207a0c23c16a,0xe84c14103062,0x85035eb728cc,0x2798e35b924,0x1a06160e51824,0xc7188a483dc9,0x1800a9c5411a7,0x1a0730c40acb0,0x2000b923618ed,0xad6016471941,0x1f01a5c209cc8,0xad030c453961,0x10049d6a1b1e1,0x1247a0c254167,0x8502dcd7998a,0x855818d7b946,0xb7a8c44b4a8],[0x14061a4e86296e809a40bc7b80135,0x41ee6b16a4a0e6290620807e00295,0x41ee6b16a4a0e6290620807e40315,0x41ee6b16a4a0e6290620807e80351,0x41ee6b16a4a0e6290620807ec08ca,0x11aa3bd8332d0e08a002a417c1285,0x29604342728c8c788ce8246c01305,0x41ee6b16a4a0e629062080804204e,0x41ee6b16a4a0e6214430047c04055,0x41ee6b16a4a0e6214430047c44095,0xc062ad8a3a12e234507847c04115,0x3a0c105a720ca07a0ca5a46c0424c,0x82622d8a3a12e2b4707807e44254,0xae131e342cca09e046a417c428c,0x82622d8a3a12e2b4707807e04294,0x82622d8a3a12e2b4707807e84350,0x102e11d285a98680da503c7b86054,0x41ee6b16a4a0e629062080834888a,0x41ee6b16a4a0e6290620808388c82,0x41ee6b16a4a0e6290620808449122,0x82622d8a3a12e2b4707808049124,0x82622d8a3a12e2b4707808349482,0x82622d8a3a12e2b4707807ec9580,0x82622d8a3a12e2b470780844a04a]),
(0x8c19c08063070c91b87330061e001e,[0xcc694648016e,0xaf3256408062,0x1220c1e8280e6,0x16468c0a33d85,0x224c1e8280e6,0x645b5e02a8cc,0x645b1ea2a00d,0x504840733905,0x836ac0a33d85,0x298090733c05,0x414c0072b906],[]),
(0x902d8041380d817042c089610aba09,[0x16a32130784e0,0x1f03212a080eb],[]),
(0x90278041380d8170426089310a2e26,[0x675213002ccf,0x20f3250a59c60,0x10f2a84031c23,0x16a418071a60f,0xa46886c43dc1],[]),
(0x8c07c02060c7609c329380041380f8,[0x4160d6d41940,0x14612c6d0382f,0x1860342270d70,0x410198d78d69,0x1631358a03826,0x1e3408a951801,0x1f02152830cee],[]),
(0x902d8041380d817042c089602aba09,[0x1cf1a981124a0,0x2879560534c3,0x16a31c29041e8,0x657044c03daa],[]),
(0x8c19c08063070c91927231041e001e,[0x645156d41980,0xca22cad7b860,0x645998d79409,0x8a60c0b2bda8,0x41041e92a0ce,0x22441e9018e5],[]),
(0x8c07c02060c7609c3a9340041180f8,[0xc84bc6220025,0xa93c1e419900,0x2051a5c641007,0x6f024413a0c5],[]),
(0x8c18c081e4070c91886230c59640de,[0x1f0388290190e,0xe8825850a802,0x1855b50024143,0x12879d6a09402,0x1ac195c05408b,0x224c1e733900,0x1ec5006443967,0x413c1e90190e,0x6022dcd7998a,0x14b6110303cad,0x160228cf2a46d],[0x41e0490ac0a147199a25b82ac4245,0x41e0490ac0a907199a25b82b84285,0x41e0590ec284491a1aa3382844305,0x41e2490ac5a147199a10382c44344,0x41e0490ac0a9071b4c25b82f04485]),
(0x8c18c081e4070c91886230c596431e,[0x109115e782820,0x1f03882971900,0x1070a40f2a850,0x47441e103925,0x3235eb6194e,0x474c1e103905,0x1805b5051c144,0xaf42422500eb,0x494040f298f0,0x2241c107b8a9,0x1228050703ca6,0x413c1e971900,0x646adc653c0c],[0x2dc731483625a25220103c2fc4087,0x35c05a82828c8760a064bc2ac40c5,0x2dc7314414b0605220d23c2f84145,0x35c93144120ce062a085bc2844185,0x2d302344f718ac5040740c27c4581]),
(0x8c07046258383041aa0e08f207f0c0,[0x1c41a14180960,0x415a90e78c80,0x1c450c4b2a020,0x225a1e673403,0x1c2404640296d,0x8352c4e62020,0x80b8641416d,0x1c408c0a59448,0x640b80a59448,0x162204085186e,0x6022a055b1c2,0x1627040851883,0x1401904e2856c,0x1a0798a9140e1,0x83138085c02a,0x1802c1e719924],[0x144d62dc620d3079d4102018800c7,0x104a635c3299e84840b3c068400cd,0x88e6b14678ca942ce10406840307,0x8ae5b1a34988f80407520188030d,0x3e08635c312480098ea5946e004c5,0x41ee6b16a4a0e628c4101081804cc,0x3e05635c1390401a50b5187880705,0x41ee6b0a4104e302d4941878820c5,0x14ce21d686a92f80c410308182303,0x41ee6b10920c41029663946e02305,0x104a7c1c3299684840d3b016024c1,0x21277c143299841396103468424c4,0x250a83ce660ca22040e5b46842701,0x88e83d4658ca9434e10301602704])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_37 : OK 16 L17.flatten (d16_0_37.map (fun x => x.1)) := bat_ok (by decide) d16_0_37 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_38 : List (ℕ × List ℕ × List ℕ) := [
(0x8439c001e0070c918a6231c596401e,[0x413be0929900,0x107124af82820,0x646acaa33d80,0x1f0120c93ac20,0x8d60c0b2994e,0x836156a73da0,0x2249cd04380f,0x836340b71945,0x4141c107b925],[]),
(0x90278041380d11704260893189bf00,[0x20f3a96340126,0x1ee1298302425,0x8f6012b09c62,0x103029670be02,0x16a33e0740d20,0xa0508c8735e1,0x167825061bc04,0x1cc100642a42d,0x226b9052280c],[0x41ee6a5072046b601462881a04245]),
(0x902d8041380c857042c089612aba01,[0x14c0bdc3488a0,0x20f4a96602027,0x1f032d4702501,0x20f31c2959148,0x22731434bca4,0x626b10523c0e],[0x41ee6a50720d650804c51817c4215,0x41ee6a50720563280cc5081904231]),
(0x90278041380d917040e0893189af00,[0x1ee129832a420,0x6853e07080c2,0xe6541e902c68,0x14c1bdc249420,0xe68250b53c03],[0x3e0c4b94b3a0830980d1141c04245]),
(0x90278041380d11624260893109bf00,[0xc37a12b540e0,0x14470d3009c02,0x1f042d43024e6,0x1af0310609562],[0x2d8e535f0424851984101c18842c4]),
(0x8c18c08067070c91ba72300416401e,[0x20f3a5c141840,0x414c1e72b900,0x223be0971900,0xaf4a0643a801,0x18f0286472d07,0x2242410398af],[]),
(0x8c29c00066070c91b87230441c10f8,[0x1ec5216500c87,0xaa58c8c021af,0x1c838e025002c,0x47404101b92f,0x8503d8a32169,0x4149cd07b808,0x16d2b0c01b88a],[0x31a04a0e6808815bdc51a83f84095]),
(0x8c29c00066070c91b87230449c00f8,[0x163515cd79980,0xc7104107a5c3,0xab6906a33d80,0xaa6106b43da0,0x413c1e971900],[0x358039928188817ad458383e84035]),
(0x8c29c00066071c91b87230041c10f8,[0x493be0101903,0x1ec5216538c80,0x832a16a4bd80,0x413c1e971900,0x645140f62568,0x18f50c8502d07,0x224c06703906,0x47484107b903],[]),
(0x83c1700007de60cc00e07070effc00,[0x620c1e56008d,0x169428c7201c5,0x10b525c7280c4,0x169429c7200c5,0x16a4b8a434107,0x2280ca46bc0c,0xe6439e05b52a,0x1cb3280c4c0e8,0x128518a43bd6e,0x14b438a034127,0xc75a00953dcc,0x10b524e6201c5,0x43004a4641ed,0x1095c0ce2b544],[0x41ee6b16a4a0e6188a101084802a3,0x41ee6b0a45a928188e101885420a3,0x41ee6b16a4a0a4188e10188582283,0x41ee6b0e65a8a4188204a086040e1,0x29893c16879820188a46b85cca281,0x408f7358b525073144100c84cae00]),
(0x90278041380d116242e0893109be00,[0x411bdc503148,0x1093a970780c3,0x1f051c0932c68,0x4e0948c181aa],[]),
(0x8c39c001e0034c91886231c596401e,[0x16a231e56a060,0x413be0929900,0xe8124af82820,0x835b4ac03946,0x223c1e971900,0x14b2bd8342480,0x4141c107b925,0x6452c0d79985],[]),
(0x8439c001e0074c918a6230c596401e,[0x47496010390f,0x127121e502830,0x414c0a733900,0x413c1e971900,0x417a4e8340a0,0x223be0901905,0x1a0230ce5406b,0x1402b12822ce3],[0x39a22206a494c762de10402d84017,0x39871050a20ca06ade93402d44055,0x3960118281b0e5525e46c03084095,0x39a01202a28c8762de93402d44115]),
(0x90398019380d8170438039c06e3cc0,[0x8d60c050a1c2,0x41639696c004,0x837354562001,0x415c18d4b807,0x22735301ac0c,0x83635e51200e,0x64731450bc0d,0x206352b2404e,0x201418e3a5ab,0x1a3700a40a182,0xeb4c1e612001,0x22732091ac04,0x14043e06224e3,0x415a5ac83807,0x1007a9671c0c4,0x4182dcd3b009,0x1e05212722cc3,0x1c468c0512981,0x2074ad460a002,0x22039701b524,0x640390513541,0x410352b23203,0x64035450b902,0x410320b1b524,0x83600ae0a9a2,0x64031450b9e2],[0x3e0d5396c42486384031141b0004f,0x21268286473d855840d11c23000cd,0x2130329cf191855840d11c230024d,0x3e0d5396c4244638c810141740847,0x2d8a735097c04638c810141741047,0x41ee6a507205632998012819010c5,0x3e0a6b8a621d2c40c4102c5bc1c30,0x2d8e535f04244638c810141742047,0x41ed7248141d63299801281902245,0x3e0d538872992c40c4102c5bc2930,0x41ee6b16a4a0e628c4101085c3830,0x39ea34109191855840d11c230404d,0x10297360f41d63299801281904845,0x212e6a9f05b0a62040311c1684d10,0x3e0d5396c424a62040311c1689490,0x3e0a6b9095b0a62040311c168a310,0x14ce6a9f021d2c40c4102c5bcb030]),
(0xf3003ff98007c0f80e0767ce00000,[0xa621c435802a,0x1005a4a46b94f,0x85099c33804a],[0x41ee62d4941cc520c4103484c0678]),
(0x90278021380d8170426049308bae20,[0x1f03a969410c0,0x416148e029a3],[]),
(0x8c19058240f8c02628683bc8180cde,[0x64538a602167,0x1661a145031c4,0xc552c6e0208c,0x8e30c0a59ca8,0x16430c0a2bdc8,0x832ac0a43cce,0x16322905019cf,0xed0be0918044,0x226c1e9030e8,0xed03e0918444,0x1481acc5231cf],[0x3e0c20da83a4c1009c552c07400b5,0x41e7180ca1242872ca46b02040495,0x41e7180ca1242e415a462c2282095,0x41ee2890a2246102ce66b02682485]),
(0x80f11c0301a7810c73060060a315a9,[0x1c921d4500506,0x221b58f50170,0x1c5228e968500,0x12e428e580480,0x88299403892e,0xc42a1e0488ee,0xa93b904028c1,0x411c1ec5016d,0xc83918070925,0xc061c4f41169,0x1eb031a330447],[0x41ee6b16a4a0e6290620808500155,0xc0a1058b29dae219307a05c80315,0x41ee6b0c55a8834a04101c7900551,0x2d4c7360f39928290611000b82151,0x358e83d0720cc55a84102468c2451,0x41ee6b1075a8c520c4102468c2541,0x41e93a96e20dac314410202ac3051,0x1d4983d6e315ac20c410202aca141]),
(0x80c71c0306278101f06601828c50e6,[0x417194839120,0x642b58f50170,0x22728c80112d,0x1c95206011e01,0x8940022628d0,0x18058cc72a5f0,0x41400c753d24,0x606c1e57316a,0x487194101127,0x12e11d4040c26,0x28309c9028e4],[0x10612818b119cd4be0a3a05a80299,0x358e83cc5424641002a59c79804a9]),
(0x80c71c0306260d307c0071828c50f8,[0x417186743d20,0xe970948180c1,0x4138d09031cf,0x12e3894608103,0x49405c700ccc,0x2231d2e78d00,0x1c748948180c1,0x12270403330e8,0xc311c0e0b52f,0xa08106b53d8d,0x6671c2253d2d,0x1c83240a0c0e2,0xc74b80a0b502,0xee4854613503,0x1c641c0a0b522,0x1c9385481c0c2],[0xc0a1058b394c48250d73c5c80155,0x140120d8b51c468250d73c5a82055,0x10612818b119478250d73c5a82115,0x41e3389282394d331610145c02154])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_38 : OK 16 L17.flatten (d16_0_38.map (fun x => x.1)) := bat_ok (by decide) d16_0_38 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_39 : List (ℕ × List ℕ × List ℕ) := [
(0x80d91c0300e631307c01c03201c0de,[0x64498a703dc8,0x64494c763dc0,0x127238c82a860,0x64395097b1c0,0x206521a270029,0x1a8328413c00e],[0x41e3389282394d5840c2985c000ad,0x10612818b11947439a97c05a800e5,0x140120d8b51c46439a97c05a801a5,0xc0a1058b394c4439a97c05c820a5]),
(0x801f1c0318263101f061c60a07f0c0,[0x41239e043469,0x83615095b80f,0x224006433d2a,0x1c90a00a24043,0x7698ab531f0,0x64121e04b02e,0x16f2b1a719804,0x41721aa49803,0x1287006453050,0x1c80814924043,0x640a5e04304e,0x642b1c97a00b,0x417006453d2d,0x185580643a5f0,0x91a0ac74082,0x14070a080992d,0xd33e0711561,0xa81b1c95c087,0x1281380a24023,0x66be0713161,0x1027040a19924,0x12e0806451502],[0x188c7c0e56b90a5840312485c0343,0x41ee6b16a4a0e62840418886803c1,0x41ea4a0475b88d6040530c690048d,0x41ee6b16a4a06201cc520486404a5,0x88c7c1056b86a5840649c19c050d,0x41ee6b16a20cc71250101487409c4,0x41e33896a238cd625010148742154,0x8ac7b8c43c10b684091a815c22c1,0x41e83156a4b8ed604041888682341,0x41ee6b0475a8894040530c690240d,0x148e83d07534cc58c410241b0248c,0x41e81016a4b86d61cc52048643405,0x5cd62e0f5250731483100118400f,0x358e83d6a20ce6125010148704027,0x358e83d6a20cc7125010148784047,0x35833096a238f07a5010148705007,0x8ae42cca6b12f80c8101c5dc8984,0x8ac7c0ca6b92858c8101c5dca114,0x1d8a4a1cb818a4189a103c230a484]),
(0x901782012c0c9158416408b8982de0,[0x14b33e0328128,0x4170c8c53ce0,0x2260c8e7a8e0,0x4c3906103dcd],[0x41ee6a50720c455b1410181804207]),
(0x80f11c0301a7810c62260060a315a9,[0x90429624b40e,0x1e831c4b01185,0x8c31c4f40169,0x12e39504028c1,0x38358b0bc4a,0x817140d4bd47,0x101724102b147,0x14e2a5a124008,0x10f3118b008e5],[0x358e83cc54246452c4038479800ba,0x41ee6b0c552c644244038479801aa,0x41ee6b16a4a0e629062080864029a,0x358e83d6a290e64a062080864038a,0x41ee6b0c552c644244038479020aa,0x41ee6b16a4a0e62906208086c228a]),
(0x8307106318263109c1f8060a07cf00,[0x4e2254101468,0x227290468065,0x1c20a92468065,0xe0598ad629f0,0xd514c713e01,0x8224cc13c61,0x1c21840a4b488,0x4e504051a5a4,0x834b9800c102,0x6e111aa4c028,0x1a0794c70a962,0xad500223bdd0,0x4e4848302905,0x128189800bc8e,0x22538c36a085,0xc0831a71bd64,0xa87b5225b827,0x64538c00a202,0x10518ad22ce3],[0x41ee6b16a4a0e628404188870022d,0x41ee6b16a4a0e6290610088740247,0x41ee6b16a4a0e628404188878024d,0x1a0443dae5156760403124650094c,0x148713d6e80d265040d4302202511,0x358e83d07314831040a5a46b02581,0x41e92296e6b0c8384031142d03083,0x41ee6b16a4a0e6284041888843481,0x41ee6b16a4a0e628c410108905083,0x282c325703b9e869483100640a20c]),
(0x8619218220ecc2064808343e060cde,[0x1c61940a59c89,0xa95186462dc0,0x832a40b720ca,0x64524ae7acc0,0xa61b80a59c89,0xa672a071b009,0x140299243b86c,0x553987240c9,0x1c322d49694c0,0x22820ed5bc0c],[0x88e83c66525076840562c160041d,0x250a83c663888102dc56b06840435,0x41ee6b0694040b51cc22906e00515,0x14ce21d485be03104096348180531,0x3e0563481700684a96231c7882415,0x8ae5b0c36be01028e44241882505,0x88e6b066525075840583c6842511]),
(0x900f82012a0ca15440e40878181fc0,[0x109510b07acc0,0x23411a279c0a,0x20f2a50a590c0,0x14b2a51079006],[0x3e0d5396c424c51904101c0d442a8]),
(0xb0610e008f103f861e003031e78cc0,[0x835c1e250029,0xc54298d03ce9,0xe83340c4b8aa,0x1e95196468065,0x14933ced238a3,0x1a831c0c4b8aa,0x1a831c0963945,0xa053d061b1a4],[0x41ee6b16a49cc520c4102088083c0]),
(0xb30100e0e0d18f09b186060a06701e,[0x4133e0b428e0,0x412a8eb4be00,0x2281d4b33ca0,0x1620c1e7500c5,0x834b40c53905,0x1a448c0c2b90a,0x170114c753820],[0x41ee6b16a4a0e628c4101087c0313]),
(0x80c71c0305260d307c0071828c50f8,[0x1090b98034047,0xe60b9e043449,0x1125e74186c,0x12e3200a0c0e2,0x223a5e043066,0x1ca321a44c007,0x16f60c8513401,0x1c74180a0b522,0x1c63a00a11121,0x41025e371d86,0x41381287b1c3,0x22499803bd0e,0x18b1be0509002,0xe64380a13521,0x10970022830ea,0x1c6481470b502,0x14e41a043b409,0x363e0b0b4a2,0x1200a06c74046,0x221b0e04a1eb,0x1c63a82869120,0x1a0510e683dc5,0x6f5802229d8d,0x200511282b1cd],[0x8ac7b8c43c1235a14103415c02f0,0x1c4383d286a9c4618a102c5c00354,0x41e83156a7248369c410308680370,0x3dcc114c448cf05a14103415c03b0,0x18a883d6a20dc969c4103086803d0,0x41ee6b0455a92821cc100c79c04a3,0x41ee6b16a4a0a41880730486c04a9,0x144383d07535c43316102417404c3,0x41e3289077114d331610241740523,0x250a83d87315cb20c410346902423,0x358e83c0a21509185663888642429,0x3e0c11165499ae19d0102819c2443,0x41ea4a18772cc520c410346902483,0x41ee6b00a42485185663888642489,0x88c7c1656b92619d0102819c2503,0x41ee6b16a4a0e62906208088c3421,0x3e0c01165499ae19d011281a43441,0x216600c8a715ac4be0111c5e05061,0x6642c8a6b1c54be0111c5e08981,0x358e83d6a399282906208088ca481,0x8c7c1656b92619d011281a4a501]),
(0x83c1101a05260d3048f801828c50f8,[0xce0a14049047,0xe1488ce02903,0xc3380226a54f,0x1007248b130c1,0x1c0518416a0e4,0x41439803c126,0xcc0216f0a482,0x1050c850b1a2,0x1805be0540c89],[0x358e83d072994b1012320468c20a9,0x358e83c0a31d09184442ac8642229,0x41e93a96e6b0c520c410202cc3160,0x41ee6b16a4a0e6290610088883520]),
(0xb0190380e3050fc00f84330e000cde,[0x833314d03ca7,0xa6234ec53860,0x1e84ac8a0b402,0x14468d0f2a406,0x64534e6430af,0x1a41a986400af,0x109781611c044,0x1280be0b22843,0x16803e025242d,0x836a808325e5,0x1090284b23e03,0x415c1e971d00,0x103b9222ac26,0xc5691cc51c03,0x22041e872567,0x835352f33105,0xa3234ec404ca,0x64029e833525,0xc53806472990,0x414c1eb03907,0x652190a3c1ac,0x837b52a0150c,0x12d7a06a0c08b],[0x41ee6b16a4a0e520c410188945803,0x314381d22221e102cc56b85545805,0x41ee6b16a4a0e520c4101889c5c00,0x41e7730c442da3104092a858c5c01,0x352e31d6a7a18520c41040894814c,0x41ee6b16a4a0e3118a10108a08234,0x41ee6b16a4a0e6290610088a48314,0x40c76b12a5a1c520c4103c5609230]),
(0x80c71c0205260d30688031828c50f8,[0x1c81180b49027,0x1c6425623802a,0x2232d28031cf,0x2249d8043c66],[]),
(0xb0600e004f103f063e103001e78cc0,[0x20f589440806e,0x83141eb4a820,0xcd615077a920,0xe83340a4b8ac],[]),
(0x83c1101b05241d304c7801828c50f8,[0xe1489c61a900,0x417292700cd0,0x473040a40dc9,0xa022d5078dac,0x223254700dc8,0x14833822240ed,0xe60b80a4b448,0x1c651c8d12001,0x1034b0e27802b,0x2d71a043ad48,0x2231d8970d0a,0x2d710e68214b,0x4171d8930d0a,0x20060c850a962],[0x41ee6b0c520d091040a59c7a405a1,0x41ee6b0c520d281040a59c7a005c1,0x41e93a96e634a6101032042ac20a9,0x41ea4a187314831040e5b468c2581,0x358e83d073156a20c410246c425c0,0x148753d6e1c10d488c103021434c0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_39 : OK 16 L17.flatten (d16_0_39.map (fun x => x.1)) := bat_ok (by decide) d16_0_39 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_40 : List (ℕ × List ℕ × List ℕ) := [
(0x930380811308b526702105c5514085,[0x6a79cc404028,0x4133dc922980,0x413298903dc4],[0x260f29dc8185a46004a5981904321]),
(0x9980901f0c003101a07300c79e0cde,[0x12a0890d800ee,0x1af4b0c542c07,0x41439a9540e0,0x18b03cc339488,0x1ae0890a480f0,0x1075040e5a44d,0x2272928034f0],[0xd8f809ca590cd404053a40741151,0x114e699694040c38c4583c0c01911]),
(0x9818811fc00300118262f1f5efc000,[0x1cd208c12c060,0x83698a20382b,0x832b9a279820,0x41214ce6c060,0x22339a401470,0x1ec58148224e3],[0xf07acaa321cd60c241242041215,0x88e6a0c93958b5040383c0b81a11]),
(0x81e1380203cf0f981860c0c1863fc0,[0x4163e0440067,0x1074a9c6080a2,0x1283a8c5101c1,0xe84944133d4e,0x12a438412c0e6,0x1093a8ce100a1,0x1493b84034105,0x18f0806443447,0x4160d07225f0,0x4c7848344007,0xc5439e04b4ea,0x1074a8c5101c1,0xce4940b43547,0xe8540ae0b522,0x1274298134045],[0x192c52e0311dc523d010346404074,0x1dcd641e522d4940c4101812040f0,0x258b7360313d0101cc52288805070]),
(0x8c6048678004f041a184cc07818cde,[0x18e19a0438125,0xa6624e40386a,0x1272900e640c3,0x83624e5038d0,0x832a4ec040ce,0x643b1c5024d0],[0x96c434ee829e51988102426820d4]),
(0x8c6048678004f041a194083e060cde,[0x18e49a0428067,0x1e24056d71d40,0xa6231c901c6a,0x1a258407541e8],[]),
(0x8cc048c78003e043a3098870039df8,[0x627adc86802a,0x625b501541e0,0x620be08681cb,0x42a50e61cd0,0x620be0e5810a],[]),
(0x9860841ccc01318649883c07818cde,[0x8a29d23041e6,0xcf214093ac6a,0x1e5398830254c,0x1e430c074b945,0x833bd45724c0,0x18b680222b906,0x12751a042806f,0x415b5c84c180,0x14438caf024d0,0x16c0b5c230105,0xe920cc5829ee,0xa623c074b06a],[0x9d0794685192758404634268011d,0xf078c265112d2a1c25b02280315,0xf078c26511255b9026342044115,0xd8f810cd4152e104075a80744311]),
(0x9e0081c33e031c0380ef8f80001df8,[0xc5432045b4e0,0x4f08d4e40127,0x2378949401c7,0xc56100d3c168,0x85618e80416d],[]),
(0x83c1106204e471304b98003261cc1e,[0x67490ce2a900,0xce2214703469,0x1c61a1475b489,0x8372927014d0,0x1141ec52cad,0x8371d8951506,0x1063b9ed22c09,0x1487188969c6b,0x1607b58144046,0x83439803c126,0x120411e7194cc,0x8732540195c8,0x10033c896b0eb,0xc2c1e222c23,0xc03a1c97ac8d,0x128219803bc6e,0xeb6bdc612501,0x41041eb531a5,0x41041ec6acaa,0xc849d601b5ee,0x1ac82ca80bd22],[0x41ee6b16a4a0e6290620808980155,0x250a3b1cb136067840520c230022d,0x41e81016a398a40a5c36b08640265,0x41ee6b16a4a08310407314884088d,0x41ee6b16a104e60250520c88c2225,0x3e0c01165089cd524c33a01a42245,0x41ee6b16a424e61040520c8882521,0x148753d6e1c1a86040911821430c1,0x41ee6b16a4a0e628c410108ac888c,0x24a86360451dcb78c410182e8a08c]),
(0x83c07006181e00038ce18070ec61f8,[0x1092b98b0288f,0x620a9a7700d0,0x18e4ac0a2c104,0x623bd41038cd],[]),
(0x8cc044c78003e003a3098870039df8,[0x1cc21e0540126,0xe6625050388a,0xa449e0c3200e,0xa43a12c040ce,0x128315c0640e4],[0xd8f6c1c25a8c4394204a007420a9]),
(0x878061c7300ce003e00070771c1df8,[0x1a34082b7c0e0,0xa6231ca58130,0x411bd6871da0,0x1ab122003b061,0x4158d0783c0d],[]),
(0xb18130000cd8c29801f0c031e7b300,[0xa64254b7c0e0,0x10732c0a7b8a9,0x107038cb6a54c,0x1402c10b138c1,0x1cf3a58d59103,0x1072a54b7b8cd,0x64132006b82f,0x1ed6006440827],[0x9872a49078d68519a10382cc4154,0x11872a57078408519a31382b44514]),
(0xb019300018d80e09bc1500f3e67000,[0x641154b0382f,0xaa589c408070,0x220408b39546,0x640384b6154d,0x18d7812619d04,0x1cf6b0a448c08,0x60290226adee,0x1806b8c822923,0x411954b7c087,0x640954b6b84f,0x1093b2006b8cf],[0x14568c5059187785264383184115,0x41ee6b0e15a9283148310004c5150]),
(0xbc0000f9e60780f000e07070effc00,[0x43695c124180,0x168524ef280c4,0x14b424e6201e5,0xa46056a1a1a2,0x61688850418e],[]),
(0xf80018180f00f1e07803c3c679801e,[0xcc2ac8f08062,0x120728413c1a8,0xa65b08f10061,0x1ae1012a6202b,0xc558c417c184,0x64794065c187,0x1662b083081e2,0x41601ae32965,0x1653306f13481,0xa61b2005888f,0xb0b0c57104d,0xb131cd33c25,0x83780a63c188,0x149680e80c1c2],[0x10c1021458358959dc313c8480554,0x41ee69ccc59483129210208c01d04,0x3e0941ccd6148b50c4103864c4330,0x19c102147835895948313c8584550,0x41ee6b16522923120e10188d45444,0x392d5190521e0f584031305cc5450,0x3e0a4a0ec59483139a10188b45504,0x3e0c5a0ee6948a48c410188a85510,0x3d706250520c47329c10342a05c04,0x3d706250520c4a71cc10342745c10,0x60f7358b52507314831008dc7c00,0x3a01014831250732d4d63c13c8033]),
(0x8079820060de32a60667330e00001e,[0xec689c6800a1,0xa6130ed7b820,0x644bce051968,0x643b92b2a806,0x1601a928241ee],[]),
(0xe060660380ec0006218f0031e7bfc0,[0xe832d2c6c0a0,0xa6425ae63ce0,0x1073256c740a0,0x41541e46006b,0x1ac580e8118a1],[]),
(0x8781a0000cc33e618180f0f6183300,[0x18b32a0d4b8a0,0x22411607c0e3,0xa65316d7c120,0x2243d60198e4,0x1602c14d0b8c2],[]),
(0x8079820180c63ca7b194c30e000cc0,[0xef1912230025,0x107489c480061,0x122220e10406f,0xa63b96d23003,0x14b781850b4c2],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_40 : OK 16 L17.flatten (d16_0_40.map (fun x => x.1)) := bat_ok (by decide) d16_0_40 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_41 : List (ℕ × List ℕ × List ℕ) := [
(0x801f808198078ca9b07130c3867000,[0xd5920c2b943,0x14c7816333488,0x647158d0ac02,0x4f00527220c3,0x12730a000950f,0x642b96d0b002,0x120120ae34027,0x128119c03c02f,0x20f518074256c,0x412b8e922003,0x16a7818433467,0xc5408d33968,0xb5408d39586,0x667a16a0b0e2,0x14162d0f19cc4,0x1f031d8a43569,0x1f03216a4b587],[0x60f7358b52507314831008a8400f,0x31493148341d6e135e104029c4027,0x2f23207335c258d255201644225,0x1c6140e522d0a785a34b07a44245,0x1cf11e052216a305a34b07a44285,0x39e0591431342c825073148b04425,0x41ee6b16a4a0e6290620808b84445,0x39f05a883105ac025073148b04825,0x41e56ad8a49d06710620808b84885,0x188e2a90f8256768c4103085c4d20]),
(0xb0612200631832263074330e000cde,[0xea59a042806e,0x64328eb040af,0xa0329ac5bdc4,0xd7b02233905,0x7736012a446,0xc6bc282a446],[]),
(0xb0192080781e02880c65303266701e,[0x8a40c0c4b9eb,0x1897a08338146,0x10a2258f0186b,0xc7b422238c3,0xa4246482de6,0x20c30022438ea,0x64525cb4140f,0x834280b7b92c,0x4169dc07c0a6],[0x1cf1a0478156a305a44b07a04885,0x418b7b9456984740c810244fc48c4,0x41ee6b16a4a0e6290620808b04a05,0x60f7358b52507314831008b4580c]),
(0xb019208060de02880c65360a06701e,[0x227a0e604189,0x10d601e219824,0x8a40c0c5b9e9,0x223bca0625a6,0x1e04312309142],[0x1cf1a04d81489604eb5187984885,0x19cf520ed83169184052088544aa0]),
(0xb061026180c60ca1b61700c980331e,[0xc9120e50382f,0x107305c9140af,0xe849a022802e,0x1e7309a00aca9,0x417a16a4c006,0xc543dcc4b402,0x605918d83947,0xc9094e07b848],[0x9871ad0a335c54920103c2cc0057,0x1d824286b335c1012054bc2cc0075,0x15403202922dcc38a0d1bc3180155,0x254c315ed41c8b704031402e80453,0x31497b4c541c831040b7402e81071]),
(0xe18018620cf0c1e001e33331e7b300,[0x41641e6200a3,0x14e4b568200e3,0x1820c1e6180a4,0x14973568180e4,0x1ca6a4e81ac04,0x181808c51bc04,0x1497356720d00,0x1075bd4e33405,0xc57ac4c44007,0x2c141e520cc0,0x12a038e81b564,0xa602c4c3be08,0x4c004c51c1e4,0x10703d4e32da5,0x1074adae33d45,0xc50be0c3ac48,0xc563e0258027,0xc55be0c40407,0x190100a622c23,0x10772daa78125,0x1cd480e823d43,0x1077adae32405],[0x41ed62d0731483139210288e05007,0x41ee6b16522923104083988f05041,0x41ee6b1673292520c410208f45043,0x41ed62d43125010388731487c5045,0x41ee6b16312928384062908f85051,0x41ee6b16941cc520c410289086c00,0x2d2f5410101487331a31387786c04,0x41ee6b1673148a48c4102090c6c10,0x356c839e10292520c4732090c6c40,0x41ee6b16522923104083989107041,0x356c839e838c4a484052188f08510,0x314b835e7304094388311487c8514,0x356c839e62a0ea484031108f88550,0x310b835e100c45239273288e08704,0x356c839e10148a48c473208f48710,0x356c839e838c4a484052189108d10]),
(0xb0190099980780a83191c03261cc1e,[0xac6b96218024,0x1e621d8802869,0x1061bc0c4a887,0x1873216f1a924,0x1047a583038c7,0x88325833b9e0,0x88325801b9e7,0x415b6055380c,0x647a009338ec,0x6432009638ef,0xc743e0a1ac09,0x12321dc079506,0xec798645010b],[0x31c269c7032caa784044a06c4082d,0x3d4081c29310a342dc26b068c08a5,0x3dc08142d2246862d423987a04825,0x3dc08142d2206962d423987a44885,0x3d2883847615a650c8102c2c44c24,0xd2e3c1aa7acc8604052085cc580c]),
(0x8319138300e5c10647980038660cde,[0x1c62a92480067,0xa67290438070,0xa62254e41c60,0xc57292480067,0x1c62a90438070,0x20141eb53587,0xf06002232965,0x8e30c0853525,0x418016c53ced,0x1c428c0a4b4c8,0xc54b98024103,0xa61b98951d04,0x6e410a66a920,0xae1996951d04,0x1c62140a41c69,0x418018b53ced,0x1c55182722603,0x22580f06a98f,0x1cc3acc582121,0x833214e4b4a0,0xe8831c50a4cb,0x41582077a98d],[0x35833096a4a0a47040783c870021d,0x216e114ca190e1035897c05dc0235,0x41ee6b16a4a0831040731489008b1,0x216600c8a088ee2b5897c05e02215,0x41ee6b16a4a0e628c410108cc2550,0x258b715b07a14310407310880320c,0x41ee6b16a4a0e520c410188e888b0,0x358e83d6a4a08730c410148aca490]),
(0xb06116000f103f061e1033c1e78cc0,[0x1a83b146700a9,0x1620c1e470069,0x415c1e44806e,0x1076b146480ae,0x1076360e2a926,0x417ad8923803,0x1075360e2a406,0x4b804834bc0e,0xed620c54a80e,0x12172d8d83ce2,0xe62507141a1,0x1c08242243167,0x76a9282c1c6,0x4158d2e2320f,0x17ad8223923,0xe8695c93418a],[0x41ee6b16a4a0e628c410108c40853,0x41ee6b16a4948838c410188d82813,0x41ee6b16a49cc520c410208e02903,0x292443cce28c4b384106344185811,0x20e663d2e50c41014905b44505901,0x31495c1af70403118a83908c480c5,0x31495c1af70403120e52188d881c4,0x3dc5329092418102ce31344188644,0x31495c1af70403114873208e0a1c0,0x3dca4a1873416520403134450a640]),
(0xbc0100e078018c29b191c03266701e,[0x3236097150c,0xc7789000c14b,0x16a789803b8c1,0x1884b4cf22803,0x111dcb828a6,0x223ae053380a,0x14b119c07b027,0x1686254669de3,0xec6a16f49943,0x2232a005b8ef,0x1ac400645392f,0x4b3840a2b8cf,0x834b60563808,0x14b780226b8ec,0x1588c7741e5,0x1a0430835392f,0x149599ac0a1e7,0x203896a2b9f0,0xe6780224c168,0x1e0530e86a4cb,0x6403605425cc,0x83481ac83905,0x1407ac41638cd,0xb7a8416b8cc,0xb0a8ae7b447,0xcd3a9280b1eb,0x14b0bdc03b046,0xe613e005202b,0xf519a812587,0xf329281358b,0xf3292c0b502,0x646a5c54400c],[0x14f09c688156e309a44b079002a5,0x6c0a4aa69dc440a065bc68c02c5,0x41ee6b16a4a0e6290610088bc02e4,0x3d408156e09c68309a44b07900a25,0x306069dc40a4aa40a065bc68c0c25,0x39f04a0e66b16a290610088bc0e24,0x14d05b50e79127604031288ac1550,0x41ee6b16a4a0e6284041888d03601,0x2f1a4aa81dc2411866ac16440a5,0x1c60b4693954860a045bc7a440c5,0x39e04a0e61a82c2ac826c08b04125,0x41ee20c4152cc7035894148b84145,0x256f20cc5641071040a7342bc4151,0x41e17358b52507314831008d441e0,0x1cf09c688156a309a44b07984285,0x418b191ee698e24a8a10204fc42c4,0x256f315ca64107204031342e84550,0x3dc08156a09c68309a44b07984825,0x3d2883864389a65840c2a82c44921,0x3c2081dc21a4aa411866ac1644a05,0x19c0395480b46960a045bc7a44c05,0x2d90698e2191ee4a8a10204fc4c24,0x41ee6b16a4a0e628c410108fc4d20,0x1ee1a82c4a0e62ac826c08b05205,0x212f389a6838645840c2a82c45281,0x39f04a0e66b16a28c410108fc52c0,0x39f052cc720c41035894148b85405,0x3d696410720cc51040a7342bc5411,0x3d6964107315ca204031342e85450,0x41ee6b16a4a0e628c410109045540,0x5f0525077358b314831008d45e00,0x39f04a0e66b16a284041888d08161]),
(0x8531230221eb820c60007870039df8,[0xc72ad2e04088,0x8a494e67a1c0,0xc74b8a402d50,0x12b3960e234ca,0x12b71da530090,0xa73390b4808a,0x1c72a5660408a,0xca495872200e],[]),
(0xb019118063050fc00f84330e000cde,[0x64334ec53ca0,0xed619e470065,0xa62314d3b860,0xc5234ec53860,0x225c1e971d00,0x836a9e82a406,0x83029e833525,0xea28083824ce,0x642b4ec53cc8,0xa235282ac66,0x6023528329ec,0x20f4244119d64],[0x41ee290614240d62d423987b80155,0x20606c04e48584314ef52c3400855,0x11498350c72de1014c311c2e88074,0x3e025b4ce515282306101c4f48154]),
(0xb301118063013f062e043038603fc0,[0x645c1e101c4a,0x4122cf00386f,0xa64b14d3b900,0x85256333c8d,0x225c1e371c80,0xa03392d83147,0x835be0101c48,0x83781613c049,0xeb2054f83862,0x1282a98d200c3],[0x41ee2906152c0d625023987c00155,0x3dc11956020950619074b43c88055,0x39af42d2c341431148101c4b0814c])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_41 : OK 16 L17.flatten (d16_0_41.map (fun x => x.1)) := bat_ok (by decide) d16_0_41 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_42 : List (ℕ × List ℕ × List ℕ) := [
(0xb301106078014f302381303266701e,[0xe65bd4812401,0x834b14d03905,0x225c1e7014ce,0x1286a9e619c04,0x111567741ec,0x223aca0339f0,0x32392c515b0,0xe6781624c028,0xd521c35b086,0x646a5c04154c,0x1091b4e663d44,0x16609da8829e2,0x14802566234e3,0xcf02d2809da2,0x169434e663d43,0x836812c7150a,0x16603d4811da1,0x1114c7741ec,0x86a9e621d69,0x160328506b8e8,0xc05bd48125a7,0x109029e61b4e4,0xa434e622d23,0x16931da8829e1,0x128034e6229ec],[0x41ee6b16a4a0e6290620808c80155,0x3c47439b0614c352c8102476806c4,0x31453c12f599a8708241808c83405,0x3a0a33d8268d053840b2247685121,0x29223bc8e42cc32841063441c5901,0x41e96386d315071040b2285805c01,0x31474c1af5a0c52040313852c5c80,0x39a2440cf19d854ac810285808344,0x41e43316a6952838c4103852c8360,0x3dc53290920ceb1418103441c8644]),
(0xb0191c001b014f302381363a60401e,[0x10a6a56e24003,0x63bd445b462,0x1867806d12081,0xc53be0220403,0x836a5e04158a,0x11157061dcf,0x415c1e7714c0,0x12b838c80b542,0x1090298473470,0x10a481a471870,0x223aca0839e6,0x1404188359db0,0x1a440c0c33d2a],[0x41cd1158a78d09204063ac63814a1,0x314e599277a1b008c4520059c16a0,0x10204416f124aa70ced6187c85025,0x41ee6b16a4a0e6290620808ec80a5]),
(0xb0c11c001b007f062a0130f3e1cc00,[0x832be0202c27,0x2222cb07b860,0x418156473c60,0xab091c278203,0x1651046463e0e,0x12802986734f0,0x22795630408c,0x645be023142a,0x22591d079403],[0x41ee6b16a4a0e6290620808e404a5,0x18a2241cf3a9036840c5a44b85421,0x18601412f228a1430ed72c07c8485]),
(0xf800198023c331c1d800c4c601bfc0,[0x1020c1e44806a,0x14b6a4c50c1c2,0x41441e450069,0x1c66940a61d2b,0x16d481c60b0a2,0x1101006451c29,0x16a6a4a6081c2,0x16a4b5c6080a2,0xa603a0a624ed,0x12a8002233505,0xc5724ea6c00b,0x28808834bc0a],[0x41ee6b16a4a027314831009001503,0x20eb340a47a54100c4c7345d07401]),
(0x8cc1440581e3808c23098870039df8,[0x620b1aa40170,0x430a90c7816d,0x16208d4d601e8,0x620ae0c6810a,0xa472507800cd,0x10a5bd8130c47],[]),
(0x8cc1440581e3808c23180073039df8,[0x6262e010350a,0x43535817c160,0x620ae085018d,0x1606214330447,0x43604105b50a,0x1c0325882c0e4],[]),
(0xb18138003c00ee180163b271638120,[0x16c6a1c348147,0x1aa42d891b8e0,0x641040663e0e,0x4123dcc30c05,0x53992b7c104,0x22241e670ca0,0x1aa4ad8870ce0],[0x41ee6b14941cc4184022ac8e40a85,0x2d40831a311487320297b83485805]),
(0xb18138003300be0e0462f3c47800c0,[0x228192e23003,0x64788a60c007,0x640be0639440,0x14d42d89038e5,0x413118f19c10,0x3214465be08,0xa742de46806a,0x14d4a1c03958b,0x1608152a221c3,0x11192e2320f,0x18b3a5aa13901,0x1270316a13501,0x14d4ad88014ee,0x1f030dc122c45,0xee4a8416c18b],[0x41ee2906d62d42025013987d40545,0x41ee6b16a4a0e6290620809145045]),
(0xb019380033024e60046e393008701e,[0xad2316a0386f,0x18b2292d03865,0x644ad8a015a7,0x646ad8a3952f,0xa6104107b90c,0xec0186d13d21],[]),
(0xbe0106040cc0300781ef0f01e7b300,[0xc56bd0c08162,0x1a6794eb0a182,0x417b48a28126,0x2248c047c14d],[]),
(0x998180608cccc107e18c003679b300,[0x41829a428066,0x22541e6200a3,0x646c10e0a402,0xa60be0a0244b,0x602410e53522,0x1ae40064640eb,0x107039ec2256d,0xe8039ec22d23,0x1141e621543,0x202004642a9a6,0x1f00a8a61a444],[0x11a679d8a8152312d0103850c4344]),
(0xb0c12c009e007f0c00e071f3e39c00,[0x14732de568088,0x14659d09201a5,0xe64348a63d69,0x20188a4641ee,0x1093340c5b8ea,0x1093ad8d538c0,0xe652de4480a8,0xc03a98d225e5,0x8503e0250467,0xa40be0350046,0xed429805bd26,0x16f298ea0b482,0xa47840234067,0xc752de44b4a8,0xc7535097b160,0x12d5a0c773140,0x230088563e0e,0x14b33d2d2b8e4,0x23008a4641ee],[0x31474c1e608168188a46b85605221,0x21cc6c1eb314835244101c3385860]),
(0xb0310701861c0e418c0e0f808190e6,[0x162504107a124,0x832bcec525ab,0x14b13e0920c20,0x22041ea72d26,0x414add07a00a,0x8e3218d080e2,0x1a72b10603883,0x1ea5a4a30b002,0x8e019a70a182,0x642b16a3bc0d,0x224c1eb0214e,0x1c0341a708d02,0x1a7315c060d04,0x2252c107a124,0x64795ac51c0b],[0x38e4618ad524485be0100c8740658,0x41ee6b16a4a0e6290620809180a29,0x10664c14c6bc413a0055b88281489,0x24015bd042c067119cd5304e85089,0x41e05912110dac2a8c74388205409]),
(0xb0c10461981c0e418388cec201c0de,[0x642b8ed02190,0x18d214c773c60,0x1a7218ac43c60,0x162504103212f,0x8d19dc530188,0x12a03e0260565,0x1a41b106700e5,0xc53b0647a5aa,0x418014943d6e,0x643b10d2b8c0],[]),
(0xb0190581831c0e418e0b0bc8060cde,[0x1a62b1043806e,0x2282ce903d48,0xc56b1043806e,0x490c1ea3816e,0xa66360e220e3,0x414c00b72147,0x12a79d6264020,0x107741a6100a1],[0x41ee6b16a4a0e520c410189208270]),
(0xb06138001f023e261068fcc6018cc0,[0xe62ade45006d,0xa659d2a201a3,0x8379c4834005,0xc53ade46806a,0x14d599c93b005,0xc55b48353ce9,0xc569d2b78d40,0x830be0829c46,0xcd5140c5bd27,0x224418e1a404,0x220212e7c184,0xc75940d23d43,0x531d8d1a9e4,0x6403e022a026,0x220418e1a124,0xc7594646bc0a,0x16629d2a181a4,0x220212e23203,0xc53bd4d1b164],[0x41ee2906d6080b525013988080515,0x3cc74359052d2101483138414a640]),
(0x9861980023c331c1d800c4c601bfc0,[0x22441e44806a,0x2020a1aa18124,0x41221601a5f0,0xce6940c51d69,0x16d480a6131c1,0x228248352d0d,0x480c1e450069,0xce2b4e05b149,0xc5039ec4acea,0x30409491b404,0x41821a91ad44],[0x41ee6b16a4a0273148310091c1503]),
(0xb0c10419981c524c00683e308c50f8,[0x16a7906534120,0x1491be0b010ac,0xab241ea00d28,0x1258106b73d40,0x413b10d1b8c0,0x63b54f11188,0xa9590707b940,0x16a78c893c0a0,0x64824aa73d60,0xa9510707b960,0x642c1eb72909],[0x41ee291281054b38c0d6187c40255,0xc06691071054c4c1e55b87c00455,0x31a242465329c723e0102c2686114,0x3dc1194c8380824ad506343b88215,0x3dc1194c8480823ad506343cc8305,0x41c53a483081061358f52c3b08605,0x35c82bd6a34069608e10104ac8644,0x41ee408a622d8d1a54101c2808b04])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_42 : OK 16 L17.flatten (d16_0_42.map (fun x => x.1)) := bat_ok (by decide) d16_0_42 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_43 : List (ℕ × List ℕ × List ℕ) := [
(0xb0310701861c16430c0e0f802315a9,[0x16a0be0328920,0x12a784430416c,0x4150d89839eb,0x1a622187138a0,0x698044a03d6e,0x123584500394f,0xc7401a58308e,0x411add07812a,0x695844f03950,0x221c1e972968,0x224a9d07806b,0xf2b16a6a424,0xa403107799aa],[0x4c823dcc4c06b381a22a81c0022e,0x15606a823231274184f8388e4032a,0x144a2418d73c67581260a01c0052a,0x4072190a5b9a3624507942e44486,0x52b43dc664064501a229c1cc500e,0x2060835211308629dea5b83405086,0x18a02402c5bcea40c4e6a44c0510a,0x358042861124ce59c907942046106,0x14017ac821a8e93220c6b83c87006,0x2d45830c87b422190e04b83b07102,0x4032c18e6bcea3104942c0708226,0x41c032c61129e74948d6201308322,0x250a2c18d73c4158cc701006c860a,0x186012cec6a88f285c944007c8622]),
(0xb18118183c10f219f803c3c186001e,[0x2a488e8801ae,0xc55c1e408062,0x1aa4a1c23802c,0xe84b40c13d41,0xa613e0b39028,0x413a4c55410d,0x228012a2a1c6],[]),
(0xb007046180cd42700388c8f207fc00,[0x41234ac43c60,0x641310d2b820,0x64609cd2a001,0x105181d011c81,0x11354f23168,0x1a5611e270403,0x10c215a173c43,0x93a9c53320f,0xa7ad270c0c2,0x1e052d814b446,0x107212722cc3,0x61111456c188],[0x41ee29128104e30358b5187bc0255,0x8a983566531c87840321c2bc801d]),
(0xb30110e060d18f09b186060a06701e,[0x645392d830a0,0x225c1e6500e5,0x1a44a9832b900,0x20b11d4503826,0x4181d4b03ca6,0x1620c1e7500c5,0x4132d003a9f0,0x645360e480a8,0x14321509805ae,0x644b40c2b90a],[0x41ee6b14941cc520c4102c0d0a610]),
(0xb0190581830d02418e0b0bc8018cde,[0x20d439622a426,0x83334ec43ca0,0xc52310d03867,0xa5be0921c43,0xed619e428c0e,0x16c53c2223523,0x415a5105380f,0x1497802b3c04c,0x12a781623c02c,0xec200a65386f,0x241b54f2ad88,0xa6234ec43860,0x415be094394d],[0x314782da8499e100c45238588540c,0x41ee6b16a4a0e3104062909245801,0x28e26aca3225c10218683c4bc5805,0x2d4564106391a100c497b83e07801]),
(0x98618060e0cb00479983c7c6018cc0,[0xed71186800a3,0x1020c1ea18124,0x22821a450069,0x414354922e03,0x410216f22543,0xa63b9ec1ac04,0x226c1691a804,0x41424907b46a,0x832b4ee140c1,0xa66b88359c0c],[0x28297ad0d63a0311cc52005f8b00c]),
(0xb06126004f0c3286406f0031e78cc0,[0x1262ade440067,0xc54ade343487,0x647a44a34005,0xe8599cd2b009,0x2203dcc229a3,0xc54ad8723503,0xc56a1e05a587,0x644be0a28406,0x2253dcc1b404,0xa9598643bc08,0x1129ac23dd0,0x123290eb540cf,0xa64ade440067,0x830244a33e0b,0x20f2296913861],[0x41ea3148938c4c704085b452c041d,0x1dcc6c1eb514831250101833c5830]),
(0x98601864cc30318048083c07818cde,[0xc521d2a63460,0x8332cec038a9,0x8331d2a640a0],[]),
(0x998180608cc40d07a1fc030679b300,[0x500a92428066,0x41541e6200a3,0x418292430065,0x12d71188800e3,0x1074b9ec22c03,0x1af02ca63b148,0xc57a98b13401,0x830410e525a2,0x12d3b82364088,0x1a03b8646410b],[]),
(0xb301138063013f062e003038603fc0,[0xeb809440806e,0xa64b14d03907,0x4122cf07b860,0xc56b14971d00,0xea800a61a5c4,0x8312cf07a820,0x6479d624c02a],[]),
(0xb019138003d50f21879803cf800cc0,[0xc52298d03867,0x225c1e850127,0x4b0c1e93810a,0x146394038348e,0xc5234ea0386c,0x12b120f00382f,0xa31c64708b0],[]),
(0xb0891c0018d06f01bc0181b2ec5020,[0xc33a9e268029,0x1093298d838e0,0x70028a14ac4e,0x1a73314900d0f,0x222be0419960],[]),
(0xb0391c001b118f303181363a60401e,[0x646b14878125,0x836a5ec500a8,0x413ac107b8c5,0x1a41a5e550188,0x646a5e551d88,0x12d220ac53860,0xe603e0218564,0x83625ed428a0,0x162384107b8c5,0x1a9431430148e,0x83541a931507,0x1a41b1492810f,0x8d1b14878125,0x836a1e051989],[0x39a45c0ef4a18628403128330405c]),
(0x8f0180c019e01cf00ce671f3ec6000,[0x620c1e7280c4,0x14b7358540089,0x430c08530187,0xa4531ae0c162,0x43804ac30087,0x86a56a3bdc6,0x43004c7241e5,0x1cb6a8a44b008,0x62304907b0a7,0x501848533587,0x201190e663445,0x185238625c02a,0x16e028a443589],[0x3dd05a92839862080a46344549019,0x298b4242079c62340a46b85909089,0x41ee6b14941cc520c4102c944a818,0x41ee6b0e65a8a4188204a0948a881,0x29c983c83620c53b44102c2e0a888,0x408f7358b525073144100c94cb018]),
(0x807878070c0c30478868343e060cc0,[0x8373d2011901,0x14b301891c0a4,0xc51a9e049c8b,0x227a0ed74003,0x645990053d25,0xa64ac0c23543,0x76be022b826,0x180329a74c0ab,0xc55a9a049d84,0xa64a80c21d63,0xcb5140c23523,0x41439b019c0f],[0x8ae791903b5634840652015c011d,0x35823a86e23e084840b298868021d,0x358f829c3208e84840b298868041d,0x18907958e6ad43104074a085c060d]),
(0x98618060e0cb01c1d800c4c601bfc0,[0x41235100246b,0x641416d43820,0x224012f1ad44,0x221c1680248d,0x480c1e918144,0x412416d42460,0x646ae027002c,0x224a16050df0],[0x3dd06a90b4b0e5204031186e41503]),
(0xb0612e000f043e86407f0001e78cc0,[0xa65a5a8230e3,0x60490a613d61,0xe83352b038ac,0xcb2a5a8200e3,0xb3a4a68110e,0x2050883641ee,0x22229300386f,0xa63ad88181a9,0x34904133e05,0xa6580ed1b104,0x641400952c2f],[0x35847a97071cc9404031143580153,0x2d40831af70c4521cc94043480155]),
(0xb039380033038e60046e393008701e,[0x16c691c518149,0x645a4aa031a7,0x14d2152c5b860,0x6d2316a024af,0x14d224ac0386b],[0x1860141e4530ee584ad42407c0a15])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_43 : OK 16 L17.flatten (d16_0_43.map (fun x => x.1)) := bat_ok (by decide) d16_0_43 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_44 : List (ℕ × List ℕ × List ℕ) := [
(0x98601867030cc0418868343998331e,[0x602320a69d2b,0xc55a5e86380a,0x10e11a002a42f,0x17890e6c0c7,0x417b9a72c008,0x12a600642c166,0x4143e0d71c05,0x83629a75c009,0x4f720e1034a6,0x10f289600b4ce,0xc5038414a1ea,0xc8715e102c49,0x18a5806429d26,0x107139a12c1e6,0x83532075b409,0x1f03b5c21a024,0x54996c43d4e,0xc5439600a9e2,0xa6439690a80f,0x41439b079c05,0xa67b96802422,0x64601493c16d,0x835018b3b530,0xc57200f4ac41],[0x8ae78d303a901011866ac15c0135,0x69604ed2a8c870a045bc7980195,0x41e530c89708e10290b6348680235,0x3dc5140e34a901011866ac15c0435,0x3123034a13a8c870a045bc7980495,0x3dc5240e96356100c4652016c0631,0x18af825c3208e10290b6348680835,0x10ae7a5903b56100c4652016c0931,0x30ea4960e219a100c4f5a09040a31,0xa438568535cc18a064bc2c02055,0x6a305a72a58870a045bc7a02115,0x41e740c853092e629a102c4fc2194,0x41a6290685040c7ad223b88b02215,0x256a6106f69c45304087402bc2251,0x1c85021415b5cc18a064bc2c04055,0x194301ca16a58870a045bc7a04415,0x20ef814c32092e629a102c4fc4494,0x14cd821441840c7ad223b88b04815,0x314b4bda419c45304087402bc4851,0x150e79990225a311d610288905484,0x92638d68535cc2920103c2c86054,0x3dc82c086625a311d61028890a184]),
(0xa331700078019c0f8ce67070ec6000,[0x430bdc538086,0x4378407240c5,0x1096918b78145,0x1aa4aca463900,0x14b4b40c23905,0x16a4918d2b900],[]),
(0xb071380036031e6004ec7a701001f8,[0x10c7984328024,0x430be08300ec,0x430bdcc400c7,0x6240410338ef],[]),
(0xb0310701861c1ac00c0e0510c315a9,[0x263a185801ae,0x6a13e0b0052c,0x16a4be0320440,0x16c53c0110ca4,0x14f58ca14b002,0x10c334e50048e],[]),
(0x9e0180602cc3c0599e08fcc001b300,[0x22441e6200a3,0x1a41ae027002c,0x41400a6225e3,0x83834ee0b002,0x22821261bca4,0x22414837ae06,0x2020a1a428066,0x645b40e0c182,0x8d58c0e14181,0xc5b9ea21d23],[0x41ee6b16a4a0273148310092c1503,0x41e83b5862ac83139210288c44407]),
(0xb0310701861c0ec00c0c4540619cf8,[0x10c695c3200e6,0xed3310500c8e,0x14312d8f81420,0x1405a4a4819e2,0x224c1eb00d4e,0x83694087acec,0x1a73218500c8e],[0x4c823dcc6c06b381492881c00855,0x41ee6b16a4a0e6290610089282807,0x2d40830e833462290297b834c5805,0x2dc7441896bcc520c410282fc7804]),
(0xb0310701861c1ac0082e0780c315a9,[0xc13b8ac401b0,0x812b54f40187,0xa4335603bd0c,0xed3218570480,0x14258c8f4b010,0x18829ccd0b880,0x18b128c41940f,0x123141ea0056e,0x161501302a06f,0x160508a4819e9],[0x144a2418d4bc675802e4181c00855,0x2d40830c93b462291e80b83505805,0x3e074b9485b4c520c410302b86805,0x2dc7441896bcc5104830282f87801]),
(0xbc000f0666001c03b3198070effc00,[0x430be055808a,0x6f0896a281c4,0x10062485341a7,0x1e11894b231c5,0x2278dcb20145,0x18d38109590ca,0x2250cce7c164,0x145790416206d,0x1e1128a45b06e,0xe6681095418b,0x1e1128a47206b,0x617896a281c4,0xc069d6a4b988,0x1ac480c72ad04],[0x19490810e3c1ac1896523c85402a3,0x29ac5c062080e62912873c1144819,0x18ee5a5b0628a40806243c8b44a81,0x314b6bce629062081287402744e01,0x120f7358b525073144100c9345e00,0x41ee398a46b16a1892102095080a3]),
(0xbc01058183043c47a8683b08063fc0,[0x500a50470067,0x22225100386f,0x22241e901c68,0x1a66140b72147,0x1a5331003adca,0xc56360e520eb,0x498040723dc3,0xa66340b72147,0x122804043bc6e,0x30488ae1a0e4,0x830a5027820a,0xa60360e59d0a],[0x41ee6b128314831040b3a887c2941,0x29af299302396740c410303208350]),
(0xb0c10461981c0ec00388c5c261cc1e,[0x1ac214c703c6e,0x4a0be0b2812c,0x1902b94220023,0xed218ac43c60,0x414c1ea0156e,0x833b10d038c5,0x1a41b106700e5,0x833b408638c5,0x4153e092b96c],[]),
(0xb007070180dc62c20c0c46330c50f8,[0x663a022801ae,0x1a7118680382c,0x1a23840333d0c,0x223b40c43cc3,0xe60218273430,0xa452580839eb,0x14f580a40b122,0x18838cc173450,0x85501307b96c,0x223310d03cea,0x5511307b96c,0xc33a1a270030,0x413b56333d0c,0xa9241eb00d4e,0x12559060839ea,0x1435be0508122,0x1e05a8a413121],[0x41e0138a33358b5112809c4d85015,0x35c023d815c107308aa1a44d45105,0x2d458090648c8d79d810383687014,0x2d458090678c8d49d810383d07104,0x2560228251310e819a33bc3148055]),
(0xb0190701831c0ec80c0d06c061c0de,[0xa63a06482dae,0x646a1e532c07,0xc541c64701b0,0x1a7218a863860,0x12b041e228548,0x1ea5802223123,0x1a72218603865,0x836b106028ef,0x204a9c25b20f,0x22541864b80b,0x323ced5b0aa,0x188199a753881,0x224814f73170,0xa63a08d8006e,0x22525805b9f0,0x1072b60e21803,0x833b54c43cc5,0x323d055356c,0x107694c30408e],[0x1d42224b032d0d70d8103c4f482a4]),
(0xb0310701861c1ac08c0c1780c315a9,[0x1843144a3bc0d,0x69141eb70540,0xed2a18603881,0x14f588a44b003,0x12358820839ea,0xed315c020588,0x1421ad8f81009,0xa4699ec3a808,0xc03b88c409b0,0xb4854f81468,0x43525805b9f0,0x2095806243941,0xad21de030588,0x14f12d8449403,0x2091adc152002,0xcf2316268d45,0x184299ea3880d,0xe86982e2c004,0x1070182e2b604,0x188691c6288ef,0x1a7321850048e,0xe0338ad80588,0x14258c8f83120,0x769828641c4,0x1414ace879603,0x8c300ad13cea,0x13058d0153802,0xa43354c43ce0,0x16c53cc51b482,0x14f02d84488a3,0x8e399306890c,0x903144a42d87,0x12058d0153a0f,0x5690287acec,0x401a9d06192f,0x16c128e679483,0xcf2912b6094d],[0x41ee6b16a120e62912100c91801aa,0x41ee2912838dac5a8410187dc03a8,0x41ee2912838dac52c410187f003b0,0x31683c1222386d029e12982440455,0x41ee29109185ac5a8470187f804aa,0x41ee6b16a4a0e62906208093005a8,0x41ea2906258128730e60b45480790,0x15606a8231312741a0473c8e40855,0x41ee6b16a4a0e6290620809380a34,0x41ee6b16a4a0e62906208093c0a54,0x2d8533d27540831050d0389140a64,0x31453c1a823c41599230388ec118a,0x41ee6b16a4a0e6290620809541588,0x41ee6b16a4a0e62906208095c2846,0x3a057adaa1b089088e04182443122,0x41ee6b16a4a0e6290620809643806,0x21811bcc43c12b129a57009645015,0x29a30b8862ad300218778893c510a,0x21811bcc43c12b129a570095c5111,0x21811bcc43c12b129a5700938540a,0x41e04306122d4969cc22b89145508,0x35807a82312ce64a2042b835c5805,0x3e074b9485b4c520c410302ac6805,0x314e82ce64944120da803c8e47102,0x35c0140a333d6a0a1243b02ac7801,0x2d45830c83b44120de903835c7804,0x813bd0c4c163308ae534548806a,0x29811bd044c167118ad03854880aa,0x3e004a8261308d1a0eb2b88ec8254,0x21811bcc43c12b129a57009548264,0xc8013d8b6c0e90a0aa7187f0844a,0x48013d8a6c0683a4ab7187f88630,0xc8013d8a6c0e90a0ab7187dc8648,0x21804bcc43c04b0a9a570c9188650,0x21811bcc43c12b129a57009308660,0x41e02b0e65a928690620b85488690])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_44 : OK 16 L17.flatten (d16_0_44.map (fun x => x.1)) := bat_ok (by decide) d16_0_44 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_45 : List (ℕ × List ℕ × List ℕ) := [
(0xbc01070183043c47a2683e0207cf00,[0x500a5042806e,0x22225107b860,0x41241e901468,0x1228040523dc3,0x418250473c65,0x201488ee1a0a4,0x29809851bdc4,0x14063ccb491a5,0xc03a14b711b0,0x1220c1e42806e,0x642dcd1b0e4,0x1405bced21583,0x2024840e1a0a4,0x1606a90678cec,0x14b3018d23ce3,0xcb501a722183,0xcb500ed1a184,0x1a73014c71568,0x18d500c77b965,0x830a5027820a,0x418240523dc3,0x1281c0223b886,0x224c00e1a0a4,0x30488c42a06e,0xd530e67b965,0x834be025802a,0x14b301ac23ce3,0xed3018a4156e,0xd3b10653965,0x18d500e62b96f,0x90bdc523043,0x648212258026,0x1f01a4226148a,0x2000a0ae19c44],[0x41ee6b16a4a0e628c410109401483,0x250569d6683d8a70c410109405403,0x41ee6b16a4a0e6290610089788344,0x41ee6b16a4a0e628c4101097c8350,0x250569d6683d8a710610089788924,0x41ee6b16a4a0e6290610089848944,0x41ee6b16a4a0e628c410109888b10,0x250569d6683d8a70c41010988a160,0x250569d6683d8a70c4101097ca920]),
(0xb06106198c1c3207980c3f31863300,[0x48384a6801ae,0x223b60e28d06,0x1a8309870b8a0,0xe833441038ac,0x8382dc250029,0x6b8114913c01,0x8b1c1ea08122,0xe81360e28026,0x4141cc572db0],[]),
(0xb007070180cc52c0088e06330c50f8,[0x1a3131077b820,0x223218758da0,0x4160cc77a00a,0x16c1354f31020,0x6452585839e0,0x6b53e09100a1,0x10c11da61b820],[]),
(0x998009e70c073101a073c006180cde,[0x644990c2ac10,0x12b1910730185,0x1c74a1e222823,0x77214f22c43,0xee0a0097904a,0x1841ad2731500,0xe8725e123043],[]),
(0xb019058183090ec00e0b07c8600cde,[0x1a7619e470065,0x1420be0b3812c,0x83334ec03ca8,0x20c3b94228406,0xeb028411be04,0xc5234ec43860,0xed291cc1bcc8],[0x41ee6b16a4a0e3104062909605801]),
(0xb0190581931c0ee0060b03c0618cde,[0x14b3be0920823,0xc51b40c43887,0x8d30c0763d05,0x187190c5781aa,0x1a61940c43887,0x22501306396f,0x1a430c0c3bca8,0x8331d8d43ca0,0x224a9c05b20f,0xa5bc4123123,0x1509306396f,0x224814f73170,0xa61a18d3b890],[0x41ee6b16a4a0473148100c9280354,0x314e5c0c5691e10250311c8a05144]),
(0xbc0104199805507c23098830819cf8,[0xa7341e900c88,0xa4325107b8e0,0x1a31316a73c20,0x225b46c03948,0x12733e0550c80,0xa9241e770cc0,0x31320e5a42a,0x16d500227a186,0x6d629c27802b,0x5241e6424ee,0x6d62dc25202f,0x410394c80da8,0xb534227a186],[0x1406808e82054c5b5e34b87bc0255,0x24017ac4653104696033b84e80315,0x20607aca7531a148a043385100345,0x1406809072054c5b5e34b87b80455,0x18a24b58e83ce3591010280844c14,0x34017ac4653104496033b84f08305]),
(0xbc01046198054071a06838c20670de,[0x22325107b8ed,0x1e7498aa0ac02,0xad611eb70143,0x263894f43530,0x4149dd03200f,0x41321306b8e0,0x1a5629c45806f,0xa02320e5246b,0xac500647b969,0x145030ef1ad24,0x223a5107b806,0x640394c834a8,0x1a52310e53c6b],[0x41ee6b16a4a0e6284041889685801,0x1ca472ccc83d0a684031244b45803,0x2d2279d486b983804043144c45c01,0x3589221cb83ca638c410282e87003,0x2d4564083388c8684097b83dc7801]),
(0xbc0107018604544f20c86e002f5409,[0xa3141e900488,0x622a5107b880,0x69141e570480,0x1c4808e61b509,0x702a50203881,0x812a56a1b1f0,0xa62d21695e7,0xa923e0350440,0x43225107b8a0,0x65241e900448,0x669c48641cb,0x822a5105186f,0x8e1213030c0d,0x180504c74b96f,0x128241a62b843,0xc03b608609ca,0x85141e942866,0x20f215235044b],[0x41ee6b16a4a0e629062080958023a,0x2d25521e76b883104cc0404d4049c,0x10665b54c83c413a12503881c148c,0x35c0791435a507604c22c04d4500e,0x41e07090151d8b28cc44b44d8510a,0x41e05096120dac2a12733881c540c,0x3dc0689215aa0719486620134812a,0x2d4c4c1a77b841314830201348318,0x41ee6b16a4a0e62906208096c8328,0x28e9431cb83c4120cc50344d88498]),
(0xb0c10439981c524c00683e300c50f8,[0x223a18d038c3,0x416b10700cce,0x10c089a7180ce,0x832add050109,0x2054906b0214e,0x2055906903948,0x223b10d038c3,0x125510707b960,0x10c689e770cc1,0x63b54f11181],[0x2d40224e1121c3818ac6bc08000d5]),
(0xbc01046180c54c71aa0e08c206701e,[0x22818a703d28,0xe9118b00382f,0x2249d45301f0,0x4133e0759520,0x121114c7541e0,0x47804064bd05,0x490be06280ea,0x127341e20142e,0xf52d216184d],[0x41c549d066b08313d4102c3688017,0x41c149d066b0a303d4222c36c8055,0x3dc01102341ccb541854b43b48115]),
(0xb0190701871c0ec80c0e06c061c0de,[0x646b0af32807,0x14b7944924003,0xed2218603865,0x832bced5b10a,0x643b40c43cc5,0x832b54f43167,0x833b56563d06,0x41525805b9f0,0x64014c75b50a,0x188398ad80c8e,0x8d38c0c2bcc8,0x14b781211c044,0x228014933d6e,0x16a0be0921443,0x209580222b948,0xa042da44bc70,0xf5a8221b124,0xed221861b805,0x224a9c05b20f,0xa61a14b6c087,0x169041e12a848,0x833b54c43cc5,0x10733600215c3,0xe6401a473070,0x642c1a75990a,0x646354f31407,0x1405bc411b124,0x32356563d06],[0x41ee29109185ac02d4239882c04a5,0x41ee6b16a4a0c70148310495c0a45,0x2d49810e8794cd604031383c47110,0x41ee6b16a4a0e6290610089988254,0x41ee6b16a4a0e628c4101099c8350]),
(0xbc01058183053047a8083b0801bfc0,[0x891be023802a,0x64141e941c20,0x640c1e959c48,0x41791ab1a009,0x12478c070c142,0x831256f82820,0xa60394c834e8],[0x41ee6b16a4a08730c41014940049c,0x41ee6b16a4a0e628c41010970061c,0x39614be0a4358311cc5200448460c]),
(0xbc01070180c45c4da2898e008ddc20,[0x4908c85541e0,0x450c1e940c80,0x85125107b820,0x642c1e270029,0xa980c8203c2e,0x411be0551120,0x12278c81540a0,0x644944f8002e,0x642a44163e0e],[0x52b7a14069c836144e3401cc5019,0x18a0811035a547135c163c4c05109,0x18a2811035a547635c103c4b85118,0x39a23a4c883cac1ad410100b86118,0x41c0310a341dea135814ac1348129]),
(0xb019078183190e61860b0fc0000cde,[0x2259d3043940,0x2023adc152500,0x41524f07b960,0x225a910780e9,0x2b1290748e0f,0x415a4f07b940,0x5009d2a70168,0x642a186381ab],[]),
(0x8f0040c78006603000e0760c039df8,[0x1645152830187,0x43439810412f,0xaa22d8930107],[]),
(0x98c014c4b830618050007870039df8,[0xe62a50a5b480,0xa43a12a040cc,0x8549dcb53006],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_45 : OK 16 L17.flatten (d16_0_45.map (fun x => x.1)) := bat_ok (by decide) d16_0_45 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_46 : List (ℕ × List ℕ × List ℕ) := [
(0xb0190581931d02e0060b03c0618cde,[0xc52218d3b860,0x16a79c4924003,0x64699e041d85,0xc51a18d3b890,0x16a4be0218027,0x10a5be09204e3,0x414a9c05b20f,0x833a1e033565,0x14d5bc4123123,0x6461da57a0ca,0x53218d3b890,0x643acc57b50a,0x83381ea2b166,0xa62218d3b803,0xa5bc2223123,0x3610c579daa,0x83334e863ca0,0x33914f43166,0x224814f8316e,0xa32218d384cb,0x22525805b9f0,0x83395ea33168,0x12b8014143c47,0x14b7812224027,0xb53e09188e4,0x1305802243947,0x1697a90714061,0x1802354f28866],[0x41ee6b16a4a0e6290610089740354,0x41ee6b16a4a0e3118a101098005c4,0x41ee6b16a4a007314831049640a15,0x10664c14c2bc4101d0d5b883c1485,0x31475c10d4bcc100c452385c44a0c,0x41ee6b16a4a0e628c4101099081d0,0x41ee6b16a4a0e628c410109948350]),
(0x9e0180383e03e07c1f03f3f0e38000,[0x620c18e281a4,0xa48184340027,0xa6241e8180e1,0x1cb6b04350029,0x16e634410246a,0x6270410599ac,0xc4814223bc68,0x3010ce4694ce],[0x3dd05a928390662b041034488900f,0x40ed62d4f72502080a41981dcb007]),
(0xb0390701831c0e418c0d0ec001cc1e,[0x8333107515a0,0x836940862cef,0x49584107b945,0xed331040146e],[]),
(0xe18038620cf0c1e000633331e7b300,[0x41641e6180a4,0x14922dae01c70,0x16d4b90a200e3,0x14e6a4833ac08,0x12a6b8e81ac04,0x1820c1e6180a4,0x14958d07835c4,0x12a5910e83403,0x1f0130a61ac24,0x41030c5241e3],[0x41ee6b16a4948838c4101898c8510,0x39ab81de94040c311431143308514,0x3dc852d3060c47304052344088530,0x39a981deb2a0866040312856c8550,0x3128839e520c4d584073289008710,0x3dc65213060c4b384052344288d10]),
(0xe30070c019e180038ce671f3ec6000,[0x620c1e7280c4,0x16a2b1ae02490,0x1cb6a9282b004,0x850358e12963,0x16c53a0548088,0x2200ca47c1a7],[]),
(0xb0290701861c0e418c0c4f80019cf8,[0x122584101b94f,0xad2310778cc0,0x1a73310500c8e,0x70721213ac40,0x1485c0a411801,0x8629d404418d,0x4958403539f0,0x16a03e0928444],[0x39a2440cb63d4438d210144dc04d4,0x41e743969534c520c410304e01494]),
(0xb0990581831c0e41860c0bc0180cde,[0x10c698e42806e,0x643354c03ca8,0x643310d01caa,0x12258407839ea,0x14b7812124043],[]),
(0xe0600e6380e40c66399f000061bfc0,[0xe84ba0430065,0x12d3a083301c5,0x4a0c1eb20183,0x12d3b8c523d03,0x41829246006b,0x1c76a06432405,0x834c1c8080e2,0x1c849cc51b404,0xe8225ae01470,0x10748cce234b0,0xe434a623ce3,0x1420058b1c1e4],[0x18ed62d0f514898040313859c2113,0x358b198e54412a1040473c4748151,0x41ee6b16a4a0e520c410189a08940,0x3dc451ca64c1831040b4344048941,0x29857b4c782d244040313856c8950,0x312882dae794831040732891c89c0]),
(0xe0600e6380ec0066398f003061bfc0,[0x107225ae81460,0x1c83a5a6180a4,0x4a0c1ec20163,0x41541eb23583,0x1b0180223ac88,0x22581507918d,0x415a9a0611f0,0x1c76a0a61a404,0x4a8058b1bc04,0x10971c0334085,0x20508645b60f,0x1c74a0a61b404,0x1a943864280e6],[]),
(0xb0810581831c0e418e0b0bc8060cde,[0xcd2b10470067,0xa66360372087,0xa62218d83860,0x12250407839eb,0x14f02ce218524,0x4152407839eb,0x1801b54f29c86,0xcd6140e1a0e4,0xb141ea40d21,0x41041e972968,0x2070394928446,0x14e3a4a614181,0x14f5812121c43],[]),
(0xb0390701831c0e418a0e0ec201cc1e,[0x646b106780e5,0x8c1b54f300a7,0x6469de530188,0x49504107b965,0x14b7812124043,0x8369de542986,0x642b107799aa,0xed218ac43860,0x836b0057a8e6,0x83614c7541af,0xab7a84920023,0x225a5107b80a,0x41524107b965],[]),
(0xf8000e608cc4cd07a1fc000679b300,[0x1420c1e6180a4,0x107225ae83060,0x149804c51bc44,0x1c83b5245806c,0x223293078ca0,0x644c1c8080e2,0xa653e015b040,0x1074918e83403,0xee6a0835a40c,0xa61014f4ac30,0xe4358b1bce4],[0x39697c14868c47304052304482903,0x41c93a0cd63d42204032ac3888151,0x41c93a0cd63d452040312c3748170]),
(0xf8000e608cccc107e18c003679b300,[0xe8225ae83060,0x1420c1e6200a3,0x41829651bcc4,0x10e3b5245806c,0x41541e6200a3,0x1076b8835a40c,0x4102966215e3,0x3810413b548,0x3691070c1c2,0x1076b80c1a564,0x20f0a88332445,0x643c1c808122,0x83680e80c1c2,0x222a966801e3,0x10e69c0c1a564,0x41828a61bc04,0xe8735236408b],[0x41ee6a92c41cc520c4102c8f4100f,0x356f6293040407314831387746300,0x19a979d8a8040522d031385386304,0x18ec6a60f7148b4040312859c6310,0x396f4aa0860c47304052344486b00,0x41ee6b16a48c48384062909ac80d1,0x41ee6b16a4a0e520c410189bc8170,0x41ee6b06b52507314810080ec830c,0x41ed4316a70c453248101c0d08314]),
(0xf80003e0e0c90c4789e3c7ce000cc0,[0x8381d0228026,0xa621dae83060,0xce2b4e45806c,0x1020c1e920143,0x22441ea21d23,0x22441ea20123,0x8381da60b8a2,0xe81c0222a886,0x1c66946459c0c,0x20419d01308a0,0x1e9429ab13001,0x41820e44806a,0xa66b80c21d63,0x41541e838d20,0x1e90218b0a9a2,0xe41c1c6100a1,0x643c02232005,0xe2b56c1bcc4,0x1c66940c19d64],[0x41ee6a928394831040c32c8f8108d,0x41ee6b16a4a0e6284041889cc8251,0x41ee6b16a4a0e628c410109f08a50]),
(0xb0a10461981c0e418389cec001cc1e,[0x6d23107018ae,0xc521dac03c68,0x643b105339a0,0xb0439621a424,0x8d19dc8600a6,0x188291a0199c7,0xed311ec41403,0x8d3a183038a6,0x10c194c773c8d],[0x3e0e600a6205a95a0433a849c00d5,0x35c82bd6a341232040c11c4ac10d1]),
(0xb0c104e198184ec00188c5c061cc1e,[0x22515300396c,0x10c391a32b8c0,0x225a4b07b940,0x12512dd052020,0x646b107014ce,0x83438cd2b010,0x16a03e0938446,0x1e05a4e60b542],[0x52b43dc66c1403906c2881cc0855,0x35c023d815c1434a0e61144d40a15,0x314e5c0c5691283840313c8a02813]),
(0xbc0106198c04f01fa180fc379e0000,[0x86194414820f,0x862c1e908062,0x83095d07a446,0x41838c440067,0x64341e9100a1,0x83324507b8a0,0x1075b40c13941],[]),
(0xbc0104e180c58c69aa0e08c006701e,[0x128118a703830,0x412a510518e0,0x207118a84b820,0x22398084ae0f,0x223256f3a810,0xc511d104b82f,0x41418b05a4e0,0x47498b00202f],[0x18a24b58e83c8b504071a008410d1]),
(0xa0390701831c0e498c0d0ec001cc1e,[0x18831c64801ae,0x833354c3bc08,0xed221862b860,0x12258405539f0,0x415c0a853809,0x49584107b945,0xe66360e1a004,0xa5be0923043,0x1455bc4920023],[]),
(0xbc0104e180c54c71ac0e08c006701e,[0x223c1e640125,0x207325020142e,0x22325070160f,0x109385d0280c2,0xe2498b07a020,0x1a522dc853c6c],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_46 : OK 16 L17.flatten (d16_0_46.map (fun x => x.1)) := bat_ok (by decide) d16_0_46 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_47 : List (ℕ × List ℕ × List ℕ) := [
(0xe0c01cc301e81ccc73060070effc00,[0x620b0aa7820b,0x855406240029,0x2030a96c20045,0x1c94354538086,0x2280c855814c,0x430c1ec50164,0x430a96c2c1e4,0x85541c918101,0x8a8144143869,0x85540414ac68,0x301296c21865,0x85541c91b502,0xaa241c808122,0x12823a053014d],[0x28eb83d8d33820290624a00b48299,0x3d4e6ae0c20d07314410244888398,0x1cca5b1ae4bc62080a444032c8a81]),
(0x8780e067300c001986633331e7b300,[0x1c20c1e6180a4,0x22339b078ca0,0x1b0180226188b,0x12a580e81bd84,0x5698223be08,0x64835c26002b,0x83601b04896a,0x2026846433965,0xe460db04856a,0x10234415986c,0xb5308343527],[0x2d3078c47331c10214523431c1047,0x3dcb5418311486404074b43749411,0x41cd63d47325052040312c3949430,0x41ee6b16522923104083989a89441]),
(0x8780e063f00c0c1986630301e7b300,[0x41741e6200a3,0x1c20c1e6200a3,0x12a1816c12081,0x41741e5224c3,0x18b2012a6a070,0x8382c416a9cc,0x2001b44e5988c,0xe460d498056d,0x606112a68970,0xb4b10723543,0x11894973c90,0x1c2004c51c1e4,0x16c680643aa08,0x23110b04adca,0x1606b0833aa08,0x60490225b94c,0x123229c161c4b,0x149580e823d83,0x8313e0e4b42a,0x20a2256c09c62,0x12a6006440567],[0x41ee0b58b52507314831009a44303,0x3dca44167314831040963447c840d,0x41ee6b16522923104083989c08441,0x41ee6b16312928384062909c48451,0x2da9531e100c48818e52384a49414,0x41ed62d4940c4731481038108b00c,0x2e0a7b589414831040733864cec00]),
(0x6066619b83243060381f0031e7b300,[0x1620b1a6200a3,0x413358b728a0,0x225b08330145,0xc573528100e1,0x4b0b06430145,0x2262c8a28066,0x1a62b96240027,0xa67358242c27,0x8a58c1013d81,0xa63b961409a9,0x835301012561,0x645402c7a560,0x83029300b1e2,0x646281013d61,0x169130832c026,0x646402a03d69],[0x3d5072dac38c41014894180e41603,0x390b7a5ac80c41014873282f48c30]),
(0x81e138000f10f3981800f0f1e78cc0,[0x4c0c1e47006d,0x22241ec5b460,0x22231707b860,0x2016092e1ada4,0x12a700e8599b0,0x2c808ed23dc3,0xd439ec508e9,0x4160dd07ada4,0x2280dac23dcb,0xe86812a619cf,0x20012dae22823,0x500b1646806e,0x41640ee225a3,0xad3b9ec50509,0x506040e22da3,0x107500a673d2d,0x2282da9215c3,0x18513dc722023,0x64780222ad86,0x83580222be06,0x149401ae2c0e6,0x7520c56bd2e,0x20f1b0223b485,0x93a8c56ad0e,0x16c1c0412b889,0x1cd83149120e1,0xae5357038528,0xe8501cd2b126],[0x41ed42d2730c4e614810283242413,0x2d286c1e311cce614810283245013,0x20e652da3131e1014898384505841,0x2daa320ec78c4101489838450a501,0x310953dc73416520403134478b840,0x3dca4b11059cc520403134478b900]),
(0xa0990581931c0e61860b0fc0000cde,[0x8331d8d43ca0,0x836354f31c05,0x1405be0923043,0x2b508674a1f0,0x8d28c0c3bcc8,0xc52340c43867,0x1e83ada408062,0xa66360e22003],[]),
(0xbc0104e180c54c71aa0e08c006701e,[0x4132130594e0,0x22494c70220a,0x127118b00382f,0xf5a8c26a42c],[]),
(0xbc010701860478cc20d81600cf5409,[0x6523e090044a,0xc13b96c401b0,0x69141e50048e,0xa9241e300448,0xed32dc85040c,0x1405bccc289a4,0xed62dc152006,0x14063ccb111a3,0x1a73310e5040b,0x20048904198ae,0x1f01a48572041],[0x41ee6b16a4a0e6290620809b00591,0x41ee6b16a4a0e6290620809b81191,0x41e86ad8a4b8e6188a40809b02905,0x41e86ad8a4b8e6188a40809b83105,0x41ee315ac101245a82838c2ac4191,0x3a097b507530413148302c6c04d01,0x102081c68298496ad8a73c8105015,0x41ee6b16a4a0e6290620809c85101,0x102081c68698492ad8a73c7d85105,0x102680ce868049628ab73c7d85111,0x28087b12b83462290e60b86c85181,0x8266958a8008b3a06973c7e45501,0x8206b0aa8188b1a4e873c7e45901,0x41e0334ac139240a16a38c2ac6105,0x280d7a58b82062398a40b86c87101,0x41ee6b16a4a0e6290620809d88055,0x41ee6b16a4a0e6290620809e08491,0x41e86ad8a4b8e6188a40809e0a805]),
(0xbc01070186046ccc207846006dd026,[0x1e6530825802d,0x125810600bd02,0x22780855412c,0xc5490415aa08,0xa6200225aa08,0x1a762dc352006,0x663b96d83100,0xa9800821bc28,0x227918a49805,0x63b94c405b0,0xa4102097a02a,0x1a75b10353806,0x768cc87416c,0x1e06286b115a1],[0x41ee6b16a4a0e6290620809b40269,0x35c953c83640e8594410184b806a8,0x20e9015b072dea330432046241229,0x41ee6b16a4a0e6290620809d08069,0x41ee6b16a4a0e6290610089d484a8,0x41ee6b16a4a0e6290620809dca061]),
(0xbc0104199805e0f0231840330190e6,[0xce8110228029,0xc4041e911ca1,0x1ab600221a14f,0xe9341e500c88,0x1303950323806,0x125241e770cc0],[0x41ee6b16a4a0a41040730c9b40239,0x41e86ad8a4b8412900730c9b40269,0x28d05b1e773485424030888500329,0x41ee6b16a4a0e6290610089e4802b]),
(0xbc01058183043cc628780308663fc0,[0x490c1e470067,0x4123e0951c60,0x227a9233c08c,0x14e3b0a6081a2,0x222254f01c70,0xcd6140e5a0ea],[]),
(0xe180386203d03f801803333679b300,[0x16c140642a426,0x6482d824802a,0x20322d8251429,0x12a180e85b890,0x41641e6200a3,0x2001ac4151889,0x182804061bca4,0x2c809a61bca4,0x30588c51b004,0x34917038948,0x20400c4152d89,0x223317078ca0,0x149380646ad0e,0x20b2002251869,0xe0521ae1bd24,0x835020b40927],[0x41ea49cc5239a31040c42c910084d,0x20f02b9a102cc3111e96285d01845,0x292b3b1a3121e1010a68384184845,0x35e9521c732e0311481030478884c,0x2d2c6c1e311cc10290523831c9804,0x19a9829c101d0523d631305989844]),
(0xbc0101c1e007189308c251871881a9,[0x10913e03504e0,0x812b96c301b0,0x5038c8e49808,0xad22dc65040c,0x208190972c65,0x202380692190e,0x1407b0475910d,0x123141e8304e0,0x20f125c3384c8,0x27400706392f,0x404c14731103,0x853c4760d2b,0x1a5230ce5040b,0x200718e322445],[0x41ee6b16a4a0e6290620809ec1125,0x41ee41dac314205914248c2844125,0x28087892b290c11b2076b86dc5025,0x41e022caa0a50e6b04730c8205105,0x41e0334ac0ad4e4904838c2c06005,0x3e001282d2a50e399641b05746805,0x28ad79d8b20c20326024386b87005,0x3dcd2a18b524e61c04101071c8191,0x41ee6b16a4a0e629062080a048491,0x41ee6b16a4a0e629062080a088521,0x41ee6b16a4a0e629062080a108891]),
(0xbc0101c1e007189308c251863c01a9,[0x12713e030050a,0x812b96c801a6,0x67141e90050e,0x123141e730500,0x1a522dc65040c,0x20349cc143802,0xa43c8b13589,0xa43c8c3b562,0x2a5b12f69c05,0xad230ce5840a,0x1f010ce970506,0x10f3a86902c4c,0x12c53cab405a7,0x1e84a8675b040],[0x41ee6b16a4a0e6290620809e81125,0x41e66ad8a3a12e290620809e83045,0x41ee315ac5a8204904838c2b84125,0xae09de342e091308653417c4c05,0x41ee6b16a4a0e6290620809fc5005,0x140a14166635cf1a0893841985025,0x102081c682a986125ab73c7cc5045,0x102680ce8628a0125ab73c7cc5105,0x102680ce8629a0124ab73c8005141,0x8266958a3a06022e0973c7e05405,0x8206b0aa1a0e622e0973c7e05805,0x41e0334ac0a96e4904838c2b86045,0x140f12e067358a1a0893841987005,0x3dcd2a18b524e61c04101072c8151,0x41ee6b16a4a0e629062080a0c8521,0x41e66ad8a3a12e29062080a0ca841])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_47 : OK 16 L17.flatten (d16_0_47.map (fun x => x.1)) := bat_ok (by decide) d16_0_47 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_48 : List (ℕ × List ℕ × List ℕ) := [
(0xbc0101c1e007189308c251863881a9,[0x812b96c301b0,0x1e83a58a1ac02,0x2034882643807,0x89120c03ae0a,0x1606854f32585,0x1e4530475810d,0x3488303b8cf,0x1a562dc12180a,0x4530476b905,0x122382035190f,0x2003392229c61,0x70025c638828,0x1e04258b18547,0x87a86261d2b,0x10f0286259d2c],[0x15606a90608c8c49c4f7408e4122a,0x20a9181af22c4c829c1398614124a,0x41ee6b16a4a0e6290620809f4304a,0x41ee6b16a4a0e6290620809f880d8,0x887892b2b8c11b1476c07048498,0x887892b2b8c11b1476c07148898,0x39af3860a424a25818419853488c8,0x41ee6b16a4a0e629062080a00a848]),
(0xb00704e180dd42c80188c0fc07fc00,[0x832a1818344e,0x83134a80382c,0x88195a28002e,0x831218d2b820,0xe9598b07b940,0x411a184581a5,0x74a9c65b20f,0xc7501306396f,0x127518b07b960,0x1602a8e90be02,0x16a014c712601,0xa93c02b1a14e,0x647218d80405,0x1303adc53200a,0x2e20e0561d0d,0x410310d50c8f],[0x35807a82312c9071cc941435c0255,0x2d40830e83352f70c4520434c0315,0x2d40830c93b50f70c452043500455,0x41ee6b16a4a0c520c4101c9601580,0x3dc5235064b0eb5404100c3a08254,0x3dc5235064b0eb5404100c38c8314]),
(0xbc0104e180c54c69ac0e08c006701e,[0x412a130018eb,0x222a510018ea,0xc7125107b820,0x413250779600,0xf0114c84b820,0x2281c062bd09,0xf0498a10204e,0x1093c1e1708c5],[]),
(0xbc0101c1e0070c91886271471a00f8,[0x642b96c801a6,0x1e83a58a0ac02,0x414c1e830ce0,0xad230ce58c0a,0x12340960819e1,0x10f49d6a13001,0x1a522dc660c0a,0x6740980839e1,0x20011cce41029,0x208092833cee,0xad62dc32180a,0x413c1e870d20,0x14062cef2250d,0x879d6a12581,0x1e049d6813141,0x200718e222425],[0x41ee6b16a4a0e629062080a140495,0x41e66ad8a3a12e29062080a140895,0x41ee315ac52d02490e100c2c44027,0x41ea399cc29103104095b45684425,0x41ee6b16a4a0e629062080a285005,0x41ee2156a424e26b0c100c8245007,0x10207a8694316d11cc58386f05025,0x8266958a41d2022dc383c7e85405,0x8206b0aa49d0622dc383c7e85805,0x41e2334ac42d4e490e100c2c46007,0x41e33b8cc410aa104095b45686805,0x102d78d495b10011cc58386f07005,0x3dc62b10b3a54d0c0021907448095,0x3dcd2a18b524e680c810087348294,0x41ee6b16a4a0e629061008a448494,0x41e66ad8a3a12e29061008a448894]),
(0xbc01070183043cc62279060067cf00,[0x4123e090146a,0x490c1e42806e,0x414c1e42a86e,0x418240523dc3,0x1218086473c05,0xe814c713101,0xcb501a71a184,0xe03218d8156e,0x1a7618ae5a00a,0xaa639e16a447,0xae8002243127,0x1a20bdc51b12a,0x113dc552584,0x2013c642a54c,0xa0639e13a44d,0x410258523dd0,0x834c1e240026,0x1c0414c7831a9,0x23111d07992a,0x14b3018d1bce4,0x648002242926,0x640292f3044b,0x63a14b70db0,0x1a73310e5140b,0x8818a71b5c4,0x1072049390a6,0xed600cb2a14e,0x7635662a14e,0x228258523dc3,0x652da71a184],[0x41ee6b16a4a0e628c41010a1c0a23,0x41ee6b16a4a0e628c41010a200a43,0x41ee6b16a4a0e628c41010a342823,0x41ea699855b907204031248c42a03,0x41ec39928291cb68c410288484190,0x3e0e3154d5912838c410305644590,0x1544821897b4c7588610386385184,0x41ee6b16a4a0e628c41010a645190,0x25053b4cb8118a70c4103c9405510,0x41ee6354b49cc520c410209705580]),
(0xbc0101c1e007189308c251171881a9,[0x242b96c801a6,0x18b6a82f2a004,0xe8781226406a,0x60141e8704e6,0x5049cc41b808,0x122180ef32910,0x43025d041ccf,0x812998d03970,0x1a5230ce5840a,0xad62dc151804,0x1e83a58a12c03,0x1a522dc65040c,0x4940203798ea,0x2023a5c419808,0x246940e3418b,0x243396d1b0b0,0x403a5c379a08,0xad5b0c153804,0x10079d6a13123],[0x41ee6b16a4a0e620c41014a180358,0x1447241004b5cf1a9865841cc0728,0x41ee6b16a4a0e629062080a24112a,0x144a24160635cf19d264041c0122a,0x20a9181af5904c829c139861c124a,0x20ac1b40f11169829c139861c130a,0x18ab3bd44725901002d1a018c1348,0x144f22200735271a9865841cc2a48,0x41e66ad8a3a12e29062080a24304a,0x144f22e007358a19d264041c0320a,0x41ee6b16a4a0e629062080a488528,0x41e66ad8a3a12e29062080a48a848]),
(0xbc010161e0070c918863310598031e,[0xe5121c07b201,0xe9041e220503,0xe68392218024,0x125120c07ae01,0x16c6a8af22003,0x222c1e831c0e,0x640312a72ced,0x167029e81b124,0x83030cd3adca,0x6402dcd4b0ca],[0x41ee6b16a4a0e629062080a180345,0x2e0f424647144a3b1a10188bc03c4,0x3e0e315aa4256438c4103054c43c0]),
(0xbc0101c1e0070c91886271469a00f8,[0x643396d0b0b0,0x8f62ce86a540,0x4181c6043dc9,0x418246043cc7,0x832b96d830c0,0x10f3a58a0ac02,0x8f52ce96810c,0xad62dc351804,0x1445b12869c05,0x642b606601cb,0x10f0258a09d62,0xe80258a83c82,0x42994b825ae,0x2003392229c23,0x12879d6a11001,0x879d6a0a582,0x10f01d6a12581],[0x2e0f424647144a634c101c8bc0358,0x348e3a9e35a20c288c102419c1348,0x3c4b521a91b1c7214c104054480d8,0x41ee6b16a4a0e629061008a4c8158,0x3c47535097306b214c10405448198,0x8e68110b4b9432b1a103c7688498,0x41ee6b16a4a0e629061008a508528,0x41ee6b16a4a0e629061008a548588,0x8e38208b539262b1a103c7688898,0x41e66ad8a3a12e29061008a5488c8,0x41ee6b16a4a0e629061008a588c18,0x41e66ad8a3a12e29061008a50a848]),
(0xbc01046198014cf0207801c266701e,[0x22514c7641e0,0x14f389650b006,0x417a926280ec,0x414c1e7014ce,0xe20be09280ca,0xad611ea1816e,0xa651c027c02b],[0x41ee6b16a4a08501cc31049b80255]),
(0xbc010701860454cc20d81600cf5409,[0x4b534af3008c,0x123141e570480,0x18453ccb101a3,0xa313e0950480,0x13028d0013824,0x125241e340440,0x80795ab4a143,0x1845096d1bcc0,0xa37a5440c040],[0x20e9015b072dea33064088624022e,0x20eb034b0725ea190cc088624023a,0x41ee6b16a4a0e629062080a2c112a,0x29a27002860d3029c867ac93c510a,0x41c82b12b535e331c410106b4802e,0x41cd2a58b521e3104c70106b4803a,0x41cd1a58b521e131c850086bc812a]),
(0xbc0101c1e007189308a261863c01a9,[0x4940d60399f0,0x242b94c301b0,0xe3141e970500,0x223a5d079860,0xe943e030044a,0x123141e730500,0x1a5230ce5040b,0x2079dac1b949,0x283a58a181f0,0x1f048c4733901,0xb611e82894d,0x812b94d30190,0x1e83812262c6a],[0x41ee6b16a4a0e62144100ca140351,0x340180c8232988494eb73c9b81125,0x41ee6b16a4a0e629062080a302845,0x340680907628811a4ab73c9ec3045,0x41ee3158d5a8204904838c2d44125,0x39ed80d893a16a104c50104244845,0x41ee6b16a4a0e629062080a385005,0x1060808e12ad8d519e94386b45025,0x41ee2154b4a0206b04730c8285045,0x102680d07628a0125ab73c7c85105,0x41ee1054b4a0a06b08730c81c5805,0x41e0699850a96e4904838c2f06045,0xc01814c412d2851dec6b86cc7005,0x3dc62b10b3a54d1c0410107288151,0x41ee6b16a4a0e629062080a5c8311]),
(0xbc010119e007609c0a8380747190f8,[0x1a26040b71943,0xe84be0550c80,0x10f3a58a22c65,0x226340b1994e,0x1ac10d6a73c20,0x12441560819e7,0x10f3a8891acac,0xe5241e870d20,0x892a0c03ae0f,0x183501a143847,0x416360e5986a,0x6b629a24002f,0x1003bd2462caa,0x2d130c01b96a],[0x41e66ad8a3a12e10c05204a300895,0x41ee6b16a4a0e629061008a3c2854,0x31425a20928c8e699e101c8a45814,0x41ee6b16a4a0e629062080a608285]),
(0xbc010161e0070c918a0231c59640de,[0x12811d6f02830,0x1ac2156a03c6e,0x107781212c04c,0x1cb3006d13081,0xac029c443467,0x1700190920443,0x642b60e6180a,0x2242410598ef,0x2249cd07b808,0x1224040b399f0],[0x41ee6b16a4a0e629062080a400c85])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_48 : OK 16 L17.flatten (d16_0_48.map (fun x => x.1)) := bat_ok (by decide) d16_0_48 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_49 : List (ℕ × List ℕ × List ℕ) := [
(0x8299118310e5c10647980038600cde,[0x833290e3b4a0,0xc44b8e502868,0x10a215ae34060,0xc41a547400ae,0x642a14e4b4c0],[]),
(0x8227106314247101c1f8060a07fc00,[0x412150903c6a,0x440b8aa40069,0x83125454002e,0x411b8aa48088,0x6e1014444029,0x14870603110cd,0x83538a282420,0x222a5440386f],[]),
(0xb0230701861c1ac00c0e0780c315a9,[0x812b16a381ed,0x1a523107784c0,0x16a4be0209060,0x1421be0b61120,0xe62218d838a0,0x10c315cd20407],[]),
(0xc1301b00c1ca1dbc5f000800039df8,[0x620c1ec50169,0x430ad496020f,0xe62a9a944080,0x853b50e4bcc0,0x23589306280f],[]),
(0x8219160340e7010659830300618cde,[0x904194e2b4e0,0xc41b9ed400a7,0xe8228ce04069,0xa621dae44060,0xb0019076b1cb],[]),
(0xbc0101c1e007189308a261171c05a9,[0xe84be030044a,0x12240d60399f0,0x67141e870520,0x14c6ac2f2a004,0xe81a4207aa02,0xd2902c3394b,0x47144662e0d,0x14c0bcad42c07,0x1f018827321c9,0xe0404507b86c,0x8f52ce96890c,0xa02394d30590,0x20248c8643807,0x18a581a578488,0x1894094b811e7,0x12811d6f02870,0xc5048d438a7,0x67408204b9f0,0x4a5b12f21d0d,0x1606a8c47a4ac,0x1007a4275a862,0xa02360e584cc,0x802994b725b0,0x1677a8496910c,0xc5a9a54048f,0x87a58a19d62,0x1e03a18a12c29,0xf52ce86892c,0x45998d138a9,0x1a50102c5a9c6,0x202025c640c87,0x1a50102c5b946,0x83bd2262c61],[0x11aa2982c588033be087241900534,0x41ee6b16a4a0e629062080a6c0c8a,0x41ee6b16a4a0e629062080a701524,0x41ee6b16a4a0e629062080a74284a,0x41ee6b16a4a0e629062080a783045,0x3a0a7986d414891056c01c7304c82,0x30e079123094cd5a2025386045025,0x41ee635283996520c410288c85026,0x2d80711a30bcca3a1222c02705045,0x1066824e86296e105a503c80c5124,0x1448818071bc29535cc5905285340,0x41ee6b16a4a0e629062080a885406,0x41ee6b16a4a0e629062080a905504,0x3e00689c138c8a619285945e06045,0x41e02b88c3044a4a0eb1b451c6842,0x41ee6b16a4a0e629062080a947005,0x314e82ce64a1a51048303c8c87006,0x106e81d285a986104ad03c7fc7042,0x41ee6b16a4a0e629062080a988095,0x41ee6b16a4a0e629062080a9c80d1,0x41ee6b16a4a0e629062080aa08291,0x41ee6b16a4a0e629062080aa88348,0x41ee6b16a4a0e629062080aac8350,0x41ee6b16a4a0e629062080ab08388,0x41ee6b16a4a0e629062080ab48390,0x41ee6b16a4a0e629062080ab88891,0x41ee6b16a4a0e629062080abc88c1,0x41ee6b16a4a0e629062080ac08a88]),
(0xbc0101c1e007189308a261163c01a9,[0x1e45a84861d2d,0x812b94c801a6,0x1e849d6a13003,0x703882e49808,0x12240d60399f0,0x14b231286bc05,0x623a5d079900,0xc534e12b9eb,0x242b606601ca,0xe3041e970901,0x1e45a8496010d,0x14c03cad3ac28,0x202b94c31db0,0x2003392309c45,0x87a58a19d62,0x1e801d6a1a582],[0x41ee6b16a4a0e629062080a680c8a,0x41e12a88b1212e6b0670187ec288a,0x41ee6b16a4a0e629062080a7c8198,0x8178cc2438aa59d896c067c8298,0x41ee6b16a4a0e629062080a808318,0x10291c00e2b58f1194b3a07f88388,0x8178cc2438aa59d896c06788898,0x3dca290625a0c1830e903436ca08a]),
(0xb00f070180dc62c00c0c46330c50f8,[0xc3689cc080e8,0x411a187019ab,0x416b0067a8e3,0x14b780a40c122,0xc33b60e13101,0x188389cd080c3,0x10c09c061b84d,0x1a71186c03828],[0x41c032c61229e7609054b41300855,0x3dc5235064b20259c610283a05814,0x25e21b8c43b60a615610200b87804]),
(0xb0290701861c0ec00c0c4780619cf8,[0x1a52310700ccf,0xc72218d838a0,0x188395c3201a6,0x414a86f03170,0x646940862cef,0x16c7a86128044,0x122584101b94f,0x417a5801b94b,0x16a780292c044],[]),
(0x8299118210e5c1064f980038600cde,[0x833290e034a7,0xc9220e50306e,0xc521d090306a,0x10748d85784c4,0x10a719a428070,0x107195e903086,0x64338ea400a9,0xc51a5474008e,0x8670d2501d0a,0xc54b8e44286c,0xc51b8ea40089,0x6449dc6028af],[]),
(0xcc00c0c078019c338ce671f3ec6000,[0x1ab628ae40089,0x620c1e7280c4,0x1ac2ae005248e,0x2200cc7741e5,0x43304a43ba0f,0x23808a43b806],[0x2daa63ca4188e6081288384548819,0x3d10314837354962c4101c1289818,0x41ee41cc520dac5a841024a8c9828]),
(0xbc0101c1e0070c9188e271469c00f8,[0x470c1e970103,0x2219cd0025cf,0x414c1e730d00,0x5009cce40069,0x4181cc34bdc8,0x3011cce41469,0x14b611e82a40d,0x1a5230ce58c0a,0x3011cce49068,0xe18094973d03,0x27809834bdc8,0x10f3a58a12c01,0xce80c8513401,0x470c1e870123,0x2281c0343dc9,0x413c00971903,0xe67404122465,0x1a5230c050d6e,0x14b611e0425a5,0x1f041c4150d2c,0x1407b128690eb,0x18d2816a73c83,0x802994b825ae,0xc53cad40d67,0x16a2018d43ca9,0x14b231282bc0d,0x1a56008b71943,0x52360660dcb,0x100990971043,0x3013928310e3,0x271206e4b20f,0x8052cad41989,0xad0106e5b0ca],[0x106f49e086b146104055b88403241,0x41ee6b16a4a0e629061008ad08254,0x34667aca91414c410e103858482d0,0x1cc8591a51ba0f53121008ad08350,0x28cc8052203c8341da55b88408491,0x41ee6b16a4a0e629061008af088c8,0x34457a08b4c14c38cc103858088d0,0x41cc4a0e668c857a84102c370a0c8,0x299020de7315a25a121038580a248,0x2990291e8399a34ac41038584a250,0x1cc8591a51ba0f53121008af0a848,0x10a33a92f1320e321a102c370a8c0]),
(0x87c180c301e81ccc73000070effc00,[0x430c1eb28184,0x43604107956a,0x1096b8a432807,0x128539e7280c4,0x221aa056388f,0x4178c855c14c,0x620c1ec2ad44,0x128028c72b9e4],[0x41ea4a0e6734a41898102c98c4283,0x41e83ad86734a4188205249a04a81]),
(0x81f1980301e21db05c018980039df8,[0x430ad497820c,0x620c1ec4816a,0xc72a1ae0288f,0x620b12b78208,0x1c73350550089,0x23131304296f,0x2280dca5a12c,0x430b1407a20b,0x853810f730cd],[0x31473250e21570081a313c87c02a3,0x39a9430c451570080e313c33040a3]),
(0xb0610e018c182e85981c0301662f06,[0x41810ee5012b,0x4b0a93078085,0x4b090af48150,0x16a13e0428c20,0x1300b96438c40,0x228254b3bc8e,0x225a9307b885,0x1ac019c878ce5,0x62241ea4816e,0x41241ea4816e,0x4122dc95020f],[0x41ee6b16a4a0e629023100a840053]),
(0xb0390701831c0ec00c0d05c061cc1e,[0xa6691cc180e8,0x64414c7031ab,0x1a7214c863860,0xed218ac03868,0x14b780291c044,0xa63a18473470,0x188391cd180c5],[0x4032c18e13cea590cd4240700855,0x3dc5235064b202184075a838c5811,0x1de42b96a63608484031180c07810]),
(0x938180608cc4cd07a1fc000679b300,[0x1420c1e6200a3,0x12a089e6180a4,0x1c83b5246006b,0x1076b9ec22563,0x200229cd0ac62,0x1cd380646410b,0xa613e0a4ac20,0xc50be0a62c49,0x413292f80ca0,0xe3b4645c10c],[0x41ee6b06b5250731481008114010f,0x41ed72d4941cc520c410309482930,0x35662a927231e3104088387844141,0x358b31caa4a1e1008648383fc4145,0x35904a84e7ac66384042a04744151,0x41ec5a92731483104087349a841c1])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_49 : OK 16 L17.flatten (d16_0_49.map (fun x => x.1)) := bat_ok (by decide) d16_0_49 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_50 : List (ℕ × List ℕ × List ℕ) := [
(0xb821070183043c47a0693d0007fc00,[0x6413d0502c29,0x83121e582c20,0x22225100386f,0x6413e092a820,0x838094943c01,0xa5bccc225a3],[0x3dc128c825a990019074b43f800d5,0x29af29930238e860c4102c320049c,0x34017ac4653067720892c04f01095]),
(0xbc01078183013cc620780700603fc0,[0x7838c50b102,0x22491d019c0f,0xa66adc861c0a,0x6413cea4ac20,0x71856a83082],[0x41ee6b16a4a007314831049c80255]),
(0xbc0104e180c14cc1ac1801cc06701e,[0x64615ab72140,0x645b4ac43940,0x2279d6031549,0xad2310e5006b,0x646b10e5140b,0xe6081ea4b050],[0x102081c686994c789255b87d80255,0x5277a90062dc680c8d1141cc0615,0x18a281103625cb79d410344b80a54]),
(0xbc010439980550f023184033019cf8,[0x70438e909402,0x1aa62c8f11801,0x226b10e50c0b,0x411a18b73410,0x12521dd030c0f,0x1e63916a2b409,0x204086e5b20d,0x226adc850c0c,0x180534a4139e1,0x2262dc35200d,0x10080cc70ad22,0x112dc860daa,0x203720a911c01,0x14d5b0cf09002,0x101b8e9110a8,0x20040cc71152e,0x1203c085438c3,0x2004950770cc4,0xf519845b4a7,0x140634a4599e2,0xa6ac8661de2,0xe0498682ae0f,0x14f2198d3ac05,0x4170dac82c08,0xb534e6121e1,0x8f2a926634e0,0xcf3a9245b4a0,0x125241e770cc0,0xe9341e540c80,0xa79984595a7],[0x102081c682996d531e24b88100255,0x41ee6b16a4a0e629062080aa404e1,0x18a982083101cb0b1e75344c00645,0x18a0811031242c72de75344c00a15,0x41e86ad8a4b8a439862080aa42819,0x41ee6b16a41cc520c410242fc41c4,0x31665087079ca9221c10345784d04,0x290c138f07aca6191a10242fc5520,0x290b11dd07b064299a10242fc5908,0x41e76ad8a43883314410242fc6114,0x41e2718ec58d25411410345787180,0x41ee6b16a4a0e629062080ad48219,0x41ee6b16a4a0e629062080ad88229,0x41ee6b16a4a0e629062080adc8231,0x292c1b9107acc7215a2080adc8249,0x292c1b9107acc7215a2080ad88251,0x41e86ad8a4b8a439862080ad48261,0x20a7780c408dab62a024b88109029,0xc487a4062916e606075344c090a1,0xc44781262a1815ba075344c0b009]),
(0xbc0101c1e007189288a261863c01a9,[0x4a43c8b4b587,0x413a5d079860,0x123141e700506,0x67141e90050e,0xe943e0350440,0x703a5c141802,0x4a62ce8225e0,0x2238c10799c9,0x16c511e868805,0x10f1258b3a803,0x56902e640ca,0x23a1d06106f,0xa06902e5c0ca,0x24a0d07906b,0x7049cc113808,0x1f048ce233901,0x14063cad40567,0xa5bcad40589],[0x41ee6b16a4a0e620c41014a400526,0x41ee6b16a4a0e629062004a6c052a,0x41ee6b16a4a0e629062004a68058a,0x1ca9331cb20e0f1050a0344d405a2,0x41e66ad8a3a12e29062004a6808ca,0x41e66ad8a3a12e20c41014a402846,0x41e66ad8a3a12e29062004a6c284a,0x1caf3398b80c891050a0344d428c2,0x41ee6b14b4a02021c4628c3084126,0x3e0e4a14d398202904b1b05204522,0x41e06a98b0a12e21c4628c3086046,0x3e004a90d098ee2904b1b05206842,0x41ee6b16a4a0e629062080ac4808a,0x41c149d06111ac7a86502c34c80aa,0x3dc62b10b3a54d804430106f080ca,0x3dcd2a18b524e6804430106f0818a,0x41ee6b16a4a0e629062080ac8848a,0x41ee6b16a4a0e629062080acc8522,0x41ed1300e590aa4a0e61845108582,0x41e66ad8a3a12e29062080ac8888a,0x41ea1018e2916d4a0e618451088c2,0x41cc4a0e6690417a86502c34ca08a,0x41e66ad8a3a12e29062080acca842]),
(0x91c180c0c1ca1c0f93e78f80039c00,[0x430c1e928144,0x430c10550089,0x620a12f28144,0x62504104152f,0xe66b8a46200b,0x4350408495f0,0x2240d8f22545,0xe33485640eb,0x2280ca44a00a,0x2240c855020f],[0x39ab2a08662930080e313c56c40a3,0x298b491066b8af080623c056c42a1]),
(0x90e18060e0c90c4789e3c7ce000cc0,[0xce2b4e46006b,0x1020c1ea20123,0xa6734e45806c,0xc56b9ec21d63,0x1020c1e918144,0x41441ea20123,0x22520e0811e9,0x208480225914d,0xc53b9ec1ac04,0xd239102ac66,0x38102271d0d,0xb7b1092b546,0x1cd30064640ab,0x838002271d0d,0xce6940c21d63,0x1ea4802261d0b,0x571d6c1bcc4,0x1001406453429,0x110081491ac44,0x84c0225914d],[0x41ec5a928394831040e3349c440b1,0x41ee6b16a4a0e628404188ae04251,0x41e971c8b321a31040a2b02d09901]),
(0xbc01078183013cc608780700603fc0,[0x831292f3ac20,0x2410c0953e07,0x641254f82c20,0x127811c218028,0xc54396d83007],[0x8266958a801e459d034b87e40255,0x25053b4cb811ec50c41038940025c]),
(0x90718600c1c89c6394ed8b801001f8,[0x620a4ca381f0,0x620c1ea40127,0x620a5075020f,0x1cd2ad0764080,0xa4730eb33da0,0x6250406821e9,0x2250d7031d2f,0x221a9007c0c9,0x620a8f03012f,0xa46b808618eb],[]),
(0xbc0104e198054cf0227900c066701e,[0x12209dc53020f,0x1220c1e6700e5,0x22398b05392f,0x47098b07812a,0x222a58083dc7,0x4149dd0780a6,0x646b10e5140b,0x127118b07a020,0x834396d2b010,0x83634ae5200b,0x3410ae6b20b,0x413a546281f0,0x418254773cc5,0x2279d8049546,0x830310e5b4aa,0x1e0328415b0ed,0x3634ae5a08a,0xb0438e920803,0x414c1e6700e5,0x160534e6221e3,0xd52c643218f,0x640218d2b970,0x1ab500643218f,0x1406b0cf18564],[0x39af62ce62920848c410280c041d0,0x20ea5c0c54918e6840313c5d06803]),
(0x970180c019c81c0fc3e6067cec6000,[0x620c14538086,0x109735456008b,0x620c1e7280c4,0x109539ec22c05,0x12e435456008b,0x221c144338a7,0x1c96a0856280b,0xac51128135c1,0x14d2a12e0b082,0x61008853c14f,0x4100cc72be04,0x1286b80c2a964,0x62004c7241e5,0x4100ce62c1ea],[0x41ee6b16a4a0a418820398ae44281,0x41ee6b16a4a0a4188e1018ae84283,0x41ee6b16a398a4188204a0aec4381,0x41ee6b16a4a0a418820398af44a81,0x2d0c835cf20d493144101c110b018,0x41ee6b16a20d2839841014b00b028]),
(0x870180c301e81ccc73060070effc00,[0x620a96f20185,0x436040a595f0,0x12e4354530087,0x430c1eb28184,0x62604105156f,0x1c9020a433547,0x1097354538086,0x1f06296338826,0x625058f2ac04,0x2280ca45a80c],[]),
(0x3c300cf867c61cc38ce6760c0c6000,[0x430c0a930107,0xa4424625002b,0x624041021d25,0xa44a80b0b502,0x23309053a490,0xa8490415b06a,0x1c06bcc75418b,0x18d581cf21945,0x1ee680c75c18a,0x128096032004a,0x4120d28340a7,0x854056a13123,0x1ac7014b311e7,0xa62c857a5ae,0x224120351925,0x2220d8641ca9,0x16a2018d4b8a8,0x805150968d6c,0x1282856a13883],[0x40625a9ec290e64a0206b80580399,0x41ac5a9ee4a0a43984100c1dc0798,0x3c20830a44a0e65a9c3134104081b,0x3c83834c55250762c410380f8081f,0x30205c0622912e429a733c8e0082b,0x3c20828a46b8e64a06262c0e80899,0x3c83735075c0c5524410304880e98,0x41ac5a928398a4189e1038afc181b,0x292f189686b0e6081c52405f82283,0x41ee62d4941cc520c4103494c2780,0x41e95a8622902043987334648280b,0x3cc520dcd5258b41c410401288780,0x2d9020dae524c541c4103c110a380,0x41cd62d4941cc520c4103cb0ce180]),
(0x93c030c1e626630000e07070effc00,[0x430c1ed281c4,0x4370410795ac,0x620b2057808e,0x1093014b614ef,0x437040c695f0,0x2270ccc811ed,0x16a400c723525,0x43804856b00e,0x1f07358238c26],[0x312d5a8a444062081c733c9004883,0x312d5a8a444062080e673c91c6881])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_50 : OK 16 L17.flatten (d16_0_50.map (fun x => x.1)) := bat_ok (by decide) d16_0_50 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_51 : List (ℕ × List ℕ × List ℕ) := [
(0x84f06c037829800c43180070e39df8,[0x438040c7296d,0x437040a6b1f0,0x430c1406b98b,0x438040d5bdcc,0xe6201097acaa,0xc7480855bd0c,0x18d5c04348028,0x411b54f811cb,0x1ac82c2249868,0x4168d107b16e],[0x41e84a8e629020638625b45585409,0x41eb538e6291ac188204a09205421,0x20f0499ea63820290625b45585481,0x258d7add03150720c41028a8cb018,0x41e941cc57348362c41028b00b088,0x35c97c18b20d0731441028a8cb180]),
(0xbc010119e003509c0b0380747190f8,[0x6d1316a03c2e,0xe84be0500c8a,0x415b46c33940,0x14c1ace8101e1,0x6943e05500eb,0x1ea62ce80246d,0x6083907130a1,0x1072a4607aa04,0xb5344179989,0xe82be0950083,0x802a5c67b608,0x10903e0551c8b,0x1a3605eb71942,0x220394c80da6,0x6a620417c167,0x10718e4124a1],[0x41ee6b16a4a0e610c052049ec0255,0x41ee6b16a4a0e610c052049e80295,0x340180c823298859de92b89b80495,0x34018204722986595e34b89ec0895,0x304382d2a310ae69de10209288207,0x30018244822d4e695e3398a308245,0x2c0180c823298869de92b89b08485]),
(0xcf00c0c618001c038ce671f3ec6000,[0x430c1c538086,0x620c1e7200c5,0x1ac4814b39106,0x1007a54b3b5c6,0x14072d282b5e4,0x1ac5810929944,0x1005a58d71d4f,0x14042dac7152f,0x1006a54b33d87,0xa62c854b9a8,0x1285018d71d6f,0x61008e62c1e4,0x43804e6281e4],[0x41ee6b16a4a0a4188e1018af80a83,0x212a291cc6ac62080e67c092c6281,0x408f7358b525073144100cb0c9818,0x35ca20d073152f8304102ca8c9828,0x41e47354962cc541c4100cb0c9860]),
(0xbc010161e0034091886231c59640de,[0xaa62ce8181e4,0xad530837b967,0xad2314b03c6e,0x10703e0162445,0x645b4ac33940,0xac52ce8201e3,0x20d3392220023,0xed780225392c,0x20808e973d06,0x1a87a58b10141,0x1e83a4aa0ac02,0x1850290f1ace4,0x14f431212b4eb,0x22825c63b408,0x830394c834a6],[0x34e48292b414ce784031309805700,0x34e282d2a28c8e784064309745c01]),
(0xbc0101c1e003149308c261171c05a9,[0x1e809d6a1a580,0x12e118f069464,0x12c53c8d40167,0x1805048543967,0x2943e03580ea,0xe3141e870520,0x80694465c1cc,0x14c0bcab3b408,0x20248c8643807,0x18952ce8681e4,0x167785286406a,0xe01a1c17b202,0x14c0acef03505,0xa02394c805a6,0x1602b42c23d46,0x1f049d6810543],[0x41ee6b16a4a0e629062004a24034a,0x41e66ad8a3a12e290620049f4038a,0x41ee6b16a4a0e629062080b040524,0x41ee6b16a4a0e629062080b081524,0x41ea399cc291031056903455c4524,0x292d438703948b105e6030aa45302,0x144401a07185e9535cc5a05285340,0x1da932c8573062784105208285504,0x41ee6b16a4a0e629062080b148348,0x41ee6b16a4a0e629062080b1c8388,0x250f3ae057358a1048301808083c0,0x41ee6b16a4a0e629062080b208588]),
(0xbc0101c1e002149308c261171881a9,[0x10d3a58f12d40,0x8d6014b3a4ae],[0x19302b8647a0475358b080878114a,0x40922d8d714c750c507a0a181348]),
(0xbc0101c1e006149308c251871881a9,[0x4c3b50f2014e,0x271a1c04b20f,0x10913e03504e0,0x10f4a82b13007,0x411a5c678208,0x1819092ac6e,0xe6141a4481c3,0xeb53c8d48188,0x14c5b50f29c04,0x1281be020a8e0],[0x20a9181af22c4c829c131c61402ca,0x20a9181af5904c829c131c61c034a,0x41ee6350720c20524c22ac9145046,0x41e062daa0a50e21c4628c3186046,0x106e81d285a986104ad03c8407042,0x41cd4898b398817814540c6cc80ca]),
(0xc4c00cc007c87cfc4f180070e39c00,[0x620c1456008b,0x430a96f20185,0x620c1eb28184,0x436040a595f0,0x62604105156f,0x221c1ec2b564,0x221a96c2b9e4,0x411a96f29984,0x221c1eb2a184,0x128680c7595d0,0x23808855a80c,0x62504856400f,0xc770109791aa,0x4160cca815eb,0x128301cd22ce5,0xe6481ae23d05,0x430c1ec2a964],[]),
(0xbc0101c1e0021c91886271471a00f8,[0xeb6b12a7a080,0x12340960099f0,0xe903e025050d,0xeb5312f221a0,0x670c850ae02,0x12c5350f21d60,0x14c5b50f21c05,0x67021d07844c,0x1676a8097a08c,0x22041e83246e],[0x18ab3bd44725901010168c18c0349,0x348e3a9e35a20c2892101819c03c8,0x40922d8d714c750d0283ca181149,0x218178c4a218a04adc76c09385141,0x3dcd2a18b524e680c410106ec81c8,0x41ee6b16a4a0e629061008b188348,0x250f3ae057358a20c4101808483c0]),
(0xa881058183043c67a06c3f00003fc0,[0x64141e902828,0x4121e080386f,0x441840f81d28],[]),
(0xbc030701860478cc20d80600cf5409,[0x1ac584c70394f,0xed6182b72140,0xaf2292358440,0x2659c0c4394d,0x10491c241865,0x2278c09638aa,0x1a75982c03948,0xa7b0825986d,0x1a7584cc03948,0x1800a9cd798e3,0x1405bccc289a4],[0x41ee6b16a4a0c7214430049d80255,0x41c731483101ea620295b41340651,0x41c0310a311dea0a5885b41340a45,0x41ee6b16a4a0e629062080b105101]),
(0xbc09070186046ccc20780600eddc20,[0x2f129250106c,0x1e510c8a4ac20,0x417958a48064,0x6a63ceb115a1,0x1e51106a4ac20,0x60731226bc27,0x412254f00cb0],[]),
(0xb809070180c46cc1a31846030ddc20,[0x222be041a540,0x148580c7141a1,0x1435bcec095a2,0x642a580139e1,0x1ca03204698a7,0xa403e026242a],[]),
(0xb821070183043cc62079060067f0c0,[0x414c1e30288e,0x644be022a820,0x2253e040246c,0x411a92f03090,0xed618ae5200b,0x838254203c28,0x920c222c1e8,0x22541861b804,0x100a4ce1a044,0x3225650bd02],[0x41ee6b16a4a04101cc520cad45205,0x41ee6b16a4a0e629062080b2c8245,0x41ee6b16a4a0e628c41010b30824c,0x298223c683412b395a103850882c4,0x41ee6b16a4a0c71148100cb248644]),
(0xb8030701860478cc20d81600cf5409,[0x654be040a840,0x434c1e572880,0x854c1e302848,0xa7b0826986b,0x1407ac44618ad,0x1a73310e5840a,0x1048904718a3,0x9195d07a041,0x1a732dc85040c,0x448292503c66,0x34882f830ae,0xa04902f82c68,0x1491158f82c64,0x1a762dc03202a],[0x41ee6b16a4a041398a400cad8520a,0x41ee6b16a4a0413988500cadc520c,0x292c1b9107ac4139885034adc5212,0x292c1b9107ac41398a4034ad85214,0x41ee6b16a4a0c720c41014b2c8246,0x41ee6b16a4a0e629062080b34824c,0x41e86ad8a4b8e6188a4080b348252,0x41ee6b16a4a0e629062080b3c8254,0x254e6b16f820a019022398b2c8258,0x41ee6b16a4a0c72144100cb288650,0x41e86ad8a4b8c71048500cb288a44]),
(0xb821046180c58cc1ac1900cc06431e,[0xe20be0628149,0x414c1e6428e0,0x4f3840532d2a,0x1203c0a13204e,0x1405bc6c119a1,0x224bd0532c07,0x2712546041e5,0x148580640c1a2],[0x41cd1a58b520a403c473047044225]),
(0xa0670e030c383061b80f30f1863300,[0x41699c8780e5,0x1641be0c10141,0x1a6414414bce0,0x107119cd02425,0x1a831c41038a9,0x8b1be0a10181,0x22334e87b8a0,0x223356f40ca7,0x835be0a13981],[]),
(0xb0a10461981c0ec00389c6c061cc1e,[0x1a323107714c0,0x188194c4700ed,0x6432187815a0,0x1a419dc8600a6,0x643b105339a0,0x1a7218ac43c60],[0x250a2c18d33d632044e01c06c0855])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_51 : OK 16 L17.flatten (d16_0_51.map (fun x => x.1)) := bat_ok (by decide) d16_0_51 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_52 : List (ℕ × List ℕ × List ℕ) := [
(0xb081058183043cc6287c0300663fc0,[0xcd2b107581ca,0x20f1896448141,0x414c1e40286e,0x8313e0a4ac20,0x417a54364087,0xc56b9403c188,0x417a92464060,0xc56b9683c00c],[]),
(0xb009070186046ccc20f846006ddc20,[0xa20906f50130,0x224c1e572880,0x1f0229220142b,0x414be04028a3,0x707012241427,0x12228403239f0,0x20f2896a0b089],[0x41ee6b16a4a0e629061008b248243,0x41ee6b16a4a0e629062080b288251]),
(0xa0230701861c1ac08c0e0780c315a9,[0x10c218ed838a0,0x1421be0b61120,0x16a4be0201061,0x8e3310d800e2,0x8e398106890c,0x6958820839ea,0x20c008e6511c3,0x1a72a18603881],[]),
(0xac81058193043c67a0683f00003fc0,[0x64124ef02830,0x16d31d8a43ca0,0x1a65940c3b948,0x16a03ccd21d83,0xc56360e5a00a,0x22225107b860,0xc55b40c43947],[]),
(0x83077000781e0c0d8f054182819c20,[0x832b9e28002d,0x802b8d00a9a2,0xc369c0f624b0,0x20d3958323806,0x4008d0972de5],[]),
(0x8319700060de30360c65060a0040de,[0xc703e021b424,0xc9520640bd62,0xa4196313881,0x602150973d67,0x1207a0a312c81,0x14f1992808887,0x1a7800c173c45,0x8524221bd84,0x2203e0d498e8],[0x41ee6b16a4a0e609483100b3802a3,0x15c44bd4b63608098e01889b402a5,0x41ee6b16a4a0e629061008b4ca224]),
(0x83c170001e1f80c303c15182231409,[0x12443d4601c43,0x4733d4802485,0x4c040c47154d,0x1b0195c123002,0x1a0115d02306f,0xb538e960510,0xb6282e32607],[0x15c44bd4b31d8d00e081049b4023a,0x15cf4914b634c7820031049b4028e,0x41ee6b16a4a0e629062080b40122a,0x41ec6b96a39928188a4080b40128a,0x41e11b9ac5a88011d283147b8803a,0x41ee185ac2016a4a0473147b8808e,0x41ee6b16a4a0e629062080b44820a,0x3dca5b6073144142483030604820e,0x3dcd5aa07104c520d09030604821a,0x41ee6b16a4a0e629062080b48822a,0x41ec6b96a39928188a4080b48828a,0x41cd629e510483424c702c5f0920a]),
(0x81e158000f0fc2618780f0f1860cc0,[0x4b0b9e8680f0,0x226c1e47006b,0x225be03411a7,0x4172c6d43e07,0x149700e861970,0x10758549115cf,0xe85b9e14944a,0x41834eb1bdc4,0x1075b9e24802a,0x161708e883d2d,0x1b0100645b02e,0xb3b92a14101,0x417ac8d44007,0x226bdc71a164,0xe802c224b9ea,0x4d804645bc0e,0x12a4016e340e5,0x1f0134645b02e],[0x41ee6b16520c4a48408398b6040d1,0x41e65b94520c4c6840941c8945411,0x41ee6b16a4948310408398b7ca501,0x41ee6b16941cc520c41028b84a700,0x41ee6b16a49cc520c41020b88b500,0x41ee6b16a49cc520c41020b90b900]),
(0xbc010119e003509c0a8380747190f8,[0xe84be0500c8a,0x1242a0c03ae0f,0x16d5002279989,0xe5241e870d20,0x10f3a8891acac,0x18a181e812ce1,0xe541060839e9,0x11394c30db0,0x20130cd1b96a,0x1e9221ab2a807,0x201396d830c3,0x1801a9c23b42f,0x14462ce86a5e1,0x1ea4312b3b403,0x10f3954c22c69,0xe82a4607aa04,0x3839070b0a2,0x16a0350f0b122,0x10d3bc8952cac,0x1e04258a23567,0xd32dc24b024,0x1f03a1241acaa,0x741583239f0,0x581cc41b928,0x1894114b2b5e7,0x220396d830c3,0x416814c30d6e,0x220394c83466,0x41030cd1b96a,0xe543e041b92c,0x18a5802278da8],[0x41ee6b16a4a0e610c05204a700531,0x41ee6b16a4a0e629062080b500895,0x41ee6b16a4a0e610c05204b081131,0x41ee6b16a4a0e629061008b5c3848,0x3a0a7986d414895b04101c7584c88,0x41ee6b16a4a0e629061008b685340,0x41ee6b16a4a0e629061008b6c5848,0x41e61a0892896a3b5810388706054,0x41e2338ac40c8a4ace10345046848,0x106e81d285a9862b44103c83c7048,0x41ee6b16a4a0e629062080b708285,0x41ee6b16a4a0e629062080b748341,0x41ee6b16a4a0e629062080b788381,0x10e2316a4bce6188256c0ac08481,0x41ee6b16a4a0e629062080b808489,0x41ee6b16a4a0e629062080b8c8581]),
(0xb0c11c0606101903700601e2af5409,[0x22595c37aa00,0x2032a9620b880,0x4322d50038af,0xc161c0b6b9e9,0x160784c71b985,0xb790a23406c],[]),
(0xb0c11c0606101903602601e2af5409,[0x5022963438a0,0x1c412d5032060,0x1e86180b208ed,0x2032a9620b880,0x10f590ec134c5,0x1c41206a58206,0x501ad44720a0],[0x41c0495ac79ccb184825203b4848a,0x240122df02a9ac12067338a5c8c88]),
(0xb0071c061810610a7000378a819cf8,[0x20432965038e8,0x643ad50038af,0x2053a9641b8c0,0x863958f8016a,0x6429dd07ad40,0xc7b4860a0e2,0x838140b3bdca,0x41035c960d0f],[]),
(0xa0390701831c0ec80c0d06c061cc1e,[0x10c31c83801ae,0x833354c3bc08,0xaa7ad2218024,0x225a405539f0,0x1141ea72d89,0xaa5bd2218024],[]),
(0x8319700060d470360c65360a00401e,[0x126020640bd42,0x2233e0769408],[0x41ee6b16a4a0e609483100b5412a0]),
(0xa0990581831c0ee0060c03c0780cde,[0x18829864801ae,0xa61b10d53880,0x64435672bc06,0x1477ad2218024,0xc54360e1b004,0x83699ec2a808,0x4958407839ea],[]),
(0xb0191c0600d181286200c63a66701e,[0x22818a75bd40,0x41514c76be00,0xc209d8f8016a,0x16503e0219c24],[]),
(0x8307700078141c0d8f054182819c20,[0xa411623382d,0xcd21d4883005,0x1474196c2412d,0xcd21d50430af,0x1f06958720cce],[0x41ee3958d52c83320410247b0028b,0x41ee6b16a398a418809404b4002a9,0x41ee6b16a4a0e629062080b581289,0x2990311677b9096946100856412a8]),
(0xb0191c0618100d09e200c63a66701e,[0xe20c1eb500c5,0xa84b9a48006a,0x2229dd07ad40,0x4132d50038ef,0xe2341e10156a,0x225c1e7714c0],[]),
(0xb8070e010cc8f198418c30f79e0000,[0x2230d6f230a0,0xcf2142252c60,0x2263ceb215a3,0x225bd0c281a6,0xc523e0a10061,0x222158f32c60],[]),
(0x83c1700018d510cc03617030ec5020,[0x1846c0c25002e,0x10a325a43b80b,0x2223e0568c06,0xc579022401a9,0xc80d4b11dc1],[0x41ee6b16a105282900730cb581229,0x250723d4c2996d8386100897012a8]),
(0xb0990581931c0ec0060b07c8600cde,[0x833bccd5818a,0x18419cc5781aa,0x1ea12d8701029,0x83381a55a0ca,0x16f51d2220023,0x4a0be0960167,0x1872354f30465,0x16a3be011a444],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_52 : OK 16 L17.flatten (d16_0_52.map (fun x => x.1)) := bat_ok (by decide) d16_0_52 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_53 : List (ℕ × List ℕ × List ℕ) := [
(0x8c6146018317c099807030c1e7b300,[0xa64b9e238028,0xc92b968080e2,0xc5725480ace2,0xc53a54b0bd0e,0x226c1e372480,0xc57a54b12001,0x227b526238a3,0xc54254b73ce0,0x6403d8a13561,0x107599802b949,0x1262b9e240027,0xc9714223bc08,0xa62da343c87,0x107725802ae06,0x107700a662930,0x1a400c2263e0a,0x1f00b52e1b044],[0x41ee6b16a4948838c41018b643013,0x41ea49dcc20c41014c85b458c4505,0x34e4339307840a595031309904614,0x258a5b9b078c452040732033c4630]),
(0xa0990581931c0ee0060b03c0618cde,[0x8331d8d43ca0,0x16c53e0220023,0x1a431d8343ca0,0x646354f31c05,0x16052487821e2,0x224c1ea73160,0xec2354f30c05,0x10c29864701b0,0x644356733c05,0x2a5be0223123,0xc52218d03867,0x1a541864730e0,0x160524870a1e2],[]),
(0xb0611c0603100d21e80300f8663fc0,[0x6412d500202f,0x16a2402203868,0x22810e01bd4b,0x201509043ac6e,0x645002243e0d,0x16d430c51bd24,0x1074b9a6800aa,0xc5681097b987,0x1a07b0e5224c3],[0x250c6adf072867314810089480c8c,0x1c4322df02a9cd62501018ad08494,0x248532df03a9cd60c4102097ca490]),
(0xa00f070181dc62c20c0e06330c50f8,[0x1a71218603823,0x18839822801ae,0x1eb50c89080a2,0xaa4be041b160,0x188398628342e,0x2200cc85b4ea,0x223b40c1bcc8,0x14b78c89080a2,0x18b53e0411401,0x4140ccd03ceb,0x854c1ea0316e],[0x31433c0882bc414b40b33857c5809]),
(0x878160183c330c1e0783f3f1860000,[0x41838c46006b,0xc41c1e5081a2,0xa61110083c23,0x6433430038af,0x500b8c46006b],[]),
(0xb0c11c0600d0610a608601b2eddc20,[0x2250c8503e0d,0x41810655bd40,0x450c1eb50083,0x2412d50620af,0x440958f50170],[0x24011194c19d702b5c443c4e88429]),
(0xa0990581931c0ee0060b03c0780cde,[0x10c29883801ae,0x16a79c4920023,0x2a78969640e0,0x834356733c05,0x16753d2218024,0x1ea384834b162,0x1882988d8006e,0xeb524800a1e2,0x224c1ea0316e],[0x41e76390b4b4c520c410285cc5803]),
(0x831970007814700f8c653032667000,[0x22780a43386d,0x412b8f023403,0x642bd6912001,0xc76bd8812401,0x647154b0a402,0x20115b021dcf,0x14072dac22203,0x41794c71c004,0x2013dc369487,0xcd81d4c0a002,0x1095006463d66,0x20f3898d0b8c5,0x602150973d62,0x20834a233dc7,0x1106982262cea,0x20114c723e0e,0xc77b52813001,0xf094c722443,0x95208333d6c],[0x35d003caa088cb48c8861c6183205,0x41e232928290eb1b1c10345444027,0x41e0118a46ac690b147438a9040a5,0x1da8809e12180e52ca36248284125,0x9f01a54d215cc598e102053c5007,0x41e0498a46ac620b147438a885085]),
(0x8a21406060e633000c65360a06701e,[0xd0131a703828,0x18d11c0533830,0x20f135063a801,0x4609d0c7820d,0x22831a7414c0],[]),
(0xb061160603140d01d81300c1e7bfc0,[0xc5425ac73ce0,0x411ad504b88f,0xc96140b3b9e8,0xc549dec73568,0xc92b1c8780eb,0x4b0c1e470069,0x22241eb52460,0xa6431c902ced,0x2b8098473c69,0xa961a075b90f],[0x14875a18d50c49784068383e42511,0x20e46954b6040680c497b83e44511,0x296c6b90730c410148f4c04004d01,0x41ed7296941cc3114810303248d00,0x398b3a8cd4148f48c41040400a510]),
(0xb0191c0600d141307001c63a66701e,[0x41798a76c160,0x1622be0761820,0x41818a703d6a,0xe2584062a9f0,0x223c1eb514c0,0x2b7886534187],[]),
(0xb0610e018c182e859098430163ade0,[0x820c1ea70169,0x440adc95020f,0x41241eb70149,0x2091396419c20,0x228106e5012b,0x6743609601c6,0x8b1293001c2f,0x22241ea70169,0x8112dc951e0f,0x41225e080d6e,0x1860354519de8,0x4122dc97820a,0x418254b70083,0x1a83b12e28c06,0x1ac019c879c65],[0x3dca399682c1841a441034344a248]),
(0xb0310e0186181e83941a0180f3e1f8,[0x620acc97820a,0x430c1ea30169,0x2031254b70026,0x434996173e00,0x430a54b70206,0x2280d065a5ca,0x4395ac5bd0a,0x233093002dcf,0x301a54b71c46,0x4148da65bdd0,0x18d4008573ce6,0x8561dea6ac08,0x1a801cce2b124,0x435840f49950,0x1c03258d19d10,0x411a8ce7b20b,0x853b16a43c0d],[0x41ee6b16a4a0e62904100cb9c81a8]),
(0x8239700060fe000e0c65360a06701e,[0x47098af601b0,0x413c1e6021ac,0x10d03e02204c3,0x223be06021a5,0x206131a743820,0x463c1e1021ac,0x470b590780c5,0x640154b6a5cf,0x22620e603e09,0x1605392361490,0x32154b7b92d],[0x41e17358b52507314831009a84183]),
(0xb0610e018c182e86181c0301662f06,[0x4122dc97820a,0x22511805b9f0,0x225a93078085,0x228254b71487,0x50090ee5812a,0x225a9247ba05,0x4153e042b96c,0x4322dc95020f,0x130710e202c23,0x41810ee5312b,0x14b03e0430465,0x22810aa73d69,0x22241ea73169],[0x41ee6b16a4a0e629023100b940853]),
(0xb301106604d181304398063a66701e,[0x22341e751560,0xe20c1eb280ca,0x413a9e02b4d0,0xe612d507b820,0x412be076196d,0x2071296603825,0x415be07614c0,0x413c1eb2b0ca,0x41794ca6c0ec,0x2070a9661b845,0x47098aa5820f,0x644b5c062905,0x9620837b9ab],[0x14875a18d4bcd070c410283e41213,0x3143599ae81d251040443c5544151]),
(0xb019118610d601c04e00c3ce060cde,[0x4151d0903e0d,0x225be0901d0c,0x1220c1eb50107,0x1220a0ea7820b,0x1090ad501b84f,0x2259d107a92c,0x4153e093ad0d,0x414a0ea7b60b,0x224c1eb53107,0x415be0961d03,0x2090a9682b847,0x22441e901d6a,0x4151d096be05,0xc5680643b98a,0x83600a65b9af,0x20788ed4a98b],[0x20ea730cb4c1e3114810345401243,0x41ee6b16a4a0e520c41018b984143,0x41ea639664a0e520c410345404c03]),
(0xb0c11c0601d0610c608601b2eddc20,[0x2250c856be00,0xb01296403823,0x415be0560c80,0xa412d507b820,0xa20906a7820b,0x41241e500d6a,0x18d1bd2711801,0x2045150e12c01,0x902a96172040,0x16d4b0c70bd02,0xe04986c73da8,0x412c1eb1b08a],[0x8e919001619c552db043c2704451])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_53 : OK 16 L17.flatten (d16_0_53.map (fun x => x.1)) := bat_ok (by decide) d16_0_53 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_54 : List (ℕ × List ℕ × List ℕ) := [
(0x8f014038781e0f0c0c044182819cf8,[0x8f3150a3ac0d,0x203730ad09c02,0xc7691802a20f,0x2260d0972c10,0x1485a48f09802,0x2270d4b8240c,0x1589281b14e,0x1e42996a3a00d,0x2010d098316e,0x1a03958333a0f,0xcf391282a80d,0xac80cc70a5ae,0x892bce6521ab,0x1e05112831d65,0x10a4accf09002,0xb428417b924,0x14743c2b21526,0x85699c07aa07,0x1060ccd114ee,0x2001b8e5611a2,0x76986c7a605,0x2070d4b8244c,0x120520413316f,0x70638ed11401,0x56906e7ae07,0x1a029dc37b204,0x1a081dc560c86,0x1663bc85429a9,0x415a5c353008,0x220316970d10,0x103b4a4638c3],[0x41ee289ac5a92821cc100cb6c0554,0x41e01198a6ac693a1c5204a9018a1,0x1da8809653100e1b12f0a88281921,0x41e6101ab628e81a5c5204a903209,0x1da2820c45946c0392f0a88283409,0x41ea488e6730a45a0610345844154,0x41e24a9cc39968290610345844454,0x388a2a58233c6d81d6102079c4550,0x41ea5a4c57308341c410345805144,0x29092add0389e6191a10302fc5320,0x41e95a9cc3150720c410345805414,0x290b2a4e274064799a10302fc5488,0x10628198a6aca93a1c103c7f45504,0x41ee6b16a4a0e629062080ba080a9,0x41ee6b16a4a0e629062080ba480c9,0x41ec6b9285a8a439862080ba08229,0x41ec6b9285a8a439862080ba48231,0x41ee6b16a4a0e629062080ba888a1,0x41ec6b9285a8a439862080ba8a209]),
(0x8c1943806318f301b014030e060cde,[0x4d0c1e83812e,0x416a5c778208,0x20d11d090302e,0x226c1e872927,0x1b009d092b04e,0x226c1e83812e,0xe87404d62425,0x416a5c742e0f,0x2076392d30805,0x223b5604bdd0,0x1a9120f07b020,0x1a90a0f07b043,0xe0838c50ad82,0x12d820e203c2c,0xa05988373147,0x22435404b9f0,0xa6601c722e03,0x22825cd43ce0,0xa22d0f28866,0xe0838a66ad82,0x60510c54316f,0x226a5d0400ef,0xa65806473147,0x224c1ed03907,0x4d0a5c74020f,0x2c825c7434a3,0x64500a64316f,0xb2a8ee184c4],[0x34e43394b2a1810260313c9901984,0x20ea49a0b639a31040523c5c42443,0x41ec6b94941cc520c4102cb602603,0x41e95a9cc41cc520c410345905403,0x41e64394d3b16520c41024118b880]),
(0xb30110e600d181304398063a66701e,[0x413c1e650165,0x223c1eb530c5,0x223aca03320f,0xe20c1e62816a,0x5634640a922,0x22398aa7820b,0x120620645b9af,0x22818a703d4b,0xf00a9661b845,0x83700aa4b608,0x14b814c171c43,0xe612d500382f,0x47098aa7820b,0x51a98d8088e,0x275892c815e6,0x207118ab53820,0x413a9e0834c5,0x22780e66296d,0x1804b56f20903],[0x29225a18d3bc907040619441c1151,0x20e46954b3412f704031303e41213,0x292459d8d43cd070c410144181813,0x41ee5a9282b083104063b49688511]),
(0x8f0143806315c3018184c038603fc0,[0x646bd880a402,0x416bdca22c03,0xed205907b862,0xe00c16e19844,0xe8024a623163,0x201356a239f0,0x32352813d90,0xd1902243e0c,0x220356a23dc3],[0x1ca9810cc72de100c485344b4014d,0x1ca4825cb331e1021431344b40447,0x10628194c5b5e1015274387f40545,0x41c1681274198f508832ac3a88055]),
(0x8f0140e060d473300061360a06701e,[0x1a611d0f82820,0x185800640a5c2,0xa86260312c81,0x4d304083b1f0,0xe879841581aa,0x837154b62410,0x60710ac5260b,0xd39822541ee,0x1073356a101e1,0x110030c2205a3,0x2a42da649de3,0x1a0099907b847],[0x41e04998a6ace871483104a881885,0x290b2a447741e6604032342fc44a1]),
(0xb30110e618100d09c398063a66701e,[0x2020a966700e5,0x145838e220023,0xe20c1eb500c5,0xe2098aa5820f,0x64715098340a,0x4132d507b8e0,0x41398aa7820b,0x4181dc53014b,0x201388655b946,0x22541e672ce5,0x2232d507b8e8,0xe1118aa7b60b,0xe1141e653165,0x10c0356f224c3,0x1c5800640a542,0x646a5454380c,0x64035c562548,0x10c4b56f21803,0x105539a382481,0x83700aa4b608,0x413c1eb280ca,0x225400e3aca6,0x4181dc55bd46,0x604b5c4428ac],[0x34ee52d0c824c52040313c9802503,0x31475a1ae824c52040313c52c4113]),
(0x8a6146004f27c30001f0f001e78cc0,[0xc54254b63ce0,0x432040d4be0c,0xa603d0b1a544,0xc53a54b1bd0c,0x44184107b589,0x41235900386f,0xc2a464408c7],[]),
(0x8a21406060de33300061360a06701e,[0x2094314410061,0x1054b16410061,0x2279d066c005,0x10e810ca62c03,0xa04b1e11b444],[]),
(0xb181181e0c103007e063c3c7ff8000,[0x90199c22802b,0x86194415820f,0x221c00e2a886,0x8332c50038af,0xc51c1eb10081,0x64095d032c4f,0x7028564138c9,0x412c1a01a8c4,0xa6241eb13061,0x7621495b9af,0x64341eb100a1,0x65218415b60f,0x1497002243607,0x41838c44806a,0xa6780646896c],[0x41ee2b58b5250730c41010120a40c]),
(0xb30110e600d141304198063a66701e,[0x41329670160d,0x22594d0028ec,0xe20c1e62816a,0x207114cb53820,0x2073296171440,0x16a285d011867],[0x2d22428c579c8d7040c1c04c40551,0x2d22521ae81c862840363c4c48511]),
(0x8a094018781e0f0c0c044182819cf8,[0x10a4acc0091e2,0x1c81416a61020,0x862be0a6a007,0x1a539060839e6,0x14c808c072501,0xed29860831e4,0x225a5c353008],[]),
(0x8239700060de30360c65360a00401e,[0xc9020640bd42,0x226be062a0e0,0xa601c6413dc1,0x4179d066c005,0x644280b7b926],[]),
(0x820f7000781e0c0d8f054182819c20,[0x12443d4238026,0x1a729860831e4,0x802b8d00a9a2,0x8c3400a6b907,0x2010d4b2b92f,0xed3158020e0f,0xe06986f624b0,0x1605392180c4c,0xf28cc70a5a2],[0x41ee6b16a398a418809404b4802a9,0x41ee6b0414a0e62900b50cba040a9,0x41ee6b0414a0c72900b50cba440c9,0x41ca635eb290e64a04100c63842a8,0x348f5a125838c753061008a6482a8,0x41ee6b16a4a0e629061008bac84c8]),
(0x8289700018df80cc03617030ec5020,[0x41234d07b005,0x412be04019a3,0x2094116670145,0x4d28403831e4,0x417b4c02b083,0x1c65219020169,0x128010e673d45],[0x3e0e3090460da92a8e102c4f4802b]),
(0x8a614601831bc099807030c1e7b300,[0xa64b9e238028,0xc92b968080e2,0xa63a54b0bd0e,0xc503d0b12541,0x417b4c91b804,0x1267142243c07,0x411b4a9239f0,0xa42e0c310e5,0x2092b8223b4c8,0x836c1e10284c,0x227806d34085,0x22034c923dd0,0x933841434a7,0x1c02a422434c7,0x4d0048373e09,0xa64254b73c07],[0x60f7358b5250731483100bb04530,0x41ee6b16a49cc520c41020bb45500,0x41ea5a5cc3148101d0313459c5504,0x41ec6b9095148b3040311cb64a013]),
(0x80f970006318f039b074330e00001e,[0x413bdc6680a9,0xa63bd6410061,0x128781a11c044,0xf11d0929026,0x4179d0d30125,0x13892d741e6,0xa6391cb1a80f,0xc519d4b7b881,0x224b4103b90f,0xa60388b09d42,0x413b92d341e5],[0x2da64a98f441c100c4521c4a4414c]),
(0x83e170000f1bc0e181f030c1860cc0,[0x1093bd66100a1,0x22781a33c088,0x1072a54b7b8c1,0x8303e02285a6,0x227b50923803,0xc5029271ad04,0x693bc222b506,0xe8038cb12541,0x1402ac6c440c7,0x1ee49da15c048,0x1077254b11801,0xc5500e82256c,0x220350923dd0,0x1eb395ca33109],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_54 : OK 16 L17.flatten (d16_0_54.map (fun x => x.1)) := bat_ok (by decide) d16_0_54 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_55 : List (ℕ × List ℕ × List ℕ) := [
(0x82397000781e300f8c653032667000,[0x412bdc468067,0x1e2094c7181a4,0x642b92b12801,0x417960d1b8e4,0x450bdc43806d,0xe6781a244029,0x1a2384102b8cf,0x413b465339f0,0x1095006463d66,0x227160d21c03,0x14802ccc1a604,0xa27840d1b8e4,0x837154b12401,0x1485a60c19804,0x604916a7b905,0x223be0828ccd,0x642bd6012121],[0x41ec6b96a20ce612501014b4c0227,0x41ee6b0414a0e602d4520cba840a5,0x41cd629eb105280148730c63c4225,0x156e2311031de950c410345bc5320]),
(0x8a614601831bc09980703c01e7b300,[0x490bdc6180ad,0x224bc642c1a6,0x1e148864281a6,0xe0520a663970,0x411a60d2b88f,0x647b56013121,0x227a406238a3,0x411b4107b889,0x1a21a6007b881,0x414b464741e0,0x12f08883301a5,0x11388d34125,0xa42e0c290e6,0xc5580e84b94f,0xb2a92f390c8],[0x392b6b1e68288100c474142383141,0x41ea49d8e31483104085b45cc420d,0x3148735e95840311487340860450c,0x41ca634c723d61025031146505444]),
(0x80f970006311f039b074330e00001e,[0xc72bdc218024,0xc579d430ac82,0xc53bdc218024,0xe6794030ac82,0xa619d4b7b881,0xc579da11b844,0x12f4002219da4,0xe02bc64124c1,0x531d4b13881,0x1601998a3b885,0xa61ade70388a,0xa679c0412c61,0x416a5c079e08,0xe833c640a4a2,0x835a8e6600a8,0x1a88012263c2a,0xa671d4b08c02,0x64028eb614c8,0xa1ad0c34085,0x20671d4b10ca1],[0x41e74a8cd5a1cc20c410145b84093,0x3a06431eb49d41014831349bc414c,0x392c6ad443a0af30403140238a450]),
(0x786079bf00c3c1f87e30301860000,[0x43090c5501c9,0x22191c6500a9,0xc1115c344087,0x641394933c25,0x2230d07228ae,0x149100e823023,0x1075016c13521,0x22314643a5c8,0xc50b90023443,0x14890719944,0x203894929106,0x4b4850721543,0x1623852a28d06,0x1c61941013481,0x64139402bc26,0xc20948e40067,0xa61390723423,0x12a40022590ec,0x107480226154b,0x8313cae4c02a],[0x3dab540a100c48498ee2306440415,0x3dab5418100c4941cc47146442415]),
(0xb0391c0618100d01e200c63a66701e,[0x105235c962860,0x2232d507b8e0,0x64695097b980,0x16a119d002027,0xab780221b8e4,0x644b1c86ac05,0xf5b027194c4],[]),
(0x89e158010f1fc2618000f0f1860cc0,[0xc55bd48180e4,0x417ada33c088,0xab3982f51109,0xe05a12a0b8c2,0x227806d3c088,0x647802d2c046,0xf42c2230ce5],[]),
(0xb0891c0606100d01e08601b2eddc20,[0x14b111d02a020,0x642bd426802c,0x412ad507b880,0x412a9701b880,0x10649e0e62c0d,0xa12098f50d70,0xa22040a58e0f,0x1a060d092a8ef],[0x1c4322df02a9ac4a0c1038ad00c98,0x35c050d69440850b1e231c4d44429,0x3dc3105008248c29da65a840c8489,0x3dc230ce58248c5a1a10284308498]),
(0x83e170004f17c0e181f0f001860cc0,[0x4f0a5a440067,0x1074bd65128c1,0x227a5a33c088,0x1283bd66080a2,0x834bc4133405,0x1077a4a60ac02,0x417806d44087,0x1070254b094c2,0x8303e0d30445,0xa60254b21d03,0x1eb424c508ce2,0x16f2a4e8204c3,0x125798233ac88,0x10379d212ac46,0x2f4944343487,0x8748de233425,0x12d23ca609c62,0x12d13d0719424,0x641352f83020],[0x360b3b1ea48c41038a8218a1c0505,0x41ee6b14941cc520c4102cb90083c,0x41ec6b949414873040312cb9020c3,0x292c7aced838a820c41018a1c5050]),
(0x5a31131c21046d3198e98e000c5020,[0x221a90749a00,0x223214700e04,0x642a5027802c,0x207518620202d,0x4151870020ee],[]),
(0xbc010139e007509c0b0380347180f8,[0xe5410700392f,0x415b46c33940,0xe5490700390f,0x416346b71940,0x12541070018ef,0x362ce812541,0xa0241e9720e6,0x20519cce49028,0xb048c8733901,0x10f3a58a22c05,0x10f49d6a23005,0x18a0ace86bc62,0x14b0b12813c6d],[0x41ee6b16a4a0e610c052049fc0295,0x41ee6b16a4a0e61040520ca280345,0x41ee6b16a4a0e610c05204a380495,0x41e66ad8a3a12e10c05204a380895,0x3a0a7986d4148962c4101c7640c94,0x3dcd2a18b524e6188100907248095,0x3dcd2a18b524e6104101907208145]),
(0xbc0101e1e0074091886230c59600de,[0x835b4ac03946,0x1a5230ce5806a,0x64634ab71940,0x64615ab0194e,0x413a5d079808,0x849d6a13cb0,0x10903e0251c2b,0x83595ac83946,0x107781226402a,0x228012833cee,0x41800e933d0e,0x1405b12829de4,0x83595ac33940,0x1f0488a70b906,0x10049d6a0b1e2,0x14c1ace823cad,0x18a02ce8215ed,0x6b515a441989,0x832b0ce5360b,0x1e80258a11d61],[0x41ee2156a424e21b5810188240354,0x3dc5518833ad024c18103442c8154]),
(0xbc010139e006509c0b0380347380f8,[0x415b46c03946,0x1a36082b71940,0x18a6acef12001,0x4160dab0194e,0x226346b0194e,0x10f3a58a22c05,0x58110733d2e,0x8549cd04380f,0x16a00de813121,0x1405b12813c6d,0xe8781255408c,0xa4041e73250e,0x10f49d6a2b004,0x1e0521a74918b,0x4160dab71950],[0x102081c682a9865b5e24b87cc0295,0x41ee2156a424203886d6188200315,0x41ee2154b4a0203886d6188280495,0x1020820672a9865b5e24b87c80895,0x3a0a7986d4148962c4101c7680c94,0x39877ad4820ca249a010342c48207,0x2980790a80b4c311e0b4b85688285,0x2980788666a0814960b3b85348305]),
(0xbc0101e1e0064091886230c59e00de,[0x64615ab0194e,0x1a55918333940,0x16a2b12823c03,0x64595ac33940,0x83a58a815e2,0x83634ab0194e,0x2249cd04380f,0x2011cd0425cf,0x12d78022518eb,0x10d79d6c10141,0x22800e973d06,0x10f49d6a13001,0x128780e15c04a],[0x41ee6350720c205a9261149141245,0x31478250b20ca2784066b84fc5c01]),
(0x5a19178400c731781e60f330003300,[0x107298227020a,0x2062a1a250027,0xc5821a250027,0x834818f38968],[]),
(0xa281118603100d21ce1800f9e03fc0,[0x83141eb53020,0x4121e0a7b860,0xf05386228026,0x6413d470b40b],[]),
(0xa221106600d181284398063a66701e,[0xc20c1eb530e0,0xc712d507b820,0x2279d862c160,0x1f05890608187,0x223980b5320f,0x41341ec53567],[0x3e023a88332d2573581020b248807,0x41ee6b16a4a0e629062080bb88825,0x2001229f06ac6971582398a108c05]),
(0xbc010139e002509c0b0380747380f8,[0x1a35882c03946,0x2260dab71940,0x226346b71940,0x2258dac03946,0x1e849d6a23005,0x1a83bc0952c8c,0x1e74258a23405,0x1a3130c152dc0,0x20d3392411c01,0x14c02cef13503,0xa43a5d079808,0x10778124540ac,0x8501cd07a5c8,0x85041e831d2e,0x1445b12869de1,0x10079d6a22585,0x109780e4540ab,0x14b0312f13503],[0x41ee6b16a4a0e629062080bbc1149,0x218178c4a218a03b6095b89381341,0xccd7a1624c18a395c10101745c08,0xc8f525c281907595810341807028]),
(0xa221106618100d09c398063a66701e,[0x2232d507b8e0,0xe6141eb0302a,0x10c6a4cf22c03,0x223ad507b8c0,0x836a5454380c,0xe23040f8156a,0x20f31d0c0a562,0x1f031d0c0ada2,0x413a9702b8c0,0x1884b56f19804,0x20f32c41600e8,0x8831c43246b,0x834b5c562808],[0x41ee6b16a4a0e629062080bc080a5,0x41ee6b16a4a0e629062080bc48825,0x3e003a88332c2573589120b288845,0x41ee6b16a4a0e629061008bc88864,0x2001229f06b047315634b8a048c05,0x2043229f06b12731561038a448c44])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_55 : OK 16 L17.flatten (d16_0_55.map (fun x => x.1)) := bat_ok (by decide) d16_0_55 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_56 : List (ℕ × List ℕ × List ℕ) := [
(0xbc010139e007509c0b0340347180f8,[0x2053906971900,0xb04906733900,0x6a0312812ce1,0xe5490707b900,0x1074954f83083,0x17086662e0d,0xe5410707b920,0x12541070798e0,0x1435b12f09d02,0xa6350f11161,0x2051a5c639008,0x1283954f82c83,0x227198d1ac10,0x413396d1b010,0x1074bc60530a4,0x10079d6c28d49],[0x41c03a12608c851358f52c37c80c5,0x41c13a506208a01b58f52c3a48145,0x41c53a50620c201358f52c37c8185]),
(0xa0e11c0603100d21e80300f9e03fc0,[0x6413e0b3b020,0x838098b53c01,0x64509a783c01],[]),
(0xa0391c0600d181286200c63a66701e,[0x418198b53c07,0x4151da533c10,0x41341eb01d8a,0x1cc5a0f0224c3,0xc23c1e153160,0x1cc5a00382486],[0x2001229f02ac6973582398a048c05]),
(0xa0391c0618100d09e200c63a66701e,[0xc7141eb53020,0x223a9702b8c0,0x2232d507b8e0,0x16a119d03a020,0x107624d06a963,0x165780411b8e4,0x1a063d2339486,0x2011dca7960b,0x12681d0c0b56a,0x16a309103b801,0x4131c0a7960b,0x64401ac73d2b,0x9720a48346a,0x83681092b98f,0x3225ed430ae,0x64025ed730a8],[0x240122df02a84873583398a5c04a5,0x2446629f06ace87148100c83c2407,0x31475a1ae20cc51260103c5044407,0x3143599ae1048801e054bc5204425,0x3143599ae1050401e054bc51c4445,0x41e9729ac41cc520c4102c2e86403,0x2001229f02b047335634b8a108c05,0x2043229f02ace973581018a448c44,0x41ee6b16a4a0e628c41010bd08d40,0x300e4a02411d6a30e056bc82ca405]),
(0xbc0101e1e0024c91886331c59e001e,[0x836adc66140a,0x64715ac82c06,0x223a1d04940f,0x835b0c56b80a,0x1e941d6a0b402,0x14d62cef1a404,0x607198d82c85,0xa6ace9621e4,0x2249cd07b808,0x41424b079807,0x14b6b12f22003,0x1e83a58a12c01,0x836b0ce5940a,0x6462dc56980a,0x64315ab73010,0x1d02802221cc3,0x35b4a66388a,0x1125d0798e8,0xa6700640ae02,0xeb5350f1b124,0xae300640b202,0x10718e12a444,0x10714e232024,0x103152172044,0xd0700221a4a4,0x1a852cef1a584,0x1895350f22ce3],[0x102680ce8629a0789255b88000295,0x10261c0e8531af009255b88000325,0x14483400778c244a9ae62c5280495,0x1448818071bc29229ae62c5280525,0x41ee6b16a4a0e629062080bcc0585,0x14443020708de84a9ae62c5280895,0x41e66ad8a3a12e29062080bcc08c5,0x41ee6356a424e23040520cb680c91,0x144401a07185e9429ae62c5281125,0x41e65b58a41d2571062080bcc1145,0x41ee6b16a4a0e61040520cb681521,0x102f19e086b146009255b88002245,0x1449800c70bc68229ae62c5282845,0x1449040c778464429ae62c5283045,0x41e66ad8a3a12e1040520cb683841,0x41e76a8a642c8c4840313816c4033,0x41ea399cc29103104095b45704431,0x41ec6954622d074840313816c6013,0x41ec2b546591093840313816c6023,0x41e33b8cc410aa104095b45706811,0x41e371ccc220a2504095b45707021,0x41ee6b16a4a0e628c41010bdc820c,0x1ccc7a164539a980c4101416c821c,0x1ccc43d64729b048c4101416c822c,0x8b03a9e6625cb4100168c1d48245,0x8ab79d464b9888100168c1d48285,0x298379488334e282d210385708294,0x2d9040dc5225e651c4103425082c4,0x8ab3bd46725904100168c1d48305,0x29832bc88698f012d210385708324,0x2d901a1c5491ea31c410342508344,0x2d86438657a49051c410342508384,0x1cd042de46a9cc48c4101416ca20c,0x2990291e8399a312d21038570a244]),
(0xbc010139e007509c0a8380347180f8,[0x8941560399f0,0x6481cc543920,0x10929c037aa04,0x125390700190f,0xe5410707b920,0x223396d1b010,0x12821d6f2a810,0xb038c8971900,0x64494f03390f,0x1605350f09182,0x205390690190e,0xb048c870b906,0x10929d6f1a890,0xe3400b05392c,0x1003a58a2ac6f],[0x8266958a3a0604c1e45b87e00295,0x8266958a41d201c1e45b87e80345,0x41e01282b2a12e3906d61881c0895,0x314e5c10920ca2334e103c8a42854,0x3dc0110233a0c54ad506343788095,0x41c0320a708c891358f52c39080c5,0x3dc011023499053ad5063437c8145,0x41c53a4c820c201358f52c3848185]),
(0x5a31131c21046d239c698e000c5020,[0x223215000ce4,0x411a90749a00,0x2073290268c20,0x14809c061b450],[]),
(0xb281118613100d01ce1800f9e03fc0,[0x8312cef83020,0x871bd426002d,0x4122d500386f,0x6479c0d0a982,0x18d03cc921d03,0x128600a65b9af,0x83785a75a982,0x64129e783420,0xe0634c51a924],[0x398b3a8cd7a60520c41020400124c,0x31475a1ae824c100c4523c5384143]),
(0xb0e11c0613100d01e80300f9e03fc0,[0x6412cef83020,0x6411d6f53020,0x8778c016a84c,0x1e438c0262c2d],[]),
(0xb0391c0604d181306200c63a66701e,[0x1a563d2408062,0xe612d500382f,0x4151da533c10,0x14b34041700e8,0x4131c0a7960b,0x6c6902f42ca9,0xab7b0e120043,0x16d7806c0a082,0x644a0ad5818e,0x18d2806912081,0xd051d0e0ac02],[]),
(0xb0a11c0607100d01e20600f3e7fc00,[0xa41bd426802c,0x83129e503430,0x831040b2be0a,0x18d2bd2721803,0x22229702b860,0x647940d12981,0x1ab030c71bd04,0x6079041640ab,0x1a061509228e3,0x10649e0e62c0d],[0x248532df03a9ac40c4103897c0c8c,0x3143599ae104f0011054bc57c4425,0x31475a1ae316092040313c50c4443,0x31495bdcd31507204031403208c0c]),
(0xe300211888e13111c99804c39830de,[0xa7611e3829c0,0x6479cac541c0,0xcb488a0441a1,0x223220069d69,0x1096adee33002,0x1cf2b1a91a004,0x6461caf029d0,0xe578c047414c,0x413214059da9,0x12042dee0b582,0x6c714e45c1e9,0x1e3714e46a989,0x10902dee0b582,0x10b480cd6044e,0xc012d4143609,0x1ee031a921507],[0x1c83615a25260b7a0c10382fc0934,0x2483594e2729a861a0103c29c1434,0x14c850d6261e0d7912103830c3414,0x8a3691875260b7a0c10382fc4134,0x3164521a933a0578c4101c16c4930]),
(0xbc010139e007509a0a8380347180f8,[0x8a5b12809ded,0xe82a40322a0f,0x834c0a703906,0xb048c8703906,0x1253907079900,0x12541070598ef,0xa7410707b92c,0x18b5350f11001,0xa48012773d06,0x1e82258b2a807,0x417198d1ac10,0x1e83a58a22c05,0x220396d19990,0x223396d83003,0x10198e50b922,0x410198d1b970],[0x34e282d2a28c8e3218103c9741138,0x34ee8256a20ca23218103c9743058,0x41ee6b16a4a0e629061008bd45018,0x292279d0b30c85831a103841c5038,0x31478250b20ca2335c103c4fc5058,0x31428212b28c87335c103c4fc5118,0xccd7a1624c18a394810381745148,0x358941d6e20ca2341e102829c6038,0x29257a0eb20cc2831a103841c7018,0x18a24ae0a38c8e6a18103c9988528,0x18ae4c16a20ce26a18103c998a848]),
(0xe0602418a0e43141e183043998331e,[0xe96106f829c0,0xa66a1c012561,0x64624ef029d0,0x647a4ec041ca,0xc70358e12de1,0x18970064341e5,0x206a0e25c146,0x416ad4734008,0x1e960064329c5,0x1ab309c101ca8,0x224360a29c06,0xc502c286344e,0x10202d412b606,0xc50350172c4f],[0x86a2a187825e1011666b82a82445,0x1d0a60ca2825e1011666b82a83045,0x1d0a615a4825e1019631382d03444]),
(0xe0602418a0e43141e1830c0199b31e,[0x127611e3829c0,0x16d2a1c011cc1,0x647a4ec541c0,0xc512d204302d,0x8361d2f029d0,0x12723e030314e,0x1120ad52cd0,0x6c724e42c1e6,0xa05b58e13cc8,0x643be0a6240e,0x222ad20440cd],[0x2483594e27a20e519a103029c0117,0x1c41494607920c520cd5b82f80915,0x14c8384607920c5092d5b83042115,0xa1189277920c520cd5b82f84115])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_56 : OK 16 L17.flatten (d16_0_56.map (fun x => x.1)) := bat_ok (by decide) d16_0_56 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_57 : List (ℕ × List ℕ × List ℕ) := [
(0x533183c001e01c300fe7f67ce00000,[0x8531c437002d,0x433041023ce5,0x109639eb28144,0xc5390236b04e],[]),
(0xe0602418a0e13141e1870f0181b31e,[0x1cc79d2430065,0xa63adee43580,0xcb015a27202c,0x18f71d2430065,0xee63d66180a4,0xa671da0621eb,0x18e79d232ac86,0x6463e004a8ee,0x647a4ec041ca,0xc55b58e43c22,0x224360a5a406,0x18371d242c1e6,0x410360a3212b,0x1c563d664b4e3,0x1cc78cc722ca9,0x16f63883334e5,0x22034c552d09,0x10b11a0069c25,0x16a1223414b,0x1262adee0b1a2,0xc50358e12de1],[0x41ee6b16a4a0e520c41018be040f0,0x25c4514ec69a0100c4f5a08fc4831,0xd2a32cae835e4104074309284911,0x3602225ee2a9063840b1b08d05111,0x60f7358b5250731483100be87030]),
(0xb0190981931a0ee0061300c7818cde,[0x1020c1ea4816e,0x2242dd07812a,0x1020adc97820a,0x41521805b9f0,0xec190a6781aa,0x833b54f2b166,0x4142dc97820a,0xa60346471d89,0x646354f29c06,0x14f58c040b0e8,0x14b3be0820403,0x41441ea70169,0x41429c07b20b,0xec1b54f2b886,0x646b0e5028cf],[0x20cf3ae0c6a5c1014831280a045c0,0x41ee6b16a4a0e3118a1010bd88644]),
(0xb0310b01a6181ec00c160180e39df8,[0x430c1ea70169,0x430adc95020f,0x20c7002232867,0x2280cce5b12a,0x435040c839eb,0xa443ced5b00a,0x2258e097b80a,0xc7021c92b604,0xe60348572189],[0x212f63a063b462291610285903803]),
(0xe0602418a0e50141e8030b3806331e,[0x1a042cc51b844,0x16f6388333525,0x14b441a410061,0x18d7b8642ad26,0x18071c892c1e6,0x412a0e06a8cb,0xa66802279d0e],[0x41cd7ad2862827314831008c0148c,0x2483594e2321ea7418103429c1494,0x31a7725482144100e065bc6c43405,0x392878d4222e07335810148bc3414,0x3e0c59dc642925204031342a43430]),
(0xbc210161e0070c91886230c618031e,[0x18a221ab03c67,0x14b6b0032a08f,0xe68392218024,0x8c50c0d43967,0x8c1a9c05b4e8,0x107041e21a424,0x835b0c0439aa,0x645300d43967,0x6740a11a444,0x57a5ab09942],[0x41ee6b16a4a0e6014831049f802c5,0x3c4b521a91b1c7810a101854403c4,0x41e66ad8a3a12e01483104a7c08c5]),
(0x430f730406181c0fb018078f039c00,[0x43095cb2014f,0x20732da55008c],[]),
(0x418f58c5080c1e13980c0a031c01f8,[0x16e4a84328024,0x12652c6220025,0x430bd4638168,0x6113d2032ce8,0x855317073520],[]),
(0xbc0301c1e007189308c261171c05a9,[0x14c0ace8281ed,0x1ac584857b940,0x2a63cad40167,0x14c58485781a8,0x1e809d6a1a580,0x18a7848b395a8,0x18a6acef22025,0x14c5b50f20025,0x1a55902c33940,0x18b5350103ca4,0x181534e05b9e5,0x14f0ace80258d,0x501a5c641007,0xe8780626412a,0x4080c863b928,0x10125c641067,0x2003392229c64,0x5048c863b808,0x18153cad38168,0x16a6350f22425,0x18b5350f20025,0x14b615e86a424,0x50025c640c87,0x1a56102b71940,0x18a0bcad40167,0x474258a811e3,0x483a58a811e3,0x433a5d04180f,0x10748d4f80402,0x14162ce8281ed],[0x3209504c742ca478c0d1380800495,0x4188710e51bc096854b3084684485,0x41e17358b52507314831009cc4780,0x3a07785a02312258d0551860c4c82,0x2c0119c48229864c1a57b8a0c8291,0x2c0148c82329882c1a77b89e08491,0x39414a047201861c1a57aca088690,0x2c011a047229864c1a57b8a088891,0x41ee6b16a4a0e629062080c0c8a48,0x41ee6b16a4a0e629062080c108a50,0x394128c82301884c1a77ac9b08a88,0x394128c82301884c1a77ac9e08a90,0x394149c48201861c1a57aca0c8c90]),
(0xbc210161e0070c918862310598031e,[0xc78392408062,0x18b53505201e3,0x14c5b50f19ca4,0x941d6a811e2,0x107780295404c,0xc534e37b885,0xb6a8c47a465,0x167628644240f,0x14b6b0af1a004],[0x41ee6b16a4a0e61148100ca4c03c4,0x3e0e315aa4256438c410305b843c0]),
(0xe0602418b0243141e1830b3187b300,[0xcb69441401c7,0x412b408728cb,0xc53b58f5b808,0x1ab1140609dc8,0x1a60940e43c4b,0xc55b40773d01,0x1ab418223b8a0],[]),
(0xe300211884e13111c99804c389f01e,[0x1ab489c608105,0x41498ad42960,0x12b135062b820,0x363e0572887,0x1c079d2821983,0x162484062c10d,0x41594cd82920,0x4d498a102968,0x833be0a7140c,0x12d120a033c2b,0x22598ad82920,0xc5589a182920,0x41698ab44120,0x1a95a0a133c4e],[0x2a2a0871b16d70a064bc2b80515,0x1d0a204a01b16d70a064bc2b81115,0x14c8384606292b70a0d23c3041415,0x3e06721271356c5148100c1801514]),
(0xe060241890e43141c983073980331e,[0x1a2320e15a8a0,0xa6134075bc28,0xa6689c808167,0xa66a0e27002b,0x1a62ace270028,0xc55b40e0bd02,0x604be0471d4c,0xa66ace173048,0x41434c501d6a,0x22320ed028ab,0x644b15071c0f],[0x86a2a1875b5c1012064bc2a80075,0x1d0a204a0599cc18a0d4bc2f01055]),
(0xe060241890e43141e8030b3806331e,[0xa6689c838161,0xa63b58f0b802,0xeb116006b026,0xc50b40743c4b,0x1071040a341a5,0x223b60a32005],[0x1d0a204a0119c362de96c02f00495,0x86a2a187235c102de93402a81485]),
(0x8919c00198054c71a26838c206701e,[0x127114d00282f,0xe9141e532820,0x20f394c950440,0x413c1002b8c9,0x121141e7018ae],[0x2d4e39a0c491e5404031343544350]),
(0xb8210161e0070c91886330c596031e,[0x1455b12869de3,0xe2404102b92f,0x414c0a703906,0x1455b12801ded,0x413c0a971900,0xe2496017b900,0xe87a441540a0,0x18b0350f21543,0x4141c054b9f0,0x2941602598ef,0x1070a58f828a2,0x493841079905],[0x304382d2a310ae4040d3bc9281131,0x304e8256a290c34040d3bc9283051,0x39877ad4820ca2684093402c45051,0x39827a96828c87684093402c45111,0x1ccc7a164539a928c4104016c5150]),
(0xb80901c1e0070c91886271871a00f8,[0x4940410198ef,0x67409800b9e9,0x10f3a58a0ac02,0x12813e071a820,0x10703e016244a,0x413a5d04180f,0x1435b1282bc0d,0x16c5350f20c05,0x12140963399f0,0x10053e09608eb,0x1e51a1ab0a989,0x6713dc043029,0x490a0c078e07,0x1e849c610304a,0x4142410198ef,0x802b94c31db0,0x223c1e90190e,0xad22dc650c0c,0xa06b0ce58c8a],[0x41ee6b16a4a0e62144100cad00594,0x41e66ad8a3a12e21403104a5c0895,0x30018244822d4e19ccd2bca301125,0x358079d0509143599228384245025,0x298178c46221a059dc92c05345105,0x3e0941d6520da2729810182bc6007]),
(0xb80301c1e007189308c251871881a9,[0x1091be0702841,0x4780d4873d20,0x10753e0200d2c,0x12280d4833ce0,0xad62dc151804,0x60825c640447,0x1407b0476910b,0x47541e820d20,0xad6102e5980a,0xad590266380a,0xf4258a1ace1,0x12040d61119f0,0x1415b50f33125,0x1865b4a47b941,0x200718e32a444,0x23c1232190e],[0x41cd11d4962d06784a400c728520a,0x292c70d1031cad105e402cad45242,0x292d7207029ccc105e402cad85302,0x8b03a9e6625cb2002d1a01d45340,0x31683c143481ee688853042948290,0x41ee6b16a4a0e629062080bec82d0,0x41ee6b16a4a0e629062080bf08350,0x31683c143481ee688853042908390,0x10e2b16a4bce6690620c0a108690,0x3e0520d0c598204b4e2728bb88710,0x10e2b16a4bce6690620c0a048a90])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_57 : OK 16 L17.flatten (d16_0_57.map (fun x => x.1)) := bat_ok (by decide) d16_0_57 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_58 : List (ℕ × List ℕ × List ℕ) := [
(0xb8210161e0070c91886330c598031e,[0x12813e072a820,0xa7789800b909,0x4940410798e5,0x414c0a63b808,0x1676350f1a544,0xe8781226402a,0x18b6a8af1a004,0xf2a1ac4a962,0x1003a58f11550,0x222a5c67c008,0x10f4954b0b002,0x1033a58a82de1,0x2242405819e7,0x1a062dc42986f],[0x41e66ad8a3a12e01483104a8008c5,0x41cd1898b3988103d2a2a07144245,0x3dcd2a18b524e61408100c7684344,0x39a4340a74316f48c410284cc43c0,0x41cd588e64a08103c6c2a867c4845,0x39ed81582425635040639037048c1,0x3e0941d6a315a460c410382e86043,0x256231cb01b1af704044284f46841]),
(0xb80901c1e0070c91886271869c00f8,[0x47484101b90f,0x12713e081a820,0x10f49d6a13001,0x413a41079903,0x107781225402c,0x22825c638c08,0x128780e25402b,0x223a5c3419f0,0x140620a43c16f,0x70018e92844e,0x1405a0a44c18f,0x10303c476242b,0x6803d2161c4b,0xc71b9222c02d,0x2249cc3439f0,0x1a5230ce58c0a,0x1a522dc650c0c],[0x2c0119c4822986825cd2bca0c0135,0x3dcd2a18b524e61c0410107340154,0x41ee6b16a4a0e629062080be40155,0x41ee6b16a4a0e61040520ca600525,0x2c06188e862881825cd2bca0c2055,0x41e66ad8a3a12e1040520ca602845,0x2980790a80b4c35a5c23c05685045,0x298379488334205a5c23c05685105,0x298379488334e25a5c10405705144]),
(0xb80301c1e007189308c251863c01a9,[0x4780d4803d2e,0xe978d4804041,0x1221c1e732900,0xe87a86264120,0x1287a8675c040,0x1e04a0275306b,0x3125c678607,0x102541e920ce0,0xa7b048590ed,0x1677a829415ac,0xa7ac486112d,0x1a562dc12180a,0x1a5230ce5840a,0xad22dc65040c],[0x41ee6b16a4a0e629062080bf45202,0x41cd11d4962d06784a400c72c520a,0x41ee6356a3988310525020adc5242,0x182a8216263527200ae1bc1d45282,0x41e362daa218ee10525020adc5302,0x8ab79d464b9882002d1c01d45340,0xd466ad8f3a12e08202290bf082d0,0x41ee6b16a4a0e629062080bf88350,0xd4e6b16f4a0e608202290bf08390,0x3e0520d0c598204b447728bc48710,0x3e002206c099654b447728bc48a50]),
(0xb8210161e0070c91886330c616031e,[0x12713e0802825,0x2229cce4c00f,0x10703e025242c,0x1ac580647b945,0x224c0a643807,0x8352e006990c,0x83629c05c1a8,0xf3a0a962c4a,0x645b0cd4380a,0xb5312f2150d,0x17040d2251824,0x1861b96d11481,0x2249c05439f0,0x835a8c0641a8],[0x8178cc2438aa82cec4b467c0585,0x8a798622b90182cec4b467c08c5,0x41ee6b16a4a0e619001114be44085,0x3dcd2a18b524e61408100c7344087,0x144f22e007358a08d0649c1784285,0x3dc151c8612d8d040a34a07104485,0x3dcd510e662c41040a34a07104885,0x3a0a799a2411871840b2a46ec4c81]),
(0xb80901c1e0070c91886271869a00f8,[0x10f3a58a12c01,0x224c06643807,0x1a56106e5980a,0x14c22ce82bc0d,0x1125d019ccf,0x2074002253924,0x80629c5441a7,0xb68d4f32585,0x10f49d6a13001,0x2249c60439f0,0x1a5590666380a,0x1ab600a41994f,0x74418413941,0x413812f70d10,0x1a02158b70d46,0x140620a43c16f,0x20011cce49028,0xa43c8c5b4e9,0x80532075b905,0x14c591e829c0d,0xa06b9441c186,0x2204066425c7,0xeb6b12f2a144,0x223a5d079808,0x12c43c2250ceb,0x1e04258b08d42,0x4149cd04380f,0x1a562dc351804,0x148a071b906,0x41025c64406f,0x90bcc33ac48,0xeb42829641e4],[0x34667aca91414c221c101c5840790,0x102f1820e634a91190a59c7f808c9,0x41e66ad8a3a12e29003104ab02849,0x41e66ad8a3a12e21403104ab42851,0x41e66ad8a3a12e29003104b1c3049,0x41e66ad8a3a12e1040520cb783841,0x39e8834c0508ec290291ac6f04c81,0x41ee6356a39883104092a0ad85241,0x182a44162635cf2006549c1d45281,0x292d438703948b1040f330ad45301,0x2d9040dc5225e6389a10282505340,0x41ee6354b4a04029023398c005481,0x41ee5a928398831040d2b0ba05841,0x41ee6b16a4a0e629062080c085881,0x3e013b8c02086b6b1054a89b06805,0x106e81d285a986104056bc7dc7041,0x41ee6b16a4a0e621403104bec8251,0xd466ad8f3a12e00490114bf08291,0x316e3aa0378128134242982908311,0x298223c68694d04ace10385048330,0x41ee6b16a4a0e629061008c208350,0x186b7a0e57404d22581028b6c8390,0x41ee6b16a4a0e629061008c288530,0x3e0520d0c598e24b5c1028bc88710]),
(0xb80901c1e0070c91886271471a00f8,[0x2241c604b9f0,0x1e849d6a13001,0x224a0c038e0f,0xad6106e5980a,0xf04802253904,0x883a58f82d41,0x1a5590666380a,0x16c6a86f22005,0x223a1c048e0f,0xa3a0897ae0c,0x2003392221c25,0x4142460819e7,0xa5b12f69d04,0x1674a08a7b201,0x130380222190a,0xad230ce50c0b,0x1a0615641994e,0xe04258a111f0,0x13890f80d2e,0x413a5d04180f,0x12041d6a111f0,0x1435b50f28586,0x20011cce41029,0x6a6350f2856e,0x1a562dc351804,0x10053e075892c,0x1e55a1ac48d41,0x5336041a9cb,0x1413a0897ae0c,0x12e098f02904d,0xd28d4b33d8e,0x81395307194d,0x802994b725b0,0x1862b96d08c90],[0x356e2a5e18094860c8601c1e80495,0x41ee6b16a4a0e629003104aa80529,0x41ee6b16a4a0e621403104aac0531,0x1cc8591a51ba0f62841024ad00790,0x35682bd2150a0e60c8601c1e80895,0x1ccf5b4858386862841024ad00ad0,0x41ee6b16a4a0e629003104b141129,0x41ee6b16a4a0e62904100cb181348,0x41ee6b16a4a0e61040520cb741521,0x41e66ad8a3a12e29003104aa82849,0x41e66ad8a3a12e21403104aac2851,0x41e66ad8a3a12e29003104b143049,0x41e66ad8a3a12e1040520cb743841,0x3e0c399025a543695c10109284027,0x1066824e86296e104056bc7f05121,0x41ee6b16a4a0e629062080c145201,0x292c70d1031cad1040f22cadc5241,0x292d7207029ccc1040f22cadc5301,0x2d901a1c5491ea389a10182505340,0x41e35a548218ee1040d2b0ba45501,0x41ee5a928398831040d2b0ba45841,0x3e033a0c25256c695c10109286007,0x106e81d285a986104056bc7f07041,0x41ee6b16a4a0e621403104bf08251,0x41ee6b16a4a0e629061008c308290,0x41ee6b16a4a0e621403104bf88291,0x3dcd2a18b524e680c810087348294,0x41ee6b16a4a0e62144100cc2082d0,0x41e66ad8a3a12e21403104bf08311,0x41e66ad8a3a12e2144100cc208390,0x9062ad8a3bd2e69061040a448690,0x90e2b16a4bce669061040a448a90]),
(0xe600203831e0e0639f0f8f80001df8,[0xc523e08600ee,0x430b608500eb,0x430b52a40167,0x236896a38128,0x1b0384432ad04,0x107241e6080a2,0xa4798e87400c,0x1f0410c5130e1,0xa67900c3c1c8,0x6111d69429b0,0x4100ce853609,0x1a11a50753c4b,0xc50110773e0c,0x1496adee13001],[0x260b6b144198a20810773c11c50c1,0x19a95a90778405238626408d45109,0x1e0f7358b5250520c41018c2c7300,0x2daf641c73040522923120be8840b]),
(0xb40901c1e0070c9188e231869c00f8,[0x1271206f82820,0x16353520619e5,0x855b6065380c,0xe803e025242c,0x703002971c45,0x223a4101990f,0x379dac13941,0x18a03cad40d67,0x2249cc3439f0,0x85581ac83946,0x55918d83946,0x12238403819e8,0x4149c101b90f,0x109780e15c04a,0x14c02c6d415e4],[0x2c0148c8232988815cd3bc9e00135,0x41ee6b16a4a0e621403104a040255,0x41e66ad8a3a12e21403104a100315,0x41ee6b16a4a0e62144100ca440354,0x2c0180c8232988495cd3bc9b01125,0x2c061890762881825cd2bca082055]),
(0xb40301c1e007189308a261863c01a9,[0xeb43e025012c,0x1283be0202c6a,0x2b53520619e5,0xad6102e5980a,0x433a5d04180f,0x671012f8050e,0xeb43e026246a,0x6748820839e8,0x504a0cb19007,0x85581ac83946,0x1cb2198d100b0,0xef401236044a,0x1427a1ab49187,0x20f4248b19847,0x1c0818e328444,0x433c1e90190e,0x2079dac1b949],[0x28cc8052203c833a0ab7348400790,0x41ee6b16a4a0e629062004ac80c8a,0x54e11d285bd8680da02149f8148a,0x41ee6b16a4a0e6104a400cb801522,0x3e0c4b40a59cce284434104ec448a,0x39e8834065086b291270b06f04c82,0x41ee6b16a4a0e629062080bfc5402,0x41c6128e942d8d784a400c71c540a,0x10666ad8a3a12e104b003c8305422,0x41ee6b16a4a0e629062080c005482,0x41e34ad0a310ac105a7038ba45502,0x41ee6b16a4a0e629062080c048590,0x3e0520d88598204b447728bc08710])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_58 : OK 16 L17.flatten (d16_0_58.map (fun x => x.1)) := bat_ok (by decide) d16_0_58 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_59 : List (ℕ × List ℕ × List ℕ) := [
(0xb4210161e0070c918a6230c616031e,[0x12238405819e8,0x22496063b80f,0x413960e79809,0x127120af82820,0x645b6065380c,0x18d500647b965,0x579dac0b942,0x222a5c67c007,0x835b2005390d,0xa83bc226012a,0x413a5d02990f,0x322dc6641aa,0x830360652dcc,0xa83bc415352c,0xc534e51b9e4],[0x887892b2b8c180d8a3b470402c5,0x817a44b338a880d8a3b47140385,0x8e68110b4b9437958103476803c4,0x8a798622b90182cec4b467808c5,0x5af1a20070927291666281784285,0x3dc151c8612d8d040a34a07084485,0x16d810e6638417a8a34a070c4885,0x3a0a7984d410a91840b61c6ec4c81]),
(0xe0c02038a1e26103d3060e700c61f8,[0x433b5015a8c0,0x43384085c0cd,0x1a811d4033c61,0x854be0a7200c,0x1c07b1a74acc5,0x47b14574109,0xa44b1507200f,0x61688e652160,0xe61b5015bc40,0xe61ad016b040],[0x14c850d624b987241a103c30c00ab,0x1d0a615a45b820340624bc2d000e9]),
(0xb4210161e0070c918a6231c596401e,[0xe8124af02830,0x18d2156a73c60,0x1a460c0b71945,0x16562864401af,0xe1409854b9f0,0x836340b2994e,0x109780e15404b,0x9141e832ce1,0x4141c107b925,0x2249cc07ba08,0xe2404054b9f0,0x10718e222423],[0x41ee6b16a4a0e601483104a080255,0x41ee6b16a4a0e601483104a0c0295]),
(0xb4090119e007609c0a8380747190f8,[0x18d10d6a03c2e,0x1093be0402caa,0x6c029c243427,0xe5221c078e09,0x1a26040b1994e,0x1242c1e832ce0,0x6b629a24002f,0x1cb0198d20450,0x200718e50a482,0xeb4258a201f0,0xa741060839e9,0x417360662c03,0x14c68d610204f,0x18050c4d7b827],[0x41ee6b16a4a0e618805204acc0c89,0x18a24ae0a38c8e6a1e10309985c08,0x10e0b16a4bce6290626c0a608c81]),
(0xe0c02038a1e60103f00606730c61f8,[0x623ad01040cd,0x62384086c0cb,0x430a1a7800ca,0x620a167500d0,0x18d73d67280c4],[0x1d0a615a4338205bd231402d0140b,0x14c850d62238ec4bc206c030c1429,0x18e5191ee4416a6b041024b9c3428,0x3e0c5a1c74a8c520c410342e03460]),
(0xb40901c1e0070c9188e231471c10f8,[0x10f38d226002a,0x1071246f02830,0x1e740d226002a,0xe2404034b9f0,0x18a78d6d39408,0x6943e02584ea,0xe140983839e9,0x470a1c078e09,0xa45b6066380a,0x1e83a58a12c01,0x14c00d6d3bca8,0xa46adc65400c,0xad601641994e,0xa402dc66360a,0xa05918d83946,0x120141e80ace6,0x4141c03839e9,0x2241c101b92f,0x413a5c079a08,0x4101cd01a5cf,0x14c581a578c88,0x18a5b50f20c05,0x12803e0151c4b,0x46adc5640ca,0xc1a9cd410a7,0xe81bc0a12581,0x18a1bcad42c07],[0x41ee6b16a4a0e629062080c180255,0x41ee6b16a4a0e629062080c1c0295,0x41ee6b16a4a0e629003104a480349,0x41e66ad8a3a12e29003104a000389,0x41ee6b16a4a0e62904100ca5003c8,0x1ccf5b4858386853041024af00ac8,0x31a2518e580c89721e102c2bc4027,0x41c11a44b310a87b00a3b46f44309,0x3dcd2918b4a8e3820410187584348,0x41e37358b52507314810089f04780,0x41c311564418ea7840c4b463c5109,0x1066824e86296e104056bc8085121,0xc50025e6705843a9a55a04c05301,0x41e34ad0a310ac1040d3b8ba85501,0x41ee6b16a4a0e62144100cc2882d0,0x41ee6b16a4a0e620c41014c408780,0x41ee6b16a4a0e629061008c4488c8,0x41ee6b16a4a0e629061008c4c88d0]),
(0xe300203889e0e103c71805871381f8,[0x80615e7329d0,0x1095b58e0bc02,0x436a5414180b,0x853b1507180f,0xe7b1a92ad07,0xa479cca7400c,0x8563e0672807,0x1a802dee124e3,0x415a6034180d,0x415b60342809,0x1ec70085418e9,0x18d4adee11d01,0x1275b58e13d01,0xa461cd07280f,0x1189288356a,0x1090358e1ade2,0x1005b58913dc3,0x1cf3b1a82a404,0x1680358e1a4e2,0x84adee11da3,0x10b024ee1b582,0x12802dee13583,0x2010da83256a,0x85b58e11d23,0x1eb424ee0b582,0x1a8024ee12de3],[0x2da6115c83b08950c207c04fc04c9,0xc8b3b12d539068142013c76008c9,0x20a639049731ab50c207c04fc0989,0x2da6391c9130a850c207c04fc0c89,0x41ac5a0c553d24188203b88fc0cc1,0x39283b14579862234205c08bc0d09,0x20a67344b3b08950c207c04fc10c9,0x392878d4239985234205c08bc1449,0x358b520e64b8838142013c7702089,0x41e66adcc51d09208610141d8208b,0x396a4b0e67a0832b420140a582109,0x3166521a971df020861014188210b,0x3e0672127688832ac206281802129,0x2d876a54820ca23402073c1742189,0xc8a3adee4a1862b420140a582409,0x41e66adcc51d0920861014188240b,0x8a75308b68d283402073c1742489,0x41e549dc86194b1882069019c2509,0x3ce8834ca724832b04102cb9c2d08,0x396a790e34a1862b420140a583009,0x316673db051d0920861014188300b,0x2d872154268d283402073c1743089,0x20e573d306194b1882069019c3109,0x3e0669123709072ac206281803209,0x41e5629cb498e81882069019c3409,0x3ce8710c3825aa2b04102cb9c3448,0x3dcd5a60a3a08560c410182b03508,0x358b490e3539068142013c76040c9,0x2486114e8731ab50c207c04fc4189,0x358b520e64b8838142013c7604889,0x396a4b0e643da518820240bdc48c1,0x358732dc44960f080624288cc4921,0x150c5256433db0188203b88fc4981,0x2486734eb130a850c207c04fc5089,0x150c3357053d24188203b88fc50c1,0x1588524ee79862234205c08bc5109,0x35874c1cf31564080624288cc5241,0x29a831e0f724832b04102cb9c7108,0x3e077312d31564080624288cc8c41,0xc864c1af709072ac20628180a409]),
(0xb40901c1e0070c9188e231469c00f8,[0x1e849d6a0b002,0x223c06e41809,0x855b6065380c,0x16a611e82a40d,0x2011cce7c069,0x223a460419f0,0x167520a47c189,0x13040022598e4,0x1a56106e5980a,0x8502dc66360a,0x16a611e02a5a8,0xa0339641b20d,0x6879dac13941,0x180534e35b9e5,0x1283be0152c40,0x14b231286bc05,0x379dac13941,0x8f628286a4eb,0x128800e25bc24,0x11406e418e9,0x452cad41989,0x16a2018d43ca9,0xa46adc65400c,0x111cce4406f,0xa02194d80d6e,0x180534e3239eb,0x22480ef30d10,0x1a028d6a73d86,0x200125c639028,0x10309cac129cf,0x180534e32b9e4],[0x41ee6b16a4a0e629062080c240255,0x39a23c02a2a50f580cc20c5340389,0x41ee6b16a4a0e62904100ca5403c8,0x41e66ad8a3a12e2904100caf00ac8,0x344c7910b5412519dc10185800ad0,0x41ee6b16a4a0e629003104b201129,0x41ee6b16a4a0e61040520cb8c1521,0x41e12a88b1212e6b0033988342889,0x250f6ace680c856284103897828c8,0x41e86ad8a48c8e31c4101498428d0,0x39ec8180d3886b290295206f04c81,0x1066824e86296e104056bc7d45121,0x20b0019e452da7125c160c8005281,0x20b0019e452da7125c160c8105301,0x10666ad8a3a12e1040583c7d05421,0x41e65b54c3a020290624b8c085481,0x41e34ad0a310ac1040d3b8ba05501,0x41ee6b16a4a0e629062080c485881,0x41ee6b16a4a0e621403104c048491,0x41ee6b16a4a0e629061008c5488c8,0x3dcb194f0110ca4a1a10307f488d0,0x3dca290625a0c1830074b43eca089,0x41cc4a0e668c857a84102c3dca0c8,0x41e66ad8a3a12e2904100cc44a848,0x41e66ad8a3a12e2144100cc4ca850,0x28ef4398b814c920c410344f4a8c0]),
(0xb00901c1e0070c9188e271471c00f8,[0x10713e091a820,0x2242460399f0,0xe2404101b92f,0x20f4258a11d61,0xad6106e5180b,0x1f0424475802a,0x7003902304e5,0x56906e530cb,0xc5350f28d64,0x20f4242259c0a,0x856adca04186,0x1a5030ce5106b,0x4141c034b9f0,0x4101cce7c069],[0x3e0520d0c598206a547138bb88251,0x3e0520d0c598206a5423b8bc48291,0x3e0520d0c598e26a541038bc882d0,0x3e0520d88598206a5423b8bc08491,0x41e66ad8a3a12e29003104c0ca049,0x41e66ad8a3a12e21403104c10a051]),
(0xb0210161e0070c918a6331c796001e,[0x8d1b0c5581ca,0x646b0ce5c0aa,0x205718e220023,0x20f4a022500eb,0x10f3a58a0ac02,0x20c5006443967,0x6d610ae5980a,0x223a5d079808,0x223a4a0419f0,0x835b6065380c,0x10049d6a1320f,0xc53c8d39568,0xe00bdc543049,0x743c226152a],[0x41ee6b16a4a0e629061008c408524]),
(0x88b1c001e0029ca384e4738b1001f8,[0x620be0638109,0x620a0e9301f0,0x221c1e8024ce,0x1cf018e320445,0x4330410425cf,0x126785481c162,0x20f320615244c],[0x35c941c832ac4653d810404dc402b,0x39a2510e332d254402063c4dc40a9,0x2d4e39a0c2bc88080624b439842a1])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_59 : OK 16 L17.flatten (d16_0_59.map (fun x => x.1)) := bat_ok (by decide) d16_0_59 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_60 : List (ℕ × List ℕ × List ℕ) := [
(0xb0190b8183090ec18e1300cf800cde,[0x1020adc97820a,0x1020c1ea70169,0xed298644818e,0xa6634e372480,0x2252cf04240f,0xa66b12e19c04,0xc53b88c4b410,0x1300b96838045,0x224293079d60,0x640354f2b166,0x1677a92124043],[0x31475c10d724c100c4523c5880a43]),
(0xb0310f01860a1e839c160183039df8,[0x20248d015a9c0,0x620a9c87820b,0x2030a16a4804e,0x238092e5010b,0x2014a16372846,0x6252d107a420,0x415a9302206f,0x2034a16272820,0x430a9d05810f,0xe66b12e22005,0x411a9c85b20f,0x221adc97b60a],[0x2a0d620eb7a4c520c410381246007]),
(0xe0c024c0c6201d4c40e6087c039df8,[0x12b21e006b0a6,0x12d395e0228cb,0x1ab395c04a0c4,0xc049dab7b8ac,0xa46a50a3400b,0x804956d520f0,0xc74adec2380d,0xa45b6083a809,0x1092360532967,0x128541a40aca2,0x18d3988b7152f,0xc75a5cc6bc05,0x16d29d064b880,0xa96ad44040c7,0x16a4b604320a7,0x14b821250b482,0x12b395846c0c0,0x20d229650a502,0x12e31c857adac,0x854b60a5a007,0x1c07b1a712cc3,0xc74b58f2380b,0xa44ad503200d,0x856994f3852b,0x16d29d004b886,0xe65919068525],[0x41ee6b16a4a0e618820290c340039,0x390f5a92d830e4080a311885c003b,0x3d105a92e6b06239820290c340069,0x3dcd8316a4a020390a311885c006b,0x41ee6b16a4a0a418820398c380079,0x3164521a929cce0806283c16c00b9,0x41ee6b16a4a0e629020188c3c0129,0x308b520a76a4ce0806283c16c0239,0x90b2a9ae21d833242083c2c40329,0x41cf6b1285a8e629020188c3c0429,0x9682a8876b9833242083c2c404a9,0x218f4b9b05a8c72142010cc3c0529,0x112c29dab520203386283c16c0869,0x20476b8aa22cc960c2083c2c40929,0x20e26b88b2a8c960c2083c2c40c29,0x39283b145590cf080626c08fc0d21,0x34eb7410f62483314410281240d60,0x218f4b9b05a8e629020188c3c1029,0x1d4822ca26b9833242083c2c410a9,0x41cf6b1285a8c72142010cc3c1129,0x1d0a22dae289833242083c2c41229,0x25c4514ec5a02033c626c08fc1309,0x2daf625d041cc520c410281241318,0x41ee6b16a4a0c72142010cc3c1429,0x248e515683b02033c626c08fc1489,0x2ded62507740c520c410281241498,0x41ee6b16a4a0a41882031cc381501,0x3d105a92e6b06231c20214c341509,0x41ee6b16a4a0c718820214c341521,0x2d876a548290203386283c16c2069,0x28ee2888b6a0c960c2083c2c42429,0x2c4e21caa6a0c960c2083c2c43029,0x150c525643b8cf080626c08fc3421,0x3d7041d8973483314410281243460,0x41ee6b16a4a0c520c4101cc503480,0x40cf4b50773062290205a88e83481,0x41e57256a330833a0410343003488,0x3e0c5a9c9314e820c4103430034a0,0x2cec6a4a4520203386283c16c4069,0x29c7289a822cc960c2083c2c44129,0x2dc221da82a8c960c2083c2c45029,0x1588524ee590cf080626c08fc5121,0x3e0b41dcd62483314410281245160,0x41cf6b1285a8c520c4101cc505300,0x41e64b5cc41c62290205a88e85301,0x40af724cc5a8833a0410343005308,0x3d905a8c5724e820c410343005320,0x1d0b2914c6a4ce0806283c16c8039,0x394b6a0a221d833242083c2c48129,0x396a6a087289833242083c2c48429,0x30a43b9495a02033c626c08fc8509,0x412f7358b41cc520c410281248518,0x3a0a4a1ac5bc833144101cc508d00,0x3e077312d418a4188205a88e88d01,0x312f315d05a8833a0410343008d08,0x15503316f724e820c410343008d20]),
(0xe0c024c0c6221d8c40ee0870039df8,[0x436040f429d0,0xe62b50b03889,0xab390086c0c9,0xe65b58e23d09,0xab3a5046c0c0,0x10f6386230027,0x43604107290f,0x1c07b1a61ace2],[]),
(0xe0c02c00c6221d8c40ee0073039df8,[0x62604107290f,0xc72aded4b880,0x16f31ca4601ae,0x1a53900f4a8cb,0x1a5390097a966,0x10c700223c06b,0xa95b60432807,0xed5988503d2e],[0x40af724cc3b48342c410283004868]),
(0x4c0f0f000619e33c30180070e39df8,[0x620bdcd5818a,0xa7312095010b,0xe6415c082d24,0x4178dac5380b,0x1ee08d4b6004d,0x2278d6a6380d,0x23709ac53c0b],[0x2e0f18820728e64a0a46b02a020e1,0x2e0f18820399ca4a0a46b027421a1]),
(0x267186030e001d83e0ec0c071c1df8,[0x430b910480ea,0x1af299496008b,0x1c30890750209,0x2370a08500e9,0xa66914963c0b,0xc5235eb0258a,0x8601549635eb],[0x31e9821410148312da73382f4440b,0x2d8a68c4101cc5241c943c274c00b]),
(0x88e1c041e0061ca381e4728e041fc0,[0x620a0ef80124,0x430a4903810f,0x430a1d078089,0x4348407439f0,0x2240d6921df0,0x2248ca7439f0,0x628040e49c88,0x411c0e0425c4,0x4180dae41c89,0x165028ef6192d,0x221a4903a90f,0x411a1c44b20f,0x1ac500c523970,0x1a60148c5a9c7,0x4740cc129a3,0xc56816a3bd8e,0xab5192f69c0c,0x1f0220225246c,0xcd2818a3916e],[0x304e29d285a8d020da103ca3c2063,0x3e02410a3624ed32d410384e0402b,0x41e7314835a44e430205344e040a9,0x2d4e20e0c2bc463a0204b43ac4289,0xcc92c18d3bdc45a841020c748780,0x1d4e5b20d1bd2429841020c748b80]),
(0x44672664400b0ce1a670c00618331e,[0x149088a6401e7,0x8342d30734e0,0x1420b9e6400a7,0x83441cb030e9,0x2041ad28680ec,0x22539e6400a7],[]),
(0x44672664400b0ce1c67000c618331e,[0x12a089e6400a7,0x8343a0b530e0,0x12e100e832c25,0xa613dca4b020,0x107700225a544,0x22515077a5c6,0xe870c0b54081,0x643ad4e03110,0x837218b54007],[0x2d8d50a0e784073250520c4742215,0x41ee6b16a48c48398a1010c5c2a14]),
(0x700f2cc0981661cc40e0060c039df8,[0x620b9ec481a8,0x854ad5071900,0x1658100933907,0x4150d097b80d,0x23709286814c,0x437058d43c09],[]),
(0x740726604c1332e0407300c6180cde,[0x1c83a96410061,0x8382d482b8e6,0x1420b9ec401a7,0x1641c1c8300e5,0x22539ed42587,0x4153507625cf,0xb1c0e832485,0x1c851c6412c01,0xe87296408062,0x22501af3a588,0x41539ed40187,0x141709ac43c07,0x416a920621ee,0x1509ed42587,0xa0818834b16f,0x1c83a96310480,0x1c30a9676910c,0xa819e0b72481,0xa83ac640ba09,0x1ed6002232545,0x1ee6282219da4,0x1ee128e860c2d],[0x41ee6b16a49cc520c41020c5801c3,0x11cf29e0868403131265a84042a05,0x39907a9ab2a50311cc10104a82a0c,0x3d2681dcd58c410118a2a05b82c05,0x41ee6b12520c4b5040641cc702c11,0x25a43b20a40c457040b33ca643411,0x19cf59e0868403131252284283a04,0x41ee5a9273148313501030c803c04,0x41ee4a1673148d60c41028c643c10,0x29cf4ae0c4040521cc31346e44a0c]),
(0x88f1c001e0029ca380e6738b0001f8,[0x430bdc7400c9,0x107124cf02c23,0x43304083c1ee,0x62424cf81c20,0x221a4cf020f0,0x4119a003a1cf],[]),
(0x700f19c1300ce380070c0c00e39df8,[0xc5241ca40127,0x436840b729ec,0x23709ac4bc0a,0x23589496b80f,0x620b96a6012d,0x18b6bc6240027],[0x212c6ad4100c4523dc734091c280b,0x212c6ad4100c4523ce67409003809]),
(0x700f0bc12005e07c0cee78700001f8,[0x1c831c4328024,0x125241c7580ca,0x20522507580ca,0x436840e79d88,0x436840871dec,0x109241c6594ea],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_60 : OK 16 L17.flatten (d16_0_60.map (fun x => x.1)) := bat_ok (by decide) d16_0_60 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_61 : List (ℕ × List ℕ × List ℕ) := [
(0x710709e11004f03e1667343980001e,[0x901a4e6580aa,0x64324f072ca0,0x64341c9028a7,0x1409ed29d86,0x1241c1c6580aa,0x1c7280221b4c4,0x226a0e0619ee,0xa67048341d22,0x20408a669dcf,0xa07182219d04,0x41434c561dcf,0x9048c0b29d46,0x22401af31d85],[0x41ee6b16a4a0e520c41018c6021b0,0x41ee41dac2a88312cc1024c5c2384,0x41ee6b16a4a0e310406290c70280d,0x25a461cae819e31040b520a64300d]),
(0x430fb0c218061ccc3c1e0000039df8,[0x620b9e95810a,0x1a5241cb38146,0x4170daa4b168,0x1a50116a3c1c6,0x16a0398368445,0xe6800857a5ac,0x1a0240c75b0aa,0x430054b4b98f,0xc7281b043089,0x2200d09539eb,0x437056a4b008,0x130220e60bca2,0xa46c1ca32167,0x4170d28501eb],[0x21cf8342039862624a45a84082189,0x41ee6918b525073144100cc682198,0x41ee6b16a4a0c520c4101cc6c2298,0x41ee6b0a45a8624a020398c803089,0x2d4c798ee6a062080a44c05503281,0x41ee6b0a41896a4a0e1018c84802b,0x41ee6b0e62916a188204a0c8cc821]),
(0x40cf2cc480061dc3c0e6060c0c61f8,[0x1ca4244328024,0xb022d496810c,0x854c1cb53100,0xa44ad5073500,0x62005287b947,0x12803a0519162,0xb05900d4a988,0x128704a41a962],[0x41ee6b16a2912818820398c642039,0x41ee6b16a4a0e62904100cc7424a8,0x41ee6b16a398a4188204a0c782581,0x41ee6b16a398a4188204a0c7c2819]),
(0x4167c8611018c2381064373980331e,[0x646c1cc02927,0x1892354e82060,0x123229ac5c1c0,0x1cc6a0890a802,0x41320e0735e5,0xc513dc802827,0x189229ae02070,0x1aa7312444060,0x41419a079dc5,0x834c00d59d8a],[]),
(0x4c0fc8c03819827023098870039df8,[0x430a9ac781cb,0x10e0356328444,0x620b9ea6016d,0x430ad8a401cf,0x125241cc301a7,0x620ad8e7a9a8,0x4358500535ee,0x8582507600cd,0x90014c76250d,0x85025ac3c1c6],[0x41ee6b16a4a0a4188e1018c909083]),
(0x4c0fc8c03819827023180073039df8,[0x430ad8e78148,0xa9241cd38186,0x6258408735ea,0x620a9ac781cb,0x221ad8a439e0,0x10a5bc6238026,0xa48258d3b806,0xa44c1cc329a7,0x435840e4354f,0xa44c1cc381a6,0x620ad8a401cf],[0x41ee6b16a4a08339841014c882608,0x2dae229864942043c623c03302609,0x35cf61d09828833144102cc6c2618,0x41ee4a0e628dac22c41028c742628]),
(0xc380c1c181d81f03b81c03871c1df8,[0x4f08d09500eb,0xc5241cd5018b,0x62784e85412b,0x4178d28580ea,0xe97a0220306e,0x430be0b48147,0x2219d6a4be08,0xc4815ac5380b,0x16a0c1e328044,0xc4015ac5c1ca,0x1ac3ba0541889,0xe8624626bc2e,0x12809dac1b84f],[0x41ee4a0e6291ac188205a8c944059,0x2e0e524c5610683b44103c94460c8,0x39f04a062081473358522c454804b,0x3e0e62d4910408398a41b40e08607,0x39f052483104083b5862ac488860b,0x25ab63cc520d42081c83c011c8843,0x3a0f6b0e62910102963124c58884b]),
(0x4c0fc2c0481e02900b038074f381f8,[0x620a9ae7818b,0xa46c1c732180,0x430a8cf7016c,0x620b9eb6814c,0x1c60356320445],[]),
(0x518798610c130e1e600f0f01860cde,[0x22639e74ad0a,0x4c0b9e8500e9,0x6483566500a9,0x836c1ca30125,0x10f3ad8230025,0xe85bc2233005,0x22730e84bc0a,0x1a41c1ca30125,0x901b566480aa,0x9000cc54b56a,0x6d0112a341c5,0x12a1ba0d10081,0x836c0c552c09,0xc51adb040087,0x8d80d2a2b806,0xc582da301c8f,0x1e042cc5140e1,0x12a6ba0360480,0x16c3bca614101],[0x41ee5a5073148d60c41028c7830d0,0x41ee4a0c52358b50c4101cc603850,0x2d4c7a4c773503104052405b03940,0x2d2883dcd6040730c45228c788503,0x3d265a983114877040d4405b0c411,0x250683dcb5040520c4d61cc60c501,0x41ee6b16941cc520c41028cc0d800,0x2ded8218520c4951cc1038478d810,0x410c5bda95040521cc3138478d900]),
(0x518798610c33001e606f0f01860cde,[0x836c1ca30125,0x22731aa38128,0x22639e8500e9,0x6483566480aa,0x1820b9e8500e9,0x2041b566480aa,0xe863dc10144b,0xc582da379c80,0x70690a64ac0a,0x41730e853c09,0x12e6a8e223023,0x1ca6a44123003,0x18100907539e9,0x70010c553569,0x1c26040a43527,0x1a953a0411461,0x646c1c932d45,0x41730a753d09,0xa63ada44406f,0x41731a943d47],[0x31a87c1c5225473040312c91c284c,0x41ee6b1673148312921020c982c04,0x41ee6b16941cc520c41028c9c2c0c,0x41ee6b16522923120e1018ca02c44,0x41ee6b1652292838c41018ca43050,0x39f02152101d0a58c466348f83051,0x1524839e102967419831348f83054,0x41ee6b16102928398a4188ca83055,0x41ee6b1673292520c41020cac3070,0x1d0683145225c31040b6bcae43071,0x1d26839e102963121852348f03074,0x316d741e73148a48403120cac30d0,0x39f031d2100c4a594886348f030d1,0x315031d0520c4972da103cae430d4,0x41ee6b16941cc520c41028cb030f0,0x39ac83ca73250b504031100bc3303,0x392883da100c452196c3a80b43305,0x3cb0639a732d4940c410100bc330c,0x41cf431a521cc950c4102c91c9013,0x41ee6b16a49cc520c41020cb4cd00,0x316d741e730c452040a4a0c98d001,0x316d741e94148730403128c9cd003,0x316d741e520c4a48408398ca0d011]),
(0xb0510e018c181e83911c0300e79fc0,[0x6252c81025f0,0x620adc97820a,0x620c08e5812a,0x430a9302396f,0x62504045a5f0,0x2219209521cf,0x221916a719e9,0x43504045b9f0,0x43484045bdd0,0x4150d84839eb,0x4148da483dcb],[]),
(0xb0490e018c182e85909c030163ade0,[0x9012dc951c20,0x820adc95020f,0x415a92020e0f,0x440c1ea4816e,0x222292e58e0f,0x412254f80d6e,0x1640c1ea49447,0x24808aa73d69,0x10d61c6e2a406,0xcc2b54f40c07,0x414c0605a9c4,0x4152c60225f0,0x41490605bdd0,0xc2b54638de8,0xd3b12e30d05,0x22510605b9f0,0x41241ea70169,0x8882dc9284ea,0x186281a878cea,0x2222dc97820a,0x10d01c6e33125,0x7720906952c,0x8082dc929c4a,0x45c1ea39449,0x1ea5802228c86,0x1c98002238c88,0x14b23e0129840],[0x20ad58c50629e43a5c10188d06007,0xc4c439af81d665112101427c600b,0x31405c08d70c47320254bc5486809,0x100a82d8e69cc3120254bc5487009,0x3dc4598ea4c1a562061008c5c8458,0x41ee6b16a4a0e629062080cbc84a1]),
(0xb0410e0186181e83941c0180f3e1f8,[0x430996f4814e,0x620c0ce5812a,0x434c0c1029cb,0x62504065b9f0,0x10d61cce2a404,0x411c0c95a1ca,0x20f5a84123065,0x4352cc1825e0,0x415a92379a04],[]),
(0xb1010b0186181e839c160803039df8,[0x430a93078168,0x430ad0a481f0,0x430adc95020f,0x62504085b9f0,0xc2354f320a7],[]),
(0xb0710e0186181e83941c0380f381f8,[0x620adc95020f,0x620c1eb70149,0x1852354f380c8,0xac218e8501af,0x430a92b78206,0x430add07812a,0x231293032dcf,0x23129c05c0cf,0x2280d0e5992a,0x6252cc1025f0,0x1ac298e87b880,0xa47b16031d4d,0x856354f400c7],[0x2dcf63609518a41890101cbd85023]),
(0x1f80f804ce03001c07007070e39df8,[0x10a49ca66008b,0xa6221aa78127,0xc53900f54109,0xc54900d44147,0x149321a402ca7,0x85399490350f,0xe8500a663d2b,0x4170d8b7b410],[0x214b7040d49ccc2906283c2f41119]),
(0x30f1c30066001c038fe7f67ce00000,[0xe5310436002d,0x623040e2c0e4,0x43095c7780c4,0x61388a403cce],[0x214e080625bd2d398a46402f400b9])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_61 : OK 16 L17.flatten (d16_0_61.map (fun x => x.1)) := bat_ok (by decide) d16_0_61 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_62 : List (ℕ × List ℕ × List ℕ) := [
(0x4b07436484103dc1cc00c6cb81c0c0,[0x835b8ac11c01,0x2272cc448068,0x2202d4f22123,0x415b9e821923,0x187218b073460,0x4b0b9e818124,0x83338223ac0c,0xc53c0645018d,0x18438c0572e06,0x833b02e82cc5],[]),
(0x44f11c3e001661cc40e0060c039df8,[0x12e4286220025,0x43404107352a,0x10913a0052c61,0xa43ad4e7a4c0,0x4150d09041cd,0x803954e7a4cb],[]),
(0x4bc1407c8411b1f04060c0f381c0c0,[0x12742d4f714c0,0x83638ab09c02,0x1c430c415b007,0x8333a015b047,0xa63ad4f1a404,0x3230412ba0b,0x83130ce82c20,0xeb32483795c8,0xa601d2f1ad44,0x1663b9e820123,0x61208e6829cc,0x14b31de919504,0x1483012f134e1,0x1c01996712081,0x2b70d0623cec,0x22041c468d8a],[0x410f4a8c7731ab184052089bc20a3]),
(0x481f4d849010cd07f00300f8663300,[0x4b0b9e430065,0x189320f0034ae,0xa603a0913101,0x2201c8f32d45,0xc53b04b4b810,0x225b9e430065,0x411ad4f71c85,0xa65b8e162440,0x2222d4f71c60,0x2222d4e01c6f,0xa63ad2c0ba02],[]),
(0xc2c0700407b800b003c91980cf5409,[0x1090bd67019cd,0x1f0234a340440,0x203231a50044a,0x263a50f5b9a0],[]),
(0xc38070040f3800e0078333379e001e,[0x226be06380a8,0x417b5c8300e5,0xc5690501b00f,0x1ac34022180a4,0x10e59c014bc4a],[]),
(0x9981098403f301182610fc01e7bfc0,[0x83125ec8002d,0x641358183d20,0x4408d8b681e9,0x227b1a43a46b,0x414b5842bc70,0x221a56c8388d,0x64132097802b],[]),
(0x83e1007f80063cc7be1f000007bfc0,[0x830c12e5804a,0x8208d6a48208,0xc72bdc96810c,0x640b97040049,0x41239504b068,0x44184085a5ca,0x437110182920,0x221c12e5148b],[0x398d398204a0627ad452400bc2193]),
(0x47319038180781f04ce00070ec61f8,[0x620aa07680ce,0xa44b9eb0310a,0x626841051d8e,0x854ad4e0350f,0x165239e96010d,0x2280cc76a80c],[0x25065a987080a46bc62838c603209]),
(0x6f0170001c21c0c001e0f0f1e7bfc0,[0xc72ade95010c,0xe62a58b4014f,0xa74996a7b100,0xa75190903d6c],[]),
(0xc288700406f800b0036949806ddc20,[0x1af10c8502029,0x440c1ed600aa,0x667a12702dae,0x41231a500e0a,0x1022b5807c064],[]),
(0x4b0741e49010cda1c98303cf80001e,[0x83330f0034ae,0xc53ba0313081,0x1620b9e828126,0x20419d86680aa,0xee30041224a3,0x414ace0419ee,0x414a0ea581ee,0x1e9409aa59c01,0xc51ba0408182,0x833c0a66b00a,0x224bdcb51507],[0x41ee5a5066b0e520c41028c600073]),
(0x48c74c6484160d29c398060a06701e,[0x2232d4f400ee,0x4131d0e7816a,0x4b0b9e7400c9,0x415b9e74a8c8,0x223bdcb2a0ca,0x1c84b04b21803,0xc20ad4f400ee,0x64801286b98a,0x109701840c062,0xc209d0e7816a,0x22398aa701eb,0x225b9e7414c9,0x10970c0c14081,0x644b0b04340e,0x102b5235308f,0xef309aa0940b,0xe1118aa58dee,0x22720e64a963,0x415b9e7480c8,0xef1296603425,0x4131d0e78d6a,0x417a9662a0f0,0xc112d4f440ee,0x2232d4f740e8],[0x41ee6b16a4a0e629061008cb80117,0x31d0329241ada82bc0111c46820a5,0x35f06394b490a638c410200d02c60,0x41ee6b16a4a0e609483100cc42ca0,0x41ee6b16a4a0e628c41010cd08113,0x41ee6b16a4a0e628c41010cd48183]),
(0x4999598400dc3067866c3c36183300,[0x10438c22701eb,0x10f389640806d,0x10723dcb08062,0x643bdcb12501,0x835b9e8504e9,0x4143cad1c0e4,0x12a70185240c3,0x883bdcb10061,0x107791a21802b,0xa6041cc1254d,0xe1ad4943087,0x417b46781500,0xe81bdcb13481],[0x39f06296521cc9404031340ec2cc0,0x41ee6b16941cc520c41028cc830c0,0x29cb831a9414873040313cbb038c0,0x3da84a9c100c4522d87340334c007,0x41ee6b16941cc520c41028cdcc40c]),
(0x48674660c0170d19c18c030618331e,[0x2232d4f724a0,0xe8225cc02c70,0x833b00e4b510,0x412ad4f3a4ce,0x1620b9e6400a7],[]),
(0x481f4d809011cd07f00300f8663300,[0x225b8e6180a4,0x223ad4f31005,0xc559dc10244c,0x189341c83b4a0,0x4122d4f01c6e,0x2201c8f2ad46,0x221ad4f71c85,0x1ca1810d12481,0x8313dc00b56a,0x830296f4044d,0xa1bd0d0c082,0x4b704a6180e4],[0x34ce3a1f062d2100c4a2144cc20b1]),
(0x6c21301a30030c87a1920d019070c0,[0x6409d3053c40],[]),
(0x84e02c0183ee0238000000f1e7bfc0,[0x8208dec8014d,0x441c1416ad80],[]),
(0x48674660c0170d81c18c030618331e,[0x225b928280e6,0x415b9e63a8a8,0x2012d4f424c7,0x222ad4f3a4ce,0x4b0b9e6400a7,0x4132d4f024ae,0x83441cc034e9,0xe8231201ae0e,0x12c40d6e834e4,0xb138a643027],[0x34ce3ac85484031310a7c04cc20c5,0x29cb831a37a50521cc1008bb02cc0]),
(0x9f01003e181e000c0f078070e39df8,[0xa431d09801ed,0x1e7325a54008c,0xe67958968104,0xa433e0d480e8,0x1e74180c23525,0x12823dc032ca7,0x14b605281b9e2],[0x39ea8350762cc520c410240945860]),
(0xc070700421f8006c20ea7b801381f8,[0xcd43c4320025,0x628358141920,0x628250103dac,0x61309a8641e0,0xe67948802dae],[]),
(0x31e1c18133080e80467c00c061b31e,[0xc51312e53420,0x1076912b63c03,0xc54b90d0b002,0x1076ac042bc66,0x412b809640ca],[]),
(0x31e1c18133080e80466cc0f061b300,[0xc50314143847,0x10d3b16430065,0x1074b5eb29006,0x140139f02a426,0x1071b5eb62485,0x64780e883562,0xc54b54e3b008,0x1e01c10b0a482,0xe8035e44ac65,0xe80248b335e5],[]),
(0x48670a6480160d39c998030e00331e,[0x2233dcb520a0,0xc511dea0342e,0xc513cea5b420,0x41339eb020a7,0x83641c901d0d],[0x5a019d4c599c9289e824057c2055,0x41ee6b16a4a0e520c41018ccc3070])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_62 : OK 16 L17.flatten (d16_0_62.map (fun x => x.1)) := bat_ok (by decide) d16_0_62 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def d16_0_63 : List (ℕ × List ℕ × List ℕ) := [
(0x3c61918343020c419804cf0181b31e,[0xaa32dc16090d,0xc51280b73028,0x1461396503428,0xeb635e428066,0xca2adc26002d,0xa61396a43420,0x1ac58cc521d49,0x1835b5e431d25,0x2272a0032505,0x83624e05c1af,0xa66a8ee6200b],[0x3c66140ee6958b511210206b00417,0x3d2b4418e6a867304052088600703]),
(0x31e1c18133080c862670cc0061b31e,[0x1076accc22803,0x1c230409540ac,0xa60b8095344c,0x14d61968700e5,0x14561822401c7,0x14d6156830cee,0xe8035e42ac66,0xc50b12e53447,0x1c23040a2c189,0x53312e3b448,0xce114096342a],[]),
(0x48b9489c80178136407800c381cc1e,[0x167239e62a060,0xc723dcb0206a,0x12c120ae82c20,0x64598a7029cf,0xa84b84158187,0x837a967014cd,0x14e28064118e1],[]),
(0x31e1c18170080e80467c00c061b31e,[0x1076b16433c65,0xe81b5eb2a48c,0x1802b90d110ca,0x160791281b4f0,0x74248b2b5e6,0x1a83b16430065,0x20508c5825cf,0x8303da851d70,0xa6139206342a,0x107035eb31125,0x412a92073ccc,0x1ca6002519844],[0x320e7a90b4b4c31040521c2a40a70,0x402f7358b5250731483100cd83830]),
(0x33c1c300e6081d0c4ce00070ec61f8,[0x433b941640c0,0x433840a63cce,0x620a9c7800cf,0x128035e53916c,0x854ad4f6c100,0x128235eb380a6,0x2270cc782980,0x8042d4f4c0ad,0x430a987780d0],[]),
(0x33c1c301e0081f000ce18070ec61f8,[0x430a9c7780d0,0x433840a73ccc,0x623b941640c0,0x1286b1653bc86,0x6250410339e7,0xe61314872423,0x1096808b3bca6,0x1286900b33cac,0x14c3980248c28],[0x41ee6b16a20d2839841014ce03828,0x408f7358b525073144100cce43860]),
(0x33c1c300e6081e0c40e60070ec61f8,[0x1095b5e538086,0x1a942d87200c5,0x187018224b868,0x169435e530087,0xc76392d1ac01,0x23008c77b1d0,0x12822d45681e6,0xf5412412ca3,0xec0984e40069,0x109590e6785a5,0x884ad4f304ad,0x10902d4f310a7,0x16c4b48533907,0x109698ab3bc8c,0x430b9403c186],[0x1d885360e49820188a45bcbe004e1,0x41ee6b16a398a4188204a0cec0b81,0x39905a8e820caf69841024ce03428,0x41ee6b164525073144100ccf03460,0x1d8952dae18906290207c056041a1,0x354c5a5e70810629062838ccc4421,0x34ec599ca081092920313cccc4423,0x410e6b12f398a41882052cce84461,0x398b525a72990f188202408a044a1]),
(0x7380f1c181c01c03b81c03871c1df8,[0xc522dcd8018a,0x107024436bc2c,0xc5591ac03950,0xa46994b0418e,0x10909c6f6804c,0x613892f5010b,0x14b80086130a3,0x12801c6f7044d,0x430050981deb,0x16a24186100a1,0x1ac23946400a7,0x8a595ac81cc1,0x8c6954b384ce],[0x358b188204a1cf398a4540cdc0059,0x358b188204a14733ca4838cc80649,0x2d8d080622920733d28538cc81849,0x39ac41d49315e2080835c03381e41,0x41ee4a020399ac290625a8cd84059,0x41ee5248341dac3144102cce46058,0x39f020d491040c315076acce4c019]),
(0x31e1898133080c86660cc03061b31e,[0x10d3a56430065,0xa66354e42427,0x107235eb4b060,0x107635eb29006,0x1076b0832bd66,0x14e30920640a1,0x2a008ac7b8d0,0x226014e5c0cf,0x645a2003a5ed,0x1ca11a0062425,0xc56a5870290e],[0x39a413d83825073040b5148d00c51,0x41ee6b16a49cc520c41020ce83c00,0x34ec5a5d07840641483128ccc3c10]),
(0x31e1c80133080e06207cc30061b31e,[0x107235eb01869,0x10b79ca61b404,0x18f2984a38028,0x10d3ad2430065,0x1af42cc521c03,0xc503dc142847],[]),
(0x5431a30020c86c71b31e00708c5020,[0x6451422601ee,0x4182de33a806,0xc7440026ac29,0xd041c0d12d21,0x4f2840344144,0x6012dea83027,0xe64400d12d21],[0x41ee6b16a1a507314810082380607]),
(0x8586618383ec306038030031863fc0,[0x4153d6440067,0x227a9a8200e3,0x1a972206780a7,0x83131ea5a420,0x8a60c2203d69,0xc50410e5a5ac,0xe803cae0a5a2],[]),
(0x81667800e3cb30479983070001b300,[0x88129e349c20,0x412200f4986a,0x4143d2333485,0x1c06b1e659cb0,0xcd5940e0bd82,0x4140cc552de4,0xc56bd8e11c01,0x68510413bd20,0xc50b50f7004b],[0x3d4732d89438b0204031348900613]),
(0x5419238020c13c59b1970038003300,[0xd012d0503427,0x41021ea30c85,0xc53c1c05b522],[]),
(0x81666060e3cb31c1d803070001b300,[0x414a1647806a,0x22491ea58103,0x1ab281cc0c0c2,0x224a1635148f,0x490a1645006f],[0x410d5b14973c67304052089501503]),
(0x41f08638c1cce1e3f8e00000001df8,[0xa651de403928,0x430a20a3812d,0xc55100f3b128,0xa64112a03cee],[]),
(0x5431a30020c26e71a31e00708c5020,[0x4158d1003cea,0x221bcf02a00a,0x22411607a8c5,0x382de13a84d,0x16280403428e6,0x1e50a9041b040],[0x20c2524e520db063dc102c2140057,0x1ca45a9ac0a51033dc31002380607,0x3582524e520d1033dc102c218c007])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem b16_0_63 : OK 16 L17.flatten (d16_0_63.map (fun x => x.1)) := bat_ok (by decide) d16_0_63 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem c16_0 : OK 16 L17.flatten (d16_0_0.map (fun x => x.1) ++ (d16_0_1.map (fun x => x.1) ++ (d16_0_2.map (fun x => x.1) ++ (d16_0_3.map (fun x => x.1) ++ (d16_0_4.map (fun x => x.1) ++ (d16_0_5.map (fun x => x.1) ++ (d16_0_6.map (fun x => x.1) ++ (d16_0_7.map (fun x => x.1) ++ (d16_0_8.map (fun x => x.1) ++ (d16_0_9.map (fun x => x.1) ++ (d16_0_10.map (fun x => x.1) ++ (d16_0_11.map (fun x => x.1) ++ (d16_0_12.map (fun x => x.1) ++ (d16_0_13.map (fun x => x.1) ++ (d16_0_14.map (fun x => x.1) ++ (d16_0_15.map (fun x => x.1) ++ (d16_0_16.map (fun x => x.1) ++ (d16_0_17.map (fun x => x.1) ++ (d16_0_18.map (fun x => x.1) ++ (d16_0_19.map (fun x => x.1) ++ (d16_0_20.map (fun x => x.1) ++ (d16_0_21.map (fun x => x.1) ++ (d16_0_22.map (fun x => x.1) ++ (d16_0_23.map (fun x => x.1) ++ (d16_0_24.map (fun x => x.1) ++ (d16_0_25.map (fun x => x.1) ++ (d16_0_26.map (fun x => x.1) ++ (d16_0_27.map (fun x => x.1) ++ (d16_0_28.map (fun x => x.1) ++ (d16_0_29.map (fun x => x.1) ++ (d16_0_30.map (fun x => x.1) ++ (d16_0_31.map (fun x => x.1) ++ (d16_0_32.map (fun x => x.1) ++ (d16_0_33.map (fun x => x.1) ++ (d16_0_34.map (fun x => x.1) ++ (d16_0_35.map (fun x => x.1) ++ (d16_0_36.map (fun x => x.1) ++ (d16_0_37.map (fun x => x.1) ++ (d16_0_38.map (fun x => x.1) ++ (d16_0_39.map (fun x => x.1) ++ (d16_0_40.map (fun x => x.1) ++ (d16_0_41.map (fun x => x.1) ++ (d16_0_42.map (fun x => x.1) ++ (d16_0_43.map (fun x => x.1) ++ (d16_0_44.map (fun x => x.1) ++ (d16_0_45.map (fun x => x.1) ++ (d16_0_46.map (fun x => x.1) ++ (d16_0_47.map (fun x => x.1) ++ (d16_0_48.map (fun x => x.1) ++ (d16_0_49.map (fun x => x.1) ++ (d16_0_50.map (fun x => x.1) ++ (d16_0_51.map (fun x => x.1) ++ (d16_0_52.map (fun x => x.1) ++ (d16_0_53.map (fun x => x.1) ++ (d16_0_54.map (fun x => x.1) ++ (d16_0_55.map (fun x => x.1) ++ (d16_0_56.map (fun x => x.1) ++ (d16_0_57.map (fun x => x.1) ++ (d16_0_58.map (fun x => x.1) ++ (d16_0_59.map (fun x => x.1) ++ (d16_0_60.map (fun x => x.1) ++ (d16_0_61.map (fun x => x.1) ++ (d16_0_62.map (fun x => x.1) ++ (d16_0_63.map (fun x => x.1))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) :=
  (ok_append b16_0_0 (ok_append b16_0_1 (ok_append b16_0_2 (ok_append b16_0_3 (ok_append b16_0_4 (ok_append b16_0_5 (ok_append b16_0_6 (ok_append b16_0_7 (ok_append b16_0_8 (ok_append b16_0_9 (ok_append b16_0_10 (ok_append b16_0_11 (ok_append b16_0_12 (ok_append b16_0_13 (ok_append b16_0_14 (ok_append b16_0_15 (ok_append b16_0_16 (ok_append b16_0_17 (ok_append b16_0_18 (ok_append b16_0_19 (ok_append b16_0_20 (ok_append b16_0_21 (ok_append b16_0_22 (ok_append b16_0_23 (ok_append b16_0_24 (ok_append b16_0_25 (ok_append b16_0_26 (ok_append b16_0_27 (ok_append b16_0_28 (ok_append b16_0_29 (ok_append b16_0_30 (ok_append b16_0_31 (ok_append b16_0_32 (ok_append b16_0_33 (ok_append b16_0_34 (ok_append b16_0_35 (ok_append b16_0_36 (ok_append b16_0_37 (ok_append b16_0_38 (ok_append b16_0_39 (ok_append b16_0_40 (ok_append b16_0_41 (ok_append b16_0_42 (ok_append b16_0_43 (ok_append b16_0_44 (ok_append b16_0_45 (ok_append b16_0_46 (ok_append b16_0_47 (ok_append b16_0_48 (ok_append b16_0_49 (ok_append b16_0_50 (ok_append b16_0_51 (ok_append b16_0_52 (ok_append b16_0_53 (ok_append b16_0_54 (ok_append b16_0_55 (ok_append b16_0_56 (ok_append b16_0_57 (ok_append b16_0_58 (ok_append b16_0_59 (ok_append b16_0_60 (ok_append b16_0_61 (ok_append b16_0_62 b16_0_63)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem leaf : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1.H1 :=
  c16_0

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1.H1 :=
  OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1_H1.leaf
